# Improved Online Conformal Prediction via Strongly Adaptive Online Learning

Lean 4 formalization of **Aadyot Bhatnagar, Huan Wang, Caiming Xiong, and Yu Bai**,
*"Improved Online Conformal Prediction via Strongly Adaptive Online Learning"*,
`arXiv:2302.07869v1` ([https://arxiv.org/abs/2302.07869](https://arxiv.org/abs/2302.07869)).

## Scope

All declarations live in `namespace Papers.arxiv_2302_07869` and are exported through
`Papers/arxiv_2302_07869.lean`. Every mathematical definition, algorithm, assumption, lemma,
proposition, theorem, and analytical appendix derivation in `arXiv:2302.07869v1` is formalized and
proved from first principles under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses, including
complete self-contained proofs of the cited online convex optimization and self-calibration
results of Orabona and Pál (2018, Theorem 2), Jun et al. (2017, Theorem 2), Zhang et al. (2018,
Corollary 5), and Steinwart and Christmann (2011, Theorem 2.7).

Empirical benchmark tables and figures in Section 5 and Appendices D–G (M4, NN5, EnbPI,
TinyImageNet-C, and ImageNet-C experiments) contain no theorem statements; the mathematical
evaluation metrics and prediction-set constructions defined for those experiments (`eq:def_Q`
empirical quantile, `eq:aci_ct` ACI prediction sets, and `eq:sa_err` worst-case local coverage
error $\mathrm{LCE}_k$) are formalized in `AdaptiveConformal.lean`. Mathematical clarifications
and constructive counterexamples encountered during formalization are documented in
`## Formalization Notes`.

## Shared Upstream Foundations

- `PaperLib.Statistics.Nonparametric.ConformalPrediction`: score-based conformal prediction sets
  `Statistics.conformalPredictionSetReal` and monotonicity `Statistics.conformalPredictionSetReal_mono`.
- `PaperLib.Statistics.QuantileLoss.Basic`: pinball loss `Statistics.quantileLoss`, Lipschitz
  scale `Statistics.quantileScale`, and Knight's excess quantile risk identity
  `Statistics.integral_quantileLoss_sub_sub_quantileLoss_sub`.
- `TauCeti.Probability.Quantile`: measure-theoretic lower quantiles `MeasureTheory.Measure.quantile`,
  no-atoms CDF identity `MeasureTheory.Measure.cdf_quantile_of_noAtoms`, measurable quantile
  families `MeasureTheory.Measure.measurable_quantile_cdf_family`, and order-connected support
  bounds `Set.OrdConnected.quantile_mem`.
- `Mathlib.Probability`: filtrations (`MeasureTheory.Filtration`), adapted processes
  (`MeasureTheory.Adapted`), regular conditional distributions (`ProbabilityTheory.condExpKernel`),
  and conditional independence (`ProbabilityTheory.CondIndepFun`).

## Module Map

| Module | Paper Sections & Labels | Main Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §2 (`prelim.tex`), §3 (`algorithm.tex`, Algorithm 1 `alg:cbce`, Algorithm 2 `alg:ogd`), Appendix B.4 ($S_\beta(T)$) | `NestedPredictionSets`, `scoreNestedPredictionSets`, `intervalPredictionSets`, `trueRadius`, `miscoverage`, `pinballLoss`, `pinballGrad`, `sfogdState`, `sfogdPred`, `sfogdExpertPred`, `dyadicScale`, `lifetime`, `activeExperts`, `cbcePrior`, `SAOCPState`, `saocpStep`, `saocpPred`, `saocpPaperPred`, `saocpNormPred`, `empiricalCoverageError`, `intervalRegret`, `regret`, `stronglyAdaptiveRegret`, `stronglyAdaptiveRegret_self_eq_regret`, `pathLength`, `weightSmoothness` |
| `AdaptiveConformal.lean` | §2 (`eq:aci_ogd`, `eq:aci_ct`, `eq:aci_coverage`, `eq:aci_regret`), §3 (`eq:lifetime` active count), §5.1 (`eq:sa_err`), Appendix E (`eq:def_Q`) | `empiricalQuantile`, `aciPredictionSets`, `aciPred`, `empiricalCoverageError_eq_abs_avg_grad`, `aciPred_mem_Icc`, `aci_coverage_error`, `aci_regret_bound`, `localCoverageError`, `card_activeExperts_le`, `sum_card_activeExperts_le`, `errata_card_activeExperts_gt_mul_log` |
| `SFOGD.lean` | §4.2 (Theorem 4.2, `thm:ogd_coverage`), Appendix A.1–A.2 (Lemma A.1 `lem:bounded_iterates_ogd`, Proposition A.2 `prop:ogd_regret`, `appendix:trivial_alg`), Appendix B.3 (Lemma B.2 `lem:sqrt_sum`) | `sfogdPredRel_mem_Icc`, `lem_bounded_iterates_ogd`, `prop_ogd_regret_rel`, `prop_ogd_regret`, `lem_sqrt_sum`, `thm_ogd_coverage`, `thm_ogd_coverage_half`, `trivialPred`, `trivialPred_coverage_error`, `trivialPred_const_half_regret` |
| `CoinBetting.lean` | §4.1 & Appendix B.1 (`jun2017cbce` continuous-coin KT wealth and dyadic cover) | `ktWealth`, `ktBet`, `ktWealth_pos`, `betaPot`, `betaPot_le_ktWealth`, `betaPot_lower_bound`, `abs_ktSumG_le_sqrt_log`, `dyadicCover`, `activeExperts_of_mem_dyadicCover`, `sum_Icc_eq_dyadicCover`, `dyadicCover_sum_sqrt_card_le` |
| `SAOCPRegret.lean` | §4.1 & Appendix B.1 (Proposition 4.1, `prop:saregret` / `thm:cbce`, `eq:cbce_saregret`) | `saocpExpertPredBefore_eq_sfogdPredRel`, `saocpPred_mem_Icc_general`, `saocpPred_mem_Icc`, `saocpCoin_mem_Icc`, `saocp_kt_correspondence`, `sum_active_wealth_le_sum_prior`, `meta_vs_expert_prefix_le`, `intervalRegret_saocpNorm_le`, `prop_saregret_norm` |
| `SAOCPDynamicRegret.lean` | Appendix B.2 (Proposition B.1, `prop:cbce_dynamic_regret`, `eqn:cbce_dynamic_regret`, `eq:total_variation`) & B.4 specialization | `dynamicRegret`, `dynamicRegret_eq_sum_sub_self`, `totalVariation_le_pathLength`, `prop_cbce_dynamic_regret`, `prop_cbce_dynamic_regret_full`, `thm_cbce_coverage_nonexp_saocpNorm` |
| `SAOCPCoverage.lean` | §4.2 (Theorem 4.3, `thm:cbce_coverage_nonexp`) & Appendix B.4 (Theorem B.3 `thm:cbce_coverage_nonexp_full`, `appendix:subsume_discussion`) | `expectedMiscoverage`, `expectedCoverageError`, `thm_cbce_coverage_nonexp_full`, `thm_cbce_coverage_nonexp`, `thm_cbce_coverage_nonexp_saocpProb`, `singleExpertProb`, `weightSmoothness_singleExpert_le`, `singleExpert_coverage_from_cbce` |
| `SelfCalibration.lean` | Appendix C (Assumptions C.1–C.2 `ass:pdf_ub`, `ass:pdf_lb`; Lemma C.4 `lem:regret_distance`) | `OnlineConformalProcess`, `condQuantile`, `measurable_condQuantile`, `adapted_saocpPred`, `saocpOnlineConformalProcess`, `HasCondDensityUB`, `HasCondDensityLB`, `intervalMinDelta`, `condCDF_lipschitz_of_ub`, `selfCalibration_oneMeasure_margin`, `lem_regret_distance_clipped`, `lem_regret_distance` |
| `DistributionAware.lean` | Appendix C (`eqn:interval_variation`, Theorem C.3 `thm:cbce_coverage`) | `intervalQuantileVariation`, `intervalCondQuantileAvg`, `excess_pinballLoss_sBar_le`, `expected_dynamic_pinballLoss_le`, `abs_prob_le_sub_one_sub_alpha_le`, `thm_cbce_coverage`, `thm_cbce_coverage_saocpNorm`, `thm_cbce_coverage_saocpNorm_sets` |
| `AlgorithmCounterexamples.lean` | §2 Algorithm 1 (`alg:cbce`, Lines 9–10) counterexamples | `errataCoinRadius`, `errata_saocp_coin_gt_one`, `errataWeightRadius`, `errata_saocp_weight_gt_one`, `errata_cbce_kt_denominator_weight_gt_one` |
| `ErrataCounterexamples.lean` | Appendices A–C counterexamples & joint non-vacuity | `errata_trivialPred_zero_radius_coverage`, `errata_trivialPred_const_half_regret_alpha_gt_half`, `trivialPred_const_half_regret_le_half`, `errata_miscoverage_abs_sub_lt_alpha`, `errata_sqrt_one_add_sqrt_three_lt`, `errata_saregret_constant_15_at_two`, `errata_regret_distance_uniform_unbounded`, `errata_regret_distance_saocp_range_q80`, `errata_inf_pinball_two_point_pos`, `intended_domain_joint_nonvacuity`, `intended_domain_probabilistic_nonvacuity`, `randUniformPred`, `intended_domain_randomized_nonvacuity` |

## Formalization Notes

Source version audited: **Aadyot Bhatnagar, Huan Wang, Caiming Xiong, and Yu Bai**,
*"Improved Online Conformal Prediction via Strongly Adaptive Online Learning"*,
`arXiv:2302.07869v1` (the source archive).

Each item below records a compiled statement or proof step in `arXiv:2302.07869v1` where a
counterexample holds under the paper's standing assumptions, together with the compiling Lean 4
counterexample and the amended statement proved in `namespace Papers.arxiv_2302_07869`.

---

### 1. Coin Normalization and KT Denominator in Algorithm 1 (`prelim.tex:98-104`, `alg:cbce` Lines 9–10)

- **Compiled statement**: In Algorithm 1 (`alg:cbce`), Line 9 (`line:cbce_gt`) normalizes loss
  differences by $\frac{1}{D}$:
  $$g_{i,t} = \frac{1}{D}\big(\ell^{(t)}(\hat{s}_t) - \ell^{(t)}(\hat{s}_{i,t})\big) \quad (w_{i,t} > 0), \qquad g_{i,t} = \frac{1}{D}\big[\ell^{(t)}(\hat{s}_t) - \ell^{(t)}(\hat{s}_{i,t})\big]_+ \quad (w_{i,t} \le 0),$$
  and Line 10 (`line:cbce_end`) updates expert weights with denominator $t - i + 1$:
  $$w_{i,t+1} = \frac{1}{t - i + 1}\left(\sum_{j=i}^{t} g_{i,j}\right)\left(1 + \sum_{j=i}^{t} w_{i,j} g_{i,j}\right).$$
- **Analysis**:
  1. Because each SF-OGD expert uses step size $\eta = D / \sqrt{3}$ (`line:cbce-expert`), iterates
     lie in $[-D/\sqrt{3},\, D + D/\sqrt{3}]$ (`lem:bounded_iterates_ogd`), which has width larger
     than $D$. Consequently, $|\ell^{(t)}(\hat{s}_t) - \ell^{(t)}(\hat{s}_{i,t})|$ can reach
     $(1 + 1/\sqrt{3}) D$, so dividing by $D$ allows $g_{i,t} > 1$ outside $[-1, 1]$.
  2. In the Krichevsky–Trofimov coin-betting potential (Orabona and Pál 2016; Jun et al. 2017),
     after observing $m = t - i + 1$ coins $g_{i,i},\dots,g_{i,t} \in [-1, 1]$, the betting
     fraction is $\frac{\sum_{j=i}^t g_{i,j}}{m + 1} = \frac{\sum_{j=i}^t g_{i,j}}{t - i + 2} \in [-1, 1)$,
     so the wealth factor $w_{i,t+1} = \beta_{m+1} \cdot \mathrm{Wealth}_{i,t}$ uses denominator
     $t - i + 2$. With denominator $t - i + 1$, even unit coins $g = (+1, +1, -1) \in [-1, 1]$ yield
     betting fraction $1$, weight $w_{i,i+2} = 2 > 1$, and zero wealth on the $-1$ outcome.
- **Lean counterexamples** (`AlgorithmCounterexamples.lean`):
  - `errata_saocp_coin_gt_one`: for $D = 1$, $g = 4$, $\alpha = \frac{1}{10}$, and
    $S_t \in [0, 1]$ (`errataCoinRadius`), active expert $i = 2$ at round $t = 7$ receives
    $g_{2,7} > 1 + \frac{1}{10\sqrt{3}} > 1$.
  - `errata_saocp_weight_gt_one`: for $D = 1$, $g = 4$, $\alpha = \frac{1}{20}$, and
    $S_t \in [0, 1]$ (`errataWeightRadius`), active expert $i = 3$ at round $t = 3$ obtains
    $w_{3,4} = \frac{323}{180\sqrt{3}} > 1$.
  - `errata_cbce_kt_denominator_weight_gt_one`: for unit coins $+1, +1, -1 \in [-1, 1]$,
    `cbceWeightUpdate 0` produces $w_1 = 1$, $w_2 = 2 > 1$, and cumulative wealth $0$.
- **Formalization**: `Defs.lean` parameterizes `saocpStep` / `saocpPred` by `(lossScale : ℝ)` and
  `(ktShift : ℕ)`, providing both the literal recursion `saocpPaperPred` (`lossScale = D`,
  `ktShift = 0`) and the normalized recursion `saocpNormPred`
  (`lossScale = (1 + 1 / √3) * D`, `ktShift = 1`). For `saocpNormPred`, `saocpCoin_mem_Icc`,
  `ktWealth_pos`, and `prop_saregret_norm` (`SAOCPRegret.lean`) establish $g_{i,t} \in [-1, 1]$,
  strictly positive KT wealth, and the paper's exact bound
  $\mathrm{SAReg}(T, k) \le 15 D \sqrt{k (\log T + 1)}$ for all $1 \le k \le T$.

---

### 2. Active Expert Count Bound (`algorithm.tex:27`, `eq:lifetime`)

- **Compiled statement**: Section 3 (`algorithm.tex:27`) notes in prose that under
  $L(t) = g \cdot \max_{n \in \mathbb{Z}} \{2^n : t \equiv 0 \pmod{2^n}\}$, at most
  $g \lfloor \log_2 t \rfloor$ experts are active at any time $t \ge 1$.
- **Analysis**: Because dyadic scales $2^n$ dividing $i \in \{1,\dots,t\}$ range over the
  $\lfloor \log_2 t \rfloor + 1$ exponents $n \in \{0, 1, \dots, \lfloor \log_2 t \rfloor\}$,
  the number of active experts at $t = 2^m - 1$ when $g = 1$ equals $m = \lfloor \log_2 t \rfloor + 1 > g \lfloor \log_2 t \rfloor$
  (for instance $|\mathrm{Active}(1)| = 1 > 0$ and $|\mathrm{Active}(3)| = |\{2, 3\}| = 2 > 1$).
- **Lean counterexample & repair** (`AdaptiveConformal.lean`):
  - `errata_card_activeExperts_gt_mul_log`: proves `(activeExperts 1 1).card = 1 > 1 * Nat.log 2 1`
    and `(activeExperts 1 3).card = 2 > 1 * Nat.log 2 3`.
  - `card_activeExperts_le` and `sum_card_activeExperts_le`: prove
    `|(activeExperts g t)| ≤ g * (⌊log_2 t⌋ + 1)` for all $t \ge 1$ and total active-expert work
    $\sum_{t=1}^T |\mathrm{Active}(t)| \le g T (\lfloor \log_2 T \rfloor + 1) = \mathcal{O}(g T \log T)$.

---

### 3. Trivial Algorithm Coverage at Boundary Radius $S_t = 0$ (`basics.tex:75-78`, `eq:trivial_alg`)

- **Compiled statement**: Appendix A.2 (`basics.tex:75-78`) states that under the standing
  assumption $S_t \in [0, D]$ (`prelim.tex:26`), predicting $\hat{s}_t = D$ on
  $T_{\mathrm{full}} = \{1,\dots,\lfloor(1-\alpha)T\rfloor\}$ and $\hat{s}_t = 0$ on
  $T_{\mathrm{emp}} = \{\lfloor(1-\alpha)T\rfloor + 1,\dots,T\}$ yields $\mathrm{err}_t = 1$ for
  all $t \in T_{\mathrm{emp}}$ and hence $\mathrm{Err}(T) \le \frac{1}{T}$.
- **Analysis**: By `eq:grad_loss` (`prelim.tex:32`), $\mathrm{err}_t = \mathbf{1}\{\hat{s}_t < S_t\}$
  (for regression intervals $[\hat{f}_t(X_t) - s, \hat{f}_t(X_t) + s]$, radius $\hat{s}_t = 0$
  covers $Y_t$ whenever $S_t = |Y_t - \hat{f}_t(X_t)| = 0$). When $S_t = 0 \in [0, D]$, rounds in
  $T_{\mathrm{emp}}$ satisfy $\hat{s}_t = 0 \ge S_t$, so $\mathrm{err}_t = 0$ rather than $1$.
- **Lean counterexample & repair** (`ErrataCounterexamples.lean` & `SFOGD.lean`):
  - `errata_trivialPred_zero_radius_coverage`: at $\alpha = \frac{1}{2}$, $D = 1$, $T = 4$, and
    $S_t \equiv 0 \in [0, 1]$, `empiricalCoverageError` equals $\frac{1}{2} > \frac{1}{4} = \frac{1}{T}$.
  - `trivialPred_coverage_error`: proves $\mathrm{Err}(T) \le \frac{1}{T}$ whenever
    $0 < S_t \le D$ for all $t \in \{1,\dots,T\}$.

---

### 4. Floor Rounding in Trivial Algorithm Regret for $\alpha > \frac{1}{2}$ (`basics.tex:97`)

- **Compiled statement**: Appendix A.2 (`basics.tex:97`) writes for $S_t \equiv D/2$:
  $$\mathrm{Reg}(T) = \alpha \frac{D}{2} \lfloor (1 - \alpha) T \rfloor + (1 - \alpha) \frac{D}{2} \big(T - \lfloor (1 - \alpha) T \rfloor\big) \ge \alpha(1 - \alpha) D T.$$
- **Analysis**: Rewriting the middle expression as
  $\alpha(1-\alpha)DT + (1 - 2\alpha)\frac{D}{2}\big((1-\alpha)T - \lfloor(1-\alpha)T\rfloor\big)$
  shows that floor rounding increases the sum when $\alpha \le \frac{1}{2}$, whereas for
  $\alpha > \frac{1}{2}$ and non-integer $(1-\alpha)T$, the fractional remainder has negative
  coefficient $(1 - 2\alpha)\frac{D}{2} < 0$.
- **Lean counterexample & repair** (`ErrataCounterexamples.lean` & `SFOGD.lean`):
  - `errata_trivialPred_const_half_regret_alpha_gt_half`: for $\alpha = \frac{3}{4}$, $D = 1$,
    $T = 2$, $\mathrm{Reg}(2) = \frac{1}{4} < \frac{3}{8} = \alpha(1-\alpha)DT$.
  - `trivialPred_const_half_regret_le_half`: proves $\mathrm{Reg}(T) \ge \alpha(1-\alpha)DT$ for
    all $\alpha \in [0, \frac{1}{2}]$.
  - `trivialPred_const_half_regret`: proves $\mathrm{Reg}(T) \ge \min(\alpha, 1-\alpha)\frac{D}{2}T = \Omega(T)$
    for all $\alpha \in [0, 1]$.

---

### 5. Subgradient Lower Bound $|\mathrm{err}_t - \alpha| \ge \alpha$ for $\alpha > \frac{1}{2}$ (`theory.tex:61`, `proofs.tex:81, 84, 218, 223`)

- **Compiled statement**: The proof of Theorem 4.2 (`proofs.tex:81`) and Appendix B.4.1
  (`proofs.tex:218`) assert $|\mathrm{err}_t - \alpha| \in [\alpha, 1]$ for all $t$, yielding
  $\alpha^{-2} \log T$ in `thm:ogd_coverage` and `eq:sbeta_bound`.
- **Analysis**: Because $\mathrm{err}_t \in \{0, 1\}$, $|\mathrm{err}_t - \alpha| \in \{\alpha, 1 - \alpha\}$,
  so the uniform lower bound across both outcomes is $\min(\alpha, 1 - \alpha)$, which equals
  $\alpha$ when $\alpha \le \frac{1}{2}$ (including standard conformal levels $\alpha \in \{0.05, 0.1\}$)
  and $1 - \alpha < \alpha$ when $\alpha > \frac{1}{2}$ and $\mathrm{err}_t = 1$.
- **Lean counterexample & repair** (`ErrataCounterexamples.lean`, `Defs.lean`, `SFOGD.lean`, `SAOCPCoverage.lean`):
  - `errata_miscoverage_abs_sub_lt_alpha`: for $\alpha = \frac{3}{4}$, $S = 1$, $s = 0$,
    $|\mathrm{err} - \alpha| = \frac{1}{4} < \frac{3}{4}$.
  - `min_le_abs_pinballGrad`, `thm_ogd_coverage`, `weightSmoothness_singleExpert_le`, and
    `singleExpert_coverage_from_cbce`: prove the bounds for all $\alpha \in (0, 1)$ with
    $\min(\alpha, 1 - \alpha)^{-2}$, accompanied by `thm_ogd_coverage_half`,
    `weightSmoothness_singleExpert_le_half`, and `singleExpert_coverage_from_cbce_half` recovering
    the $\alpha^{-2}$ form for $\alpha \in (0, \frac{1}{2}]$.

---

### 6. Intermediate Constant in Appendix B.1 Proof of Proposition 4.1 (`proofs.tex:13-15`)

- **Compiled statement**: In `proofs.tex:13-15`, substituting Proposition A.2
  ($\mathrm{Reg}(t) \le (\sqrt{3} + 1) D \sqrt{t}$) into the interval decomposition writes
  $D \sum_{i=1}^n \sqrt{|\bar{J}^{(i)}|(1 + \sqrt{3})}$ (with $1 + \sqrt{3}$ under the square root)
  and concludes $\frac{D\sqrt{2}}{\sqrt{2}-1}\sqrt{k}(\sqrt{7\log T + 5} + \sqrt{1 + \sqrt{3}}) \le 15 D\sqrt{k(\log T + 1)}$.
- **Analysis**: Proposition A.2 places $1 + \sqrt{3}$ outside the square root, and
  $\sqrt{1 + \sqrt{3}} < 1 + \sqrt{3}$; with $1 + \sqrt{3}$ outside the square root, the
  intermediate expression $\frac{\sqrt{2}}{\sqrt{2}-1}(\sqrt{7\log T + 5} + 1 + \sqrt{3})$ exceeds
  $15\sqrt{\log T + 1}$ for small $T$ (e.g. $T = 2$). Nevertheless, the theorem statement of
  Proposition 4.1 (`prop:saregret`, $\mathrm{SAReg}(T, k) \le 15 D \sqrt{k(\log T + 1)}$) holds as
  stated for all $T \ge 1$ and $1 \le k \le T$ when proved using the exact KT Beta-potential bound
  (`CoinBetting.lean`) and the forward dyadic cover constant $\sqrt{4 + 2\sqrt{2}}$
  (`dyadicCover_sum_sqrt_card_le`).
- **Lean counterexamples & repair** (`ErrataCounterexamples.lean` & `SAOCPRegret.lean`):
  - `errata_sqrt_one_add_sqrt_three_lt` and `errata_saregret_constant_15_at_two`: verify
    $\sqrt{1 + \sqrt{3}} < 1 + \sqrt{3}$ and the $T = 2$ exceedance of the intermediate display.
  - `prop_saregret_norm`: proves Proposition 4.1's exact bound
    $\mathrm{SAReg}(T, k) \le 15 D \sqrt{k(\log T + 1)}$ unconditionally for all $T \ge 1$ and
    $1 \le k \le T$.

---

### 7. Unclipped Iterates in Lemma C.4 (`distribution-aware.tex:59-66`, `lem:regret_distance`)

- **Compiled statement**: Lemma C.4 (`lem:regret_distance`) states that under Assumption C.2
  (`ass:pdf_lb`),
  $$\sum_{t \in I} \mathbb{E}\left[\left|\frac{\hat{s}_t - s_t^\star}{D}\right|\right]^q \le \frac{2q(q-1)}{b D}\left(\frac{D}{2\Delta_I}\right)^q \sum_{t \in I} \mathbb{E}\big[\ell_{1-\alpha}(S_t, \hat{s}_t) - \ell_{1-\alpha}(S_t, s_t^\star)\big].$$
- **Analysis**: The proof invokes Steinwart and Christmann (2011, Theorem 2.7), which assumes
  predictions clipped to $[-1, 1]$ (corresponding to $[0, D]$ after rescaling). Because $S_t$ is
  supported on $[0, D]$, excess pinball loss $\mathbb{E}[\ell_{1-\alpha}(S_t, s) - \ell_{1-\alpha}(S_t, s_t^\star)]$
  grows linearly in $|s - s_t^\star|$ outside $[0, D]$, whereas $|(s - s_t^\star)/D|^q$ grows with
  exponent $q \ge 2$. Even when $\hat{s}_t$ is restricted to SAOCP's iterate interval
  $[-D/\sqrt{3}, D + D/\sqrt{3}]$, the unclipped constant is exceeded for sufficiently large $q$.
- **Lean counterexamples & repair** (`ErrataCounterexamples.lean`, `SelfCalibration.lean`, `DistributionAware.lean`):
  - `errata_regret_distance_uniform_unbounded`: on $\mathrm{Uniform}[0, 1]$ ($D = 1$,
    $\alpha = \frac{1}{2}$, $b = \frac{1}{2}$, $q = 2$, $\Delta = \frac{1}{2}$, $s^\star = \frac{1}{2}$),
    $\hat{s}_1 = 5$ gives $|(5 - \frac{1}{2})/1|^2 = \frac{81}{4} > 17$.
  - `errata_regret_distance_saocp_range_q80`: inside SAOCP's iterate range at
    $\hat{s}_1 = 1 + \frac{1}{\sqrt{3}} \in [-\frac{1}{\sqrt{3}}, 1 + \frac{1}{\sqrt{3}}]$, the
    continuous density $f(z) = 79|2z - 1|^{78}$ on $[0, 1]$ ($q = 80$, $b = \frac{79}{2}$,
    $\Delta = \frac{1}{2}$, $s^\star = \frac{1}{2}$) violates the unclipped inequality.
  - `lem_regret_distance_clipped`: proves Lemma C.4 with the exact stated constant whenever
    $\hat{s}_t \in [0, D]$ almost surely.
  - `lem_regret_distance`: proves the sharp unclipped inequality on SAOCP's iterate range
    $[-D/\sqrt{3}, D + D/\sqrt{3}]$ with factor $(1 + 1/\sqrt{3})^{q - 1}$, whose $q$-th root is
    bounded by $1 + 1/\sqrt{3} = \mathcal{O}(1)$ in Theorem C.3 (`thm_cbce_coverage_saocpNorm`).

---

### 8. Measurable Comparator Step in Proof of Theorem C.3 (`distribution-aware.tex:74, 92`)

- **Compiled statement**: In `distribution-aware.tex:74`, term $B$ is bounded via
  $$\mathbb{E}\left[\inf_{s} \sum_{t \in I} \big(\ell_{1-\alpha}(S_t, s) - \ell_{1-\alpha}(S_t, s_t^\star)\big)\right] \le \inf_{s} \mathbb{E}\left[\sum_{t \in I} \mathbb{E}_{\mathcal{F}_t}\big[\ell_{1-\alpha}(S_t, s) - \ell_{1-\alpha}(S_t, s_t^\star)\big]\right],$$
  and line 92 substitutes the $\mathcal{F}_\tau$-measurable random variable
  $\bar{s}_\tau = \frac{1}{k}\sum_{i=\tau}^{\tau+k-1} \mathbb{E}[s_i^\star \mid \mathcal{F}_\tau]$
  into that deterministic $\inf_{s \in \mathbb{R}}$ to obtain $B \le \frac{L D}{2}\,\mathrm{Var}_I$.
- **Analysis**: Pulling a deterministic infimum $\inf_{s \in \mathbb{R}}$ outside the unconditional
  expectation restricts $s$ to non-random constants and cannot subsequently be instantiated at a
  non-constant $\mathcal{F}_\tau$-measurable random variable $\bar{s}_\tau(\omega)$ without
  conditioning on $\mathcal{F}_\tau$ first.
- **Lean counterexample & repair** (`ErrataCounterexamples.lean` & `DistributionAware.lean`):
  - `errata_inf_pinball_two_point_pos`: on a symmetric two-point distribution ($\frac{1}{2}$ at $0$,
    $\frac{1}{2}$ at $1$, $\alpha = \frac{1}{2}$), $\mathbb{E}[\inf_s \ell_{1/2}(S, s)] = 0$ while
    $\inf_{s \in \mathbb{R}} \mathbb{E}[\ell_{1/2}(S, s)] = \frac{1}{4} > 0$.
  - `excess_pinballLoss_sBar_le`, `expected_dynamic_pinballLoss_le`, and
    `thm_cbce_coverage_saocpNorm`: evaluate the pathwise interval regret directly at the
    $\mathcal{F}_\tau$-measurable comparator `intervalCondQuantileAvg` ($\bar{s}_\tau(\omega)$)
    inside the expectation and apply conditional disintegration at $\mathcal{F}_t$ ($\tau \le t$),
    establishing $B \le \frac{L D}{2}\,\mathrm{Var}_I$ and the full Theorem C.3 bounds.

## Source & Attribution

- **Original Work Title**: *Improved Online Conformal Prediction via Strongly Adaptive Online Learning*
- **Authors / Creators**: Aadyot Bhatnagar, Huan Wang, Caiming Xiong, Yu Bai
- **Copyright Notice**: Copyright © 2023 Aadyot Bhatnagar, Huan Wang, Caiming Xiong, Yu Bai
- **Source Preprint**: [https://arxiv.org/abs/2302.07869](https://arxiv.org/abs/2302.07869) (`arXiv:2302.07869v1`, submitted 2023-02-15)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — summary at [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation / Modification Notice**: This directory and `Papers/arxiv_2302_07869.lean` contain an AI-generated Lean 4 formalization and accompanying mathematical documentation adapted from `arXiv:2302.07869v1`. Definitions, algorithms, theorem statements, and proofs were translated into Lean 4, together with mathematical clarifications and constructive counterexamples documented in `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this adaptation constitutes or implies permission or endorsement by the original authors or licensors.
