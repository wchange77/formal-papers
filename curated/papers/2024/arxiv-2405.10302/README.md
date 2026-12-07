# Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift (`arXiv:2405.10302v1`)

Lean 4 formalization of the mathematical definitions, optimization problems, algorithms, remarks,
lemmas, and theorems of Jiawei Ge, Debarghya Mukherjee, and Jianqing Fan, *Optimal Aggregation of
Prediction Intervals under Unsupervised Domain Shift* (`arXiv:2405.10302v1`).

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing Jiawei Ge, Debarghya
Mukherjee, and Jianqing Fan, *Optimal Aggregation of Prediction Intervals under Unsupervised Domain
Shift* (`arXiv:2405.10302v1`). All counterexamples and amended statements are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2405_10302`.

---

### 1. Theorem 2 (`Density_ratio_3.tex:134-142`, `Appendix.tex:265-318`, `arXiv:2405.10302v1`)

#### Source statement and proof steps
Theorem 2 (`Density_ratio_3.tex:134-142`) states that for the prediction
interval produced by Algorithm 1 under sample
splitting ($|\mathcal{D}_{S,1}| = |\mathcal{D}_{S,2}| = n_S / 2$), with probability greater than
$1 - 2 e^{-t}$,
$$\left|\mathbb{P}_T\left(Y^2 > \hat{\lambda}(\alpha)\hat{f}_{\mathrm{init}}(X) \,\middle|\, \mathcal{D}_S \cup \mathcal{D}_T\right) - \alpha\right| \le \mathbb{E}_S\left[\left|\hat{w}(X) - w(X)\right|\right] + (2W + W')\sqrt{\frac{t}{2 n_S}} + \sqrt{\frac{C}{n_S}}.$$
In the proof (`Appendix.tex:284`), the empirical calibration risk
$\hat{F}(\lambda) := \frac{1}{n_S / 2}\sum_{i \in \mathcal{D}_{S,2}} \hat{w}(X_i)\mathbf{1}\{Y_i^2 > \lambda \hat{f}_{\mathrm{init}}(X_i)\}$
is sandwiched at $\lambda^* = \hat{\lambda}(\alpha)$ via $\alpha - \frac{1}{n_S / 2} \le \hat{F}(\lambda^*) \le \alpha$, and Hoeffding's inequality on $\mathcal{D}_{S,2}$ gives $(2W + W')\sqrt{t / n_S}$ (`Appendix.tex:315`).

#### Discrepancies
1. **Conditional atomlessness of squared residuals**: If $(Y - m_0(X))^2 \mid X$ has atoms, distinct calibration points in $\mathcal{D}_{S,2}$ can share the same critical ratio $(Y_i - m_0(X_i))^2 / \hat{f}_{\mathrm{init}}(X_i)$ with positive probability, causing $\hat{F}(\lambda)$ to jump across $\alpha$ by $O(1)$ rather than $O(1 / n_S)$.
2. **Weighted calibration step size $W' / (n_S / 2)$**: Even when all critical ratios in $\mathcal{D}_{S,2}$ are distinct, each summand in the Step 2 empirical risk carries weight $\hat{w}(X_i) \in [0, W']$, so the single-point jump at $\lambda^*$ has size up to $W' / (n_S / 2)$ rather than $1 / (n_S / 2)$.
3. **Half-sample Hoeffding exponent $\sqrt{t / n_S}$ vs. $\sqrt{t / (2 n_S)}$**: Applying Hoeffding's inequality on the half-sample $\mathcal{D}_{S,2}$ of size $m = n_S / 2$ gives $\sqrt{t / (2 m)} = \sqrt{t / n_S}$ as derived in `Appendix.tex:315`, which equals $\sqrt{2}\,\sqrt{t / (2 n_S)}$ rather than $\sqrt{t / (2 n_S)}$ as printed in `Density_ratio_3.tex:139`.

#### Machine-checked counterexamples (`Papers/arxiv-2405.10302/Counterexamples.lean`)
- `Papers.arxiv_2405_10302.erratum_PI_coverage_atomic_jump`: for $P_S = P_T = \delta_{(0, 1)}$, $w_0 = \hat{w} \equiv 1$ ($W = W' = 1$), $m_0 \equiv 0$, $\hat{f}_{\mathrm{init}} \equiv 1$, and $\alpha = 1/2$, we have $\hat{\lambda}(\alpha) = 1$ and $|\mathbb{P}_T(Y^2 > \hat{\lambda}(\alpha)\hat{f}_{\mathrm{init}}(X)) - \alpha| = 1/2$ with probability $1$ for every $m \ge 1$ ($n_S = 2m$).
- `Papers.arxiv_2405_10302.erratum_PI_coverage_jump_needs_W_prime`: on a tie-free calibration sample of size $m = 2$ with $0 \le \hat{w} \le W' = 10$ and $\alpha = 3/4$, $\hat{F}(\hat{\lambda}(\alpha)) = 0 < 1/4 = \alpha - 1/m$, whereas $\alpha - W'/m \le \hat{F}(\hat{\lambda}(\alpha))$ holds.
- `Papers.arxiv_2405_10302.erratum_half_sample_hoeffding_exponent`: for $n_S = 2m$ with $m \ge 1$ and $t > 0$, $\sqrt{t / (2 n_S)} < \sqrt{t / (2 m)} = \sqrt{t / n_S} = \sqrt{2}\,\sqrt{t / (2 n_S)}$.

#### Formalization (`Papers/arxiv-2405.10302/DensityRatioCoverage.lean`)
Assuming conditional atomlessness of $(Y - m_0(X))^2$ (`∀ᵐ x ∂P_S.map Prod.fst, ∀ c ≥ 0, κ x {y | (y - m₀ x)^2 = c} = 0`, implying almost-surely distinct ratios via `ae_no_ties_div`) and $\hat{f}_{\mathrm{init}} > 0$, `alg1Shrinkage_empirical_sandwich` proves $\hat{\lambda}(\alpha) = 0 \lor \alpha - W'/m \le \hat{F}(\hat{\lambda}(\alpha)) \le \alpha$ (where $\hat{\lambda}(\alpha) = 0$ can occur when $\hat{F}(0) \le \alpha$), and `thm_PI_coverage_cond`, `thm_PI_coverage_joint`, and `thm_PI_coverage_predInterval` establish the high-probability coverage bound with explicit terms $\mathbb{E}_S|\hat{w} - w_0| + (2W + W')\sqrt{t / (2m)} + W'/m + \sqrt{2(96 W)^2 / (2m)} = \mathbb{E}_S|\hat{w} - w_0| + (2W + W')\sqrt{t / n_S} + 96 W / \sqrt{m} + W'/m$.

---

### 2. Lemma 2 (`OT_2.tex:92-104`, `Appendix.tex:383-423`, `arXiv:2405.10302v1`)

#### Source statement and proof steps
Lemma 2 (`OT_2.tex:92-104`) bounds $p_{n_S} := \mathbb{P}_S(Y^2 \ge \hat{f}_{\mathrm{init}}(X) + \delta \mid \mathcal{D}_{S,1}, \mathcal{D}_T)$ with probability at least $1 - e^{-t}$ and states
$$\mathbb{P}\left(\hat{\lambda}(\alpha) > 1 \,\middle|\, \mathcal{D}_{S,1}, \mathcal{D}_T\right) \le \exp\left(-\frac{(\alpha - p_{n_S})^2 n_S}{6 p_{n_S}}\right).$$
In `Appendix.tex:400-404`, the bound is obtained by applying the multiplicative Binomial Chernoff inequality $\mathbb{P}(\mathrm{Bin}(m, p) \ge (1 + \delta_{\mathrm{rel}}) m p) \le \exp(-\delta_{\mathrm{rel}}^2 m p / 3)$ on $m = n_S / 2$ calibration draws with $\delta_{\mathrm{rel}} = (\alpha - p_{n_S}) / p_{n_S}$.

#### Discrepancies
The quadratic Chernoff exponent $\delta_{\mathrm{rel}}^2 m p / 3 = (\alpha - p_{n_S})^2 n_S / (6 p_{n_S})$ requires $0 < \delta_{\mathrm{rel}} \le 1$, i.e., the moderate-deviation regime $p_{n_S} < \alpha \le 2 p_{n_S}$:
1. When $p_{n_S} \ge \alpha$, the upper-tail event is no longer a right-tail deviation above the mean, and $\mathbb{P}(\hat{\lambda}(\alpha) > 1 \mid \mathcal{D}_{S,1}, \mathcal{D}_T)$ can equal $1$ while $\exp(-(\alpha - p_{n_S})^2 n_S / (6 p_{n_S})) < 1$ whenever $p_{n_S} > \alpha$.
2. When $0 < 2 p_{n_S} < \alpha$ (which holds for fixed $\alpha \in (0, 1)$ once $p_{n_S} \to 0$ as $n_S \to \infty$), $\delta_{\mathrm{rel}} > 1$ lies in the large-deviation regime where the multiplicative Chernoff/Bernstein exponent has denominator $2 + \frac{2}{3}\delta_{\mathrm{rel}} = (4 p_{n_S} + 2\alpha)/(3 p_{n_S})$ rather than $3$, and $\exp(-(\alpha - p_{n_S})^2 n_S / (6 p_{n_S}))$ strictly underestimates the true Binomial probability.

#### Machine-checked counterexamples (`Papers/arxiv-2405.10302/Counterexamples.lean`)
- `Papers.arxiv_2405_10302.erratum_lambda_less_1_p_ge_alpha`: for $m = 1$ ($n_S = 2$), $P_S = \delta_{(0, 2)}$, $\hat{f}_{\mathrm{init}} \equiv 0$, $\delta = 1$, and $\alpha = 1/2$, we have $p_{n_S} = 1 > \alpha$ and $\mathbb{P}(\hat{\lambda}(\alpha) > 1) = 1 > \exp(-(\alpha - p_{n_S})^2 n_S / (6 p_{n_S}))$.
- `Papers.arxiv_2405_10302.erratum_lambda_less_1_large_deviation`: for $m = 1$ ($n_S = 2$), $P_S = \frac{1}{100}\delta_{(0, 2)} + \frac{99}{100}\delta_{(0, 0)}$, $\hat{f}_{\mathrm{init}} \equiv 0$, $\delta = 1$, and $\alpha = 1/2$, we have $0 < p_{n_S} = 1/100 < \alpha$ with $2 p_{n_S} < \alpha$, and $\exp(-(\alpha - p_{n_S})^2 n_S / (6 p_{n_S})) = \exp(-2401/300) < e^{-8} < 1/100 = \mathbb{P}(\hat{\lambda}(\alpha) > 1)$.

#### Formalization (`Papers/arxiv-2405.10302/OptimalTransport.lean`)
- `lem_lambda_less_1_tail_bound` and `lem_lambda_less_1_tail_bound_paper_form` prove the high-probability upper bound on $p_{n_S}$.
- `lem_lambda_less_1_cond_prob_paper` proves the exact $\exp(-(\alpha - p_{n_S})^2 n_S / (6 p_{n_S}))$ bound under $p_{n_S} < \alpha \le 2 p_{n_S}$.
- `lem_lambda_less_1_cond_prob_universal` and `lem_lambda_less_1_joint` prove the universal multiplicative Chernoff bound $\exp(-m(\alpha - p_{n_S})^2 / (2 p_{n_S} + \frac{2}{3}(\alpha - p_{n_S}))) = \exp(-(\alpha - p_{n_S})^2 n_S / ((8 p_{n_S} + 4\alpha)/3))$ valid for all $0 \le p_{n_S} < \alpha$ (including $p_{n_S} = 0$ and $2 p_{n_S} < \alpha$).

---

### 3. Theorem 4 (`OT_2.tex:111-125`, `Appendix.tex:499-565`, `arXiv:2405.10302v1`)

#### Source statement and proof steps
Theorem 4 (`OT_2.tex:111-125`) assumes that the conditional density $f_S(y \mid x)$ is uniformly bounded by $G$ and states that with probability greater than $1 - c n_S^{-10}$,
$$\left|\mathbb{P}_T\left(Y^2 \ge \hat{\lambda}(\alpha)\left(\hat{f}_{\mathrm{init}} \circ \hat{T}_0(X) + \delta\right) \,\middle|\, \mathcal{D}_S \cup \mathcal{D}_T\right) - \alpha\right| \le C\sqrt{\frac{\log n_S}{n_S}} + G L_{\mathcal{F}}\,\mathbb{E}_T\left[\left|\hat{T}_0(X) - T_0(X)\right|\right].$$
In the proof (`Appendix.tex:525, 562-565`), the empirical tail $\hat{G}(\lambda) := \frac{1}{n_S / 2}\sum_{i \in \mathcal{D}_{S,2}} \mathbf{1}\{Y_i^2 \ge \lambda(\hat{f}_{\mathrm{init}}(X_i) + \delta)\}$ is bounded by $\alpha - \frac{1}{n_S / 2} \le \hat{G}(\hat{\lambda}(\alpha)) \le \alpha$, and the transport-perturbation term $T_2$ bounds $|\mathbb{P}_T(Y^2 \ge \hat{\lambda}(\alpha)(\hat{f}_{\mathrm{init}}(\hat{T}_0(X)) + \delta)) - \mathbb{P}_T(Y^2 \ge \hat{\lambda}(\alpha)(\hat{f}_{\mathrm{init}}(T_0(X)) + \delta))|$ by $G L_{\mathcal{F}}\,\mathbb{E}_T|\hat{T}_0(X) - T_0(X)|$.

#### Discrepancies
1. **Lipschitz conditional CDF of $(Y - m_0(X))^2 \mid X$ vs. bounded density of $Y \mid X$**: Because $y \mapsto y^2$ has Jacobian derivative $2|y|$, a conditional density $f_S(y \mid x) \le G$ induces squared-response density $(f_S(\sqrt{u} \mid x) + f_S(-\sqrt{u} \mid x)) / (2\sqrt{u})$ on $u > 0$, which diverges as $u \downarrow 0$ whenever $f_S(0 \mid x) > 0$. Thus $u \mapsto \mathbb{P}_S(Y^2 \ge u \mid X = x)$ is $\frac{1}{2}$-Hölder rather than $G$-Lipschitz near $0$; `Appendix.tex:562, 565` uses $G$-Lipschitz continuity of the conditional CDF of $(Y - m_0(X))^2 \mid X$.
2. **Direction of the empirical Step 2 sandwich**: Because Step 2 of Algorithm 2 uses the non-strict indicator $\mathbf{1}\{Y_i^2 \ge \lambda(\hat{f}_{\mathrm{init}}(X_i) + \delta)\}$, $\lambda \mapsto \hat{G}(\lambda)$ is left-continuous rather than right-continuous, giving $\alpha \le \hat{G}(\hat{\lambda}(\alpha)) \le \alpha + \frac{1}{n_S / 2}$ on tie-free samples rather than $\alpha - \frac{1}{n_S / 2} \le \hat{G}(\hat{\lambda}(\alpha)) \le \alpha$ (leaving $|\hat{G}(\hat{\lambda}(\alpha)) - \alpha| \le \frac{1}{n_S / 2}$ unchanged).
3. **High-probability bound $\hat{\lambda}(\alpha) \le 1$ in $T_2$**: In `Appendix.tex:562-563`, the threshold difference is $\hat{\lambda}(\alpha)|\hat{f}_{\mathrm{init}}(\hat{T}_0(X)) - \hat{f}_{\mathrm{init}}(T_0(X))| \le \hat{\lambda}(\alpha) L_{\mathcal{F}} |\hat{T}_0(X) - T_0(X)|$; dropping $\hat{\lambda}(\alpha)$ requires intersecting with the high-probability event $\{\hat{\lambda}(\alpha) \le 1\}$ established in Lemma 2.

#### Machine-checked counterexamples (`Papers/arxiv-2405.10302/Counterexamples.lean`)
- `Papers.arxiv_2405_10302.erratum_OT_alpha_bounded_density_not_sq_lipschitz`: for $Y \sim \mathrm{Uniform}[-1/2, 1/2]$ (density $f_S(y \mid x) \le 1$), $\mathbb{P}(0 \le Y^2 < b) = 2\sqrt{b}$ for $b \in (0, 1/4]$, exceeding $1 \cdot (1/16 - 0)$ at $b = 1/16$ and giving a counterexample to `HasCondSqLipschitzCDF` for every $G \in \mathbb{R}$.
- `Papers.arxiv_2405_10302.erratum_OT_alpha_empirical_exceeds_alpha`: on the tie-free sample $\mathcal{D}_{S,2} = ((0, 1), (0, 2))$ ($m = 2$) with $m_0 \equiv 0$, $\hat{f}_{\mathrm{init}} \equiv 0$, $\delta = 1$, and $\alpha = 1/2$, we have $\hat{\lambda}(\alpha) = 1$ and $\hat{G}(\hat{\lambda}(\alpha)) = 1 = \alpha + 1/2 > \alpha$.
- `Papers.arxiv_2405_10302.erratum_OT_alpha_T2_needs_lambda_le_one`: on a continuous model satisfying `IsTransportShift` and `HasCondSqLipschitzCDF` with $G = 2$, $L_{\mathcal{F}} = 1$, $\delta = 1/16$, $T_0 \equiv 0$, and $\hat{T}_0 \equiv 1/16$, a draw with $\hat{\lambda}(\alpha) = 9 > 1$ yields $|\mathbb{P}_T(Y^2 \ge \hat{\lambda}(\alpha)(\hat{f}_{\mathrm{init}}(\hat{T}_0(X)) + \delta)) - \mathbb{P}_T(Y^2 \ge \hat{\lambda}(\alpha)(\hat{f}_{\mathrm{init}}(T_0(X)) + \delta))| = 1/2 > 1/8 = G L_{\mathcal{F}}\,\mathbb{E}_T|\hat{T}_0(X) - T_0(X)|$.

#### Formalization (`Papers/arxiv-2405.10302/OptimalTransport.lean`)
Using `HasCondSqLipschitzCDF` (which holds whenever $f_S(y \mid x) \le G |y - m_0(x)|$, instantiated on `witnessCondMeasure` in `IntendedDomainWitness.lean`) and `alg2Shrinkage_empirical_sandwich` ($\alpha \le \hat{G}(\hat{\lambda}(\alpha)) \le \alpha + 1/m$), `thm_OT_alpha_cond` proves the conditional coverage bound retaining $\hat{\lambda}(\alpha)$ in the transport term, while `thm_OT_alpha_cond_of_small_tail` and `thm_OT_alpha_joint` intersect with $\{\hat{\lambda}(\alpha) \le 1\}$ to yield the unscaled $G L_{\mathcal{F}}\,\mathbb{E}_T\,\mathrm{dist}(\hat{T}_0(X), T_0(X))$ bound with probability at least $1 - c n_S^{-10}$.

## Source & Attribution

- **Title**: *Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift*
- **Author(s)**: Jiawei Ge, Debarghya Mukherjee, Jianqing Fan
- **Copyright**: Copyright © 2024 Jiawei Ge, Debarghya Mukherjee, Jianqing Fan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10302 (`arXiv:2405.10302v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2405.10302v1` (latest version on arXiv).
- **Axioms**: Every theorem in `Papers.arxiv_2405_10302` depends solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses. In particular, the cited external source-domain width bound of Fan, Ge, and Mukherjee (2023, Theorem 3.5) used in the proof of Theorem 3 (`Appendix.tex:355-363`) is proved directly from first principles as `fan2023_step1_width_bound`.
- **Mathematical coverage**: Covers all compiled mathematical content in Sections 1–3 (`Preliminary.tex`, `Density_ratio_3.tex`, `OT_2.tex`) and Appendices A and B.1 (`Appendix.tex`). Sections 4 (`OT_2.tex:248-417`), B.2–B.3 (`Appendix.tex:597-628`), and C (`Additional_experiments.tex`) present empirical benchmark procedures and Monte Carlo simulation results on UCI and ETT datasets without additional mathematical propositions or theorems.
- **Statement discrepancies and formalization notes**:
  - Three theorem/lemma statement discrepancies (Theorem 2, Lemma 2, and Theorem 4) are documented with machine-checked counterexamples and amended statements in `## Formalization Notes` and `Counterexamples.lean`.
  - Under the standing squared-width convention $0 \le f \le B_{\mathcal{F}}$ (`Preliminary.tex:36-42`, where intervals have the form $[m_0(x) \pm \sqrt{f(x)}]$), `thm_width_known_mean_nonneg` proves Theorem 1 with the exact constant $2 B_{\mathcal{F}}\sqrt{t / (2 n_T)}$. For general signed classes $|f| \le B_{\mathcal{F}}$, `thm_width_known_mean_abs` establishes the bound with oscillation factor $4 B_{\mathcal{F}}$, and `erratum_width_signed_*` in `Counterexamples.lean` proves sharpness of $4 B_{\mathcal{F}}$ when nonnegativity is dropped.
  - In Lemma 1, `alg1_step1_hinge_target_bound` proves Step 1 (`Appendix.tex:84-173`) via scalar coordinatewise Ledoux–Talagrand contraction with Lipschitz constant $W / \delta$ rather than vector-valued contraction, eliminating the fourth-moment hypothesis $\mathbb{E}_S[Y^4] < \infty$ from Lemma 1.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2405_10302` and are re-exported by `Papers/arxiv-2405.10302.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2405.10302/Defs.lean` | Prediction-interval formulations, Rademacher complexity, `IsCovariateShift`, Algorithm 1, `IsTransportShift`, Algorithm 2, `modelAggClass`, and `HasCondSqLipschitzCDF` |
| `Papers/arxiv-2405.10302/RademacherAntitone.lean` | Hoeffding and oscillation-based PAC Rademacher bounds, half-sample complexity inequalities, coordinatewise Lipschitz contraction, and $O(M/\sqrt{m})$ Dudley bounds for antitone threshold classes |
| `Papers/arxiv-2405.10302/ShrinkageAndChernoff.lean` | Borel measurability of $\hat{\lambda}(\alpha)$, product conditioning, almost-sure tie avoidance, empirical shrinkage sandwiches, and Binomial Chernoff inequalities |
| `Papers/arxiv-2405.10302/DensityRatioWidth.lean` | Step 1 hinge recovery and positive-ratio remarks, Theorem 1, and the probabilistic-classification Bayes-odds identity |
| `Papers/arxiv-2405.10302/DensityRatioCoverage.lean` | Lemma 1 (finite-sample and asymptotic forms) and Theorem 2 |
| `Papers/arxiv-2405.10302/OptimalTransport.lean` | Model Aggregation LP equivalence, Remark 2, Theorem 3, Lemma 2, and Theorem 4 |
| `Papers/arxiv-2405.10302/Counterexamples.lean` | Machine-checked counterexamples for `## Formalization Notes` items and signed-class oscillation sharpness |
| `Papers/arxiv-2405.10302/IntendedDomainWitness.lean` | Continuous probability-measure models on $\mathbb{R} \times \mathbb{R}$ jointly inhabiting all assumptions and theorem hypotheses of Sections 2 and 3 |

## Source-to-Lean Correspondence

| Compiled source item (`arXiv:2405.10302v1`) | Lean declaration(s) in `Papers.arxiv_2405_10302` |
|:--- |:--- |
| Population interval problem (`Preliminary.tex:30-32`) | `IsPopIntervalOpt` |
| Symmetric squared-width reduction (`Preliminary.tex:39-42`) | `resSq`, `symmetricPredInterval`, `IsPopSqWidthOpt`, `symmetricPredInterval_coverage_iff` |
| Rademacher complexity definition (`Preliminary.tex:80-88`) | `paperRademacher`, `paperRademacher_eq_integral_expect` |
| Bounded density-ratio assumption (`Density_ratio_3.tex:11-14`) | `IsCovariateShift` (`.target_eq_withDensity`, `.integral_target_eq_integral_source_mul`, `.measureReal_target_eq_integral_source`) |
| Sample optimization & Algorithm 1 (`Density_ratio_3.tex:21-96`) | `IsDirectSampleOpt`, `IsAlg1UnpenalizedMinimizer`, `hingeLoss`, `hingeEmpRisk`, `IsAlg1Step1Minimizer`, `alg1ShrinkageLevel`, `alg1PredInterval`, `IsPopSqOracle` |
| Step 1 hinge recovery (`Density_ratio_3.tex:69`) & Remark (`Density_ratio_3.tex:148-150`) | `hingeEmpRisk_le_zero_implies_unpenalized_feasible`, `unpenalized_feasible_iff_forall_pos_shift_hingeEmpRisk_zero`, `tendsto_hingeEmpRisk_zero_iff_strict`, `alg1UnpenalizedMinimizer_of_pos_densityRatio`, `empiricalExpectation_le_of_all_source_feasible` |
| Theorem 1 & hinge tolerance lower bound (`Density_ratio_3.tex:100-118`, `Appendix.tex:8-69`) | `hingeToleranceLB`, `band_prob_le_of_density_le`, `alg1_oracle_feasible_prob`, `thm_width_known_mean_nonneg`, `thm_width_known_mean_abs` |
| Lemma 1 (`Density_ratio_3.tex:124-131`, `Appendix.tex:76-205`) | `alg1_step1_hinge_target_bound`, `lem_shrinkage_finite_sample`, `lem_shrinkage_joint_of_ae_feasible`, `lem_shrinkage_joint`, `lem_shrinkage_tendsto_one` |
| Theorem 2 (`Density_ratio_3.tex:134-142`, `Appendix.tex:265-318`) | `thm_PI_coverage_cond`, `thm_PI_coverage_joint`, `thm_PI_coverage_predInterval` |
| Measure-preserving transport assumption (`OT_2.tex:11-19`) | `IsTransportShift` (`.map_transport_prod_eq`, `.sharedCondLaw`, `.integral_comp_transport`, `.measureReal_comp_transport`) |
| Algorithm 2 (`OT_2.tex:25-48`) | `IsAlg2Step1Minimizer`, `alg2ShrinkageLevel`, `alg2PredInterval`, `otUpperSurrogate`, `transportMinWidth` |
| Remark 1 (Model aggregation, `OT_2.tex:52-60`) | `modelAggClass`, `isAlg2Step1Minimizer_modelAggClass_iff` |
| Theorem 3 (`OT_2.tex:72-84`, `Appendix.tex:321-377`) | `transportMinWidth_eq_source_sInf`, `fan2023_step1_width_bound`, `thm_width_OT`, `thm_width_OT_split` |
| Lemma 2 (`OT_2.tex:92-104`, `Appendix.tex:383-423`) | `lem_lambda_less_1_tail_bound`, `lem_lambda_less_1_tail_bound_paper_form`, `lem_lambda_less_1_cond_prob_paper`, `lem_lambda_less_1_cond_prob_universal`, `lem_lambda_less_1_joint` |
| Theorem 4 (`OT_2.tex:111-125`, `Appendix.tex:499-565`) | `HasCondSqLipschitzCDF`, `thm_OT_alpha_T1_bound`, `thm_OT_alpha_T2_bound`, `thm_OT_alpha_cond`, `thm_OT_alpha_cond_of_small_tail`, `thm_OT_alpha_joint` |
| Remark 2 (Measure-preserving transformation, `OT_2.tex:128-131`) | `rem_OT_map_nonunique` |
| Probabilistic-classification density ratio (`Appendix.tex:583-595`) | `probabilisticClassification_densityRatio_eq` |
| Continuous intended-domain non-vacuity witnesses | `witness_thm_width_known_mean`, `witness_lem_shrinkage_joint`, `witness_lem_shrinkage_tendsto_one`, `witness_thm_PI_coverage`, `witnessOT_not_isCovariateShift`, `witness_thm_width_OT`, `witness_lem_lambda_less_1_tail_bound`, `witness_thm_OT_alpha_joint` |
