# Inference Privacy: Properties and Mechanisms (`arXiv:2411.18746v1`)

This directory contains the Lean 4 formalization of **Fengwei Tian and Ravi Tandon**,
*Inference Privacy: Properties and Mechanisms* (`arXiv:2411.18746v1`), proved under standard Lean
axioms inside `namespace Papers.arxiv_2411_18746`.

## Formalization Notes

- **Title**: *Inference Privacy: Properties and Mechanisms*
- **Authors**: Fengwei Tian, Ravi Tandon
- **Formalized Version**: `arXiv:2411.18746v1`

---

### 1. Small-$\varepsilon$ Regime Requirement for the Dwork–Roth Variance Formula in Theorems 2 and 3

#### Source Location (`arXiv:2411.18746v1`)

- Section IV, Definition 4 (*Gauss-Output Mechanism for $\{(\varepsilon, \delta), \alpha\}$ IP*,
  `main.tex` lines 374–380) and Theorem 2 (`main.tex` lines 384–386), together with Appendix F
  (*Proof of Theorem 2*, `main.tex` lines 785–871, specifically line 861).
- Section IV, Definition 5 (*Gauss-Input Mechanism for $\{(\varepsilon, \delta), \alpha\}$ IP*,
  `main.tex` lines 414–422) and Theorem 3 (`main.tex` lines 427–429), together with Appendix G
  (*Proof of Theorem 3*, `main.tex` lines 873–967, specifically line 956).

#### Note

In Definition 4 and Appendix F (line 861), the coordinatewise Gaussian noise variance is defined as
$$\sigma^2 = 2 \ln\left(\frac{1.25}{\delta}\right) \frac{(\alpha \mu_C)^2}{\varepsilon^2},$$
and in Definition 5 and Appendix G (line 956) as
$$\sigma^2 = 2 \ln\left(\frac{1.25}{\delta}\right) \frac{\alpha^2}{\varepsilon^2}.$$
Theorem 2 and Theorem 3 state that the resulting mechanisms satisfy $\{(\varepsilon, \delta),
\alpha\}$ Inference Privacy without restricting $\varepsilon$ to the small-$\varepsilon$ regime
$\varepsilon \in (0, 1]$ (and in Section V, line 496 and Figures 3–5, this formula is applied for
$\varepsilon$ up to $5.0$, and in Figure 6 [the accuracy comparison table in Section V, line 505]
up to $\varepsilon = 10$).

This variance calibration is adapted from the classical Gaussian mechanism bound of Dwork and Roth
(*The Algorithmic Foundations of Differential Privacy*, 2014, Appendix A, Theorem A.1), where the
closed-form factor $\sqrt{2 \ln(1.25 / \delta)} / \varepsilon$ relies on $\varepsilon \in (0, 1)$.
Specifically, with $c = \sqrt{2 \ln(1.25 / \delta)}$ and $\sigma = c \alpha \mu_C / \varepsilon$,
the standardized privacy-loss tail threshold in Appendix F (equation (53), line 855) and Appendix G
(equation (70), line 950) is
$$t = \frac{\sigma \varepsilon}{\alpha \mu_C} - \frac{\alpha \mu_C}{2\sigma} = c - \frac{\varepsilon}{2 c}.$$
As $\varepsilon$ increases for a fixed $\delta \in (0, 1)$, $\sigma$ scales as $O(1 / \varepsilon)$,
so for two inputs at distance $\alpha$ whose outputs differ by $\Delta = \alpha \mu_C > 0$, the half-space event
$S = \{y \mid \langle y - C(x_a), \Delta \rangle > 0\}$ has probability $1 / 2$ under $M_{\mathrm{Go}}(x_a)$
while its probability under $M_{\mathrm{Go}}(x_b)$ is $Q(\Delta / \sigma) = Q(\varepsilon / c) \le
\frac{1}{2} \exp(-\varepsilon^2 / (2 c^2))$. Since $e^\varepsilon \exp(-\varepsilon^2 / (2 c^2))$
decays quadratically in $\varepsilon$, the privacy inequality
$\Pr[M(x_a) \in S] \le e^\varepsilon \Pr[M(x_b) \in S] + \delta$ fails for large $\varepsilon$
whenever $\delta < 1 / 2$.

#### Lean 4 Counterexample on Genuine Carriers

In `Papers/arxiv_2411_18746/GaussianInput.lean`:

- `Papers.arxiv_2411_18746.globalLipschitzConst_id_fin1`
- `Papers.arxiv_2411_18746.not_isApproxInferencePrivate_gaussOutputMechanism_large_eps`
- `Papers.arxiv_2411_18746.not_isApproxInferencePrivate_gaussInputMechanism_large_eps`

Both counterexamples are instantiated on the canonical Euclidean carrier
`EuclideanSpace ℝ (Fin 1)` with the identity classifier $C = \mathrm{id}$ (certified to have exact
$\ell_2$ global Lipschitz constant $\mu_C = 1 > 0$), radius $\alpha = 1 > 0$,
$\delta = 1 / 4 \in (0, 1)$, and $\varepsilon = 10 > 0$, showing that at $x_a = 1$, $x_b = 0$
($\Vert x_a - x_b\Vert_2 = 1 \le \alpha$) and the half-line $S = \{y \mid 1 < y\,0\}$,
$$\Pr[M_{\mathrm{Go}}(x_a) \in S] = \frac{1}{2} > e^{10} \Pr[M_{\mathrm{Go}}(x_b) \in S] + \frac{1}{4}.$$

#### Sharp Amended Statements

In `Papers/arxiv_2411_18746/GaussianOutput.lean` and `Papers/arxiv_2411_18746/GaussianInput.lean`,
we prove both:

1. **General tail-calibrated Theorem 2 and Theorem 3 for arbitrary $\varepsilon \ge 0$ and
   $\sigma > 0$** (`isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le`,
   `isApproxInferencePrivate_gaussOutputScale_of_two_mul_gaussianQ_le`,
   `isApproxInferencePrivate_gaussInputScale_of_gaussianQ_le`,
   `isApproxInferencePrivate_gaussInputScale_of_two_mul_gaussianQ_le`): whenever
   $\mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\alpha \mu_C} -
   \frac{\alpha \mu_C}{2\sigma}\bigr) \le \delta$ (or its two-sided strengthening
   $2\,\mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\alpha \mu_C} -
   \frac{\alpha \mu_C}{2\sigma}\bigr) \le \delta$), the Gaussian output and input perturbation
   mechanisms satisfy $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy.
2. **Dwork–Roth closed-form variance guarantee on the full classical regime $\varepsilon \in (0, 1]$
   and $\delta \in (0, 1)$**:
   - `Papers.arxiv_2411_18746.gaussianQ_gaussOutputScale_le_delta`
   - `Papers.arxiv_2411_18746.gaussianQ_gaussOutputScale_le_delta_of_le_one`
   - `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputMechanism`
   - `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputPiMechanism`
   - `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputPerturbation`
   - `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussInputMechanism`

---

### 2. Comparison of $\ell_2$ and $\ell_1$ Global Lipschitz Constants in Section IV

#### Source Location (`arXiv:2411.18746v1`)

- Section IV, motivational paragraph before Definition 4 (`main.tex` line 370):
  *"Given the [sic] that $\ell_2$ global Lipschitz constant is always smaller or equal to the
  $\ell_1$ global Lipschitz constant, we anticipate experiencing less distortion in $M(x)$."*

#### Note

While the $\ell_2$ norm of any vector satisfies $\Vert v \Vert_2 \le \Vert v \Vert_1$, the global
$\ell_p$ Lipschitz constant of $C : \mathbb{R}^d \to \mathbb{R}^k$ is a *ratio* of norms
(Section IV, equation (8), `main.tex` line 335):
$$\mu_{C,p} = \sup_{x \neq x'} \frac{\Vert C(x) - C(x') \Vert_p}{\Vert x - x' \Vert_p}.$$
Passing from $p = 1$ to $p = 2$ shrinks both the numerator and the denominator, so $\mu_{C,2}$ need
not be less than or equal to $\mu_{C,1}$. For example, for the linear functional
$C : \mathbb{R}^2 \to \mathbb{R}^1$ given by $C(x_0, x_1) = (x_0 + x_1)$,
$$\mu_{C,1} = \sup_{x \neq 0} \frac{|x_0 + x_1|}{|x_0| + |x_1|} = 1, \qquad
  \mu_{C,2} = \sup_{x \neq 0} \frac{|x_0 + x_1|}{\sqrt{x_0^2 + x_1^2}} = \sqrt{2} > 1.$$
Because this prose remark is motivational only and is not used in the proofs of Theorems 1–3, all
numbered definitions, propositions, and theorems of the paper remain unaffected.

#### Lean 4 Counterexample on Genuine Carriers

In `Papers/arxiv_2411_18746/LaplaceMechanism.lean`:

- `Papers.arxiv_2411_18746.exists_globalLipschitzConst_l2_gt_l1`

This theorem constructs $f : (\mathrm{Fin}\,2 \to \mathbb{R}) \to (\mathrm{Fin}\,1 \to \mathbb{R})$,
$f(x_0, x_1) = (x_0 + x_1)$, on the canonical $\ell_1$ and $\ell_2$ spaces
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)` and `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` and proves under standard Lean axioms
that $\mu_{C,1} = 1$, $\mu_{C,2} = \sqrt{2}$, and $\mu_{C,1} < \mu_{C,2}$.

## Source & Attribution

- **Title**: *Inference Privacy: Properties and Mechanisms*
- **Author(s)**: Fengwei Tian, Ravi Tandon
- **Copyright**: Copyright © 2024 Fengwei Tian, Ravi Tandon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.18746 (`arXiv:2411.18746v1`); arXiv cs.CR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, remarks, propositions, theorems, and appendix proofs of
`arXiv:2411.18746v1` (Sections II–IV, the mathematical ratio-invariance and hybrid split-model
claims of Sections V–VI, and Appendices A–G) are formalized on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero custom axioms and zero `sorry`s. Empirical CIFAR-10 and CIFAR-100 classification accuracy
plots in Section V are experimental evaluations rather than mathematical theorems; the analytical
$\alpha / \varepsilon$ variance-invariance claim explaining Figure 6 (the accuracy comparison
table in Section V, lines 505–509) is formalized in `GaussianInput.lean` and
`LaplaceMechanism.lean`.

For Theorems 2 and 3 (the Gauss-Output and Gauss-Input mechanisms using the Dwork–Roth variance
formula $\sigma^2 = 2 \ln(1.25 / \delta) (\alpha \mu_C)^2 / \varepsilon^2$), we formalize both the
general Gaussian tail-calibrated privacy guarantee for arbitrary $\varepsilon \ge 0, \sigma > 0$ and
the closed-form Dwork–Roth variance guarantee on the full classical small-$\varepsilon$ regime
$\varepsilon \in (0, 1], \delta \in (0, 1)$, together with a counterexample demonstrating that an
upper bound on $\varepsilon$ is necessary, as well as a counterexample to the Section IV prose
claim (`main.tex` line 370) comparing $\ell_2$ and $\ell_1$ global Lipschitz constants; see
`## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2411_18746/Defs.lean`: Section II — closed metric and $\ell_p$ balls (equations
  (1)–(2)), pure $\{\varepsilon, \alpha\}$ Inference Privacy (Definition 1),
  approximate $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy (Definition 2),
  parameter monotonicity, and formal comparisons with canonical Local Differential Privacy
  (`InformationTheory.IsMeasureLocalDP`, Remark 1) and Metric Differential Privacy (Remark 3).
- `Papers/arxiv_2411_18746/Properties.lean`: Section III & Appendices A–C — Proposition 1
  (deterministic measurable and Markov-kernel post-processing), Proposition 2 (binary and $m$-fold
  basic composition of independent mechanisms via
  `PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition`), and Proposition 3
  ($\ell_p$ block-partition norm decomposition and parallel composition on disjoint input
  partitions).
- `Papers/arxiv_2411_18746/Chaining.lean`: Section III & Appendix D — Proposition 4 (collinear
  geodesic segment construction, distance identities (25)–(30), geometric-series evaluation, and
  chaining property in normed and Euclidean $\ell_p$ spaces).
- `Papers/arxiv_2411_18746/LaplaceMechanism.lean`: Section IV, Section V, Section VI.c & Appendix E
  — global $\ell_p$ Lipschitz constant and upper-bound predicate (equation (8)), counterexample
  to the Section IV $\ell_2 \le \ell_1$ Lipschitz remark (line 370), Definition 3 (Lap-Output
  mechanism, equation (9)), Theorem 1, $\alpha / \varepsilon$ scale invariance, hybrid split-model
  post-processing guarantee, and intended-domain non-vacuity witness.
- `Papers/arxiv_2411_18746/GaussianOutput.lean`: Section IV & Appendix F — Gaussian privacy-loss
  log-likelihood ratio decomposition, inner-product projection law, tail probability formula in
  terms of `ProbabilityTheory.gaussianQ`, Definition 4 (Gauss-Output mechanism, equation (10)),
  and Theorem 2 on the full classical Dwork–Roth regime $\varepsilon \in (0, 1], \delta \in (0, 1)$.
- `Papers/arxiv_2411_18746/GaussianInput.lean`: Section IV, Section V, Section VI.c & Appendix G —
  Definition 5 (Gauss-Input mechanism, equation (13)), post-processing factorization through the
  $1$-Lipschitz identity map, Theorem 3, Section V $\alpha / \varepsilon$ ratio invariance and
  Figure 6 (accuracy comparison table) parameter equivalence, Section VI.c hybrid split-model
  guarantee, intended-domain witnesses, and the $\varepsilon > 1$ counterexample for the
  unqualified Dwork–Roth variance formula.
- `Papers/arxiv_2411_18746.lean`: top-level umbrella module re-exporting all submodules.

## Mathematical Fidelity Table

| Source Item | Source Location | Lean Declaration | Module | Status | Carriers | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Closed metric ball $B(x, \alpha)$ & $\ell_p$ ball $B_p(x, \alpha)$ | Section II, Eqs. (1)–(2) (lines 126–132) | `metricClosedBall`, `mem_metricClosedBall_iff`, `lpClosedBall`, `mem_lpClosedBall_iff` | `Papers.arxiv_2411_18746.Defs` | Verified | `PseudoMetricSpace X`, `PiLp p (fun _ : ι ↦ ℝ)`, `Metric.closedBall` | Includes radius monotonicity |
| Definition 1: Pure $\{\varepsilon, \alpha\}$ Inference Privacy | Section II, Def. 1, Eq. (3) (lines 142–149) | `IsPureInferencePrivate`, `isPureInferencePrivate_iff_forall_measureReal` | `Papers.arxiv_2411_18746.Defs` | Verified | `PseudoMetricSpace X`, `Measure Y`, `InformationTheory.IsApproxIndistinguishable` | Finiteness guards `Measure.real` |
| Definition 2: Approximate $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy | Section II, Def. 2, Eq. (4) (lines 153–162) | `IsApproxInferencePrivate`, `isApproxInferencePrivate_iff_forall_measureReal`, `isPureInferencePrivate_iff_isApproxInferencePrivate_zero` | `Papers.arxiv_2411_18746.Defs` | Verified | `PseudoMetricSpace X`, `Measure Y`, `InformationTheory.IsApproxIndistinguishable` | Includes $\delta = 0$ equivalence and monotonicity |
| Remark 1: Comparison with Local Differential Privacy | Section II, Remark 1, Eq. (5) (lines 164–177) | `InformationTheory.IsMeasureLocalDP`, `isMeasureLocalDP_iff_forall_measureReal`, `isApproxInferencePrivate_of_isMeasureLocalDP`, `isMeasureLocalDP_iff_forall_isApproxInferencePrivate`, `isApproxInferencePrivate_iff_isMeasureLocalDP_of_dist_le` | `Papers.arxiv_2411_18746.Defs` | Verified | `PseudoMetricSpace X`, `Measure Y`, `InformationTheory.IsMeasureLocalDP` | Reuses canonical LDP carrier; proves LDP $\iff \forall \alpha \ge 0$, IP and bounded-diameter equivalence |
| Remark 3: Comparison with Metric Differential Privacy | Section II, Remark 3, Eq. (6) (lines 189–198) | `IsMetricDifferentiallyPrivate`, `IsMetricDifferentiallyPrivate.isApproxInferencePrivate`, `IsMetricDifferentiallyPrivate.isApproxIndistinguishable_of_dist_eq_one` | `Papers.arxiv_2411_18746.Defs` | Verified | `PseudoMetricSpace X`, `Measure Y` | Proves $d_{\mathcal{X}}$-privacy implies $\{(\varepsilon \alpha, \delta), \alpha\}$ IP |
| Proposition 1: Post-Processing Property of IP Mechanisms | Section III, Prop. 1 & Appendix A, Eqs. (14)–(17) (lines 229–235, 549–575) | `IsApproxInferencePrivate.map`, `IsPureInferencePrivate.map`, `isApproxIndistinguishable_bind_kernel`, `IsApproxInferencePrivate.bind_kernel`, `IsPureInferencePrivate.bind_kernel` | `Papers.arxiv_2411_18746.Properties` | Verified | `Measure.map`, `ProbabilityTheory.Kernel`, `Measure.bind` | Both deterministic measurable maps and Markov kernels |
| Proposition 2: Basic Composition of Independent IP Mechanisms | Section III, Prop. 2 & Appendix B, Eqs. (18)–(20) (lines 245–250, 577–607) | `measureReal_pi_univ_pi_le`, `IsApproxInferencePrivate.basicComposition_prod`, `isApproxInferencePrivate_basicComposition`, `isApproxInferencePrivate_basicComposition_inf'` | `Papers.arxiv_2411_18746.Properties` | Verified | `Measure.prod`, `Measure.pi`, `Finset.inf'`, `InformationTheory.IsApproxIndistinguishable.pi_of_isProbabilityMeasure` | Proved across all measurable product events and product rectangles |
| Proposition 3: Parallel Composition of Independent IP Mechanisms | Section III, Prop. 3 & Appendix C, Eqs. (21)–(24) (lines 260–266, 609–647) | `lp_block_dist_eq_rpow_sum`, `lp_block_norm_eq_rpow_sum`, `dist_apply_le_of_piLp`, `isApproxInferencePrivate_parallelComposition`, `isApproxInferencePrivate_parallelComposition_inf'`, `isApproxInferencePrivate_parallelComposition_curry` | `Papers.arxiv_2411_18746.Properties` | Verified | `PiLp p (fun i : ι ↦ PiLp p (fun _ : κ i ↦ ℝ))`, `PiLp p (fun _ : (i : ι) × κ i ↦ ℝ)`, `Measure.pi` | Proves $\ell_p$ block-norm decomposition (21)–(23) and parallel composition |
| Proposition 4: Chaining Property of IP Mechanism in Euclidean $p$-Space | Section III, Prop. 4 & Appendix D, Eqs. (25)–(33) (lines 291–295, 649–730) | `chainingPoint`, `norm_sub_chainingPoint`, `norm_chainingPoint_sub_succ`, `norm_add_norm_chainingPoint_eq`, `norm_chainingPoint_last_sub_le`, `sum_exp_mul_range`, `IsApproxInferencePrivate.chaining_geomSum`, `IsApproxInferencePrivate.chaining`, `IsApproxInferencePrivate.chaining_intCeil`, `isApproxInferencePrivate_chaining_piLp` | `Papers.arxiv_2411_18746.Chaining` | Verified | `NormedSpace ℝ E`, `PiLp p (fun _ : ι ↦ ℝ)`, `Nat.ceil`, `Int.ceil` | Formalizes collinear geodesic points $u_1, \dots, u_{h-1}$ and geometric sum |
| Global $\ell_p$ Lipschitz Constant $\mu_C$ & $\ell_2$ vs. $\ell_1$ Comparison | Section IV, Eq. (8) & line 370 (lines 332–345, 370) | `IsGlobalLpLipschitz`, `globalLipschitzConst`, `IsGlobalLpLipschitz.lipschitzWith`, `IsGlobalLpLipschitz.div_norm_sub_le`, `isGlobalLpLipschitz_id`, `IsGlobalLpLipschitz.comp`, `isGlobalLpLipschitz_of_globalLipschitzConst_le`, `globalLipschitzConst_eq_of_isGlobalLpLipschitz`, `exists_globalLipschitzConst_l2_gt_l1` | `Papers.arxiv_2411_18746.LaplaceMechanism` | Verified | `SeminormedAddCommGroup`, `NormedAddCommGroup`, `LipschitzWith`, `PiLp` | Connects difference-quotient supremum to `LipschitzWith` and refutes line 370 ($\mu_{C,2} \le \mu_{C,1}$); see `## Formalization Notes` |
| Definition 3 & Theorem 1: Lap-Output Mechanism for $\{(\varepsilon, 0), \alpha\}$ IP | Section IV, Def. 3, Eq. (9), Thm. 1 & Appendix E, Eqs. (34)–(40) (lines 350–364, 732–782) | `lapOutputScale`, `lapOutputPiMechanism`, `lapOutputMechanism`, `prod_laplacePDFReal_zero_eq`, `abs_sub_sub_abs_sub_le`, `sum_abs_sub_le_mul_of_isGlobalLpLipschitz`, `prod_laplacePDFReal_le_exp_mul`, `isPureInferencePrivate_lapOutputMechanism`, `isApproxInferencePrivate_lapOutputMechanism` | `Papers.arxiv_2411_18746.LaplaceMechanism` | Verified | `PiLp 1`, `InformationTheory.laplacePiMeasure`, `TauCeti.Probability.laplacePDFReal` | Includes Appendix E product density ratio proof and witness |
| Definition 4 & Theorem 2: Gauss-Output Mechanism for $\{(\varepsilon, \delta), \alpha\}$ IP | Section IV, Def. 4, Eq. (10), Thm. 2 & Appendix F, Eqs. (41)–(55) (lines 374–386, 785–871) | `gaussOutputVariance`, `gaussOutputScale`, `gaussOutputMechanism`, `gaussOutputPiMechanism`, `stdGaussian_log_density_ratio_eq`, `stdGaussian_map_inner_right`, `stdGaussian_measureReal_privacyLoss_gt`, `isApproxIndistinguishable_map_add_smul_stdGaussian`, `isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le`, `isApproxInferencePrivate_gaussOutputMechanism`, `isApproxInferencePrivate_gaussOutputPiMechanism` | `Papers.arxiv_2411_18746.GaussianOutput` | Verified | `EuclideanSpace ℝ ι`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianQ` | General tail-calibrated bound + Dwork–Roth bound on full $\varepsilon \in (0, 1], \delta \in (0, 1)$; see `## Formalization Notes` |
| Definition 5 & Theorem 3: Gauss-Input Mechanism for $\{(\varepsilon, \delta), \alpha\}$ IP | Section IV, Def. 5, Eqs. (11)–(13), Thm. 3, Remark 10 & Appendix G, Eqs. (56)–(72) (lines 395–437, 873–967) | `gaussInputVariance`, `gaussInputScale`, `gaussInputPerturbation`, `gaussInputMechanism`, `gaussInputMechanism_eq_map_gaussOutputMechanism_id`, `isApproxInferencePrivate_gaussInputScale_of_gaussianQ_le`, `isApproxInferencePrivate_gaussInputPerturbation`, `isApproxInferencePrivate_gaussInputMechanism` | `Papers.arxiv_2411_18746.GaussianInput` | Verified | `EuclideanSpace ℝ ι₁`, `MeasurableSpace Y`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.gaussianQ` | Universal over arbitrary measurable models $C$ without Lipschitz constraint; see `## Formalization Notes` |
| Section V $\alpha / \varepsilon$ Ratio Invariance & Section VI.c Hybrid Split Models | Section V (lines 505–509) & Section VI.c (line 538) | `lapOutputMechanism_scale_invariant`, `gaussOutputMechanism_scale_invariant`, `gaussInputMechanism_scale_invariant`, `gaussOutputMechanism_table1_param_eq`, `isPureInferencePrivate_hybridLapOutput`, `isApproxInferencePrivate_hybridGaussOutput` | `Papers.arxiv_2411_18746.LaplaceMechanism`, `Papers.arxiv_2411_18746.GaussianInput` | Verified | `PiLp 1`, `EuclideanSpace ℝ ι`, `Measure.map` | Proves $(\alpha, \varepsilon) \mapsto (c \alpha, c \varepsilon)$ invariance and hybrid split-model privacy |
