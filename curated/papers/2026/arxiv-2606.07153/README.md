# No-Harm Physics-Informed Inverse Learning with Residual-Calibrated Uncertainty (`arXiv:2606.07153v1`)

Lean 4 formalization of Ronald Katende, *No-Harm Physics-Informed Inverse Learning with Residual-Calibrated Uncertainty* (`arXiv:2606.07153v1`, `arxiv_final_copy.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *No-Harm Physics-Informed Inverse Learning with Residual-Calibrated Uncertainty*
- **Author(s)**: Ronald Katende
- **Copyright**: Copyright © 2026 Ronald Katende (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07153 (`arXiv:2606.07153v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axiom footprint**: Every definition, lemma, proposition, theorem, and corollary in `Papers/arxiv_2606_07153/` is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms.
- **Canonical carriers**:
  - Abstract state, parameter, observation, interior-residual, and boundary/initial spaces use `SeminormedAddCommGroup` and `NormedAddCommGroup`.
  - The trainable parameter space `Θ` is modeled as a real Hilbert space (`[NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]`) with Fréchet `gradient` and stationary-set distance `Metric.infDist`.
  - Certified uncertainty sets are represented directly as `Metric.closedBall q (uncertaintyRadius ...)`.
  - Stochastic collocation residuals and concentration bounds use `MeasureTheory.Measure`, `IsProbabilityMeasure`, `MeasureTheory.Lp E 2 ν`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.cond`, and Hoeffding's inequality via `HasSubgaussianMGF`.
  - Linear PDE conditional stability is formalized for bounded linear forward operators `K : Eu ≃L[ℝ] Eu`, basis maps `Bbasis : Eq →L[ℝ] Eu`, and observation operators `H : Eu →L[ℝ] Ey`, with a concrete finite-dimensional witness built on `EuclideanSpace ℝ (Fin 2)` and `Matrix.dirichletLaplacian1D`.
- **Empirical experiments vs. mathematical theory**: All theoretical definitions, assumptions, theorems, propositions, corollaries, algorithmic selection rules, metric formulas, demonstrative accept/reject examples, linear PDE stability bounds, and joint non-degenerate intended-domain witnesses are formalized. The large-scale empirical numerical experiments in Section 8 and Appendix B (`arxiv_final_copy.tex:1222–1714, 2140–2218`; Monte Carlo sweeps, heat/tomography/nonlinear-elliptic PDE simulations, and CSV summary tables/plots) are empirical diagnostics rather than formal mathematical theorems and are not executed inside Lean.
- **Statement discrepancy in Corollary 4**: See [Formalization Notes](#formalization-notes) for the refuted conditional reading of Eq. (6.12) in Corollary 4 (`arxiv_final_copy.tex:1083–1131`), along with the formalized counterexample `stochastic_no_harm_rejected_cond_counterexample` and sharp repaired guarantees `stochastic_no_harm_selection_rejected_implication` and `stochastic_no_harm_selection_rejected_cond_bound`.

## Module Overview

| Source Section (`arxiv_final_copy.tex`) | Lean Module | Main Formalized Results |
| :--- | :--- | :--- |
| Sections 2–4 (Eqs. (2.3), (2.5), (3.1)–(3.6), (4.4)–(4.6), Defs. 1–2, Assump. 1, Thm. 1, Cor. 1; `arxiv_final_copy.tex:88–375`) | `Papers/arxiv_2606_07153/Residuals.lean` | `HasObservationNoise`, `dataResidual`, `pdeResidual`, `bcResidual`, `pinnLoss`, `optResidual`, `totalResidualCertificate`, `IsResidualCertified`, `HasConditionalStability`, `uncertaintyRadius`, `certifiedUncertaintySet`, `operationalRadius`, `residual_a_posteriori_error_bound`, `certified_containment` |
| Section 5 & Section 8.2 (Defs. 3–5, Thm. 2, Cor. 2, Alg. 1, Applications 1–2, Eqs. (8.5)–(8.8); `arxiv_final_copy.tex:378–770, 1331–1364`) | `Papers/arxiv_2606_07153/NoHarm.lean` | `NoHarmAccepts`, `IsCertificateValid`, `noHarmSelect`, `noHarmSelector`, `no_harm_certificate_dominance`, `no_harm_certificate_dominance_rejected`, `strict_no_harm_rule`, `deterministic_no_harm_dominance`, `NoHarmDecision`, `noHarmDecision`, `certificateRatio`, `certificateRatio_le_one_iff`, `hindsightErrorRatio`, `application1_accept_example`, `application2_reject_example` |
| Section 5.4.3 (Application 3) & Section 6 (Assump. 2, Thm. 3, Cors. 3–4, Eqs. (6.1)–(6.12); `arxiv_final_copy.tex:771–1156`) | `Papers/arxiv_2606_07153/StochasticResiduals.lean` | `empiricalPdeResidual`, `populationPdeResidual`, `populationPdeResidual_eq_lp_norm`, `HasBoundedResidualEnvelope`, `hpPdeResidual`, `stochasticUncertaintyRadius`, `high_prob_pde_residual_sq`, `high_prob_pde_residual`, `stochastic_certified_containment`, `stochastic_no_harm_selection`, `application3_stochastic_no_harm_selection`, `stochastic_no_harm_selection_rejected_implication`, `stochastic_no_harm_selection_rejected_cond_bound`, `stochastic_no_harm_rejected_cond_counterexample`, `stochastic_joint_intended_domain_witness` |
| Section 7, Appendix A.6, & Section 8.1 (Assump. 3, Prop. 1, Eqs. (7.1)–(7.4), (8.1); `arxiv_final_copy.tex:1158–1286, 2098–2137`) | `Papers/arxiv_2606_07153/Optimization.lean` | `HasLocalOptErrorBound`, `opt_distance_bound`, `opt_contribution_lower_bound`, `opt_distance_le_totalResidualCertificate`, `stopping_rule_opt_distance_bound`, `linear_inverse_conditional_stability_pde_consistent`, `linear_inverse_conditional_stability`, `quadLoss`, `hasLocalOptErrorBound_quadLoss`, `relativeError`, `radiusSharpnessRatio`, `coverageIndicator`, `poisson1DOperator`, `poisson1D_joint_intended_domain_witness` |

## Formalization Notes

### 1. Conditional vs. Event-Wise Rejected-Baseline Bound in Corollary 4

- **Source location**: `arxiv_final_copy.tex` (`arXiv:2606.07153v1`), Section 6.3, Corollary 4, Eq. (6.12) (`arxiv_final_copy.tex:1124–1130`), and the second half of its proof (`arxiv_final_copy.tex:1146–1153`).
- **Statement discrepancy**: Under the assumptions of Corollary 4, Eq. (6.12) states:
  > If the learned reconstruction is rejected, then with probability at least $1 - \zeta_{\mathrm{base}}$,
  > $$\|q_{\mathrm{safe}} - q^\dagger\|_{\mathcal Q} \le R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}}(u_{\mathrm{base}}, q_{\mathrm{base}}).$$
  The accompanying proof (`arxiv_final_copy.tex:1146–1153`) observes that on the rejection event $(u_{\mathrm{safe}}, q_{\mathrm{safe}}) = (u_{\mathrm{base}}, q_{\mathrm{base}})$ and invokes Corollary 3 unconditionally for the baseline reconstruction.

  Because rejection ($R_{\delta,\zeta_{\mathrm{learn}}}^{\mathrm{stoch}}(u_{\mathrm{learn}}, q_{\mathrm{learn}}) > R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}}(u_{\mathrm{base}}, q_{\mathrm{base}}) + \varepsilon_{\mathrm{safe}}$) is itself a random event depending on the baseline validation collocation sample $X_1, \dots, X_{M_{\mathrm{base}}}$ (through $R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}}$), conditioning on rejection can negatively correlate with the baseline certificate's validity event. Specifically, when read as a conditional probability statement
  $$\mathbb{P}\!\left(\|q_{\mathrm{safe}} - q^\dagger\|_{\mathcal Q} \le R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}}(u_{\mathrm{base}}, q_{\mathrm{base}}) \;\middle|\; \text{rejected}\right) \ge 1 - \zeta_{\mathrm{base}},$$
  the lower bound fails in general even when the baseline and learned validation samples are mutually independent.
- **Formalized counterexample**: [`Papers.arxiv_2606_07153.stochastic_no_harm_rejected_cond_counterexample`](Papers/arxiv_2606_07153/StochasticResiduals.lean) instantiates a concrete inverse problem satisfying all standing and local assumptions of Corollary 4 on $\Omega = \mathbb{R}$ with normalized Lebesgue measure $\nu = \mathrm{vol}|_{[0,1]}$ and product probability space $P = \nu \otimes \nu$ on $\mathbb{R} \times \mathbb{R}$:
  - $M_{\mathrm{base}} = M_{\mathrm{learn}} = 1$, independent validation draws $X_{\mathrm{base}}(\omega) = \omega_1$ and $X_{\mathrm{learn}}(\omega) = \omega_2$ with common law $\nu$ and mutual independence (`IndepFun (XBase 0) (XLearn 0) P`),
  - $\mathcal H(u) = 0$, $\mathcal B(u, q) = 0$, $\mathcal N(u, q)(x) = q \cdot (\mathbf{1}_{\{u=0\}} \mathbf{1}_{x > 1/4} \cdot \tfrac{2}{\sqrt{3}} + \mathbf{1}_{\{u \neq 0\}})$, $(u^\dagger, q^\dagger) = (0, 0)$, $\delta = 0$, $C_{\mathrm{stab}} = 1$, $p = 1$, $\mathcal A = \mathbb{R} \times \mathbb{R}$,
  - confidence levels $\zeta_{\mathrm{base}} = \zeta_{\mathrm{learn}} = \tfrac{1}{2}$, safety tolerance $\varepsilon_{\mathrm{safe}} = 0$, envelope bounds $B_{\mathrm{pde},\mathrm{base}} = \tfrac{4}{3}$ and $B_{\mathrm{pde},\mathrm{learn}} = 1$, and candidates $(u_{\mathrm{base}}, q_{\mathrm{base}}) = (0, 1)$, $(u_{\mathrm{learn}}, q_{\mathrm{learn}}) = (1, 1)$.

  Here the population physics residual satisfies $r_{\mathrm{pde},\nu}(u, q) = |q|$, so conditional stability holds everywhere. Rejection occurs precisely when $\omega_1 \le \tfrac{1}{4}$, which has positive probability $\mathbb{P}(\text{rejected}) = \tfrac{1}{4} > 0$; on the entire rejection event, $R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}}(u_{\mathrm{base}}, q_{\mathrm{base}})(\omega) = \sqrt{\tfrac{4}{3}\sqrt{\tfrac{\log 2}{2}}} < 1 = \|q_{\mathrm{safe}}(\omega) - q^\dagger\|$, yielding
  $$\mathbb{P}\!\left(\|q_{\mathrm{safe}} - q^\dagger\| \le R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}} \;\middle|\; \text{rejected}\right) = 0 < \frac{1}{2} = 1 - \zeta_{\mathrm{base}}.$$
- **Resolution**:
  - **Event-wise implication (faithful to the proof at `arxiv_final_copy.tex:1146–1153`)**: [`Papers.arxiv_2606_07153.stochastic_no_harm_selection_rejected_implication`](Papers/arxiv_2606_07153/StochasticResiduals.lean) (and its `.toReal` counterpart) establishes that with probability at least $1 - \zeta_{\mathrm{base}}$,
    $$R_{\delta,\zeta_{\mathrm{learn}}}^{\mathrm{stoch}}(u_{\mathrm{learn}}, q_{\mathrm{learn}}) > R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}}(u_{\mathrm{base}}, q_{\mathrm{base}}) + \varepsilon_{\mathrm{safe}} \implies \|q_{\mathrm{safe}} - q^\dagger\|_{\mathcal Q} \le R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}}(u_{\mathrm{base}}, q_{\mathrm{base}}).$$
  - **Sharp conditional lower bound**: [`Papers.arxiv_2606_07153.stochastic_no_harm_selection_rejected_cond_bound`](Papers/arxiv_2606_07153/StochasticResiduals.lean) proves that whenever $\mathbb{P}(\text{rejected}) > 0$,
    $$\mathbb{P}\!\left(\|q_{\mathrm{safe}} - q^\dagger\|_{\mathcal Q} \le R_{\delta,\zeta_{\mathrm{base}}}^{\mathrm{stoch}}(u_{\mathrm{base}}, q_{\mathrm{base}}) \;\middle|\; \text{rejected}\right) \ge 1 - \frac{\zeta_{\mathrm{base}}}{\mathbb{P}(\text{rejected})}.$$
