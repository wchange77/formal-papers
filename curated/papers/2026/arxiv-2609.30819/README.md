# Learning Provable Neural Network Observer for Uncertain Dynamical Systems

Formalization in Lean 4 (`arXiv:2609.30819v2`) of the two-stage training framework and Lyapunov stability certificates for residual neural network observers on uncertain nonlinear dynamical systems, together with the recurrent neural network (RNN) controller extension.

## Source & Attribution

- **Title**: *Learning Provable Neural Network Observer for Uncertain Dynamical Systems*
- **Author(s)**: Zhangyi Wang, Jiaxu Liu, Song Chen, Chao Xu, Shengze Cai
- **Copyright**: Copyright © 2026 Zhangyi Wang, Jiaxu Liu, Song Chen, Chao Xu, Shengze Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30819 (`arXiv:2609.30819v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: Covers all theoretical definitions, assumptions, lemmas, theorems, and corollaries in Sections 2–3 and Appendices B–D of `arXiv:2609.30819v2` (dynamical system and observer error dynamics, residual network lifting, pointwise Lyapunov stability, zero-violation Stage I decrease, Lipschitz continuity, quadratic local stability radii, uniform radius lower bounds, finite-sample and asymptotic probabilistic domain coverage, global LMI certificates for `Real.tanh` observers, and the discrete-time RNN output-feedback controller extension).
- **Excluded Experimental Sections**: The numerical simulation studies and empirical tables in Section 4 and Appendices E–G (X-29 aircraft training-time and perturbation ablations—updated from MSE to RMSE in `v2`—Quad-UAV ground-effect tracking, WaterLily AUV fluid-vortex tracking, the new `v2` Appendix F steady-state observer-error RMSE tables, and experimental hyperparameters in Appendix G) are empirical evaluations outside the scope of formal proof.
- **Source Discrepancies**: Section 3.2.2, Remark 3 claims $\Theta_{\mathrm{LMI}} \subseteq \Theta_{\mathrm{point}}$ without restricting the decay rate $\rho$, the disturbance-derivative bound $M_w$, or a neighborhood of the origin. See [Formalization Notes](#formalization-notes) for the formal counterexamples and repaired inclusions.

## Source-to-Module Correspondence

| Paper Reference (`arXiv:2609.30819v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2, Eqs. (1)–(3) (Plant, observer & error dynamics) | `ObserverSystem.lean` | `UncertainPlant`, `ObserverConfig`, `errorStateMatrix`, `observerNonlinearity`, `observerErrorDynamics_eq` |
| Section 2, Lemma 1 (`thm-lyapunov`, pointwise stability) | `PointwiseStability.lean` | `hasDerivAt_quadLyapunov_along_errorDynamics`, `lyapunov_deriv_le_neg_mul`, `quadLyapunov_exp_decay_of_pointwise`, `quadLyapunov_local_exp_decay_of_pointwise`, `observer_quadLyapunov_exp_decay_of_pointwise` |
| Section 2, Lemma 2 (`thm-LMI`, global LMI certificate) | `LMICertificate.lean` | `tanh_sector_nonneg`, `tanhPsi`, `gainMatrixM`, `lmiCertificateMatrix`, `observerLmiMatrix`, `lyapunov_quadratic_le_of_lmiNegDef`, `observer_lmi_implies_quadratic_decrease`, `observer_lmi_exp_decay_of_undisturbed`, `observer_lmi_uub_of_disturbed` |
| Section 3.1, Eqs. (6)–(8) (Stage I & II objectives) | `ObserverSystem.lean` | `quadLyapunov`, `lyapunovUpperBound`, `pointLyapunovLoss`, `lmiFineTuneLoss`, `neg_posDef_iff_eigenvalues_neg`, `neg_posDef_iff_max_eigenvalue_lt_zero` |
| Section 3.2.1 & Appendix C.1, Lemma 3 (`lem-local`) | `PointwiseStability.lean` | `lyapunovUpperBound_le_neg_of_pointLoss_eq_zero`, `lyapunovUpperBound_lt_zero_of_pointLoss_eq_zero`, `lyapunovUpperBound_le_neg_of_pointLyapunovLoss_le` |
| Section 3.2.2, Assumption 1 (`asp-lip`, Lipschitz bound) | `ObserverSystem.lean` | `lipschitzWith_tanh`, `ResidualNetwork.lipschitzWith_layerOutputNat`, `ResidualNetwork.lipschitzWith_eval`, `lipschitzWith_observerNonlinearity` |
| Section 3.2.2 & Appendix C.2, Theorem 1 (`thm-local_radius`, Eq. (9)) | `PointwiseStability.lean` | `radiusLinearCoeff`, `radiusQuadCoeff`, `lyapunovUpperBound_sub_le`, `localStabilityRadius`, `localStabilityRadius_pos`, `quadratic_eq_zero_of_localStabilityRadius`, `lyapunovUpperBound_nonpos_on_closedBall`, `lyapunovUpperBound_nonpos_on_ball`, `lyapunov_deriv_le_neg_mul_on_closedBall`, `quadLyapunov_exp_decay_Icc_on_closedBall` |
| Section 3.2.2 & Appendix C.3, Corollary 1 (`cor-rad`, Eqs. (22)–(29)) | `PointwiseStability.lean` | `uniformStabilityRadius`, `uniformStabilityRadius_pos`, `uniformStabilityRadius_le_localStabilityRadius`, `exists_uniform_localStabilityRadius`, `min_localStabilityRadius_ge_uniform` |
| Section 3.2.2 & Appendix C.4, Theorem 2 (`thm-pos`, Eqs. (10)–(11)) & Corollary 2 (`cor-finite`, Eqs. (30)–(31)) | `ProbabilisticCoverage.lean` | `certifiedUnion`, `coveringNet`, `coveringNumber`, `coveringMinProb`, `prob_subset_certifiedUnion_ge`, `tendsto_prob_subset_certifiedUnion`, `one_sub_mul_pow_ge_of_ge_log_div`, `prob_subset_certifiedUnion_ge_of_sample_complexity`, `stageOne_probabilistic_lyapunov_coverage`, `prob_subset_certifiedUnion_uniformBall_ge`, `prob_subset_certifiedUnion_uniformBall_witness`, `compactAnnulus`, `uniformAnnulusMeasure`, `stageOne_probabilistic_lyapunov_coverage_annulus_witness` |
| Section 3.2.2, Remark 3 ($\Theta_{\mathrm{LMI}}$ vs. $\Theta_{\mathrm{point}}$) | `LMICertificate.lean` | `remark3Obs`, `remark3P`, `remark3Lam`, `remark3Lmi_posDef`, `remark3_not_thetaPoint_origin`, `remark3_not_thetaPoint_nonzero`, `thetaLmi_subset_thetaPoint_undisturbed`, `thetaLmi_subset_thetaPoint_outside_ball` |
| Appendix B (`apd-observer-param`, Eqs. (15)–(21), ResNet lifting) | `ObserverSystem.lean`, `LMICertificate.lean` | `ResidualNetwork`, `ResidualNetwork.isolation_eval_eq`, `ResidualNetwork.isolation_preActivation_eq`, `ResidualNetwork.lmiLiftPi_mulVec`, `ResidualNetwork.lmiLiftXi_mulVec`, `obsIsolation_eval_eq`, `obsIsolation_preActivation_eq` |
| Appendix D (`apd-controller-extension`, Eqs. (32)–(41), RNN controller) | `RNNControllerExtension.lean` | `DiscreteLTIPlant`, `RNNController`, `rnnPlantNext`, `rnnHiddenNext`, `TransformedLureSystem`, `loopTransformSystem`, `loopTransformRNNController_eq`, `loopTransformSystem_eval_eq`, `sector_loopTransform_iff`, `UncertainLureSystem`, `rnnRobustLMI`, `rnnRobustLMI_lyapunov_step`, `rnnRobustLMI_trajectory_exp_decay`, `ctrlLyapunovResidual`, `ctrlPointLoss`, `ctrlPointLoss_zero_violation_implies_strict_decay`, `ctrlStageTwoProjectionLoss`, `two_sub_mul_inv_self` |
| Joint intended-domain witnesses (Sections 2–3, Appendices B–D) | `DomainWitness.lean` | `witnessPlant`, `witnessController`, `witnessMultiObs`, `witnessMultiP`, `witnessMultiLam`, `witnessMultiLmi_posDef`, `witnessUncertainLure`, `witnessUncertainLure_lmi_psd`, `intendedDomain_observer_and_controller_witness` |

## Formalization Notes

### 1. Inclusion $\Theta_{\mathrm{LMI}} \subseteq \Theta_{\mathrm{point}}$ in Section 3.2.2, Remark 3

- **Source Location**: `main.tex`, Section 3.2.2 (`sec-analysis`, Remark 3, lines 386–388) in `arXiv:2609.30819v2`.
- **Published Statement**: Remark 3 defines $\Theta_{\mathrm{LMI}} = \{\theta : \mathcal{H}(\theta) \prec O\}$ and $\Theta_{\mathrm{point}} = \{\theta : F_V(\eta, \theta) < 0,\ \forall \eta \in \mathcal{X}\}$ and states that under the assumptions and certificate variables of Lemma 2 (`thm-LMI`), any $\theta \in \Theta_{\mathrm{LMI}}$ belongs to $\Theta_{\mathrm{point}}$, so $\Theta_{\mathrm{LMI}} \subseteq \Theta_{\mathrm{point}}$.
- **Statement Discrepancy**: As stated without qualification, $\Theta_{\mathrm{LMI}} \subseteq \Theta_{\mathrm{point}}$ does not hold in three respects:
  1. **Origin inclusion**: For an unbiased `tanh` residual network ($\nu(0, \theta) = 0$), evaluating $F_V(\eta, \theta) = \eta^\top(A_\epsilon^\top P + P A_\epsilon + \rho P)\eta - 2\nu(\eta,\theta)^\top P\eta + 2\epsilon M_w \|P\eta\|$ at $\eta = 0$ gives $F_V(0, \theta) = 0$, so the strict inequality $F_V(\eta, \theta) < 0$ fails whenever $0 \in \mathcal{X}$.
  2. **Nonzero disturbance derivative near the origin ($M_w > 0$)**: Even away from the origin ($\eta \neq 0$) and even if strict inequality $< 0$ in $\Theta_{\mathrm{point}}$ is relaxed to weak inequality $\le 0$, strict LMI feasibility $\mathcal{H}(\theta) \prec O$ bounds only the quadratic part $\eta^\top (A_\epsilon^\top P + P A_\epsilon)\eta - 2\nu(\eta,\theta)^\top P\eta \le -\alpha \|\eta\|^2$ (where $\alpha = \lambda_{\min}(-\mathcal{H}(\theta)) > 0$). When $\epsilon > 0$ and $M_w > 0$, the linear disturbance-derivative term $+2\epsilon M_w \|P\eta\|$ dominates $-(\alpha - \rho \|P\|)\|\eta\|^2$ for sufficiently small nonzero $\|\eta\|$.
  3. **Decay-rate margin**: Because $\mathcal{H}(\theta)$ in Lemma 2 does not include the $\rho P$ term appearing in $F_V(\eta, \theta)$, the decay rate must also satisfy $\rho \|P\| < \alpha$ so that the quadratic form remains negative definite.

### Formal Lean Counterexample

In `Papers/arxiv-2609.30819/LMICertificate.lean`, we construct a concrete, non-degenerate `Real.tanh` neural observer satisfying all assumptions of Lemma 2 and Remark 3 on the compact unit ball $\mathcal{X} = \overline{B}(0, 1) \subset \mathbb{R}^2$:

- **Plant and observer (`remark3Plant`, `remark3StateNet`, `remark3DistNet`, `remark3Obs`)**: Single-state plant with $A = [-2]$, $B = [1]$, $C = [1]$, $B_\omega = [1]$, $\epsilon = 1$, and 1-hidden-layer `Real.tanh` residual subnetworks $\pi_{\theta_1}(y) = \tanh(y) + 2y$ and $\pi_{\theta_2}(y) = -\frac{1}{4}\tanh(y) + y$.
- **Lyapunov matrix and sector multiplier (`remark3P`, `remark3Lam`)**: $P = \begin{bmatrix} 2 & -1 \\ -1 & 2 \end{bmatrix} \succ O$ (`remark3P_posDef`) and $\Lambda = \mathrm{diag}(2, 1/4) \succ O$ (`remark3Lam_pos`).
- **Strict LMI feasibility (`remark3Lmi_posDef`)**: $(-\mathcal{H}(\theta)).\mathrm{PosDef}$ is verified via the exact algebraic identity
  $$-z^\top \mathcal{H}(\theta) z = \frac{6}{5}\eta_1^2 + \frac{5}{4}\Big(\eta_2 - \frac{16}{5}\eta_1\Big)^2 + 4\Big(s_1 - \frac{1}{4}\eta_2\Big)^2 + \frac{1}{2}(s_2 - \eta_2)^2 > 0 \qquad (z \neq 0),$$
  establishing $\theta \in \Theta_{\mathrm{LMI}}$.
- **Failure of pointwise decrease on $\mathcal{X}$**:
  - `remark3_not_thetaPoint_origin`: $0 \in \overline{B}(0, 1)$ and $F_V(0, \theta) = 0$.
  - `remark3_not_thetaPoint_nonzero`: For $\rho = 1/2 > 0$ and $M_w = 1 > 0$, the nonzero error state $\eta_0 = (0, 1/10) \in \overline{B}(0, 1)$ satisfies $\eta_0 \neq 0$ and $F_V(\eta_0, \theta) > 0$.

### Sharp Repaired Statements

In `Papers/arxiv-2609.30819/LMICertificate.lean`, we prove two sharp repaired inclusions for any `Real.tanh` observer configuration satisfying $(-\mathcal{H}(\theta)).\mathrm{PosDef}$ with $\alpha = \lambda_{\min}(-\mathcal{H}(\theta)) > 0$:

1. **`thetaLmi_subset_thetaPoint_undisturbed` ($M_w = 0$)**: For any $\rho \ge 0$ with $\rho \|P\| < \alpha$ and any domain $\mathcal{X}$, $F_V(\eta, \theta) \le 0$ for all $\eta \in \mathcal{X}$ and $F_V(\eta, \theta) < 0$ for all $\eta \in \mathcal{X} \setminus \{0\}$.
2. **`thetaLmi_subset_thetaPoint_outside_ball` ($M_w \ge 0$)**: For any $\rho \ge 0$ with $\rho \|P\| < \alpha$ and $M_w \ge 0$, outside the critical disturbance ball of radius
   $$R_{\mathrm{dist}} = \frac{2 \epsilon M_w \|P\|}{\alpha - \rho \|P\|},$$
   every $\eta \in \mathcal{X}$ with $\|\eta\| > R_{\mathrm{dist}}$ satisfies $F_V(\eta, \theta) < 0$ (and $F_V(\eta, \theta) \le 0$ whenever $\|\eta\| \ge R_{\mathrm{dist}}$), matching the input-to-state ultimate boundedness certificate proved in `observer_lmi_uub_of_disturbed`.
