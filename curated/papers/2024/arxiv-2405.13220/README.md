# Paired Autoencoders for Likelihood-free Estimation in Inverse Problems

Lean 4 formalization of the mathematical framework, paired autoencoder architecture, training and
inference objectives, out-of-distribution quality metrics, theoretical residual and model error
bounds, PDE forward models, and ResNet encoder/decoder architectures from **`arXiv:2405.13220v1`**.

## Formalization Notes

- **Paper**: Matthias Chung, Emma Hart, Julianne Chung, Bas Peters, Eldad Haber, *Paired Autoencoders for Likelihood-free Estimation in Inverse Problems*, `arXiv:2405.13220v1` (2024).

None.

## Source & Attribution

- **Title**: *Paired Autoencoders for Likelihood-free Estimation in Inverse Problems*
- **Author(s)**: Matthias Chung, Emma Hart, Julianne Chung, Bas Peters, Eldad Haber
- **Copyright**: Copyright © 2024 Matthias Chung, Emma Hart, Julianne Chung, Bas Peters, Eldad Haber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13220 (`arXiv:2405.13220v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, optimization formulations, quality metrics,
propositions, theorems, PDE forward models, and neural architectures in `arXiv:2405.13220v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Inverse Problem & Regularized Least-Squares Formulations (Section 2)**:
  - Additive noise observation model $\mathbf{b} = F(\mathbf{q}) + \boldsymbol{\varepsilon}$ (Eq. (1)).
  - Parameter-space regularized least-squares objective $\frac{1}{2\sigma^2} \|F(\mathbf{q}) - \mathbf{b}\|^2 + R(\mathbf{q})$, unregularized Basic Inversion (BI) objective, and multivariate Gaussian log-likelihood equivalence (Eq. (2)).
  - Parameterized decoder representation $\mathbf{q} = D_q(\mathbf{z}_q; \boldsymbol{\theta}_q^{\mathrm{d}})$ and latent-space regularized objective with Gaussian prior regularizer $R_q(\mathbf{z}_q) = \frac{1}{\lambda^2} \|\mathbf{z}_q\|^2$ (Eqs. (3)–(4)); `two_mul_negLogGaussianPrior_eq_gaussianLatentRegularizer` documents the exact factor-of-2 relation to $-\log p(\mathbf{z}_q)$.
- **Paired Autoencoder Framework (Section 3.1 & Figure 1)**:
  - Six-component paired autoencoder architecture $(E_q, D_q, E_b, D_b, \mathbf{M}, \mathbf{M}^\dagger)$ between normed parameter/data spaces $(\mathcal{Q}, \mathcal{B})$ and latent spaces $(\mathcal{Z}_q, \mathcal{Z}_b)$, parametric family `PairedAutoencoderParams`/`PairedAutoencoderFamily`, shared-latent specialization $\mathbf{M} = \mathbf{M}^\dagger = \mathbf{I}$, likelihood-free surrogate forward and inverse operators $\bar{\mathbf{b}}(\mathbf{q}) = D_b(\mathbf{M} E_q(\mathbf{q}))$ and $\widehat{\mathbf{q}}(\mathbf{b}) = D_q(\mathbf{M}^\dagger E_b(\mathbf{b}))$, and canonical bridges to `ReducedOrder.Autoencoder` (Eqs. (5a)–(7), Figure 1 `\label{fig:pair}`).
- **Training Objectives, OOD Quality Metrics & Latent-Space Inversion (Sections 3.2–3.3 & Section 5)**:
  - Data-space, model-space, and combined coupling losses $S_{\mathcal{B}}$ and $S_{\mathcal{Q}}$, per-sample loss, population expected loss $L(\boldsymbol{\theta})$, empirical training loss $L_N(\boldsymbol{\theta})$ over $N$ coupled samples, exact-zero characterizations, and empirical measure integration bridge via `TauCeti.Probability.empiricalMeasureOfFintype` (Eqs. (8)–(11)).
  - Forward residual $\mathbf{r} = F(\widehat{\mathbf{q}}) - \mathbf{b}$, relative residual estimate ($\mathrm{RRE}$), and recovered model autoencoder ($\mathrm{RMA}$) metrics bridged to `ReducedOrder.relVecError` (Eqs. (12)–(14)).
  - Latent-space inversion (LSI) objective $\frac{1}{2} \|F(D_q(\mathbf{z})) - \mathbf{b}\|^2 + \frac{\alpha}{2} \|\mathbf{z} - \mathbf{z}^\star\|^2$ anchored at $\mathbf{z}^\star = \mathbf{M}^\dagger E_b(\mathbf{b})$, misfit domination $\|F(\mathbf{q}_{\mathrm{lsi}}) - \mathbf{b}\| \le \|F(\widehat{\mathbf{q}}) - \mathbf{b}\|$, latent proximity bound $\|\mathbf{z}_{\mathrm{lsi}} - \mathbf{z}^\star\|^2 \le \frac{1}{\alpha} \|F(\widehat{\mathbf{q}}) - \mathbf{b}\|^2$, $\alpha = 0$ equivalence with Eq. (4), and linear affine bridges to `Matrix.tikhonovObjective`, `Matrix.tikhonovMatrix`, and `Matrix.IsLeastSquaresSol` (Eq. (15)).
- **Theoretical Residual and Model Error Bounds (Section 4 & Appendix 7.1)**:
  - **Proposition 1**: forward residual bounds $\|F(\widehat{\mathbf{q}}) - \mathbf{b}\| \le L \varepsilon_q + \|\boldsymbol{\varepsilon}\|$ and $\|F(\widehat{\mathbf{q}}) - \mathbf{b}\| \le \|F(\widehat{\mathbf{q}}) - D_b(\mathbf{M} E_q(\widehat{\mathbf{q}}))\| + \|\widehat{\mathbf{b}} - \mathbf{b}\|$, together with the $\mathrm{RRE}$ reformulation.
  - **Proposition 2**: model error bound $\|\widehat{\mathbf{q}} - \mathbf{q}\| \le \frac{1}{1 - L} (\|\widehat{\mathbf{q}} - D_q(E_q(\widehat{\mathbf{q}}))\| + \|D_q(E_q(\mathbf{q})) - \mathbf{q}\|)$ for contractive model autoencoders $D_q \circ E_q$ ($0 \le L < 1$), together with the $\mathrm{RMA}$ reformulation and automatic $0 \le L$ derivation on nontrivial normed spaces.
  - **Theorem 3**: full paired autoencoder model error bound $\|\widehat{\mathbf{q}} - \mathbf{q}\| \le L_q (\|\mathbf{M}^\dagger\| (L_b \delta + \xi_b) + \xi_M) + \xi_q$, together with intermediate latent-space bounds, left-inverse ($\mathbf{M}^\dagger \mathbf{M} = \mathbf{I}$) and shared-latent ($\mathbf{M} = \mathbf{M}^\dagger = \mathbf{I}$) specializations, and combined residual bounds.
  - **Concrete Non-Degenerate Euclidean Instantiations**: explicit instantiations on `EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℝ (Fin 4)`, and `EuclideanSpace ℝ (Fin 2)` verifying joint satisfiability of all hypotheses.
- **Acoustic Wave & Eddy-Current Maxwell Forward Models (Section 5 & Appendix 7.2)**:
  - Continuous acoustic wave equation $\nabla^2 u(\mathbf{x}, t)_j - q(\mathbf{x})^{-1} \partial_{tt} u(\mathbf{x}, t)_j = s(\mathbf{x}, t)_j$ (Eq. (16)), receiver sampling for OpenFWI, bridge to `TauCeti.acousticWaveOp` / `TauCeti.SatisfiesClassicalWaveEq`, and a concrete traveling-wave witness.
  - Continuous eddy-current Maxwell equations (Eq. (17)) using `IncompressibleNavierStokes.vecCurl`, electric-field elimination, and a concrete spatial-temporal witness.
  - Staggered-grid discretized Maxwell ODE $\dot{\mathbf{B}} = -\mathbf{C} \mathbf{M}((\mu\sigma)^{-1}) \mathbf{C}^\top \mathbf{B}$ (Eq. (18)), congruence positive semidefiniteness of $\mathbf{C} \mathbf{M} \mathbf{C}^\top$, continuous-time energy dissipation, existence/uniqueness and unconditional energy decay of backward Euler integration via `backwardEulerTableau`, and a concrete Yee-cell strict-decay witness.
- **ResNet Autoencoder Architectures (Appendix 7.3)**:
  - SiLU/Swish ResNet residual block (Eq. (19)), multi-level downsampling encoder and upsampling decoder stages (Eqs. (20)–(21)), Euclidean flatten/reshape and 1D BatchNorm head/tail layers, full 4-level architectures for seismic data ($30\times 72\times 144 \leftrightarrow 512$, Tables 2–3) and velocity models ($1\times 8h_0\times 8w_0 \leftrightarrow 512$), smoothness (`ContDiff`), global Lipschitz bounds built on `PaperLib.NumericalAnalysis.ConvolutionalNetwork.ResidualStability`, and a non-vacuous paired ResNet witness (`exists_resnetPairedAutoencoder_witness`). Note: in the source paper, the caption of Table 3 (`main_arXiv.tex:582`) writes "seismic data encoder $D_b(\mathbf{b})$" where the table specifies the seismic data decoder $D_b$.

Empirical dataset generation, training runs, and numerical benchmark plots/tables from the OpenFWI
seismic and airborne electromagnetic experiments (Section 5 and Appendix 7.2) are empirical
evaluations rather than formal theorems.

## Section-to-Module Mapping

| Paper Section / Appendix | LaTeX Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2: Mathematical Preliminaries | `forward`, `regopt`, `qdec`, `regoptz` | `Papers.arxiv_2405_13220.Defs` | `forwardObservation`, `regLeastSquaresObj`, `basicInversionObj`, `IsRegLeastSquaresMinimizer`, `negLogGaussianLikelihood_eq_regLeastSquaresObj`, `decodeParam`, `latentRegLeastSquaresObj`, `IsLatentRegLeastSquaresMinimizer`, `gaussianLatentRegularizer`, `two_mul_negLogGaussianPrior_eq_gaussianLatentRegularizer` |
| Section 3.1: Paired Autoencoders | `AE`, `MAE`, `allEq`, `encoders`, `decoders`, `fig:pair`, `connections`, `lfe` | `Papers.arxiv_2405_13220.Defs` | `PairedAutoencoder`, `PairedAutoencoderParams`, `PairedAutoencoderFamily`, `PairedAutoencoder.ofSharedLatent`, `PairedAutoencoder.encodeModel`, `PairedAutoencoder.encodeData`, `PairedAutoencoder.autoencodeModel`, `PairedAutoencoder.autoencodeData`, `PairedAutoencoder.latentForward`, `PairedAutoencoder.latentInverse`, `PairedAutoencoder.surrogateForward`, `PairedAutoencoder.surrogateInverse`, `PairedAutoencoder.reconstructedObs`, `PairedAutoencoder.ofReducedOrderAutoencoders` |
| Section 3.2: Training Objectives | `training`, `eq:loss1`, `eq:B`, `eq:Q`, `eq:loss2` | `Papers.arxiv_2405_13220.TrainingAndInference` | `PairedAutoencoder.couplingLossB`, `PairedAutoencoder.couplingLossQ`, `PairedAutoencoder.couplingLossCombined`, `PairedAutoencoder.sampleLoss`, `PairedAutoencoder.expectedLoss`, `PairedAutoencoder.empiricalLoss`, `PairedAutoencoder.expectedLoss_empiricalMeasureOfFintype`, `PairedAutoencoderFamily.expectedLossAt`, `PairedAutoencoderFamily.empiricalLossAt` |
| Section 3.3 & Section 5: Inference, Metrics & LSI | `inference`, `qhat`, `eq:residual`, `eq:metrics`, `eq:fullLatentInverse`, `sec:numerics` | `Papers.arxiv_2405_13220.TrainingAndInference` | `PairedAutoencoder.forwardResidual`, `PairedAutoencoder.rre`, `PairedAutoencoder.rma`, `rre_eq_relVecError`, `rma_eq_relVecError`, `PairedAutoencoder.lsiObj`, `PairedAutoencoder.IsLsiMinimizer`, `PairedAutoencoder.lsiModel`, `isLsiMinimizer_zero_iff_isLatentRegLeastSquaresMinimizer`, `lsiObj_eq_tikhonovObjective`, `isLsiMinimizer_tikhonovMatrix`, `isLsiMinimizer_zero_iff_isLeastSquaresSol` |
| Section 4 & Appendix 7.1: Theoretical Bounds | `theory`, `sub:bounds`, `prop:residual_i`, `eq:boundqq`, `prop:error1`, `thm:error` | `Papers.arxiv_2405_13220.TheoreticalBounds` | `PairedAutoencoder.prop_residual_i`, `PairedAutoencoder.norm_forwardResidual_le_surrogate_add_rre`, `PairedAutoencoder.prop_error1_nnreal`, `PairedAutoencoder.prop_error1`, `PairedAutoencoder.prop_error1_rma`, `PairedAutoencoder.prop_error1_of_nontrivial`, `PairedAutoencoder.thm_error`, `PairedAutoencoder.thm_error_of_left_inverse`, `PairedAutoencoder.thm_error_ofSharedLatent`, `PairedAutoencoder.norm_forwardResidual_le_of_thm_error`, `contractiveEuclideanPAE_joint_nonvacuity`, `globallyBoundedEuclideanPAE_joint_nonvacuity` |
| Section 5 & Appendix 7.2: Wave & Maxwell PDEs | `wave`, `sub:electro`, `maxwell`, `discmax` | `Papers.arxiv_2405_13220.ForwardPDEModels` | `acousticWaveOperator`, `SatisfiesAcousticWaveSources`, `acousticWaveOperator_const_eq_neg_tauCeti`, `satisfiesAcousticWaveSources_const_zero_iff`, `fwiForwardMap`, `SatisfiesMaxwellEddy`, `maxwell_time_deriv_eq_double_curl`, `maxwellSystemMatrix`, `discretizedMaxwellRhs`, `maxwellSystemMatrix_posSemidef`, `norm_le_initial_of_maxwellOde`, `backwardEulerTableau_isStageSolution_iff`, `maxwellBackwardEulerStep`, `norm_maxwellBackwardEulerStep_le`, `yeeCell_backwardEuler_strict_decay` |
| Appendix 7.3: Seismic & Velocity ResNets | `sub:seismicdetails`, `eq:resnet_block`, `eq:resnet_block_full`, `eq:resnet_block_full2`, `tab:seismic_data_encoder`, `tab:seismic_data_decoder` | `Papers.arxiv_2405_13220.ResNetArchitectures` | `SeismicResNetBlock`, `ResNetEncoderStage`, `ResNetDecoderStage`, `flattenFeatureMap`, `AffineProjectionHead`, `AffineReshapeTail`, `PairedResNetEncoderSpec`, `PairedResNetDecoderSpec`, `SeismicDataEncoderSpec`, `SeismicDataDecoderSpec`, `VelocityModelEncoderSpec`, `VelocityModelDecoderSpec`, `pairedAutoencoderOfResNetSpecs`, `exists_resnetPairedAutoencoder_witness` |
