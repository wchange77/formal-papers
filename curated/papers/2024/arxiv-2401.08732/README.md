# Bayes Conditional Distribution Estimation for Knowledge Distillation Based on Conditional Mutual Information

Lean 4 formalization of the mathematical definitions, risk and conditional mutual information (CMI)
identities, error-rate bounds, feature-space data-processing theorem, temperature-scaling
asymptotics, and frozen-centroid fine-tuning theory from `arXiv:2401.08732v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference: Linfeng Ye, Shayan Mohajer Hamidi, Renhao Tan, En-Hui Yang, *Bayes Conditional
Distribution Estimation for Knowledge Distillation Based on Conditional Mutual Information*,
`arXiv:2401.08732v1` (ICLR 2024).

None.

## Source & Attribution

- **Title**: *Bayes Conditional Distribution Estimation for Knowledge Distillation Based on Conditional Mutual Information*
- **Author(s)**: Linfeng Ye, Shayan Mohajer Hamidi, Renhao Tan, En-Hui Yang
- **Copyright**: Copyright © 2024 Linfeng Ye, Shayan Mohajer Hamidi, Renhao Tan, En-Hui Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08732 (`arXiv:2401.08732v1`); International Conference on Learning Representations 2024 (ICLR)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

Every formalizable mathematical definition, identity, proposition, bound, and proof argument in
`main.tex` (`arXiv:2401.08732v1`) is formalized under standard Lean
axioms on canonical shared carriers (`Convexity.StdSimplex`, `InformationTheory.discreteKLDiv`,
`InformationTheory.condEntropyRVReal`, `InformationTheory.condMutualInfoRVReal`,
`InformationTheory.condMutualInfoRV`, `MeasureTheory.Measure.condKernel`, and
`ProbabilityTheory.multivariateGaussian`):

- **Population risk & Bayes conditional probability distribution (BCPD)** (Section 3.2):
  kernel disintegration of expected classification risk, inner-product cross-entropy risk against
  the BCPD $P_X^*$, KL excess-risk decomposition, Bayes optimality and $\rho_X$-a.e. uniqueness of
  $P_X^*$, the Yang–Ye classification error-rate upper bound $\epsilon \le C \cdot R(f, \mathrm{H})$
  (together with the sharper $(\log 2)^{-1} R(f, \mathrm{H})$ bound and unconditional
  specialization to temperature softmax), and conditional/marginal unbiasedness of one-hot vectors
  $\mathbf{e}(Y)$.
- **Empirical MLL & knowledge distillation (KD)** (Sections 3.2–3.3, Appendices A.6, A.8.2,
  A.11.3): realization of empirical cross-entropy risk under the empirical dataset measure, exact
  equivalence to empirical ground-truth log-likelihood maximization and saturation characterization,
  KL divergence decomposition of empirical KD risk, mixture cross-entropy representation of the
  combined student objective, and zero-shot omitted-class target preservation (including the
  concrete $[0.30, 0.68, 0.02]$ example).
- **Conditional mutual information & cluster concentration** (Sections 4.1–4.2, Appendix A.4.1):
  entropy-drop identity $I(X; \hat{Y} \mid Y) = H(X \mid Y) - H(X \mid \hat{Y}, Y)$ and invariance
  of $H(X \mid Y)$ across classifiers, label-conditioned output centroid identification
  $P_{\hat{Y} \mid Y}(\cdot \mid y) = Q^y$, fiberwise and global Standard-Borel/discrete CMI
  bridges to `modelCMI`, $\log |L|$ upper bound, and per-class/global cluster-collapse
  characterizations.
- **Empirical CMI, temperature scaling & MCMI fine-tuning** (Sections 4.2–4.3, 5): empirical
  realization of centroids and CMI under dataset measures, argmax invariance under positive
  temperature $T > 0$, $T \to 0^+$ one-hot argmax concentration and $T \to \infty$ uniform and
  zero-CMI limits, existence of an interior empirical CMI temperature peak $T^* > 1$, and exact
  KL-drift decomposition and optimality characterization for frozen-centroid MCMI fine-tuning.
- **Feature-space conditional data processing** (Section 5 Proposition 1, Appendix A.5):
  $I(X; \hat{Y} \mid Y) \le I(X; \boldsymbol{f}_X \mid Y)$ proved in discrete Shannon-entropy form
  (matching every Markov-chain and conditional-entropy step in Appendix A.5), general Standard-Borel
  measure-theoretic form, and a stochastic-layer Markov-kernel generalization, paired with a
  strict-inequality 3-class witness and an isotropic Euclidean Gaussian-mixture ReLU-softmax
  witness.

Empirical benchmark tables, CIFAR-10/100 and ImageNet training runs, t-SNE plots, and Eigen-CAM
visualizations (Sections 4.3 plots, 6, and Appendices A.1–A.4.2, A.6–A.13 empirical evaluations)
are experimental studies rather than formal mathematical theorems.

## Module Map

- [`Papers/arxiv_2401_08732.lean`](Papers/arxiv_2401_08732/): root export module importing all six
  submodules.
- [`Defs.lean`](Papers/arxiv_2401_08732/Defs.lean): simplex information functionals (`simplexEntropy`, `simplexCrossEntropy`,
  `simplexKLDiv`), `bcpd`, `expectedRisk`, `crossEntropyRisk`, `argmaxPredictor`, `errorRate`,
  `accuracy`, `empDatasetMeasure`, `empLogLikelihood`, `empCrossEntropyRisk`, `empKDRisk`,
  `kdCombinedLoss`, `tempSoftmax`, `classCentroid`, `modelCMI`, `empClassCentroid`, `empCMI`,
  `mcmiObjective`, `mcmiFrozenObjective`, `classifierKernel`, and `modelPredictionLaw`.
- [`DistillationRisk.lean`](Papers/arxiv_2401_08732/DistillationRisk.lean): population risk disintegration, BCPD Bayes
  optimality, Yang–Ye classification error-rate bound, one-hot unbiasedness, empirical MLL
  equivalence, KD KL decomposition, combined loss mixture identity, and zero-shot omitted-class
  target preservation.
- [`ConditionalMutualInfo.lean`](Papers/arxiv_2401_08732/ConditionalMutualInfo.lean): entropy-drop equivalence,
  label-conditioned output centroid laws, fiberwise and global Standard-Borel/discrete CMI bridges,
  and cluster-concentration characterizations.
- [`CentroidFineTuning.lean`](Papers/arxiv_2401_08732/CentroidFineTuning.lean): empirical CMI realization, temperature
  scaling limits and interior CMI peak witness, and frozen-centroid MCMI KL-drift decomposition.
- [`FeatureDataProcessing.lean`](Papers/arxiv_2401_08732/FeatureDataProcessing.lean): Proposition 1, complete Appendix A.5
  discrete and Standard-Borel Markov-chain proofs, and stochastic-layer Markov-kernel generalization.
- [`GaussianMixtureWitnesses.lean`](Papers/arxiv_2401_08732/GaussianMixtureWitnesses.lean): multi-class strict-inequality
  witness and Euclidean Gaussian-mixture ReLU-softmax witness.

## Verification

Verified under standard Lean axioms with `lake build`,
`lake exe runLinter --no-build`,
`lake exe module-system 'Papers.arxiv_2401_08732'`, and
`lake exe axioms --module 'Papers.arxiv_2401_08732'`.
