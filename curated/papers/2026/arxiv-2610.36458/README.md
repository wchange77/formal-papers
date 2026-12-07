# A Simple Presentation of Robust Membership Inference Attacks (`arXiv:2610.36458v1`)

Lean 4 formalization of the mathematical definitions, lemmas, facts, theorems, and appendix proofs
of *A Simple Presentation of Robust Membership Inference Attacks* by Renaud Gaucher, Ephraim
Linder, Adam Smith, Jonathan Ullman, and Lydia Zakynthinou (`arXiv:2610.36458v1`), inside
`namespace Papers.arxiv_2610_36458` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A Simple Presentation of Robust Membership Inference Attacks*
- **Author(s)**: Renaud Gaucher, Ephraim Linder, Adam Smith, Jonathan Ullman, Lydia Zakynthinou
- **Copyright**: Copyright © 2026 Renaud Gaucher, Ephraim Linder, Adam Smith, Jonathan Ullman, Lydia Zakynthinou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.36458 (`arXiv:2610.36458v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every mathematical definition, auxiliary fact, lemma, theorem, and generalization across Sections
1–3 and Appendix A of `arXiv:2610.36458v1` is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven
conjecture hypotheses. Section 4 is an expository literature overview
with no formal definitions or theorem statements.

## Module Map

All declarations live in `namespace Papers.arxiv_2610_36458` and are re-exported by
`Papers/arxiv_2610_36458.lean`:

- `Basic.lean`: Euclidean $\ell_2$ clipping (`l2Clip`) and coordinatewise clipping (`coordClip`,
  `vecCoordClip`), inner-product test statistics (`score`, `coordScore`), false-positive thresholds
  (`gaussThreshold`, `binaryThreshold`, `memberTest`), empirical sample mean and covariance
  (`sampleMean`, `empCov`, `boolVec`), 3-stage Bayesian Markov-chain factorization
  (`map_markovJoint_eq_posterior`, `integral_markovJoint_eq_posterior`,
  `measureReal_markovJoint_eq_posterior`), replace-one differential privacy stability
  (`replaceOne_integral_le`), piecewise-linear Gaussian Stein integration by parts
  (`integral_coordClip_sub_mul_gaussianReal`), and finite-sample Paley–Zygmund member-count
  extraction (`card_ge_max_one_min_of_paleyZygmund`).
- `GaussianModel.lean`: Gaussian mean-estimation model (`gaussianPriorMeasure`,
  `gaussianSampleKernel`, `gaussianJointMeasure`, `gaussianMeanMarginal`, `gaussianAccuracy`,
  `gaussianOutExpectation`, `gaussianInExpectation`), Gaussian replace-one comparison
  (`gaussian_replaceOne_le`), and null (`OUT`) score distribution,
  positive-part expectation bound, and upper-tail bounds (`gaussian_out_score_hasLaw`,
  `gaussian_out_posPart_integral_le`, `gaussian_out_tail_le`).
- `GaussianPosterior.lean`: Conjugate Gaussian posterior (`gaussianPosteriorPrecision`,
  `gaussianPosteriorMean`, `gaussianPosteriorKernel`, `map_swap_gaussianPrior_compProd_sampleKernel`,
  `gaussian_posterior_condDistrib_ae`), sample-mean law
  (`gaussianSampleMean_hasLaw`), and empirical-covariance spectral-norm tail bound
  (`gaussian_empCov_opNorm_tail_le`).
- `GaussianGoodSet.lean`: `IN`-case score decompositions, Gaussian good-realization set
  (`gaussianGoodSet`), posterior concentration bounds, and good-tuple
  probability and moment estimates (`gaussianGoodSet_prob_and_moments`).
- `GaussianTheorems.lean`: Main Gaussian membership-inference attack
  (`gaussian_membership_inference`), differential privacy lower bound
  (`gaussian_dp_lower_bound`), and empirical-mean accuracy and joint
  satisfiability (`gaussianEmpiricalMeanEstimator`, `gaussianAccuracy_empiricalMean`,
  `gaussian_theorems_nonvacuous`).
- `GaussianCoordinateError.lean`: Coordinatewise accuracy setup (`accurateCoordCount`,
  `gaussianCoordAccuracy`), conditional Stein expectation and variance bounds
  (`gaussianPosterior_integral_coordSteinTerm`, `gaussianJoint_coordSteinTerm_lt_le`), differential
  privacy lower bound with many large coordinate errors (`gaussian_dp_lower_bound_many_large_entries`,
  `\label{thm:many-large-entries}` and Appendix `\label{app:many-large-entries}`), coordinatewise
  membership-inference attack (`gaussian_membership_many_large_entries`), and empirical-mean
  coordinate accuracy (`gaussianCoordAccuracy_sampleMean`).
- `BinaryModel.lean`: Uniform–Bernoulli and symmetric Beta–Bernoulli mean-estimation setups
  (`betaPriorMeasure`, `betaMeasure_one_one_eq_uniformMeasure`, `bernoulliVecMeasure`,
  `binarySampleKernel`, `binaryJointMeasure`, `binaryMeanMarginal`, `binaryAccuracy`) and conjugate Beta posterior
  factorization (`binaryCoordCount`, `binaryPosteriorMean`, `binaryPosteriorKernel`,
  `map_swap_betaPrior_compProd_binarySampleKernel`).
- `BinaryMoments.lean`: Exact and bounded central moments of Beta, Binomial, and Beta–Binomial
  laws (`binary_posterior_coord_moments`), posterior inner-product
  Chebyshev tail bounds (`binaryJointMeasure_real_inner_posterior_gt_le`), and marginal
  fourth-moment concentration for posterior and sample-mean residuals
  (`binaryJointMeasure_real_norm_sq_sub_posteriorMean_dev_le`,
  `binaryMeanMarginal_real_norm_sq_sampleMean_sub_posteriorMean_dev_le`).
- `BinaryGoodSet.lean`: Binary `IN`-case score decomposition (`binary_in_score_decomp`), null
  (`OUT`) Hoeffding tail and positive-part bounds (`binary_out_posPart_integral_le`,
  `binary_out_tail_le`), subgaussian empirical-covariance spectral-norm
  bound (`binary_empCov_opNorm_tail_le`), and good binary
  realizations (`binaryGoodSet`, `binaryGoodSet_prob_and_moments`).
- `BinaryTheorems.lean`: Robust membership inference for Uniform–Bernoulli binary data
  (`binary_membership_inference`) and binary tracing lower bound
  for differential privacy (`binary_dp_lower_bound`).
- `BinaryGeneralizations.lean`: Prior standard deviation (`binaryPriorSigma`,
  `binaryPriorSigma_sq_eq_variance`), membership inference for accuracy approaching $1/2$
  (`binary_membership_large_alpha`), membership
  inference under concentrated $\mathrm{Beta}(\kappa, \kappa)$ priors
  (`binary_membership_concentrated_prior`), and
  empirical-mean accuracy (`binaryEmpiricalMeanEstimator`, `binaryAccuracy_empiricalMean`).
