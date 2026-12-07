# Randomized Multiple Model Multiple Hypothesis Tracking (`arXiv:2105.01379v1`)

Lean 4 formalization of *Randomized Multiple Model Multiple Hypothesis Tracking*
(`arXiv:2105.01379v1`) by Haiqi Liu, Xiaojing Shen, Zhiguo Wang, Fanqin Meng, Junfeng Wang, and
Pramod K. Varshney.

## Source & Attribution

- **Title**: *Randomized Multiple Model Multiple Hypothesis Tracking*
- **Author(s)**: Haiqi Liu, Xiaojing Shen, Zhiguo Wang, Fanqin Meng, Junfeng Wang, Pramod, Varshney
- **Copyright**: Copyright © 2021 Haiqi Liu, Xiaojing Shen, Zhiguo Wang, Fanqin Meng, Junfeng Wang, Pramod, Varshney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01379 (`arXiv:2105.01379v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, propositions, corollaries, and proofs in Sections 2–4 and Appendices
A–D of `arXiv:2105.01379v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Multi-model 0-1 integer programming (IP) and linear programming (LP) relaxation** (Sections 2.1
  and 3.1, Proposition 2): $N$-scan local and global hypotheses, negative log-likelihood track
  costs, monotonic equivalence between product-likelihood maximization and linear cost
  minimization, reduction to single-model multidimensional assignment (MDA) when $S_n = 1$, and
  proof that the LP relaxation achieves an expected log-posterior no worse than any feasible 0-1 IP
  assignment.
- **Random Coefficient Matrices Kalman Filter (RCMKF)** (Section 2.2, Proposition 1, and Appendix
  B): algebraic core (`rcmkfStep`, `Matrix.pinv` Joseph-form completion-of-squares, Loewner, and
  trace identities), genuine probability-space random-coefficient dynamic system (`IsRCMKFSystem`
  via `Measure.infinitePi` under independence Conditions 1–3), Appendix B zero-mean, temporal and
  cross-noise uncorrelatedness, effective noise covariance, and second-moment propagation proofs,
  and Proposition 1 global linear minimum-variance (LMMSE) recursive state estimation optimality
  over arbitrary affine functions of measurement histories with exact error covariance tracking and
  $P$-a.e. uniqueness.
- **Multi-target randomized filtering, LP-to-IP equivalence, and block-diagonal decoupling**
  (Sections 3.2–3.5, Proposition 3, Corollary 1, and Appendices C–D): marginal target-measurement
  and target-model probability distributions, stacked multi-target randomized state and measurement
  equations, exact equivalence of the LP relaxation and 0-1 IP under target-wise minimal costs and
  zero dummy-target costs, end-to-end wiring from Proposition 3 into block-diagonal decoupling of the
  predicted covariance, innovation covariance, Moore–Penrose pseudoinverse, Kalman gain, and
  updated covariance across unshared and shared measurements, cubic matrix-inversion operation
  bounds $(R_1 - \hat{R}_1) m^3 + (\hat{R}_1 m)^3 \le (R_1 m)^3$, and track initialization and
  termination criteria.
- **Likelihood recursion and kinematic models** (Appendix A and Section 4): clutter-and-birth
  likelihood ratio decomposition, closed-form $n$-step ahead pseudo-measurement prediction and
  innovation covariance recursions, four-dimensional Constant Velocity (CV) and Coordinated Turn
  (CT) state transition matrices, continuous white-noise acceleration process noise covariance,
  IMM Markov mode transition probability matrices, and concrete intended-domain benchmark
  instantiations (the empirical Monte Carlo simulation plots in Figs. 1–3
  (``–``) of Section 4 are not part of the formal development).

## Formalization Notes

None.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2.1 | Multi-model MHT hypothesis space, 0-1 IP, single-model MDA reduction | `Papers/arxiv_2105_01379/DataAssociation.lean` |
| Section 2.2 | RCMKF algebraic core, `rcmkfStep`, `Matrix.pinv` Joseph-form identities | `Papers/arxiv_2105_01379/RandomCoeffKalman.lean` |
| Section 2.2 & Appendix B | Probability-space system `IsRCMKFSystem`, noise uncorrelatedness, second moments | `Papers/arxiv_2105_01379/StochasticRCMKF.lean` |
| Section 2.2 (Proposition 1) | Recursive `rcmkfFilterSeq`, error covariance tracking, global LMMSE optimality | `Papers/arxiv_2105_01379/Proposition1LMMSE.lean` |
| Section 3.1 | Randomized data association LP relaxation and Proposition 2 | `Papers/arxiv_2105_01379/DataAssociation.lean` |
| Sections 3.2–3.3 | Marginal association probabilities and multi-target random equations | `Papers/arxiv_2105_01379/DataAssociation.lean`, `Papers/arxiv_2105_01379/MultiTargetTracking.lean` |
| Section 3.4 & Appendix C | Equivalence of 0-1 IP and LP relaxation (Proposition 3) | `Papers/arxiv_2105_01379/DataAssociation.lean` |
| Section 3.4 & Appendix D | Block-diagonal innovation covariance decoupling and complexity (Corollary 1) | `Papers/arxiv_2105_01379/MultiTargetTracking.lean`, `Papers/arxiv_2105_01379/Corollary1Wiring.lean` |
| Section 3.5 | Track initialization LP and track termination rules | `Papers/arxiv_2105_01379/DataAssociation.lean` |
| Section 4 | 4D CV/CT kinematic transition matrices, process noise, IMM mode matrices | `Papers/arxiv_2105_01379/MultiTargetTracking.lean` |
| Appendix A | Likelihood formula and $n$-step pseudo-measurement prediction recursion | `Papers/arxiv_2105_01379/DataAssociation.lean` |
