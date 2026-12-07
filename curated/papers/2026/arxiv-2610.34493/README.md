# Certifying Distributionally Robust Decisions from Projection Observations

Lean 4 formalization of Pouya Ahadi and Kamran Paynabar, *"Certifying Distributionally Robust Decisions from Projection Observations"* (`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493>).

## Source & Attribution

- **Title**: *Certifying Distributionally Robust Decisions from Projection Observations*
- **Author(s)**: Pouya Ahadi, Kamran Paynabar
- **Copyright**: Copyright © 2026 Pouya Ahadi, Kamran Paynabar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34493 (`arXiv:2610.34493v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, theorem, remark, and appendix derivation in `main.tex` (`arXiv:2610.34493v1`) is formalized in `namespace Papers.arxiv_2610_34493` and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**: Projection moment maps and Gaussian response laws; centered-moment Delage–Ye ambiguity sets and exact worst-case linear risk reduction; identification fibers, decision separation, and contrast-value sufficiency; Proposition 1 (strict decision separation without risk-value recovery, including the 35-query $M = 8$ witness); Proposition 2 (one-dimensional contrast profile, rotated second-order-cone reformulation, interval tangent lower bounds, and affine covariance parameterization); coordinatewise and joint-ellipsoid confidence sets and the checkpoint certification rule; Theorem 1 (certificate soundness and Gaussian/Laurent–Massart concentration); Theorem 2 (necessary abstention under indistinguishable response laws) and the change-of-measure expected sample-complexity lower bound; Theorem 3 (fixed-checkpoint certification from outer sets, local modulus bounds, and compactness asymptotics); Proposition 3 (pivot order-statistic calibration, joint ellipsoid coverage, and enclosing ellipsoid certification); the affine star covariance family (Appendix B.1); and the Lagrangian coordinate-box dual lower bound (Appendix E).
- **Excluded (non-theorem numerical experiments)**: Empirical Monte Carlo simulation runs, floating-point solver timings, and benchmark tables in Section 7 and Appendices B–D are computational experiments rather than mathematical claims and are outside the scope of formalization.

## Module Structure

- [`Papers/arxiv_2610_34493.lean`](Papers/arxiv_2610_34493/): Umbrella import module exporting all paper modules.
- [`RiskModel.lean`](Papers/arxiv_2610_34493/RiskModel.lean): Section 3 linear projection moments, Gaussian projection laws, and worst-case risk.
- [`AmbiguityAndDecisions.lean`](Papers/arxiv_2610_34493/AmbiguityAndDecisions.lean): Section 3 Delage–Ye centered-moment ambiguity set, worst-case attainment, optimal decision sets, and `δ`-correctness.
- [`ContrastProfile.lean`](Papers/arxiv_2610_34493/ContrastProfile.lean): Section 4.2 Proposition 2, computational-scope remark, and Appendix A.2 rotated SOC and interval tangent bounds.
- [`StarCovAndBoxDual.lean`](Papers/arxiv_2610_34493/StarCovAndBoxDual.lean): Appendix B.1 affine star covariance family and Appendix E Lagrangian coordinate-box dual lower bounds.
- [`IdentificationAndSeparation.lean`](Papers/arxiv_2610_34493/IdentificationAndSeparation.lean): Section 4.1 fibers, decision separation, contrast-value sufficiency, and runtime certificates.
- [`ProjectionSeparationExample.lean`](Papers/arxiv_2610_34493/ProjectionSeparationExample.lean): Section 4.2 Proposition 1, Appendix A.1, and the 35-query $M = 8$ witness.
- [`CertificateRule.lean`](Papers/arxiv_2610_34493/CertificateRule.lean): Section 5 confidence sets and decision rule, and Section 6 Theorem 1 with Gaussian and Laurent–Massart coverage bounds.
- [`AbstentionAndInformationBound.lean`](Papers/arxiv_2610_34493/AbstentionAndInformationBound.lean): Section 6 Theorem 2 necessary abstention and change-of-measure sample-complexity lower bound.
- [`FixedCheckpointStopping.lean`](Papers/arxiv_2610_34493/FixedCheckpointStopping.lean): Section 6 Theorem 3 fixed-checkpoint certification and compactness asymptotics.
- [`JointRegionCoverage.lean`](Papers/arxiv_2610_34493/JointRegionCoverage.lean): Section 6 Proposition 3 pivot statistic, order-statistic calibration, chi-square tails, and joint ellipsoid coverage.
- [`JointEllipsoidCertification.lean`](Papers/arxiv_2610_34493/JointEllipsoidCertification.lean): Section 6 Proposition 3 enclosing ellipsoid certification implication and concrete Appendix E dual lower bound on `C_j^{joint}`.

## Formalization Notes

Formalization of `main.tex` (`arXiv:2610.34493v1`, *"Certifying Distributionally Robust Decisions from Projection Observations"*, Pouya Ahadi and Kamran Paynabar).
