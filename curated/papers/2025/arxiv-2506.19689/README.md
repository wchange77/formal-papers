# When Can We Reuse a Calibration Set for Multiple Conformal Predictions?

Lean 4 formalization of the mathematical theory and experimental case study from A. A. Balinsky and A. D. Balinsky, *"When Can We Reuse a Calibration Set for Multiple Conformal Predictions?"* (`arXiv:2506.19689v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All mathematical definitions, concentration inequalities, reusable-calibration coverage bounds, sequential CNN parameter counts, and numerical bounds in A. A. Balinsky and A. D. Balinsky, *"When Can We Reuse a Calibration Set for Multiple Conformal Predictions?"* (`arXiv:2506.19689v1`), are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Routine tacit side conditions—such as positive expectation `0 < E[Z]` and positive target miscoverage `0 < αtilde` in the rescaled Markov substitution `αtilde = E[Z] · α`, together with `a ≤ b` and `0 ≤ t` in Hoeffding's inequality—are stated explicitly in the formal hypotheses.

## Source & Attribution

- **Title**: *When Can We Reuse a Calibration Set for Multiple Conformal Predictions?*
- **Author(s)**: A. A. Balinsky, A. D. Balinsky
- **Copyright**: Copyright © 2025 A. A. Balinsky, A. D. Balinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19689 (`arXiv:2506.19689v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, concentration inequalities, finite-sample conformal coverage guarantees, neural network architecture parameter counts, numerical calibration bounds, and label-set cardinality bounds in `arXiv:2506.19689v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **E-Test Statistics and Rescaled Markov Calibration**: Expectation-normalized e-variables `Z / E[Z]` (`Statistics.eVariableOfNonneg`), Markov's inequality `P(Z ≥ 1/α) ≤ E[Z] · α`, the rescaled Markov inequality `P(Z ≥ E[Z] / αtilde) ≤ αtilde` (together with the strict-threshold boundary case covering `E[Z] = 0`), and oracle e-conformal marginal coverage at level `1 - αtilde`.
- **Hoeffding's Inequality and Reusable Calibration Guarantees**: One-sided upper- and lower-tail Hoeffding inequalities for independent bounded random variables in `[a, b]`, centered empirical-mean lower bounds, high-probability upper confidence bounds `μ < (1/n ∑ Z_i) + t` on the common expectation `μ`, the Hoeffding-modified Markov inequality
  $$P_{\mathrm{test}}\left(Z \geq \frac{\left(\frac{1}{n} \sum_{i=1}^n Z_i\right) + t}{\tilde{\alpha}}\right) \leq \tilde{\alpha}$$
  holding with calibration probability at least `1 - exp(-2 n t^2 / (b - a)^2)`, simultaneous conditional test coverage across arbitrary families of future prediction tasks using a single calibration sample, and joint product-measure `Statistics.HasMarginalCoverage`.
- **CIFAR-10 Case Study and CNN Architecture**: Exact dataset split identities (`50,000` training + `10,000` test = `60,000` images; `5,000` calibration + `5,000` prediction test), tensor-shape compatibility and exact parameter counts for the 23-layer sequential CNN (`551,722` trainable + `1,152` non-trainable = `552,874` total parameters), exact Hoeffding rate and confidence bounds (`2 · 5000 · (1/50)^2 = 4`, `1 - exp(-4) > 0.98`, `(0.15795493 + 0.02) / 0.2 = 0.88977465 < 0.89`), the strict `> 0.8` coverage guarantee at threshold `0.89`, prediction-set cardinality upper bounds (`≤ 9` classes at threshold `0.89`) and pigeonhole non-emptiness (`τ ≥ 0.9`), empirical size-bucket conservation (`5,000` total test examples), a concrete 10-class intended-domain joint non-vacuity witness, a general `[Nontrivial]` modified-Markov witness, and a zero-expectation sharpness witness.

Empirical model training and dataset evaluation on CIFAR-10 images are experimental procedures reported in the paper; all mathematical statements and architecture calculations associated with them are formalized in full.

## Module Structure

- [`Papers/arxiv_2506_19689.lean`](Papers/arxiv_2506_19689/): Top-level umbrella module re-exporting all paper modules.
- [`Papers/arxiv_2506_19689/Methodology.lean`](Papers/arxiv_2506_19689/Methodology.lean): Formalization of Section 2 (non-conformity measures, centered Hoeffding empirical-mean lower bound, modified Markov inequality, reusable threshold and prediction sets, simultaneous conditional coverage, and joint product-measure coverage on canonical carriers).
- [`Papers/arxiv_2506_19689/CifarCnn.lean`](Papers/arxiv_2506_19689/CifarCnn.lean): Formalization of Section 3 and Section 3.1 (CIFAR-10 dataset dimensions, train/calibration/test splits, and 23-layer sequential CNN tensor compatibility and parameter counts).
- [`Papers/arxiv_2506_19689/CifarCaseStudy.lean`](Papers/arxiv_2506_19689/CifarCaseStudy.lean): Formalization of Section 3.2 (numerical Hoeffding bounds, strict `> 0.8` coverage at cutoff `0.89`, prediction-set cardinality bounds, and Table 1 size-bucket conservation).
- [`Papers/arxiv_2506_19689/Witnesses.lean`](Papers/arxiv_2506_19689/Witnesses.lean): Intended-domain 10-class joint non-vacuity witness, general `[Nontrivial]` modified-Markov witness, and zero-mean Markov sharpness witness.
- `## Formalization Notes`: Formalization formalization notes (`None.`).
- [`PaperLib/Probability/Concentration/Hoeffding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Concentration/Hoeffding.lean): Reusable finite-sum and empirical-mean Hoeffding concentration inequalities for bounded independent random variables.
- [`PaperLib/Statistics/Nonparametric/EConformal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Nonparametric/EConformal.lean): Reusable score-threshold conformal prediction sets, marginal coverage, finite-label probability non-conformity cardinality/pigeonhole bounds, and e-variable oracle coverage theorems.
