# Analyzing Deviations of Dyadic Lines in Fast Hough Transform (`arXiv:2311.10064v1`)

Complete Lean 4 formalization of Gleb Smirnov and Simon Karpenko, *Analyzing Deviations of Dyadic Lines in Fast Hough Transform* (`arXiv:2311.10064v1`).

## Formalization Notes

Two minor mathematical discrepancies appear in the compiled LaTeX source (`main.tex`, `arXiv:2311.10064v1`, *Analyzing Deviations of Dyadic Lines in Fast Hough Transform* by Gleb Smirnov and Simon Karpenko):

### 1. Explicit formula for the twisted transfer operator (Section 5, Eq. (5.4))

- **Location**: Section 5, `main.tex:842` and Eq. (5.4) (`main.tex:846-854`).
- **Source statement**: For $x \in (0, 1)$, the text writes $f(1/2 + x/2) = 1 - x/2$ and consequently writes
  $$(L_\xi h)(x) = \frac{1}{4}\left(h\left(\frac{x}{2}\right)\left(1 + e^{i\xi(-x/2)}\right) + h\left(\frac{1}{2} + \frac{x}{2}\right)\left(1 + e^{i\xi(1 - x/2)}\right)\right).$$
- **Issue**: By the definition of the centered sawtooth function $f(y) = -y$ for $y \in [0, 1/2)$ and $f(y) = 1 - y$ for $y \in [1/2, 1)$ (`main.tex:666-669`), for every $x \in (0, 1)$ we have $1/2 + x/2 \in (1/2, 1)$, so
  $$f\left(\frac{1}{2} + \frac{x}{2}\right) = 1 - \left(\frac{1}{2} + \frac{x}{2}\right) = \frac{1 - x}{2} \neq 1 - \frac{x}{2}.$$
  Using $1 - x/2$ in Eq. (5.4) disagrees with Eq. (5.3) (`main.tex:837`), $(L_\xi h)(x) = L_0(\tfrac{1}{2}(1 + e^{i\xi f})h)(x)$, and breaks Nagaev's identity $\varphi_p(\xi) = \int_0^1 L_{\xi/\sqrt{p}}^p 1\,dx$ (`main.tex:857-860`).
- **Formalized counterexample & repair**:
  - `Defs.lean` defines `twistedTransferOp` matching Eq. (5.4) literally, and [`Errata.lean`](Papers/arxiv_2311_10064/Errata.lean) proves `erratum_explicit_twistedTransferOp_counterexample`, showing that at $x = 1/2 \in (0, 1)$ and $\xi = 2\pi$, $f(1/2 + x/2) = 1/4 \neq 3/4 = 1 - x/2$ and `twistedTransferOp (2 * Real.pi) (fun _ ↦ 1) (1 / 2)` (imaginary part $-1/2$) differs from Eq. (5.3) (imaginary part $0$).
  - [`TransferOperator.lean`](Papers/arxiv_2311_10064/TransferOperator.lean) defines `exactTwistedTransferOp` with phase $(1 - x)/2$, proves its equivalence with Eq. (5.3) on $(0, 1)$ (`exactTwistedTransferOp_eq_transferOpZero_on_Ioo`), and establishes Nagaev's identity (`integral_charFunProduct_eq_integral_iter_exactTwistedTransferOp`). Using this corrected operator, [`NagaevLimit.lean`](Papers/arxiv_2311_10064/NagaevLimit.lean) completes the proof of Proposition 3.

### 2. Strict inequality at $\xi = 0$ in Lemma 2 (Section 5)

- **Location**: Section 5, Lemma 2 (`main.tex:729-741`, specifically line 738).
- **Source statement**: For all $p$ and $\xi \in \mathbb{R}$,
  $$\left|\int_0^1 u_p - 2^{-p}\sum_{x \in \Delta_p} u_p\right| < C|\xi|/\sqrt{p}.$$
- **Issue**: At $\xi = 0$, the left-hand side equals $|1 - 1| = 0$ while the right-hand side equals $C \cdot 0 / \sqrt{p} = 0$, so the strict inequality $0 < 0$ fails for every $C \in \mathbb{R}$. The proof (`main.tex:798`) in fact establishes the non-strict bound $\le |\xi|(1 - 2^{-p}) / (2\sqrt{p}) \le |\xi|/\sqrt{p}$.
- **Formalized counterexample & repair**:
  - [`Errata.lean`](Papers/arxiv_2311_10064/Errata.lean) proves `erratum_riemann_approx_strict_ineq_counterexample`, showing that the strict inequality fails at $\xi = 0$ for every $p \ge 1$ and $C \in \mathbb{R}$.
  - [`RiemannApprox.lean`](Papers/arxiv_2311_10064/RiemannApprox.lean) proves the sharp non-strict inequalities `norm_integral_charFunProduct_sub_sum_le` and `norm_integral_charFunProduct_sub_sum_le_div_sqrt` for all $p \ge 1$ and $\xi \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Analyzing Deviations of Dyadic Lines in Fast Hough Transform*
- **Author(s)**: Gleb Smirnov, Simon Karpenko
- **Copyright**: Copyright © 2023 Gleb Smirnov, Simon Karpenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.10064 (`arXiv:2311.10064v1`); arXiv cs.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2311_10064` and are exported through [`Papers/arxiv_2311_10064.lean`](Papers/arxiv_2311_10064/):

- [`Defs.lean`](Papers/arxiv_2311_10064/Defs.lean): Basic dyadic lines `basicDyadicLine` (`D(x, 2^i)`), dyadic lines `dyadicLine` (`D(x, t)`), deviations `dyadicDeviation` (`E(x, t)`), left-right reflection symmetry `dyadicDeviation_reflect_left`, binary vector cyclic shifts `cyclicShiftVec`, linear forms `dyadicLinearFormMax` and `dyadicLinearFormVar`, the circulant matrix `dyadicCirculantMat`, repeating binary points `repeatingBinaryPoint`, centered sawtooth map `sawtoothCentered`, doubling map `doublingMap`, characteristic-function product `charFunProduct`, transfer operators `transferOpZero` and `twistedTransferOp`, and the uniform `2^p × 2^p` image space (`uniformImagePMF`, `uniformImageMeasure`, `dyadicDeviationRV`, `normalizedDeviationRV`).
- [`MaxDeviation.lean`](Papers/arxiv_2311_10064/MaxDeviation.lean): Worst-case upper bound `abs_dyadicDeviation_le` (`|E(x, t)| ≤ p / 6`) and sharpness for even `p` `exists_dyadicDeviation_eq_div_six_of_even` via discrete Fourier diagonalization of the circulant matrix (Proposition 1).
- [`Moments.lean`](Papers/arxiv_2311_10064/Moments.lean): Trace formula `uniformHypercube_expectation_quadForm` (Lemma 1), vanishing mean `dyadicDeviation_expectation_eq_zero`, exact second moment `dyadicDeviation_second_moment_eq`, exact variance `dyadicDeviation_variance_eq` (`Var E(x, t) = (p / 48)(1 - 1 / (2^p - 1))`), and Markov bound `dyadicDeviation_markov_bound` (Proposition 2).
- [`RiemannApprox.lean`](Papers/arxiv_2311_10064/RiemannApprox.lean): Orbit expansion `sawtoothCentered_doublingMap_iter_repeatingBinaryPoint`, characteristic-function identity `charFun_dyadicDeviation_div_sqrt_eq_sum`, and Riemann-sum approximation bound `norm_integral_charFunProduct_sub_sum_le` / `norm_integral_charFunProduct_sub_sum_le_div_sqrt` (Section 5, Lemma 2).
- [`TransferOperator.lean`](Papers/arxiv_2311_10064/TransferOperator.lean): Ruelle transfer operator adjoint identity `integral_transferOpZero_mul`, invariance of integral `integral_transferOpZero`, exact twisted transfer operator `exactTwistedTransferOp`, Nagaev's product-to-iterate identity `integral_charFunProduct_eq_integral_iter_exactTwistedTransferOp`, and `C^1` resolvent existence `exists_resolventC1`.
- [`NagaevLimit.lean`](Papers/arxiv_2311_10064/NagaevLimit.lean): Third-order `C^1` spectral perturbation asymptotics `tendsto_integral_iter_exactTwistedTransferOp`, characteristic-function limit `tendsto_charFun_normalizedDeviation`, convergence in distribution `tendstoInDistribution_normalizedDeviation`, and uniform Kolmogorov convergence `tendsto_sup_abs_cdf_sub_stdNormalCDF` and `tendsto_sup_abs_prob_lt_sub_stdNormalCDF` (Proposition 3).
- [`Errata.lean`](Papers/arxiv_2311_10064/Errata.lean): Concrete `n = 8` (`p = 3`) diagram values `figure_n8_dyadicLines` matching the TikZ figures in Section 1, and compiling counterexamples `erratum_explicit_twistedTransferOp_counterexample` and `erratum_riemann_approx_strict_ineq_counterexample` for the two formalization notes.

## Scope & Verification

Every mathematical definition, intermediate lemma, proposition, and proof in `arXiv:2311.10064v1` (Propositions 1, 2, and 3, the circulant spectral and trace lemmas, Lemma 2, and Nagaev's transfer-operator central limit argument) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`s. See `## Formalization Notes` for two minor formula discrepancies in the preprint that are documented with compiling counterexamples and proved in amended form.
