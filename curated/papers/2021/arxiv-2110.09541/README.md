# Wideband and Entropy-Aware Deep Soft Bit Quantization (`arXiv:2110.09541v1`)

Lean 4 formalization of the mathematical definitions, lemmas, and theorems in Marius Arvinte and Jonathan I. Tamir, *Wideband and Entropy-Aware Deep Soft Bit Quantization* (`arXiv:2110.09541v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing Marius Arvinte and Jonathan I. Tamir, *Wideband and Entropy-Aware Deep Soft Bit Quantization* (`arXiv:2110.09541v1`), together with compiling counterexamples and amended formulations.

### 1. Zero-Mean Hypothesis in Lemma 1 (`main.tex:116-119`, `arXiv:2110.09541v1`)

- **Note**: Lemma 1 states that if $\mathbf{X} \in \mathbb{R}^{m \times n}$ has i.i.d. Gaussian entries and $\mathbf{Y} \in \mathbb{R}^n$ is an independent i.i.d. Rademacher random vector, then the entries of $\mathbf{X}\mathbf{Y}$ are i.i.d. Gaussian random variables. This requires the Gaussian entries of $\mathbf{X}$ to have zero mean ($\mu = 0$, which is supplied in Theorem 1 via $\mu_w = 0$). When $\mu \neq 0$, each entry of $\mathbf{X}\mathbf{Y}$ is a symmetric two-component Gaussian mixture $\frac{1}{2}\mathcal{N}(\mu, n\sigma^2) + \frac{1}{2}\mathcal{N}(-\mu, n\sigma^2)$ rather than a Gaussian distribution.
- **Counterexample**: `Papers.arxiv_2110_09541.lemma_one_nonzero_mean_counterexample` (`Papers/arxiv_2110_09541/Counterexamples.lean`) constructs $m = n = 1$ with $X \sim \mathcal{N}(1, 1)$ and an independent Rademacher random variable $Y$, proving that the characteristic function of $X Y$ vanishes at $t = \pi / 2$ whereas the characteristic function of every real Gaussian distribution $\mathcal{N}(\mu', v')$ is nowhere zero.
- **Formalized statement**: `Papers.arxiv_2110_09541.lemma_one` (`Papers/arxiv_2110_09541/GaussianReLU.lean`) explicitly assumes centered Gaussian entries `gaussianReal 0 v` and proves that $\mathbf{X}\mathbf{Y}$ has product Gaussian law $\bigotimes_{i=1}^m \mathcal{N}(0, n v)$ with independent $\mathcal{N}(0, n v)$ components.

### 2. Inverse-Temperature Scaling in Soft Entropy (`main.tex:182`, Section III.C, `arXiv:2110.09541v1`)

- **Note**: Section III.C defines $\tau$ as the *inverse temperature* (annealed via $\tau_t = 40 \times 1.001^t \to +\infty$ in Section IV.A) and states that as $\tau \to \infty$ the soft entropy $\mathcal{H}(\mathbf{z}; \tau)$ converges to the discrete Shannon entropy $H(\mathbf{z}_Q) = -\sum_i p_i \log p_i$, while writing the softmax weights as $\mathrm{softmax}_i(-|z_j - Q_i|^2 / \tau)$ (dividing by $\tau$ rather than multiplying by $\tau$). With division by $\tau$, taking $\tau \to \infty$ sends every softmax weight to $1 / M$, so $\mathcal{H}(\mathbf{z}; \tau)$ converges to $-\frac{1}{M}\sum_{i=1}^M \log p_i$ rather than $-\sum_{i=1}^M p_i \log p_i$.
- **Counterexample**: `Papers.arxiv_2110_09541.softEntropyDivTemp_counterexample` (`Papers/arxiv_2110_09541/Counterexamples.lean`) exhibits a two-point codebook $Q = (0, 1)$ and four samples $z = (0, 0, 0, 1)$ with unique nearest codebook indices $(0, 0, 0, 1)$ and empirical frequencies $p = (3/4, 1/4)$, showing that the $-|z_j - Q_i|^2 / \tau$ soft entropy converges as $\tau \to +\infty$ to $-\frac{1}{2}(\log(3/4) + \log(1/4)) > -\frac{3}{4}\log(3/4) - \frac{1}{4}\log(1/4) = H(\mathbf{z}_Q)$.
- **Formalized statement**: `Papers.arxiv_2110_09541.softAssignment` and `Papers.arxiv_2110_09541.tendsto_softEntropy_atTop` (`Papers/arxiv_2110_09541/SoftEntropy.lean`) use inverse-temperature multiplication $\mathrm{softmax}_i(-\tau |z_j - Q_i|^2)$ and prove convergence to $H(\mathbf{z}_Q)$ as $\tau \to +\infty$ (and along $\tau_t = 40 \times 1.001^t$ in `tendsto_softEntropy_annealed`).

## Source & Attribution

- **Title**: *Wideband and Entropy-Aware Deep Soft Bit Quantization*
- **Author(s)**: Marius Arvinte, Jonathan I. Tamir
- **Copyright**: Copyright © 2021 Marius Arvinte, Jonathan I. Tamir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09541 (`arXiv:2110.09541v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, equations, lemmas, and theorems in Sections II and III of `arXiv:2110.09541v1` (Equations 1–9, Lemma 1, Lemma 2, Theorem 1, and the asymptotic convergence of the soft entropy estimator along the annealing schedule in Section IV.A), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical simulations, neural network training runs, and empirical block-error-rate/rate-distortion plots in Section IV are experimental evaluations and are not formalized here.

## Module Structure

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section II (System Model, Eqs. 1–3) & Sections III.A–B, III.E (Eqs. 4, 5, 8, 9) | `Papers/arxiv_2110_09541/SystemModel.lean` | `awgnChannelOutput`, `mlBitLLR`, `softBit`, `widebandSoftBitMatrix`, `abs_softBit_lt_one`, `tendsto_softBit_atTop`, `weightedMSEDistortion`, `weightedMSEDistortion_eq_zero_iff`, `weightedMSEDistortion_not_symmetric`, `weightedMSEDistortion_not_triangle`, `rowwiseApply`, `uniformCodebook`, `straightThroughBackward`, `hasDerivAt_straightThroughBackward`, `endToEndLoss` |
| Section III.B (Lemma 1, Lemma 2, Theorem 1, Eq. 6) | `Papers/arxiv_2110_09541/GaussianReLU.lean` | `rademacherMeasure`, `gaussianReal_zero_mul_rademacher`, `lemma_one`, `relu`, `integral_relu_gaussianReal`, `integral_relu_sq_gaussianReal`, `variance_relu_gaussianReal`, `oneHiddenLayerOutput`, `theorem_main_general`, `theorem_main`, `theorem_main_variance_lt`, `theorem_main_nonvacuous` |
| Section III.C (Eq. 7) & Section IV.A (Annealing Schedule) | `Papers/arxiv_2110_09541/SoftEntropy.lean` | `softAssignment`, `tendsto_softAssignment_atTop`, `discreteEntropy`, `discreteEntropy_nonneg`, `empiricalFrequency`, `softEntropy`, `tendsto_softEntropy_atTop`, `annealingTemp`, `tendsto_softEntropy_annealed` |
| Source Statement Notes | `Papers/arxiv_2110_09541/Counterexamples.lean` | `lemma_one_nonzero_mean_counterexample`, `softEntropyDivTemp_counterexample` |

## Building

```bash
lake build Papers_arxiv_2110_09541
```
