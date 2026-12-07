# Variational Multichannel Multiclass Segmentation Using Unsupervised Lifting with CNNs

Formalization in Lean 4 of the variational multichannel multiphase segmentation framework,
unsupervised convolutional neural network (CNN) feature lifting, and Gabor filter bank analysis
from Nadja Gruber, Johannes Schwab, Sebastien Court, Elke Gizewski, and Markus Haltmeier.

## Source & Attribution

- **Title**: *Variational multichannel multiclass segmentation using unsupervised lifting with CNNs*
- **Author(s)**: Nadja Gruber, Johannes Schwab, Sebastien Court, Elke Gizewski, Markus Haltmeier
- **Copyright**: Copyright © 2023 Nadja Gruber, Johannes Schwab, Sebastien Court, Elke Gizewski, Markus Haltmeier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.02214 (`arXiv:2302.02214v2`); arXiv cs.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical models, variational energy functionals, closed-form fidelity minimiser sets,
direct-method existence and stability theorems, vanishing-regularisation $\mathcal{Q}$-minimising
limits, two-dimensional CNN decomposition-reconstruction architectures, three-term unsupervised
incoherence losses, $[0, 1]$ feature-map normalisations, and two-dimensional Gabor filter bank
selectivity results in Sections 2 and 3.1 of `arXiv:2302.02214v2` are formalized and proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
additional axioms. Empirical network training trajectories and visual segmentation plots on
Brodatz textures and meningioma CT scans in Section 3 are computational experiments rather than
deductive theorem claims and lie outside the formal deductive scope.

## Module Overview & Source Correspondence

All paper-specific definitions, lemmas, theorems, and instances live inside
`namespace Papers.arxiv_2302_02214`, supported by general two-dimensional convolutional
neural network infrastructure in `PaperLib.NumericalAnalysis.ConvolutionalNetwork`.

| Source Section / Equation | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 2, Eq. (1) | `Papers.arxiv_2302_02214.VariationalModel` | Image space, $BV(\Omega)^K$ admissible simplex $\mathbb{A}$, disjoint $(K+1)$-phase partition $\Sigma_k$, reduced energy $\mathcal{R}_{\phi,\lambda}$, and closed-form fidelity minimiser set $\boldsymbol{A}(\boldsymbol{u}, \boldsymbol{\phi})$ |
| Section 2 (Existence, stability & $\mathcal{Q}$-minimising limits) | `Papers.arxiv_2302_02214.VariationalExistence` | $L^1(\Omega)^K$ continuity of fidelity infima, lower semicontinuity & compactness in $BV(\Omega)^K$, global minimiser existence, feature-perturbation stability, and convergence to $\mathcal{Q}$-minimising solutions as $\lambda \to 0^+$ |
| Subsection 2.1, Fig. 1 (4-block CNN) | `Papers.arxiv_2302_02214.CNNArchitecture` | Three-block $3 \times 3$ decomposition path $\mathbf{\Psi}^\theta$ (32 hidden channels), channel summation, reconstruction block $\tilde{\boldsymbol{\Psi}}^\eta$, $C^n$ smoothness, and $(0, H) \times (0, W) \subset \mathbb{R}^2$ domain embedding |
| Subsection 2.1, Eq. (2) (loss & normalization) | `Papers.arxiv_2302_02214.UnsupervisedLoss` | Three-term unsupervised loss $\mathcal{L}(\theta, \eta)$, non-vanishing norm guarantee, cosine-similarity incoherence bounds, zero-loss characterization, $\sqrt{K}$ orthogonal scaling, and $[0, 1]$ normalisation |
| Section 3.1, Fig. 2 | `Papers.arxiv_2302_02214.GaborLifting` | 2D Gabor kernels, convolution filter banks, exact 3-channel $(\theta, \omega)$ filter parameters and $\lambda = 0.2$, closed-form plane-wave Fourier–Gaussian selectivity, and 3-phase Gabor segmentation |
| Sections 2 & 3 (End-to-end pipeline & witness) | `Papers.arxiv_2302_02214.SegmentationPipeline` | Positive affine rescaling invariance, end-to-end CNN feature lifting + $[0, 1]$ normalisation + variational segmentation existence, and concrete non-vacuity 3-class witness |
| Top-level paper export | `Papers.arxiv_2302_02214` | Public re-export of all paper formalization modules |

## Verification

```bash
lake build PaperLib.NumericalAnalysis.ConvolutionalNetwork
lake exe runLinter --no-build PaperLib.NumericalAnalysis.ConvolutionalNetwork
lake exe module-system Papers.arxiv_2302_02214 PaperLib.NumericalAnalysis.ConvolutionalNetwork
lake exe axioms --module Papers.arxiv_2302_02214
```
