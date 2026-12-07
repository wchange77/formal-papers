# Channel Pruning in Quantization-Aware Training (`arXiv:2204.04375v1`)

## Source & Attribution

- **Title**: *Channel Pruning In Quantization-aware Training: An Adaptive Projection-gradient Descent-shrinkage-splitting Method*
- **Author(s)**: Zhijian Li, Jack Xin
- **Copyright**: Copyright © 2022 Zhijian Li, Jack Xin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.04375 (`arXiv:2204.04375v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, optimization objectives, proximal and projection operators, variable-splitting contraction properties, iterative algorithms, adaptive training schedules, and Complementary Transformed-$\ell_1$ ($\mathrm{CTL}_1$) regularization analysis from `arXiv:2204.04375v1` (`Template.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Empirical image-classification experiments (CIFAR-10, CIFAR-100, and ImageNet training runs and benchmark tables) are empirical evaluations outside formal theorem-proving scope, while the underlying CNN tensor spaces, sparsity metrics, schedules, objectives, and algorithms are formalized and instantiated on concrete intended-domain models.

All paper-specific declarations live inside `namespace Papers.arxiv_2204_04375`.

## Modules & Source Correspondence

| Module | Paper Sections | Formalized Content |
|:--- |:--- |:--- |
| [`Papers.arxiv_2204_04375`](Papers/arxiv_2204_04375/) | All | Top-level umbrella re-exporting all four paper modules |
| [`QuantizationAndSplitting`](Papers/arxiv_2204_04375/QuantizationAndSplitting.lean) | Sections 1–2 | Signed $m$-bit quantization subspace $\mathcal{Q}$, non-subspace proof, nearest-point projection $\mathrm{Proj}_{\mathcal{Q}}$, BinaryConnect QAT update, Lasso objective, proximal operator $\mathrm{Prox}_g$, scalar/vector shrinkage equivalence with soft thresholding, deadzone sparsity, ISTA step, ADMM & RVSM Lagrangians and optimality/gradient characterizations, and channel-wise Group Lasso penalty and closed-form proximal operator |
| [`AdaptiveSchedule`](Papers/arxiv_2204_04375/AdaptiveSchedule.lean) | Sections 1, 4–5 | Layered CNN weight spaces (`ChannelWeights`, `ConvLayerWeights`, `ConvNetWeights`), flattening isometry `convNetFlatEquiv`, $\ell_1$ and Group Lasso norms, channel and weight sparsity metrics, channel-to-weight sparsity bounds, separation witness, ResNet56 45th-layer `[64, 64, 3, 3]` instantiation, and piecewise-constant adaptive parameter schedules ($\gamma^t$, $\lambda_1^t$, $\lambda_2^t$, $\beta^t$) with milestone transitions, monotonicity, positivity, and earlier-rescaling comparisons |
| [`ComplementaryTL1`](Papers/arxiv_2204_04375/ComplementaryTL1.lean) | Section 6 | Scalar $\mathrm{CTL}_1$ penalty $\|x\|_{CTL_1, a} = 1 - \frac{\|x\|}{a + \|x\|}$, non-norm proof (`ctl1Scalar_not_norm`), exact $\ell_0$-complement limit $\lim_{a \to 0^+} \|x\|_{CTL_1, a} = 1 - \|x\|_0$, monotonicity in amplitude and shape parameter $a$ ($a = 10^{-3}, 10^{-2}, 10^{-1}$), asymptotic decay, layerwise $\mathrm{CTL}_1$ network penalty, zero-layer collapse lower bound, layer-collapse prevention separation theorem, and $a \to 0^+$ zero-layer counting limit |
| [`AlgorithmsAndWitnesses`](Papers/arxiv_2204_04375/AlgorithmsAndWitnesses.lean) | Sections 3, 6 | Network-level quantization subspace and projection, joint Group Lasso + $\ell_1$ objective, relaxed splitting update with exact quadratic gradient and residual contraction bounds, 200-epoch APGDSM/APGDSSM (`runAlgorithm1`), $\mathrm{CTL}_1$-stabilized augmented objective and 200-epoch algorithm (`runAlgorithm2`), quantization membership of outputs, and concrete 4-bit CNN intended-domain witnesses |

## Formalization Notes

When translating the source preprint (`Template.tex`) into Lean 4, three minor typographical and pseudocode discrepancies in the paper were resolved as follows:

1. **Proximal operator argument variable (Section 2)**: The source text defines $\mathrm{Prox}_g(\mathbf{w}) = \arg\min_{\mathbf{u}} g(\mathbf{u}) + \frac{1}{2}\|\mathbf{u} - \mathbf{x}\|^2$, using $\mathbf{w}$ on the left-hand side and $\mathbf{x}$ on the right-hand side. In `QuantizationAndSplitting.lean`, `proximalMinSet g x` uses a single consistent evaluation point `x` throughout.
2. **Algorithm 1 iterate indexing and subscript (Section 3, Algorithm 1)**: The pseudocode writes $\mathbf{u}^t = \mathrm{Proj}_{\mathcal{Q}}(\mathbf{w}^t)$ prior to computing $\mathbf{w}^t = \mathbf{w}^{t-1} - \alpha \nabla f(\mathbf{u}^t)$, and ends the loop with $\mathbf{w}^t = \mathrm{Prox}_{\lambda_1^t}(\mathbf{w}^t_g)$ containing a stray group subscript $g$. In `AlgorithmsAndWitnesses.lean` (`algorithm1Step`), the projection is evaluated at the preceding iterate $\mathbf{w}^{t-1}$, and entrywise shrinkage (`netShrinkage`) is applied to the full post-gradient/post-splitting weight tensor.
3. **Algorithm 2 iterate indexing, shrinkage argument, and $\lambda_3$ scaling (Section 6, Algorithm 2)**: As in Algorithm 1, the pseudocode writes $\mathbf{u}^t = \mathrm{Proj}_{\mathcal{Q}}(\mathbf{w}^t)$ before $\mathbf{w}^t$ is updated, and writes the shrinkage step as $\mathbf{w}^t = \mathrm{Prox}_{\gamma^t \lambda_1}(\mathbf{w}^{t-1}_g)$. In `AlgorithmsAndWitnesses.lean` (`algorithm2Step`), the projection is evaluated at $\mathbf{w}^{t-1}$ and shrinkage is applied to the post-splitting iterate `w2`. In addition, the Algorithm 2 pseudocode scales $\lambda_2$ and $a$ by $\gamma^t$ while leaving $\lambda_3$ unscaled in $f(\mathbf{u}^t) = l(\mathbf{u}^t) + \gamma^t \lambda_2 \|\mathbf{u}^t\|_{GL} + \lambda_3 \|\mathbf{u}^t\|_{CTL_1, \gamma^t a}$, whereas the Section 6 prose remarks that $\lambda_3$ is also multiplied by $\gamma^t$. The formalization follows the Algorithm 2 pseudocode, with the gradient of the composite objective $f(\mathbf{u}^t)$ supplied abstractly via `gradf` (absorbing $\lambda_3$).
