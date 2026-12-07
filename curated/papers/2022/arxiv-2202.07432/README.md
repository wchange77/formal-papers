# A precortical module for robust CNNs to light variations

Formalization in Lean 4 (`v4.36.0`) of the mathematical model of the early mammalian visual pathway and precortical convolutional module from R. Fioresi and J. Petkovic, *"A precortical module for robust CNNs to light variations"* (`arXiv:2202.07432v1`).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies identified in the compiled LaTeX source (`jr-iclr-lanl.tex`) of R. Fioresi and J. Petkovic, *"A precortical module for robust CNNs to light variations"* (`arXiv:2202.07432v1`), together with compiling Lean 4 counterexamples and adjusted formulations in [`RetinaTransform.lean`](Papers/arxiv_2202_07432/RetinaTransform.lean).

Note that the main statement of Proposition 3.1 (that the ganglionic activation field $\widetilde{\mathcal{R}}$ is Lipschitz continuous on $\widetilde{E}$) is **true**; the three discrepancies below occur in the statement of Equation (5) and intermediate proof steps of Appendix A.

---

### 1. Strict inequality at $p = q$ in Equation (5)

- **Source location**: `arXiv:2202.07432v1`, Appendix A, Equation (5) (line 947 of `jr-iclr-lanl.tex`).
- **Source statement**: The proof seeks $L \in \mathbb{R}$ such that
  $$|\mathcal{S}(p) - \mathcal{S}(q)| < L\,\|p - q\| \qquad \text{for all } p = (x_p, y_p),\, q = (x_q, y_q) \in E.$$
- **Note**: When $p = q$, both sides equal $0$, so the strict inequality $0 < 0$ is false for every $L \in \mathbb{R}$.
- **Lean counterexample**: `Papers.arxiv_2202_07432.PrecorticalVision.not_strict_lipschitz_at_diag` in [`RetinaTransform.lean`](Papers/arxiv_2202_07432/RetinaTransform.lean), instantiated on the compact simply connected disc $D = \overline{B}(0, 1)$, $\rho = 1$, $\varepsilon = 1/2$, constant receptorial field $\mathcal{R} \equiv 1$, and $p = q = 0$.
- **Formalization**: Replace $<$ by $\leq$ for all $p, q \in \mathbb{R}^2$ (`Papers.arxiv_2202_07432.PrecorticalVision.abs_receptorIntegralTransform_sub_le` and `Papers.arxiv_2202_07432.PrecorticalVision.lipschitzWith_receptorIntegralTransform`), or restrict strict inequality to $p \neq q$ with $L = 2\pi(3\rho - 2\varepsilon)(\max(M, 0) - \min(N, 0)) + 1$ (`Papers.arxiv_2202_07432.PrecorticalVision.abs_receptorIntegralTransform_sub_lt_of_ne`).

---

### 2. Disjoint-disc set difference in Case 1 ($\|p - q\| > 2\rho$)

- **Source location**: `arXiv:2202.07432v1`, Appendix A, Case 1 of the proof of Proposition A.1 (restating Proposition 3.1; lines 963–969 of `jr-iclr-lanl.tex`).
- **Source statement**: In Case 1 ($\|p - q\| > 2\rho$), the text writes:
  > "this implies that $A \smallsetminus B = B \smallsetminus A = \varnothing$. In this case $|\int_{A \smallsetminus B} M\,du\,dv - \int_{B \smallsetminus A} N\,du\,dv| = (M - N)\,\pi \rho^2$."
- **Note**: For $\rho > 0$ and $\|p - q\| > 2\rho$, the closed discs $A = U_\rho(x_p, y_p)$ and $B = U_\rho(x_q, y_q)$ are disjoint ($A \cap B = \varnothing$), so $A \smallsetminus B = A$ and $B \smallsetminus A = B$ each have Lebesgue measure $\pi\rho^2$ rather than being empty. (If $A \smallsetminus B$ and $B \smallsetminus A$ were empty, both integrals would vanish instead of evaluating to $(M - N)\pi\rho^2$.)
- **Lean counterexample**: `Papers.arxiv_2202_07432.PrecorticalVision.disjoint_closedBalls_diff_nonempty` in [`RetinaTransform.lean`](Papers/arxiv_2202_07432/RetinaTransform.lean), instantiated on $D = \overline{B}(0, 4)$, $\rho = 1$, $p = (0, 0)$, and $q = (3, 0)$ (so $\|p - q\| = 3 > 2\rho$), proving $U_1(p) \cap U_1(q) = \varnothing$, $(U_1(p) \smallsetminus U_1(q)).\text{Nonempty}$, and $\mu(U_1(p) \smallsetminus U_1(q)) = \pi \neq 0$.
- **Formalization**: From $A \cap B = \varnothing$ when $\|p - q\| > 2\rho$, deduce $A \smallsetminus B = A$ and $B \smallsetminus A = B$, giving $\mu(A \smallsetminus B) = \pi\rho^2 < \frac{\pi\rho}{2}\|p - q\| \leq 2\pi\rho\|p - q\|$.

---

### 3. Omission of the center-surround kernel $\mathcal{K}$ in the integral bound

- **Source location**: `arXiv:2202.07432v1`, Appendix A, lines 954–960 and 978–980 of `jr-iclr-lanl.tex`.
- **Source statement**: Writing $A = U_\rho(x_p, y_p)$ and $B = U_\rho(x_q, y_q)$, the proof writes:
  $$|\mathcal{S}(p) - \mathcal{S}(q)| = \left|\int_A S(u, v)\,du\,dv - \int_B S(u, v)\,du\,dv\right| \leq \left|\int_{A \smallsetminus B} M\,du\,dv - \int_{B \smallsetminus A} N\,du\,dv\right| = (M - N)\,\mu(A \smallsetminus B).$$
- **Note**: The center-surround kernel $\mathcal{K}$ depends on the center $(x_p, y_p)$ vs. $(x_q, y_q)$ and changes sign across the inner circle of radius $\rho - \varepsilon$ inside $U_\rho$. Consequently, the integrals over $A \cap B$ do not cancel when $\mathcal{K}$ is present, and the intermediate bound $|\mathcal{S}(p) - \mathcal{S}(q)| \leq (M - N)\,\mu(U_\rho(p) \smallsetminus U_\rho(q))$ can fail whenever $0 < \varepsilon < \rho$. (Additionally, when $U_\rho(p)$ intersects $\mathbb{R}^2 \smallsetminus D$, the zero extension of $S$ outside $D$ takes values in $[\min(N, 0), \max(M, 0)]$ rather than $[N, M]$.)
- **Lean counterexample**: `Papers.arxiv_2202_07432.PrecorticalVision.not_bound_by_outer_diff_volume` in [`RetinaTransform.lean`](Papers/arxiv_2202_07432/RetinaTransform.lean), taking the compact simply connected disc $D = \overline{B}(0, 12)$, $\rho = 10$, $\varepsilon = 2$, the on-center kernel ($\pm 1 = +1$ on the inner disc of radius $8$ and $-1$ on the outer annulus $8 < r \leq 10$), $p = (0, 0)$, $q = (2, 0)$, and $S = \mathbf{1}_{U_8(p)}$ (so $0 \leq S \leq 1$, $N = 0$, $M = 1$). Then $\mathcal{S}(p) = \mu(U_8(p))$ while $\mathcal{S}(q) = \mu(U_8(p) \cap U_8(q)) - \mu(U_8(p) \smallsetminus U_8(q))$, giving
  $$|\mathcal{S}(p) - \mathcal{S}(q)| = 2\,\mu(U_8(p) \smallsetminus U_8(q)) \geq \frac{204}{5} = 40.8 > 40 \geq (1 - 0)\,\mu(U_{10}(p) \smallsetminus U_{10}(q)).$$
- **Formalization**: Express the kernel on $\mathbb{R}^2$ via the two-disc indicator identity $\mathcal{K}(p, w) = \pm\bigl(2\,\mathbf{1}_{U_{\rho - \varepsilon}(p)}(w) - \mathbf{1}_{U_\rho(p)}(w)\bigr)$ (`Papers.arxiv_2202_07432.PrecorticalVision.centerSurroundKernel_eq_indicator_sub`) and apply the symmetric-difference disc area bound $\mu(U_r(p) \smallsetminus U_r(q)) \leq 2\pi r \|p - q\|$ (`Papers.arxiv_2202_07432.PrecorticalVision.volume_real_closedBall_diff_le`) separately at $r = \rho - \varepsilon$ and $r = \rho$. This yields the valid global Lipschitz bound
  $$|\mathcal{S}(p) - \mathcal{S}(q)| \leq 2\pi(3\rho - 2\varepsilon)(\max(M, 0) - \min(N, 0))\,\|p - q\|$$
  (`Papers.arxiv_2202_07432.PrecorticalVision.abs_receptorIntegralTransform_sub_le` and `Papers.arxiv_2202_07432.PrecorticalVision.lipschitzWith_receptorIntegralTransform`), and likewise for $\widetilde{\mathcal{R}}$ along $G : E \simeq_i \widetilde{E}$ (`Papers.arxiv_2202_07432.PrecorticalVision.abs_ganglionicActivation_sub_le` and `Papers.arxiv_2202_07432.PrecorticalVision.lipschitzWith_ganglionicActivation`).

## Source & Attribution

- **Title**: *A precortical module for robust CNNs to light variations*
- **Authors**: R. Fioresi, J. Petkovic
- **Source**: [https://arxiv.org/abs/2202.07432](https://arxiv.org/abs/2202.07432) (`arXiv:2202.07432v1`, submitted 2022-02-15, updated 2022-02-21)
- **Copyright**: Copyright © 2022 R. Fioresi and J. Petkovic, retained under the license below.
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided as-is without warranties of any kind, express or implied (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2202.07432.lean`, `Papers/arxiv-2202.07432/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, propositions, and proofs of `arXiv:2202.07432v1` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Boundaries

All formal definitions, propositions, and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `sorry`, external axioms, or unproven conjectures:

1. **Formalized mathematical theory (Sections 3, 4, 5, and Appendix A)**:
   - **Retinal and ganglionic layers (`RetinaTransform.lean`)**: compact simply connected planar domains $E, \widetilde{E} \subset \mathbb{R}^2$, bounded receptorial activation fields $\mathcal{R} : E \to \mathbb{R}$, center-surround receptive discs $U_\rho(x, y)$ and sign-alternating kernels $\mathcal{K}$, ganglionic integral transform $\widetilde{\mathcal{R}}$ along an isometry $G : E \simeq_i \widetilde{E}$, and Lipschitz continuity with explicit constant $2\pi(3\rho - 2\varepsilon)(\max(M, 0) - \min(N, 0))$, together with counterexamples and adjusted formulations for three proof-step discrepancies in Appendix A.
   - **Primary visual cortex V1 (`VisualCortex.lean`)**: directional vector field $Z(\theta) = -\sin\theta\,\partial_x + \cos\theta\,\partial_y$ on $D \times S^1$, regular locus $\mathrm{reg}(D) = \{p \in D \mid dF(p) \neq (0, 0)\}$, unique global maximum orientation map $\Theta : \mathrm{reg}(D) \to S^1$, continuity on $\mathrm{reg}(D)$ and $C^\infty$ smoothness on open regular domains, regular level-set and locally flat smooth graph submanifold structures, exact analysis of the Figure 3 radial-bump level-circle tangent example $F(x, y) = -(1 + (0.04(x^2 + y^2))^{100})^{-1}$, retinotopic transport, and the orientation fiber bundle $\mathcal{E} = V \times S^1 \to V$.
   - **Precortical CNN module and light-variation invariance (`PrecorticalCNN.lean`)**: multichannel 2D images, mean-offset ($\mu$) and contrast-scaling ($\sigma$) image transformations, odd-kernel-size 2D convolution blocks with padding $(\text{kernel\_size} - 1)/2$ and $\tanh$ activation, the 3-layer precortical module, modified LeNet-5 and RetiLeNet architectures (Figure 2), discrete lattice sampling of the center-surround kernel $\mathcal{K}$, exact interior and circular-padded luminosity-shift invariance for zero-sum filters, boundary-ring stability bounds, $1/\sigma$ contrast-scaling linearity ($\sigma \neq 0$) with bounded $(-1, 1)$ $\tanh$ gain-tuning compression, and end-to-end RetiLeNet shift invariance.
2. **Non-formalized prose and empirical benchmarks**:
   - Sections 1 and 2 contain biological and historical motivation without formal mathematical statements.
   - Section 5.1 (Table 1 and Figures 4–9) reports stochastic gradient (ADAM) training runs and empirical classification accuracies on MNIST, FashionMNIST, and SVHN under $(\mu, \sigma)$ sweeps. Those empirical training experiments lie outside deductive theorem proving; the architectural definitions and exact/quantitative stabilization mechanisms underlying them are formalized in `PrecorticalCNN.lean`.

## Module Overview & Source Correspondence

All Lean declarations below live in the namespace `Papers.arxiv_2202_07432.PrecorticalVision`.

| Source Reference (`arXiv:2202.07432v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3, Eq. (1) (hemiretinal receptorial layer) | [`RetinaTransform.lean`](Papers/arxiv_2202_07432/RetinaTransform.lean) | `IsCompactSimplyConnected`, `IsBoundedField`, `IsBoundedBetween`, `extendByZero` |
| Section 3, Eq. (2) & Fig. 1 (center-surround kernel & ganglionic transform) | [`RetinaTransform.lean`](Papers/arxiv_2202_07432/RetinaTransform.lean) | `receptiveDisc`, `centerSurroundKernel`, `centerSurroundKernel_eq_indicator_sub`, `ganglionicActivation` |
| Section 3, Prop. 3.1 & Appendix A (Prop. A.1) | [`RetinaTransform.lean`](Papers/arxiv_2202_07432/RetinaTransform.lean) | `volume_real_closedBall_diff_le`, `abs_ganglionicActivation_sub_le`, `lipschitzWith_ganglionicActivation`, `lipschitzWith_receptorIntegralTransform` |
| Appendix A, Eq. (5) & Cases 1–2 (proof discrepancies & repairs) | [`RetinaTransform.lean`](Papers/arxiv_2202_07432/RetinaTransform.lean) | `not_strict_lipschitz_at_diag`, `abs_receptorIntegralTransform_sub_lt_of_ne`, `disjoint_closedBalls_diff_nonempty`, `not_bound_by_outer_diff_volume` |
| Section 3, lines 429–460 (retinotopic map $E \simeq_i V$) | [`VisualCortex.lean`](Papers/arxiv_2202_07432/VisualCortex.lean) | `retinotopicCorticalField`, `lipschitzWith_retinotopicCorticalField` |
| Section 4, Def. 4.1 ($Z(\theta)$, $\mathrm{reg}(D)$, $\Theta$) | [`VisualCortex.lean`](Papers/arxiv_2202_07432/VisualCortex.lean) | `directionalField`, `directionalField_circleExp`, `cortexVectorField`, `IsRegularPlanarPoint`, `regularLocus`, `orientationMap` |
| Section 4, Prop. 4.2, Part (1) (unique maximum) | [`VisualCortex.lean`](Papers/arxiv_2202_07432/VisualCortex.lean) | `orientationAt`, `directionalField_le_gradNorm`, `directionalField_orientationAt`, `existsUnique_max_directionalField` |
| Section 4, Prop. 4.2, Part (2) (continuity & smoothness) | [`VisualCortex.lean`](Papers/arxiv_2202_07432/VisualCortex.lean) | `continuous_orientationMap`, `contMDiff_ambientOrientation`, `contMDiff_orientationMap_interior` |
| Section 4, Prop. 4.2, Part (3) (submanifold & graph) | [`VisualCortex.lean`](Papers/arxiv_2202_07432/VisualCortex.lean) | `isRegularValue_angularDerivLevelFn`, `isSmoothEmbedding_angularDerivLevelFiber`, `isSmoothEmbedding_ambientOrientation_graph`, `isLocallyFlat_ambientOrientation_graph`, `isEmbedding_orientationMap_graph` |
| Section 4, Fig. 3 (radial bump example) | [`VisualCortex.lean`](Papers/arxiv_2202_07432/VisualCortex.lean) | `radialBumpField`, `isRegularPlanarPoint_radialBumpField_iff`, `orientationAt_radialBumpField_eq`, `radialBump_tangent_orthogonal`, `directionalField_radialBumpField_quarter_angles` |
| Section 4, lines 650–659 (orientation bundle $\mathcal{E} = V \times S^1 \to V$) | [`VisualCortex.lean`](Papers/arxiv_2202_07432/VisualCortex.lean) | `OrientationBundle`, `OrientationTotalSpace`, `isHomeomorphicTrivialFiberBundle_orientationBundle`, `orientationSection`, `manifoldOrientationSection`, `contMDiff_manifoldOrientationSection` |
| Section 5, lines 701–713 & Fig. 5 (mean offset & contrast scaling) | [`PrecorticalCNN.lean`](Papers/arxiv_2202_07432/PrecorticalCNN.lean) | `Image2D`, `meanOffset`, `imageVariance_meanOffset`, `contrastScale`, `imageMean_contrastScale`, `imageVariance_contrastScale`, `meanOffset_contrastScale_comm` |
| Section 5, lines 680–700 & Fig. 4 (precortical module & RetiLeNet) | [`PrecorticalCNN.lean`](Papers/arxiv_2202_07432/PrecorticalCNN.lean) | `ConvFilter2D`, `conv2dSame`, `conv2dCircular`, `tanhConv2dBlock`, `precorticalModule`, `lenet5Forward`, `retiLeNetForward`, `discreteCenterSurroundFilter` |
| Section 5, lines 778–798 (luminosity invariance & contrast gain tuning) | [`PrecorticalCNN.lean`](Papers/arxiv_2202_07432/PrecorticalCNN.lean) | `conv2dSame_meanOffset_zeroSum_interior`, `tanhConv2dBlock_meanOffset_zeroSum_interior`, `conv2dCircular_meanOffset_zeroSum`, `imageMean_conv2dCircular_zeroSum`, `abs_conv2dSame_meanOffset_sub_le`, `conv2dSame_contrastScale_interior`, `tanhConv2dBlock_contrastScale_gainTuning`, `retiLeNetCircularFirst_meanOffset` |
