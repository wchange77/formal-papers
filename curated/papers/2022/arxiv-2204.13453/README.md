# Deep Orientation-Aware Functional Maps (`arXiv:2204.13453v1`)

## Formalization Notes

The notes below record mathematical issues found in the compiled text of Nicolas Donati, Etienne Corman, and Maks Ovsjanikov, *Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape Matching* (`arXiv:2204.13453v1`), together with machine-checked counterexamples and adjusted formulations.

---

### 1. Theorem 3: Complex-Span Step, Implicit Non-Degeneracy, and Bundle-Map Locality

- **Source locations (`arXiv:2204.13453v1`)**:
  - `3meth.tex`, Section 4.3.1, lines 107–111 (statement of Theorem 3).
  - `7sup_theorems.tex`, Appendix A, lines 36–61 (statement and proof of Theorem 3).

#### Description of the Issues

The compiled statement and proof of Theorem 3 assert that if $C$ represents an isometry $\varphi : M \to N$ satisfying $C(F_N) = F_M$ and $Q$ is a complex-linear map transferring feature gradients $Q(\nabla_M F_M) = \nabla_N F_N$, then $(C, Q)$ satisfies Eq. (2) ($\langle X, \nabla_M(f \circ \varphi) \rangle = \langle Q(X), \nabla_N f \rangle$) and $C$ is orientation-preserving. Three mathematical gaps prevent this conclusion without strengthened hypotheses:

1. **Complex-span error in the proof (`7sup_theorems.tex`, line 60)**:
   The proof establishes Eq. (2) for $X = \nabla_M F_{M,r}$ and then concludes:
   > *"So $Q$ and $C$ satisfy Eq. (2) for all complex-linear combination of the gradient descriptors. Therefore, following Theorem 2, $Q$ is the pushforward associated to $\varphi$ and $C$ must be orientation preserving."*

   That inference is false. Although $Q$ is complex-linear ($Q(J_M X) = J_N Q(X)$), Eq. (2) is only preserved under **real** linear combinations of $\nabla_M F_{M,r}$, not under multiplication by $J_M$: extending Eq. (2) to $J_M X$ requires $J_N \circ \mathrm{d}\varphi = \mathrm{d}\varphi \circ J_M$, which fails whenever $\varphi$ reverses orientation ($J_N \circ \mathrm{d}\varphi = -\mathrm{d}\varphi \circ J_M$). In fact, even when $\{\nabla_M F_{M,r}(p)\}$ spans $T_p M$ over $\mathbb{C}$ at **every** point $p \in M$, all stated assumptions can hold for an orientation-reversing isometry $\varphi$, with Eq. (2) failing and $Q$ failing to be any pushforward.

2. **Missing non-degeneracy hypothesis (`3meth.tex`, lines 107–111; `7sup_theorems.tex`, lines 36–43)**:
   No assumption ensures that the feature gradients span the tangent spaces even over $\mathbb{C}$. For example, constant descriptors ($F_M = F_N = 0$) with $Q = 0$ satisfy $C(F_N) = F_M$, complex linearity of $Q$, bundle-map locality over any orientation-reversing isometry $\varphi$, and $Q(\nabla_M F_M) = \nabla_N F_N$, while violating Eq. (2), $Q = \mathrm{d}\varphi$, and orientation preservation.

3. **Missing bundle-map locality hypothesis (`3meth.tex`, lines 46–57; `7sup_theorems.tex`, line 46)**:
   While the proof writes $Q : TM \to TN$ as a vector-bundle map, Section 4.2.2 estimates $Q$ only as a complex-linear linear operator on smooth vector fields ($Q = \mathbf{B}_N \mathbf{B}_M^\dagger$). Even on a compact connected Riemannian surface with $\varphi = \mathrm{id}$ and $\{\nabla_M F_{M,r}(p)\}$ spanning $T_p M$ over $\mathbb{R}$ everywhere, a nonlocal complex-linear operator (such as $Q(X) = X + \int_M X$) can satisfy $Q(\nabla_M F_M) = \nabla_N F_N$ while failing to be $C^\infty(M; \mathbb{R})$-linear over $\varphi$, violating Eq. (2) and failing to be a diffeomorphism pushforward.

#### Verified Counterexamples

All three gaps have counterexamples formalized in Lean 4 on canonical manifolds under standard Lean axioms:

- **Full $\mathbb{C}$-span counterexample on compact connected `UnitAddTorus (Fin 2)`**: [`counterexample_theorem3_complexSpan_torusSwap`](Papers/arxiv_2204_13453/BlockCorrelationCounterexamples.lean) takes $\varphi = \mathrm{torusSwap}$ ($(\theta_0, \theta_1) \mapsto (\theta_1, \theta_0)$), $F_M = F_N = (\cos(2\pi(\theta_0 + \theta_1)), \sin(2\pi(\theta_0 + \theta_1)))$, and $Q = \mathrm{torusFlatPullback}$ ($(Q X)(y) = X(\varphi(y))$ in flat coordinates). Here $C(F_N) = F_M$, $Q$ is a complex-linear $C^\infty(T^2; \mathbb{R})$-bundle morphism over $\varphi$, $Q(\nabla F_M) = \nabla F_N$, and $\{\nabla F_{M,r}(p)\}$ spans $T_p T^2$ over $\mathbb{C}$ at **every** point $p \in T^2$, yet $\mathrm{torusSwap}$ is everywhere orientation-reversing, Eq. (2) fails (`¬ PushforwardInnerEq`), and $Q$ is not the pushforward of any diffeomorphism (`¬ IsPushforwardMap`).
- **Zero-feature counterexample on $\mathbb{C}$**: [`counterexample_theorem3_zero_features_complexPlane`](Papers/arxiv_2204_13453/BlockCorrelationWitnesses.lean) takes $\varphi(z) = \overline{z}$ (`complexConjIsometry`), $F_M = F_N = 0$, and $Q = 0$, satisfying all stated algebraic hypotheses while violating Eq. (2), `IsPushforwardMap`, and orientation preservation.
- **Nonlocal operator counterexample on compact connected `UnitAddTorus (Fin 2)`**: [`counterexample_theorem3_nonlocal_torus`](Papers/arxiv_2204_13453/BlockCorrelationCounterexamples.lean) takes $\varphi = \mathrm{id}$, the four first-mode trigonometric descriptors `torusFourTrigFeat` whose gradients span $T_p T^2$ over $\mathbb{R}$ everywhere, and $Q(X)(y) = X(y) + \int_{T^2} X(z)\,\mathrm{d}z$. This satisfies every hypothesis of the sharp theorem except `IsBundleMapOver`, yet violates `IsBundleMapOver`, `PushforwardInnerEq`, and `IsPushforwardMap`.

#### Adjusted formulation

In [`Papers/arxiv_2204_13453/BlockCorrelation.lean`](Papers/arxiv_2204_13453/BlockCorrelation.lean):

- [`correlation_of_functional_map_blocks`](Papers/arxiv_2204_13453/BlockCorrelation.lean) adds the two sharp hypotheses:
  1. `IsBundleMapOver φ.toDiffeomorph Q` ($Q(h \cdot X) = (h \circ \varphi^{-1}) \cdot Q(X)$ for all $h \in C^\infty(M; \mathbb{R})$), and
  2. `DenseRealGradientSpan I F_M` ($\mathrm{span}_{\mathbb{R}}\{\nabla_M F_{M,r}(p)\} = T_p M$ on a dense subset of $M$).
  Under these hypotheses (assuming Hausdorff smooth Riemannian $2$-manifolds $M, N$ and Riemannian isometry $\varphi$), $Q = \mathrm{d}\varphi$, $(C, Q)$ satisfies Eq. (2), and $\varphi$ is everywhere orientation-preserving.
- [`orientationPreserving_of_preconnected_single_span`](Papers/arxiv_2204_13453/BlockCorrelation.lean) further shows that when $M$ is connected, real-span of $\{\nabla_M F_{M,r}(p_0)\}$ at even a **single** point $p_0 \in M$ already forces $\varphi$ to be everywhere orientation-preserving.

## Source & Attribution

- **Title**: *Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape Matching*
- **Author(s)**: Nicolas Donati, Etienne Corman, Maks Ovsjanikov
- **Copyright**: Copyright © 2022 Nicolas Donati, Etienne Corman, Maks Ovsjanikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13453 (`arXiv:2204.13453v1`); arXiv cs.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, functional map and complex functional map estimators, unsupervised and weakly supervised training losses, symmetry-equivariance mechanisms, Wave Kernel Signature (WKS) invariance, Theorems 1–3, concrete compact flat 2-torus (`UnitAddTorus (Fin 2)`) and complex-plane witnesses, and verified counterexamples for the unstated/inaccurate hypotheses in Theorem 3 from Donati, Corman, and Ovsjanikov (`arXiv:2204.13453v1`).

All declarations live in `namespace Papers.arxiv_2204_13453` and are verified purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Sections 4.4, 5, 6, Appendix B (Tables 1–3 and empirical mesh ablation plots), and Appendix C (`9sup_qualitative.tex`) in the source preprint report neural-network hyperparameters, runtime statistics, and benchmark evaluations on discrete triangular meshes (`FAUST`, `SCAPE`, `SHREC'19`, `SMAL`) without mathematical theorem claims and are outside the scope of mathematical formalization.

## Module Map

- [Papers/arxiv_2204_13453.lean](Papers/arxiv_2204_13453/): Root export module importing all modules below.
- [Papers/arxiv_2204_13453/FunctionalMaps.lean](Papers/arxiv_2204_13453/FunctionalMaps.lean): Moore–Penrose pseudoinverse (`Matrix.pinv`) identities, Frobenius least-squares optimality and minimum-norm uniqueness, binary correspondence matrices (`correspondenceMatrix`), spectral coefficient projections (`spectralCoefficients`, `complexSpectralCoefficients`), least-squares functional map estimators (`estimatedFunctionalMap`, `estimatedComplexFunctionalMap`), and orthogonal/unitary gauge equivariance.
- [Papers/arxiv_2204_13453/MapLosses.lean](Papers/arxiv_2204_13453/MapLosses.lean): Real and complex functional map losses (`orthoLoss`, `isoLoss`, `qOrthoLoss`, `qIsoLoss`, `finalLoss`), regularized estimation objectives (`fmapRegObjective`, `complexFmapRegObjective`), gauge invariance, and anti-holomorphic cancellation under orientation-reversing tangent alignments (`holomorphicFeaturePair`, `antiHolomorphicFeaturePair`).
- [Papers/arxiv_2204_13453/SpectralSymmetry.lean](Papers/arxiv_2204_13453/SpectralSymmetry.lean): Orientation-reversing isometric self-symmetries (`IsOrientationReversingSymmetry`), verified `L²`-orthonormal Laplace–Beltrami eigenbases (`SpectralEigenbasis`) and orthogonal spectral representation matrices (`isometryEigenMatrix`), least-squares spectral functional maps (`fmapBetween`), and the Wave Kernel Signature descriptor (`wksDescriptor`) with intrinsic isometry invariance.
- [Papers/arxiv_2204_13453/UnsupervisedLosses.lean](Papers/arxiv_2204_13453/UnsupervisedLosses.lean): Unsupervised and weakly supervised shape-matching losses (`geodesicDistortionLoss`, `surfmnetLoss`, `spectralMapKernel`, `softGeodesicDistortionLoss`, `cyclicFMLoss`, `weaklySupervisedFMLoss`, `heatKernelMat`, `heatKernelFMLoss`) with nonnegativity and exact isometry invariance.
- [Papers/arxiv_2204_13453/SymmetryAmbiguity.lean](Papers/arxiv_2204_13453/SymmetryAmbiguity.lean): **Theorem 1** at the point-correspondence level (`theorem_symmetry_ambiguity_correspondence`), smooth feature-assignment level (`theorem_symmetry_ambiguity_features`), and generic surjective neural network parameter level (`theorem_generic_network_symmetry_twin_minimizer`, `softGeodesicDistortionLoss_generic_network_symmetry_twin`, `theorem_generic_network_two_global_optima`).
- [Papers/arxiv_2204_13453/TorusEigenbasis.lean](Papers/arxiv_2204_13453/TorusEigenbasis.lean): Concrete orientation-reversing reflection `torusSwap` and verified `L²`-orthonormal Laplace–Beltrami `SpectralEigenbasis` constructions (`torusGroundEigenbasis` for $k=1$, `torusFiveEigenbasis` for $k=5$) on the compact boundaryless flat 2-torus `UnitAddTorus (Fin 2)`.
- [Papers/arxiv_2204_13453/TorusWitnesses.lean](Papers/arxiv_2204_13453/TorusWitnesses.lean): Non-vacuity witnesses instantiating Theorem 1 and WKS strict positivity / reflection invariance on `UnitAddTorus (Fin 2)`.
- [Papers/arxiv_2204_13453/ComplexVectorFields.lean](Papers/arxiv_2204_13453/ComplexVectorFields.lean): Smooth tangent vector fields (`SmoothVectorField`), Riemannian gradient fields (`mgradientField`), orientation-induced complex scalar multiplication (`complexSmulTangent`, `complexSmul`), complex-linear maps (`IsComplexLinearMap`), tangent bundle pushforwards (`pushforwardVectorField`, `IsPushforwardMap`), and the weak gradient equation Eq. (2) (`PushforwardInnerEq`).
- [Papers/arxiv_2204_13453/ComplexFunctionalMaps.lean](Papers/arxiv_2204_13453/ComplexFunctionalMaps.lean): Canonical smooth Riemannian metrics (`canonicalRiemannianMetric`), pointwise extension lemmas, **Theorem 2** (`pushforwardInnerEq_iff_eq_pushforward`, `pushforwardVectorField_isComplexLinear_iff`, `complexLinearMap_isPushforward_iff`), and positive/negative conformal witnesses on `ℂ`.
- [Papers/arxiv_2204_13453/BlockCorrelation.lean](Papers/arxiv_2204_13453/BlockCorrelation.lean): Smooth pullback functional maps (`pullbackFunctionalMap`), `C^∞(M; ℝ)`-linear bundle morphisms over `φ` (`IsBundleMapOver`), gradient transfer (`TransfersGradients`), real gradient span density (`DenseRealGradientSpan`), fiberwise tangent extraction (`exists_linearMap_of_isBundleMapOver`), **Theorem 3** (`correlation_of_functional_map_blocks`), and the connected single-point orientation-preservation corollary (`orientationPreserving_of_preconnected_single_span`).
- [Papers/arxiv_2204_13453/BlockCorrelationWitnesses.lean](Papers/arxiv_2204_13453/BlockCorrelationWitnesses.lean): Nontrivial positive witnesses of Theorem 3 on `ℂ` (isometric `90°` rotation `complexRotI`) and compact connected `UnitAddTorus (Fin 2)` (`torusFourTrigFeat`), plus the zero-feature counterexample on `ℂ` (`counterexample_theorem3_zero_features_complexPlane`).
- [Papers/arxiv_2204_13453/BlockCorrelationCounterexamples.lean](Papers/arxiv_2204_13453/BlockCorrelationCounterexamples.lean): Compact connected `UnitAddTorus (Fin 2)` counterexamples establishing the necessity of both `DenseRealGradientSpan` over `ℝ` rather than `ℂ` (`counterexample_theorem3_complexSpan_torusSwap`) and `IsBundleMapOver` locality (`counterexample_theorem3_nonlocal_torus`).
