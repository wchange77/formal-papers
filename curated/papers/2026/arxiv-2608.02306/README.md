# The Push-Forward Transform for Continuous and Robust Comparison of Dynamic Shapes

Lean 4 formalization of Roua Rouatbi, Juan-Esteban Suarez Cardona, and Ivo F. Sbalzarini,
*"The Push-Forward Transform for Continuous and Robust Comparison of Dynamic Shapes"*,
`arXiv:2608.02306v1` (2026).

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing
Roua Rouatbi, Juan-Esteban Suarez Cardona, and Ivo F. Sbalzarini,
*"The Push-Forward Transform for Continuous and Robust Comparison of Dynamic Shapes"*,
`arXiv:2608.02306v1` (`main.tex`).

### 1. Orientation Convention in Planar Harmonic Diffeomorphisms (Theorem 1(ii), Equation (3))

- **Source location**: Section 3.1, Theorem 1, part (ii) and Equation (3) (`main.tex`, lines 214–221), and Appendix A (`main.tex`, line 884).
- **Source statement**: For $d = 2$, let $\psi_S : \partial B_r \to \partial S$ be a boundary deformation map ($C^1$-diffeomorphism onto $\partial S$) and let $\Psi_h \in C^1(\overline{B_r})$ be its harmonic extension. Theorem 1(ii) states that $\Psi_h$ is a $C^1$-diffeomorphism of $\overline{B_r}$ onto $\overline{S}$ *if and only if*
  $$\det D\Psi_h(x) > 0 \qquad \forall x \in \partial B_r,$$
  citing G. Alessandrini and V. Nesi, *Invertible harmonic mappings, beyond Kneser*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) **8** (2009), 451–468.
- **Note**: In `main.tex`, diffeomorphisms between closed subsets of $\mathbb{R}^d$ are introduced without an orientation-preserving restriction (Definition 2, lines 124–131, and Theorem 1(ii), lines 214–221). While $\det D\Psi_h > 0$ on $\partial B_r$ is sufficient for $\Psi_h$ to be an orientation-preserving $C^1$-diffeomorphism of $\overline{B_r}$ onto $\overline{S}$ (and is necessary and sufficient among orientation-preserving $C^1$-diffeomorphisms, as in Alessandrini and Nesi, 2009), an orientation-reversing planar harmonic diffeomorphism satisfies all standing assumptions with $\det D\Psi_h < 0$ everywhere on $\partial B_r$.
- **Counterexample in Lean**: `Papers.arxiv_2608_02306.harmonicExtension_orientationReversing_counterexample` (`Papers/arxiv_2608_02306/Extensions.lean`) constructs on $\Omega = (-1, 1)^2$ the smooth level-set function $L_S(x) = \tfrac{1}{4} - \|x\|_2^2$ (`halfDiskLevelSet`) defining the open disk $S = B(0, 1/2)$ with $\overline{S} \subset \Omega$, together with the planar harmonic reflection
  $$\Psi_h(x_0, x_1) = \bigl(\tfrac{1}{2} x_0,\, -\tfrac{1}{2} x_1\bigr)$$
  (`harmonicHalfReflection`) and boundary restriction $\psi_S = \Psi_h|_{\partial B_r}$. It proves under all standing level-set, boundary-diffeomorphism, and harmonic-extension hypotheses that $\Psi_h$ is a $C^1$-diffeomorphism of $\overline{B_r}$ onto $\overline{S}$, while $\det D\Psi_h(x) = -\tfrac{1}{4} < 0$ for every $x \in \partial B_r$.
- **Formalized repairs**: `Papers/arxiv_2608_02306/Extensions.lean` proves both sharp equivalences:
  1. `Papers.arxiv_2608_02306.harmonicExtension_orientationPreserving_diffeomorph_iff`: $\Psi_h$ is an orientation-preserving $C^1$-diffeomorphism of $\overline{B_r}$ onto $\overline{S}$ if and only if $\det D\Psi_h(x) > 0$ for all $x \in \partial B_r$.
  2. `Papers.arxiv_2608_02306.harmonicExtension_isC1DiffeomorphOn_iff_det_ne_zero`: $\Psi_h$ is an (unoriented) $C^1$-diffeomorphism of $\overline{B_r}$ onto $\overline{S}$ if and only if $\det D\Psi_h(x) \neq 0$ for all $x \in \partial B_r$.

## Source & Attribution

- **Title**: *The Push-Forward Transform for Continuous and Robust Comparison of Dynamic Shapes*
- **Author(s)**: Roua Rouatbi, Juan-Esteban Suarez Cardona, Ivo F. Sbalzarini
- **Copyright**: Copyright © 2026 Roua Rouatbi, Juan-Esteban Suarez Cardona, Ivo F. Sbalzarini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02306 (`arXiv:2608.02306v1`); arXiv cs.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, algorithmic invariants,
and appendix proofs in `arXiv:2608.02306v1` are formalized under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems, zero open-conjecture
hypotheses, and zero `sorry`s.

- **Reusable planar harmonic mapping prerequisite**: The $C^1(\overline{\mathbb{D}})$ planar
  harmonic diffeomorphism theorem of G. Alessandrini and V. Nesi (*Ann. Sc. Norm. Super. Pisa Cl.
  Sci.* (5) **8**, 2009, 451–468) cited in Section 3.1 is proved from scratch under standard Lean
  axioms in `PaperLib.Analysis.HarmonicMapping.AlessandriniNesi` (combining Wirtinger
  calculus, the Hopf Umlaufsatz turning-angle theorem, the contour argument principle, Jordan
  domain separation, proper covering maps, and the Riemann mapping theorem).
- **Experimental evaluation sections**: Empirical classification accuracy tables, dataset
  benchmarks, and timing figures in Section 5 are numerical experiments rather than mathematical
  claims; every mathematical construction and invariant introduced in Section 5 — including the
  DC-excluded Fourier descriptor and $m$-fold rotational symmetry harmonic vanishing (Section 5.1)
  and the multi-channel probability late-fusion convex combination (Equation (15), Section 5.2) —
  is formalized in `SpectralInvariance.lean` and `SpineAndFusion.lean`.

## Module Structure

- `Papers/arxiv_2608_02306.lean`: Umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2608_02306/Defs.lean`: Ambient open hypercube $\Omega = (-1, 1)^d$, unit reference
  ball $B_r$, level-set shape interiors, boundaries, and closure equality (Definition 1),
  push-forward transform $f \mapsto f \circ \Psi$ (Definition 2), boundary deformation loss
  (Definition 3, Equation (1)), radial extension (Definition 4), and harmonic extension
  (Definition 5, Equation (2)) with maximum-principle uniqueness on $\overline{B_r}$.
- `Papers/arxiv_2608_02306/Extensions.lean`: Radial and planar harmonic extension diffeomorphism
  theorems (Theorem 1, Equation (3)), star-convex ray characterization and polar/Cartesian Jacobian
  determinants from Appendix A, the orientation-reversing reflection counterexample, and a joint
  non-circular ellipse witness in $(-1, 1)^2$.
- `Papers/arxiv_2608_02306/SpectralInvariance.lean`: Spectral Push-Forward Transform (Definition 6:
  2D normalized Fourier descriptors and 3D spherical harmonic spectral energy descriptors),
  $O(d)$-invariance (Proposition 1) and its complete $d = 2$ and $d = 3$ unitary Wigner
  representation proofs from Appendix B, rotational symmetry mode vanishing, and a concrete 2D
  non-vacuity witness.
- `Papers/arxiv_2608_02306/FiniteDimensional.lean`: Multi-index polynomial spaces $\Pi_n$
  (Definition 7), 2D trigonometric and 3D spherical harmonic finite-dimensional spectral spaces
  (Definition 8), Gauss–Legendre collocation grids and exact Lagrange nodal differentiation
  operators $\mathbb{D}_\nabla$ and $\mathbb{D}_\Delta$ (Definition 9), finite-dimensional
  boundary deformation maps (Definition 10) with existence of global minimizers, and
  finite-dimensional radial and regularized harmonic extensions (Definition 11, Equations (4)–(8)).
- `Papers/arxiv_2608_02306/SignedDistance.lean`: Signed-distance functions (Definition 12,
  Equation (9)), classical viscous Eikonal solutions and the $H^2(\Omega)$ Sobolev variational
  functional (Definition 13, Equations (10)–(11)) with a smooth Cole–Hopf slab witness, and
  polynomial SDF and finite-dimensional PF-SDF (Definitions 14–15, Equations (12)–(13));
  separately, the medial axis characterization (Definition 16), Lemma 1 on non-differentiability
  of the SDF along the medial axis, the full Appendix C ray-perturbation proof, and a 2D rectangle
  witness.
- `Papers/arxiv_2608_02306/SpineAndFusion.lean`: Normalized SDF gradient and divergence skeleton
  channel (Equation (14)), multi-channel descriptor probability late fusion (Equation (15)), and
  Appendix D (Algorithm A1 and its PCA ordering subroutine: empirical $\alpha$-quantile skeleton
  point clouds, PCA centroid and first principal axis existence, endpoint ray-extension loop
  termination, chord-length parameterization, and clamped B-spline least-squares curve fitting).
