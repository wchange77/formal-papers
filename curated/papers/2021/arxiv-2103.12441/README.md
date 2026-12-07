# Partial Matching in the Space of Varifolds (`arXiv:2103.12441v1`)

Lean 4 formalization of the mathematical framework and theoretical results of *Partial Matching in
the Space of Varifolds* (`arXiv:2103.12441v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

**Authors**: Pierre-Louis Antonsanti, Joan Glaunès, Thomas Benseghir, Vincent Jugnon, and Irène Kaltenmark
**Source version**: `arXiv:2103.12441v1` (`template.tex`)

---

### 1. Orientation Compatibility in Propositions 2 and 3 (Section 2.2, lines 254–280)

#### Source location and statements
In Section 2.1 (`template.tex`, lines 194–209), shapes $S, T \subseteq \mathbb{R}^d$ ($d \ge 2$) are modeled in the oriented varifold framework over $\mathbb{R}^d \times \mathbb{S}^{d-1}$, where each compact $m$-rectifiable shape carries an $\mathcal{H}^m$-almost-everywhere defined unit tangent ($m = 1$) or unit normal ($m = d - 1$) vector field $\tau_x S \in \mathbb{S}^{d-1}$, and the reproducing kernel $k_e \otimes k_t$ is chosen to be nonnegative—exemplified in line 208 by $k_e(x, y) = e^{-\|x - y\|^2 / \sigma_W^2}$ and the orientation-sensitive kernel $k_t(u, v) = e^{\langle u, v \rangle_{\mathbb{R}^d}}$.

In Section 2.2 (`template.tex`, lines 254–280), Propositions 2 and 3 state:
- **Proposition 2**: *If $S \subset T$, $\Delta(S, T) = 0$.*
- **Proposition 3**: *If $S' \subset S$, then $\Delta(S', T) \le \Delta(S, T)$. In particular, if $\Delta(S, T) = 0$ then for any subset $S'$ of $S$, $\Delta(S', T) = 0$.*

#### Mathematical observation and counterexample
In the proofs of Proposition 2 (`template.tex`, Eq. (1), line 264) and Proposition 3 (`template.tex`, line 277), the integral over the ambient shape is split across the subset by identifying the phase-space lifts $\mathbf{x} = (x, \tau_x S)$ on the common support. In the oriented varifold setting with an asymmetric directional kernel such as $k_t(u, v) = e^{\langle u, v \rangle_{\mathbb{R}^d}}$, bare point-set inclusion $S \subseteq T$ allows $S$ and $T$ to carry opposite unit orientations $\tau_x S = -\tau_x T$, in which case $k_t(\tau_x S, \tau_y S) = e^1 > e^{-1} = k_t(\tau_x S, \tau_y T)$.

Specifically, for the horizontal unit segment $[0, 1] \times \{0\} \subseteq \mathbb{R}^2$ equipped with opposite unit tangents $\tau_x S_- = -e_1$ and $\tau_x S_+ = +e_1$ under the kernel pair $k_e(x, y) = e^{-\|x - y\|^2}$ and $k_t(u, v) = e^{\langle u, v \rangle_{\mathbb{R}^2}}$ of Section 2.1:
- the underlying compact $1$-rectifiable subsets coincide ($S_- \subseteq S_+$),
- $\Delta(S_+, S_+) = 0$, yet $\Delta(S_-, S_+) > 0$, providing a counterexample to bare point-set inclusion in both Proposition 2 (taking $(S, T) = (S_-, S_+)$) and Proposition 3 (taking $(S', S, T) = (S_-, S_+, S_+)$).

This counterexample is formalized under standard Lean axioms in `Papers.arxiv_2103_12441.exists_subset_carrier_partialDissimilarity_pos` (`Papers/arxiv_2103_12441/InclusionDissimilarity.lean`).

#### Amended formulations
Both natural readings under which the paper's integral-splitting proofs hold are formalized in `Papers/arxiv_2103_12441/InclusionDissimilarity.lean`:
1. **Oriented subshape inclusion** (`OrientedShape.IsSubshape`, requiring $S \subseteq T$ together with $\tau_x S = \tau_x T$ for $\mathcal{H}^m$-almost every $x \in S$): `Papers.arxiv_2103_12441.partialDissimilarity_eq_zero_of_isSubshape`, `Papers.arxiv_2103_12441.partialDissimilarity_le_of_isSubshape`, and `Papers.arxiv_2103_12441.partialDissimilarity_eq_zero_of_isSubshape_of_eq_zero`.
2. **Unoriented (even) spherical kernels** ($k_t(u, -v) = k_t(u, v)$ for all $u, v \in \mathbb{S}^{d-1}$, where approximate tangent plane uniqueness forces $\tau_x S = \pm \tau_x T$ $\mathcal{H}^m$-almost everywhere on $S \subseteq T$): bare point-set inclusion $S \subseteq T$ suffices (`Papers.arxiv_2103_12441.partialDissimilarity_eq_zero_of_subset_of_even`, `Papers.arxiv_2103_12441.partialDissimilarity_le_of_subset_of_even`, and `Papers.arxiv_2103_12441.partialDissimilarity_eq_zero_of_subset_of_even_of_eq_zero`).

## Source & Attribution

- **Title**: *Partial Matching in the Space of Varifolds*
- **Author(s)**: Pierre-Louis Antonsanti, Joan Glaunès, Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark
- **Copyright**: Copyright © 2021 Pierre-Louis Antonsanti, Joan Glaunès, Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12441 (`arXiv:2103.12441v1`); arXiv cs.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all definitions and theoretical propositions in Sections 2.1–2.4 of the
compiled source `template.tex` (`arXiv:2103.12441v1`), under
standard Lean axioms:

- Compact $m$-rectifiable oriented shapes (curves with $m = 1$ and unit tangent orientation, and
  hypersurfaces with $m = d - 1$ and unit normal orientation in $\mathbb{R}^d$, $d \ge 2$).
- **Proposition 1**: continuous linear embedding of the reproducing
  kernel Hilbert space of a factored product kernel $k_e \otimes k_t$ into
  $C_0(\mathbb{R}^d \times \mathbb{S}^{d-1})$, plus verification of all admissibility axioms on
  the Gaussian spatial kernel $k_e(x, y) = e^{-\|x - y\|^2 / \sigma^2}$ and spherical exponential
  kernel $k_t(u, v) = e^{\langle u, v \rangle_{\mathbb{R}^d}}$.
- **Definition 1**: asymmetric partial matching
  dissimilarity $\Delta(S, T)$ and recovery of $\langle \omega_S, \omega_S - \omega_T \rangle_W$
  for linear $g$.
- **Proposition 2** and **Proposition 3**:
  vanishing and monotonicity of $\Delta$ under oriented subshape inclusion `OrientedShape.IsSubshape`
  and under bare carrier inclusion for even spherical kernels, together with an explicit
  opposite-orientation counterexample for oriented exponential kernels (see `## Formalization Notes`).
- **Proposition 4**: monotonicity estimates (Eqs. (2)–(3)) and existence
  of disjoint parallel planar segments $S_\epsilon^\alpha \cap T^\beta = \emptyset$ satisfying
  $\Delta(S_\epsilon^\alpha, T^\beta) = 0$.
- **Definition 2**: smooth minimum
  $\min_\epsilon(1, s)$, normalized partial matching dissimilarity
  $\underline{\Delta}_\epsilon(S, T)$, and mathematical invariance under alternative real
  division-by-zero conventions.
- **LDDMM variational existence (Section 2.4, Proposition 5)**: Carathéodory flow diffeomorphisms,
  weak sequential compactness and weak lower semicontinuity on $L_V^2$, weak-to-uniform-$C^1$
  flow convergence on compacts, concrete nontrivial admissible Gaussian velocity Hilbert spaces
  (`GaussianVelocitySpace`), shape pushforward with the varifold area formula, RKHS representer
  convergence, weak sequential continuity of $v \mapsto \underline{\Delta}_\epsilon(\phi_1^v(S),
  T)$, existence of a global minimizer $v_{\min} \in L_V^2$, and a joint planar Gaussian curve
  instantiation.

Numerical discretization sketches, PyTorch/KeOps software remarks, and empirical imaging
experiments (Sections 2.4.1 and 3, lines 362–480) contain no mathematical theorems and are not part
of this formalization.

## Module Map

- `Papers/arxiv_2103_12441.lean`: Root umbrella module re-exporting all paper modules.
- `Papers/arxiv_2103_12441/Defs.lean`: Oriented shapes, Proposition 1, admissible kernel pairs,
  varifold functionals, Riesz representers, and positive-semidefinite kernel support lemma.
- `Papers/arxiv_2103_12441/Dissimilarity.lean`: Definitions 1 and 2, smooth minimum bounds, and
  division-by-zero totalization independence.
- `Papers/arxiv_2103_12441/InclusionDissimilarity.lean`: Propositions 2, 3, and 4, planar segment
  shapes, even-kernel bare-subset theorems, and opposite-orientation counterexample.
- `Papers/arxiv_2103_12441/VelocityFlow.lean`: Admissible $C^2_b$ velocity spaces $V$, $L_V^2$
  kinetic energy, Carathéodory flows, spatial Fréchet derivatives, and endpoint $C^1$-diffeomorphisms.
- `Papers/arxiv_2103_12441/FlowConvergence.lean`: Weak sequential compactness and lower
  semicontinuity in $L_V^2$, weak-to-uniform-$C^1$ convergence on compact sets, and
  `GaussianVelocitySpace`.
- `Papers/arxiv_2103_12441/ShapePushforward.lean`: Diffeomorphic pushforward of `OrientedShape`,
  oriented varifold area formula, and RKHS representer convergence.
- `Papers/arxiv_2103_12441/VariationalExistence.lean`: Weak sequential continuity of
  $\underline{\Delta}_\epsilon(\phi_1^v(S), T)$, Proposition 5 minimizer existence, and joint
  intended-domain witness.
- `## Formalization Notes`: Formalization notes on orientation compatibility in
  Propositions 2–3.

Reused library foundations added under `PaperLib/` (`PaperLib/Analysis/PositiveDefinite/CocompactEmbedding.lean`
and `PaperLib/Geometry/MeasureTheory/ApproximateTangent/Pushforward.lean`, each under standard
Lean axioms) provide the general $C_0$-embedding of factored product RKHSs and the diffeomorphic
pushforward and explicit tangential Jacobian identities for approximate tangent planes.
