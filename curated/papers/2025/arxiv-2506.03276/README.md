# Guided modes of helical waveguides (`arXiv:2506.03276v1`)

Lean 4 formalization of the mathematical framework and theorems of Jay Gopalakrishnan and
Michael Neunteufel, *"Guided modes of helical waveguides"* (`arXiv:2506.03276v1`, DOI:
`10.1016/j.wavemoti.2025.103621`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope

This formalization covers **all** mathematical definitions, constructions, lemmas, propositions,
remarks, and theorems in Sections 2–4, together with the analytical coordinate-inversion formula
(Section 5.2), step-index optical fiber refractive index and benchmark parameter setup
(Sections 5.3, 5.4, 5.6, and 5.7), and coiled waveguide Dirichlet eigenmode existence:

- **Section 2.1**: Circular helix $\gamma$, Frenet apparatus $(T, N, B)$, curvature $\kappa$ and
  torsion $\tau$, Frenet structure equations, non-self-intersection tubular neighborhood $\Omega$,
  and closest-point projection / arclength phase $S$.
- **Section 2.2**: Complex gradient/divergence/Laplacian, 3D Helmholtz Dirichlet BVP,
  propagating-mode ansatz $u = U e^{i \beta S}$, Proposition 2.1 (`prop_U_varphi_eqn`),
  sesquilinear forms $a, b, c$, and Proposition 2.2 (`solvesHelicalCellBVP_iff_weak`).
- **Section 3.1**: Unbending diffeomorphism $\Phi : \hat\Omega \to \Omega$, Lemma 3.1 (metric
  tensor $\mathcal{C}$, Jacobian determinant $J$, vector $d = \mathcal{C}^{-1} e_{\hat z}$),
  Remark 3.2 ($J > 0$ for $R < \kappa^{-1}$), explicit inverse $\Phi^{-1}$ (Section 5.2),
  and $H^1_{0,\mathrm{loc}}$ pullback equivalence.
- **Section 3.2**: Straightened quadratic eigenproblem $(\hat a, \hat b, \hat c)$ and
  Proposition 3.3 (`prop_straight_cyl_ewp`).
- **Section 4.1**: Helical transverse vector field $Z$ and Proposition 4.1
  (`prop_ansatz_in_helix`).
- **Section 4.2**: 2D cross-section $\hat D$, reduced metric matrix $\mathcal{A}$, block inverse
  of $\mathcal{C}$, 2D strong-to-weak equivalence, and Theorem 4.2 (`thm_2D_reduction` and
  `solves2DWeakEigenproblem_iff_straightened`).
- **Section 4.3 & Section 4.4**: Toroidal limit ($b_{\mathrm{H}} \to 0$), upright limit
  ($b_{\mathrm{H}} \to \infty$), and twisted-straight limit ($a_{\mathrm{H}} \to 0$ with fixed
  torsion $\tau$).
- **Section 5 (analytical content)**: Step-index optical fiber model, benchmark parameter
  identities, toroidal benchmark specialization, and joint existence of a nonzero coiled
  helical-waveguide eigenmode (`exists_nonzero_coiled_waveguide_eigenmode`).

Finite-element discretizations, mesh convergence tables, eigensolver implementations, and
numerical mode plots in Sections 5.1, 5.4–5.7 are empirical computational experiments and are
not formalized.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2506_03276` and are re-exported by
`Papers/arxiv_2506_03276.lean`:

| Module | Source section(s) | Key results |
|:--- |:--- |:--- |
| `HelixGeometry.lean` | Sec. 2.1, Sec. 5.2 | `helix`, `frenet_structure_equations_helix`, `exists_pos_radius_pairwiseDisjointDisks`, `arclengthPhase`, `norm_sub_centerlineProj_lt` |
| `HelmholtzAnsatz.lean` | Sec. 2.2 | `cgrad`, `cdiv`, `SolvesHelmholtzBVP`, `SolvesPhaseReducedBVP`, `prop_U_varphi_eqn`, `solvesHelmholtzBVP_helicalAnsatz_iff` |
| `WaveguideOperators.lean` | Sec. 2.2 | `sesqA`, `sesqB`, `sesqC`, `SolvesHelicalWeakEigenproblem`, `prop_weak_form_of_classical`, `prop_classical_of_weak_form`, `solvesHelicalCellBVP_iff_weak` |
| `UnbendingMap.lean` | Sec. 3.1, Sec. 5.2 | `unbendingMap`, `metricMatrix_eq`, `jacobianFactor_eq`, `metricInvEz_eq`, `jacobianFactor_pos`, `unbendingInv`, `memW12ZeroLoc_comp_unbendingMap_iff` |
| `ReducedModelDefs.lean` | Sec. 3.2, Sec. 4.1–4.2 | `straightenedSesqA`, `straightenedSesqB`, `straightenedSesqC`, `helicalTransverseField`, `reducedMetricMatrix2D`, `Solves2DStrongEigenproblem`, `Solves2DWeakEigenproblem` |
| `StraightenedEigenproblem.lean` | Sec. 3.2, Sec. 4.1 | `prop_straight_cyl_ewp`, `helicalTransverseField_unbendingMap`, `prop_ansatz_in_helix`, `isPropagatingHelicalTransverseMode_iff_isZIndependentOnCylinder` |
| `DimensionReduction.lean` | Sec. 4.2 | `reducedMetricMatrix2D_eq_one_add`, `metricMatrix_inv_block`, `solves2DStrongEigenproblem_iff_weak`, `solves2DWeakEigenproblem_iff_straightened` |
| `LimitingCases.lean` | Sec. 4.3, Sec. 4.4 | `tendsto_jacobianFactor2D_toroidal`, `solves2DWeakEigenproblem_toroidal_iff`, `toroidal_transversality_iff`, `tendsto_jacobianFactor2D_upright`, `solves2DWeakEigenproblem_zero_left_iff`, `tendsto_unbendingMap_upright` |
| `OpticalFiberModes.lean` | Sec. 4.2, Sec. 5.3–5.7 | `thm_2D_reduction`, `coiledStepIndex_2D_reduction_iff`, `fiberVNumber_benchmark`, `fiberVNumber_pitch_sweep_ne`, `toroidal_benchmark_eigenproblem_iff`, `exists_nonzero_coiled_waveguide_eigenmode` |

## Shared Library Foundation

The paper-independent theory of local zero-trace Sobolev spaces $H^1_{0,\mathrm{loc}}(\Omega)$
and pointwise weak gradients on open subsets of finite-dimensional real inner product spaces is
provided in `PaperLib.Analysis.Sobolev.ComplexW12.ZeroLoc` (`MeasureTheory.MemW1p0Loc`,
`MeasureTheory.MemW12ZeroLoc`, `MeasureTheory.weakGrad`, `MeasureTheory.weakGradRe`,
`MeasureTheory.weakGradIm`), built on `Mathlib`, `TauCeti.Analysis.Sobolev.W1p`, and
`PaperLib.Analysis.Sobolev.ComplexW12.Basic`, also under standard Lean axioms.

## Formalization Notes

The notes below record mathematical discrepancies verified during the formalization of Jay
Gopalakrishnan and Michael Neunteufel, *"Guided modes of helical waveguides"*
(`arXiv:2506.03276v1`, compiled source `the_text.tex`).

### 1. Helix periodicity statement in Section 2.1

- **Location**: Section 2.1 (*The geometry*), `the_text.tex`,
  lines 175–177 (`arXiv:2506.03276v1`).
- **Source statement**: After introducing the circular helix
  $\gamma(s) = (a_{\mathrm{H}} \cos(s/l),\, a_{\mathrm{H}} \sin(s/l),\, b_{\mathrm{H}} s/l)$
  with $a_{\mathrm{H}}, b_{\mathrm{H}} > 0$ and $L = 2\pi l$, the prose states:
  *"Moreover, $\gamma(s)$ is periodic with $L$ being the period."*
- **Note**: For every $b_{\mathrm{H}} > 0$ and $s \in \mathbb{R}$, advancing the
  arclength by one turn $L = 2\pi l$ translates the third coordinate by the nonzero pitch
  $2\pi b_{\mathrm{H}}$:
  $$\gamma(s + L) = \gamma(s) + (0, 0, 2\pi b_{\mathrm{H}}) \neq \gamma(s).$$
  Thus $\gamma$ is screw-periodic (invariant under a vertical translation of $2\pi b_{\mathrm{H}}$),
  not strictly $L$-periodic in $\mathbb{R}^3$. By contrast, the Frenet frame
  $(T(s), N(s), B(s))$ is strictly $L$-periodic.
- **Formalized counterexample and repair** (`Papers/arxiv_2506_03276/HelixGeometry.lean`):
  - Screw-translation identity: `Papers.arxiv_2506_03276.helix_add_turnLength`.
  - General disproof of strict $L$-periodicity for $b_{\mathrm{H}} > 0$ and concrete witness at
    $a_{\mathrm{H}} = 1, b_{\mathrm{H}} = 1$: `Papers.arxiv_2506_03276.not_periodic_helix` and
    `Papers.arxiv_2506_03276.not_periodic_helix_one_one`.
  - Strict $L$-periodicity of the Frenet frame: `Papers.arxiv_2506_03276.periodic_helixTangent`,
    `Papers.arxiv_2506_03276.periodic_helixNormal`, and
    `Papers.arxiv_2506_03276.periodic_helixBinormal`.

### 2. Normalized frequency ($V$-number) formula between Section 5.3 and Section 5.7

- **Location**: Section 5.3 (*An optical fiber example*), equation `\eqref{eq:V-number}`
  (`the_text.tex`, lines 1373–1376), versus Section 5.7 (*Parameter study of eigenmodes for
  varying helix pitch*, `the_text.tex`, lines 1731–1734, `arXiv:2506.03276v1`).
- **Source statement**: Equation `\eqref{eq:V-number}` defines the normalized frequency as
  $$V = r_0 k (n_0^2 - n_1^2),$$
  omitting the square root from the standard fiber-optics formula
  $V_{\mathrm{std}} = r_0 k \sqrt{n_0^2 - n_1^2}$. In Section 5.4 (`\eqref{eq:cross_verification_parameters}`,
  lines 1404–1415), $r_0 = 1$, $k = 1$, $n_1 = 1$, and $V = 15$ determine $n_0$ from
  `\eqref{eq:V-number}` (yielding $n_0 = 4$). In Section 5.7 (lines 1731–1734), the parameters are
  set to $r_0 = 12.5$, $n_1 = 1.52$, $n_0 = \sqrt{0.1^2 + n_1^2}$, and $k = 2\pi / 1.064$, followed
  by the parenthetical statement *"so the $V$-number is $V = 0.1 k r_0$"*.
- **Note**: With $n_0 = \sqrt{0.1^2 + n_1^2}$, one has $n_0^2 - n_1^2 = 0.01$ and
  $\sqrt{n_0^2 - n_1^2} = 0.1$. Consequently, evaluating `\eqref{eq:V-number}` at the Section 5.7
  parameters gives $V = 0.01 k r_0 \neq 0.1 k r_0$, whereas the standard formula
  $r_0 k \sqrt{n_0^2 - n_1^2}$ evaluates to $0.1 k r_0$.
- **Formalized counterexample and verification** (`Papers/arxiv_2506_03276/OpticalFiberModes.lean`):
  - Exact Section 5.4 determination under `\eqref{eq:V-number}`:
    `Papers.arxiv_2506_03276.fiberVNumber_benchmark` and
    `Papers.arxiv_2506_03276.core_index_of_fiberVNumber_benchmark`.
  - Section 5.7 counterexample showing `fiberVNumber r0 k n0 n1 = 0.01 * k * r0` and
    `fiberVNumber r0 k n0 n1 ≠ 0.1 * k * r0`:
    `Papers.arxiv_2506_03276.fiberVNumber_pitch_sweep_ne`.

## Source & Attribution

- **Title**: *Guided modes of helical waveguides*
- **Author(s)**: Jay Gopalakrishnan, Michael Neunteufel
- **Copyright**: Copyright © 2025 Jay Gopalakrishnan, Michael Neunteufel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03276 (`arXiv:2506.03276v1`); DOI: https://doi.org/10.1016/j.wavemoti.2025.103621; arXiv physics.optics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
