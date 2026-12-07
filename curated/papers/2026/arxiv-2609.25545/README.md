# Formalization of `arXiv:2609.25545`

Lean 4 formalization of Bo Pieter Johannes Andrée, *Identifiable Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories* (`arXiv:2609.25545`).

## Formalization Notes

Source paper: Bo Pieter Johannes Andrée, *Identifiable Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories*, `arXiv:2609.25545`.

None.

## Source & Attribution

- **Title**: *Identifiable Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories*
- **Author(s)**: Bo Pieter Johannes Andrée
- **Copyright**: Copyright © 2026 Bo Pieter Johannes Andrée (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25545 (`arXiv:2609.25545`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, corollaries, and formal mathematical remarks in the compiled LaTeX source of `arXiv:2609.25545`, including the appendix proofs, coplanar actuator-authority geometry, benchmark portability inequalities, and exact three-dimensional Newtonian two-body asymptotics. All results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or external postulates.

The synthetic Monte Carlo finite-sample simulation tables and illustrative plots in Section 3.5 (`sec:illustration`) and Appendix F (`app:mc`), together with empirical astronomical commentary and algorithmic screening guidelines, are empirical/illustrative material outside the formal theorem scope.

## Module Map

All declarations live in `namespace Papers.arxiv_2609_25545` and are re-exported by `Papers/arxiv_2609_25545.lean`.

| Module | Main Mathematical Content | Source Labels |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_25545/ResidualModel.lean` | Candidate regimes $\mathcal{R}=\{\mathrm{I},\mathrm{C},\mathrm{S}\}$, residual and observation channels, observational indistinguishability, common zero-residual limit, weak stationarity vs. finite-window physical tolerance | `sec:inference`, `eq:resid`, `def:regimes`, `lem:zeroresidual`, `rem:o1phys` |
| `Papers/arxiv_2609_25545/InnovationDynamics.lean` | Conditional covariance laws under predictable shifts, within-step mixing, recovery scaling, and linear observations; BEKK recursion; 3D double integrator; VAR companion, VECM, and scalar recurrence | `eq:withinstep`, `eq:authority`, `ass:A2`, `ass:A3`, `eq:hrec`, `eq:jordan`, `app:stability`, `app:empirical` |
| `Papers/arxiv_2609_25545/LagOneProjection.lean` | Centered stationary purely non-deterministic forecast residuals, bridge to `IsWeaklyStationary`, normal equations, discrete Lyapunov equation, strict spectral bound $\rho(\Phi)<1$, and nontrivial MA(1) witness | `ass:A1`, `ass:A3`(c), `prop:o1`, `eq:o1lyap`, `proof:o1` |
| `Papers/arxiv_2609_25545/KurtosisAndMoments.lean` | Standardized excess kurtosis, Bernoulli-gated sparsity, kurtosis share identity, disturbance-conditioned variance and kurtosis comparisons, conditional shape invariance, scale-mixture pooling, monotonicity in $\lambda$, state-dependent gain counterexample, and benchmark portability ratios | `rem:kurtosis`, `lem:kurtshare`, `prop:o2o3`, `prop:o3inv`, `rem:restoration`, `app:portability` |
| `Papers/arxiv_2609_25545/ActuatorAuthority.lean` | Coplanar $120^\circ$ actuator triad, reachable force sets $\mathcal{U}_a$ and $\mathcal{U}_a^0$, convex-hull vertices, exact inradii and maximum norms, realized velocity-command feasibility, and matrix-gain Loewner trace attenuation | `app:authority` |
| `Papers/arxiv_2609_25545/ImpulseAndIdentification.lean` | Local impulse ramp (O4a) and conditional-variance response (O4b), weighted signature norm and tracking floor, joint reduction, pair separation, observational uniqueness, nearest-signature class consistency, and compact-parameter extremum regime consistency | `prop:o4`, `rem:smodes`, `rem:adoption`, `ass:resolution`, `cor:joint`, `cor:classconsistency`, `sec:inference` |
| `Papers/arxiv_2609_25545/KeplerVariation.lean` | Kepler gravity-gradient operator and tidal screening scale, variational Volterra integral equation, hyperbolic-sine and cubic remainder bounds, vis-viva energy neutrality, Kepler's equation, and first-order elliptic secular envelope rates and boundedness dichotomy | `cor:classnull`(i)–(ii), `rem:kepler`, `proof:classnull` |
| `Papers/arxiv_2609_25545/KeplerAsymptotics.lean` | Exact 3D Newtonian two-body ODE conservation laws, exact bound--bound separation, hyperbolic $v_\infty t + O(\log t)$ expansion, parabolic Barker representation and $t^{2/3}$ expansion, mixed and pairwise conic separation asymptotics, 3D orbit witnesses, and qualitative property separation | `cor:classnull`(ii)–(iii), `proof:classnull` |
