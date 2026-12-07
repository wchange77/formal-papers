# Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional Trajectories

Lean 4 (`v4.36.0`) formalization of Keziban Saloglu and Ehsan Taheri, *"Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional Trajectories"* (`arXiv:2501.01583v1`), proved entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional Trajectories*
- **Author(s)**: Keziban Saloglu, Ehsan Taheri
- **Copyright**: Copyright © 2025 Keziban Saloglu, Ehsan Taheri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01583 (`arXiv:2501.01583v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2501_01583.MaxThreeImpulseHypothesis` (passed explicitly as a `Prop` hypothesis in `Papers.arxiv_2501_01583.phaseFreeLowerBound_of_maxThreeImpulse`, formalizing the hypothesis in `Introduction.tex:48`, `Methods.tex:95`, and `Discussion.tex:41` that phase-free transfers between general 3D non-coaxial elliptical orbits are bounded below in $\Delta v$ by transfers with at most three impulses; unconditionally verified for identical circular orbits in `Papers.arxiv_2501_01583.maxThreeImpulseHypothesis_circular_self`).

## Formalization Notes

Three compiled analytical discrepancies in `arXiv:2501.01583v1` were identified during formalization, proved via separating counterexamples on genuine 3D bound Keplerian chains and period polytopes, and accompanied by sharp repaired theorems in `Papers/arxiv_2501_01583/`:

1. **Multi-anchor time-feasibility inequalities (`Methods.tex:236` Eq. (13) `\eqref{eq:feas2}` and `Methods.tex:249` Eq. (15) `\eqref{eq:feas3}`, `arXiv:2501.01583v1`):**
   Equations (13) and (15) subtract lower period bounds $T_{k,i}(\alpha_{k,i}=0)$ at anchors $i \ge 2$ when testing the upper bound $T_{k,1}(\alpha_{k,1}=1)$ (instead of subtracting upper period bounds $U_i$ at anchors $i \ge 2$) and use non-strict inequalities ($\le$) despite strict open impulse-ratio intervals $\alpha_{k,i} \in (0, 1)$. Consequently, Eq. (13) admits both false negatives on strictly feasible interior time budgets with infinitely many valid period assignments (`Papers.arxiv_2501_01583.discrepancy1_false_negative_twoImpulse`, instantiated on the 3D Hohmann chain via `Papers.arxiv_2501_01583.discrepancy1_false_negative_hohmann`) and false positives at lower-boundary equality where zero open-interval solutions exist (`Papers.arxiv_2501_01583.discrepancy1_false_positive_boundary_twoImpulse`, instantiated via `Papers.arxiv_2501_01583.discrepancy1_false_positive_boundary_hohmann`). The sharp necessary and sufficient criterion is proved in `Papers.arxiv_2501_01583.IsOpenRevSumFeasible` and `Papers.arxiv_2501_01583.nonempty_validFamilyPeriods_iff_isOpenRevSumFeasible`.

2. **Non-monotonicity of phasing period $T(\alpha)$ under 3D inclination changes (`Methods.tex:60-65` and `Methods.tex:255`, `arXiv:2501.01583v1`):**
   Sections I.B and III.B treat the endpoint periods $T(\alpha=0)$ and $T(\alpha=1)$ as bounding all intermediate phasing periods $T(\alpha)$ for $\alpha \in (0, 1)$, noting only energy-decreasing impulses (`T(1) < T(0)`). When a 3D inclination change satisfies $\langle \bm{v}_{\mathrm{in}}, \Delta \bm{v}\rangle < 0 < \langle \bm{v}_{\mathrm{out}}, \Delta \bm{v}\rangle$, the orbital speed at intermediate fraction $\alpha \in (0, 1)$ drops strictly below both endpoints, so $T(\alpha)$ attains an interior minimum strictly below $\min(T(0), T(1))$. This is proved on an explicit non-degenerate 3D bound Keplerian chain in `Papers.arxiv_2501_01583.discrepancy2Chain`, `Papers.arxiv_2501_01583.isBoundKeplerChain_discrepancy2Chain`, `Papers.arxiv_2501_01583.anchorPeriodAt_lt_min_discrepancy2Chain`, `Papers.arxiv_2501_01583.not_monotoneOn_anchorPeriodAt_discrepancy2Chain`, and `Papers.arxiv_2501_01583.not_antitoneOn_anchorPeriodAt_discrepancy2Chain`. Sharp endpoint monotonicity and unique root inversion hold under `Papers.arxiv_2501_01583.IsProgradeAnchor` (`strictMonoOn_anchorPeriodAt_of_prograde`) and `Papers.arxiv_2501_01583.IsRetrogradeAnchor` (`strictAntiOn_anchorPeriodAt_of_retrograde`).

3. **Appendix 2D solution-envelope extrema (`Appendix.tex:31` Eq. (A4) `\eqref{eq:solspace_2AP_3AP_eq}` and `Appendix.tex:80-81` Eq. (A9) `\eqref{eq:env_corner2_ap2_ap3}`, `arXiv:2501.01583v1`):**
   - In Eq. (A4) (`Appendix.tex:31`), the upper sum $\sum_{k=s+1}^{n_{p,i}} N_{k,i} T_{k,i}^{\max}$ is printed with upper limit $n_{p,2}$ and constant index $n_{p,i}$ inside the summand. Counterexamples on a concrete 3D bi-elliptic chain (`biEllipticChain3D 1 1 4 8 0`) are proved in `Papers.arxiv_2501_01583.discrepancy3_a4_multiplicity_counterexample` and `Papers.arxiv_2501_01583.discrepancy3_a4_ap3_upper_limit_counterexample`; the repaired formula and optimality theorem are `Papers.arxiv_2501_01583.ap23SliceMin`, `Papers.arxiv_2501_01583.isLeast_ap23SliceMin`, and `Papers.arxiv_2501_01583.ap23SliceMin_last`.
   - In Eq. (A9) (`Appendix.tex:80-81`), the numerator subtracts unweighted $T_{n_{p,1},1}^{\max}$ (omitting all intermediate $k = 2, \dots, n_{p,1}$ and multiplicities $N_{k,1}$) and the denominator sums $\sum_{k=1}^{n_{p,1}-1} N_{k,1}$ instead of $N_{1,1}$. Counterexamples are proved in `Papers.arxiv_2501_01583.discrepancy3_a9_multiplicity_counterexample` and `Papers.arxiv_2501_01583.discrepancy3_a9_unit_revs_counterexample`; the repaired formula and optimality theorem are `Papers.arxiv_2501_01583.ap23Corner5MinT1`, `Papers.arxiv_2501_01583.isLeast_ap23Corner5MinT1`, and `Papers.arxiv_2501_01583.ap23Corner5MinT1_last`.

4. **Digitized Fig. 4 Point-E angle (`Methods.tex:99`, `arXiv:2501.01583v1`):**
   The caption/text for Fig. 4 (`Methods.tex:99`) cites a digitized coordinate $i = 60.185^\circ$ at $\beta = 1.0$, whereas the exact analytical equal-radius Point-E crossover between finite-apoapsis symmetric bi-elliptic optimality and bi-parabolic dominance is $i = \pi / 3 = 60^\circ$. `Papers.arxiv_2501_01583.biParabolicDeltaV_lt_biEllipticInclinedChain3D_of_pi_div_three_le` holds uniformly for every $i \in [\pi/3, \pi]$, encompassing both $60^\circ$ and $60.185^\circ$, while `Papers.arxiv_2501_01583.exists_gt_forall_biEllipticInclinedChain3D_lt_biParabolicDeltaV` establishes finite-apoapsis bi-elliptic superiority for $i \in [0, \pi/3)$.

All analytical mathematical statements, definitions, inequalities, family combinatorics, feasible integer revolution-sum characterizations, and 3D multi-anchor trajectory realizations in `arXiv:2501.01583v1` are formalized in Lean 4; numerical solver plots (Lambert/low-thrust continuation trajectories generated in external MATLAB/CVX scripts) are cited contextually without re-running external solver binaries.

## Package Structure

### Root & Paper Modules (`Papers/arxiv-2501.01583`)

- `Papers/arxiv_2501_01583.lean` — Root public re-export of all six submodules.
- `Papers/arxiv_2501_01583/BaseTrajectory.lean` — Piecewise 3D impulsive Keplerian trajectories (`ImpulsiveKeplerTrajectory`), phase-free vs. time-fixed rendezvous (`IsPhaseFreeTransfer`, `IsTimeFixedRendezvous`, `phaseFreeLowerBound_le_timeFixedRendezvous`), spherical midcourse parameterization (`sphericalAnchorPos`), $y$-$z$ plane mirror symmetry (`yzMirrorEquiv`), and bound multi-anchor Keplerian chains (`BaseAnchorChain`, `IsBoundKeplerChain`).
- `Papers/arxiv_2501_01583/BaseSelection.lean` — Zero-impulse 2-into-3 embedding (`insertZeroImpulse`), time-free and time-fixed base selectors (`selectBaseTimeFree`, `selectBaseTimeFixed`), $\kappa T_f$ relaxation, 3D coaxial Hohmann / bi-elliptic / inclined chains (`hohmannChain3D`, `biEllipticInclinedChain3D`, `nodalPlaneChangeTrajectory3D`), Marec's 3D nodal split-inclination and Point-E $i = \pi/3$ theorems, and `MaxThreeImpulseHypothesis` (`phaseFreeLowerBound_of_maxThreeImpulse`).
- `Papers/arxiv_2501_01583/ImpulseAllocation.lean` — Simplex impulse-ratio chains (`IsValidAlphaChain`), thruster-bounded partitioning (`exists_uniformAlphaChain_norm_le`), prograde/retrograde period monotonicity and unique quadratic inversion (`IsProgradeAnchor`, `IsRetrogradeAnchor`), genuine 3D trajectory synthesis (`synthesizeMultiAPTrajectory`), and the 3D period non-monotonicity counterexample (`discrepancy2Chain`).
- `Papers/arxiv_2501_01583/FeasibleSpace.lean` — Multi-anchor solution families (`MultiAPFamily`, $K = \prod 2^{M_i-1}$ via `card_multiAPFamily`), Earth-to-Dionysus family counts and feasible revolution-sum characterization (`feasibleRevSumSet_earthDionysus_eq`), open time-feasibility (`IsOpenRevSumFeasible`), singleton-vs.-continuum dichotomy, and Eq. (13)/(15) counterexamples.
- `Papers/arxiv_2501_01583/SolutionEnvelope.lean` — Convex compact multi-anchor period polytopes (`EnvelopePolytope`), 2D solution envelopes (`SolutionEnvelope2D`), exact closed-form corner extrema (`ap1SliceMin`–`ap23Corner5MinT1`), and Eq. (A4)/(A9) counterexamples.
- `Papers/arxiv_2501_01583/Superstructure.lean` — Signed prograde/retrograde anchor chain bridge (`IsMonotoneAnchorChain`), four-tier synthesis theorem (`multiAP_four_tier_synthesis`), and a concrete 3D non-coplanar three-anchor benchmark (`benchmark3D_four_tier_infinitely_many_solutions`).

### Reusable Foundations (`PaperLib/Dynamics/Kepler/`)

- `PaperLib.Dynamics.Kepler.CentralForce` — Generic 3D central-force ODE conservation of angular momentum, Laplace–Runge–Lenz vector, and vis-viva energy.
- `PaperLib.Dynamics.Kepler.Anomaly` — Classical Kepler equation $M = E - e \sin E$, inverse regularity, and strict eccentricity monotonicity.
- `PaperLib.Dynamics.Kepler.Conic` — Two-body inverse-square orbit equation, vis-viva speed law, and conserved 3D orbital geometry.
- `PaperLib.Dynamics.Kepler.Elliptic` — 3D perifocal and circular Keplerian trajectories (`perifocalKeplerOrbit`, `circularKeplerOrbit`), orbital periods, and linear-isometry equivariance.
- `PaperLib.Dynamics.Kepler.Transfers` — Coaxial Hohmann, bi-elliptic, bi-parabolic, and symmetric inclined bi-elliptic $\Delta v$ calculus and Hoelker–Silber–Edelbaum critical ratios $\sigma_1, \sigma_2$.
- `PaperLib.Dynamics.Kepler.InclinedTransfers` — Nodal two-/three-impulse split-inclination optimization, strict interior split optimality, and the exact equal-radius Point-E $i = \pi / 3$ crossover.
