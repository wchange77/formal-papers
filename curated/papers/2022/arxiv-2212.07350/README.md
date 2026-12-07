# Formalization of `arXiv:2212.07350v1`

## Formalization Notes

The following three statement discrepancies were identified while formalizing the compiled source of `arXiv:2212.07350v1` (`main.tex`). Each item below is accompanied by a compiling genuine-carrier counterexample and its repaired formal statement under standard Lean axioms.

### 1. Coordinate-Sign Flip in Eq. (15) (`main.tex:471`)

- **Compiled claim (`arXiv:2212.07350v1`, Eq. (15))**: Starting from Eq. (14) (`main.tex:463`, also Appendix A.1, Eq. (24), `main.tex:729`)
  $$\left.\frac{d|\mathtt{J}_{t, t+\Delta t}|}{d\Delta t}\right|_{\Delta t = 0} = 3\,\mathbf{x}^{h\top}(t)\,\boldsymbol{\omega}^\wedge \mathbf{e}_3,$$
  Eq. (15) (`main.tex:471`) writes
  $$\mathcal{R}_{\mathbf{x}(0)} = 3 \omega_x \int_0^1 y(t)\,dt - 3 \omega_y \int_0^1 x(t)\,dt.$$
- **Note**: In Appendix A.1 (Eq. (25), `main.tex:734-737`), the derivative of $\mathbf{r}_3(\boldsymbol{\omega}\Delta t) = \mathtt{R}^\top(\boldsymbol{\omega}\Delta t)\mathbf{e}_3$ at $\Delta t = 0$ is correctly computed as $-\boldsymbol{\omega}^\wedge \mathbf{e}_3 = (-\omega_y, \omega_x, 0)^\top$, and substituting this into the chain rule (`main.tex:727-729`) gives $+3\mathbf{x}^{h\top}(t)\boldsymbol{\omega}^\wedge \mathbf{e}_3$ (exact). However, because $-\boldsymbol{\omega}^\wedge \mathbf{e}_3 = (-\omega_y, \omega_x, 0)^\top$, one has $+\boldsymbol{\omega}^\wedge \mathbf{e}_3 = (\omega_y, -\omega_x, 0)^\top$, so the inner product with $\mathbf{x}^h(t) = (x(t), y(t), 1)^\top$ is
  $$3\,\mathbf{x}^{h\top}(t)\,\boldsymbol{\omega}^\wedge \mathbf{e}_3 = 3 \omega_y x(t) - 3 \omega_x y(t),$$
  and therefore the trajectory integral is
  $$\mathcal{R}_{\mathbf{x}(0)} = 3 \omega_y \int_0^1 x(t)\,dt - 3 \omega_x \int_0^1 y(t)\,dt,$$
  opposite in sign to Eq. (15). Note that this global sign reversal preserves invariance under pure $Z$-axis rotations ($\omega_x = \omega_y = 0$), while swapping expansion/contraction signs for pitch and yaw rotations unless thresholded symmetrically or negated.
- **Lean verification**:
  - Repaired rate and integral theorems: `areaDeformationRate_rot`, `areaDeformationRate_rot_coords`, and `regularizerThreeDOFMap_eq` in [HomographyAndLieWarps.lean](Papers/arxiv_2212_07350/HomographyAndLieWarps.lean).
  - Compiling counterexample ($\boldsymbol{\omega} = (0, 1/2, 0)^\top$, $\mathbf{x}(0) = (0, 0)^\top$): `regularizerThreeDOFMap_pitch_witness` proves `regularizerThreeDOFMap ![0, 1 / 2, 0] 0 = -3 * Real.log (Real.cos (1 / 2)) > 0`, and `erratum_regularizerThreeDOFMap_ne_printed` proves `printedRegularizerThreeDOFMap ![0, 1 / 2, 0] 0 = 3 * Real.log (Real.cos (1 / 2)) < 0`, so the two disagree.

### 2. Sign Discrepancy in Entry `(2, 6)` of the Feature Sensitivity Matrix in Eq. (16) (`main.tex:612`)

- **Compiled claim (`arXiv:2212.07350v1`, Eq. (16))**: The $2 \times 6$ feature sensitivity matrix mapping $(\mathbf{V}, \boldsymbol{\omega})^\top$ to the apparent image-plane velocity $\mathbf{v}(\mathbf{x})$ prints `+x` in entry `(2, 6)`:
  $$\begin{pmatrix} -1/Z & 0 & x/Z & xy & -(1+x^2) & y \\ 0 & -1/Z & y/Z & 1+y^2 & -xy & x \end{pmatrix}.$$
- **Note**: Under the right-handed pinhole rigid-body velocity relation $\dot{\mathbf{X}} = -\mathbf{V} - \boldsymbol{\omega} \times \mathbf{X}$ with normalized image point $\mathbf{x} = (X/Z, Y/Z)^\top$, differentiating $y = Y/Z$ gives
  $$\dot{y} = \frac{\dot{Y} Z - Y \dot{Z}}{Z^2} = -\frac{V_y}{Z} + \frac{y}{Z} V_z + (1 + y^2)\omega_x - x y\,\omega_y - x\,\omega_z,$$
  so the `(2, 6)` entry multiplying $\omega_z$ is `-x`, not `+x` (matching the standard Corke visual-servoing interaction matrix cited by the paper). Every pure-translation ($\boldsymbol{\omega} = \mathbf{0}$) and pitch/yaw ($\omega_z = 0$) specialization—including the time-to-contact reduction—is unaffected (`printedApparentVelocity_eq_of_omega_z_zero`).
- **Lean verification**:
  - First-principles pinhole derivation: `hasDerivAt_perspProj_rigidMotion` in [TimeToContactAndErrata.lean](Papers/arxiv_2212_07350/TimeToContactAndErrata.lean).
  - Compiling counterexample ($\mathbf{X}(0) = (1, 0, 1)^\top$, $\mathbf{V} = \mathbf{0}$, $\boldsymbol{\omega} = (0, 0, 1)^\top$): `erratum_featureSensitivity_z_roll_witness` proves the exact perspective trajectory projects to $(\cos t, -\sin t)^\top$ with initial velocity $(0, -1)^\top = \mathrm{apparentVelocity}\; (1, 0)\; 1\; \mathbf{0}\; (0, 0, 1)$, whereas the printed matrix gives $(0, +1)^\top \neq (0, -1)^\top$.

### 3. Typographical Omission of $\mathbf{x}_k$ in Section IV-E (`main.tex:631`)

- **Compiled claim (`arXiv:2212.07350v1`, Section IV-E, `main.tex:631`)**: Substituting $\mathbf{v}(\mathbf{x}_k) = (v_z / Z(\mathbf{x}_k))\,\mathbf{x}_k$ into Eq. (17) ($\mathbf{x}'_k = \mathbf{x}_k - \mathbf{v}(\mathbf{x}_k) t_k$) prints $\mathbf{x}'_k = (1 - v_z / Z)\,t_k$.
- **Note**: Carrying out the substitution $\mathbf{x}_k - (v_z / Z(\mathbf{x}_k)) \mathbf{x}_k t_k$ factors out $\mathbf{x}_k$ to give
  $$\mathbf{x}'_k = \left(1 - \frac{v_z}{Z}\,t_k\right) \mathbf{x}_k,$$
  which matches Eq. (6) ($\mathbf{x}'_k = (1 - t_k h_z)\,\mathbf{x}_k$) upon setting $h_z = v_z / Z$ (Eq. (18)). In the printed expression $(1 - v_z/Z)\,t_k$, the pixel vector $\mathbf{x}_k$ is missing and $t_k$ is factored outside rather than inside the parenthesis; at $t_k = 0$ the printed scalar expression vanishes for every $\mathbf{x}_k \neq \mathbf{0}$ instead of preserving $\mathbf{x}_k$.
- **Lean verification**:
  - Repaired substitution theorem: `flowWarp_apparentVelocity_axial` in [TimeToContactAndErrata.lean](Papers/arxiv_2212_07350/TimeToContactAndErrata.lean).
  - Compiling counterexamples: `erratum_flowWarp_axial_ne_scalar_time` and `erratum_flowWarp_axial_at_zero_ne` in [TimeToContactAndErrata.lean](Papers/arxiv_2212_07350/TimeToContactAndErrata.lean).

## Source & Attribution

- **Title**: *A Fast Geometric Regularizer to Mitigate Event Collapse in the Contrast Maximization Framework*
- **Author(s)**: Shintaro Shiba, Yoshimitsu Aoki, Guillermo Gallego
- **Copyright**: Copyright © 2022 Shintaro Shiba, Yoshimitsu Aoki, Guillermo Gallego (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07350 (`arXiv:2212.07350v1`); DOI: https://doi.org/10.1002/aisy.202200251; Advanced Intelligent Systems, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, mathematical derivations, geometric warp identities, regularizer properties, and time-to-contact specializations in Sections III–IV-E and Appendix A (A.1–A.3, Eqs. (19)–(29)) of `arXiv:2212.07350v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition to `Papers/arxiv_2212_07350/`, general planar projective homography infrastructure—perspective projection, Fréchet differentiability of the projective homography action, the projective Jacobian determinant formula $\det D\phi_H(x) = \det H / ((H x^h)_2)^3$ (Result 1 of Rebecq et al., 2018), and the planar affine subgroup $\mathrm{Aff}(2) \subset \mathrm{GL}_3$—was contributed to `PaperLib/Geometry/Euclidean/PlanarHomography.lean`.

Experimental dataset evaluations (MVSEC, DSEC, ECD benchmarks in Tables I–IV and Figures 1, 5–7), TPE/Adam numerical optimization trajectories, and computational runtime timings are empirical computer-vision evaluations and lie outside the scope of deductive mathematical formalization. Three minor algebraic/typographical sign and factor discrepancies in the compiled preprint (`arXiv:2212.07350v1`) are documented with compiling counterexamples and exact repairs in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2212_07350.lean](Papers/arxiv_2212_07350/): top-level export module for the paper formalization.
- [Defs.lean](Papers/arxiv_2212_07350/Defs.lean): event streams (`Event`), warped events (`warpEvent`), Gaussian-smoothed IWE (`gaussianKernel2D`, `iwe`), IWE mean/variance (`iweMean`, `iweVariance`), FWL sharpness ratio (`fwlScore`), composite CMax objective (`compositeObjective`), flow/divergence/area deformation (`warpFlow`, `warpDivergence`, `warpAreaDeformation`), differential deformation rate and trajectory-integral regularizer (`incrAreaDeformation`, `areaDeformationRate`, `trajRegularizer`), 1-/2-/3-/4-/8-DOF warps (`warpOneDOF`, `warpTwoDOF`, `rotMatrix`, `trajRot`, `marginRegularizerFourDOF`, `homographicWarp`, `sim2Homography`, `aff2Homography`), and $2 \times 6$ pinhole feature sensitivity / time-to-contact (`featureSensitivityMatrix`, `apparentVelocity`, `flowWarp`, `ttcParam`, `timeToContact`).
- [LowDofWarps.lean](Papers/arxiv_2212_07350/LowDofWarps.lean): IWE nonnegativity, FWL baseline and threshold characterization, objective-landscape preservation, timestamp scaling of relative area deformation for 1-DOF warps, full 1-DOF derivation (`det_fderiv_incrMapOneDOF`, `taylor_incrAreaDeformation_oneDOF`, `areaDeformationRate_oneDOF`, `trajRegularizer_oneDOF` giving $-2 \log |1 - h_z|$ for $h_z < 1$, interior zero denominator for $h_z > 1$, sign regimes, strict monotonicity, and log-barrier divergence as $h_z \to 1^-$), 2-DOF vanishing regularizer (`trajRegularizer_twoDOF`), and 4-DOF margin properties (`marginRegularizerFourDOF_nonneg`, `marginRegularizerFourDOF_eq_zero_iff`, `tendsto_marginRegularizerFourDOF_nhdsWithin_one`).
- [HomographyAndLieWarps.lean](Papers/arxiv_2212_07350/HomographyAndLieWarps.lean): 8-DOF incremental homography Jacobian determinant (`det_fderiv_incrMapHomography`), 3-DOF `SO(3)` exponential rotation properties (`rotMatrix_mem_specialOrthogonalGroup`, `incrHomographyRot_eq_rotMatrix`, `det_fderiv_incrMapRot`, `hasDerivAt_rotMatrix_transpose_mulVec_stdBasisThree`, `areaDeformationRate_rot`, `areaDeformationRate_rot_coords`, `regularizerThreeDOFMap_eq`, pure Z-axis vanishing), planar `Sim(2)` group closure and scaling-only deformation (`incrAreaDeformation_sim2`, specialization to 1-DOF `incrAreaDeformation_sim2_oneDOF_eq`), planar `Aff(2)` group closure and area deformation (`incrAreaDeformation_aff2`, shear witnesses), and the Eq. (15) counterexample (`erratum_regularizerThreeDOFMap_ne_printed`).
- [TimeToContactAndErrata.lean](Papers/arxiv_2212_07350/TimeToContactAndErrata.lean): first-principles rigid-body pinhole optical flow derivation (`hasDerivAt_perspProj_rigidMotion`), agreement of printed and exact sensitivity matrices when $\omega_z = 0$, axial time-to-contact specialization (`flowWarp_apparentVelocity_axial`, `depth_eq_mul_timeToContact`, `speed_eq_div_timeToContact`), Section IV-E formalization notes counterexamples (`erratum_featureSensitivity_z_roll_witness`, `erratum_flowWarp_axial_ne_scalar_time`), and a joint non-degenerate intended-domain witness (`intendedDomain_ttc_witness`).
- [PaperLib/Geometry/Euclidean/PlanarHomography.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/PlanarHomography.lean): reusable projective homography action, Fréchet derivative, projective Jacobian determinant formula, and planar affine matrix group API.
