# Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems

Lean 4 formalization of `arXiv:2201.07327v1` inside `namespace Papers.arxiv_2201_07327`, built on
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Formalization Notes

The notes below record statement and typographical discrepancies identified while formalizing
Harsh Sharma, Mayuresh Patil, and Craig Woolsey, *"Hermite-based, One-step, Variational and
Galerkin Time Integrators for Mechanical Systems"*, `arXiv:2201.07327v1`
(`main.tex`). Each item cites the exact compiled location in
`arXiv:2201.07327v1`, pairs it with a compiling Lean counterexample on genuine carriers inside
`namespace Papers.arxiv_2201_07327`, and identifies the corresponding amended theorem.

---

### 1. Position-Dependent Mass Matrix in Separable Euler–Lagrange Equations (Section 2, Eq. (3), line 118)

- **Source location (`arXiv:2201.07327v1`)**: Section 2 (`\subsection{Variational Integrators}`),
  Eq. (3) (`main.tex` lines 116–120).
- **Note**: For a separable Lagrangian
  $L(\mathbf{q}, \dot{\mathbf{q}}) = \frac{1}{2}\dot{\mathbf{q}}^\top \mathbb{M}(\mathbf{q})\dot{\mathbf{q}} - U(\mathbf{q})$
  with configuration-dependent mass matrix $\mathbb{M}(\mathbf{q})$, Eq. (3) (line 118) writes the
  forced Euler–Lagrange residual as
  $\mathbb{M}(\mathbf{q})\ddot{\mathbf{q}} + \frac{\partial U}{\partial \mathbf{q}} - \mathbf{f}_L = \mathbf{0}$,
  omitting the velocity-quadratic Christoffel term
  $\bigl(\mathrm{d}\mathbb{M}(\mathbf{q})[\dot{\mathbf{q}}]\bigr)\dot{\mathbf{q}} - \frac{1}{2}\nabla_{\mathbf{q}}\bigl(\dot{\mathbf{q}}^\top \mathbb{M}(\mathbf{q})\dot{\mathbf{q}}\bigr)$
  coming from $\frac{\mathrm{d}}{\mathrm{d}t}(\mathbb{M}(\mathbf{q})\dot{\mathbf{q}}) - \frac{\partial T}{\partial \mathbf{q}}$.
- **Counterexample**: `Papers.arxiv_2201_07327.separableLagrangian_varying_mass_counterexample`
  (`Papers/arxiv_2201_07327/Background.lean`) — on $E = \mathbb{R}$ with smooth positive mass
  $M(q) = 1 + q^2$, $U = 0$, $f_L = 0$, and $q(t) = t$, the printed expression vanishes at $t = 1$
  while the negative forced Euler–Lagrange functional equals $1 \ne 0$.
- **Amended statements**: `Papers.arxiv_2201_07327.neg_forcedELFunctional_separableLagrangian`
  (including `christoffelCovector` for general smooth $\mathbb{M}(\mathbf{q})$) and
  `Papers.arxiv_2201_07327.forcedELFunctional_separableLagrangian_const_mass_eq_zero_iff`
  (exact agreement with Eq. (3) when $\mathbb{M}$ is constant).

---

### 2. Right-Endpoint Sign Factor in Higher-Order Hermite Interpolation (Subsection 3.4, Eqs. (26) & (28), lines 304 & 315)

- **Source location (`arXiv:2201.07327v1`)**: Subsection 3.4
  (`\subsection{One-step Methods based on Higher-order Hermite Polynomials}`), Eqs. (26) and (28)
  (`main.tex` lines 304–317).
- **Note**: Eq. (26) (line 304) writes the degree-$(2n-1)$ two-point Hermite interpolant as
  $\mathbf{q}_{\mathrm{d}}(t) = \sum_{j=0}^{n-1}\bigl(\mathbf{q}_0^{(j)} H_{n,j}(t) + \mathbf{q}_1^{(j)} H_{n,j}(\Delta t - t)\bigr)$
  without the chain-rule sign factor $(-1)^j$ on the reflected right-endpoint basis functions. By
  repeated differentiation of $t \mapsto H_{n,j}(\Delta t - t)$, the $j$-th derivative at
  $t = \Delta t$ is $(-1)^j \mathbf{q}_1^{(j)}$ rather than $\mathbf{q}_1^{(j)}$ for odd $j$, so
  Eq. (26) does not satisfy the right-endpoint jet condition in Eq. (28) (line 315) (nor reduce to
  the cubic Hermite interpolant of Subsection 3.1 at $n = 2$, where $N_4(t) = -H_{2,1}(\Delta t - t)$).
- **Counterexample**:
  `Papers.arxiv_2201_07327.unsignedTwoPointHermiteInterp_right_deriv_counterexample`
  (`Papers/arxiv_2201_07327/HigherOrderMethods.lean`; see also
  `NumericalAnalysis.deriv_hermiteBasisRight_vs_reflected_left_two_one` in
  `PaperLib/NumericalAnalysis/Approximation/TwoPointHermite.lean`) — for $n = 2$, any
  $\Delta t \ne 0$, and $v_1 = 1$, the unsigned sum has first derivative $-1 \ne 1$ at
  $t = \Delta t$.
- **Amended statements**: `NumericalAnalysis.twoPointHermiteInterp`,
  `NumericalAnalysis.iteratedDeriv_twoPointHermiteInterp_right`,
  `NumericalAnalysis.panelCubicHermite_eq_twoPointHermiteInterp`,
  `Papers.arxiv_2201_07327.isForcedHigherOrderVariationalStep_two_iff`, and
  `Papers.arxiv_2201_07327.isHigherOrderGalerkinStep_two_iff` (incorporating $(-1)^j$ on the
  right-endpoint Hermite basis).

---

### 3. Simple Harmonic Oscillator Governing ODE Typo (Subsection 4.1, Eq. (32), line 344)

- **Source location (`arXiv:2201.07327v1`)**: Subsection 4.1
  (`\subsection{Linear Stability Analysis}`), Eqs. (31)–(33) (`main.tex` lines 340–349).
- **Note**: For $L(q, \dot{q}) = \frac{1}{2}\dot{q}^2 - \frac{1}{2}\omega^2 q^2$ (Eq. (31),
  line 340), Eq. (32) (line 344) prints the governing equation as $\ddot{q} + \omega^2 q^2 = 0$
  instead of the linear harmonic oscillator equation $\ddot{q} + \omega^2 q = 0$ solved in Eq. (33)
  (line 348).
- **Counterexample**: `Papers.arxiv_2201_07327.sho_printed_quadratic_ode_counterexample`
  (`Papers/arxiv_2201_07327/LinearStability.lean`) — for $q(t) = \cos(\omega t)$ with $\omega \ne 0$,
  the Euler–Lagrange residual of Eq. (31) vanishes everywhere while $\ddot{q}(t) + \omega^2 q(t)^2$
  evaluates to $2\omega^2 \ne 0$ at $t = \pi / \omega$.
- **Formalized statement**: `Papers.arxiv_2201_07327.forcedELFunctional_shoLagrangian_eq_zero_iff`
  with `shoResidual om q q' q'' = q'' + om ^ 2 * q`.

---

### 4. Variational Amplification Matrix $(2, 2)$ Entry and Eigenvalue Numerator (Subsection 4.1, lines 370 & 372)

- **Source location (`arXiv:2201.07327v1`)**: Subsection 4.1, item 1, `main.tex` lines 368–372.
- **Note**: For the one-step variational method applied to the harmonic oscillator in state
  vector $[p, \omega q]^\top$ (Eq. (34), line 361) with $z = \omega \Delta t$:
  1. Line 370 prints the $(2, 2)$ entry of $A_z$ as $(3z^4 - 104z^2 + 240)/(2z^4 + 18z^2 + 420)$
     (carrying over the Galerkin numerator) instead of $(7z^4 - 192z^2 + 420)/(2z^4 + 18z^2 + 420)$,
     which breaks unit determinant and symmetry of the diagonal entries.
  2. Line 372 prints $17z^4 - 192z^2 + 420$ instead of $7z^4 - 192z^2 + 420$ in the real numerator
     of $\lambda_{1,2}$ (whereas the printed discriminant $15 z^2 (z^2 - 10)(3z^2 - 28)(z^2 - 42)$
     matches $(7z^4 - 192z^2 + 420)^2 - (2z^4 + 18z^2 + 420)^2$).
- **Counterexamples**:
  `Papers.arxiv_2201_07327.printedShoVariationalAmpMatrix_counterexample` and
  `Papers.arxiv_2201_07327.printedShoVariationalTrace_counterexample`
  (`Papers/arxiv_2201_07327/LinearStability.lean`).
- **Amended statements**: `Papers.arxiv_2201_07327.shoVariationalAmpMatrix`,
  `Papers.arxiv_2201_07327.isScalarOneStepVariationalStep_shoLagrangian_iff`,
  `Papers.arxiv_2201_07327.det_shoVariationalAmpMatrix`, and
  `Papers.arxiv_2201_07327.hasEigenvalue_shoVariationalAmpMatrix_iff`.

---

### 5. Petrov–Galerkin Amplification Matrix Denominator Factor and Midpoint Basis Ordering (Subsection 4.1, lines 376 & 382)

- **Source location (`arXiv:2201.07327v1`)**: Subsection 4.1, items 2–3, `main.tex` lines 374–384.
- **Note**:
  1. Line 376 prints the denominator $3z^4 + 48z^2 + 720 = 3(z^4 + 16z^2 + 240)$ in all four entries
     of the Petrov–Galerkin amplification matrix $A_z$, whereas only the $(2, 1)$ entry has
     denominator $3(z^4 + 16z^2 + 240)$ and the $(1, 1)$, $(1, 2)$, and $(2, 2)$ entries have
     denominator $z^4 + 16z^2 + 240$ (consistent with the eigenvalue formula in line 378 and
     $\lim_{z \to 0} A_z = I$).
  2. Line 382 displays the midpoint variational integrator amplification matrix with off-diagonal
     signs corresponding to state ordering $[\omega q_k, p_k]^\top$ (the transpose of the matrix in
     the $[p_k, \omega q_k]^\top$ ordering fixed in Eq. (34), line 361); orthogonality and
     unconditional stability hold in either ordering.
- **Counterexamples**:
  `Papers.arxiv_2201_07327.printedShoGalerkinAmpMatrix_counterexample` (showing
  $\det \ne 1$ even at $z = 0$) and `Papers.arxiv_2201_07327.shoMidpointVI_transpose_contrast`
  (`Papers/arxiv_2201_07327/LinearStability.lean`).
- **Amended statements**: `Papers.arxiv_2201_07327.shoGalerkinAmpMatrix`,
  `Papers.arxiv_2201_07327.isScalarOneStepGalerkinStep_shoResidual_iff`,
  `Papers.arxiv_2201_07327.det_shoGalerkinAmpMatrix`,
  `Papers.arxiv_2201_07327.hasEigenvalue_shoGalerkinAmpMatrix_iff`, and
  `Papers.arxiv_2201_07327.shoMidpointDiscreteMomentum_iff_mulVec`.

---

### 6. Unit Harmonic Oscillator Phase-Space Jacobian Displays (Subsection 4.2, lines 433 & 437)

- **Source location (`arXiv:2201.07327v1`)**: Subsection 4.2 (`\subsection{Symplectic Nature}`),
  `main.tex` lines 430–438.
- **Note**: For the unit simple harmonic oscillator $L(q, \dot{q}) = \frac{1}{2}\dot{q}^2 - \frac{1}{2}q^2$
  in phase-space coordinates $\mathbf{y}_k = [p_k, q_k]^\top$, the unnumbered displays at lines 433
  and 437 do not coincide with the actual phase-space Jacobians of the Hermite one-step variational
  and Petrov–Galerkin maps:
  1. Line 433 prints rational entries with singular $\Delta t^{-1}$ denominator factors in entries
     $(1, 1)$, $(2, 1)$, and $(2, 2)$ and determinant $\frac{68621}{68644} \ne 1$ at $\Delta t = 2$,
     so it fails the symplectic identity $J_\phi^\top J J_\phi = J$ (Eq. (35), line 419; claimed at
     line 439).
  2. Line 437 has nonsingular polynomial denominators and unit determinant for every $\Delta t$,
     but has mismatched signs and numerator polynomials compared with the actual Petrov–Galerkin
     Jacobian `shoUnitGalerkinJacobian` (differing already at $\Delta t = 1$).
  Both actual one-step harmonic-oscillator Jacobians satisfy $J_\phi^\top J J_\phi = J$ for every
  $\Delta t \in \mathbb{R}$.
- **Counterexamples**:
  `Papers.arxiv_2201_07327.printedVariationalJacobian_discrepancy` and
  `Papers.arxiv_2201_07327.printedGalerkinJacobian_discrepancy`
  (`Papers/arxiv_2201_07327/Symplecticity.lean`).
- **Amended statements**: `Papers.arxiv_2201_07327.shoUnitVariationalFlow_symplectic`,
  `Papers.arxiv_2201_07327.shoUnitGalerkinFlow_symplectic`,
  `Papers.arxiv_2201_07327.linearVariationalFlow_symplectic`, and
  `Papers.arxiv_2201_07327.linearGalerkinFlow_symplectic`.

---

### 7. Duffing Stiffness Parameters in Prose vs. Figure Captions (Subsection 5.2, lines 561, 596 & 629)

- **Source location (`arXiv:2201.07327v1`)**: Subsection 5.2 (`\subsection{Duffing Oscillator}`),
  `main.tex` lines 558–562, 596, and 629.
- **Note**: Line 561 states $\alpha = 1$ and $\beta = 0.5$ and remarks that *"With these
  specific parameter values, the Duffing oscillator can be thought of as the double-well potential
  system with dissipation"*, whereas the captions of Figures 6 and 7 (lines 596 and 629) specify
  $\alpha = -1$ and $\beta = 2$. For $U(x) = \frac{1}{2}\alpha x^2 + \frac{1}{4}\beta x^4$ (Eq. (40),
  line 558), $(\alpha, \beta) = (1, 0.5)$ is strictly convex with unique equilibrium $x = 0$
  (single-well), whereas $(\alpha, \beta) = (-1, 2)$ gives $U(x) = \frac{1}{2}(x^4 - x^2)$, matching
  Eq. (37) (line 450)'s double-well potential with equilibria $x \in \{0, \pm 1/\sqrt{2}\}$.
- **Counterexample / Contrast**:
  `Papers.arxiv_2201_07327.duffingPotential_prose_vs_caption_equilibria` and
  `Papers.arxiv_2201_07327.duffingLagrangian_doubleWell_eq`
  (`Papers/arxiv_2201_07327/Examples.lean`).
- **Parameterized formalization**: All general Duffing oscillator theorems
  (`forcedELFunctional_duffing_eq_zero_iff`, `deriv_duffingEnergy_eq`, `duffingEnergy_decay_le`,
  `oneStepVelForceMinus_duffingForce`, `oneStepVelForcePlus_duffingForce`) are proved for arbitrary
  $(\alpha, \beta, \delta) \in \mathbb{R}^3$.

---

### 8. Aeroelastic Kinetic-Energy Factors and Pitching-Moment Sign (Subsection 5.3, Eqs. (41) & (45), lines 636 & 651)

- **Source location (`arXiv:2201.07327v1`)**: Subsection 5.3 (`\subsection{Aeroelastic System}`),
  Eqs. (41), (43), (44), and (45) (`main.tex` lines 636, 644, 648, and 651).
- **Note**:
  1. Eq. (41) (line 636) prints the kinetic part of the aeroelastic Lagrangian as
     $m_{\mathrm{T}}\dot{h}^2 + I_\alpha \dot{\alpha}^2 + m_{\mathrm{W}} x_\alpha \dot{h}\dot{\alpha}$,
     omitting the $\frac{1}{2}$ factors on $m_{\mathrm{T}}\dot{h}^2$ and $I_\alpha \dot{\alpha}^2$
     and the semi-chord $b$ in the static-unbalance coupling $m_{\mathrm{W}} x_\alpha b \dot{h}\dot{\alpha}$
     required to obtain the inertial terms $m_{\mathrm{T}}\ddot{h} + m_{\mathrm{W}} x_\alpha b \ddot{\alpha}$
     and $I_\alpha \ddot{\alpha} + m_{\mathrm{W}} x_\alpha b \ddot{h}$ in Eqs. (44) and (45)
     (lines 648 and 651).
  2. Given $f_\alpha = -c_\alpha \dot{\alpha} + \rho U^2 b^2 C_{M_\alpha}\alpha_{\mathrm{eff}}$ in
     Eq. (43) (line 644) and the Lagrange–d'Alembert convention
     $\frac{\mathrm{d}}{\mathrm{d}t}\frac{\partial L}{\partial \dot{q}} - \frac{\partial L}{\partial q} - f_q = 0$
     used in Eq. (44) (line 648, which carries $-\rho U^2 b C_{L_\alpha}\alpha_{\mathrm{eff}}$),
     Eq. (45) (line 651) prints $+\rho U^2 b^2 C_{M_\alpha}\alpha_{\mathrm{eff}}$ instead of
     $-\rho U^2 b^2 C_{M_\alpha}\alpha_{\mathrm{eff}}$.
- **Counterexamples**:
  `Papers.arxiv_2201_07327.printedAeroLagrangian_discrepancy_counterexample` and
  `Papers.arxiv_2201_07327.printedAeroPitchResidual_sign_counterexample`
  (`Papers/arxiv_2201_07327/Aeroelastic.lean`).
- **Amended statements**: `Papers.arxiv_2201_07327.aeroLagrangian`,
  `Papers.arxiv_2201_07327.forcedELFunctional_aero_eq_zero_iff`, and
  `Papers.arxiv_2201_07327.deriv_aeroTotalEnergy_eq`.

## Source & Attribution

- **Title**: *Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems*
- **Author(s)**: Harsh Sharma, Mayuresh Patil, Craig Woolsey
- **Copyright**: Copyright © 2022 Harsh Sharma, Mayuresh Patil, Craig Woolsey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07327 (`arXiv:2201.07327v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2201.07327v1` (submitted January 18, 2022).
- **Coverage**: Every mathematical definition, variational and Petrov–Galerkin derivation, higher-order Hermite generalization, linear stability theorem, linear symplecticity theorem, nonlinear non-symplecticity proof, analytical convergence-order result, and mechanical benchmark model in Sections 2–5 of `arXiv:2201.07327v1` is formalized and proved:
  - **Section 2 (Background)**: Continuous Lagrange–d'Alembert principle and forced Euler–Lagrange equations on real Hilbert spaces; separable Lagrangians $\frac{1}{2}\langle \dot{\mathbf{q}}, \mathbb{M}(\mathbf{q})\dot{\mathbf{q}}\rangle - U(\mathbf{q})$ (with constant mass and configuration-dependent Christoffel covector); forced discrete Euler–Lagrange equations and discrete momentum maps; abstract coercive Petrov–Galerkin error bounds and finite-dimensional stiffness systems; and piecewise continuous Galerkin ODE discretizations.
  - **Section 3 (Hermite-based One-step Time Integrators)**: Cubic Hermite shape functions $N_1, \dots, N_4$ and exact panel inner-product integrals; one-step variational integrators (`IsOneStepVariationalStep`, `oneStepLagrangeDAlembert_iff_isOneStepVariationalStep`) and globally $C^1$ piecewise cubic trajectories; one-step Petrov–Galerkin integrators (`IsOneStepGalerkinStep`, equivalence between $\{1, t\}$ and $\{P_0, P_1\}$ shifted-Legendre test bases); and arbitrary-order degree-$(2n-1)$ two-point Hermite forced/conservative variational principles (`IsForcedHigherOrderVariationalStep`, `forcedHigherOrderLagrangeDAlembert_virtualWork_iff`) and shifted-Legendre Petrov–Galerkin one-step methods (`IsHigherOrderGalerkinStep`) with exact linear reduction at $n = 1$ (`higherOrder_one_linear_reduction`), cubic reduction at $n = 2$, exact ODE polynomial reproduction, and coupled $n = 3$ quintic witnesses.
  - **Subsection 4.1 (Linear Stability Analysis)**: Exact amplification matrices, characteristic polynomials, and eigenvalues on the simple harmonic oscillator $\ddot{q} + \omega^2 q = 0$; bounded-power and multi-step trajectory stability on $0 < z < \sqrt{28/3}$ (variational, `shoVariational_trajectory_stable`) and $0 < z < \sqrt{10}$ (Petrov–Galerkin, `shoGalerkin_trajectory_stable`); strict spectral instability on $\sqrt{28/3} < z < \sqrt{10}$ and $\sqrt{10} < z < \sqrt{12}$; comparison $\sqrt{28/3} < \sqrt{10}$ of stability limits; and unconditional orthogonal trajectory norm preservation of the two-point midpoint variational integrator for all $z \in \mathbb{R}$ (`shoMidpointVI_trajectory_norm_preserved`).
  - **Subsection 4.2 (Symplectic Nature)**: Canonical planar symplectic structure and implicit-step determinant criterion; unconditional symplecticity of classical two-point discrete variational integrators; exact canonical symplecticity of both Hermite one-step methods on arbitrary linear conservative oscillators $L(q, \dot{q}) = \frac{1}{2}m\dot{q}^2 - \frac{1}{2}k q^2$ (including the unit harmonic oscillator); and smooth quartic double-well potentials proving via the implicit function theorem that neither the Hermite one-step variational method nor the Hermite one-step Petrov–Galerkin method preserves the canonical $(p, q)$ symplectic form on general nonlinear conservative systems.
  - **Section 5 (Numerical Examples & Analytical Convergence)**: Conservative double-well oscillator with right-well confinement for negative-energy orbits (`doubleWell_well_trapped_of_neg_energy`, instantiated at $(0.74, 0)$ and $(0.995, 0)$), 3-point quadratic stage variational integrator, sharp local truncation and all-time modified/physical energy error bounds ($O(\Delta t^3)$ local / second-order global and all-time energy drift for the one-step variational method vs. $O(\Delta t^5)$ local / fourth-order global and all-time energy drift for the one-step Petrov–Galerkin method, plus fourth-order canonical discrete position and velocity ($O(\Delta t^5)$ local error) paired with second-order ($O(\Delta t^2)$) quadratic-panel interpolant velocity and mechanical energy error for the 3-point quadratic stage variational integrator), dissipative Duffing oscillator energy decay and closed-form Hermite damping forces, and the coupled 2-DOF nonlinear plunge–pitch aeroelastic airfoil on `EuclideanSpace ℝ (Fin 2)` with positive-definite coupled mass matrix, cubic pitch stiffness, quasi-steady aerodynamic lift/moment forces, power balance, componentwise Galerkin characterizations (`isOneStepGalerkinStep_aero_iff`, `isOneStepGalerkinStep_aero_components_iff`), and non-constant coupled 2-DOF discrete trajectory witnesses.
  - **Empirical plots**: Figures 3–7 and 9–12 in Section 5 (with Figure 8 depicting the 2-DOF aeroelastic schematic) report numerical trajectory overlays and error curves from floating-point simulations; their underlying governing equations, discrete step equations, energy/dissipation identities, and asymptotic accuracy orders are formalized analytically.

## Module Architecture

| Paper Section | Lean Module | Primary Contents |
|:--- |:--- |:--- |
| General two-point Hermite & shifted Legendre theory | `PaperLib.NumericalAnalysis.Approximation.TwoPointHermite` (`PaperLib/NumericalAnalysis/Approximation/TwoPointHermite.lean`) | Unit and $[0, h]$-scaled arbitrary-order two-point Hermite cardinal basis, polynomial unisolvency of degree $\le 2n - 1$, cubic Hermite $N_1$–$N_4$, globally $C^1$ uniform-grid splines, and $L^2([0, h])$ orthogonality of shifted Legendre polynomials |
| Section 2 | `Papers.arxiv_2201_07327.Background` (`Papers/arxiv_2201_07327/Background.lean`) | Forced continuous and discrete Lagrange–d'Alembert principles, separable Lagrangians, coercive Petrov–Galerkin weak problems, and continuous Galerkin ODE discretizations |
| Subsections 3.1–3.3 | `Papers.arxiv_2201_07327.OneStepMethods` (`Papers/arxiv_2201_07327/OneStepMethods.lean`) | Cubic Hermite panel integrals, one-step variational and Petrov–Galerkin integrators, and global $C^1$ spline trajectories |
| Subsection 3.4 | `Papers.arxiv_2201_07327.HigherOrderMethods` (`Papers/arxiv_2201_07327/HigherOrderMethods.lean`) | Degree-$(2n-1)$ two-point Hermite forced/conservative variational principles, shifted-Legendre Petrov–Galerkin methods, cubic reduction at $n = 2$, and coupled $n = 3$ quintic witnesses |
| Subsection 4.1 | `Papers.arxiv_2201_07327.LinearStability` (`Papers/arxiv_2201_07327/LinearStability.lean`) | Harmonic oscillator amplification matrices, eigenvalues, exact stability and instability intervals, and midpoint variational integrator comparison |
| Subsection 4.2 (Linear & Two-Point) | `Papers.arxiv_2201_07327.Symplecticity` (`Papers/arxiv_2201_07327/Symplecticity.lean`) | Canonical symplectic form, implicit-step symplecticity criterion, two-point variational baseline, and exact symplecticity on linear conservative systems |
| Subsection 4.2 (Nonlinear) | `Papers.arxiv_2201_07327.NonlinearSymplecticity` (`Papers/arxiv_2201_07327/NonlinearSymplecticity.lean`) | Phase-space partial Jacobians of nonlinear conservative one-step residuals and implicit-function-theorem disproofs of canonical symplecticity on quartic double-well potentials |
| Subsections 5.1–5.2 | `Papers.arxiv_2201_07327.Examples` (`Papers/arxiv_2201_07327/Examples.lean`) | Double-well potential, 3-point quadratic stage variational integrator, second-order vs. fourth-order trajectory and modified-energy convergence, and dissipative Duffing oscillator |
| Subsection 5.3 | `Papers.arxiv_2201_07327.Aeroelastic` (`Papers/arxiv_2201_07327/Aeroelastic.lean`) | Coupled 2-DOF plunge–pitch nonlinear aeroelastic airfoil on `EuclideanSpace ℝ (Fin 2)`, forced Euler–Lagrange equations, power balance, and non-constant coupled trajectory witness |
| Paper umbrella | `Papers.arxiv_2201_07327` (`Papers/arxiv_2201_07327.lean`) | Re-exports all eight paper modules |

## Shared Foundations Reused

- `PaperLib.Analysis.Variational.EulerLagrange`: `TauCeti.lagrangianAction`, `TauCeti.intervalAction`, `TauCeti.fundamental_lemma_calculus_of_variations_iff`.
- `PaperLib.NumericalAnalysis.FiniteElement.Galerkin`: `IsCoercive`, `IsCoercive.solutionOfFunctional`, `IsCoercive.galerkinSolution`, `IsCoercive.norm_sub_galerkinProjector_le`.
- `PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator`: `VariationalIntegrator.discreteActionSum`, `VariationalIntegrator.IsDiscreteEulerLagrange`, `VariationalIntegrator.IsScalarStageDiscreteEulerLagrange`, `TauCeti.stdSymplecticForm`, `SeparableSplitting.IsSymplecticLinear`, `SeparableSplitting.IsSymplecticFDerivAt`, `VariationalIntegrator.matrixToProdCLM`, `VariationalIntegrator.prodToFinTwo`.
- `PaperLib.NumericalAnalysis.Approximation.TwoPointHermite`: `Polynomial.unitHermiteBasis`, `NumericalAnalysis.twoPointHermiteInterp`, `NumericalAnalysis.panelCubicHermite`, `NumericalAnalysis.uniformHermiteSpline`, `NumericalAnalysis.intervalShiftedLegendre`.

See `## Formalization Notes` for a summary of statement and typographical discrepancies in `arXiv:2201.07327v1` and their corresponding Lean counterexamples and amended theorems.
