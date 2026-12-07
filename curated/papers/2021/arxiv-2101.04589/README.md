# Propagation of Rays in 2D and 3D Waveguides (`arXiv:2101.04589v1`)

Lean 4 formalization of the analytical, variational, symplectic, dynamical-indicator, and ergodic theory results in Gabriele Gradoni, Federico Panichi, and Giorgio Turchetti, *"Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov and Reversibility fast indicators"* (`arXiv:2101.04589v1`, DOI `10.1063/5.0043782`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Formalization Notes

The notes below record typographical and mathematical discrepancies identified in the compiled LaTeX source (`paper.tex`, `arXiv:2101.04589v1`, DOI `10.1063/5.0043782`) during formalization (Notes 1–12), together with two substantive domain restrictions added inside the paper's standing $0 \le \varepsilon \le 1$ range (Notes 13–14). Section and equation numbers below follow the compiled REVTeX numbering of `paper.tex` (where Appendices A and B continue the equation counter consecutively from Eq. (41) without resetting, and the duplicate label in Appendix A compiles to Eqs. (45)–(46)).

### 1. Section II, Eq. (7) (line 407): sign of $\partial h(x_1, s) / \partial s$

- **Source text**: Prints $\partial h(x_1, s) / \partial s = \mathbf{v} \cdot \boldsymbol{\tau} = -\cos \psi'$ (Eq. (7), line 407).
- **Exact statement**: With the outgoing unit vector $\mathbf{v} = (x_1 - x, -1 - \varepsilon f(x))^T / h(x_1, s)$ (Eq. (6), line 388) and unit tangent $\boldsymbol{\tau} = (1, \varepsilon f'(x))^T / \sqrt{1 + \varepsilon^2 f'(x)^2}$ (Eq. (6), line 390), differentiating $h(x_1, s) = \sqrt{(x - x_1)^2 + (1 + \varepsilon f(x))^2}$ gives $\partial h(x_1, s) / \partial s = -\mathbf{v} \cdot \boldsymbol{\tau} = -\cos \psi'$ (needed so stationarity $\partial(h_0 + h_1)/\partial s = 0$ yields $\mathbf{v}_0 \cdot \boldsymbol{\tau} = \mathbf{v} \cdot \boldsymbol{\tau}$).
- **Lean repair & counterexample**: `hasDerivAt_rayLen2D_target_x` and `eq7_paper_sign_counterexample` in [Waveguide2D.lean](Papers/arxiv_2101_04589/Waveguide2D.lean).

### 2. Section II, Eq. (7) (line 408): denominator of $\partial h(x_1, s) / \partial x_1$

- **Source text**: Prints $\partial h(x_1, s) / \partial x_1 = (x_1 - x) / h(x_0, s) = v_{x,1}$ (Eq. (7), line 408).
- **Exact statement**: The denominator is $h(x_1, s)$ rather than $h(x_0, s)$: $\partial h(x_1, s) / \partial x_1 = (x_1 - x) / h(x_1, s) = v_{x,1}$.
- **Lean repair & counterexample**: `hasDerivAt_rayLen2D_target_x1` and `eq7_paper_denom_counterexample` in [Waveguide2D.lean](Papers/arxiv_2101_04589/Waveguide2D.lean).

### 3. Section III, Eq. (10) (line 481): sign in $v_z$ for 3D ray velocity

- **Source text**: Prints $\mathbf{v} = (v_x, v_y, v_z)$ with $v_z = \sqrt{1 - v_x^2 + v_y^2}$ (Eq. (10), line 481).
- **Exact statement**: Unit speed $\|\mathbf{v}\| = 1$ (and consistency with Eq. (14), line 537, and the Hamiltonian at line 506) requires $v_z = \sqrt{1 - v_x^2 - v_y^2}$.
- **Lean repair & counterexample**: `unperturbed3DVelZ_unit_norm` and `eq10_paper_sign_counterexample` in [Waveguide3D.lean](Papers/arxiv_2101_04589/Waveguide3D.lean).

### 4. Section III, Eq. (11) (line 499): coordinate variable in 3D unperturbed update

- **Source text**: Prints $y_{n+1} = y_n + 2 \tau v_{y,n} = x_n + 2 v_{y,n} / v_{z,n}$ (Eq. (11), lines 498–499).
- **Exact statement**: The right-hand side updates $y_n$, not $x_n$: $y_{n+1} = y_n + 2 v_{y,n} / v_{z,n}$.
- **Lean repair & counterexample**: `unperturbed3DMap_apply`, `unperturbed3DMap_iterate`, and `eq11_paper_var_counterexample` in [Waveguide3D.lean](Papers/arxiv_2101_04589/Waveguide3D.lean).

### 5. Section IV.A (line 634): asymptotic root limit of $E_{L,n}$

- **Source text**: Prints $\lim_{n \to \infty} (E_{L,n})^{1/n} = \lambda_1$ (line 634), after correctly writing $E_{L,n}^2 \simeq e^{2 n \lambda_1}$ on line 633 and $C = \lambda_1 = \lim_{t \to \infty} t^{-1} \log E_L(t)$ in Eq. (36) (line 1186).
- **Exact statement**: The $n$-th root $(E_{L,n})^{1/n} = (E_{L,n}^2)^{1/(2n)}$ converges to $\exp(\lambda_1)$, whereas $n^{-1} \log E_{L,n} \to \lambda_1$.
- **Lean repair & counterexample**: `tendsto_rpow_lyapunovErrorSq_eq_exp` and `l634_paper_limit_counterexample` in [ChannelCapacity.lean](Papers/arxiv_2101_04589/ChannelCapacity.lean).

### 6. Section IV.C (line 744): oscillation frequency of $E_{L,n}^2$ for conjugated rotations

- **Source text**: For $M(\mathbf{x}) = T R(\omega) T^{-1} \mathbf{x}$, line 744 prints $E_{L,n}^2 = A + (2 - A) \cos(\omega n)$ with $A \ge 2$.
- **Exact statement**: Because $R(n\omega)^T (T^T T) R(n\omega)$ involves quadratic trigonometric forms in $n\omega$, the exact formula has double frequency $2\omega$: $E_{L,n}^2 = A + (2 - A) \cos(2 \omega n)$ with $A = 1 + \frac{1}{2} \det(T)^{-2} \operatorname{Tr}((T^T T)^2) \ge 2$.
- **Lean repair & counterexample**: `lyapunovErrorSq_conj_rotation` (with `conjRotCoeff`) and `l744_paper_freq_counterexample` in [IntegrableMaps.lean](Papers/arxiv_2101_04589/IntegrableMaps.lean).

### 7. Section IV.C (line 745): growth order of $E_{R,n}$ for conjugated rotations

- **Source text**: Immediately following $E_{L,n}^2 = A + (2 - A)\cos(\omega n)$, line 745 states that "$E_{R,n}$ has a linear growth with oscillations."
- **Exact statement**: By Eq. (23), $E_{R,n}^2$ satisfies linear-in-$n$ bounds $4 n \le E_{R,n}^2 \le 4(A - 1)n$ (with bounded oscillatory terms), whereas $E_{R,n}$ itself grows as $\Theta(\sqrt{n})$ ($E_{R,n} / n \to 0$; for $T = I$, $E_{R,n} = 2\sqrt{n}$).
- **Lean repair & counterexample**: `reversibilityErrorSq_conj_rotation_bounds`, `tendsto_sqrt_reversibilityErrorSq_conj_rot_div` in [IntegrableMaps.lean](Papers/arxiv_2101_04589/IntegrableMaps.lean), and `l745_paper_linear_counterexample` in [WaveguideWitnesses.lean](Papers/arxiv_2101_04589/WaveguideWitnesses.lean).

### 8. Section IV.C, Eq. (27) (line 792; line 787): missing normal-form shear term in hyperbolic $E_{L,n}^2$

- **Source text**: Line 787 prints $P_{n+1} = e^{\lambda(XY)} P_n$ (a variable typo for $\lambda(XP)$), and Eq. (27) (line 792) prints $E_{L,n}^2(\mathbf{X}) = e^{2 n \lambda} (1 + n X P \lambda'(XP))^2 (1 + O(e^{-2\lambda n}))$.
- **Exact statement**: The Jacobian of $(X, P) \mapsto (e^{-n\lambda(XP)} X, e^{n\lambda(XP)} P)$ contains an off-diagonal entry $e^{n\lambda(XP)} n P^2 \lambda'(XP)$ along the expanding component, giving the exact leading factor $(1 + n X P \lambda'(XP))^2 + (n P^2 \lambda'(XP))^2$ (with remainder $O(e^{-4\lambda(XP)n})$ whenever $P \neq 0$ or $\lambda'(XP) = 0$). Omitting $(n P^2 \lambda'(XP))^2$ makes the asymptotic ratio diverge to $+\infty$ along $X = 0, P \neq 0$ and converge to $2 \neq 1$ along $X = P \neq 0$ when $\lambda' \neq 0$.
- **Lean repair & counterexamples**: `isBigO_eq27_sharp`, `isBigO_eq27`, `isBigO_eq27_of_ne_zero`, `eq27_paper_counterexample_zero_x`, and `eq27_paper_counterexample_diag` in [HyperbolicMaps.lean](Papers/arxiv_2101_04589/HyperbolicMaps.lean).

### 9. Section VI (line 1004): constant term in the Taylor expansion at $(0, \pi)$

- **Source text**: Prints $f \simeq 1 + \frac{1}{2}(x^2 + (y - \pi)^2)$ near $(0, \pi)$ for $f(x, y) = \cos x \cos y$.
- **Exact statement**: Since $\cos 0 \cos \pi = -1$, the local expansion around the hyperbolic saddle/minimum $(0, \pi)$ is $f(x, y) = -1 + \frac{1}{2}(x^2 + (y - \pi)^2) + O((x^2 + (y - \pi)^2)^2)$.
- **Lean repair & counterexample**: `cosSurf3D_taylor_zero_pi` and `l1004_paper_taylor_counterexample` in [Waveguide3DModel.lean](Papers/arxiv_2101_04589/Waveguide3DModel.lean).

### 10. Appendix B, Eq. (49) (line 1487; Eq. (48), line 1469): partial derivative in $ds_y$

- **Source text**: Line 1487 prints $ds_y = \sqrt{1 + \varepsilon^2 f_x^2(x, y)}\, dy$ (after defining $s_y(x, y) = \int_0^y \sqrt{1 + \varepsilon^2 f_y^2(x, y')}\, dy'$ in Eq. (49), line 1481; additionally, Eq. (48), line 1469, repeats the symbol $\boldsymbol{\tau}_x$ where $\boldsymbol{\tau}_y$ is intended).
- **Exact statement**: Keeping $x$ fixed gives $ds_y = \sqrt{1 + \varepsilon^2 f_y^2(x, y)}\, dy$.
- **Lean repair & counterexample**: `hasDerivAt_arcLength3DY` in [Waveguide3D.lean](Papers/arxiv_2101_04589/Waveguide3D.lean) and `eqB2_paper_deriv_counterexample` in [WaveguideWitnesses.lean](Papers/arxiv_2101_04589/WaveguideWitnesses.lean).

### 11. Appendix B, Eq. (51) (line 1509; line 1533): outgoing 3D velocity $\mathbf{v}$

- **Source text**: Line 1509 prints $\mathbf{v} = (x_1 - x_0, y_1 - y_0, 1 + \varepsilon f(x, y))^T / h(x_1, y_1, x, y)$ (and lines 1533–1534 print $\mathbf{v}_0 \cdot \boldsymbol{\tau}_\alpha = \mathbf{v}_0 \cdot \boldsymbol{\tau}_\alpha$ for $\mathbf{v}_0 \cdot \boldsymbol{\tau}_\alpha = \mathbf{v} \cdot \boldsymbol{\tau}_\alpha$).
- **Exact statement**: The normalized velocity from $Q = (x, y, 1 + \varepsilon f(x, y))$ to $P_1 = (x_1, y_1, 0)$ is $(P_1 - Q)/h_1 = (x_1 - x, y_1 - y, -(1 + \varepsilon f(x, y)))^T / h_1$, which has unit norm and satisfies Eq. (52).
- **Lean repair & counterexample**: `outgoingVel3D`, `hasDerivAt_rayLen3D_target_x`, `hasDerivAt_rayLen3D_target_y`, and `eqB4_paper_vel_counterexample` in [Waveguide3D.lean](Papers/arxiv_2101_04589/Waveguide3D.lean).

### 12. Appendix B, Eq. (53) (line 1545): factor and sign of $\partial h_1 / \partial y_1$

- **Source text**: Prints $(\partial h_1 / \partial y_1) h_1 = (y_1 - y) / h_1 = -v_{y,1}$ (Eq. (53), line 1545).
- **Exact statement**: Differentiating $h_1 = \sqrt{(x - x_1)^2 + (y - y_1)^2 + (1 + \varepsilon f(x, y))^2}$ with respect to $y_1$ gives $\partial h_1 / \partial y_1 = (y_1 - y) / h_1 = +v_{y,1}$.
- **Lean repair & counterexample**: `hasDerivAt_rayLen3D_y₁` and `eqB6_paper_sign_counterexample` in [Waveguide3D.lean](Papers/arxiv_2101_04589/Waveguide3D.lean).

### 13. Section V, Eq. (30): domain restrictions for 2D cosine waveguide normal-form conjugacies

- **Source text**: Under the standing corrugation range $0 \le \varepsilon \le 1$, Section V states that the linearized map $\mathbf{L}$ in Eq. (30) at $(0, 0)$ is conjugated to a rotation $R(\omega)$ with $\sin^2(\omega/2) = \varepsilon(1 + \varepsilon)$, and at $(\pi, 0)$ is conjugated to a hyperbolic rotation $R_H(\alpha)$ with $\sinh^2(\alpha/2) = \varepsilon(1 - \varepsilon)$.
- **Exact domain restrictions**:
  - For the elliptic conjugacy (`cosEllipticMatrix_conj_rotation` in [Waveguide2DTangent.lean](Papers/arxiv_2101_04589/Waveguide2DTangent.lean)), the real angle $\omega$ and invertible similarity require $0 < \varepsilon$ and $\varepsilon(1 + \varepsilon) < 1$ (equivalently $0 < \varepsilon < (\sqrt{5} - 1)/2 \approx 0.618$, the period-doubling threshold where $\frac{1}{2}\operatorname{Tr}(\mathbf{L}) = 1 - 2\varepsilon(1 + \varepsilon) = -1$ and the fixed point loses linear ellipticity).
  - For the hyperbolic conjugacy (`cosHyperbolicMatrix_conj_hypRot` in [Waveguide2DTangent.lean](Papers/arxiv_2101_04589/Waveguide2DTangent.lean)), non-degenerate conjugacy requires $0 < \varepsilon < 1$ so that $\varepsilon(1 - \varepsilon) > 0$ (excluding the flat limit $\varepsilon = 0$ and the boundary-contact limit $\varepsilon = 1$).

### 14. Section V (lines 867–875): domain restriction for the bisection transit-time bracket

- **Source text**: Section V (lines 867–875) states that the implicit transit-time equation $\tau v_z = 1 + \varepsilon f(x + \tau v)$ in Eq. (9) is solved by bisection initialized on $[\tau_1, \tau_2] = [0.5/\sqrt{1 - v^2},\, 1.5/\sqrt{1 - v^2}]$ (and analogously $[0.5/v_z,\, 1.5/v_z]$ for the 3D implicit equation in Eq. (14)).
- **Exact domain restriction**: Since $|f| \le 1$ gives $1 - \varepsilon \le \tau v_z \le 1 + \varepsilon$, guaranteeing that the unique transit time $\tau$ lies inside $[0.5/v_z,\, 1.5/v_z]$ requires the sharp restriction $0 \le \varepsilon \le 1/2$ within the paper's standing $0 \le \varepsilon \le 1$ range (for $\varepsilon > 1/2$, the true root can exit the bracket). Formalized in `existsUnique_transitTime2D_bisection` ([Waveguide2D.lean](Papers/arxiv_2101_04589/Waveguide2D.lean)), `existsUnique_transitTime3D_bisection` ([Waveguide3D.lean](Papers/arxiv_2101_04589/Waveguide3D.lean)), and `exists_transitTime2D_bisection` / `exists_transitTime3D_bisection` ([WaveguideWitnesses.lean](Papers/arxiv_2101_04589/WaveguideWitnesses.lean)).

## Source & Attribution

- **Title**: *Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov and Reversibility fast indicators*
- **Author(s)**: Gabriele Gradoni, Federico Panichi, Giorgio Turchetti
- **Copyright**: Copyright © 2021 Gabriele Gradoni, Federico Panichi, Giorgio Turchetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04589 (`arXiv:2101.04589v1`); DOI: https://doi.org/10.1063/5.0043782; arXiv nlin.CD (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Sections II–VII and Appendices A–B of `paper.tex` (`arXiv:2101.04589v1`) are formalized strictly inside `namespace Papers.arxiv_2101_04589` under standard Lean axioms:

- **2D and 3D Waveguide Maps & Symplecticity (Sections II–III, Appendices A–B)**: unperturbed ray maps, interpolating Hamiltonians, `sin θ` and Lebesgue invariant measures, separatrix frequency divergence, Fermat variational reflection laws, general `2d` and `4D` generating-function symplecticity (`Matrix.symplecticGroup`), implicit transit-time solvability and bisection brackets (Section V, lines 867–875), $2\pi$ cylinder periodicity, time-reversal velocity-flip involutions, explicit 2D tangent map (Eqs. (42), (44)–(47)), and `Sp(1, ℝ)` membership.
- **Dynamical Indicators & Integrable/Hyperbolic Normal Forms (Section IV)**: isotropic unit noise (`stdGaussian` witnesses), independent noise families, squared Lyapunov error $E_{L,n}^2$, basis invariance, symplectic lower bounds, tangent cocycle limits (Eqs. (15)–(18)), noisy forward/reversed orbits, covariance trace formula, symplectic reversibility error sum/recurrence, round-off reversibility error (Eqs. (19)–(24)), conjugated-rotation and twist-map growth (Eqs. (25)–(26)), and linear/nonlinear hyperbolic asymptotics (Eq. (27)).
- **2D and 3D Cosine Waveguides (Sections V–VI)**: elliptic and hyperbolic fixed-point families, decoupled `4 × 4` block linearizations (Eqs. (28)–(32)), normal-form rotation and hyperbolic-rotation conjugacies, invariant $(x, v_x)$ and diagonal $\pi/4$ planes, anisotropic degeneracy removal (line 1002), and block-diagonal tangent decomposition along `y = v_y = 0` (lines 1050–1060).
- **Channel Capacity, Oseledets Reciprocity & Separatrix Scaling (Section VII)**: reciprocal symplectic singular-value pairs, `C_{L,n} ≤ C_{R,n}` bounds, ergodic Furstenberg–Kesten / Oseledets bridges, shadow-orbit finite-difference convergence (Eqs. (33)–(34)), Shannon–Hartley rate (Eq. (35)), phase-space averages (Eq. (40)), unperturbed $O((\log n)/n)$ scaling (Eq. (38)), and the 2D pendulum separatrix approximation (Eq. (39)).

**Non-theorem numerical and empirical boundary**: Numerical trajectory plots, `N_g × N_g` color maps (Figs. 3–9, 11–13), floating-point round-off experiments, Monte Carlo sampling remarks, and the empirical quadratic fit Eq. (41) ($C(\varepsilon) = 2.4\varepsilon - 1.6\varepsilon^2$ on $0 \le \varepsilon \le 1/2$) are numerical illustrations rather than mathematical theorems; `empiricalCapacityFit` formalizes the algebraic properties (exact endpoint value $0.8$ and strict monotonicity on $[0, 1/2]$) of the fitted curve. Twelve typographical and mathematical statement discrepancies in `arXiv:2101.04589v1` are repaired with compiling counterexamples, and two sharp domain restrictions inside $0 \le \varepsilon \le 1$ are documented, in `## Formalization Notes`.

## Module Map

| Module | Source Coverage & Core Declarations |
|:--- |:--- |
| [Papers/arxiv_2101_04589.lean](Papers/arxiv_2101_04589/) | Top-level re-export umbrella for all 12 leaf modules. |
| [SymplecticIndicators.lean](Papers/arxiv_2101_04589/SymplecticIndicators.lean) | Sec. IV.A (Eqs. (15)–(18), (21)): `IsIsotropicUnitNoise`, `IsIndependentNoiseFamily`, `lyapunovErrorSq`, `cocycleProduct`, `hasFDerivAt_iterate`. |
| [ReversibilityError.lean](Papers/arxiv_2101_04589/ReversibilityError.lean) | Sec. IV.B (Eqs. (19)–(24)): `reversibilityLinearDisp`, `covarianceOperator_reversibilityLinearDisp`, `reversibilityErrorSq_eq_sum`, `reversibilityRoundOffError`, `iterate_comp_eq_id_of_reversible`. |
| [Waveguide2D.lean](Papers/arxiv_2101_04589/Waveguide2D.lean) | Sec. II (Eqs. (1)–(9)), App. A (Eqs. (45)–(46)): `generatingFunction_mem_symplecticGroup`, `unperturbed2DMap`, `fermat_stationary_iff_reflection`, `hasFDerivAt_fermatGeneratingFunction`, `hasStrictFDerivAt_transitTime2D`, `corrugated2DMap`. |
| [Waveguide2DTangent.lean](Papers/arxiv_2101_04589/Waveguide2DTangent.lean) | App. A (Eqs. (42), (44)–(47)), Sec. V (Eqs. (28)–(30)): `hasFDerivAt_corrugated2DMap`, `corrugated2DJacobian_mem_symplecticGroup`, `tendsto_corrugated2DJacobian_zero`, `cosEllipticMatrix_conj_rotation`, `cosHyperbolicMatrix_conj_hypRot`. |
| [ChannelCapacity.lean](Papers/arxiv_2101_04589/ChannelCapacity.lean) | Sec. IV.A (line 634), Sec. VI (Eqs. (33)–(34)), Sec. VII (Eqs. (35)–(37), (40), (41)): `symplectic_singularValues_pair`, `ae_tendsto_channelCap_topLyapunovExponent`, `ae_chiTop_add_chiBot_eq_zero_of_symplecticGroup`, `tendsto_shadowLyapunovErrorSq`, `tendsto_rpow_lyapunovErrorSq_eq_exp`. |
| [ChannelScalingAndSeparatrix.lean](Papers/arxiv_2101_04589/ChannelScalingAndSeparatrix.lean) | Sec. VII (Eqs. (38)–(39)): `unperturbed2D_capacityL_isBigO`, `unperturbed2D_capacityR_isBigO`, `pendulumSeparatrixHam`, `corrugated2DMap_cos_near_zero_approx`. |
| [IntegrableMaps.lean](Papers/arxiv_2101_04589/IntegrableMaps.lean) | Sec. IV.C (Eqs. (25)–(26), lines 744–745): `lyapunovErrorSq_conj_rotation`, `reversibilityErrorSq_conj_rotation_bounds`, `lyapunovErrorSq_twistMapJacobian`, `reversibilityErrorSq_conjTwist_eventually_ge`. |
| [HyperbolicMaps.lean](Papers/arxiv_2101_04589/HyperbolicMaps.lean) | Sec. IV.C (Eq. (27), lines 787–796): `tendsto_reversibilityErrorSq_div_lyapunovErrorSq_linearHyp`, `isBigO_eq27_sharp`, `isBigO_eq27`, `eq27_paper_counterexample_zero_x`, `eq27_paper_counterexample_diag`. |
| [Waveguide3D.lean](Papers/arxiv_2101_04589/Waveguide3D.lean) | Sec. III (Eqs. (10)–(14)), App. B (Eqs. (48)–(54)): `unperturbed3DMap`, `fermat3D_stationary_iff_reflection`, `fermat3D_mem_symplecticGroup`, `hasStrictFDerivAt_transitTime3D`, `corrugated3DMap`. |
| [Waveguide3DModel.lean](Papers/arxiv_2101_04589/Waveguide3DModel.lean) | Sec. VI (Eqs. (31)–(32), lines 959–1006): `cosSurf3D`, `cosWaveguide3D_iterate_y_zero`, `cosWaveguide3D_iterate_diag`, `diagSumBlocks`, `cosSurf3D_taylor_zero_pi`. |
| [Waveguide3DTangent.lean](Papers/arxiv_2101_04589/Waveguide3DTangent.lean) | Sec. VI (Eq. (32), lines 1002, 1050–1060): `hasFDerivAt_corrugated3DMap_crit`, `hasFDerivAt_cosWaveguide3D_elliptic`, `hasFDerivAt_cosWaveguide3D_hyperbolic`, `hasFDerivAt_anisoCos3D_zero`, `hasFDerivAt_cosWaveguide3D_y_zero_slice`. |
| [WaveguideWitnesses.lean](Papers/arxiv_2101_04589/WaveguideWitnesses.lean) | Sec. V bisection (lines 867–875), joint non-vacuity witnesses, and counterexamples: `exists_transitTime2D_bisection`, `exists_transitTime3D_bisection`, `fermat3D_mem_symplecticGroup_moving_witness`, `eqB2_paper_deriv_counterexample`, `l745_paper_linear_counterexample`. |

## Verification

- Build: `lake build`
- Linter & module system: `lake exe runLinter --no-build` and `lake exe module-system Papers.arxiv_2101_04589`
- Axiom check: `lake exe axioms --module Papers.arxiv_2101_04589` (standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`)
