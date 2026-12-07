# An Extended Picard Method to Solve Non-Linear Systems of ODE with Applications (`arXiv:2503.02856v1`)

Lean 4 formalization of Manuel Gadella and Luis P. Lara, *An Extended Picard Method to solve non-linear systems of ODE with applications* (`arXiv:2503.02856v1`, `PICARD_N.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified between the compiled preprint `PICARD_N.tex` (`arXiv:2503.02856v1`) and the corresponding verified Lean 4 theorems, together with compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2503_02856/ErrataCounterexamples.lean).

1. **Exponential sign inside the Duhamel norm estimate — Equations (9) and (11) (`PICARD_N.tex`, lines 115–117, 127–129)**
   - **Preprint statement**: Equations (9) and (11) write $\int_a^x \|e^{(s-x)A}\mathbf{G}(s, \mathbf{y}_0(s))\|\,ds$ and $\int_a^x \|e^{(s-x)A}[\mathbf{G}(s, \mathbf{y}_1(s)) - \mathbf{G}(s, \mathbf{y}_0(s))]\|\,ds$ with exponent $(s - x)A$ rather than $(x - s)A$ from Equation (5).
   - **Mathematical note**: For $N = 1$, $A = I_1$, $[a, b] = [0, 1]$, $x = 1$, and $\mathbf{G}(s, \mathbf{y}_0(s)) = \mathbf{e}_0$, $\int_0^1 \|e^{(1-s)A}\mathbf{e}_0\|\,ds = e - 1 \ne 1 - e^{-1} = \int_0^1 \|e^{(s-1)A}\mathbf{e}_0\|\,ds$, although both satisfy the uniform bound $M = e^{2c\|A\|}$ with $c = \max(|a|, |b|)$.
   - **Lean verification**: Counterexample in `errata_exp_sign_counterexample` (`ErrataCounterexamples.lean`); corrected bounds with $(x - s)A$ in `norm_extendedPicardIter_one_sub_zero_le` and `norm_extendedPicardIter_succ_sub_le` (`Convergence.lean`).

2. **Lipschitz exponent in iterate and derivative bounds — Equations (13), (14), and (17) (`PICARD_N.tex`, lines 139–148, 169–171)**
   - **Preprint statement**: Equation (13) states $\|\mathbf{y}_2(x) - \mathbf{y}_1(x)\| \le H M^2 K^2 \frac{(x-a)^2}{2}$, Equation (14) states $\|\mathbf{y}_k(x) - \mathbf{y}_{k-1}(x)\| \le H M^k K^k \frac{(x-a)^k}{k!}$ for $k \ge 1$, and Equation (17) states $\|\mathbf{y}'_{k+1}(x) - \mathbf{y}'_k(x)\| \le H M^k K^{k+1} \frac{(b-a)^k}{k!} + H\|A\| M^{k+1} K^{k+1} \frac{(b-a)^{k+1}}{k!}$ for $k \ge 1$.
   - **Mathematical note**: Since the base step ($k = 1$, Equation (10)) carries $K^0 = 1$, each induction step multiplies by one factor of $K$, giving Lipschitz exponent $K^{k-1}$ in Equation (14) (in particular $K^1$ in Equation (13)) and $K^k$ in Equation (17) (where the $k!$ denominator in the second term is already a valid upper bound obtained directly from the endpoint bound in Equation (14)). Whenever $0 < K < 1$, the printed bounds with $K^k$ and $K^{k+1}$ fail. For $N = 1$, $A = 0$, $[a, b] = [0, 1]$, $\mathbf{y}_0 \equiv 0$, $\mathbf{G}(s, \mathbf{v}) = \frac{1}{2}\mathbf{v} + \mathbf{e}_0$ ($H = 1, K = 1/2, M = 1$), at $x = 1$ we have $\|\mathbf{y}_2(1) - \mathbf{y}_1(1)\| = 1/4 > 1/8$ and $\|\mathbf{y}'_2(1) - \mathbf{y}'_1(1)\| = 1/2 > 1/4$.
   - **Lean verification**: Counterexample in `errata_lipschitz_exponent_counterexample` (`ErrataCounterexamples.lean`); corrected bounds in `norm_extendedPicardIter_succ_sub_le`, `norm_extendedPicardIter_succ_sub_le_endpoint`, and `norm_deriv_extendedPicardIter_diff_le` (`Convergence.lean`, matching the $K^k$ exponent and $k!$ denominator in Equation (17)).

3. **Prefactor and integrand variable in the Mathieu recurrences — Equations (26)–(27) (`PICARD_N.tex`, lines 239–241)**
   - **Preprint statement**: With $r = 1$, $q = 0.05$, and seed $(y_0(x), z_0(x)) = (\cos x, -\sin x)$, Equation (26) omits `=` and writes prefactor $r$ instead of $q$, while Equation (27) writes prefactor $r$ and integrand $z_{k-1}(t)$ instead of $y_{k-1}(t)$.
   - **Mathematical note**: From Equation (23) with $r = 1$, the perturbation is $\mathbf{G}(x, (y, z)) = (0, 2q\cos(2x)\,y)$, so both recurrences carry prefactor $q$ and depend solely on $y_{k-1}(t)$. At $q = 1/20$, $k = 1$, and $x = \pi/2$, the true first iterate satisfies $y_1(\pi/2) = \pi/80 \ne \pi/4$ and $z_1(\pi/2) = -1 \ne -1 + \pi/4$.
   - **Lean verification**: Counterexample in `errata_mathieu_recurrence_counterexample` (`ErrataCounterexamples.lean`); corrected recurrences in `extendedPicardIter_mathieu_fst` and `extendedPicardIter_mathieu_snd` (`ClassicalEquations.lean`).

4. **Forcing sign and constant seed in the Mathieu eigenvalue iteration — Equation (32) (`PICARD_N.tex`, lines 322–325)**
   - **Preprint statement**: Equation (32) writes $z'_k(x) = -r y_k(x) - 2q\cos(2x)y_{k-1}(x)$ and specifies the constant initial seed $(y_0(x), z_0(x)) \equiv (0, 1)$.
   - **Mathematical note**: To recover Equation (21), $y'' + (r - 2q\cos(2x))y = 0$, at a fixed point $y_k = y_{k-1} = y$, the perturbation term in $z'_k$ must be $+2q\cos(2x)y_{k-1}(x)$; moreover, the homogeneous solution of $y'_0 = z_0, z'_0 = -r y_0$ with $(y_0(0), z_0(0)) = (0, 1)$ for $r > 0$ is $(\sin(\sqrt{r}x)/\sqrt{r}, \cos(\sqrt{r}x))$ rather than the constant $(0, 1)$ (which violates $y'_0 = z_0$).
   - **Lean verification**: Counterexample in `errata_mathieu_eigen_sign_counterexample` (`ErrataCounterexamples.lean`); corrected homogeneous seed and iteration in `mathieuEigenSeed`, `hasDerivAt_mathieuEigenSeed`, and `hasDerivAt_mathieuEigenIter` (`ClassicalEquations.lean`).

5. **Quadratic coefficient in the Bratu iteration — Equation (45) (`PICARD_N.tex`, lines 482–484)**
   - **Preprint statement**: For $\alpha = 1$, Equation (45) writes $z'_k(x) = -1 - y_k(x) - y_{k-1}^2(x)$.
   - **Mathematical note**: Both Equation (44) ($z' = -\alpha(1 + y + \frac{1}{2}y^2)$) and the integrated recurrences Equations (46)–(47) ($\frac{1}{2}\int_0^x (2 + y_{k-1}^2(t))\dots\,dt$) carry the factor $1/2$ on $y_{k-1}^2(x)$, so $z'_k(x) = -1 - y_k(x) - \frac{1}{2}y_{k-1}^2(x)$. For $u = 1$, $k = 1$, and $x = \pi/2$, $y_0(\pi/2) = 1 \ne 0$, so the two right-hand sides differ by $1/2$.
   - **Lean verification**: Counterexample in `errata_bratu_quad_factor_counterexample` (`ErrataCounterexamples.lean`); corrected differential recurrence in `hasDerivAt_bratuQuadIter` (`ClassicalEquations.lean`).

6. **Glycolysis equilibrium instability interval — Section 4.1 (`PICARD_N.tex`, line 553)**
   - **Preprint statement**: Line 553 describes the unstable parameter region for $0 < a < 1/8$ as $b_+ < b < b_+$.
   - **Mathematical note**: The condition $b_+ < b < b_+$ is empty for all $b \in \mathbb{R}$. From the trace formula Equation (51), $\tau > 0$ holds for $0 < a < 1/8$ and $b > 0$ precisely when $b_-(a) < b < b_+(a)$ (for instance, at $a = 0.04, b = 0.6$).
   - **Lean verification**: Counterexample in `errata_glycolysis_interval_counterexample` (`ErrataCounterexamples.lean`); exact equivalence in `glycolysisJacobian_equilibrium_trace_pos_iff` (`ChemicalModels.lean`).

7. **Brusselator equilibrium and Jacobian determinant — Section 4.2 (`PICARD_N.tex`, line 683)**
   - **Preprint statement**: Line 683 states that for $a, b > 0$ the Brusselator system Equation (56) has a fixed point at $(y^*, z^*) = (1, b - a - 1)$ and that the Jacobian determinant at the fixed point is $1$.
   - **Mathematical note**: Setting $y' = 1 - (1+b)y + a y^2 z = 0$ and $z' = b y - a y^2 z = 0$ gives $y^* = 1$ and $z^* = b / a$ (whereas $(1, b - a - 1)$ is not a fixed point and even has $z^* < 0$ when $b < a + 1$, e.g., $a = b = 1$). At the true fixed point $(1, b/a)$, the Jacobian determinant is $\det J(1, b/a) = a$, which equals $1$ only when $a = 1$ (e.g., $\det J(1, 3/2) = 2$ when $a = 2, b = 3$).
   - **Lean verification**: Counterexample in `errata_brusselator_equilibrium_det_counterexample` (`ErrataCounterexamples.lean`); exact fixed-point characterization and Jacobian determinant in `brusselatorRHS_eq_zero_iff` and `brusselatorJacobian_equilibrium_det` (`ChemicalModels.lean`).

## Source & Attribution

- **Title**: *An Extended Picard Method to solve non-linear systems of ODE with applications*
- **Author(s)**: Manuel Gadella, Luis P. Lara
- **Copyright**: Copyright © 2025 Manuel Gadella, Luis P. Lara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02856 (`arXiv:2503.02856v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all analytical definitions, convergence theorems, segmentary integration results, ODE reductions, integral recurrences, exact closed-form solutions, and stability/bifurcation analyses in `arXiv:2503.02856v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Extended Picard Method & Uniform Convergence (Section 2.1, Equations (1)–(20))**: Matrix exponential operator-norm bounds $\|B^n\| \le \|B\|^n$ and $\|e^{tA}\| \le e^{c\|A\|}$ on `EuclideanSpace ℝ (Fin N)`, Leibniz differentiation of Duhamel integrals $\mathbf{y}'_{k+1}(x) = A\mathbf{y}_{k+1}(x) + \mathbf{G}(x, \mathbf{y}_k(x))$, sharp inductive difference bounds with Lipschitz exponent $K^{k-1}$, uniform convergence of $\{\mathbf{y}_k\}$ and $\{\mathbf{y}'_k\}$ on $[a, b]$, satisfaction of the Duhamel integral equation and nonlinear ODE system, and Grönwall uniqueness.
- **Segmentary Integration (Section 2.2)**: Piecewise Extended Picard approximation across arbitrary monotone partitions $x_0 = a \le x_1 \le \dots \le x_m = b$, node matching, global continuity on $[x_0, x_m]$ for any iteration count $p$, initial-value perturbation stability, and uniform convergence to the exact solution as $p \to \infty$.
- **Classical Nonlinear Equations (Section 3, Equations (21)–(49))**:
  - *Mathieu equation*: Second-order to first-order system equivalence, harmonic oscillator matrix exponential, exact Duhamel recurrences for $y_k$ and $z_k$, $L^2$ error functional, and eigenvalue iteration for general $r > 0$.
  - *Quintic Duffing equation*: System reduction, Duhamel recurrences, and derivative identity $y'_{k+1} = z_{k+1}$.
  - *Bratu equation*: Exact Dirichlet boundary-value solution $w(x) = -2\ln(\cosh(\frac{1}{2}(x-\frac{1}{2})\theta)/\cosh(\theta/4))$ for $\theta = \sqrt{2\alpha}\cosh(\theta/4)$, critical parameter relation $4 = \sqrt{2\alpha_c}\sinh(\theta/4)$, and quadratic Taylor-approximated Extended Picard recurrences.
- **Chemical Reaction Models (Section 4, Equations (50)–(60))**:
  - *Glycolysis (Selkov model)*: Unique equilibrium $(b, b/(a+b^2))$ for $a > 0$, Fréchet Jacobian, determinant $a + b^2$, trace formula, Hopf bifurcation curves $b_\pm(a)$, exact instability window $b_-(a) < b < b_+(a)$ for $0 < a < 1/8$, unconditional stability for $a > 1/8$, and Extended vs. Standard Picard coordinate recurrences.
  - *Brusselator*: Unique equilibrium $(1, b/a)$ for $a > 0$, Fréchet Jacobian, determinant $a$, trace $b - a - 1$, stability threshold $b = 1 + a$, Extended Picard coordinate recurrences, and exact bidirectional reduction via $w = y + z$ to $w'' + a w = F(w, w')$.

**Scope boundary**: Floating-point decimal approximations and empirical benchmark comparisons against eighth-order Runge–Kutta, Taylor series, and variational iteration tables (Tables 1–13 and Figures 1–7) are numerical experiments rather than exact symbolic theorems and are outside the scope of this formalization.

## Module Map

- [`Papers/arxiv_2503_02856.lean`](Papers/arxiv_2503_02856/): Root umbrella importing all formalization modules.
- [`Papers/arxiv_2503_02856/Basic.lean`](Papers/arxiv_2503_02856/Basic.lean): Core Extended Picard definitions (`matCLM`, `matExp`, `extendedPicardStep`, `extendedPicardIter`), matrix exponential bounds, and iterate differentiability.
- [`Papers/arxiv_2503_02856/Convergence.lean`](Papers/arxiv_2503_02856/Convergence.lean): Inductive difference estimates, uniform convergence of iterates and derivatives, limiting ODE solution and uniqueness, and segmentary integration continuity and convergence.
- [`Papers/arxiv_2503_02856/ClassicalEquations.lean`](Papers/arxiv_2503_02856/ClassicalEquations.lean): Mathieu, quintic Duffing, and Bratu system reductions, Duhamel recurrences, exact Bratu solution, and critical parameter characterization.
- [`Papers/arxiv_2503_02856/ChemicalModels.lean`](Papers/arxiv_2503_02856/ChemicalModels.lean): Glycolysis and Brusselator equilibria, Jacobians, Hopf bifurcation/stability criteria, Picard recurrences, and second-order Brusselator reduction.
- [`Papers/arxiv_2503_02856/ErrataCounterexamples.lean`](Papers/arxiv_2503_02856/ErrataCounterexamples.lean): Compiling counterexamples for the compiled statement discrepancies documented in `## Formalization Notes`.

## Statement Discrepancies

Seven minor formula discrepancies in `arXiv:2503.02856v1` (sign and exponent shifts in Equations (9), (11), (13), (14), (17), (26)–(27), (32), and (45), an empty interval typo $b_+ < b < b_+$ in Section 4.1, and $(1, b - a - 1)$ / determinant $1$ for general $a \ne 1$ in Section 4.2) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.
