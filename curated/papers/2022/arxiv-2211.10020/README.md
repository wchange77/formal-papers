# Perception-Based Sampled-Data Optimization of Dynamical Systems (`arXiv:2211.10020v3`)

Lean 4 formalization of Liliaokeawawa Cothren, Gianluca Bianchin, Sarah Dean, and Emiliano
Dall'Anese, *Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`, `main-corrected-2.tex`).

All definitions, assumptions, intermediate lemmas, theorems, counterexamples, and non-vacuity
witnesses are formalized in `namespace Papers.arxiv_2211_10020` on canonical `Mathlib` and
`PaperLib` carriers and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This section documents eight minor, repairable mathematical discrepancies identified in the
compiled v3 source `main-corrected-2.tex` of Liliaokeawawa Cothren, Gianluca Bianchin, Sarah Dean,
and Emiliano Dall'Anese, *Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`), together with two modeling adjustments made in the formalization of
Theorems 1 and 2. Each source discrepancy is accompanied by a formal genuine-carrier counterexample
theorem under standard Lean axioms in `Papers/arxiv_2211_10020/ErrataWitnesses.lean` together with
the amended theorem used in the downstream analysis.

### 1. Homogeneous Exponent Shift `c_{M_1}^{k+1}` vs. `c_{M_1}^k` in Theorem 1 (`main-corrected-2.tex:567, 889`)

- **Compiled source statement**: In Theorem 1 (Eq. (11), `main-corrected-2.tex:566–574`) and at
  the end of Appendix A Part 2 (Eq. (30), `main-corrected-2.tex:884–900`), the homogeneous decay
  term for `\|z_k\|` at step `k` is printed with exponent `k + 1`:
  `\|z_k\| \le \frac{r_{M_1} m_2}{m_1} c_{M_1}^{k+1} \|z_0\| + \dots`, because Appendix A
  Eqs. (20)–(27) (`main-corrected-2.tex:822–867`) derive the bound for `\|\omega_{k+1}\|` and then
  substitute `\|\omega_k\|` in lines 883–889 without shifting the index from `k + 1` to `k`.
- **Note**: On the linear plant `f(x, u, w) = -x` with `h(u, w) = 0`, `V(\tilde x, u, w) = \|\tilde x\|^2`,
  `\nabla\phi(u) = u`, `\nabla\psi(x) = 0`, `\tau = \log 2`, `\eta = 1`, `M_1 = \mathrm{diag}(0, 1/2)`,
  `r_{M_1} = 1 \ge 1`, `c_{M_1} = 1/2`, `m_1 = m_2 = 1`, `x_k = (1/2)^k`, and `u_k = u_k^* = x_k^* = 0`,
  all of Assumptions 1–5, Eq. (10), `IsSampledClosedLoopSequence`, and
  `\|M_1^j\|_2 \le r_{M_1} c_{M_1}^j` hold, yet at `k = 0` the literal bound asserts `1 \le 1/2`,
  whereas the unshifted `c_{M_1}^k` bound gives `1 \le 1`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_thm1_literal_k_zero_counterexample`
  - Amended statement: `Papers.arxiv_2211_10020.thm1_sampled_transient_bound` (using `c_{M_1}^k`
    at step `k`).

### 2. Finite Geometric-Series Factor `c_{M_1} / (1 + c_{M_1})` vs. `1 / (1 - c_{M_1})` (`main-corrected-2.tex:575, 865, 892–898`)

- **Compiled source statement**: In Appendix A Part 2 (Eqs. (25)–(27),
  `main-corrected-2.tex:847–867`) and Theorem 1 (`main-corrected-2.tex:575`), the finite geometric
  sum `\sum_{s=0}^{k-1} c_{M_1}^{k-1-s} = \sum_{j=0}^{k-1} c_{M_1}^j` is upper-bounded by
  `\frac{c_{M_1}}{1 + c_{M_1}}`, defining `b := \frac{r_{M_1} c_{M_1}}{m_1 (1 + c_{M_1})}`.
- **Note**: For every `c_{M_1} \in [0, 1)` and `k \ge 1`,
  `\sum_{j=0}^{k-1} c_{M_1}^j \ge 1 > \frac{c_{M_1}}{1 + c_{M_1}}`. The standard geometric series
  upper bound for `c_{M_1} \in [0, 1)` is
  `\sum_{j=0}^{k-1} c_{M_1}^j = \frac{1 - c_{M_1}^k}{1 - c_{M_1}} \le \frac{1}{1 - c_{M_1}}`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_geometric_series_factor_counterexample`
  - Amended statement: `Papers.arxiv_2211_10020.part2_omega_norm_bound` and
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound` (using
    `b := \frac{r_{M_1}}{m_1 (1 - c_{M_1})}`).

### 3. Equilibrium Shift in Lyapunov Norm Comparability Eq. (28) (`main-corrected-2.tex:870–882`)

- **Compiled source statement**: Equation (28) (`main-corrected-2.tex:870–878`) writes
  `m_1 \|z_k\| \le \|\omega_k\| \le m_2 \|z_k\|` with `m_1 := \min\{1, \sqrt{d_1}\}` and
  `m_2 := \max\{1, \sqrt{d_2}\}` (Eq. (29), `main-corrected-2.tex:880–882`), where
  `\omega_k = [\|u_k - u_k^*\|, W_k]^\top` and `z_k = [x_k - x_k^*, u_k - u_k^*]^\top`.
- **Note**: By Assumption 3 (`main-corrected-2.tex:286–288, 709`),
  `W_k = \sqrt{V(x_k - h(u_k, w_k), u_k, w_k)}` satisfies
  `\sqrt{d_1} \|x_k - h(u_k, w_k)\| \le W_k \le \sqrt{d_2} \|x_k - h(u_k, w_k)\|` relative to the
  instantaneous equilibrium `h(u_k, w_k)` at the applied input `u_k`, whereas
  `z_k = (x_k - x_k^*, u_k - u_k^*)` is measured relative to the optimal equilibrium
  `x_k^* = h(u_k^*, w_k)`. On the linear plant `f(x, u, w) = -(x - u)` with `h(u, w) = u`,
  `V(\tilde x, u, w) = \|\tilde x\|^2` (`d_1 = d_2 = 1`, `m_1 = 1`), `x_k = u_k = 1`, `w_k = 0`,
  and `u_k^* = x_k^* = 0`, one has `W_k = 0` and `m_1 \|z_k\| = \sqrt{2} > 1 = \|\omega_k\|`.
  Using the Lipschitz bound `\|h(u_k, w_k) - h(u_k^*, w_k)\| \le \ell_{h_u} \|u_k - u_k^*\|` from
  Assumption 1 yields the shifted comparability constants `m_1 / (1 + \ell_{h_u})` and
  `m_2 (1 + \ell_{h_u})`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_m1m2Bounds_unshifted_counterexample`
  - Unshifted bound relative to `h(u_k, w_k)`:
    `Papers.arxiv_2211_10020.m1_m2_equilibrium_norm_bounds`
  - Amended bound for `z_k = (x_k - x_k^*, u_k - u_k^*)`:
    `Papers.arxiv_2211_10020.m1_m2_shifted_tracking_norm_bounds` and
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound`.

### 4. Off-Diagonal Small-Gain Condition for Schur Stability of `M_1` (`main-corrected-2.tex:827–831`)

- **Compiled source statement**: In Appendix A Part 2 (`main-corrected-2.tex:827–831`), the text
  states that `M_1` is Schur whenever `\tau > \frac{1}{d_3} \log(d_2 / d_1)` (Eq. (22)) and
  `\eta \in (0, 2\mu/\ell^2)`.
- **Note**: Those two conditions ensure that the factors `c_w < 1` and `c_P \in [0, 1)` are
  individually contractive (`Papers.arxiv_2211_10020.lyapunovDecayFactor_lt_one_iff` and
  `Papers.arxiv_2211_10020.projGradContractionFactor_mem_Ico`), but the `(1, 1)` entry
  `c_w (1 + c_w \eta \ell_x \ell_{h_u}^2)` and off-diagonal product of `M_1` depend on the coupling
  quantity `c_w^2 \eta \ell_x \ell_{h_u}^2`; on the linear plant `f(x, u, w) = -(x - u)` with
  `h(u, w) = u` (`\ell_{h_u} = 1, \ell_{h_w} = 0`), `V(\tilde x, u, w) = \|\tilde x\|^2`
  (`d_1 = d_2 = 1, d_3 = 2`), `\nabla\phi = 0`, `\nabla\psi(x) = x`
  (`\ell_u = 0, \ell_x = 1, \mu = \ell = 1`), `\tau = \log(10 / 9) > 0` (`c_w = 9 / 10`), and
  `\eta = 1` (`c_P = 0`), all of Assumptions 1–5, `d_1 \le d_2`, `\tau > 0`, and Eq. (10) hold
  while `1 + \det(M_1) = 19 / 100 < 171 / 100 = \mathrm{tr}(M_1)`.
  The exact Jury condition `\mathrm{tr}(M_1) < 1 + \det(M_1)` holds if and only if
  `2 c_w^2 \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)`, and Theorem 1 explicitly hypothesizes
  constants `r_{M_1} > 0` and `c_{M_1} \in [0, 1)` satisfying `\|M_1^k\| \le r_{M_1} c_{M_1}^k`
  (`main-corrected-2.tex:575`). (Note also the minor typographic substitution `\ell_{h_x}` for
  `\ell_{h_u}` in row 2 of `M_1` in Eq. (7) at `main-corrected-2.tex:534` and the omitted factor of
  `\ell_{h_u}` in the `\|e_{x,k+1}\|` term in Eq. (18a) at `main-corrected-2.tex:792`, which is
  restored in `M_2` at Eq. (8), line 542.)
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_M1_schur_large_coupling_counterexample`
  - Exact Jury criteria: `Papers.arxiv_2211_10020.trace_lt_one_add_det_stabilityMatrixM1_iff`
    and `Papers.arxiv_2211_10020.trace_lt_one_add_det_repairedStabilityMatrixM1_iff`.

### 5. Post-Update Control-Jump Factor in Appendix A Part 1.a (`main-corrected-2.tex:709–713`)

- **Compiled source statement**: In Appendix A Part 1.a (`main-corrected-2.tex:709–713`), the
  post-update Lyapunov square-root
  `W_{k+1} := \sqrt{V(x_{k+1} - h(u_{k+1}, w_{k+1}), u_{k+1}, w_{k+1})}` is bounded using
  `W_{k+1} \le c_w W_k + c_w \ell_{h_u} \sqrt{d_1} \|u_{k+1} - u_k\| + \sqrt{\tau}\sigma_w'(\bar w)`,
  which multiplies the control-jump term `\|u_{k+1} - u_k\|` by the decay factor `c_w` and
  `\sqrt{d_1}` rather than `\sqrt{d_2}`.
- **Note**: On `[k\tau, (k+1)\tau]` the plant evolves under the held input `u_k`, so the
  exponential decay factor `e^{-d_3 \tau / 2}` contracts the pre-update state deviation
  `\|x_{k+1} - h(u_k, w_{k+1})\|` relative to `u_k`, whereas the instantaneous input switch
  `u_k \mapsto u_{k+1}` at `t = (k+1)\tau` shifts the equilibrium by
  `\|h(u_{k+1}, w_{k+1}) - h(u_k, w_{k+1})\| \le \ell_{h_u} \|u_{k+1} - u_k\|` without undergoing
  exponential decay over `[k\tau, (k+1)\tau]`. On the scalar linear plant `f(x, u, w) = -(x - u)`
  with `h(u, w) = u` (`\ell_{h_u} = 1`), `V(\tilde x, u, w) = \|\tilde x\|^2`
  (`d_1 = d_2 = 1`, `d_3 = 2`), `\tau = \log 2` (`c_w = 1/2`), `w \equiv 0`, `x_0 = u_0 = 0`,
  `x_1 = 0`, and `u_1 = 1`, all of Assumptions 1 and 3 and `IsIntervalPlantFlow` hold, yet
  `W_1 = 1 > 1/2 = c_w W_0 + c_w \ell_{h_u} \sqrt{d_1} \|u_1 - u_0\|`. Applying the upper
  quadratic bound of Assumption 3 (`W_{k+1} \le \sqrt{d_2} \|x_{k+1} - h(u_{k+1}, w_{k+1})\|`)
  together with the triangle inequality at `h(u_k, w_{k+1})` and the pre-update decay bound yields
  the sharp inequality
  `W_{k+1} \le c_w W_k + \sqrt{d_2}\ell_{h_u}\|u_{k+1} - u_k\| + \sqrt{d_2 / d_1}\sqrt{\tau}\sqrt{\sigma_w(\bar w)}`,
  producing the repaired post-update matrices `\widetilde M_1, \widetilde M_2, \widetilde M_3`
  with exact Jury small-gain condition `2 c_w \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_part1a_postUpdate_counterexample`
  - Pre-update & repaired post-update bounds:
    `Papers.arxiv_2211_10020.part1a_preUpdate_lyapunov_decay_le`,
    `Papers.arxiv_2211_10020.part1a_postUpdate_lyapunov_decay_le`,
    `Papers.arxiv_2211_10020.part1d_postUpdate_summary_bounds`
  - Repaired system matrices and end-to-end theorems:
    `Papers.arxiv_2211_10020.repairedStabilityMatrixM1`,
    `Papers.arxiv_2211_10020.repairedStabilityMatrixM2`,
    `Papers.arxiv_2211_10020.repairedStabilityVectorM3`,
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound`, and
    `Papers.arxiv_2211_10020.thm2_continuous_perception_transient_bound`.

### 6. Composite Gradient Lipschitz Constant for Nonlinear `h_u` (`main-corrected-2.tex:408`)

- **Compiled source statement**: Immediately following Assumption 5 (`main-corrected-2.tex:408`),
  the paper notes that Assumptions 1 and 5 imply that the composite gradient
  `u \mapsto \nabla\phi(u, t) + \partial_u h(u, w)^\top \nabla\psi(h(u, w), t)` is `\ell`-Lipschitz
  with `\ell := \ell_u + \ell_{h_u}^2 \ell_x`.
- **Note**: The formula `\ell_u + \ell_{h_u}^2 \ell_x` holds when the Jacobian
  `H(u) = \partial_u h(u, w)` is constant (i.e., affine `h_u`), or when the Lipschitz constant of
  the composite gradient is assumed directly. For nonlinear `h_u`, variation of `H(u)` contributes
  an additional curvature term `\|H(u_1) - H(u_2)\| \|\nabla\psi(h(u_2, w))\|`. On the nonlinear
  plant `f(x, u, w) = -(x - \sin u)` with `h(u, w) = \sin u` (`\ell_{h_u} = 1, \ell_{h_w} = 0`),
  exact Jacobian `H(u) = \cos u \cdot \mathrm{id}`, `\nabla\phi(t, u) = 10 u` (`\ell_u = 10`), and
  `\nabla\psi(t, x) = -2` (`\ell_x = 0`), Assumptions 1 and 5 hold with `\mu = 8` and
  `\ell = 10 + 1^2 \cdot 0 = 10`, yet at `u_1 = \pi, u_2 = 0` the composite gradient changes by
  `10\pi + 4 > 10\pi = \ell |u_1 - u_2|`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_compositeGrad_lipschitz_nonlinear_counterexample`
  - Amended statements: `Papers.arxiv_2211_10020.norm_trueCompositeGrad_sub_le` (under constant
    Jacobian `hH_const`) and explicit composite-Lipschitz hypothesis `hlip` in
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound` and
    `Papers.arxiv_2211_10020.thm2_continuous_perception_transient_bound`.

### 7. Omitted Square Root on `\sigma_w(\bar w)` in Section 2 and Theorem 1 (`main-corrected-2.tex:300, 567, 711, 814, 899`)

- **Compiled source statement**: In Section 2 (`main-corrected-2.tex:300`), Theorem 1 (Eq. (11),
  `main-corrected-2.tex:567`), and Appendix A (`main-corrected-2.tex:899`), the disturbance term is
  printed as `\gamma \sigma_w(\sup \|\dot w\|)` and `b \|M_3\| \sigma_w(\sup \|\dot w\|)`, omitting
  the square root from `\sigma_w'(\cdot) := \sqrt{\sigma_w(\cdot)}` (which is introduced in
  Appendix A at line 711 and retained through line 814).
- **Note**: Because Assumption 3 bounds the quadratic Lyapunov function
  `d_1 \|\tilde x\|^2 \le V \le d_2 \|\tilde x\|^2` with `\dot V \le -d_3 V + \sigma_w(\|\dot w\|)`,
  taking square roots yields a disturbance gain proportional to `\sqrt{\sigma_w(\bar w)}`, not
  `\sigma_w(\bar w)`. On the disturbed linear plant `f(x, u, w) = -(x - w)` with `h(u, w) = w`,
  `V(\tilde x, u, w) = \|\tilde x\|^2` (`d_1 = d_2 = d_3 = 1`), and quadratic `\sigma_w(r) = r^2`
  (`ODE.IsClassK \sigma_w`), Assumptions 1 and 3 hold, yet for every choice of constants
  `k, a, \gamma > 0`, choosing a sufficiently small constant disturbance rate `\dot w \equiv \varepsilon > 0`
  gives `\|x(1) - h(0, w(1))\| = \varepsilon(1 - e^{-1}) > \gamma \varepsilon^2 = \gamma \sigma_w(\varepsilon)`
  from equilibrium initial condition `x(0) = h(0, w(0))`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_sigma_w_sqrt_dropped_counterexample`
  - Amended statements: `Papers.arxiv_2211_10020.constant_input_iss_bound` and
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound` (using `\sqrt{\sigma_w(\bar w)}`,
    which is itself a class-`\mathcal{K}` function via `Papers.arxiv_2211_10020.isClassK_sqrt_comp`).

### 8. Printed Disturbance Sensitivity Vector `M_3` (`main-corrected-2.tex:544–547` vs. `790, 797`)

- **Compiled source statement**: In Section 4 (Eq. (9), `main-corrected-2.tex:544–547`), the
  disturbance sensitivity vector is printed as
  `M_3 = [c_w \eta \ell_x \ell_{h_u}^2 (\sqrt{\tau} + 1), \frac{\eta \ell_x \ell_{h_u}}{\sqrt{d_1}} \sqrt{\tau}]^\top`
  (`Papers.arxiv_2211_10020.stabilityVectorM3Paper`), whereas the Appendix A derivation
  (Eq. (18), `main-corrected-2.tex:790, 797`) for `\omega_k = [\|u_k - u_k^*\|, W_k]^\top` places
  `\frac{\eta \ell_x \ell_{h_u}}{\sqrt{d_1}} \sqrt{\tau}` in entry `0` and
  `\sqrt{\tau}(1 + c_w \eta \ell_x \ell_{h_u}^2)` (repaired to
  `\sqrt{d_2/d_1}\sqrt{\tau}(1 + \eta \ell_x \ell_{h_u}^2)` per Section 5 above) in entry `1`.
- **Note**: In the printed formula `stabilityVectorM3Paper`, both entries are multiplied by
  `\ell_x \ell_{h_u}`, so `M_3 = 0` identically whenever `\ell_x = 0` or `\ell_{h_u} = 0`. On the
  disturbed linear plant `f(x, u, w) = -(x - w)` with `h(u, w) = w` (`\ell_{h_u} = 0, \ell_{h_w} = 1`),
  `V(\tilde x, u, w) = \|\tilde x\|^2`, `\nabla\phi(u) = u`, `\nabla\psi(x) = 0` (`\ell_x = 0`),
  `w(s) = \min(\max(s, 0), 1)`, `\tau = 1`, `\eta = 1`, `x_0 = 0`, `x_1 = e^{-1}`, and
  `u_0 = u_1 = u_0^* = u_1^* = 0`, all of Assumptions 1–5, Eq. (10), and `IsIntervalPlantFlow` hold
  with `\|z_0\| = 0`, `\Delta u^* = 0`, and `M_3^{\mathrm{paper}} = 0`, yet `\|z_1\| = 1 - e^{-1} > 0`,
  giving a counterexample to Theorem 1 with printed `M_3` for every `b \in \mathbb{R}`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_M3_paper_vanishes_counterexample`
  - Repaired vector and theorems: `Papers.arxiv_2211_10020.repairedStabilityVectorM3`,
    `Papers.arxiv_2211_10020.part2_matrix_recurrence`, and
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound`.

### 9. A-Priori Trajectory Containment vs. Local-Ball Positive Invariance in Theorems 1 and 2

- **Compiled source statement**: Theorem 1 (`main-corrected-2.tex:575`) and Theorem 2
  (`main-corrected-2.tex:598`) state their transient bounds for initial conditions `u(0) ∈ U_c` and
  `x(0) ∈ X_{eq} + B_n(r_I)` for a sufficiently small `0 < r_I < r_0` (and in Theorem 2, assuming
  `\Delta_u^* \le r_u`, `\sup_{0 \le s \le t} \|\dot w(s)\| \le r_w`, and
  `\sup_{\zeta \in \mathcal{Q}} \|\hat p(\zeta) - p(\zeta)\| + \bar\varepsilon \le r_p` for some
  finite `r_w, r_u, r_p > 0`), from which positive invariance of `\mathcal{X}` and membership of
  sampled observations `q(x_k) \in \mathcal{Q}` are intended to follow.
- **Formalization adjustment**: In `thm1_sampled_transient_bound_of_schur`,
  `thm1_sampled_transient_bound`, and `thm2_continuous_perception_transient_bound`, trajectory
  containment `x(t) \in X` is built into `IsSampledClosedLoopSequence` /
  `IsPerceptionClosedLoopTrajectory`, and membership of the sampled perception observations and
  estimates (`hQ_mem : ∀ j ≤ k, q (x_seq j) ∈ Q ∧ p_hat (q (x_seq j)) ∈ X`, and analogously for
  `⌊t / τ⌋₊` in Theorem 2) is taken as an explicit hypothesis rather than deriving positive
  invariance from `r_I, r_w, r_u, r_p`.

### 10. Abstract Gradient and Jacobian Maps (`grad_ϕ`, `grad_ψ`, `H`)

- **Compiled source statement**: In Section 2.2 (`main-corrected-2.tex:342–408`) and Section 3
  (`main-corrected-2.tex:429–438`), the steady-state optimization problem (Eqs. (2)–(3)) is
  formulated in terms of scalar costs `\phi` and `\psi`, and Assumption 5 and the controller
  (Eq. (4)) use their gradients `\nabla\phi`, `\nabla\psi` and the steady-state Jacobian
  `H(u) = \partial_u h_u(u)`.
- **Formalization adjustment**: `IsConstrainedSteadyStateOptimum` and
  `IsReducedSteadyStateOptimum` in `Controller.lean` use scalar objective functions `ϕ` and `ψ`,
  whereas `IsStronglyMonotoneCostPair`, `approxCompositeGrad`, `trueCompositeGrad`, and Theorems 1–2
  parameterize the gradients and Jacobian as abstract maps `grad_ϕ : ℝ → E_u → E_u`,
  `grad_ψ : ℝ → E_x → E_x`, and `H : E_u → (E_u →L[ℝ] E_x)` rather than linking them via
  `HasFDerivAt` / `gradient` to `ϕ`, `ψ`, and `h_u`.

## Source & Attribution

- **Title**: *Perception-Based Sampled-Data Optimization of Dynamical Systems*
- **Author(s)**: Liliaokeawawa Cothren, Gianluca Bianchin, Sarah Dean, Emiliano Dall'Anese
- **Copyright**: Copyright © 2022 Liliaokeawawa Cothren, Gianluca Bianchin, Sarah Dean, Emiliano Dall'Anese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10020 (`arXiv:2211.10020v3`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2211_10020/Defs.lean`: Section 2 (lines 244–333) — plant model Eq. (1),
  Assumption 1 (`IsSteadyStateEquilibriumMap`), Assumption 2 (`IsCompactDisturbanceSignal`),
  compactness of the steady-state equilibrium manifold `\mathcal{X}_{eq}`, Jacobian operator-norm
  bound `\|\nabla_u h(u, \bar w)\| \le \ell_{h_u}`, thickened neighborhoods `\mathcal{X}_r` and
  `\mathcal{X}_{\mathrm{tr}}`, Assumption 3 (`IsPlantLyapunovFunction`), constant-input exponential
  input-to-state stability (`constant_input_iss_bound`), and Assumption 4
  (`IsPerceptionObservationPair`).
- `Papers/arxiv_2211_10020/Controller.lean`: Subsection 2.2 (lines 337–411) and Section 3 (lines
  413–510) — equivalence of the constrained steady-state optimization problem Eq. (2) and reduced
  problem Eq. (3), Assumption 5 (`IsStronglyMonotoneCostPair`), composite Lipschitz constant
  `\ell = \ell_u + \ell_{h_u}^2 \ell_x`, existence and uniqueness of the variational optimizer
  (`existsUnique_variationalOptimizer`), metric-projection fixed-point characterization, ideal
  controller Eq. (4), Assumption 6 (`IsTrainingSetInDomain`), compactness of
  `\mathcal{X}_{\mathrm{tr}}` and `\mathcal{Q}`, zero-order hold control (`zohControl`), and
  Algorithm 1 / Eq. (5) (`IsPerceptionClosedLoopTrajectory`).
- `Papers/arxiv_2211_10020/SampledStability.lean`: Section 4 (lines 513–577) and Appendix A
  Parts 1.a–1.d (lines 689–803) — sampled closed-loop system Eq. (6), sampled tracking error `z_k`,
  contraction factors `c_w` and `c_P`, system matrices `M_1, M_2, M_3` (Eqs. (7)–(9)) and repaired
  post-update matrices `\widetilde M_1, \widetilde M_2, \widetilde M_3`, step-size,
  sampling-period, and exact Jury Schur conditions (Eq. (10)), and intermediate Lyapunov and
  projected-gradient contraction inequalities (`part1a_preUpdate_lyapunov_decay_le`,
  `part1a_postUpdate_lyapunov_decay_le`, `part1b_state_deviation_le`,
  `projectedGradStep_state_sensitivity`, `projectedGradStep_contraction`,
  `part1c_control_tracking_bound`, `part1b_control_increment_bound`,
  `part1d_postUpdate_summary_bounds`).
- `Papers/arxiv_2211_10020/SampledTransient.lean`: Appendix A Part 2 (lines 807–908) and
  Theorem 1 (Eq. (11), lines 553–577) — vector recurrence (`part2_matrix_recurrence`,
  `vec2Le_iterated_matrix_recurrence`, `part2_omega_norm_bound`), elementary Perron–Frobenius
  Schur power-decay theorem (`exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det`), Lyapunov norm
  comparability (`m1_m2_equilibrium_norm_bounds`, `m1_m2_shifted_tracking_norm_bounds`), perception
  error decomposition (`perception_state_error_bound`), and Theorem 1
  (`thm1_sampled_transient_bound_of_schur`, `thm1_sampled_transient_bound`).
- `Papers/arxiv_2211_10020/ContinuousTracking.lean`: Section 4 Theorem 2 (Eq. (12), lines 590–624)
  and Section 5 (lines 626–676) — continuous-time tracking error `z(t)`, inter-sample trajectory
  bounds (`intersample_tracking_error_bound`, `intersample_plant_tracking_bound`), Theorem 2
  (`thm2_continuous_perception_transient_bound`), special cases (i)–(ii)
  (`thm2_subcase_exact_state_observation`, `thm2_subcase_time_invariant_exact_observation`),
  Remarks 3 & 4 (`thm2_remark_nn_uniform_approx_customization`), Section 5 autonomous driving
  unicycle kinematics, polar error coordinates and stabilizing feedback law Eq. (13), obstacle-free
  polyhedral workspace `\mathcal{F}_k(x_k)`, waypoint-tracking log-barrier cost `\psi_k(x)` and
  strong monotonicity of its gradient, and concrete intended-domain joint non-vacuity
  (`autonomous_driving_joint_nonvacuity`).
- `Papers/arxiv_2211_10020/ErrataWitnesses.lean`: genuine-carrier counterexamples under standard
  Lean axioms for the eight minor, repairable mathematical discrepancies documented in `## Formalization Notes`.
- `Papers/arxiv_2211_10020.lean`: Root umbrella module re-exporting all leaf modules.

## Fidelity Table

| Paper Item | Source Location (`main-corrected-2.tex`) | Lean Declaration (`Papers.arxiv_2211_10020.*`) | Module | Kind | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Plant dynamics Eq. (1) | Lines 255–259 | `IsPlantVectorFieldLipschitzOn`, `IsPlantSolution` | `Defs.lean` | `def` | Proved | Canonical normed vector spaces |
| Assumption 1 | Lines 263–266 | `IsSteadyStateEquilibriumMap`, `IsSteadyStateEquilibriumMap.norm_sub_left_le`, `IsSteadyStateEquilibriumMap.norm_sub_right_le` | `Defs.lean` | `def` / `theorem` | Proved | Unique `C^1` steady-state map `h(u, w) = h_u(u) + h_w(w)` |
| Assumption 2 | Lines 270–273 | `IsCompactDisturbanceSignal` | `Defs.lean` | `def` | Proved | Compact `\mathcal{W}_c \subseteq \mathcal{W}` |
| Equilibrium set `\mathcal{X}_{eq}` & Jacobian bound | Lines 276–280 | `equilibriumSet`, `isCompact_equilibriumSet`, `norm_fderiv_steadyState_le`, `thickenedEquilibriumSet`, `closedThickenedEquilibriumSet` | `Defs.lean` | `def` / `theorem` | Proved | Compactness and `\|\nabla_u h\| \le \ell_{h_u}` |
| Assumption 3 & constant-input ISS | Lines 283–302 | `IsPlantLyapunovFunction`, `lyapunov_diff_ineq_interval_bound`, `lyapunov_exp_decay_bound`, `constant_input_iss_bound` | `Defs.lean` | `def` / `theorem` | Proved | `C^1` Lyapunov differential inequality and `ODE.IsClassK`; repairs omitted `\sqrt{\sigma_w}` (Note 7) |
| Assumption 4 | Lines 323–326 | `IsPerceptionObservationPair`, `perceptionNoise`, `perception_comp_generative_eq` | `Defs.lean` | `def` / `theorem` | Proved | Compactness preservation and `\|p(q(x)) - x\| \le \bar\varepsilon` |
| Steady-state optimization equivalence (Eq. (2) vs. Eq. (3)) | Lines 342–357 | `IsConstrainedSteadyStateOptimum`, `IsReducedSteadyStateOptimum`, `isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum` | `Controller.lean` | `def` / `theorem` | Proved | Exact equivalence |
| Assumption 5 & unique optimizer | Lines 391–408 | `IsStronglyMonotoneCostPair`, `compositeLipschitzConst`, `norm_approxCompositeGrad_sub_right_le`, `norm_trueCompositeGrad_sub_le`, `existsUnique_variationalOptimizer`, `isVariationalInequalitySol_iff_metricProj_eq` | `Controller.lean` | `def` / `theorem` | Proved | Uses `GameTheory.IsStronglyMonotoneOperatorOn` and `Optimization.metricProj`; documents constant-Jacobian requirement at line 408 (Note 6) and abstract `grad_ϕ, grad_ψ, H` (Note 10) |
| Ideal controller Eq. (4) | Lines 429–438 | `samplingTime`, `samplingTimeSet`, `sampledGradMap`, `projectedGradStep`, `IsIdealControllerSequence` | `Controller.lean` | `def` / `theorem` | Proved | Sampled projected-gradient recursion |
| Assumption 6 & compactness of `\mathcal{Q}` | Lines 448–454 | `IsTrainingSetInDomain`, `perceptionTrainingSet`, `isCompact_closedThickenedEquilibriumSet`, `isCompact_perceptionTrainingSet` | `Controller.lean` | `def` / `theorem` | Proved | Compactness of `\mathcal{X}_{\mathrm{tr}}` and `\mathcal{Q} = q(\mathcal{X}_{\mathrm{tr}})` |
| Algorithm 1, Eq. (5) | Lines 460–489 | `zohControl`, `zohControl_eq_of_mem_Ico`, `IsPerceptionClosedLoopTrajectory` | `Controller.lean` | `def` / `theorem` | Proved | Piecewise-smooth zero-order hold perception-in-the-loop system |
| Sampled system Eq. (6) & matrices `M_1, M_2, M_3` (Eqs. (7)–(9)) | Lines 517–548 | `IsIntervalPlantFlow`, `IsSampledClosedLoopSequence`, `IsPerceptionClosedLoopTrajectory.to_isSampledClosedLoopSequence`, `sampledTrackingError`, `lyapunovDecayFactor`, `projGradContractionFactor`, `stabilityMatrixM1`, `stabilityMatrixM2`, `stabilityVectorM3`, `stabilityVectorM3Paper`, `repairedStabilityMatrixM1`, `repairedStabilityMatrixM2`, `repairedStabilityVectorM3` | `SampledStability.lean` | `def` / `theorem` | Proved | Includes exact Jury Schur criteria and repaired `\widetilde M_1, \widetilde M_2, \widetilde M_3` (Notes 4, 5, 8) |
| Step-size & sampling conditions Eq. (10) | Lines 557–561, 827–831 | `SatisfiesThm1Conditions`, `lyapunovDecayFactor_lt_one_iff`, `projGradContractionFactor_mem_Ico`, `trace_lt_one_add_det_stabilityMatrixM1_iff`, `trace_lt_one_add_det_repairedStabilityMatrixM1_iff` | `SampledStability.lean` | `def` / `theorem` | Proved | `c_w < 1`, `c_P \in [0, 1)`, and Jury small-gain condition |
| Appendix A Parts 1.a–1.d (Eq. (14), Eq. (18)) | Lines 697–803 | `part1a_preUpdate_lyapunov_decay_le`, `part1a_postUpdate_lyapunov_decay_le`, `part1b_state_deviation_le`, `projectedGradStep_state_sensitivity`, `projectedGradStep_contraction`, `part1c_control_tracking_bound`, `part1b_control_increment_bound`, `part1d_postUpdate_summary_bounds` | `SampledStability.lean` | `theorem` | Proved | Full ODE-level step-by-step derivation (Note 5 repaired) |
| Appendix A Part 2 & Theorem 1 (Eq. (11)) | Lines 553–577, 807–908 | `part2_matrix_recurrence`, `vec2Le_iterated_matrix_recurrence`, `exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det`, `part2_omega_norm_bound`, `m1_m2_equilibrium_norm_bounds`, `m1_m2_shifted_tracking_norm_bounds`, `perception_state_error_bound`, `thm1_sampled_transient_bound_of_schur`, `thm1_sampled_transient_bound` | `SampledTransient.lean` | `theorem` | Proved | End-to-end from `IsSampledClosedLoopSequence`; repairs and adjustments documented in `## Formalization Notes` (Notes 1–10) |
| Theorem 2 (Eq. (12)), sub-cases & Remark 3 | Lines 590–624 | `continuousTrackingError`, `intersample_tracking_error_bound`, `intersample_plant_tracking_bound`, `thm2_continuous_perception_transient_bound`, `thm2_subcase_exact_state_observation`, `thm2_subcase_time_invariant_exact_observation`, `thm2_remark_nn_uniform_approx_customization` | `ContinuousTracking.lean` | `def` / `theorem` | Proved | End-to-end from `IsPerceptionClosedLoopTrajectory` using `ODE.IsClassKL` and `ODE.IsClassKInf` (Notes 1–10) |
| Section 5 Autonomous Driving & Joint Non-Vacuity (Eq. (13)) | Lines 626–676 | `unicycleVectorField`, `polarErrorVectorField`, `unicycleStabilizingForwardVel`, `unicycleStabilizingAngularVel`, `closedLoopPolarErrorField`, `polarErrorVectorField_stabilizing_eq`, `polarLyapunov_deriv_le_neg_two_kappa_cos_sq`, `freeWorkspace`, `convex_freeWorkspace`, `isClosed_freeWorkspace`, `waypointBarrierCost`, `waypointBarrierGrad`, `isStronglyMonotoneOperatorOn_waypointBarrierGrad`, `autonomous_driving_joint_nonvacuity` | `ContinuousTracking.lean` | `def` / `theorem` | Proved | Concrete 2D/3D vehicle kinematics, log-barrier cost, and joint non-vacuity including small-gain |
| Source discrepancy counterexamples | `main-corrected-2.tex` (see `## Formalization Notes`) | `erratum_thm1_literal_k_zero_counterexample`, `erratum_geometric_series_factor_counterexample`, `erratum_m1m2Bounds_unshifted_counterexample`, `erratum_M1_schur_large_coupling_counterexample`, `erratum_part1a_postUpdate_counterexample`, `erratum_compositeGrad_lipschitz_nonlinear_counterexample`, `erratum_sigma_w_sqrt_dropped_counterexample`, `erratum_M3_paper_vanishes_counterexample` | `ErrataWitnesses.lean` | `theorem` | Proved | Genuine-carrier counterexamples for Notes 1–8 under standard Lean axioms |
