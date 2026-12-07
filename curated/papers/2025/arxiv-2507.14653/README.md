# Formalization of *Neural Event-Triggered Control with Optimal Scheduling* (`arXiv:2507.14653v1`)

## Formalization Notes

The notes below record nine mathematical discrepancies and regularity clarifications encountered when formalizing the compiled LaTeX source `example_paper.tex` of Luan Yang, Jingdong Zhang, Qunxi Zhu, and Wei Lin, *Neural Event-Triggered Control with Optimal Scheduling* (`arXiv:2507.14653v1`, ICML 2025 / PMLR 267:71569–71592). Each item cites the exact compiled source location, describes the repaired or clarified Lean statement, and points to compiling counterexample theorems in `namespace Papers.arxiv_2507_14653` verified under standard Lean axioms.

---

### 1. Strict Lyapunov Dissipation Inequality at the Equilibrium and Forward Domain Invariance

- **Source location**: Section 2.1, Theorem 2.1 (`example_paper.tex`, lines 225–229).
- **Note**: Theorem 2.1 assumes a continuously differentiable function $V : \mathcal{D} \to \mathbb{R}$ on an open domain $\mathcal{D} \ni \mathbf{0}$ satisfying (i) $V(\mathbf{0}) = 0$, (ii) $V(\mathbf{x}) \ge c \|\mathbf{x}\|^p$ ($c, p > 0$), and (iii) the strict inequality $\mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V(\mathbf{x}) < -\delta V(\mathbf{x})$ ($\delta > 0$) on $\mathcal{D}$. Because (i) and (ii) force $\mathbf{0}$ to be a local minimum of $V$ on the open set $\mathcal{D}$, we necessarily have $\nabla V(\mathbf{0}) = \mathbf{0}$, so both $\mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V(\mathbf{0}) = 0$ and $-\delta V(\mathbf{0}) = 0$ vanish and the strict inequality `<` cannot hold at $\mathbf{x} = \mathbf{0}$. In addition, on a proper open set $\mathcal{D} \subsetneq \mathbb{R}^d$, the exponential decay conclusion requires the trajectory to remain inside $\mathcal{D}$ for all $t \ge t_0$.
- **Counterexamples**:
  - `not_strict_lyapunov_lt_at_origin` ([`Basic.lean`](Papers/arxiv_2507_14653/Basic.lean)): proves in general that no function differentiable at $\mathbf{0}$ on an open set $\mathcal{D} \ni \mathbf{0}$ can satisfy (i), (ii), and strict `<` at $\mathbf{0}$.
  - `erratum1_counterexample_fin1` ([`Basic.lean`](Papers/arxiv_2507_14653/Basic.lean)): instantiates the unstable plant $f(x, u) = x + u$ with stabilizing controller $u(x) = -2 x$, $V(x) = \|x\|^2$, $c = 1$, $p = 2$, $\delta = 2$, showing that all standing assumptions hold while $\mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V(0) = 0 = -\delta V(0)$ violates strict `<` at $0$.
- **Amended formalization**: `exp_decay_of_lyapunov_le`, `tendsto_zero_of_lyapunov_le`, `limsup_log_norm_div_le_of_lyapunov_le`, and `limsup_log_norm_div_le_of_locallyLipschitz` ([`Basic.lean`](Papers/arxiv_2507_14653/Basic.lean)) state condition (iii) with the non-strict inequality $\mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V(\mathbf{x}) \le -\delta V(\mathbf{x})$ and include forward invariance $x(t) \in \mathcal{D}$ for $t \ge t_0$.

---

### 2. Sign in the Stability Projection Numerator

- **Source location**: Section 4, Theorem 4.1 (`example_paper.tex`, lines 394–397) and Appendix A.1.4, Theorem A.3 (lines 758–761).
- **Note**: For the stabilizing controller set $\mathcal{U}(V) = \{\mathbf{u} : \mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V + V \le 0\}$, the displayed theorem statement writes
  $$\pi(\mathbf{u}, \mathcal{U}(V)) \triangleq \mathbf{u} - \frac{\max(0, \mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V - V)}{\|\nabla V\|^2} \cdot \nabla V.$$
  With `- V` in the numerator, the projected controller can fail to lie in $\mathcal{U}(V)$: the Appendix proof itself switches to `+ V` on line 781 (`\max(0, \mathcal{L}_{\mathbf{u}} V + V)`) to verify $\mathcal{L}_{\mathbf{f}_{\pi(\mathbf{u})}} V \le -V$.
- **Counterexample**: `erratum2_counterexample_fin2` ([`OptimalScheduling.lean`](Papers/arxiv_2507_14653/OptimalScheduling.lean)) exhibits the unstable affine-actuator system on `EuclideanSpace ℝ (Fin 2)` with $f_0(x) = x$, $u(x) = 0$, and $V(x) = \frac{1}{2}\|x\|^2$, where the displayed `- V` formula produces `rawProj x = -(1/2) • x` satisfying $\mathcal{L}_{\mathbf{f}_{\mathrm{rawProj}}} V(e_1) + V(e_1) = 1 > 0$, so `rawProj ∉ stabilizingControllers f₀ V univ`.
- **Amended formalization**: `stabProj` ([`Projection.lean`](Papers/arxiv_2507_14653/Projection.lean)) uses $\max(0, \mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V + V)$, and `stabProj_mem_stabilizingControllers` / `norm_sub_stabProj_le` prove that it is the exact Euclidean nearest-point projection onto $\mathcal{U}(V)$.

---

### 3. Boundedness of $\mathcal{D}$ Is Not Necessary for Lipschitz Continuity of $\pi(\mathbf{u}, \mathcal{U}(V))$

- **Source location**: Section 4, Theorem 4.1 (`example_paper.tex`, line 399) and Appendix A.1.4, Theorem A.3 (lines 763 and 787–802).
- **Note**: Theorem 4.1 asserts that the projected controller $\pi(\mathbf{u}, \mathcal{U}(V))$ is Lipschitz continuous on $\mathcal{D}$ *if and only if* $\mathcal{D}$ is bounded. The necessity direction ("Lipschitz on $\mathcal{D} \implies \mathcal{D}$ bounded") does not hold in general: the Appendix argument equates boundedness of $\max(0, \mathcal{L}_{\mathbf{u}} V + V) / \|\nabla V\|$ with Lipschitz continuity of the projection, whereas a linearly growing function can be globally Lipschitz while being unbounded on an unbounded domain.
- **Counterexample**: `erratum3_counterexample_fin2` ([`OptimalScheduling.lean`](Papers/arxiv_2507_14653/OptimalScheduling.lean)) constructs the unstable affine-actuator plant $f_0(x) = x$, $u(x) = 0$, and $V(x) = \frac{1}{2}\|x\|^2$ on the unbounded domain $\mathcal{D} = \mathbb{R}^2$, where `stabProj f₀ V u x = -(3/2) • x` is globally $(3/2)$-Lipschitz on `Set.univ`.
- **Amended formalization**: `lipschitzOnWith_stabProj` ([`Projection.lean`](Papers/arxiv_2507_14653/Projection.lean)) proves that whenever $\mathcal{D} \ni \mathbf{0}$ is convex, $f_0$, $u$, and $\nabla V$ are Lipschitz on $\mathcal{D}$ and vanish at $\mathbf{0}$, and $V$ satisfies linear gradient coercivity $c_1 \|\mathbf{x}\| \le \|\nabla V(\mathbf{x})\|$, the projected controller `stabProj f₀ V u` is globally Lipschitz on $\mathcal{D}$ with explicit constant `stabProjLipBound`, without requiring $\mathcal{D}$ to be bounded.

---

### 4. Boundedness of $\mathcal{D}$ Is Not Sufficient for Lipschitz Continuity of $\pi(\mathbf{u}, \mathcal{U}(V))$

- **Source location**: Section 4, Theorem 4.1 (`example_paper.tex`, line 399) and Appendix A.1.4, Theorem A.3 (lines 763 and 787–802).
- **Note**: The sufficiency direction ("$\mathcal{D}$ bounded $\implies \pi(\mathbf{u}, \mathcal{U}(V))$ Lipschitz on $\mathcal{D}$") also fails without a non-degeneracy hypothesis controlling $\|\nabla V(\mathbf{x})\|$ near $\mathbf{0}$. The Appendix argument assumes $\nabla V / \|\nabla V\|$ is automatically Lipschitz and treats boundedness of $\max(0, \mathcal{L}_{\mathbf{u}} V + V) / \|\nabla V\|$ as equivalent to Lipschitz continuity, overlooking the singularity of $\nabla V / \|\nabla V\|^2$ when $\|\nabla V(\mathbf{x})\|$ vanishes faster than $\|\mathbf{x}\|$ along some direction.
- **Counterexample**: `erratum4_counterexample_fin2` ([`OptimalScheduling.lean`](Papers/arxiv_2507_14653/OptimalScheduling.lean)) exhibits on the bounded open convex unit ball $\mathcal{D} = B(0, 1) \subset \mathbb{R}^2$ the linear plant $f_0(x_1, x_2) = (x_2, 0)$, $u = 0$, and smooth positive-definite Lyapunov function $V(x_1, x_2) = \frac{1}{2} x_1^2 + \frac{1}{4} x_2^4$ (satisfying $f_0(0) = 0$, $u(0) = 0$, $V(0) = 0$, $\frac{1}{8}\|z\|^4 \le V(z)$ on $\mathcal{D}$, and $\nabla V(z) \neq 0$ on $\mathcal{D} \setminus \{0\}$). Comparing the points $x_t = (t^2, t)$ and $y_t = (0, t)$ at distance $t^2$ yields a first-coordinate jump of size at least $t/2$ in `stabProj f₀ V u`, proving `∀ L : ℝ≥0, ¬ LipschitzOnWith L (stabProj f₀ V u) D`.
- **Amended formalization**: `lipschitzOnWith_stabProj` ([`Projection.lean`](Papers/arxiv_2507_14653/Projection.lean)) replaces boundedness of $\mathcal{D}$ with convexity of $\mathcal{D} \ni \mathbf{0}$, Lipschitz continuity of $f_0$, $u$, and $\nabla V$ (vanishing at $\mathbf{0}$), and linear gradient coercivity $c_1 \|\mathbf{x}\| \le \|\nabla V(\mathbf{x})\|$.

---

### 5. Minimizing $l_{\mathbf{u}}$ Maximizes the Dwell-Time Lower Bound, Not Necessarily the Exact Maximal Minimal Inter-Event Time

- **Source location**: Section 4, Theorem 4.2, Eqs. (13)–(14) (`example_paper.tex`, lines 409–417).
- **Note**: Theorem 4.2 states that the optimal controller maximizing the minimal inter-event time satisfies $\mathbf{u} \in \arg\min_{\mathcal{U}(V)} l_{\mathbf{u}}$. As the surrounding text notes (line 408), the proof relies on the strict monotonicity in $l_{\mathbf{u}}$ of the Riccati lower bounds $\tau_h$ and $\tau_{\tilde{h}}$ from Theorems 3.2 and 3.3. Minimizing $l_{\mathbf{u}}$ over $\mathcal{U}(V)$ is equivalent to maximizing these analytical lower bounds, rather than necessarily maximizing the exact minimal inter-event time of the closed-loop trajectories.
- **Counterexample**: `erratum5_counterexample_fin2` ([`OptimalScheduling.lean`](Papers/arxiv_2507_14653/OptimalScheduling.lean)) constructs on `EuclideanSpace ℝ (Fin 2)` the unstable plant $f_0(x_1, x_2) = (x_1, -5 x_2)$ with $V(x) = \frac{1}{2}\|x\|^2$, $\alpha(r) = \frac{1}{4} r^2$, and $\gamma(r) = 4 r^2$. Over all Lipschitz stabilizing controllers in $\mathcal{U}(V)$ vanishing at $0$, $u_1(x_1, x_2) = (-\frac{3}{2} x_1, 0)$ attains the minimum Lipschitz constant $l_{u_1} = \frac{3}{2}$, yet $u_2(x_1, x_2) = (-\frac{3}{2} x_1, 2 x_2) \in \mathcal{U}(V)$ has strictly larger Lipschitz constant $l_{u_2} = 2 > \frac{3}{2}$ while achieving a strictly larger uniform exact first-trigger time $\frac{1}{5} \log \frac{3}{2} > \frac{1}{5} \log \frac{5}{4}$ for every initial state $y_0 \neq 0$ under `eventFuncThm31 α γ` (while $u_1$ triggers at $\frac{1}{5}\log\frac{5}{4}$ from $(0, 1)$).
- **Amended formalization**: `isMaxOn_paperTau_iff_isMinOn_lipConstOn`, `isMaxOn_paperTau_simplified_iff_isMinOn_lipConstOn`, `isMaxOn_tauTilde_iff_isMinOn_lipConstOn`, `isMinOn_eLipConstOn_stabilizing_iff_projected`, `isMinOn_lipConstOn_stabilizing_iff_projected`, and `isMinOn_lipConstOn_stabilizing_iff_projected_of_grad_lower` ([`OptimalScheduling.lean`](Papers/arxiv_2507_14653/OptimalScheduling.lean)) formalize the exact equivalence between minimizing the Lipschitz constant (`lipConstOn · D` on Lipschitz controllers and `eLipConstOn · D` in `ℝ≥0∞`) and maximizing the lower bounds `paperTau` and `tauTilde`, together with the unconstrained reduction via `stabProj`.

---

### 6. Missing $+1$ Positivity Shift in the Displayed UMNN Class-$\mathcal{K}$ Integrand

- **Source location**: Appendix A.3.1 (`example_paper.tex`, lines 888–897; compare Section 3.2, Eq. (10), line 369).
- **Note**: Section 3.2 requires the UMNN integrand $q(s)$ in $\alpha(r) = \int_0^r q(s)\,ds$ to be strictly positive so that $\alpha$ is a class-$\mathcal{K}$ function. In Appendix A.3.1, the displayed final layer writes $q_k = \mathrm{ELU}(W_{k-1} q_{k-1} + b_{k-1})$ without adding $+1$. Because $\mathrm{ELU}(t) = e^t - 1 \in (-1, 0)$ for $t < 0$, the unshifted output can be negative, causing $\alpha(r) = \int_0^r q_k(s)\,ds$ to fail the class-$\mathcal{K}$ positivity and monotonicity requirements.
- **Counterexample**: `not_isClassK_umnnClassK_rawElu` ([`Architectures.lean`](Papers/arxiv_2507_14653/Architectures.lean)) shows `realElu (-1) < 0` and proves that integrating the unshifted affine ELU integrand `fun s ↦ realElu (s - 2)` yields `¬ ODE.IsClassK (umnnClassK (fun s ↦ realElu (s - 2)))`.
- **Amended formalization**: `umnnIntegrandNet` ([`Architectures.lean`](Papers/arxiv_2507_14653/Architectures.lean)) applies `1 + realElu (·)`, for which `umnnIntegrandNet_pos` and `isClassK_umnnClassK_net` establish strict positivity and `ODE.IsClassK` (and `isClassKInf_umnnClassK_net_of_bddBelow` / `isClassKInf_umnnClassK_net_of_nonneg_outWeight` establish `ODE.IsClassKInf` and inverse Lipschitz regularity).

---

### 7. Quadratic Coercivity in Theorem 4.1 (`eventFunc1` Dwell-Time Bounds)

- **Source location**: Section 4, Theorem 4.1 (`example_paper.tex`, lines 394–407) and Appendix A.1.4, Theorem A.3 (lines 758–805; cf. Eq. (6), line 318).
- **Note**: `stabProj_exp_decay_of_eventFunc1` ([`Projection.lean`](Papers/arxiv_2507_14653/Projection.lean)) holds for arbitrary Lyapunov coercivity exponent $p > 0$ ($c_2 \|\mathbf{x}\|^p \le V(\mathbf{x})$), matching Theorem 2.1 (`Basic.lean`). For the `eventFunc1` dwell-time lower bound (`stabProj_hasMinInterEventTime_eventFunc1` and `stabProj_etcSwitchTrajectory_stability_and_dwell`), quadratic coercivity $c_2 \|\mathbf{x}\|^2 \le V(\mathbf{x})$ ($p = 2$, consistent with Eq. (6)) is mathematically required alongside Lipschitz $\nabla V$ (with $\nabla V(\mathbf{0}) = \mathbf{0}$, $V(\mathbf{0}) = 0$) and linear gradient coercivity $c_1 \|\mathbf{x}\| \le \|\nabla V(\mathbf{x})\|$: $p < 2$ is incompatible with $V(\mathbf{x}) \le \frac{L_g}{2}\|\mathbf{x}\|^2$ near $\mathbf{0}$, while $p > 2$ prevents dominating $\langle \nabla V(\mathbf{x}), \mathbf{u}(\mathbf{x}_0) - \mathbf{u}(\mathbf{x})\rangle \le L_g l_{\mathbf{u}} \|\mathbf{x}\| \|\mathbf{x}_0 - \mathbf{x}\|$ by $\sigma V(\mathbf{x})$ near $\mathbf{0}$ under a uniform relative-error threshold.

---

### 8. Comparison Hypothesis for Exponential Decay in Remark 3.4

- **Source location**: Section 3.2, Remark 3.4, Eq. (12) (`example_paper.tex`, lines 383–389).
- **Note**: Remark 3.4 asserts that scaling $\alpha(\|\mathbf{x}\|)$ by $\sigma \in (0, 1)$ in Eq. (9) yields exponential decay of $V$ at rate $1 - \sigma$ from $\nabla V \cdot \mathbf{f}(\mathbf{x}, \mathbf{u}(\mathbf{x} + \mathbf{e})) \le -(1 - \sigma)\alpha(\|\mathbf{x}\|)$. For a general class-$\mathcal{K}$ function $\alpha$ without a linear-in-$V$ comparison $\delta V(\mathbf{x}) \le \alpha(\|\mathbf{x}\|)$, Eq. (12) implies asymptotic convergence $\mathbf{x}(t) \to \mathbf{0}$ (`tendsto_zero_of_eventFunc2Sigma` in [`InterEventTime.lean`](Papers/arxiv_2507_14653/InterEventTime.lean)), rather than exponential decay at rate $1 - \sigma$.
- **Counterexample**: `remark34_exp_decay_counterexample_fin1` ([`OptimalScheduling.lean`](Papers/arxiv_2507_14653/OptimalScheduling.lean)) takes $V(\mathbf{x}) = \|\mathbf{x}\|^2$, $\alpha(r) = r^4 \in \mathcal{K}_\infty$, $\mathbf{f}(\mathbf{x}, \mathbf{u}) = \mathbf{u}$, $\mathbf{u}(\mathbf{x}) = -\frac{1}{2}\|\mathbf{x}\|^2\mathbf{x}$, and $\sigma = \frac{1}{2}$ on `EuclideanSpace ℝ (Fin 1)`, where $\mathbf{x}(t) = (1 + t)^{-1/2} \mathbf{x}_0$ satisfies Eq. (12) everywhere while $V(\mathbf{x}(t)) = (1 + t)^{-1}$ fails exponential decay at rate $1 - \sigma$ (and at every positive rate $\lambda > 0$).
- **Amended formalization**: `lyapunov_exp_decay_etc_of_eventFunc2Sigma` ([`InterEventTime.lean`](Papers/arxiv_2507_14653/InterEventTime.lean)) includes the sharp comparison hypothesis $\delta V(\mathbf{z}) \le \alpha(\|\mathbf{z}\|)$ to obtain decay rate $(1 - \sigma)\delta$ (recovering $1 - \sigma$ when $\delta = 1$), while `tendsto_zero_of_eventFunc2Sigma` proves asymptotic convergence for general class-$\mathcal{K}$ $\alpha$.

---

### 9. Bounded Gradient Norm and Non-Degenerate $l_{\mathbf{u}} > 0$ in Theorem 3.3

- **Source location**: Section 3.2, Theorem 3.3 (`example_paper.tex`, lines 364–366) and Appendix A.1.3, Theorem A.2 (lines 738–750).
- **Note**: On a bounded open domain $\mathcal{D}$, continuous differentiability of $V$ on $\mathcal{D}$ alone does not ensure that $\|\nabla V(\mathbf{x})\|$ is bounded on $\mathcal{D}$, so the Appendix's $\max_{\mathbf{x} \in \mathcal{D}} \|\nabla V(\mathbf{x})\|$ requires a boundedness hypothesis on $\|\nabla V\|$. In addition, the closed-form lower bound $\tau_{\tilde{h}} = \frac{1}{l_{\mathbf{f}}} \log \frac{c l_{\alpha^{-1}} l_{\mathbf{u}} + 1}{c l_{\alpha^{-1}} l_{\mathbf{u}} + l_{\mathbf{u}} / (1 + l_{\mathbf{u}})}$ divides by $0$ when $l_{\mathbf{u}} = 0$.
- **Counterexample**: `unbounded_gradient_on_bounded_open_interval` ([`OptimalScheduling.lean`](Papers/arxiv_2507_14653/OptimalScheduling.lean)) exhibits $V(x) = x^2 / (1 - x^2)$ on the bounded open interval $D = (-1, 1)$, which is differentiable with continuous gradient on $D$ and satisfies $V(0) = 0$ and $x^2 \le V(x)$, while $\|\nabla V\|$ is unbounded on $D$.
- **Amended formalization**: [`InterEventTime.lean`](Papers/arxiv_2507_14653/InterEventTime.lean) provides the explicit bound version `hasMinInterEventTime_eventFunc2`, the sharp `BddAbove` version `hasMinInterEventTime_eventFunc2_of_bddAbove`, the bounded-Lipschitz version `hasMinInterEventTime_eventFunc2_of_isBounded_of_lipschitz`, and the closure-continuous proper-space version `hasMinInterEventTime_eventFunc2_of_isBounded`, each assuming $0 < l_{\mathbf{u}}$; the degenerate case $M l_{\mathbf{u}} = 0$ is handled separately by `eventFunc2_neg_on_Icc_of_mul_eq_zero` and `not_isTriggeredSchedule_eventFunc2_of_mul_eq_zero`, showing that the event function remains strictly negative and never triggers.

## Source & Attribution

- **Title**: *Neural Event-Triggered Control with Optimal Scheduling*
- **Author(s)**: Luan Yang, Jingdong Zhang, Qunxi Zhu, Wei Lin
- **Copyright**: Copyright © 2025 Luan Yang, Jingdong Zhang, Qunxi Zhu, Wei Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14653v1 (`arXiv:2507.14653v1`); Proceedings of the 42nd International Conference on Machine Learning, PMLR 267:71569-71592, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, theorem, remark, architecture property, and loss formulation in the compiled LaTeX source `example_paper.tex` (`arXiv:2507.14653v1`, submitted 2025-07-19; empirical benchmark plots and tables in Section 5 and Appendix A.3.2–A.3.5 are experimental data rather than mathematical theorems).

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2507_14653` and organized under [`Papers/arxiv_2507_14653/`](Papers/arxiv_2507_14653/).
- **Source refinements**: Nine mathematical discrepancies and regularity clarifications found in the source TeX statements are amended or clarified in the formalized theorems and documented (with compiling counterexamples where claims fail) in `## Formalization Notes`.

## Canonical Carriers Reused

- Class-$\mathcal{K}$ and class-$\mathcal{K}_\infty$ comparison functions: `ODE.IsClassK`, `ODE.IsClassKInf` (`PaperLib.Analysis.ODE.ControlBarrier`).
- Global forward ODE solutions, glued switching trajectories, Grönwall/exponential comparison, and Riccati inter-event threshold: `ODE.IsGlobalForwardODESol`, `ODE.gluedSwitchTrajectory`, `ODE.riccatiThresholdTau` (`PaperLib.Analysis.ODE.LyapunovComparison`), and `TauCeti.flowOfLipschitz` (`TauCeti.Analysis.ODE.Gronwall`).
- Input-convex neural networks and multi-layer perceptrons: `Optimization.Ficnn` (`PaperLib.Optimization.InputConvexNetwork.Basic`) and `TauCeti.Neuromanifold.MLPSpec`, `Real.relu` (`TauCeti.Geometry.Neuromanifold.MLP.Basic`, `TauCeti.Geometry.Neuromanifold.Activation`).
- Euclidean state spaces, Fréchet gradients, and matrix spectral ($L^2$-operator) norms: `EuclideanSpace ℝ (Fin d)`, `gradient`, and `Matrix.Norms.L2Operator` (`Mathlib`).

## Module Map & Source Correspondence

| Module | Source sections / labels | Main declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2507_14653/Basic.lean) | §2.1 Eq. (1), Theorem 2.1; §2.2 Definition 2.3 (Event-triggered Control), Eq. (2); §3 closed-loop dynamics, Eqs. (3)–(4), §3.1 time-shift invariance | `controlledField`, `exp_decay_of_lyapunov_le`, `limsup_log_norm_div_le_of_locallyLipschitz`, `not_strict_lyapunov_lt_at_origin`, `etcSwitchTrajectory`, `firstTriggerTime`, `firstTriggerTime_shift`, `IsTriggeredSchedule`, `HasMinInterEventTime`, `etcScheduleObjective`, `eventFunc1`, `exp_decay_etc_of_eventFunc1`, `etcSwitchTrajectory_exp_decay_of_isTriggeredSchedule`, `erratum1_counterexample_fin1`, `etcSwitchTrajectory_eventFunc1_witness_fin2` |
| [`Architectures.lean`](Papers/arxiv_2507_14653/Architectures.lean) | §3.1–3.2 Eqs. (6), (10), (11); App. A.2 warm-up loss, Alg. 1–2; App. A.3.1 | `icnnCandidate`, `icnnSmoothLyapunov`, `convexOn_icnnSmoothLyapunov`, `quadNlcLyapunov`, `mlpMatrix`, `realElu`, `umnnClassK`, `isClassK_umnnClassK`, `isClassKInf_umnnClassK_and_inv_lipschitz`, `umnnIntegrandNet`, `isClassK_umnnClassK_net`, `not_isClassK_umnnClassK_rawElu`, `controlNetDiag`, `controlNetSub`, `mlpGlobalLip`, `lipschitzWith_mlp_realize`, `spectralRegLoss`, `prod_opNorm_le_spectralRegLoss_rpow`, `stabLoss`, `mcStabLoss`, `invIntegrandLoss`, `eventLoss`, `warmupLoss`, `pathIntegralLoss`, `monteCarloLoss`, `architectures_witness_fin2` |
| [`InterEventTime.lean`](Papers/arxiv_2507_14653/InterEventTime.lean) | §3.2 Theorem 3.2, Eqs. (7)–(9), Theorem 3.3, Remark 3.4 Eq. (12); App. A.1.2–A.1.3 (Theorems A.1–A.2) | `paperTau`, `riccatiThresholdTau_eq_paperTau`, `paperTau_strictAnti_lu`, `paperTau_strictAnti_P`, `eventFuncThm31`, `interEvent_riccati_comparison`, `hasMinInterEventTime_eventFuncThm31`, `etcSwitchTrajectory_hasMinInterEventTime_eventFuncThm31`, `eventFunc2`, `eventFunc2Sigma`, `firstTriggerTime_eventFuncThm31_le_eventFunc2`, `tauTilde`, `hasMinInterEventTime_eventFunc2`, `hasMinInterEventTime_eventFunc2_of_bddAbove`, `hasMinInterEventTime_eventFunc2_of_isBounded_of_lipschitz`, `hasMinInterEventTime_eventFunc2_of_isBounded`, `not_isTriggeredSchedule_eventFunc2_of_mul_eq_zero`, `hasMinInterEventTime_eventFunc2Sigma`, `lyapunov_exp_decay_etc_of_eventFunc2Sigma`, `tendsto_zero_of_eventFunc2Sigma`, `thm31_witness_fin2`, `thm32_witness_fin2` |
| [`Projection.lean`](Papers/arxiv_2507_14653/Projection.lean) | §4 Theorem 4.1; App. A.1.4 (Theorem A.3) | `affineControlField`, `stabilizingControllers`, `stabProj`, `stabProj_mem_stabilizingControllers`, `norm_sub_stabProj_le`, `stabProjLipBound`, `lipschitzOnWith_stabProj`, `stabProj_exp_decay_of_eventFunc1`, `stabProj_hasMinInterEventTime_eventFunc1`, `stabProj_etcSwitchTrajectory_stability_and_dwell` |
| [`OptimalScheduling.lean`](Papers/arxiv_2507_14653/OptimalScheduling.lean) | §4 Theorem 4.2, Eqs. (13)–(14); §3.2 & §4 counterexamples and end-to-end witness | `lipConstOn`, `eLipConstOn`, `isMaxOn_paperTau_iff_isMinOn_lipConstOn`, `isMaxOn_tauTilde_iff_isMinOn_lipConstOn`, `isMinOn_eLipConstOn_stabilizing_iff_projected`, `isMinOn_lipConstOn_stabilizing_iff_projected`, `isMinOn_lipConstOn_stabilizing_iff_projected_of_grad_lower`, `erratum2_counterexample_fin2`, `erratum3_counterexample_fin2`, `erratum4_counterexample_fin2`, `erratum5_counterexample_fin2`, `remark34_exp_decay_counterexample_fin1`, `unbounded_gradient_on_bounded_open_interval`, `projection_witness_fin2` |
