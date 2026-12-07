# Image Segmentation Based on the Hybrid Total Variation Model and the K-Means Clustering Strategy

Lean 4 formalization of `arXiv:1605.09116v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture
hypotheses. Every declaration resides inside `namespace Papers.arxiv_1605_09116`.

## Formalization Notes

Statement discrepancies and clarified hypotheses identified while formalizing Baoli Shi, Zhi-Feng
Pang, and Jing Xu, *Image segmentation based on the hybrid total variation model and the K-means
clustering strategy*, [https://arxiv.org/abs/1605.09116](https://arxiv.org/abs/1605.09116)
(`arXiv:1605.09116v1`, licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see `## Source & Attribution` below).

Equation numbers below follow the compiled LaTeX numbering of
`mage_segmentation_based_on_the_hybrid_total_variation_model.tex` in `arXiv:1605.09116v1` (where
the `article` equation counter continues sequentially across sections: `(2.1)`–`(2.7)` in Section 2
and `(3.8)`–`(3.23)` in Section 3, and Section 4's algorithm is numbered `Algorithm 4.1`).

---

### 1. Coordinate Formula for the Discrete Second-Order Divergence $\mathrm{div}^2 \mathbf{p}$

- **Source location**: Section 3.2, unnumbered display on lines 293–294 of `arXiv:1605.09116v1`
  (immediately following the discrete Hessian definition on line 283 and the adjointness identity on
  line 287).
- **Note**: Line 283 defines the four components of the periodic discrete Hessian as
  $$\nabla^2 u_{i,j} = \bigl(D^-_x(D^+_x u_{i,j}),\; D^-_x(D^+_y u_{i,j}),\; D^+_y(D^-_x u_{i,j}),\; D^+_y(D^-_y u_{i,j})\bigr),$$
  and line 287 specifies $\mathrm{div}^2$ as the adjoint of $\nabla^2$ via
  $\mathrm{div}^2 \mathbf{p} \cdot u = \mathbf{p} \cdot \nabla^2 u$ for all $u \in \mathbb{R}^{m \times n}$
  and $\mathbf{p} = (p^{(1)}, p^{(2)}, p^{(3)}, p^{(4)}) \in (\mathbb{R}^{m \times n})^4$.
  Because $(D^+_x)^\top = -D^-_x$, $(D^-_x)^\top = -D^+_x$, $(D^+_y)^\top = -D^-_y$, and
  $(D^-_y)^\top = -D^+_y$ under periodic boundary conditions, the exact adjoint of $\nabla^2$ is
  $$(\nabla^2)^\top \mathbf{p} = D^-_x(D^+_x p^{(1)}) + D^-_y(D^+_x p^{(2)}) + D^+_x(D^-_y p^{(3)}) + D^+_y(D^-_y p^{(4)}).$$
  Lines 293–294 instead print
  $$D^-_x(D^+_x \mathbf{p}_{i,j}) + D^-_x(D^+_y \mathbf{p}_{i,j}) + D^+_x(D^-_x \mathbf{p}_{i,j}) + D^-_y(D^+_y \mathbf{p}_{i,j}),$$
  which leaves $D^-_x D^+_y$ untransposed in the second summand and writes $D^+_x D^-_x$ in the
  third summand (while $D^-_y D^+_y = D^+_y D^-_y$ commutes on the periodic torus in the fourth
  summand), so the printed formula fails the adjointness identity on line 287.
- **Lean counterexample**: `Papers.arxiv_1605_09116.exists_discreteDiv2_formula_discrepancy` in
  `Papers/arxiv_1605_09116/PeriodicOperators.lean` exhibits an explicit $3 \times 3$ periodic
  scalar image $u$ and 4-component tensor field $w$ on `Fin 3 × Fin 3` for which the printed
  line 293 expression yields inner product $-2 \neq -1 = \langle w, \nabla^2 u \rangle$, whereas
  `discreteDiv2` satisfies adjointness identically.
- **Formalized statement**: `Papers.arxiv_1605_09116.discreteDiv2` defines $\mathrm{div}^2 =
  (\nabla^2)^\top$ with component expansion $D^-_x D^+_x p^{(1)} + D^-_y D^+_x p^{(2)} +
  D^+_x D^-_y p^{(3)} + D^+_y D^-_y p^{(4)}$, satisfying
  `Papers.arxiv_1605_09116.sum_discreteDiv2_mul_eq_inner_discreteHess` ($\langle \mathrm{div}^2
  \mathbf{p}, u \rangle = \langle \mathbf{p}, \nabla^2 u \rangle$) identically on every periodic
  `Fin m × Fin n` grid.

---

### 2. Non-Injectivity of Periodic Discrete $\nabla$ and $\nabla^2$ on Constant Images

- **Source location**: Section 3.2, Remark 3.1 (line 458 of `arXiv:1605.09116v1`).
- **Note**: Remark 3.1 states: *"Since we used the periodic boundary condition for the
  differential operators $\nabla$ and $\nabla^2$, it is easy to deduce that they are injective
  operators."* Under periodic boundary conditions on an $m \times n$ grid, every constant image
  $u_{i,j} \equiv c$ ($c \neq 0$) satisfies $D^+_x u = 0$ and $D^+_y u = 0$, hence lies in both
  $\ker(\nabla)$ and $\ker(\nabla^2)$ (consistent with the observation at the end of Remark 3.1
  that nonzero constant images must not lie in $\ker(\mathcal{A})$).
- **Lean counterexample**: `Papers.arxiv_1605_09116.exists_nonzero_const_mem_ker_grad_hess` in
  `Papers/arxiv_1605_09116/PeriodicOperators.lean` proves that the nonzero constant image
  $u \equiv 1$ on any nonempty periodic `Fin m × Fin n` grid (`[NeZero m] [NeZero n]`) has
  vanishing `discreteGrad` and `discreteHess`, giving a counterexample to injectivity of periodic
  $\nabla$ and $\nabla^2$.
- **Formalized statement**: Whenever $\ker(\mathcal{A}) = \{0\}$ (`Function.Injective A.mulVecLin`),
  `Papers.arxiv_1605_09116.ker_mulVec_inter_ker_grad_hess_eq_zero` gives $\ker(\mathcal{A}) \cap
  \ker(\nabla) \cap \ker(\nabla^2) = \{0\}$ directly without injectivity of $\nabla$ or $\nabla^2$,
  so the discrete objective Eq. `(3.12)` is strictly convex on $[0, \iota]^{m \times n}$ and
  admits a unique global minimizer (`Papers.arxiv_1605_09116.existsUnique_minimizer_discreteHybridTV`
  and `Papers.arxiv_1605_09116.existsUnique_isDiscreteSplitSolution` in
  `Papers/arxiv_1605_09116/DiscreteSplitting.lean`).

---

### 3. Factor-of-2 Normalization Between Data-Fidelity Term Eq. `(3.15a)` and Normal System Eqs. `(3.21)` / `(3.16a)`

- **Source location**: Section 3.2, subproblem Eq. `(3.15a)` (lines 330–332) vs. first-order
  optimality equations Eq. `(3.16a)` (lines 352–353) and Eq. `(3.17a)` (lines 363–364),
  Euler–Lagrange display (lines 470–473), and closed-form FFT formula Eq. `(3.21)` (lines 477–482)
  of `arXiv:1605.09116v1`.
- **Note**: Subproblem Eq. `(3.15a)` (along with Eqs. `(3.12)`–`(3.14a)`) writes the data-fitting
  term as $\|f - \mathcal{A} g\|_2^2$ without a $\frac{1}{2}$ factor, whereas the penalties carry
  $\frac{\mu_1}{2}, \frac{\mu_2}{2}, \frac{\mu_3}{2}$. Differentiating $\|f - \mathcal{A} g\|_2^2$
  with respect to $g$ produces $2\mathcal{A}^\star(\mathcal{A} g - f)$, whereas Eqs. `(3.16a)`,
  `(3.17a)`, lines 470–473, and Eq. `(3.21)` omit the factor $2$ (corresponding to a
  $\frac{1}{2}\|f - \mathcal{A} g\|_2^2$ data-fidelity convention).
- **Lean counterexample**: `Papers.arxiv_1605_09116.exists_factor_two_discrepancy_eq37` in
  `Papers/arxiv_1605_09116/FFTSolver.lean` shows on `Fin 2 × Fin 2` with $\mathcal{A} = I$,
  $f \equiv 1$, zero auxiliary/dual variables, and $\mu_1 = \mu_2 = \mu_3 = 1$ that the unique
  minimizer of Eq. `(3.15a)` ($\alpha = 2$) is $g \equiv \frac{2}{3}$, whereas the Eq. `(3.21)`
  formula ($\alpha = 1$) gives $g \equiv \frac{1}{2}$ with strictly larger Eq. `(3.15a)` objective
  value.
- **Formalized statement**: Across `FFTSolver.lean`, `DiscreteSplitting.lean`, `SplitBregmanKKT.lean`,
  `SplitBregmanSubprobG.lean`, `SplitBregmanStep.lean`, `SplitBregman.lean`, and
  `TwoStagePipeline.lean`, the data-fidelity weight is parameterized by $\alpha > 0$ via
  $\frac{\alpha}{2}\|f - \mathcal{A} g\|_2^2$, unifying the literal Eqs. `(3.12)`–`(3.15a)`
  objective ($\alpha = 2$) and the Eqs. `(3.21)` / `(3.16a)` / `(3.17a)` normal equations
  ($\alpha = 1$) within a single verified solver and global convergence theorem
  (`Papers.arxiv_1605_09116.isMinOn_fftNormalSolve_subprobG`,
  `Papers.arxiv_1605_09116.isMinOn_subprobGSolve`, and
  `Papers.arxiv_1605_09116.tendsto_splitBregmanIter`).

---

### 4. Boundary Threshold Endpoints $\bar{\rho}_0 = 0$ and $\bar{\rho}_K = 1$ in $K$-Means Phase Partitioning

- **Source location**: Section 3.3, line 515 of `arXiv:1605.09116v1`.
- **Note**: For a contrast-stretched image $\bar{g} = (g - g_{\min})/(g_{\max} - g_{\min})$
  taking values in $[0, 1]$ with ordered $K$-means cluster centers
  $\rho_1 \le \rho_2 \le \dots \le \rho_K$ and interior midpoint thresholds
  $\bar{\rho}_i = (\rho_i + \rho_{i+1})/2$ ($1 \le i \le K - 1$), line 515 states:
  *"Denote $\rho_0 = 0$ and $\rho_K = 1$, then the $i$-th phase of $\bar{g}$ is given by
  $\{x : \bar{\rho}_{i-1} \le \bar{g} \le \bar{\rho}_i\}$."*
  Overwriting the $K$-th cluster center $\rho_K$ with $1$ conflicts with $\rho_K$ being the computed
  mean of the $K$-th cluster, and substituting $\rho_0 = 0$ into $\bar{\rho}_0 = (\rho_0 + \rho_1)/2$
  gives $\bar{\rho}_0 = \rho_1 / 2 > 0$ whenever $\rho_1 > 0$, leaving every minimum-intensity pixel
  ($\bar{g}(x) = 0$) outside $\bigcup_{i=1}^K [\bar{\rho}_{i-1}, \bar{\rho}_i]$ (and similarly
  leaving $\bar{g}(x) = 1$ uncovered if $\bar{\rho}_K = (\rho_K + 1)/2 < 1$).
- **Lean counterexample**:
  `Papers.arxiv_1605_09116.exists_contrastStretch_uncovered_by_literal_rho_zero` in
  `Papers/arxiv_1605_09116/KMeansThresholding.lean` constructs a 4-pixel image $g = (0, 1, 3, 4)$
  whose contrast-stretched image $\bar{g} = (0, \tfrac{1}{4}, \tfrac{3}{4}, 1)$ has exact 2-means
  centroids $\rho_1 = \tfrac{1}{8}$ and $\rho_2 = \tfrac{7}{8}$, and verifies that $\bar{g}(0) = 0$
  and $\bar{g}(3) = 1$ fall outside $[\rho_1/2, \bar{\rho}_1] \cup [\bar{\rho}_1, (\rho_2 + 1)/2]$.
- **Formalized statement**: Setting the boundary thresholds directly to $\bar{\rho}_0 = 0$ and
  $\bar{\rho}_K = 1$ (`Papers.arxiv_1605_09116.kmeansThreshold`) covers every contrast-stretched
  pixel in $[0, 1]$ (`Papers.arxiv_1605_09116.iUnion_phaseSet_eq`) and coincides identically
  with 1D Voronoi nearest-centroid assignment
  (`Papers.arxiv_1605_09116.abs_sub_le_forall_iff_mem_threshold_interval`,
  `Papers.arxiv_1605_09116.thresholdSegment_eq_nearestCenterAssign`).

---

### 5. Clarified Well-Posedness Hypotheses for Continuous Hybrid TV Existence and Uniqueness (Theorem 3.1)

- **Source location**: Section 3.1, Theorem 3.1, Eqs. `(3.8)`–`(3.11)` (lines 188 and 216–241 of
  `arXiv:1605.09116v1`).
- **Note**: Line 188 specifies only pointwise $\omega(x) \in (0, 1)$ on $\Omega$, and the proof of
  Theorem 3.1 (line 240) asserts strict convexity of the indicator-penalized problem Eq. `(3.11)`
  without stating an injectivity assumption on the linear operator $\mathcal{A}$:
  1. For the direct-method coercivity and compactness estimates in $BV(\Omega) \cap BV^2(\Omega)$,
     the weight $\omega$ must stay uniformly bounded away from $0$ and $1$ on $\Omega$ (for example
     via `ContinuousOn ω (closure Ω)` and $\omega(\overline{\Omega}) \subseteq (0, 1)$, yielding
     $0 < c_1 \le \omega(x) \le c_2 < 1$ on $\Omega$), together with bounded linearity of
     $\mathcal{A}$ on $L^2(\Omega)$, $\iota \ge 0$, and $\lambda, \gamma > 0$.
  2. Almost-everywhere uniqueness of a minimizer requires $\mathcal{A}$ to be injective on
     $L^2(\Omega)$ (`Function.Injective A`) so that the quadratic data-fidelity term is strictly
     convex; when $\mathcal{A} = 0$ and $f = 0$, every constant image $g \equiv c \in [0, \iota]$
     achieves zero energy.
- **Formalized statement**: `Papers.arxiv_1605_09116.exists_minimizer_hybridTVEnergy_of_bdd_weight`,
  `Papers.arxiv_1605_09116.exists_minimizer_hybridTVEnergy`, and
  `Papers.arxiv_1605_09116.exists_minimizer_hybridTVEnergy_of_memLp_top` establish existence of a
  global minimizer $g^* \in BV(\Omega) \cap BV^2(\Omega) \cap L^\infty(\Omega)$ for Eqs. `(3.9)`
  and `(3.11)` on any bounded open $\Omega \subseteq \mathbb{R}^d$ under uniform interior weight
  bounds, and `Papers.arxiv_1605_09116.minimizer_hybridTVEnergy_ae_eq_of_injective` establishes
  almost-everywhere uniqueness whenever `Function.Injective A`
  (`Papers/arxiv_1605_09116/HybridTV.lean`).

---

### 6. Problem Cross-Reference in Theorem 3.2 and KKT Stationarity Notation in Eq. `(3.17d)`

- **Source location**: Section 3.2, Theorem 3.2 (lines 345–348) and Eq. `(3.17d)` (line 367) of
  `arXiv:1605.09116v1`.
- **Note**: Theorem 3.2 states *"the point $(g^*, \mathbf{q}^*, \mathbf{v}^*, z^*)$ is the solution
  of the problem (3.14)"*, referencing the joint Split Bregman iterative scheme Eq. `(3.14)` where
  the constrained variable-splitting optimization problem Eq. `(3.13)` is intended (as in the
  conclusion *"converges to the solution of the problem (3.13)"*). In the KKT stationarity system
  Eq. `(3.17d)` (line 367), $0 = \varpi^* + \mu_3(z^* - d^k - g^*)$ prints the iterate superscript
  $d^k$ in place of the stationary dual multiplier $d^*$. Additionally, standard parameter
  positivity guards ($\mu_1, \mu_2, \mu_3 > 0$, $\lambda, \gamma \ge 0$, $\iota \ge 0$,
  $0 \le \omega \le 1$) are stated explicitly.
- **Formalized statement**: `Papers.arxiv_1605_09116.IsSplitBregmanKKT`
  (`Papers/arxiv_1605_09116/SplitBregmanKKT.lean`) uses the stationary multiplier $d^*$ in
  Eq. `(3.17d)`, and `Papers.arxiv_1605_09116.tendsto_splitBregmanIter`
  (`Papers/arxiv_1605_09116/SplitBregman.lean`) takes `(gStar, qStar, vStar, zStar)` solving the
  constrained splitting problem Eq. `(3.13)` (`IsDiscreteSplitSolution`) and proves global primal
  convergence and all four residual limits Eqs. `(3.20a)`–`(3.20d)`.

---

### 7. Existential KKT Dual Limit in Split Bregman Dual Convergence (Remark 3.2)

- **Source location**: Section 3.2, Remark 3.2 (lines 460–462 of `arXiv:1605.09116v1`).
- **Note**: Remark 3.2 sketches convergence $(\mathbf{b}^k, \mathbf{c}^k, d^k) \to
  (\mathbf{b}^*, \mathbf{c}^*, d^*)$ by passing to the limit $k \to \infty$ in the dual update
  equations Eqs. `(3.15e)`–`(3.15g)` / `(3.16e)`–`(3.16g)`. Passing to the limit in
  $\mathbf{b}^{k+1} = \mathbf{b}^k + \nabla^2 g^{k+1} - \mathbf{q}^{k+1}$ only yields
  $\mathbf{b}^{k+1} - \mathbf{b}^k \to 0$, and in nonsmooth composite optimization the KKT
  multiplier triple $(\mathbf{b}^*, \mathbf{c}^*, d^*)$ need not be unique, so convergence cannot
  hold toward an arbitrarily pre-fixed multiplier triple.
- **Formalized statement**: `Papers.arxiv_1605_09116.tendsto_dual_splitBregmanIter` in
  `Papers/arxiv_1605_09116/SplitBregman.lean` proves via Fejér monotonicity of the primal-dual
  Lyapunov functional (Opial's lemma) that from every initial state $s_0$, the dual sequence
  $(\mathbf{b}^k, \mathbf{c}^k, d^k)$ converges to an existential stationary KKT multiplier triple
  $(\hat{\mathbf{b}}, \hat{\mathbf{c}}, \hat{d})$ satisfying `IsSplitBregmanKKT`.

## Source & Attribution

- **Title**: *Image segmentation based on the hybrid total variation model and the K-means clustering strategy*
- **Author(s)**: Baoli Shi, Zhi-Feng Pang, and Jing Xu
- **Copyright**: Copyright © 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/1605.09116](https://arxiv.org/abs/1605.09116) (`arXiv:1605.09116v1`, submitted 30 May 2016; arXiv math.OC (2016))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available" basis without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1605_09116/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from `arXiv:1605.09116v1`, translating and verifying its mathematical definitions, variational formulations, algorithms, and proofs in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, variational formulation, optimization algorithm, and
theorem in Sections 2–4 of `arXiv:1605.09116v1` is formalized and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported
`megatheorem`s and no open-conjecture hypotheses:

1. **Related Variational Segmentation Models (Section 2)**:
   - **Mumford–Shah and two-phase Chan–Vese models (Sections 2.1–2.2, Eqs. `(2.1)`–`(2.3)`)**:
     general Mumford–Shah functional, piecewise-constant reduction, exact quadratic variance
     decomposition and global optimality characterization of the region means $c_1(\phi)$ and
     $c_2(\phi)$, curvature velocity, and strict pointwise descent of the regularized fitting
     integrand.
   - **Multiphase Potts model and convex simplex relaxation (Section 2.3, Eqs. `(2.4)`–`(2.6)`)**:
     reduction of the $M$-phase indicator functional to the binary Potts energy, convexity of the
     relaxed simplex $\mathcal{C}$ vs. non-convexity of $\mathcal{C}_1$, lower-bound relaxation
     inequality, exact recovery when a relaxed minimizer is binary, explicit witnesses of
     non-unique non-binary relaxed minimizers, and tie-broken largest-component rounding.
   - **Smoothed Mumford–Shah model (Section 2.4, Eq. `(2.7)`)**: Cai–Chan–Zeng energy,
     equality of $\int_{\Omega \setminus \Gamma} \|\nabla g\|^2\,\mathrm{d}x$ and
     $\int_\Omega \|\nabla g\|^2\,\mathrm{d}x$ whenever the edge set $\Gamma$ has finite
     1-dimensional Hausdorff measure (hence planar Lebesgue measure zero), Sobolev $W^{1,2}$
     TV representation, finiteness, and global convexity.
2. **Continuous Box-Constrained Hybrid Total Variation Model (Section 3.1)**:
   - **First- and second-order bounded variation (Definition 3.1, lines 199–215)**:
     distributional total variation $|Du|(\Omega)$ and Hessian total variation $|D^2 u|(\Omega)$,
     equivalence between $C_c^\infty$ test-function suprema and the $C_c^1(\Omega)$ /
     $C_c^2(\Omega)$ duality suprema, lower semicontinuity, the Banach space $BV^2(\Omega)$
     equipped with the exact paper norm $\|u\|_{BV(\Omega)} + |D^2 u|(\Omega)$, completeness
     (`CompleteSpace`), and a concrete unit-disc half-plane step-function witness showing
     $BV^2(\Omega) \subsetneq BV(\Omega)$.
   - **Weighted variations, model formulation, existence, and uniqueness (Theorem 3.1, Eqs. `(3.8)`–`(3.11)`)**:
     spatially weighted first- and second-order variations and their $L^1_{\mathrm{loc}}(\Omega)$
     lower semicontinuity, equivalence of the $[0, \iota]$-constrained problem Eq. `(3.9)` and the
     $\delta_{[0, \iota]}$ indicator-penalized problem Eq. `(3.11)`, existence of a global
     minimizer $g^* \in BV(\Omega) \cap BV^2(\Omega) \cap L^\infty(\Omega)$ on bounded Lipschitz
     domains, almost-everywhere uniqueness when $\mathcal{A}$ is injective, and a concrete joint
     non-vacuity instantiation on the 2D open unit disc.
3. **Discrete Periodic Split Bregman Method and Convergence (Section 3.2)**:
   - **Periodic finite-difference operators (Section 3.2, lines 247–295)**: 2D circular
     convolution kernels for $D^+_x, D^+_y, D^-_x, D^-_y$, discrete gradient $\nabla$, discrete
     Hessian $\nabla^2$, adjoint operators $\mathrm{div}$ and $\mathrm{div}^2$, discrete
     divergence theorems, and the operator-square identity $(\nabla^2)^\top \nabla^2 =
     (-\mathrm{div}\,\nabla)^2$.
   - **Closed-form subproblem solvers (Eqs. `(3.21)`, `(3.22a)`–`(3.22b)`, `(3.23)`)**:
     2D block-circulant with circulant blocks (BCCB) spectral diagonalization and exact real-valued
     FFT solver for the $g$-subproblem normal system (plus general matrix normal-equation solver
     with strong convexity and BCCB equivalence), Hilbert-space isotropic vector shrinkage for the
     $\mathbf{q}$- and $\mathbf{v}$-subproblems, and $[0, \iota]$ box projection for the
     $z$-subproblem.
   - **Discrete existence/uniqueness, KKT conditions, and Split Bregman convergence (Theorem 3.2, Eqs. `(3.12)`–`(3.20)`, Remarks 3.1–3.2)**:
     unconditional existence and uniqueness of the discrete optimal primal tuple
     $(g^*, \mathbf{q}^*, \mathbf{v}^*, z^*)$ when $\ker(\mathcal{A}) = \{0\}$, unconditional
     existence of KKT multipliers, fixed-point characterization, exact Lyapunov telescoping
     identity, global convergence $(g^k, \mathbf{q}^k, \mathbf{v}^k, z^k) \to (g^*, \mathbf{q}^*,
     \mathbf{v}^*, z^*)$ and residual limits Eqs. `(3.20a)`–`(3.20d)` from any initial state, and
     Fejér-monotone convergence of the dual sequence $(\mathbf{b}^k, \mathbf{c}^k, d^k)$ to a
     KKT multiplier triple.
4. **Contrast Stretching, $K$-Means Thresholding, and Two-Stage Pipeline (Sections 3.3 & 4)**:
   - **Stage 2 segmentation (Section 3.3, lines 508–516)**: affine contrast stretching to
     $[0, 1]$, 1D $K$-means Lloyd step WCSS descent, sorted centroids $\rho_1 \le \dots \le
     \rho_K$, interior midpoint thresholds $\bar{\rho}_i = (\rho_i + \rho_{i+1})/2$ with boundary
     endpoints $\bar{\rho}_0 = 0, \bar{\rho}_K = 1$, exhaustive pixel coverage, and equivalence
     with 1D Voronoi nearest-center assignment.
   - **Algorithm 4.1 and evaluation (Section 4, Algorithm 4.1, Section 4.1)**: discrete
     periodic Gaussian smoothing $f_\sigma = G_\sigma * f$, smoothed edge indicator weight
     $\omega(x) = (1 + \varsigma \|\nabla f_\sigma(x)\|_2^2)^{-1}$, unconditional and asymptotic
     finite-time stopping of Step 2, end-to-end two-stage segmentation, a joint `Fin 3 × Fin 3`
     end-to-end witness, and the misclassification-percentage metric `SA`. Numerical experiments and
     visual figures on test images in Section 4 (`Examples 4.1–4.4`, `Tables 4.1–4.2`) are
     empirical evaluations rather than formal theorems.

## Section-to-Module Mapping

All declarations below belong to `namespace Papers.arxiv_1605_09116`:

| Source Section (`arXiv:1605.09116v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2.1, 2.2, 2.4 (Eqs. `(2.1)`–`(2.3)`, `(2.7)`) | `VariationalModels.lean` | `mumfordShahEnergy`, `mumfordShahEnergy_eq_of_piecewiseConstant`, `chanVeseMean`, `chanVeseTwoPhaseFitting`, `chanVeseTwoPhaseFitting_eq_optimal_iff`, `chanVeseHeavisideFitting_eq_optimal_iff`, `chanVeseVelocity`, `caiChanZengEnergy`, `convexOn_toReal_caiChanZengEnergy` |
| Section 2.3 (Eqs. `(2.4)`–`(2.6)`) | `PottsRelaxation.lean` | `IsBinarySimplexField`, `IsRelaxedSimplexField`, `pottsEnergy`, `iInf_pottsEnergy_relaxed_le_binary`, `isMinOn_pottsEnergy_binary_of_relaxed`, `exists_nonunique_nonbinary_potts_minimizer_distinct`, `largestComponentField` |
| Section 3.1 (Definition 3.1, lines 199–215) | `HessianVariation.lean`, `BV2Space.lean` | `cc1TotalVariationOn`, `cc1TotalVariationOn_eq_totalVariationOn`, `hessianVariationOn`, `hessianVariationOn_eq_smoothTestSup`, `hessianVariationOn_le_liminf`, `MemBV2`, `BV2`, `exists_memBV_not_memBV2_unitDisc` |
| Section 3.1 (Eqs. `(3.8)`–`(3.11)`, Theorem 3.1, Note 5) | `WeightedVariations.lean`, `HybridTVModel.lean`, `HybridTV.lean` | `weightedTotalVariationOn`, `weightedHessianVariationOn`, `hybridTVEnergy`, `hybridTVPenalizedEnergy`, `isMinOn_hybridTVEnergy_iff_forall_penalized_le`, `exists_minimizer_hybridTVEnergy`, `minimizer_hybridTVEnergy_ae_eq_of_injective`, `exists_unitDisc2D_hybridTV_minimizer` |
| Section 3.2 (lines 247–295, Notes 1–2) | `PeriodicOperators.lean` | `dxPos`, `dyPos`, `dxNeg`, `dyNeg`, `discreteGrad`, `discreteDiv`, `discreteHess`, `discreteDiv2`, `sum_neg_discreteDiv_mul_eq_inner_discreteGrad`, `sum_discreteDiv2_mul_eq_inner_discreteHess`, `biharmonicMat_eq_laplacianMat_sq`, `exists_discreteDiv2_formula_discrepancy`, `exists_nonzero_const_mem_ker_grad_hess` |
| Section 3.2 (Eqs. `(3.21)`, `(3.22a)`–`(3.22b)`, `(3.23)`, Note 3) | `FFTSolver.lean`, `ProximalSolvers.lean` | `hybridNormalMat`, `hybridNormalMat_eq_dft_diag`, `fftNormalSolve`, `isMinOn_fftNormalSolve_subprobG`, `exists_factor_two_discrepancy_eq37`, `vectorShrinkage`, `isMinOn_vectorShrinkage`, `boxProject`, `isMinOn_boxProject`, `edgeIndicatorWeight`, `algorithmStoppingPred` |
| Section 3.2 (Eqs. `(3.12)`–`(3.13)`, Remark 3.1, Eq. `(3.17)`, Notes 2, 6) | `DiscreteSplitting.lean`, `SplitBregmanKKT.lean` | `discreteHybridTVObj`, `IsDiscreteSplitSolution`, `ker_mulVec_inter_ker_grad_hess_eq_zero`, `existsUnique_minimizer_discreteHybridTV`, `existsUnique_isDiscreteSplitSolution`, `IsSplitBregmanKKT`, `isDiscreteSplitSolution_of_isSplitBregmanKKT`, `exists_isSplitBregmanKKT` |
| Section 3.2 (Eqs. `(3.14)`–`(3.16)`, `(3.18)`–`(3.20)`, Theorem 3.2, Remark 3.2, Notes 6–7) | `SplitBregmanSubprobG.lean`, `SplitBregmanStep.lean`, `SplitBregman.lean` | `jointSplitBregmanObj`, `generalNormalMat`, `subprobGSolve`, `subprobGSolve_bccb2D_eq_fftNormalSolve`, `SplitBregmanIterate`, `splitBregmanLyapunov`, `splitBregmanStep`, `splitBregmanStep_optimality`, `splitBregmanLyapunov_step_add_le`, `tendsto_splitBregmanIter`, `tendsto_dual_splitBregmanIter` |
| Section 3.3 & Section 4 (Algorithm 4.1, Section 4.1, Note 4) | `KMeansThresholding.lean`, `TwoStagePipeline.lean` | `contrastStretch`, `lloydStep_1d_wcss_le`, `kmeansThreshold`, `iUnion_phaseSet_eq`, `thresholdSegment_eq_nearestCenterAssign`, `exists_contrastStretch_uncovered_by_literal_rho_zero`, `segmentationSA`, `gaussianSmoothedImage`, `smoothedEdgeIndicator`, `algo31Iter`, `tendsto_algo31Iter_and_stops`, `lloyd1DCentersIter`, `antitone_partitionWCSS_lloyd1DCentersIter`, `twoStagePipeline`, `exists_nontrivial_algo31_end_to_end_witness` |

## Verification

Build the package from the package root:

```bash
lake build --no-ansi -q Papers_arxiv_1605_09116
```
