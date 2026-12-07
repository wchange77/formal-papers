# Data-driven discovery of polynomial ODEs with provably bounded solutions (`arXiv:2604.26933`)

Lean 4 formalization of Albert Alcalde and Giovanni Fantuzzi, *"Data-driven discovery of polynomial ODEs with provably bounded solutions"* (`arXiv:2604.26933`).

## Source & Attribution

- **Title**: *Data-driven discovery of polynomial ODEs with provably bounded solutions*
- **Author(s)**: Albert Alcalde, Giovanni Fantuzzi
- **Copyright**: Copyright © 2026 Albert Alcalde, Giovanni Fantuzzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26933v1 (`arXiv:2604.26933v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (see `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, propositions, remarks, algorithm guarantees, and analytical examples in `arXiv:2604.26933` are formalized in `Papers.arxiv_2604_26933` and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical benchmark experiments on the `dysts` library and numerical PDE simulations in Section 3 are outside the scope of formal deductive proof; the analytical theorems and formulas in Sections 2, 3.1, 3.2, 3.3, Appendix A, and Appendix B are formalized in full.

## Module Map

- [`Papers/arxiv-2604.26933.lean`](Papers/arxiv_2604_26933/): top-level umbrella module re-exporting all submodules below.
- [`Papers/arxiv-2604.26933/LyapunovAbsorbing.lean`](Papers/arxiv_2604_26933/LyapunovAbsorbing.lean): Section 2.1 (Theorem 2.1, (2.3), Theorem 2.2, Remark 2.1) — trajectory uniform boundedness under nonpositive Lyapunov dissipation, compact absorbing sets via $C^1$ coercive Lyapunov functions and exponential Grönwall decay, and nonnegative shift normalization.
- [`Papers/arxiv-2604.26933/PolynomialSOS.lean`](Papers/arxiv_2604_26933/PolynomialSOS.lean): Section 2.2 ((2.6), (2.7), Remark 2.2) — polynomial Lyapunov optimization, bounded-degree sum-of-squares relaxation, compact absorbing sublevel sets, and vanishing of the leading homogeneous Lie derivative for even-degree systems (lossless nonlinearities).
- [`Papers/arxiv-2604.26933/DataDrivenDiscovery.lean`](Papers/arxiv_2604_26933/DataDrivenDiscovery.lean): Section 2.3 ((2.1), (2.8), (2.9), (2.10)) — polynomial basis dimension counts, rank-free generator EDMD weighted least squares via the Moore–Penrose pseudoinverse, exact noiseless generator recovery, constrained data-driven Lyapunov discovery, and unconditional feasibility of the penalized formulation.
- [`Papers/arxiv-2604.26933/SilasAlgorithm.lean`](Papers/arxiv_2604_26933/SilasAlgorithm.lean): Section 2.4 ((2.11), Theorem 2.3, Algorithm 1) — joint nonconvex optimization objective and feasibility, coercivity and closedness of the feasible set, global minimum attainment, uniform trajectory boundedness and absorbing-set certification for every feasible tuple, and inductive feasibility/monotonicity of the block-coordinate SILAS algorithm.
- [`Papers/arxiv-2604.26933/CubicExample.lean`](Papers/arxiv_2604_26933/CubicExample.lean): Section 3.1 and Appendix A ((3.1), (3.2)) — equilibrium classification of the planar cubic system, quartic Lyapunov absorbing set (Proposition A.1), explicit disproof of the claimed threshold $b = 15$ and any $b \le 33$ with sharp integer repair $b = 34$ and degree-3 SOS certificate $b = 64$ (Remark A.1), and nonexistence of a coercive quadratic Lyapunov function (Proposition A.2).
- [`Papers/arxiv-2604.26933/DataScaling.lean`](Papers/arxiv_2604_26933/DataScaling.lean): Section 3.2.2 — invertibility of the diagonal scaling matrix $\Lambda_0$ and $\Lambda = c \Lambda_0$ and bijective mapping of $[-1, 1]^n$ onto the 25%-buffered coordinatewise bounding box.
- [`Papers/arxiv-2604.26933/ReactionDiffusionPDE.lean`](Papers/arxiv_2604_26933/ReactionDiffusionPDE.lean): Section 3.3 and Appendix B ((3.3)) — Fréchet differentiability and coercivity of the shifted quadratic Lyapunov functional on $L^2(-1, 1) \times L^2(-1, 1)$, integration by parts and Dirichlet Wirtinger inequality on $H^2(-1, 1)$, and existence of a uniform infinite-dimensional absorbing ellipsoid.
- [Formalization Notes](#formalization-notes): formalization notes and counterexamples for the sublevel constant $b = 15$ in Section 3.1 and Remark A.1.

## Formalization Notes

Source version: `arXiv:2604.26933v1` (`main.tex` and included sections).

### 1. Absorbing-Set Sublevel Constant for the Quartic Lyapunov Function in Section 3.1 and Remark A.1

- **Compiled source location**:
  - `sections/03-numerics.tex`, Section 3.1 (line 21):
    *"For example, the quartic polynomial Lyapunov function $v(x_1, x_2) = x_1^2 + x_2^2 + \frac{1}{3}(x_1^4 + x_1^3 x_2 - x_1 x_2^3 + x_2^4)$ is coercive and satisfies the Lyapunov inequality (2.4) with $\alpha = 1$ and $b = 15$."*
  - `sections/appendix-A.tex`, Appendix A (Remark A.1, lines 12–14):
    *"We do not determine the value of $b$ for brevity, but one can verify that $b = 15$ works using the SOS optimization techniques described in Section 2.2."*

- **Discrepancy**:
  While Proposition A.1 (`sections/appendix-A.tex`, lines 4–11) is valid for sufficiently large $b \ge 0$, the specific constant $b = 15$ (and in fact any $b \le 33$) does not satisfy the pointwise Lyapunov inequality
  $$b - v(x_1, x_2) - \langle f^*(x_1, x_2), \nabla v(x_1, x_2) \rangle \ge 0 \quad \forall (x_1, x_2) \in \mathbb{R}^2$$
  for $\alpha = 1$, and consequently does not admit a degree-3 sum-of-squares certificate in problem (2.7).

- **Counterexamples and sharp repair in Lean (`Papers/arxiv-2604.26933/CubicExample.lean`)**:
  - At $(x_1, x_2) = (0, 2)$, direct evaluation gives $v(0, 2) = \frac{28}{3}$ and $\langle f^*(0, 2), \nabla v(0, 2) \rangle = \frac{40}{3}$, so
    $$15 - v(0, 2) - \langle f^*(0, 2), \nabla v(0, 2) \rangle = -\frac{23}{3} < 0.$$
    Formalized in `eval_lyapunov_quartic_15_at_0_2`, `not_lyapunov_ineq_quartic_15`, `not_isFeasibleLyapNonneg_quartic_15`, and `not_isFeasibleLyapSOS_quartic_15`.
  - At $(x_1, x_2) = (-12/5, 1/2)$, direct evaluation gives
    $$v\!\left(-\frac{12}{5}, \frac{1}{2}\right) + \left\langle f^*\!\left(-\frac{12}{5}, \frac{1}{2}\right), \nabla v\!\left(-\frac{12}{5}, \frac{1}{2}\right) \right\rangle = \frac{100635719}{3000000} \approx 33.545 > 33,$$
    ruling out every threshold $b \le 33$ (`eval_quarticLyapPoly_plus_lieDeriv_at_counterexample`, `not_lyapunov_ineq_quartic_le_33`, `not_isFeasibleLyapNonneg_quartic_le_33`, `not_isFeasibleLyapSOS_quartic_le_33`).
  - **Sharp repair**: Proposition A.1 is proved unconditionally for sufficiently large $b \ge 0$ (`exists_isFeasibleLyapNonneg_quartic`, `exists_absorbingSet_quartic`). Explicitly, $b = 34$ is the smallest integer threshold satisfying the pointwise Lyapunov inequality for $\alpha = 1$ (`lyapunov_ineq_quartic_34`, `isFeasibleLyapNonneg_quartic_34`, `isAbsorbingSet_quartic_34`), and $b = 64$ admits an explicit degree-3 sum-of-squares certificate (`isBoundedDegreeSOS_quartic_64`, `isFeasibleLyapSOS_quartic_64`, `isAbsorbingSet_quartic_64`).
