# Local Convergence Analysis of Inexact Gauss–Newton Like Methods under Majorant Condition

Lean 4 formalization of O. P. Ferreira, M. L. N. Goncalves, and P. R. Oliveira, *Local convergence analysis of inexact Gauss-Newton like methods under majorant condition* (`arXiv:1008.1916v1`, 2010), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:1008.1916v1`).

### 1. Infinite Right Derivative at `0` in Proposition 5

- **Source location**: Section 1.1, Proposition 5 (`main.tex:163-170`).
- **Note**: For a general convex function $\varphi \colon [0, R) \to \mathbb{R}$ with $R > 0$, the right directional derivative $D^+\varphi(0) = \lim_{u \to 0^+} \frac{\varphi(u) - \varphi(0)}{u} = \inf_{u > 0} \frac{\varphi(u) - \varphi(0)}{u}$ can take the value $-\infty$, so it need not be finite in $\mathbb{R}$. For example, $\varphi(u) = -\sqrt{u}$ on $[0, 1)$ is continuous and convex with $\frac{\varphi(u) - \varphi(0)}{u} = -u^{-1/2} \to -\infty$ as $u \to 0^+$ (and in $\mathbb{R}$ with totalized `sInf`, `sInf` of an unbounded-below set evaluates to `0` rather than the limit).
- **Counterexample**: `Papers.arxiv_1008_1916.not_tendsto_real_secant_zero_neg_sqrt` in [`Papers/arxiv-1008.1916/ScalarMajorant.lean`](Papers/arxiv_1008_1916/ScalarMajorant.lean).
- **Formalization**: We state the unconditional limit in `EReal` (`Papers.arxiv_1008_1916.rightDerivZeroEReal`) and establish the finite $\mathbb{R}$-valued limit (`Papers.arxiv_1008_1916.tendsto_secant_zero_rightDerivZero` and `Papers.arxiv_1008_1916.tendsto_secant_zero_rightDerivZero_of_monotoneOn`) whenever the secant slopes are bounded below (or $\varphi$ is monotone on $[0, R)$, as holds for majorant derivatives $f'$ with $f'(0) = -1$ and $f'$ increasing).

### 2. Domain Restriction to `[0, ν)` and `(0, ν)` in Proposition 10

- **Source location**: Section 2.1, Proposition 10 (`main.tex:347-361`).
- **Note**: Item `(i)` states that $t \mapsto 1 / [1 - \beta(f'(t) + 1)]$ is increasing on $[0, R)$, and the second part states that $t \mapsto \frac{t f'(t) - f(t)}{t^2 [1 - \beta(f'(t) + 1)]}$ and $t \mapsto \frac{f'(t) + 1}{t [1 - \beta(f'(t) + 1)]}$ are increasing on $(0, R)$. When $\nu = \sup \{t \in [0, R) : \beta(f'(t) + 1) < 1\} < R$, the factor $1 - \beta(f'(t) + 1)$ vanishes at $t = \nu$ and becomes negative for $t \in (\nu, R)$, so all three functions change sign across $\nu$ and fail to be increasing on $[0, R)$ or $(0, R)$.
- **Counterexample**: `Papers.arxiv_1008_1916.not_monotoneOn_pr_incr101_on_Ico_R` in [`Papers/arxiv-1008.1916/ScalarMajorant.lean`](Papers/arxiv_1008_1916/ScalarMajorant.lean).
- **Formalization**: All three monotonicity conclusions are proved on the sharp domain $[0, \nu)$ and $(0, \nu)$ (`Papers.arxiv_1008_1916.monotoneOn_inv_one_sub_mul_add_one`, `Papers.arxiv_1008_1916.monotoneOn_majorantError_div_sq_mul_one_sub`, and `Papers.arxiv_1008_1916.monotoneOn_add_one_div_mul_one_sub`), which is the exact interval used in Proposition 11 and Section 2.3.

### 3. Non-Strict Perturbation Bound at `x = x_*` in Lemma 12

- **Source location**: Section 2.2, Lemma 12 (`main.tex:419-430`).
- **Note**: The second inequality is stated with a strict inequality
  $$\|F'(x)^\dagger - F'(x_*)^\dagger\| < \frac{\sqrt{2}\beta^2[f'(\|x - x_*\|) + 1]}{1 - \beta[f'(\|x - x_*\|) + 1]}$$
  for all $x \in \Omega$ satisfying $\|x - x_*\| < \min\{\nu, \kappa\}$. At $x = x_*$, both sides equal $0$ (because $f'(0) = -1$), so strict inequality fails at $x = x_*$.
- **Counterexample**: `Papers.arxiv_1008_1916.not_strict_lt_wdns_at_xStar` in [`Papers/arxiv-1008.1916/MajorantOperators.lean`](Papers/arxiv_1008_1916/MajorantOperators.lean).
- **Formalization**: We formalize the repaired non-strict bound `≤` in `Papers.arxiv_1008_1916.wdns_bounds` (note that strict inequality does hold on the punctured ball $0 < \|x - x_*\| < \min\{\nu, \kappa\}$, where Theorem 7 and Lemma 15 operate).

### 4. Analyticity Regularity Hypothesis in Theorem 18 and Corollary 21

- **Source location**: Section 3.2, Theorem 18 (`main.tex:739-785`) and Corollary 21 (`main.tex:851-889`).
- **Note**: Both statements assume only that $F \colon \Omega \to \mathbb{Y}$ is continuously differentiable ($C^1$) on $\Omega$ with finite $\gamma = \sup_{n > 1} \|F^{(n)}(x_*)/n!\|^{1/(n-1)}$, even though the proof (`main.tex:820-846`) applies Lemma 19, which requires $F$ to be analytic. Perturbing a quadratic map by a $C^\infty$ compactly supported bump function inside $B(0, r) \setminus \{0\}$ preserves all stated $C^1$ hypotheses (including closed range everywhere) and the Taylor coefficients at $x_* = 0$, while creating an extraneous zero where the iterates stall.
- **Counterexample**: `Papers.arxiv_1008_1916.not_smale_converges_of_contDiff` in [`Papers/arxiv-1008.1916/SmaleWitnesses.lean`](Papers/arxiv_1008_1916/SmaleWitnesses.lean).
- **Formalization**: We assume `AnalyticOnNhd 𝕜 F Ω` in `Papers.arxiv_1008_1916.smaleInexactGaussNewton_converges` and `Papers.arxiv_1008_1916.smaleGaussNewtonLike_converges` (and also drop the unstated assumption $B(x_*, 1/\gamma) \subseteq \Omega$ by intersecting with $\kappa$, so the theorem holds on every open neighborhood $\Omega$ of $x_*$).

## Source & Attribution

- **Title**: *Local convergence analysis of inexact Gauss-Newton like methods under majorant condition*
- **Author(s)**: O. P. Ferreira, M. L. N. Goncalves, P. R. Oliveira
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1008.1916 (`arXiv:1008.1916v1`); arXiv math.OC (2010)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical result in `main.tex` (`arXiv:1008.1916v1`) is formalized over real or complex complete Hilbert spaces (`RCLike 𝕜`, `InnerProductSpace 𝕜 X`, `CompleteSpace X`, `InnerProductSpace 𝕜 Y`, `CompleteSpace Y`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Bounded closed-range Moore–Penrose pseudoinverses, totalized operator condition numbers, normal-equation identities, and Banach / Wedin–Stewart perturbation bounds are self-contained in [`Papers/arxiv-1008.1916/MoorePenrosePerturbation.lean`](Papers/arxiv_1008_1916/MoorePenrosePerturbation.lean), built directly on `Mathlib` and `TauCeti`.
- Joint non-vacuity of the main theorems (`inexactGaussNewton_converges`, `lipschitzInexactGaussNewton_converges`, and `smaleInexactGaussNewton_converges`) is verified on concrete overdetermined nonlinear least-squares mappings `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)` with nonzero residual at the stationary point, strictly approximate normal operators, non-scalar preconditioners, and positive forcing parameters.
- Four minor statement discrepancies in `arXiv:1008.1916v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv-1008.1916.lean`](Papers/arxiv_1008_1916/): Root export module importing all submodules below.
- [`Papers/arxiv-1008.1916/MoorePenrosePerturbation.lean`](Papers/arxiv_1008_1916/MoorePenrosePerturbation.lean): Bounded closed-range Moore–Penrose pseudoinverse `moorePenrose`, totalized operator condition number `opCond`, normal-equation representation, Banach perturbation around the identity (Lemma 1), and closed-range persistence and Wedin–Stewart perturbation bounds (Lemmas 2–3), built directly on `Mathlib` and `TauCeti`.
- [`Papers/arxiv-1008.1916/ScalarMajorant.lean`](Papers/arxiv_1008_1916/ScalarMajorant.lean): Power series identity (Proposition 4), right directional derivatives and secant-slope monotonicity for convex scalar functions (Propositions 5 and 6), majorant radius constants `ν` and `ρ`, majorant quotient monotonicity (Propositions 9–11), and counterexamples `not_tendsto_real_secant_zero_neg_sqrt` and `not_monotoneOn_pr_incr101_on_Ico_R`.
- [`Papers/arxiv-1008.1916/MajorantOperators.lean`](Papers/arxiv_1008_1916/MajorantOperators.lean): Hilbert-space Banach and Wedin–Stewart Moore–Penrose perturbation lemmas (Lemmas 1–3), domain radius threshold `κ`, linearization error `E_F` (Eq. (7)), Gauss–Newton step `S_F` (Eq. (9)), operator–majorant bounds (Lemmas 12–14), and boundary counterexample `not_strict_lt_wdns_at_xStar`.
- [`Papers/arxiv-1008.1916/LocalConvergence.lean`](Papers/arxiv_1008_1916/LocalConvergence.lean): Inexact and exact-residual Gauss–Newton like iteration sequences (Eq. (3)), single-step well-definedness and error estimate (Lemma 15, Eq. (13)), main local linear–quadratic convergence theorem (Theorem 7, Eq. (4)), and exact-residual Gauss–Newton like corollary (Corollary 8, Eq. (5)).
- [`Papers/arxiv-1008.1916/Witnesses.lean`](Papers/arxiv_1008_1916/Witnesses.lean): Overdetermined real nonlinear least-squares witness (`exists_overdetermined_inexactGaussNewton_witness`) verifying joint satisfiability of all hypotheses of `inexactGaussNewton_converges`.
- [`Papers/arxiv-1008.1916/LipschitzConvergence.lean`](Papers/arxiv_1008_1916/LipschitzConvergence.lean): Local convergence theorem (Theorem 16, Eq. (15)), exact-residual corollary (Corollary 17, Eq. (16)), and overdetermined real witness under a Lipschitz derivative condition.
- [`Papers/arxiv-1008.1916/SmaleConvergence.lean`](Papers/arxiv_1008_1916/SmaleConvergence.lean): Smale's `γ` invariant (Eq. (17)), analytic second-derivative majorization (Lemma 19), second-derivative majorant criterion (Lemma 20, Eq. (19)), closed-form convergence radius `smaleRadius`, and repaired Smale-type local convergence theorem (Theorem 18, Eq. (18)) and corollary (Corollary 21).
- [`Papers/arxiv-1008.1916/SmaleWitnesses.lean`](Papers/arxiv_1008_1916/SmaleWitnesses.lean): Smooth bump counterexample (`not_smale_converges_of_contDiff`) showing why analyticity cannot be weakened to `C^1` or `C^∞`, and overdetermined analytic witness (`exists_overdetermined_smaleInexactGaussNewton_witness`).
