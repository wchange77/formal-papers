# An Adaptive Symplectic Proximal Point Algorithm (`arXiv:2610.02963`)

## Formalization Notes

The notes below record two minor mathematical discrepancies identified in the compiled source `Manuscript.tex` (`arXiv:2610.02963`), along with compiling Lean counterexamples in [`Errata.lean`](Papers/arxiv_2610_02963/Errata.lean) and verified repairs in [`WeakAux.lean`](Papers/arxiv_2610_02963/WeakAux.lean) and [`StrongMonotone.lean`](Papers/arxiv_2610_02963/StrongMonotone.lean).

### 1. Missing Monotonicity Hypothesis in Proposition A.1 (Cauchy Condensation Test)

- **Source location**: `Manuscript.tex` (`arXiv:2610.02963`), Appendix A, Proposition A.1 (lines 633–635).
- **Note**: Proposition A.1 states that for any nonnegative sequence $\{a_k\}$, $\sum_{k=0}^\infty a_k < +\infty$ if and only if $\sum_{k=0}^\infty 2^k a_{2^k} < +\infty$, omitting the standard hypothesis that $\{a_k\}$ is nonincreasing (`Antitone a`). Without monotonicity, both implications fail for nonnegative real sequences:
  1. Taking $a_k = 0$ when $k$ is a power of $2$ and $a_k = 1$ otherwise yields a nonnegative sequence with $\sum_{k=0}^\infty 2^k a_{2^k} = 0 < +\infty$ while $\sum_{k=0}^\infty a_k = +\infty$.
  2. Taking $a_{2^n} = 2^{-n}$ and $a_k = 0$ when $k$ is not a power of $2$ yields a nonnegative sequence with $\sum_{k=0}^\infty a_k = \sum_{n=0}^\infty 2^{-n} < +\infty$ while $\sum_{k=0}^\infty 2^k a_{2^k} = \sum_{n=0}^\infty 1 = +\infty$.
- **Lean counterexamples**: [`not_summable_of_summable_condensed_counterexample`](Papers/arxiv_2610_02963/Errata.lean#L75-L104) and [`summable_of_not_summable_condensed_counterexample`](Papers/arxiv_2610_02963/Errata.lean#L109-L157) in [`Errata.lean`](Papers/arxiv_2610_02963/Errata.lean).
- **Amended formalization**: [`cauchy_condensation_iff`](Papers/arxiv_2610_02963/WeakAux.lean#L145-L147) in [`WeakAux.lean`](Papers/arxiv_2610_02963/WeakAux.lean) adds `(ha_anti : Antitone a)`. Note that when Proposition A.1 is applied in Appendix A (Case 1 of Theorem A.6, lines 749–751), the sequence $b_k = 1 / \varphi_k$ ($k \ge 1$) is indeed antitone because $\varphi_{k+1} \ge \varphi_k + 1$, so [`tendsto_natCast_div_asppaPhi_zero_of_summable`](Papers/arxiv_2610_02963/WeakAux.lean#L151-L221) and Theorem A.6 hold unconditionally.

### 2. Omitted `- 2` in an Intermediate Branch Test in the Proof of the Strong-Monotonicity Theorem

- **Source location**: `Manuscript.tex` (`arXiv:2610.02963`), Section 3.2, proof of the strong-monotonicity convergence theorem (lines 473 and 478–486).
- **Note**: On line 473, the proof defines
  $$h_2(\sigma) = \frac{2(1 - \alpha)(r - 1 - c) + \bigl(r^2 - r - 2 - 2(r + 1)c\bigr)\sigma}{2 r^2},$$
  and then on line 478 states that if $r^2 - r - 2(r + 1)c \ge 0$ (omitting `- 2`), then $h_2(\sigma) \ge 0$ holds for all $\sigma > 0$, accordingly dropping the third upper bound $-\frac{2(1 - \alpha)(r - 1 - c)}{r^2 - r - 2 - 2(r + 1)c}$ in the branch on lines 483–486. Whenever $0 \le r^2 - r - 2(r + 1)c < 2$, the linear coefficient $r^2 - r - 2 - 2(r + 1)c$ is strictly negative, so $h_2(\sigma)$ becomes negative for sufficiently large $\sigma > 0$, even under the stated upper bound $\sigma \le \min\bigl\{\frac{2\mu + \mu^2}{r}, \frac{2(1 - \alpha)(r - 1 - c)}{1 + (r + 1)c}\bigr\}$.
  For example, on $A(x) = 10 x$ in $\mathbb{R}^2$ (maximally monotone and $10$-strongly monotone) with $(r, c, \alpha, \mu, \sigma) = (3/2, 1/10, 0, 10, 16/25)$, every standing assumption and the branch test $r^2 - r - 2(r + 1)c = 1/4 \ge 0$ and $\sigma = 16/25 \le \min\{80, 16/25\}$ hold, yet $h_2(\sigma) = -16/225 < 0$. (In addition, line 473 prints $r^2 - r - 2 - 2(r + 1)c$ instead of the exact algebraic coefficient $2 r^2 - r - 2 - 2(r + 1)c$ obtained from the quadratic expansion [`asppaStepQuad_eval_linear_growth`](Papers/arxiv_2610_02963/StrongMonotone.lean#L144-L186), for which $2 r^2 - r - 2 - 2(r + 1)c > -r$ holds uniformly without a branch split.)
- **Lean counterexample**: [`theorem36_branch_condition_counterexample`](Papers/arxiv_2610_02963/Errata.lean#L172-L201) in [`Errata.lean`](Papers/arxiv_2610_02963/Errata.lean).
- **Status of the main theorem**: The theorem statement itself (Section 3.2, lines 440–447) remains completely true as stated, because sufficiently small $\sigma > 0$ makes $h_2(\sigma) > 0$ regardless of the sign of $r^2 - r - 2 - 2(r + 1)c$; it is proved in full in [`exists_pos_asppaPhi_succ_ge`](Papers/arxiv_2610_02963/StrongMonotone.lean#L211-L343) and [`isLittleO_norm_asppaA_succ_sq_inv_asppaPhi_sq`](Papers/arxiv_2610_02963/StrongMonotone.lean#L428-L443) in [`StrongMonotone.lean`](Papers/arxiv_2610_02963/StrongMonotone.lean).

## Source & Attribution

- **Title**: *An Adaptive Symplectic Proximal Point Algorithm: Faster Convergence and Improved Numerical Performance*
- **Author(s)**: Yi Zhang
- **Copyright**: Copyright © 2026 Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02963 (`arXiv:2610.02963`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Yi Zhang's paper on the Adaptive Symplectic Proximal Point Algorithm (ASPPA) for solving the monotone inclusion problem

$$0 \in A(x^*)$$

for a maximally monotone set-valued operator $A : H \to 2^H$ on a real Hilbert space $H$. All definitions, lemmas, propositions, theorems, corollaries, and optimization model equivalences in Sections 1–4 and Appendix A of `Manuscript.tex` are formalized inside namespace `Papers.arxiv_2610_02963` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two source discrepancies noted during formalization (a missing `Antitone` hypothesis in Proposition A.1 and an omitted `- 2` in an intermediate branch test in the proof of the strong-monotonicity theorem) are documented with compiling Lean counterexamples and repaired proofs in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2610_02963/Errata.lean). Empirical numerical experiments and convergence plots (Section 4, Figures 1–5) and passing historical remarks in Section 1 are outside the scope of theorem formalization, whereas all mathematical optimization models and reformulations from Section 4 are formalized.

## Module Structure

| Module | Paper Section / Labels | Main Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2610_02963.Defs`](Papers/arxiv_2610_02963/Defs.lean) | Sec. 1–2, Sec. 3.1 (`\label{lem:proper}`, Eq. (3.1)), `\label{eq:zdiff}` | Adaptive quadratic step equation, `asppaX`/`asppaZ`/`asppaPhi`/`asppaA`/`asppaHalted`, loop-break semantics at $a_{k+1} = 0$, graph inclusion $a_k \in A(x_k)$, parameter growth $\varphi_{k+1} \ge \varphi_k + 1$, and well-definedness. |
| [`Papers.arxiv_2610_02963.ConvergenceRate`](Papers/arxiv_2610_02963/ConvergenceRate.lean) | Sec. 3.2 | Discrete Lyapunov energy `asppaLyapunov`, three-term nonnegativity, unconditional step-decay bound, last-iterate $O(1/\varphi_k^2)$ and $O(1/k^2)$ bounds on $\|a_k\|^2$, strong convergence $a_k \to 0$, summability for $\alpha \in (0, 1)$, and $\liminf_{k \to \infty} k^2 \|a_k\|^2 = 0$. |
| [`Papers.arxiv_2610_02963.StrongMonotone`](Papers/arxiv_2610_02963/StrongMonotone.lean) | Sec. 3.2 (strong monotonicity theorem), Sec. 4.1, Sec. 4.2 | Unique zero, exponential parameter growth $\varphi_{k+1} \ge (1 + \sigma) \varphi_k + 1$, geometric residual decay and $\|a_{k+1}\|^2 = o(1/\varphi_k^2)$, regularized Gram operator $\mu(M M^\top + I)$, Park–Ryu resolvent contraction $T$, LASSO Fenchel saddle equivalence, and infinite-dimensional/matrix witnesses. |
| [`Papers.arxiv_2610_02963.SplittingModels`](Papers/arxiv_2610_02963/SplittingModels.lean) | Sec. 4.2, Sec. 4.3 | Constrained ADMM-splitting equivalence for LASSO, Basis Pursuit primal problem, extended-real Lagrangian minimax saddle duality, saddle-point optimality characterization, and a $2 \times 3$ saddle-point witness. |
| [`Papers.arxiv_2610_02963.WeakAux`](Papers/arxiv_2610_02963/WeakAux.lean) | App. A (`\label{eq:sumbeta}`, Prop. A.1, Remark A.7) | `AsppaBetaSummable`, SPPA ($\varphi_k = k$) specialization, repaired Cauchy condensation test, ratio decay $k / \varphi_k \to 0$, shifted quasi-Fejér lemma, Opial's lemma in real Hilbert spaces, uniform boundedness of $\{z_k\}$, and Step 1 energy estimates. |
| [`Papers.arxiv_2610_02963.WeakConvergence`](Papers/arxiv_2610_02963/WeakConvergence.lean) | App. A (`\label{prop:nonexpansiveweak}`, `\label{eq:threepoint}`–`\label{eq:expand}`) | Weak convergence $\{x_k\} \rightharpoonup x^* \in \mathrm{zero}(A)$ and full rate $\lim_{k \to \infty} k^2 \|a_k\|^2 = 0$ under `AsppaBetaSummable` and $\alpha \in (0, 1)$, together with an infinite-dimensional $\ell^2(\mathbb{N})$ convex normal-cone witness. |
| [`Papers.arxiv_2610_02963.Errata`](Papers/arxiv_2610_02963/Errata.lean) | Prop. A.1, Sec. 3.2 proof lines 478–486 | Compiling Lean counterexamples documenting the source discrepancies in `## Formalization Notes`. |
| [`Papers.arxiv_2610_02963`](Papers/arxiv_2610_02963/) | Full paper umbrella | Re-exports all modules of the formalization. |
