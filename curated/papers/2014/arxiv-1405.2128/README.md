# Variational Image Segmentation Model Coupled with Image Restoration Achievements (`arXiv:1405.2128v1`)

Lean 4 formalization of the mathematical results in Xiaohao Cai, *Variational Image Segmentation Model Coupled with Image Restoration Achievements* (`arXiv:1405.2128v1`). All declarations in `Papers/arxiv-1405.2128/` and the supporting library module `PaperLib/Analysis/Convex/BanachStrongConvex.lean` are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers all mathematical models, subproblem optimality formulas, algorithms, and theorems in Sections 2–4 and the Appendix of `VSM-IR.tex` (`arXiv:1405.2128v1`):

- **Section 2 & Theorem 1 (`thm:existence`)**: The continuous coupled variational segmentation model on bounded open domains $\Omega \subset \mathbb{R}^2$ using `MeasureTheory.Lp ℝ 2 (volume.restrict Ω)` and `TauCeti.totalVariationOn` (with energies valued in `EReal` so non-`BV(Ω)` partitions evaluate to `⊤`), Gaussian/Poisson/impulsive fidelities, the inpainting and vector-valued extensions, coercivity and strict/strong convexity in $g$, existence and uniqueness of the $g$-minimizer for finite-`BV` partitions (`Papers.arxiv_1405_2128.existsUnique_minimizer_generalEnergy` and its relaxed-simplex generalization `existsUnique_minimizer_generalEnergy_of_simplex`), proved via Banach strong-convexity minimization (`PaperLib.Analysis.Convex.BanachStrongConvex`), together with a concrete two-dimensional disk-partition witness on $(0, 1)^2$.
- **Section 3 (Algorithm 1 & Eqs. `(13)`–`(17)`)**: Exact optimality of the closed-form $c$-update Eq. `(14)` in both continuous (`continuousCUpdate_isUniqueMin`, for finite-`BV` partitions) and discrete (`discreteCUpdate_isUniqueMin`) settings, exact normal equations for the Gaussian $g$-subproblem (`discreteGaussian_normalEq_iff_isMinOn`) and unique closed-form Eq. `(13)` when $\omega \equiv 1$ (`sol_g_isUniqueMin_of_mask_one`), equivalence of the ADMM reformulation Eq. `(15)` with the discrete $u$-subproblem (`isMinOn_discreteEnergy_iff_admmObjective`), and covering of the pixel domain by the segmentation rule Eq. `(17)` (`iUnion_extractSegment_eq_univ`).
- **Section 4 (Theorems 2–4)**:
  - **Theorem 2 (`AM-mono`)**: Monotonicity inequalities and monotonic convergence of the energy along three-block alternating minimization sequences (`am_monotone_ineq_one`, `am_monotone_ineq_two`, `am_monotone_ineq_three`, `am_monotone_tendsto`).
  - **Theorem 3 (`AM-cong`)**: Unconditional partial minimality in $x$ and $z$ for convergent subsequences (`am_subseq_partial_min_x`, `am_subseq_partial_min_z`), unconditional full partial minimality when the whole sequence converges (`am_tendsto_isPartialMinimizer`), a counterexample to the literal $y$-block subsequence claim (`counterexample_am_cong_literal`, `not_am_cong_literal`), and the adjusted formulation assuming boundedness/cluster points of $z$ and uniqueness of the $z$-minimizer (`am_subseq_isPartialMinimizer_of_unique_z`, `am_subseq_isPartialMinimizer_of_bounded_unique_z`).
  - **Theorem 4 (`AM-cong-our`)**: Unconditional full-sequence convergence of Algorithm 1 to a partial minimizer (`am_alg_tendsto_isPartialMinimizer`), two counterexamples to the literal subsequence claim (`counterexample_am_cong_our_unbounded` and `counterexample_am_cong_our_nonconvex`), and two adjusted formulations (`am_alg_convergence_box` for compact intensity bounds and `am_alg_convergence_coercive` for coercive convex fidelity), together with concrete joint non-vacuity witnesses.

Section 5 (`VSM-IR.tex:528–986`) reports numerical image-segmentation experiments on synthetic and real-world images, and Section 6 (`VSM-IR.tex:988–1005`) provides concluding remarks; neither contains mathematical theorems. Three verified discrepancies in the compiled source (Eq. `(13)` under missing pixels, Theorem 3, and Theorem 4) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `PaperLib/Analysis/Convex/BanachStrongConvex.lean`: Reusable extended-real strong-convexity theory on real Banach spaces (`ConvexAnalysis.IsBanachStronglyConvexWith.existsUnique_isMinOn`).
- `Papers/arxiv-1405.2128/Defs.lean`: Continuous (`EReal`-valued for `BV(Ω)`) and discrete energy functionals, fidelities, total variation, simplex constraints, and alternating minimization predicates.
- `Papers/arxiv-1405.2128/Existence.lean`: Section 2 analysis, Theorem 1 (`thm:existence`), fidelity convexity/continuity, inpainting/vector reductions, and unit-square disk-partition witness.
- `Papers/arxiv-1405.2128/Algorithm.lean`: Section 3 closed-form updates (Eqs. `(13)`–`(14)`), missing-pixel counterexample for Eq. `(13)`, ADMM reformulation (Eqs. `(15)`–`(16)`), and segmentation extraction (Eq. `(17)`).
- `Papers/arxiv-1405.2128/AlternatingMin.lean`: Section 4 abstract three-block alternating minimization — Theorem 2 (`AM-mono`), unconditional parts, counterexample, and adjusted formulation for Theorem 3 (`AM-cong`).
- `Papers/arxiv-1405.2128/Convergence.lean`: Section 4 convergence analysis of Algorithm 1 (Theorem 4, `AM-cong-our`), counterexamples, adjusted formulations, and concrete non-vacuity witnesses.
- `Papers/arxiv-1405.2128.lean`: Public umbrella re-exporting all paper modules.

## Formalization Notes

This note records three mathematical discrepancies identified while formalizing Xiaohao Cai, *Variational Image Segmentation Model Coupled with Image Restoration Achievements* (`arXiv:1405.2128v1`, compiled source `VSM-IR.tex`), together with formal counterexamples (proved under standard Lean axioms) and adjusted formulations.

---

### 1. Closed-Form `g`-Update with Missing Pixels (Eq. `(13)`, `VSM-IR.tex:360–363`)

### Source Claim
For the Gaussian inpainting fidelity $\Phi(f, \mathcal{A}g) = \int_\Omega (f - \mathcal{A}g)^2 \omega \, dx$, Eq. `(13)` (`VSM-IR.tex:360–363`, paired with the Appendix norm bound at `VSM-IR.tex:1093–1094`) writes the minimizer $g$ for fixed $u_i, c_i$ as
$$g = (\mu \mathcal{A}^T \mathcal{A} + \lambda)^{-1}\!\left(\mu \mathcal{A}^T f + \lambda \sum_{i=1}^K c_i u_i\right)\omega.$$

### Discrepancy and Formal Counterexample
When $\omega \equiv 1$ (no missing pixels), Eq. `(13)` is exact. However, when missing pixels exist ($\omega \not\equiv 1$) and $\mathcal{A}$ couples observed and missing pixels, the first-order optimality condition for $\mu \|\sqrt{\omega}(f - \mathcal{A}g)\|_2^2 + \lambda \sum_i \|\sqrt{\omega u_i}(g - c_i)\|_2^2$ places the diagonal mask $W = \mathrm{diag}(\omega)$ inside the linear operator as $(\mu \mathcal{A}^T W \mathcal{A} + \lambda W) g = \mu \mathcal{A}^T W f + \lambda W \sum_i c_i u_i$. Neither the Appendix line-1093 inner-$\omega$ grouping $(\mu \mathcal{A}^T \mathcal{A} + \lambda I)^{-1}((\mu \mathcal{A}^T f + \lambda \sum_i c_i u_i) \odot \omega)$ (`solGEq13`) nor the post-multiplied grouping $((\mu \mathcal{A}^T \mathcal{A} + \lambda I)^{-1}(\mu \mathcal{A}^T f + \lambda \sum_i c_i u_i)) \odot \omega$ (`solGEq13Post`) solves this optimality condition in general.

In `Papers.arxiv_1405_2128.counterexample_sol_g_inpainting` (`Papers/arxiv-1405.2128/Algorithm.lean`), taking a multiphase ($K = 2$) instance within the standing $[0, 1]$ intensity range — $N = 2$, $\mu = \lambda = 1$, $f = (1, 0) \in [0, 1]^2$, $\omega = (1, 0)$, $u_1 = (1, 1)$, $u_2 = (0, 0)$, $c = (0, 1) \in [0, 1]^2$, and $\mathcal{A} = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$ — the inner-$\omega$ formula yields $g_{\mathrm{inner}} = (2/3, -1/3)$ with energy $8/9 + \mathrm{TV}(u)$ and the post-multiplied formula yields $g_{\mathrm{post}} = (1/3, 0)$ with energy $5/9 + \mathrm{TV}(u)$, whereas $g_{\mathrm{better}} = (0, 1) \in [0, 1]^2$ achieves energy $0 + \mathrm{TV}(u)$.

### Adjusted formulation
- For general nonnegative masks $\omega$, `Papers.arxiv_1405_2128.discreteGaussian_normalEq_iff_isMinOn` proves that $g^*$ minimizes the discrete Gaussian inpainting energy if and only if $(\mu \mathcal{A}^T W \mathcal{A} + \lambda W) g^* = \mu \mathcal{A}^T W f + \lambda W \sum_i c_i u_i$.
- For $\omega \equiv 1$, `Papers.arxiv_1405_2128.sol_g_isUniqueMin_of_mask_one` proves that $\mu \mathcal{A}^T \mathcal{A} + \lambda I$ is symmetric positive definite and Eq. `(13)` gives the unique global minimizer.

---

### 2. Subsequence Partial Minimality in Three-Block Alternating Minimization (Theorem 3, `VSM-IR.tex:485–504`, proof `VSM-IR.tex:1049–1080`)

### Source Claim
Theorem 3 (`VSM-IR.tex:485–504`) states that for closed sets $X \subset \mathbb{R}^{m_1}$, $Y \subset \mathbb{R}^{m_2}$, $Z \subset \mathbb{R}^{m_3}$ and a continuous, bounded-below function $E : X \times Y \times Z \to \mathbb{R}$, any cluster point $(x^*, y^*, z^*)$ of a convergent subsequence $(x^{(k_i)}, y^{(k_i)}, z^{(k_i)})$ generated by the three-block alternating minimization scheme Eq. `(18)` satisfies all three partial-minimality inequalities Eq. `(19)`.

### Discrepancy and Formal Counterexample
In the proof (`VSM-IR.tex:1062–1077`), the $x$- and $z$-inequalities pass to the limit cleanly, as does the $y$-inequality when the full sequence converges. For a mere convergent subsequence, however, the step
$$E(x^{(k_i)}, y^{(k_i)}, z^{(k_i)}) \le E(x^{(k_{i-1})}, y, z^{(k_{i-1}+1)})$$
involves the shifted iterate $z^{(k_{i-1}+1)}$, which need not converge to $z^*$ when the $z$-subproblem admits multiple minimizers.

In `Papers.arxiv_1405_2128.counterexample_am_cong_literal` and `not_am_cong_literal` (`Papers/arxiv-1405.2128/AlternatingMin.lean`), taking compact closed intervals $X = Y = Z = [0, 1] \subset \mathbb{R}^1$ and the continuous nonnegative energy $E(x, y, z) = \min(1, x^2 + (y - 1)^2 + z^2)$, the period-2 sequence alternating between $(0, 0, 0)$ and $(1, 0, 1)$ satisfies Eq. `(18)` at every step, its even subsequence converges to $(0, 0, 0)$, yet $E(0, 1, 0) = 0 < 1 = E(0, 0, 0)$, so $(0, 0, 0)$ fails the $y$-block partial-minimality inequality.

### Adjusted formulation
- Unconditionally, `am_subseq_partial_min_x` and `am_subseq_partial_min_z` establish the $x$- and $z$-block inequalities for every convergent subsequence, and `am_tendsto_isPartialMinimizer` establishes full partial minimality whenever the entire sequence converges.
- Assuming that $\{z^{(k_{i-1}+1)}\}$ has a cluster point in $Z$ (for instance when $\{z^{(k)}\}$ is bounded in $\mathbb{R}^{m_3}$) and that $z \mapsto E(x^*, y^*, z)$ has a unique minimizer on $Z$, `am_subseq_isPartialMinimizer_of_unique_z` and `am_subseq_isPartialMinimizer_of_bounded_unique_z` prove that $(x^*, y^*, z^*)$ satisfies all three inequalities of Eq. `(19)`.

---

### 3. Subsequence Existence and Partial Minimality for Algorithm 1 (Theorem 4, `VSM-IR.tex:514–521`, proof `VSM-IR.tex:1083–1102`)

### Source Claim
Theorem 4 (`VSM-IR.tex:514–521`) states that if $\mathcal{A}$ is continuous and $\Phi(f, \mathcal{A}g)$ is continuous and nonnegative in model `(11)`, then: (i) if $(u^{(k)}, g^{(k)}, c^{(k)}) \to (u^*, g^*, c^*)$, then $(u^*, g^*, c^*) \in \mathcal{O}$; and (ii) if the sequence does not converge, it must contain a convergent subsequence and every convergent subsequence converges to a partial minimizer in $\mathcal{O}$.

### Discrepancies and Formal Counterexamples
Part (i) holds unconditionally in the discrete finite-dimensional model (`Papers.arxiv_1405_2128.am_alg_tendsto_isPartialMinimizer`). Part (ii) fails as stated for two independent reasons:

1. **Unbounded iterates (circular boundedness proof in `VSM-IR.tex:1090–1098`)**: The proof bounds $c^{(k)}$ from $g^{(k)}$ via Eq. `(14)` and bounds $g^{(k)}$ from $c^{(k)}$ via Eq. `(13)`. Without either a compact intensity constraint on $c$ or coercivity of $\Phi$, the iterates can diverge even when $\Phi$ is smooth, strictly convex, and strictly positive, $\omega \equiv 1$, and Eq. `(14)` has strictly positive denominator. In `Papers.arxiv_1405_2128.counterexample_am_cong_our_unbounded` (`Papers/arxiv-1405.2128/Convergence.lean`), for $K = 1$, $N = 1$, $\mu = \lambda = 1$, $\omega \equiv 1$, $\mathcal{A} = I$, and $\Phi(g) = e^{-g_0}$, the unique Algorithm 1 iterates satisfy $g^{(k+1)}_0 = c^{(k+1)}_0 = c^{(k)}_0 + \frac{1}{2} e^{-c^{(k+1)}_0} \to +\infty$, admitting no convergent subsequence.
2. **Nonconvex $\Phi$ and non-partial-minimizer cluster points**: Because Theorem 4 only assumes continuity and nonnegativity (not convexity) of $\Phi$, the $g$-subproblem can have multiple minimizers, inheriting the three-block obstruction of Theorem 3. In `Papers.arxiv_1405_2128.counterexample_am_cong_our_nonconvex` (`Papers/arxiv-1405.2128/Convergence.lean`), for $K = 2$, $N = 2$, $\mu = 1$, $\lambda = 2$, $\omega \equiv 1$, $\mathcal{A} = I$, and the continuous nonnegative functional $\Phi(g) = \max(0,\, 4 - 2 g_0^2 - 2 g_1^2,\, 2 - 2 g_0^2 - 2(g_1 - 1)^2)$, a bounded period-2 Algorithm 1 sequence has its even subsequence converging to $(u_0, c_0, g_0) \notin \mathcal{O}$ (at $\tilde{c} = (-1, 1)$, the energy strictly decreases from $4$ to $2$).

### Adjusted formulations
Both obstructions are removed when $\omega \equiv 1$ and $\Phi$ is additionally convex (as already assumed in Theorem 1), so that the $g$-subproblem is strictly convex (`discreteEnergy_strictConvex_g`) and has a unique minimizer (`discreteEnergy_unique_min_g`):
- **Compact intensity range (`am_alg_convergence_box`)**: When $c$ is constrained to a compact set $C_{\mathrm{set}} \subset \mathbb{R}^K$ (such as $[0, 1]^K$, matching the intensity range of $f$ in Section 1), energy monotonicity and the quadratic segmentation term bound $g^{(k)}$ directly without circularity, guaranteeing a convergent subsequence and that every convergent subsequence converges to a partial minimizer in $\mathcal{O}$.
- **Unconstrained $c$ with coercive convex fidelity (`am_alg_convergence_coercive`)**: When $\mu > 0$, $\Phi$ is convex and coercive (e.g., Gaussian fidelity with injective $\mathcal{A}$), and $c^{(k+1)}$ uses the closed-form mean Eq. `(14)` on active phases while holding empty-phase means fixed, both $g^{(k)}$ and $c^{(k)}$ remain bounded, guaranteeing a convergent subsequence and that every convergent subsequence converges to a partial minimizer in $\mathcal{O}$.

## Source & Attribution

- **Title**: *Variational Image Segmentation Model Coupled with Image Restoration Achievements*
- **Author(s)**: Xiaohao Cai
- **Copyright**: Copyright © 2014 Xiaohao Cai (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1405.2128 (`arXiv:1405.2128v1`); arXiv cs.CV (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
