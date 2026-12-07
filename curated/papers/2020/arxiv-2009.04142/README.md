# Formalization of `arXiv:2009.04142v1`

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source `main.tex` for `arXiv:2009.04142v1` (Lindenbaum, Sagiv, Mishne, and Talmon, 2020). All repairs and counterexamples are proved under standard Lean axioms.

### 1. Matrix dimension label in linear MLE (`eq:ml_preO`, `main.tex:248`)

- **Statement in source**: Following Eq. `eq:ml_preO`, the text describes $\langle B, C \rangle = \sum_{i,j} B_{i,j} C_{i,j}$ as the Frobenius inner product on $M_{D,d}(\mathbb{R})$, although the arguments $AX(\omega)$ and $Y$ in Eq. `eq:ml_preO` are $D \times N$ matrices in $M_{D,N}(\mathbb{R})$.
- **Resolution**: In [`LinearMLE.lean`](Papers/arxiv_2009_04142/LinearMLE.lean), `trajectoryMatrix`, `centeredTrajectoryMatrix`, `gaussianNegLogLik`, and `linearRayCosineSq` are typed on `Matrix (Fin D) (Fin N) ℝ` (with $A \in M_{D,d}(\mathbb{R})$ and $X \in M_{d,N}(\mathbb{R})$).

### 2. Conflation of $\operatorname{Tr}(KH)$ and $\|KH\|_F^2$ (`eq:omega_mid`, `eq:w_ml`, `main.tex:301, 310, 314`)

- **Statement in source**: Eq. `eq:phi2ker` (`main.tex:290`, Appendix `ap:phi2ker`, `main.tex:735-748`) derives $\|\bar{\Phi}\|_F^2 = \operatorname{Tr}(K^y H)$ and $\|\bar{\Psi}(\omega)\|_F^2 = \operatorname{Tr}(K^x(\omega) H)$. Eq. `eq:omega_mid` (`main.tex:301`, which also writes $K^y(\omega)$ though $y$ does not depend on $\omega$) and Eq. `eq:w_ml` (`main.tex:310`) rewrite those denominators as $\|K^x(\omega) H\|_F^2 \|K^y H\|_F^2$ (`main.tex:314` similarly writes $\|K^x(\omega)\|_F^2$).
- **Counterexample & mathematical identity**: In general, $\operatorname{Tr}(K H) \neq \|K H\|_F^2$, even for symmetric $2 \times 2$ unit-diagonal kernels; for symmetric $K$, $\|K H\|_F^2 = \operatorname{Tr}(K H K)$ (`frobenius_norm_sq_mul_consensus_eq_trace_square`). The concrete counterexample `K = Matrix.of ![![1, 1/2], ![1/2, 1]]` is verified in `not_trace_mul_H_eq_frobenius_norm_sq` in [`KernelHSIC.lean`](Papers/arxiv_2009_04142/KernelHSIC.lean).

### 3. Single-sided vs. doubly-centered normalization in `kernelScore` (`eq:score`, `eq:opt_prob`, `lem:degeneracy`, `ap:normpf`, `main.tex:340, 396, 441-444, 749-765`)

- **Statement in source**: Eq. `eq:score` (`main.tex:340`; similarly `eq:opt_prob` writes $\|K^x H(\omega)\|_F$) defines $s(\omega) = \operatorname{Tr}(K^x(\omega) H K^y H) / (\|K^x(\omega) H\|_F \|K^y H\|_F)$. Appendix `ap:normpf` (`main.tex:751`) rewrites this as $\langle K^x(\omega) H / \|K^x(\omega) H\|_F,\, K^y H / \|K^y H\|_F \rangle_F$, and Lemma `lem:degeneracy` (`main.tex:441-444`) asserts $s(\omega^*) = 1 = \max_{\omega \in \Omega} s(\omega)$ whenever $y(t) = G(x(t; \omega^*))$ for an $\ell^2$ isometry $G$.
- **Note**: For real matrices, $\operatorname{Tr}(A B) = \langle A^\top, B \rangle_F$, and $(K^x H)^\top = H K^x \neq K^x H$ unless all row sums of symmetric $K^x$ are equal. The exact Frobenius inner product identity is $\operatorname{Tr}(K^x H K^y H) = \langle H K^x H, H K^y H \rangle_F$ (`hsic_eq_inner_doublyCentered`). Because $\|K H\|_F^2 = \|H K H\|_F^2 + \|(I - H) K H\|_F^2$ (`frobenius_norm_sq_mul_consensus_decomp`), `kernelScore K K = 1` holds (for symmetric $K$ with $H K H \neq 0$) iff all row sums of $K$ coincide (`kernelScore_self_eq_one_iff_const_rowSum`). Consequently, `kernelScore` generally satisfies `kernelScore K* K* < 1` and need not be maximized at $\omega^*$.
- **Counterexample and formalization**: In [`Identifiability.lean`](Papers/arxiv_2009_04142/Identifiability.lean), `erratum_literal_kernelScore_lt_one_and_not_maximized` proves on `x* = ![0, 1/10, 10]` and `x' = ![0, 2/5, 10]` in $\mathbb{R}^1$ ($\varepsilon = 1$, $G = \mathrm{id}$) that `kernelScore K* K* < 1` and `kernelScore K* K* < kernelScore K' K*`. Defining the doubly-centered CKA score `ckaScore` in [`KernelHSIC.lean`](Papers/arxiv_2009_04142/KernelHSIC.lean) recovers `ckaScore(ω*) = 1` and the global bound `ckaScore ≤ 1` (`ckaScore_isometry_opt_eq_one`). (The linear Gram baseline `eq:lin2` at `main.tex:518` uses the same single-sided $G^x H$ denominator and is formalized literally as `linearBaselineScore2`.)

### 4. Scale normalization, bandwidth, and norm-matching hypotheses in `lem:degeneracy` (`main.tex:441-444, 749-765`)

- **Statement in source**: Lemma `lem:degeneracy` (`main.tex:441-444`) asserts that $s(\omega) = 1$ precisely when $x(\omega) = T x(\omega^*)$ for an $\ell^2(\mathbb{R}^d)$ isometry $T$, without requiring fixed equal bandwidths ($\varepsilon_x = \varepsilon_y > 0$) or matched centered kernel norms, and writes $y(t) = G(t)$ (`main.tex:442`, intended $y(t) = G(x(t; \omega^*))$) and $\ell^2(\mathbb{R}^d \to \mathbb{R}^d)$ (`main.tex:764`).
- **Note**: Normalized equality $\langle A, B \rangle_F / (\|A\|_F \|B\|_F) = 1$ characterizes $B = c A$ for some $c > 0$ (`matrix_inner_div_norm_mul_eq_one_iff`), rather than $B = A$. For symmetric unit-diagonal Gram matrices, `ckaScore K₁ K₂ = 1` holds iff $K_1 = c K_2 + (1 - c) J$ for some $c > 0$ (`ckaScore_eq_one_iff_affineKernel`), which allows non-isometric trajectories when $c \neq 1$.
- **Counterexample and formalization**:
  - `erratum_fin_two_nonisometric_score_eq_one` ([`Identifiability.lean`](Papers/arxiv_2009_04142/Identifiability.lean)): for $N = 2$ in $\mathbb{R}^1$, `x* = ![0, 1]` and `x' = ![0, 2]` with $\varepsilon = 1$ are non-congruent yet satisfy both `kernelScore = 1` and `ckaScore = 1`.
  - `erratum_fin_three_ckaScore_eq_one_nonisometric` ([`Identifiability.lean`](Papers/arxiv_2009_04142/Identifiability.lean)): for $N = 3$ in $\mathbb{R}^2$, an explicit non-congruent triangle `x'` yields $K' = \frac{1}{2} K^* + \frac{1}{2} J$ and achieves `ckaScore = 1`.
  - Under the adaptive max-min bandwidth `maxMinBandwidth` (`eq:MaxMin`, `main.tex:374`), positive similarity scalings $\alpha \cdot T(x^*)$ ($\alpha > 0$) also achieve `ckaScore = 1` (`ckaScore_maxMinBandwidth_similarity`).
  - With constant equal bandwidth $\varepsilon_x = \varepsilon_y > 0$ and the explicit norm-matching hypothesis $\|H K^x(z) H\|_F = \|H K^y H\|_F \neq 0$, `ckaScore = 1` characterizes finite Euclidean congruence (`ckaScore_isometry_eq_one_iff_isometry_of_norm_eq`), which extends to a global affine Euclidean isometry (`congruent_iff_exists_affineIsometryEquiv`).

### 5. Double pendulum Lagrangian and fourth vector-field component (`main.tex:466, 775`)

- **Statement in source**: The double pendulum equation at `main.tex:466` writes only the kinetic energy $T$ as $L$, omitting the gravitational potential energy term $V = -(m_1 + m_2) g l_1 \cos \theta_1 - m_2 g l_2 \cos \theta_2$ from $L = T - V$, even though gravitational acceleration $g$ appears in the Euler–Lagrange equations of Appendix `ap:double` (`main.tex:778-779`). In `main.tex:775`, the fourth component of the vector field prints $g_1(\vec{\theta})$ twice instead of $( \theta_3, \theta_4, g_1(\vec{\theta}), g_2(\vec{\theta}) )^\top$.
- **Resolution**: [`DynamicalModels.lean`](Papers/arxiv_2009_04142/DynamicalModels.lean) names the kinetic expression `doublePendulumKineticLagrangian` and uses `doublePendulumAccel₂` ($g_2$) in the fourth component of `doublePendulumField`.

### 6. Partial-observation Lorenz Legendre embedding (`eq:partialy`, `main.tex:681`)

- **Statement in source**: Eq. `eq:partialy` (`main.tex:681`) writes $y_{\mathrm{partial}}(t) = u_1 x_1(t) + u_2 x_2(t) + u_4 x_1(t)^2 + u_4 x_2(t)^2$, repeating $u_4$ on $x_2(t)^2$, whereas Eq. `eq:lorenz_high` (`main.tex:625`) pairs $x_1(t)^2$ with $u_4$ and $x_2(t)^2$ with $u_5$.
- **Resolution**: [`DynamicalModels.lean`](Papers/arxiv_2009_04142/DynamicalModels.lean) pairs $x_1^2$ with `legendreGridVec 4` and $x_2^2$ with `legendreGridVec 5` in `lorenzPartialObs`.

## Source & Attribution

- **Title**: *Kernel-based parameter estimation of dynamical systems with unknown observation functions*
- **Author(s)**: Ofir Lindenbaum, Amir Sagiv, Gal Mishne, Ronen Talmon
- **Copyright**: Copyright © 2020 Ofir Lindenbaum, Amir Sagiv, Gal Mishne, Ronen Talmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.04142 (`arXiv:2009.04142v1`); DOI: https://doi.org/10.1063/5.0044529; arXiv stat.ML (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, identities, optimization reductions, identifiability/degeneracy results, and concrete ODE/embedding models in `main.tex` (`arXiv:2009.04142v1`), isolated inside `namespace Papers.arxiv_2009_04142`. All theorems are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no custom axioms, and no imported megatheorems.

Scope note: Numerical experiments (Runge–Kutta ODE integrations, Monte Carlo trials, interior-point optimizer trajectories, and empirical box plots in Section 5) are outside the scope of deductive formalization; all mathematical definitions, error metrics, baseline scores, dynamical equations, and Legendre embeddings supporting those experiments are formalized.

## Module Structure

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| [`LinearMLE.lean`](Papers/arxiv_2009_04142/LinearMLE.lean) | Sec. 2, Sec. 3.1 | `IsAutonomousODESolution`, `centeredTrajectoryMatrix` (translation invariance via `Matrix.consensusProjMatrix`), `gaussianNegLogLik_le_iff_frobenius_norm_sq_le`, `frobenius_scale_opt_isLeast`, `linearMLE_ray_le_iff_cosineSq_le` |
| [`KernelHSIC.lean`](Papers/arxiv_2009_04142/KernelHSIC.lean) | Sec. 3.2, App. A, Sec. 4.1–4.2 | `sum_norm_sq_centeredFeature_eq_trace_gram_mul_consensus`, `frobenius_norm_sq_crossCovariance_eq_hsic`, `not_trace_mul_H_eq_frobenius_norm_sq`, `hsic_eq_inner_doublyCentered`, `frobenius_norm_sq_mul_consensus_decomp`, `abs_ckaScore_le_one`, `gaussianGram_maxMinBandwidth_smul`, `expected_grid_dist_eq_quarter`, `not_convexOn_reparametrized_strictConvex` |
| [`Identifiability.lean`](Papers/arxiv_2009_04142/Identifiability.lean) | Sec. 4.3 (`lem:degeneracy`), App. B | `inner_eq_one_iff_eq_of_norm_eq_one`, `eq_const_of_consensusProj_mul_eq_zero`, `ckaScore_eq_one_iff_affineKernel`, `congruent_iff_exists_affineIsometryEquiv`, `ckaScore_isometry_opt_eq_one`, `ckaScore_isometry_eq_one_iff_isometry_of_norm_eq`, `ckaScore_maxMinBandwidth_similarity`, literal-score counterexamples |
| [`DynamicalModels.lean`](Papers/arxiv_2009_04142/DynamicalModels.lean) | Sec. 5, App. C | `estimationError`, `predictionError`, `linearBaselineScore1`, `linearBaselineScore2`, `isAutonomousODESolution_expDecay`, `tendsto_dist_expDecayTraj`, `doublePendulumField_mass_scale_invariant`, `doublePendulumCartesian_rod_lengths`, `lorenzField_convective_equilibrium`, `lorenzPolyObs`, `lorenzPartialObs`, `harmonicOscillator_endToEnd_cka_instantiation` |

## Upstream Canonical Carriers

The formalization builds directly on canonical shared types and lemmas:
- `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `AffineIsometryEquiv ℝ E E`, `IsometryEquiv E E`, `Isometry` (`Mathlib.Analysis.Normed.Affine.Isometry`)
- `Congruent` (`Mathlib.Topology.MetricSpace.Congruence`)
- `Matrix.Norms.Frobenius` and `Matrix.frobeniusInnerProductSpace` (`Mathlib.Analysis.Matrix.Normed`, `TauCeti.Analysis.Matrix.Frobenius`)
- `Matrix.consensusProjMatrix` (`PaperLib.LinearAlgebra.Matrix.ConsensusProjection`)
- `Polynomial.legendre` (`PaperLib.RingTheory.OrthogonalPolynomial.Legendre`)
- `intervalIntegral`, `HasDerivAt` (`Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`, `Mathlib.Analysis.Calculus.Deriv.Basic`)
