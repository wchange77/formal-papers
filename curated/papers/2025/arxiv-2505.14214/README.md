# Regularized Least Squares Learning with Heavy-Tailed Noise Is Minimax Optimal

Lean 4 formalization of Mattes Mollenhauer, Nicole Mücke, Dimitri Meunier, and Arthur Gretton,
*Regularized least squares learning with heavy-tailed noise is minimax optimal* (`arXiv:2505.14214v1`),
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Missing kernel qualification factor in Proposition 3.1 (`content.tex:660–708`, and bias bound `appendix.tex:346–348`)**:
   In `arXiv:2505.14214v1`, Proposition 3.1 and Appendix B.1.2 state the deterministic bias bound as
   $\lVert I_\pi f_\alpha - f_\star \rVert_{L^2(\pi)} \le R \alpha^{\min\{\nu, 1\}}$. By Lemma E.1
   (`appendix.tex:2158–2170`), however, the sharp bound over the
   spectrum $[0, \kappa^2]$ of $\mathcal{T}_\pi$ is
   $$\sup_{t \in [0, \kappa^2]} \frac{\alpha t^\nu}{t + \alpha} \le \max\{1, \kappa^{2(\nu - 1)}\}\, \alpha^{\min\{\nu, 1\}},$$
   and in the oversmooth regime $\nu > 1$ with $\kappa > 1$ the factor $\kappa^{2(\nu - 1)} > 1$
   cannot be omitted (unlike Proposition 4.3 in `appendix.tex:623–629, 678–679`, where this factor
   is included in $c_{13}$ and absorbed into $c$).

   - **Counterexample** (`Papers.arxiv_2505_14214.exists_counterexample_literal_prop_excess_risk_bound`
     in `Papers/arxiv-2505.14214/CapacityFree.lean`): Take $\mathcal{H} = \mathbb{R}$ over
     $\mathcal{X} = \mathrm{Unit}$ with reproducing evaluation $f \mapsto 2 f$, so $k((), ()) = 4$
     and $\kappa = 2$, covariate distribution $\pi = \delta_{()}$, noiseless observations ($\varepsilon = 0$,
     $\sigma = Q = 1/1000$, $q = 3$), and regression target $f_\star(()) = 16$. Then
     $\mathcal{T}_\pi = 4\,\mathrm{id}$, so $f_\star = \mathcal{T}_\pi^2(1) \in \Omega(2, 1)$
     ($\nu = 2 > 1$, $R = 1$). At $\alpha = 1$ and $\delta = 1/2$, for any $n$ large enough that
     $C_\kappa \log(6/\delta) \le \alpha\sqrt{n}$ and the variance term in Proposition 3.1 is strictly
     less than $1$, we have $\widehat{f}_1 = 32/5$ deterministically and
     $\lVert I_\pi \widehat{f}_1 - f_\star \rVert_{L^2(\pi)} = 16/5 = 3.2$, whereas the literal
     right-hand side with $R \alpha^{\min\{2, 1\}} = 1$ is strictly less than $2$, so the literal
     bound fails with probability $1$ (confidence $0 < 1 - \delta$).
   - **Formalization**: Multiply the bias term $R \alpha^{\min\{\nu, 1\}}$ by the qualification
     factor `qualFactor κ ν` ($1$ if $\nu \le 1$, and $\max\{1, \kappa^{2(\nu - 1)}\}$ if $\nu > 1$).
     This amended inequality is proved unconditionally in
     `Papers.arxiv_2505_14214.capacityFree_excess_risk_bound`, while the literal statement holds
     whenever $\nu \le 1 \lor \kappa \le 1$ (`Papers.arxiv_2505_14214.capacityFree_excess_risk_bound_exact`).
     The variance constant `diamondConst` (`appendix.tex:332–335`) requires no change because
     $R \cdot \mathrm{qualFactor}(\kappa, \nu) \le \max\{\lVert f_\star \rVert_\infty + R \kappa^{2\nu}, R\}$
     for all $\nu \ge 1/2$ and $\kappa \ge 0$.

## Source & Attribution

- **Title**: *Regularized least squares learning with heavy-tailed noise is minimax optimal*
- **Author(s)**: Mattes Mollenhauer, Nicole Mücke, Dimitri Meunier, Arthur Gretton
- **Copyright**: Copyright © 2025 Mattes Mollenhauer, Nicole Mücke, Dimitri Meunier, Arthur Gretton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14214 (`arXiv:2505.14214v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Boundary

Every mathematical definition, assumption, lemma, proposition, corollary, and proof in
`arXiv:2505.14214v1` (`content.tex` and `appendix.tex`) is formalized under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Shared Probability Foundations (`PaperLib`)**:
  - `PaperLib.Probability.Concentration.HilbertPinelis`: Pinelis–Sakhanenko (1986, Theorem 3)
    regularized hyperbolic-cosine moment inequalities, Pinelis (1994, Theorem 3.5) Hilbert-space
    Hoeffding inequality, Pinelis (1994, Theorem 3.4) / Smale–Zhou (2007, Lemma 2) Hilbert-space
    Bennett confidence inequality, and an explicit orthonormal Rademacher witness.
- **Paper Modules (`Papers/arxiv-2505.14214/`)**:
  - **Preliminaries & Operators (§2, `Defs.lean`)**: canonical `RKHS` feature map, domain/kernel
    measurability and boundedness (`Assumption 2.1`), inclusion, integral, and covariance operators
    (Hilbert–Schmidt, trace-class, polar decomposition), orthogonal risk decomposition, population
    and empirical ridge solutions, conditional moment (`Assumption 2.2`) and Bernstein conditions,
    Hölder source condition (`Assumption 2.3`, `Remark 2.4`), effective dimension
    (`Definition 4.1`), and eigenvalue decay (`Assumption 4.2`).
  - **Capacity-Free Bounds (§3 & Appendix B.1–B.2, C, `CapacityFree.lean`)**:
    - `Proposition 3.1` (`capacityFree_excess_risk_bound`) formalized with the sharp Tikhonov
      qualification factor `qualFactor` (`## Formalization Notes`), exact recovery for $\nu \le 1 \lor \kappa \le 1$
      (`capacityFree_excess_risk_bound_exact`), and a compiling counterexample when $\nu > 1, \kappa > 1$
      (`exists_counterexample_literal_prop_excess_risk_bound`).
    - Subgaussian confidence regime (`Corollary 3.2`, `Remark 3.3`) and polynomial confidence
      regime (confidence sets $D_1(n, q)$ and $D_2(n, q)$, and `Corollary C.1` in both large- and small-regularization forms).
  - **Capacity-Dependent Bounds (§4 & Appendix B.3–B.4, `EffectiveDimDecay.lean`, `CapacityDependent.lean`)**:
    - Effective dimension trace series and decay under `Assumption 4.2` (`Lemma B.1`).
    - Capacity-dependent excess risk bound (`Proposition 4.3`), minimax-optimal convergence rates
      across all $\nu \ge 1/2$ including $\nu = 1/2$ (`Corollary 4.4`, `Remark 4.5`), and an
      infinite-dimensional separable RKHS joint non-vacuity witness
      (`exists_joint_intended_domain_witness`).
  - **Concentration & Auxiliary Inequalities (§5, Appendix D, Appendix E, `Yurinsky.lean`, `FukNagaev.lean`, `CovarianceConcentration.lean`, `MiscInequalities.lean`)**:
    - Hilbert Hoeffding (`Proposition D.1`), Hilbert Bennett (`Proposition D.2`), normed-space
      Fuk–Nagaev (`Proposition D.3`), exponential moment bound (`Lemma D.4`), Chernoff optimization,
      Hilbert-space Fuk–Nagaev tail and confidence bounds (`Proposition 5.1`, `Remark 5.2`,
      `Corollary 5.3`), empirical covariance operator concentration (`Corollary D.5`,
      `Proposition D.6`, `Corollary D.7`, `Corollary D.9`, `Lemma D.10`), and Appendix E bounds
      (`Lemma E.1`–`Lemma E.4`).
- **Non-theorem prose & empirical illustrations outside mathematical theorem scope**:
  - The qualitative discussion of Student-$t$ asymptotic optimality in §5 (`content.tex:1198–1239`,
    citing Nagaev 1979 Theorem 1.9 and Lou et al. 2022 Proposition 9) and the Monte Carlo numerical
    experiment and quantile figures (`content.tex:773–784`, `experiments.tex:1–107`) are
    illustrative prose/simulation artifacts rather than numbered mathematical claims and are not
    formalized.

## Module Map

| Source (`arXiv:2505.14214v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Upstream Hilbert concentration (Pinelis 1986/1994, Smale–Zhou 2007) | `PaperLib/Probability/Concentration/HilbertPinelis.lean` | `ProbabilityTheory.cosh_mul_norm_add_le`, `ProbabilityTheory.iIndepFun.measureReal_norm_average_ge_le_hoeffding`, `ProbabilityTheory.iIndepFun.one_sub_le_measureReal_norm_average_sub_mean_le_bennett`, `ProbabilityTheory.exists_nontrivial_hilbertPinelis_witness` |
| Appendix E (Qualification Lemma E.1, Cordes Inequality Lemma E.2, Moment Interpolation Lemma E.3, Polylog Bound Lemma E.4) | `Papers/arxiv_2505_14214/MiscInequalities.lean` | `tikhonov_qualification_le`, `rpow_add_half_div_add_le`, `cordes_inequality_real`, `moment_interp_le`, `polylog_rpow_le`, `sSup_polylog_rpow_eq` |
| §2 (Kernel Assumption 2.1, Polar Decomposition, Population/Empirical Ridge Solutions, Moment Assumption 2.2, Source Assumption 2.3) & §4 (Definition 4.1, Eigenvalue Decay Assumption 4.2) | `Papers/arxiv_2505_14214/Defs.lean` | `featureMap`, `KernelAssumption`, `inclusionOp`, `integralOp`, `covOp`, `risk_orthogonal_decomp`, `popRidgeSol`, `empCovOp`, `empRidgeSol`, `MomentCondition`, `BernsteinCondition`, `SourceCondition`, `effectiveDim`, `EigenvalueDecay` |
| Appendix D.1–D.3 (Hoeffding Proposition D.1, Bennett Proposition D.2, Yurinsky Fuk–Nagaev Proposition D.3) | `Papers/arxiv_2505_14214/Yurinsky.lean` | `hilbert_hoeffding`, `hilbert_bennett`, `hilbert_bennett_iid`, `yurinskyC1`, `yurinskyC2`, `normed_fukNagaev_sub_mean_norm`, `normed_fukNagaev_sub_mean_norm_lt` |
| §5 & Appendix D.3 (Exponential Moment Lemma D.4, Hilbert Fuk–Nagaev Proposition 5.1, Remark 5.2, Confidence Bound Corollary 5.3) | `Papers/arxiv_2505_14214/FukNagaev.lean` | `hilbert_exp_moment_cosh_le`, `fukNagaevC1`, `fukNagaevC2`, `chernoff_opt_bound`, `hilbert_fukNagaev_sum_tail`, `hilbert_fukNagaev_tail`, `hilbert_fukNagaev_confidence` |
| Appendix B.4 (Effective Dimension Decay Lemma B.1) | `Papers/arxiv_2505_14214/EffectiveDimDecay.lean` | `evdEffDimConst`, `effectiveDim_eq_tsum_singularValue`, `effectiveDim_le_of_eigenvalueDecay`, `exists_effectiveDim_le_of_eigenvalueDecay` |
| Appendix D.4 (Covariance Concentration Corollary D.5, Inverse Product Proposition D.6, Corollaries D.7 & D.9, Weighted Norm Lemma D.10) | `Papers/arxiv_2505_14214/CovarianceConcentration.lean` | `empCovOp_sub_covOp_hs_confidence`, `empCovOp_inv_prod_le_two_of_hoeffding`, `invConcFactor`, `empCovOp_inv_prod_confidence_sharp`, `empCovOp_inv_prod_confidence`, `empCovOp_inv_prod_le_four_of_alphaChoice`, `empCovOp_inv_prod_le_twenty_of_evd_quarter`, `weighted_norm_concentration_forall` |
| Shared ridge & noise moment utilities | `Papers/arxiv_2505_14214/RidgeEstimates.lean` | `qualFactor`, `norm_inclusionOp_popRidgeSol_sub_le`, `norm_popRidgeSol_le`, `empRidgeSol_sub_popRidgeSol_eq_split`, `empRidgeSol_sub_popRidgeSol_eq`, `integral_noise_smul_eq_zero`, `integral_norm_noise_smul_pow_le`, `measurePreserving_sampleCovars`, `nullMeasurableSet_empCovOp_inv_prod_le` |
| §3, Appendix B.1–B.2, Appendix C (Proposition 3.1, Corollary 3.2, Remark 3.3 on capacity-free convergence rates, Corollary C.1) | `Papers/arxiv_2505_14214/CapacityFree.lean` | `capacityFreeEta`, `diamondConst`, `effectiveSampleSize`, `subgaussianRegime`, `polynomialRegime`, `capacityFree_excess_risk_bound`, `capacityFree_excess_risk_bound_exact`, `exists_counterexample_literal_prop_excess_risk_bound`, `subgaussian_regime_excess_risk_bound`, `subgaussian_regime_convergence_rate`, `polynomial_regime_excess_risk_bound`, `polynomial_regime_excess_risk_bound_small_alpha` |
| §4, Appendix B.3–B.4 (Proposition 4.3, Corollary 4.4, Remark 4.5 on rate optimality under Bernstein noise) | `Papers/arxiv_2505_14214/CapacityDependent.lean` | `capacityDependentEta`, `capacityDependentAlpha`, `capacityDependentConst`, `capacityDependent_excess_risk_bound`, `capacityDependent_convergence_rates`, `capacityDependent_convergence_rates_of_bernstein`, `exists_joint_intended_domain_witness` |
| Root export module | `Papers/arxiv_2505_14214.lean` | Re-exports all nine modules under `Papers.arxiv_2505_14214` |
