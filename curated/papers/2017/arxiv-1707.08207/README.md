# A Fully Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays

Lean 4 formalization of Xiang Lan and Wei Liu, *A Fully Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays* (`arXiv:1707.08207v1`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in Xiang Lan and Wei Liu, *A Fully Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays* (`arXiv:1707.08207v1`, `A_Fully_Quaternion-Valued_Capon_Beamformer_Based_on_Crossed-Dipole_Arrays.tex`), together with the corresponding repairs and formal counterexamples in `namespace Papers.arxiv_1707_08207`.

1. **Section II (Eq. (6), lines 164–167) — Omitted inter-element spacing $d$ in ULA steering exponents**
   - **Compiled text**: Writes the $n$-th entry of $\mathbf{a}_{m1}$ and $\mathbf{a}_{m2}$ as $e^{-j(n-1)2\pi\sin\theta_m\sin\phi_m/\lambda}$ without the inter-element spacing factor $d$ (which makes the exponent dimensionally inconsistent with wavelength $\lambda$; Section II, line 132 and Section IV, line 319 state half-wavelength spacing $d = \lambda/2$).
   - **Formalization**: [`ulaSteeringVec`](Papers/arxiv_1707_08207/ArrayModel.lean) includes the explicit spacing ratio $d/\lambda$ in $e^{-j(n-1)2\pi d\sin\theta_m\sin\phi_m/\lambda}$, and [`ulaSteeringVec_halfWavelength`](Papers/arxiv_1707_08207/ArrayModel.lean) specializes to $d/\lambda = 1/2$.

2. **Section II (Eqs. (7)–(8), lines 173–174) — Non-commutative left-factoring of complex steering entries**
   - **Compiled text**: Factors the complex steering entry $a_{m1}$ to the left of the quaternion polarization factor:
     $$\mathbf{q}_m(t) = \mathbf{a}_{m1}(p_{xm1} + i p_{ym1})s_{m1}(t) + \mathbf{a}_{m2}(p_{xm2} + i p_{ym2})s_{m2}(t) = \mathbf{b}_{m1}s_{m1}(t) + \mathbf{b}_{m2}s_{m2}(t).$$
     Because the steering entries lie in $\mathbb{C}_j = \mathbb{R} \oplus \mathbb{R} j$ and $i j = -j i \neq j i$ in $\mathbb{H}$, left multiplication by $a \in \mathbb{C}_j$ does not commute with $i$: $a(p_x + i p_y) \neq a p_x + i a p_y$ whenever $\operatorname{Im}(a) \neq 0$ and $p_y \neq 0$.
   - **Counterexample and formalization**: [`exists_eq8_left_factor_counterexample`](Papers/arxiv_1707_08207/InterferenceSuppression.lean) exhibits $a = j$, $p_x = 0$, $p_y = 1$ where $j(0 + i \cdot 1) = -k \neq k = 0 + i(j \cdot 1)$. [`compositeQuatSteering`](Papers/arxiv_1707_08207/ArrayModel.lean) defines $\mathbf{b}_{m1} = \mathbf{a}_{m1} p_{xm1} + i \mathbf{a}_{m1} p_{ym1}$ (matching $\mathbf{x}(t) + i\mathbf{y}(t)$ from Eqs. (4)–(5) and satisfying $\mathbf{q}_m(t) = \mathbf{b}_{m1} s_{m1}(t) + \mathbf{b}_{m2} s_{m2}(t)$ in [`compositeQuatSteering_mul_subSignal`](Papers/arxiv_1707_08207/ArrayModel.lean)).

3. **Section III.B (Eq. (18), line 265) — Missing inverse on $\mathbf{R}_{i+n}$ inside $\boldsymbol{\beta}$**
   - **Compiled text**: Immediately following Eq. (18) (line 263), line 265 writes $\mathbf{w}_{\mathrm{opt}} = \mathbf{R}_{i+n}^{-1}\mathbf{C}\boldsymbol{\beta}$ with $\boldsymbol{\beta} = (\mathbf{C}^{\mathrm{H}}\mathbf{R}_{i+n}\mathbf{C})^{-1}\mathbf{f}^{\mathrm{H}}$ (omitting the inverse on $\mathbf{R}_{i+n}$ inside the parentheses).
   - **Counterexample and formalization**: Applying the Sherman–Morrison–Woodbury identity to $\mathbf{R} = \mathbf{R}_{i+n} + \mathbf{C}\boldsymbol{\Sigma}\mathbf{C}^{\mathrm{H}}$ yields $\boldsymbol{\beta} = (\mathbf{C}^{\mathrm{H}}\mathbf{R}_{i+n}^{-1}\mathbf{C})^{-1}\mathbf{f}^{\mathrm{H}}$; [`fullQCaponOptWeight_eq_interferencePlusNoise_weight`](Papers/arxiv_1707_08207/InterferenceSuppression.lean) proves $\mathbf{w}_{\mathrm{opt}} = \mathbf{R}_{i+n}^{-1}\mathbf{C}(\mathbf{C}^{\mathrm{H}}\mathbf{R}_{i+n}^{-1}\mathbf{C})^{-1}\mathbf{f}^{\mathrm{H}}$, while [`exists_eq17_missing_inv_counterexample`](Papers/arxiv_1707_08207/InterferenceSuppression.lean) (targeting compiled Eq. (18), line 265) disproves equality with $\mathbf{R}_{i+n}^{-1}\mathbf{C}(\mathbf{C}^{\mathrm{H}}\mathbf{R}_{i+n}\mathbf{C})^{-1}\mathbf{f}^{\mathrm{H}}$ for $N = 2$, $\mathbf{R}_{i+n} = 2\mathbf{I}$, and $\boldsymbol{\Sigma} = \mathbf{I}$.

4. **Appendix (Eqs. (39)–(40), lines 536 & 541) — Cancelling factor-of-2 scalar typos**
   - **Compiled text**: From $\nabla_{\mathbf{w}^*}l(\mathbf{w},\boldsymbol{\lambda}) = \frac{1}{2}(\mathbf{R}\mathbf{w} + \mathbf{C}\boldsymbol{\lambda}^{\mathrm{H}}) = \mathbf{0}$ (Eq. (38), line 529), Eq. (39) (line 536) writes $\mathbf{w} = -2\mathbf{R}^{-1}\mathbf{C}\boldsymbol{\lambda}^{\mathrm{H}}$ and Eq. (40) (line 541) writes $\boldsymbol{\lambda} = -\frac{1}{2}\mathbf{f}(\mathbf{C}^{\mathrm{H}}\mathbf{R}^{-1}\mathbf{C})^{-1}$. The exact equations are $\mathbf{w} = -\mathbf{R}^{-1}\mathbf{C}\boldsymbol{\lambda}^{\mathrm{H}}$ and $\boldsymbol{\lambda} = -\mathbf{f}(\mathbf{C}^{\mathrm{H}}\mathbf{R}^{-1}\mathbf{C})^{-1}$; the two reciprocal scalar typos cancel in the final expression $\mathbf{w}_{\mathrm{opt}} = \mathbf{R}^{-1}\mathbf{C}(\mathbf{C}^{\mathrm{H}}\mathbf{R}^{-1}\mathbf{C})^{-1}\mathbf{f}^{\mathrm{H}}$ (Eq. (41), line 547).
   - **Formalization**: Proved with exact coefficients in [`capon_stationary_iff`](Papers/arxiv_1707_08207/QuaternionGradient.lean).

5. **Section III.C (lines 306–310) — Arithmetic and sensor-symbol typos in operation counts**
   - **Compiled text**: Line 306 sums $\frac{16}{3}(N^3 - N) + 16N^2 + 16(N^2 + N)$ as $\frac{16}{3}N^3 + 32N^2 + \frac{80}{3}N$ (and twice that as $\frac{32}{3}N^3 + 64N^2 + \frac{160}{3}N$), whereas $-\frac{16}{3}N + 16N = \frac{32}{3}N$ (doubled to $\frac{64}{3}N$). Lines 309–310 also write the sensor count $N$ as $M$ in $(\mathbf{C}^{\mathrm{H}}\mathbf{R}^{-1}\mathbf{C}_0)^{-1}\mathbf{f}$ and print the full Q-Capon total as $\frac{16}{3}M^3 + 64M^2 + \frac{272}{3}M + 96$, whereas summing $\frac{16}{3}(N^3 - N)$ for $\mathbf{R}^{-1}$, $32N^2$ for $\mathbf{R}^{-1}\mathbf{C}$, $64N + 160$ for $(\mathbf{C}^{\mathrm{H}}\mathbf{R}^{-1}\mathbf{C})^{-1}\mathbf{f}^{\mathrm{H}}$, and $32N$ for multiplying $\mathbf{R}^{-1}\mathbf{C}$ by the $2 \times 1$ vector yields $\frac{16}{3}(N^3 - N) + 32N^2 + 96N + 160 = \frac{16}{3}N^3 + 32N^2 + \frac{272}{3}N + 160$.
   - **Formalization**: Formalized in terms of sensor count $N$ in [`qCaponSinglePassRealMults`](Papers/arxiv_1707_08207/InterferenceSuppression.lean), [`qCaponTwoPassRealMults`](Papers/arxiv_1707_08207/InterferenceSuppression.lean), [`fullQCaponRealMults`](Papers/arxiv_1707_08207/InterferenceSuppression.lean), [`fullQCaponRealMults_eq`](Papers/arxiv_1707_08207/InterferenceSuppression.lean), [`fullQCaponRealMults_lt_qCaponTwoPassRealMults`](Papers/arxiv_1707_08207/InterferenceSuppression.lean), and [`tendsto_complexity_ratio_half`](Papers/arxiv_1707_08207/InterferenceSuppression.lean).

## Source & Attribution

- **Title**: *A Fully Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays*
- **Author(s)**: Xiang Lan, Wei Liu
- **Copyright**: Copyright © 2017 Xiang Lan, Wei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1707.08207 (`arXiv:1707.08207v1`); arXiv `cs.IT` (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_1707_08207` across four Lean modules:

- [`Papers/arxiv_1707_08207/ArrayModel.lean`](Papers/arxiv_1707_08207/ArrayModel.lean) — Section II (Eqs. (1)–(9)) and Section III.A (Eqs. (10)–(11)) distortionless output identity:
  - Quaternion basis units (`unitI`, `unitJ`, `unitK`), multiplication identities (`basis_i_sq`, `basis_j_sq`, `basis_k_sq`, `basis_ijk`, `basis_ij`, `basis_ki`, `basis_jk`), and the $j$-complex embedding `jSlice` / `quatFromComplexPair` (`q = c₁ + i c₂`, `existsUnique_quatFromComplexPair`).
  - Crossed-dipole polarization responses (`crossedDipolePolX`, `crossedDipolePolY`), uniform linear array steering vectors (`ulaSteeringVec`, `ulaSteeringVec_halfWavelength`), composite quaternion steering vectors (`compositeQuatSteering`, `compositeQuatSteering_mul_subSignal`), and received quaternion snapshots (`receivedQuatSnapshot`).
  - Linear distortionless response constraint `wᴴ C = f` (`caponConstraintMat`, `caponResponseVec`, `conjTranspose_mul_caponConstraintMat_eq_iff`) and distortionless signal-of-interest recovery (`beamformerOutput_eq_of_constraint`).
- [`Papers/arxiv_1707_08207/QuaternionGradient.lean`](Papers/arxiv_1707_08207/QuaternionGradient.lean) — Section III.A (Eqs. (14)–(16)) and Appendix (Eqs. (23)–(41)) HR-calculus / Lagrange multiplier derivation:
  - Real-part projection (`quat_re_proj_identity`), quaternion conjugate gradient operator `quatConjGrad`, and the three matrix/vector gradient rules (`quatConjGrad_leftStarInner`, `quatConjGrad_rightInner`, `quatConjGrad_hermitianQuad`).
  - Quaternion Capon Lagrangian (`caponLagrangian`), gradient stationarity equivalence (`quatConjGrad_caponLagrangian`, `capon_stationary_iff`), and the closed-form optimal weight vector `fullQCaponOptWeight` (`w_opt = R⁻¹ C (Cᴴ R⁻¹ C)⁻¹ fᴴ`).
- [`Papers/arxiv_1707_08207/CaponOptimality.lean`](Papers/arxiv_1707_08207/CaponOptimality.lean) — Section III.A (Eqs. (12)–(13), (16)) constrained quadratic minimization:
  - Quaternion Hermitian positive-definite covariance matrices (`IsQuatHermitianPosDef`), invertibility over `ℍ` (`IsQuatHermitianPosDef.isRcNonsingular`), feasibility (`fullQCaponOptWeight_feasible`), `R`-orthogonality of feasible perturbations (`feasible_sub_opt_orth_R_opt`), exact quadratic decomposition (`fullQCapon_quadForm_decomp`), global minimum output power (`fullQCapon_global_min_le`, `fullQCapon_global_min_eq_iff`), and closed-form minimum power `f (Cᴴ R⁻¹ C)⁻¹ fᴴ` (`fullQCapon_min_power`).
- [`Papers/arxiv_1707_08207/InterferenceSuppression.lean`](Papers/arxiv_1707_08207/InterferenceSuppression.lean) — Section III.B (Eqs. (17)–(22)), Section III.C, non-vacuity witness, and formalization notes counterexamples:
  - Covariance decomposition `R = R_{i+n} + C Σ Cᴴ` (`signalCovarianceDecomp_eq_add_mul_diag`) and Woodbury reduction `w_opt = R_{i+n}⁻¹ C (Cᴴ R_{i+n}⁻¹ C)⁻¹ fᴴ` (`fullQCaponOptWeight_eq_interferencePlusNoise_weight`).
  - Left Hermitian spectral matrix (`spectralHermitianMat`), high-INR noise-subspace weight (`noiseSubspaceOptWeight`), right-span membership (`noiseSubspaceOptWeight_eq_rightSpan`), exact nulling (`noiseSubspaceOptWeight_mul_interferer_eq_zero`), and quantitative interference suppression bound (`optWeight_mul_interferer_norm_le`).
  - Exact real-valued multiplication counts for single-pass Q-Capon (`qCaponSinglePassRealMults`), two-pass Q-Capon (`qCaponTwoPassRealMults`), and full Q-Capon (`fullQCaponRealMults`), strict savings for every `N ≥ 7` (`fullQCaponRealMults_lt_qCaponTwoPassRealMults`), and asymptotic `1/2` complexity ratio (`tendsto_complexity_ratio_half`).
  - Concrete non-degenerate `2`-element crossed-dipole witness (`exists_crossedDipole_capon_witness`) and formal counterexamples (`exists_eq8_left_factor_counterexample`, `exists_eq17_missing_inv_counterexample`) documented in `## Formalization Notes`.

## Scope

- Every theorem and lemma in `Papers.arxiv_1707_08207` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation plots and beampattern figures in Section IV are empirical illustrations rather than mathematical theorems and are outside the formal theorem scope.
- Minor algebraic and typographical discrepancies in the preprint `arXiv:1707.08207v1` are documented with formal counterexamples and repairs in `## Formalization Notes`.
