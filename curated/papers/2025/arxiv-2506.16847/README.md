# Formalization of `arXiv:2506.16847v1`

Lean 4 formalization of *A Hybrid Zernike–Lyapunov Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical Surfaces* by Netzer Moriya (`ACH_16.tex`, `arXiv:2506.16847v1`).

## Formalization Notes

Formalization notes documenting mathematical statement discrepancies between the compiled source `ACH_16.tex` (`arXiv:2506.16847v1`, Netzer Moriya, *A Hybrid Zernike–Lyapunov Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical Surfaces*) and the verified Lean 4 statements in `Papers.arxiv_2506_16847`. Each item includes a compiled counterexample on the formal carriers and a amended formulation proved under standard Lean axioms.

---

### 1. Appendix A: Zernike Basis Normalization (`ACH_16.tex:1311–1321`, `\ref{sec:SWRF}`)

- **Source statement**: Defines $Z_n^m(\rho, \theta) = \sqrt{n+1}\,R_n^{|m|}(\rho)\cos(m\theta)$ for $m \ge 0$ and $\sqrt{n+1}\,R_n^{|m|}(\rho)\sin(|m|\theta)$ for $m < 0$, alongside $\int_{\mathcal{D}} Z_i(\boldsymbol{\rho}) Z_j(\boldsymbol{\rho})\,d\boldsymbol{\rho} = \delta_{ij}$.
- **Note**: For $m \neq 0$, the azimuthal normalization factor $\sqrt{2}$ is omitted, and unit-disk orthonormality requires division by the disk area $\pi$.
- **Lean witness & repair** (`WavefrontSWRF.lean`): `paperUnnormalizedZernike` models the printed formula; `erratum_swrf_zernike_normalization` proves for horizontal tilt $(1, 1)$ that
  $$\int_{B(0, 1)} Z_{1,\text{printed}}^1(\mathbf{x})^2\,d\mathbf{x} = \frac{\pi}{2} \neq 1, \qquad \frac{1}{\pi}\int_{B(0, 1)} Z_{1,\text{printed}}^1(\mathbf{x})^2\,d\mathbf{x} = \frac{1}{2} \neq 1,$$
  whereas canonical `Polynomial.zernikeDisk` is exact orthonormal under `Polynomial.zernikeDiskMeasure = π⁻¹ • volume.restrict (Metric.ball 0 1)`.

---

### 2. Appendix A: Radial Zernike–Bessel Fourier Transform (`ACH_16.tex:1361–1367`, `\ref{sec:SWRF}`)

- **Source statement**: Prints for radially symmetric Zernike modes of even radial order $n$,
  $$\mathcal{F}\{Z_n^0\}(f_r) = \frac{(-1)^{n/2} i^n}{2\pi (f_r R)^{n+1}} J_{n+1}(2\pi f_r R).$$
- **Note**: Because $n = 2k$ is even, $(-1)^{n/2} i^n = (-1)^k (-1)^k = +1$ (for instance $+1 \neq (-1)^{2/2} = -1$ at $n = 2$); moreover, the unit-disk orthonormal mode carries $\sqrt{n+1}$, scaling $B(0, 1)$ to $B(0, R)$ produces an aperture factor $R^2$, and integrating $r R_n^0(r) J_0(2\pi f_r R r)$ gives denominator $\|\mathbf{f}\|$ rather than $2\pi (f_r R)^{n+1}$. The exact scaled transform is $(-1)^{n/2} \sqrt{n+1}\, R\,\frac{J_{n+1}(2\pi R \|\mathbf{f}\|)}{\|\mathbf{f}\|}$.
- **Lean witness & repair** (`WavefrontSWRF.lean`, `ZernikeFourier.lean`): `swrf_radial_zernike_fourier_true` proves the exact scaled identity from `Polynomial.integral_zernikeDisk_zero_scaled_mul_cexp`. `erratum_radial_zernike_ft_dai` proves $(-1)^k i^{2k} = 1$ for all $k$ and shows at $n = 0$, $R = 1$, $\mathbf{f} = ((2\pi)^{-1}, 0)$ that `zernikeBasisFT 0 0 1 f = 2π * J₁(1)` while `paperPrintedRadialZernikeFT 0 1 ‖f‖ = J₁(1)` ($J_1(1) > 0$, so the two values are unequal).

---

### 3. Appendix A: Pointwise vs. Pupil-Averaged Variance (`ACH_16.tex:1385–1392`, `\ref{sec:SWRF}`)

- **Source statement**: Item 2 of *Theorem (Statistical Consistency)* asserts $\mathbb{E}[|\Phi_{\mathrm{pert}}(\mathbf{x})|^2] = \sum_{j=1}^N \omega_j$ at a point $\mathbf{x}$.
- **Note**: For independent $\xi_j \sim \mathcal{N}(0, 1)$ and $C_j = \sqrt{\omega_j}\,\xi_j$, the pointwise second moment is $\mathbb{E}[|\Phi_{\mathrm{pert}}(\mathbf{x})|^2] = \sum_{j=1}^N \omega_j Z_j(\mathbf{x})^2$, which varies with $\mathbf{x} \in B(0, 1)$ and equals $\sum_{j=1}^N \omega_j$ only after averaging over the normalized pupil measure.
- **Lean witness & repair** (`SWRFConsistency.lean`): `erratum_swrf_pointwise_variance_not_const` evaluates the single tilt mode $Z_1^1(x_0, x_1) = 2x_0$ ($\omega_0 = 1$) at $(0, 0)$ and $(3/4, 0) \in B(0, 1)$, obtaining pointwise variances $0 \neq 1$ and $9/4 \neq 1$, while the normalized disk integral equals $1$. All five consistency identities (mean preservation, exact pointwise variance, pupil-averaged variance preservation, modal variance consistency, and pathwise Parseval identity) are proved in `swrf_statistical_consistency`.

---

### 4. Appendix A: Spectral Consistency of Finite-Disk and Independent-Mode Realizations (`ACH_16.tex:1389–1392`, `\ref{sec:SWRF}`)

- **Source statement**: Item 3 of *Theorem (Statistical Consistency)* writes $\mathrm{PSD}(\Phi_{\mathrm{pert}}) \to \kappa^2 \mathrm{PSD}(\mathbf{f})$ as $N \to \infty$ for the finite-disk independent Gaussian modal expansion $\Phi_{\mathrm{pert}} = \sum_{j=1}^N \sqrt{\omega_j}\,\xi_j Z_j$.
- **Note**:
  1. Restricting the spatial Fourier integral of piston $Z_0^0 \equiv 1$ ($\omega_0 = 1$, $\xi_0 \sim \mathcal{N}(0, 1)$) to $B(0, 1)$ yields strictly positive zero-frequency energy ($\pi^2$ for Lebesgue disk integration, or $1$ under `Polynomial.zernikeDiskMeasure`), contradicting $\kappa^2 \mathrm{PSD}(0) = 0$ for stationary fields with vanishing zero-frequency spectral density.
  2. Every independent-mode `swrfRealization` forces $\mathbb{E}[C_j C_k] = 0$ for all $j \neq k$, whereas continuous stationary random fields on $\mathbb{R}^2$ such as the random plane wave $h_{\mathrm{pw}}(\theta, \mathbf{x}) = \sqrt{2}\cos(2\pi\langle \mathbf{f}_0, \mathbf{x}\rangle + \theta)$ with $\theta \sim \mathrm{Uniform}(0, 2\pi]$ have nonzero piston–defocus modal cross-covariance $\mathbb{E}[C_{0,0} C_{2,0}] \propto -J_1(1) J_3(1) \neq 0$ over the unit disk.
  3. The mathematically valid spectral consistency statement for stationary second-order fields on $B(0, 1)$ is quadratic-form consistency against Zernike Hilbert-basis projections $P_S\psi \to \psi$ (converging along `Finset` truncations and arbitrary index enumerations to $\kappa^2 \int_{\mathbb{R}^2} \mathrm{Re}(\mathrm{PSD}(\mathbf{f})) |\widehat{\psi}_{\mathbb{D}}(\mathbf{f})|^2\,d\mathbf{f}$), paired with Parseval summability $\sum_k \mathbb{E}[C_k^2] = \kappa^2 \int_{\mathbb{R}^2} \mathrm{Re}(\mathrm{PSD}(\mathbf{f}))\,d\mathbf{f}$.
- **Lean witness & repair** (`SWRFConsistency.lean`, `SWRFSpectralConsistency.lean`): `erratum_swrf_spectral_consistency_counterexample` proves both the finite-disk zero-frequency piston leakage and the random plane-wave vs. independent-mode off-diagonal covariance obstruction; `swrf_spectral_consistency_repaired` proves the five-part Zernike projection and Parseval spectral consistency theorem.

---

### 5. Section 3.3: Unsquared $L^2$ Truncation Error Bound (`ACH_16.tex:656`, `\ref{eq:truncation_error}`)

- **Source statement**: Writes $\epsilon_{\text{trunc}} = \|\Phi_{\text{chaos}} - \sum_{j=1}^N C_j^{(\text{chaos})} Z_j\|_2 \le \sum_{j=N+1}^\infty \omega_j^{(\text{chaos})}$.
- **Note**: The left-hand $L^2$ norm is unsquared (by contrast, Appendix A Eq. (1399) uses the squared form $\varepsilon_N^2 = \sum_{j=N+1}^\infty \omega_j$). When the tail sum of weights is in $(0, 1)$, the unsquared $L^2$ norm scales like the square root of the weight tail and can strictly exceed the tail sum itself.
- **Lean witness & repair** (`ChaoticExpansionConvergence.lean`): `erratum_chaotic_truncation_l2_unsquared` constructs $\omega_j = 1/4$ for $j = 1$ (and $0$ otherwise) with $\xi_j = 1$, where at $N = 1$ the $L^2$ truncation error is $1/2 > 1/4$. The corrected bounds $\|\Phi - S_N\|_{L^2}^2 \le \sum_{j \ge N} \omega_j$ and $\|\Phi - S_N\|_{L^2} \le \sqrt{\sum_{j \ge N} \omega_j}$ are proved in `chaotic_truncation_l2_sq_le` and `chaotic_truncation_l2_le_sqrt`.

---

### 6. Appendix D: Sinai Diameter-Orbit Monodromy Matrix (`ACH_16.tex:1585–1804`, `\ref{sec:Lyapunov_Exponent}`)

- **Source statement**: Uses $C(\kappa) = \bigl(\begin{smallmatrix} 1 & 0 \\ -2\kappa & 1 \end{smallmatrix}\bigr)$ with $\kappa_{\mathrm{in}} = +1/R_{\mathrm{in}}$ and $\kappa_{\mathrm{out}} = -1/R_{\mathrm{out}}$, defines the one-period monodromy matrix as the three-reflection product $M_{\mathrm{full}} = C_{\mathrm{in}} (M_{\mathrm{out}} M_{\mathrm{in}})$, and states $\operatorname{tr}(M_{\mathrm{full}}) = \Lambda + \Lambda^{-1}$ with $\Lambda = (R_{\mathrm{out}} + R_{\mathrm{in}})/(R_{\mathrm{out}} - R_{\mathrm{in}}) > 1$.
- **Note**:
  1. Direct evaluation of the composed product `sinaiPaperFullMonodromy` gives $\operatorname{tr}(M_{\mathrm{full}}) = 2 - \frac{4(R_{\mathrm{out}} - R_{\mathrm{in}})(4R_{\mathrm{out}} - 3R_{\mathrm{in}})}{R_{\mathrm{in}} R_{\mathrm{out}}}$, which is strictly less than $2$ for all $0 < R_{\mathrm{in}} < R_{\mathrm{out}}$ (for $(R_{\mathrm{in}}, R_{\mathrm{out}}) = (1, 2)$, $\operatorname{tr}(M_{\mathrm{full}}) = -8 \neq 10/3$).
  2. In physical lab coordinates with two reflections per round trip (`billiardRoundTripMonodromy`), a **concentric circular annulus** conserves 2D angular momentum (`circularReflection_angularMomentum`, `freeFlight_angularMomentum`) and yields a parabolic/unipotent monodromy matrix (`concentricAnnulus_monodromy_parabolic`: $\det = 1$, $\operatorname{tr} = 2$, $(M - I)^2 = 0$, zero Lyapunov exponent). Replacing the concave outer wall by a flat outer boundary ($\kappa_{\mathrm{out}} = 0$) gives a genuine dispersing Sinai billiard with hyperbolic monodromy (`dispersingSinaiBilliard_monodromy_hyperbolic`: $\det = 1$, $\operatorname{tr} = 2 + 4(R_{\mathrm{out}} - R_{\mathrm{in}})/R_{\mathrm{in}} > 2$, and positive Lyapunov exponent $\ln \Lambda_{\mathrm{Sinai}} > 0$).
- **Lean witness & repair** (`BilliardDynamics.lean`): `trace_sinaiPaperFullMonodromy`, `erratum_sinaiMonodromy_trace_counterexample`, `concentricAnnulus_monodromy_parabolic`, and `dispersingSinaiBilliard_monodromy_hyperbolic`.

---

### 7. Appendix E, Theorem 1: 2D Zernike–Hankel Fourier Formula and Single-Index Map (`ACH_16.tex:1831–1878`, `\ref{eq:decay_theorem}`)

- **Source statement**: Line 1832 mentions the single-index formula $j = n(n+2) + m$, lines 1835–1845 print $\int_0^1 \int_0^{2\pi} R_n^m(r) e^{im\theta} e^{-i 2\pi \rho r \cos(\theta - \varphi)} r\,d\theta\,dr = i^m (-1)^{(n-m)/2} \sqrt{n+1} \frac{J_{n+1}(2\pi \rho)}{\pi \rho} e^{im\varphi}$, and lines 1870–1876 deduce $|\mathcal{F}\{Z_j\}(\mathbf{f})| \le C_0' j^{-3/2}$ from $n^{-3/2}$ and $n \sim \sqrt{j}$.
- **Note**:
  1. In Eq. (1835–1845), the integrand omits the normalization factor $\sqrt{n+1}$ present on the RHS; with normalized Lebesgue area measure omitted from the LHS, the exact denominator is $\rho$ rather than $\pi \rho$; and under the $e^{-i 2\pi \langle \mathbf{f}, \mathbf{x}\rangle}$ convention, the angular integral produces $(-i)^m$ rather than $i^m$.
  2. The OSA/ANSI single-index bijection is $j = \frac{n(n+2) + m}{2}$ (`zernikeOSAIndex_eq_formula`), as $n(n+2)+m$ skips odd integers. Also, substituting $n \sim \sqrt{j}$ into $n^{-3/2}$ only gives $j^{-3/4}$, though the true super-algebraic decay of $J_{n+1}(2\pi \rho)$ on bounded frequency balls (`Polynomial.exists_norm_integral_zernikeDisk_mul_cexp_le_rpow`) establishes polynomial decay $j^{-\gamma}$ for every $\gamma \ge 0$ (`chaoticWeight_le_osa_rpow`).
- **Lean witness & repair** (`ChaoticExpansionConvergence.lean`, `ZernikeFourier.lean`): `erratum_zernike_fourier_appendix_e` demonstrates all three discrepancies of Eq. (1835–1845) at $\xi = ((4\pi)^{-1}, 0)$ on modes $(0, 0)$ and $(1, 1)$; the exact identity is `Polynomial.integral_zernikeComplex_mul_cexp`, and the OSA bijection is `zernikeOSAEquiv`.

---

### 8. Appendix E, Theorem 2: Uniform Sup-Norm Estimate and Decay Exponent (`ACH_16.tex:1882–1898`, `\ref{eq:uniform_convergence}`)

- **Source statement**: Estimates $\|\sum_{j=N+1}^\infty C_j Z_j\|_\infty \le \sum_{j=N+1}^\infty |C_j| \|Z_j\|_\infty \le \sum_{j=N+1}^\infty \sqrt{\omega_j} \le C_1 \sum_{j=N+1}^\infty \exp(-\beta j^\alpha / 2) \to 0$ and states uniform convergence for $\gamma > 1$ (under Theorem 1's $\gamma \ge 3/2$).
- **Note**:
  1. Unit-disk $L^2$-orthonormal Zernike modes do not satisfy $\|Z_j\|_\infty \le 1$; rather, $|Z_n^0(\mathbf{x})| \le \sqrt{n+1}$ and $|Z_n^m(\mathbf{x})| \le \sqrt{2(n+1)}$ (`Polynomial.abs_zernikeDisk_le`), growing like $j^{1/4}$ in the OSA index (`zernikeNormConst_le_two_mul_osa_rpow`).
  2. Line 1893 introduces an exponential decay term not implied by polynomial decay, and $\gamma = 3/2$ (as well as $\gamma > 1$) is insufficient for uniform convergence because $\sqrt{j^{-\gamma}} \cdot j^{1/4} = j^{-(\gamma/2 - 1/4)}$ requires $\gamma > 5/2$ for summability.
- **Lean witness & repair** (`ChaoticExpansionConvergence.lean`): `erratum_zernike_sup_norm_gt_one` shows $Z_2^0(1, 0) = \sqrt{3} > 1$ on $\overline{B(0, 1)}$, and `erratum_chaotic_uniform_convergence_gamma_three_halves` constructs nonnegative summable weights $\omega_j \le (j + 1)^{-3/2}$ with $\xi_j = 1$ whose partial sums diverge to $+\infty$ at $(1, 0) \in \overline{B(0, 1)}$. Repaired uniform convergence for $\gamma > 5/2$ and for bandlimited chaotic surfaces is proved in `tendstoUniformlyOn_chaoticZernike_of_rpow_gt_five_halves` and `tendstoUniformlyOn_chaoticZernike_of_boundedFreq`.

---

### 9. Appendix F: Half-Angle Cosine Taylor Coefficient (`ACH_16.tex:2012–2023`, `\ref{sec:strehl_justification}`)

- **Source statement**: In Step 4 (lines 2016–2018, and Eq. (915) / Eq. (1907)), writes $\cos^2(C_j/2) = 1 - \frac{1}{2} C_j^2 + \mathcal{O}(C_j^4)$ when replacing $1 - \frac{1}{2} C_j^2 \approx \cos(C_j)$ by $\cos(C_j / 2)$.
- **Note**: The Taylor expansion of $\cos(C_j)$ is $1 - \frac{1}{2} C_j^2 + \mathcal{O}(C_j^4)$, whereas $\cos^2(C_j/2) = \frac{1 + \cos C_j}{2} = 1 - \frac{1}{4} C_j^2 + \mathcal{O}(C_j^4)$.
- **Lean witness & repair** (`OpticalMetrics.lean`): `abs_cos_half_sq_sub_quadratic_le` proves $|\cos^2(c/2) - (1 - c^2/4)| \le c^4/48$, `erratum_strehl_cos_half_quadratic_discrepancy` exhibits the discrepancy against $1 - c^2/2$ at $c = 1/2$, and `abs_normSq_pupil_exp_zernikeDisk_sub_cos_sq_le` proves the exact pupil-average bound against $\cos^2(c)$.

---

### 10. Appendix G & Section 3.4: Empirical Poincaré Measure, Total Variation, and Outward Flux (`ACH_16.tex:2069–2228`, `\ref{sec:equivalence_proof}`)

- **Source statement**: Steps (i) and (iv) refer to $\rho_{\mathrm{Poincaré}}^{(N)}$ as the Lebesgue Radon–Nikodym derivative of $\mu_{\mathrm{P}}^{(N)} = \frac{1}{N}\sum_{n=1}^N \delta_{(\mathbf{r}_n, \hat{\mathbf{k}}_n)}$ and conclude $\|\rho_{\mathrm{Poincaré}}^{(N)} - \rho_{\mathrm{SWRF}}\|_{L^1} \to 0$ (total-variation convergence). In Step (ii) (line 2147), the normalization denominator omits restriction to $\hat{\mathbf{n}}(\mathbf{r}') \cdot \hat{\mathbf{k}}' > 0$.
- **Note**:
  1. Because $\mu_{\mathrm{P}}^{(N)}$ is finitely supported, it is mutually singular with respect to any atomless probability measure $\nu$ (including `swrfDensityMeasure` and `Dynamics.arcsineMeasure`): it has no Radon–Nikodym density, and its total-variation distance to $\nu$ equals $2$ for every $N \ge 1$. The mathematically valid convergences established by Steps (iii) and the binned argument in Step (iv) are weak-* convergence of probability measures and coarse-grained finite-partition $L^1$ convergence over $\mu_{\mathrm{SWRF}}$-null-boundary cells.
  2. Integrating signed $\hat{\mathbf{n}}(\mathbf{r}') \cdot \hat{\mathbf{k}}'$ over all of $S^2$ yields $0$ by antipodal symmetry; the surface-element flux weight must be restricted to outward directions $\max(0, \hat{\mathbf{n}}(\mathbf{r}') \cdot \hat{\mathbf{k}}')$.
- **Lean witness & repair** (`PoincareEquivalence.lean`): `erratum_poincare_not_ac`, `erratum_poincare_dirac_tv_dist`, `erratum_poincare_not_tendsto_tvDist_zero`, and `erratum_poincare_logistic_witness` prove the singularity and $d_{\mathrm{TV}} = 2$ properties; `swrfOutwardFlux`, `ae_tendsto_poincare_weak`, and `ae_tendsto_poincare_partition_l1` formalize the corrected outward-flux normalization, weak-* convergence, and finite-partition $L^1$ equivalence.

---

### 11. Section 3.1: Aperture-Area Prefactor in Ergodic Structure Function (`ACH_16.tex:556`)

- **Source statement**: Squares both sides of Eq. (544) (`\ref{eq:chaos_struct_trajectory_final}`) and omits $(\mathrm{Area}(A))^{-2}$ in Eq. (556), remarking on line 554 that any constant prefactor can be absorbed into the normalization of $\mathcal{S}_{\mathrm{chaos}}$.
- **Formalization note** (`ChaoticStructureAndLyapunov.lean`): `ae_tendsto_norm_sq_trajectoryFourierAvg_uniform` retains the explicit factor `(volume.real A)⁻¹ ^ 2` on the right-hand side so that the convergence theorem holds as an exact unnormalized identity.

---

### 12. Section 2.3: Pairwise Sample Orthogonality in Trajectory Transformation Operator (`ACH_16.tex:497–517`, `\ref{eq:transformation_operator}`, `\ref{eq:mode_phases}`)

- **Source statement**: Defines $\mathcal{T}_k[\{\mathbf{r}_n\}_{n=1}^N] = \frac{1}{\sqrt{N}} \sum_{n=1}^N Z_k(\mathbf{r}_n/R_{\max}) e^{i\alpha_n}$ with $\alpha_n^{(j)} = 2\pi j (\lambda_{L,n} / \langle\lambda_L\rangle) \bmod 2\pi$ and asserts unit second moment $\mathbb{E}[\|\mathcal{T}_k\|^2] = 1$.
- **Note**: Unit-disk marginal distributions $P \circ (R_{\max}^{-1}\mathbf{r}_n)^{-1} = \mu_{\mathbb{D}}$ and the trajectory phase formula `chaoticModeTrajectoryPhase` do not by themselves enforce cancellation of off-diagonal cross terms ($n \neq m$). For example, on piston mode $Z_0^0 \equiv 1$ with $\lambda_{L,n} = \langle\lambda_L\rangle \neq 0$, every phase satisfies $\alpha_n = 0$ and the cross terms equal $+1$. Unit second moment requires pairwise sample orthogonality of the modulated Zernike terms across distinct trajectory indices $n \neq m$.
- **Lean witness & repair** (`ChaoticExpansion.lean`): `erratum_chaoticTransformOp_not_eq_one_without_horth` exhibits $N = 2$, $R_{\max} = 1$, $k_0 = (0, 0)$, $P = \mu_{\mathbb{D}}$, $\mathbf{r}_n(\omega) = \omega$, and $\alpha_n(\omega) = \mathrm{chaoticModeTrajectoryPhase}\; n\; 1\; 1 = 0$, proving all measurability and marginal-law hypotheses hold, the $(0, 1)$ off-diagonal integral equals $1 \neq 0$, and $\mathbb{E}[\|\mathcal{T}_{k_0}\|^2] = 2 \neq 1$. Repaired unit second moment under explicit pairwise sample orthogonality `horth` is proved in `integral_normSq_chaoticTransformOp_eq_one`.

## Source & Attribution

- **Title**: *A Hybrid Zernike–Lyapunov Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical Surfaces*
- **Author(s)**: Netzer Moriya
- **Copyright**: Copyright © 2025 Netzer Moriya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16847 (`arXiv:2506.16847v1`); arXiv physics.optics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Version**: Targets `arXiv:2506.16847v1` (`ACH_16.tex`, compiled lines 1–2582 up to `\end{document}`).
- **Mathematical Scope & Validity Conditions**:
  - **Covered analytical theory**: Sections 1–6 and Appendices A–H of `ACH_16.tex`, including every compiled definition, assumption, theorem, corollary, and analytical derivation in the source.
  - **Ergodic, spectral, and physical hypotheses**: Asymptotic regimes stated informally in Sections 1.2, 2.1, and Appendix A.4 (`λ ≪ L_chaos`, `|∇h_chaos| ≪ 1`, `|D_chaos| ≪ 1`, stationarity, finite second moments, ergodic mixing, and compact frequency support) are expressed directly via standard measure-theoretic, integrability, regularity, and dynamical hypotheses in the theorem statements rather than heuristic `≪` notation.
  - **Numerical simulations**: Section 7 (`ACH_16.tex`, lines 1013–1175, Table 1, and Figures 1–4) reports numerical experiments for a Sinai billiard test case (`μ_chaos = 1.8`, `N_chaos = 200`, `200×200` grid) and is not a set of deductive mathematical theorems; the underlying theoretical equations referenced there (Eqs. 14, 15, 32, and Section 3.3 convergence) are formalized in the analytical modules.
  - **Statement discrepancies**: Several formulas in `ACH_16.tex` require corrections to hold mathematically (including Zernike basis normalization, radial and 2D Zernike–Hankel Fourier prefactors, pointwise vs. pupil-averaged variance, finite-disk/independent-mode spectral consistency, trajectory transformation operator sample orthogonality, the unsquared Section 3.3 $L^2$ truncation bound, Appendix D monodromy composition, Appendix E $\gamma = 3/2$ uniform convergence and $\|Z_j\|_\infty$ bounds, Appendix F $\cos^2(C_j/2)$ Taylor coefficient, and Appendix G Dirac total-variation vs. weak-*/coarse-grained $L^1$ convergence). Each discrepancy is documented in `## Formalization Notes` alongside a compiling counterexample and a proved amended theorem.

## Module Structure

### Paper Formalization (`namespace Papers.arxiv_2506_16847`)

- [Papers/arxiv_2506_16847.lean](Papers/arxiv_2506_16847/): Root export module re-exporting all 11 paper submodules.
- [WavefrontOptics.lean](Papers/arxiv_2506_16847/WavefrontOptics.lean): Path/phase Lyapunov divergence and Berry–Hannay fractal PSD scaling (Sections 1.1.1–1.1.2), specular reflection geometric-wave duality, 3D eikonal gradient duality, Fresnel–Kirchhoff diffraction bound, and 2D chaotic map orbit surface height expansions (Sections 2.1–2.2).
- [WavefrontSWRF.lean](Papers/arxiv_2506_16847/WavefrontSWRF.lean): Appendix A.1–A.2 SWRF core (Wiener–Khinchin inversion via `MeasureTheory.spectralDensityTransform`, Zernike modal expansion, spectral weight formulas, and exact radial Zernike–Bessel transform).
- [SWRFConsistency.lean](Papers/arxiv_2506_16847/SWRFConsistency.lean): Appendix A.3.1 statistical realization, five-part consistency theorem, non-constant pointwise variance counterexample, and finite-disk / off-diagonal plane-wave spectral consistency counterexamples.
- [SWRFSpectralConsistency.lean](Papers/arxiv_2506_16847/SWRFSpectralConsistency.lean): Appendix A.3.1–A.5 repaired Zernike-projection spectral consistency, truncation $L^2$ mean-square bounds, Parseval total variance (`swrf_total_variance_parseval`), convergence criterion, and geometric-optics wave-vector correspondence.
- [ChaoticExpansion.lean](Papers/arxiv_2506_16847/ChaoticExpansion.lean): Plancherel- and pupil-normalized 2D Zernike Fourier transforms, Lyapunov-weighted chaotic modal weights (`summable_and_tsum_pupilChaoticWeight_le`), chaotic trajectory transformation operator (`integral_normSq_chaoticTransformOp_eq_one`, `erratum_chaoticTransformOp_not_eq_one_without_horth`), and modal coefficients (`chaoticModalCoeff`).
- [ChaoticExpansionConvergence.lean](Papers/arxiv_2506_16847/ChaoticExpansionConvergence.lean): OSA/ANSI single-index bijection (`zernikeOSAEquiv`), Section 3.3 $L^2$ truncation bounds (`chaotic_truncation_l2_sq_le`), and Appendix E polynomial weight decay (`chaoticWeight_le_osa_rpow`) and uniform convergence for $\gamma > 5/2$ and bandlimited surfaces.
- [ChaoticStructureAndLyapunov.lean](Papers/arxiv_2506_16847/ChaoticStructureAndLyapunov.lean): Spatial chaotic structure function and dilation scaling (Sections 1.1.3, 3.1), ergodic Birkhoff convergence of trajectory Fourier averages with logistic-map witness, Appendix B temporal Fourier diagonal reduction, Section 3.2 Jacobian cocycle and finite-time local Lyapunov exponents via `Matrix.singularValue` / `Matrix.spectralNorm`, shrinking-window convergence, ergodic frequency-space quadrature, and Appendix H invariant-measure justification of maximum-Lyapunov normalization (with logistic witness and $L^1$/$L^2$/mean counterexamples).
- [PoincareEquivalence.lean](Papers/arxiv_2506_16847/PoincareEquivalence.lean): Empirical Poincaré measures via `MeasureTheory.occupationMeasure`, normalized outward-flux SWRF surface density (`swrfOutwardFlux`, `swrfSurfaceDensity`, `swrfDensityMeasure`), pushforward measures, Birkhoff and Portmanteau weak-* and coarse-grained finite-partition $L^1$ convergence (Section 3.4, Appendix G), and total-variation counterexamples (`erratum_poincare_dirac_tv_dist`, `erratum_poincare_logistic_witness`).
- [BilliardDynamics.lean](Papers/arxiv_2506_16847/BilliardDynamics.lean): Annular and dispersing Sinai billiard linearized monodromy, angular-momentum conservation, parabolic vs. hyperbolic stability (Section 4.1, Appendix D), 4D area-preserving stadium billiard map (Section 4.2), logistic surface height and arcsine-measure Lyapunov integral evaluation to $\ln 2$ (Section 4.3), and Hénon and coupled logistic map Fréchet Jacobians and synchronization eigenvectors (Appendix C).
- [OpticalMetrics.lean](Papers/arxiv_2506_16847/OpticalMetrics.lean): Chaotic PSF and peak bound (Section 5.1), Strehl ratio factorizations for Gaussian and independent modes plus Appendix F small-amplitude Zernike pupil bounds (Section 5.2, Appendix F), and fractal MTF continuity/symmetry/dilation scaling (Section 5.3).
- [OpticalApplications.lean](Papers/arxiv_2506_16847/OpticalApplications.lean): Controlled beam homogenization via unit-disk convolution, speckle-variance trade-off optimization and first-order stationarity, and strictly convex regularized adaptive wavefront control (Section 6).

### Supporting Reusable Infrastructure (`PaperLib/` and Canonical Libraries)

- `PaperLib/Analysis/OrthogonalPolynomials/ZernikeFourier.lean`: Uniform sup-norm bounds for `Polynomial.zernikeRadial` and `Polynomial.zernikeDisk`, complex Zernike modes `Polynomial.zernikeComplex`, exact radial Zernike–Hankel transform against `Real.besselJ`, exact 2D Zernike–Hankel Fourier transforms, and Bessel/factorial/super-algebraic decay estimates.
- `PaperLib/Analysis/OrthogonalPolynomials/ZernikeHilbertBasis.lean`: Canonical valid Zernike index subtype `Polynomial.ValidZernikeIndex`, unit-disk probability measure `Polynomial.zernikeDiskMeasure`, Stone–Weierstrass $L^2(\mu_{\mathbb{D}}; \mathbb{K})$ completeness, `Polynomial.zernikeDiskHilbertBasis`, and plane-wave Fourier Parseval identity `Polynomial.tsum_normSq_fourier_zernikeDisk_eq_one`.
- Reused upstream carriers: `PaperLib.Analysis.OrthogonalPolynomials.Zernike` (`Polynomial.zernikeRadial`, `Polynomial.zernikeDisk`, `Polynomial.integral_zernikeDisk_mul`), `PaperLib.Analysis.Bochner.MatrixSpectralDensity` (`MeasureTheory.spectralDensityTransform`, `MeasureTheory.spectralCovTransform_spectralDensityTransform`), `PaperLib.Analysis.Matrix.SingularSubspacePerturbation` (`Matrix.singularValue`, `Matrix.spectralNorm`), `PaperLib.Dynamics.Interval.LogisticErgodic` (`Dynamics.logisticMap`, `Dynamics.arcsineMeasure`, `Dynamics.ergodic_fullLogisticMap_arcsineMeasure`), `PaperLib.Dynamics.Ergodic.OccupationWeakConvergence` (`MeasureTheory.occupationMeasure`, `MeasureTheory.ae_tendsto_occupationMeasure_map_of_ergodic`), `PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic`, `TauCeti.Analysis.Fourier.LpSpace`, `TauCeti.Analysis.SpecialFunctions.Beta`, `TauCeti.Analysis.Calculus.Gradient`, and `Mathlib.Probability.Distributions.Gaussian.Real`.

## Build & Verification

```bash
lake build \
  PaperLib.Analysis.OrthogonalPolynomials.ZernikeFourier \
  PaperLib.Analysis.OrthogonalPolynomials.ZernikeHilbertBasis
lake exe runLinter --no-build \
  PaperLib.Analysis.OrthogonalPolynomials.ZernikeFourier \
  PaperLib.Analysis.OrthogonalPolynomials.ZernikeHilbertBasis
lake exe axioms --module 'Papers.arxiv_2506_16847'
```
