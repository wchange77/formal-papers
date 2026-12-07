# Non-Convex Non-Local Flows for Saliency Detection (`arXiv:1805.09408v1`)

Lean 4 (`v4.36.0`) formalization of Iván Ramírez, Gonzalo Galiano, and Emanuele Schiavi,
*"Non-convex non-local flows for saliency detection"*, `arXiv:1805.09408v1` (submitted 2018-05-23,
latest version on arXiv).

## Formalization Notes

All items below refer strictly to the compiled LaTeX source `arxiv.tex`
of Iván Ramírez, Gonzalo Galiano, and Emanuele Schiavi, *"Non-convex non-local flows for saliency
detection"*, `arXiv:1805.09408v1` (2018-05-23). Each discrepancy is accompanied by a machine-checked
counterexample theorem in [`Papers/arxiv_1805_09408/Witnesses.lean`](Papers/arxiv_1805_09408/Witnesses.lean).

---

### 1. Missing Factor of `1/2` in the Gronwall Exponent of Theorem 1 (`arxiv.tex:558, 578, 586`)

- **Location**: Section 3.1, Theorem 1 (`arxiv.tex:547`), Eq. (11) (`arxiv.tex:558`), Eq. (13)
  (`arxiv.tex:578`), and `arxiv.tex:586–590`.
- **Printed text**:
  $$\frac{d}{dt}\int_\Omega |u^-|^2 + \alpha \int_\Omega K_{\varepsilon,p}(u) u^- + \frac{1}{r} \int_\Omega |u^-|^2 = a\int_\Omega |u^-|^2 + \int_\Omega b u^-\qquad (\text{Eq. (11), arxiv.tex:559}),$$
  $$\frac{d}{dt}\int_\Omega |u^-|^2 + \frac{1}{r} \int_\Omega |u^-|^2 \le \left(a + \frac{1}{2}\right)\int_\Omega |u^-|^2 + \frac{1}{2}\int_\Omega b^2\qquad (\text{Eq. (13), arxiv.tex:579}),$$
  followed at `arxiv.tex:586` by the integrated pointwise bound with
  $$C_1(t) = t \exp\bigl((a + \tfrac{1}{2}) t\bigr)$$
  (and at `arxiv.tex:590` by $C_2(t) = (a + 1/2) C_1(t) + 1/2$).
- **Mathematical correction**: Because $\frac{1}{2}\frac{d}{dt}\|u^-\|_{L^2}^2 = \langle u_t, -u^-\rangle$,
  the factor $\frac{1}{2}$ on the left-hand side of Eq. (11) doubles the right-hand side
  upon multiplying through by $2$, yielding
  $$\frac{d}{dt}\int_\Omega |u^-|^2 + \frac{2}{r}\int_\Omega |u^-|^2 \le (2a + 1)\int_\Omega |u^-|^2 + \int_\Omega b^2$$
  and the exponential growth rate $\exp((2a + 1)t)$ rather than $\exp((a + \tfrac{1}{2})t)$
  (likewise on the upper obstacle $(u - 1)^+$).
- **Formalization & Counterexample**: `ContinuousStability.lean` proves **Theorem 1** with the
  sound rate $\exp((2a + 1)t)$ (`negPart_pointwise_le_of_isYosidaApproxSolution`,
  `stability_of_integrable`, `stability_euclidean_domain`). In `Witnesses.lean`,
  `erratum_eq_esta1_c1_counterexample` constructs an explicit solution on $\Omega = (0, 1)^2$ with
  $a = 4$, $b \equiv 1$, $f \equiv 0$, $r = 1$ whose norm at $t = 4$ is
  $((e^{12} - 1)/3)^2 \mu(\Omega) > 4 e^{18} \mu(\Omega)$, strictly exceeding the printed
  $C_1(4) \|b\|_{L^2}^2$.

---

### 2. Sign Reversal in the Fréchet Differential $DJ_p^{\mathrm{nl}}(u)$ (`arxiv.tex:294`)

- **Location**: Section 2.2 (`arxiv.tex:294`).
- **Printed text**:
  $$DJ_p^{\mathrm{nl}}(u) = \int_\Omega w(x - y)\,|u(y) - u(x)|^{p-2}(u(y) - u(x))\,dy.$$
- **Mathematical correction**: Differentiating
  $$J_{\varepsilon,p}^{\mathrm{nl}}(u) = \frac{1}{4}\iint_{\Omega\times\Omega} w(x,y)\,\phi_{\varepsilon,p}\bigl(u(y)-u(x)\bigr)\,dy\,dx = \frac{1}{2p}\iint_{\Omega\times\Omega} w(x,y)\Bigl(\bigl(|u(y)-u(x)|^2 + \varepsilon^2\bigr)^{p/2} - \varepsilon^p\Bigr)\,dy\,dx$$
  (matching `arxiv.tex:309–314` and `VariationalModel.lean`) at $u$ along a test variation $v$ gives
  $$\langle DJ_{\varepsilon,p}^{\mathrm{nl}}(u), v\rangle = \frac{1}{2}\iint_{\Omega\times\Omega} w(x,y)\,k_{\varepsilon,p}(u(y)-u(x))\,(v(y)-v(x))\,dy\,dx = -\int_\Omega K_{\varepsilon,p}(u)(x)\,v(x)\,dx$$
  by symmetry of $w$ and oddness of $k_{\varepsilon,p}$. Thus $DJ_{\varepsilon,p}^{\mathrm{nl}}(u) = -K_{\varepsilon,p}(u)$, matching the Euler–Lagrange and evolution equations Eq. (4) (`arxiv.tex:299`), Eq. (6) (`arxiv.tex:439`), and Eq. (9) (`arxiv.tex:502`).
- **Formalization & Counterexample**: `VariationalModel.lean` proves
  `hasDerivAt_regNonlocalEnergy` with derivative $-\int K_{\varepsilon,p}(u)\,v\,d\mu$, and
  `Witnesses.lean` (`erratum_dj_nl_sign_counterexample`) verifies on $\Omega = (0, 1)$ with $w \equiv 1$,
  $p = 2$, $\varepsilon = 1$, $u(x) = v(x) = x$ that the directional derivative is $+1/12 > 0$
  whereas $+\int K_{1,2}(u)\,v\,dx = -1/12 < 0$.

---

### 3. Omitted `-1` Shift Inside $\gamma_r(u)$ After Eq. (9) (`arxiv.tex:513`)

- **Location**: Section 3.1, unnumbered display at `arxiv.tex:513` immediately following
  Eq. (9) (`arxiv.tex:502`).
- **Printed text**: While Eq. (9) (`arxiv.tex:502`) itself writes
  $\gamma_r(u - 1)$, its expansion at `arxiv.tex:513` prints
  $$\gamma_r(u(t,x)) = \frac{1}{r}\bigl(u(t,x) - 1\bigr)\chi_1(t,x),$$
  where $\gamma_r = \frac{1}{r}(I - (I + r\gamma)^{-1})$ is the Yosida approximation of the
  maximal monotone graph $\gamma(s) = \{0\}$ for $s < 0$, $[0, \infty)$ for $s = 0$, and $\emptyset$
  for $s > 0$.
- **Mathematical correction**: Because the upper-obstacle graph in Eq. (9) is
  $\gamma(u - 1)$ (shifted so its boundary sits at $u = 1$), its Yosida approximation is
  $\gamma_r(u - 1) = \frac{1}{r}(u - 1)\chi_1(u)$, whereas the unshifted $\gamma_r(u) = \frac{1}{r}\max(u, 0)$
  takes the value $1/(2r) \ne 0$ at $u = 1/2$.
- **Formalization & Counterexample**: `YosidaObstacle.lean` proves
  `yosidaApprox_gammaGraph` ($\gamma_r(s) = r^{-1}\max(s, 0)$) and the shifted identity
  `yosidaPenalty_eq_chi`. `Witnesses.lean` (`erratum_gamma_r_shift_counterexample`) verifies at
  $u = 1/2$, $r = 1$ that $\gamma_1(1/2) = 1/2 \ne 0 = (1/1)(1/2 - 1)\chi_1(1/2) = \gamma_1(1/2 - 1)$.

---

### 4. Notation Conflation Between $P_j(u^n)$ and $P_{\varepsilon,r}(u^n)$ in Remark 1 (`arxiv.tex:815`)

- **Location**: Section 4.1, Remark 1 (`arxiv.tex:815`).
- **Printed text**:
  > *"The stability result for the time continuous problem (10) stated in Theorem 1 may be adapted with minor changes to the semi-implicit time discrete problem $P_j(u^n)$ (15)."*
- **Mathematical correction**: Remark 1 writes $P_j(u^n)$ (defined in Eq. (17),
  `arxiv.tex:795`, where the indicator multipliers $\chi_{0,j}^{n+1}, \chi_{1,j}^{n+1}$ are
  frozen at the previous inner iterate $u_j^{n+1}$) while citing Eq. (15)
  ($P_{\varepsilon,r}(u^n)$, `arxiv.tex:761`, where the multipliers $\chi_0, \chi_1$ are
  evaluated at the unknown $u^{n+1}$). A solution $u_{j+1}^{n+1}$ of the linearized inner step
  $P_j(u^n)$ (Eq. (17)) solves the nonlinear semi-implicit step
  $P_{\varepsilon,r}(u^n)$ (Eq. (15)) at fixed points of the inner iteration (or
  whenever $\chi_i(u_j^{n+1}) = \chi_i(u_{j+1}^{n+1})$ for $i = 0, 1$), but not when the active
  obstacle set changes between $u_j^{n+1}$ and $u_{j+1}^{n+1}$.
- **Formalization & Counterexample**: `TimeDiscretization.lean` formalizes the discrete $L^2$
  stability estimate of Remark 1 (`discrete_stability_remark1` and
  `discrete_stability_uniform_of_half`) directly for solutions of the semi-implicit problem
  `IsTimeDiscreteYosidaStep` (Eq. (15)) under the step-size condition
  $\tau(2a + 1) < 1$. In `Witnesses.lean`, `erratum_remark1_frozen_multiplier_counterexample`
  constructs an explicit inner step with $u_j^{n+1} = 1/4 > 0$ and $u_{j+1}^{n+1} = -1/2 < 0$
  solving `IsIteratedYosidaStep` ($P_j(u^n)$) while failing `IsTimeDiscreteYosidaStep`
  ($P_{\varepsilon,r}(u^n)$).

---

### 5. Missing Parentheses Around `(u^n[k] - τ b[k])` in Eq. (21) (`arxiv.tex:971, 975`)

- **Location**: Section 5, Eq. (21) (`arxiv.tex:971`) and `arxiv.tex:975`.
- **Printed text**:
  $$u^{n+1}[k] = \frac{\tau\alpha}{1 - \tau a}\sum_{m\in I_B^k} w[k,m]\,k_{\varepsilon,p}(u^n[m]-u^n[k]) + u^n[k] - \tau b[k],$$
  omitting the factor $(1 - \tau a)^{-1}$ on $u^n[k] - \tau b[k]$ (and printing $\tilde u^{n+1}[k]$
  on both sides of the truncation line at `arxiv.tex:975`).
- **Mathematical correction**: Solving $(1 - \tau a)u^{n+1}[k] - \tau\alpha K_{\varepsilon,p}(u^n)[k] = u^n[k] - \tau b[k]$ (Eq. (20), `arxiv.tex:962`) for $u^{n+1}[k]$ divides the entire right-hand side by $(1 - \tau a)$, giving
  $$u^{n+1}[k] = \frac{1}{1 - \tau a}\Bigl(\tau\alpha K_{\varepsilon,p}(u^n)[k] + u^n[k] - \tau b[k]\Bigr),$$
  which agrees with the kernel-based formula Eq. (23) (`arxiv.tex:1005`).
- **Formalization & Counterexample**: `SpatialAndKernelScheme.lean` defines `explicitUnclampedUpdate`
  with the global $(1 - \tau a)^{-1}$ factor so that Step 1 of `kernelBasedStep` agrees identically
  with `explicitUnclampedUpdate` (`kernelBasedStep_pre_eq_explicitUnclamped`). `Witnesses.lean`
  (`erratum_ec_patch_parentheses_counterexample`) verifies for $w = 0$, $a = 1$, $\tau = 1/2$,
  $u^n = 1/2$, $b = 1/2$ that the printed Eq. (21) expression evaluates to $1/4 \ne 1/2$.

## Source & Attribution

- **Title**: *Non-convex non-local flows for saliency detection*
- **Author(s)**: Iván Ramírez, Gonzalo Galiano, Emanuele Schiavi
- **Copyright**: Copyright © 2018 Iván Ramírez, Gonzalo Galiano, Emanuele Schiavi (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/1805.09408> (`arXiv:1805.09408v1`); arXiv cs.CV (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Axioms**: Verified strictly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero `sorry`s and zero extra axioms.
- **Formalized content**: All mathematical definitions, energy functionals, first-variation
  identities, maximal monotone subdifferential decompositions, Yosida approximations, continuous
  $L^2$-stability bounds (**Theorem 1**), semi-implicit discrete $L^2$-stability bounds
  (**Remark 1**), 2D/3D spatial discretizations, truncated explicit patch updates, quantized
  kernel-based convolution schemes, non-vacuous intended-domain witnesses, and machine-checked
  counterexamples for all five formalization notes in `arxiv.tex`.
- **Empirical experiments**: Numerical segmentation experiments and tables on the BRATS2015 dataset
  (Section 6, Figures 1–5, Tables 1–2) are empirical evaluations outside the theorem scope.

## Module Architecture & Source Correspondence

| Module | `arxiv.tex` Section / Equations | Main Lean Declarations (`Papers.arxiv_1805_09408`) |
|:--- |:--- |:--- |
| `VariationalModel.lean` | Sections 2.1–2.3, 3, 4.1–4.2 (Eqs. (1), (3), (5), (7), (8), (16)) | `radialTranslateKernel`, `gaussianSpatialKernel`, `phiReg`, `diffKernel`, `semiImplicitKernel`, `nonlocalFlux`, `semiImplicitNonlocalFlux`, `fidelityEnergy`, `localPLaplacianEnergy`, `nonlocalPLaplacianEnergy`, `regNonlocalEnergy`, `saliencyConcaveEnergy`, `saliencyParamA`, `saliencyParamB`, `hasDerivAt_regNonlocalEnergy`, `hasDerivAt_fidelity_add_saliencyConcave` |
| `YosidaObstacle.lean` | Section 3 (Eqs. (6), (9), (12)) | `betaGraph`, `gammaGraph`, `isMaximalMonotone_betaGraph`, `isMaximalMonotone_gammaGraph`, `subdifferential_indicator_unit_eq_beta_add_gamma`, `yosidaApprox_betaGraph`, `yosidaApprox_gammaGraph`, `chiZero`, `chiOne`, `yosidaPenalty`, `integral_nonlocalFlux_mul_eq`, `integral_nonlocalFlux_mul_self_nonpos_of_integrable`, `integral_semiImplicitNonlocalFlux_mul_self_nonpos_of_integrable` |
| `EvolutionCalculus.lean` | Section 3.1 (Eqs. (11), (13), (14)) | `negPartLp`, `posOnePartLp`, `halfNormSq`, `halfNormSqNegPart`, `halfNormSqPosOnePart`, `evolutionSpace_integral_fderiv_eq_sub`, `intervalIntegral_comp_value_eq_toContinuousMap`, `evolutionSpace_gronwall_energy` |
| `ContinuousStability.lean` | Sections 3, 3.1 (Eqs. (6), (9), (10), (13), (14), Theorem 1) | `IsMultivaluedObstacleSolution`, `ae_mem_Icc_of_isMultivaluedObstacleSolution`, `IsYosidaApproxSolution`, `negPart_pointwise_le_of_isYosidaApproxSolution`, `norm_sq_le_of_isYosidaApproxSolution`, `stability_of_integrable`, `stability_finiteMeasure_of_le_two`, `stability_finiteMeasure_unit_init`, `stability_euclidean_domain` |
| `TimeDiscretization.lean` | Section 4.1 (Eqs. (15), (17), (18), Remark 1) | `timeStepSize`, `rSeq`, `IsTimeDiscreteYosidaStep`, `IsIteratedYosidaStep`, `linfDiffBound`, `discrete_step_negPart_ineq`, `discrete_step_posOnePart_ineq`, `discrete_stability_remark1`, `discrete_stability_uniform_of_half` |
| `SpatialAndKernelScheme.lean` | Sections 4.2, 5 (Eqs. (19)–(23)) | `pixelCoord`, `voxelCoord`, `kernelBallIndex`, `discreteGaussianWeight`, `discreteNonlocalFlux`, `discreteSemiImplicitFlux`, `IsSpaceTimeIteratedStep`, `clampUnit`, `explicitUnclampedUpdate`, `explicitTruncatedUpdate`, `quantizedNonlocalFlux`, `IsQuantizationPartition`, `quantizeNearest`, `kernelBasedStep` |
| `Witnesses.lean` | Sections 2.2, 3.1, 4.1–4.2, 5 | `witnessOmega`, `witnessYosidaTrajectory`, `witness_inhabits_isYosidaApproxSolution`, `witness_satisfies_theorem1`, `discrete_2d_pixel_and_quantized_witness`, `erratum_eq_esta1_c1_counterexample`, `erratum_dj_nl_sign_counterexample`, `erratum_gamma_r_shift_counterexample`, `erratum_remark1_frozen_multiplier_counterexample`, `erratum_ec_patch_parentheses_counterexample` |
