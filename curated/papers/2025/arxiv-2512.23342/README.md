# Multi-Resolution Deconvolution (`arXiv:2512.23342`)

Lean 4 formalization of the analytical framework and main theorems of *Multi-resolution
deconvolution* (`arXiv:2512.23342`, *Inverse Problems*, DOI:
`10.1088/1361-6420/ae832b`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

The notes below record mathematical statement discrepancies identified during formalization of the
compiled source `main.tex` (Mirza Karamehmedović, Pierre Maréchal,
Martin Sæbye Carøe, and Lara Baalbaki, *Multi-resolution deconvolution*, `arXiv:2512.23342`),
together with compiling Lean 4 counterexamples on genuine carriers and sharp amended statements.

### Note

#### 1. Theorem 3: unscaled additive noise amplitude

- **Source location**: `main.tex`, Section 2, Theorem 3
  (lines 509–521, `arXiv:2512.23342v1`).
- **Note**: Theorem 3 states that for fixed constants $a \ge 1$, $b, c, d > 0$ with
  $a^{-1} \langle\xi\rangle^{-b} \le |\widehat{\gamma}(\xi)|$ and
  $|1 - \widehat{\phi}(\xi)| \le c |\xi|^d$, and for all noise terms $\delta$ satisfying
  $|\widehat{\delta}(\xi)| \le E \langle\xi\rangle^\sigma$ with $\sigma < -n - b - d$, the error
  satisfies $|f(x) - f_{\alpha,\beta}^{(\delta)}(x)| = O((\alpha\beta(x))^d)$ as $\alpha \to 0$
  uniformly in $x \in \mathbb{R}^n$. In line 519 of the proof, the noise integral
  $\int_{\mathbb{R}^n} \frac{|\widehat{\phi}(\alpha\beta(x)\xi)|}{|\widehat{\gamma}(\xi)|}
  |\widehat{\delta}(\xi)| \, d\xi$ is bounded by
  $a c E (\alpha\beta(x))^d \int_{\mathbb{R}^n} \langle\xi\rangle^{b + d + \sigma} \, d\xi$,
  applying the bound $|1 - \widehat{\phi}(\alpha\beta(x)\xi)| \le c (\alpha\beta(x))^d |\xi|^d$
  to $|\widehat{\phi}(\alpha\beta(x)\xi)|$. Because $\widehat{\phi}(0) = 1$,
  $|\widehat{\phi}(\alpha\beta(x)\xi)| \to 1$ as $\alpha \searrow 0$, so for fixed nonzero noise
  $\delta$ (with amplitude $E$ independent of $\alpha$), the noise contribution approaches the
  nonzero limit $\int_{\mathbb{R}^n} e^{2\pi i x\xi} (\widehat{\delta}(\xi) / \widehat{\gamma}(\xi))
  \, d\xi$ rather than vanishing at rate $O((\alpha\beta(x))^d)$.
- **Compiling counterexample**:
  `Papers.arxiv_2512_23342.exists_theorem3_unscaled_noise_counterexample` in
  `Papers/arxiv-2512.23342/ErrataCounterexamples.lean`. On $\mathbb{R}^1$, choosing
  $\gamma(x) = \phi(x) = \frac{1}{2} e^{-|x|} \in L^1 \cap L^2$ (with Fourier transform
  $(1 + (2\pi\xi)^2)^{-1}$), $\beta \equiv 1$, $f = 0$, $a = c = 4\pi^2$, $b = d = 2$, $E = 8$,
  $\sigma = -6 < -1 - 2 - 2$, and $\delta = \gamma \ast (\gamma \ast \gamma)$ satisfies every
  standing and local hypothesis of Theorem 3, while $R_{\alpha,\beta}(0 + \delta)(0) \to 1/4 \neq 0$
  as $\alpha \searrow 0$.
- **Amended statements** (`Papers/arxiv-2512.23342/ConvergenceRates.lean`):
  - `Papers.arxiv_2512_23342.norm_sub_reconstructOp_noiseless_le` and
    `Papers.arxiv_2512_23342.eLpNorm_sub_reconstructOp_noiseless_le`: exact $O((\alpha\beta(x))^d)$
    pointwise and $L^p$ rates for noiseless data ($E = 0$).
  - `Papers.arxiv_2512_23342.norm_sub_reconstructOp_noisy_le`: sharp bias-plus-noise bound
    separating the $O((\alpha\beta(x))^d)$ regularization bias from the $O(E)$ noise floor
    $a (1 + c C_\beta^d) E \cdot 2\pi^{n/2} / (\Gamma(n/2)|n + b + d + \sigma|)$ for all
    $\sigma < -n - b - d$ directly from $|1 - \widehat{\phi}(\zeta)| \le c |\zeta|^d$ (with zero
    boundedness hypothesis on $\widehat{\phi}$), alongside
    `Papers.arxiv_2512_23342.norm_sub_reconstructOp_noisy_le_of_bdd` for $\sigma < -n - b$ when
    $|\widehat{\phi}| \le M_\phi$.
  - `Papers.arxiv_2512_23342.norm_sub_reconstructOp_noisy_scaled_le` and
    `Papers.arxiv_2512_23342.eLpNorm_sub_reconstructOp_noisy_scaled_le` (together with
    `Papers.arxiv_2512_23342.norm_sub_reconstructOp_noisy_scaled_le_of_bdd` and
    `Papers.arxiv_2512_23342.eLpNorm_sub_reconstructOp_noisy_scaled_le_of_bdd`): uniform
    $O((\alpha\beta(x))^d)$ pointwise and $L^p$ rates when $E \le E_0 \alpha^d$.

#### 2. Remark 2: negative exponents $s \le -n$ under the homogeneous weight $|\xi|^s$

- **Source location**: `main.tex`, Section 2, Remark 2
  (lines 487–507, `arXiv:2512.23342v1`).
- **Note**: Line 488 defines $A^s(\mathbb{R}^n)$ for $s \in \mathbb{R}$ as the space of
  functions $u$ with $|\xi|^s \widehat{u} \in L^1(\mathbb{R}^n)$, while line 498 uses the
  inequality $|\xi|^s \le \langle\xi\rangle^s = (1 + |\xi|)^s$, which reverses for $s < 0$.
  Consequently, the inclusions $C_0^\infty(\mathbb{R}^n) \subset \mathcal{S}(\mathbb{R}^n) \subset
  H^\infty(\mathbb{R}^n) \subset A^s(\mathbb{R}^n)$ for all real $s$ (bullet 1) and
  $L^2(\mathbb{R}^n) = H^0(\mathbb{R}^n) \subset A^{-n/2 - \varepsilon}(\mathbb{R}^n)$ for all
  $\varepsilon > 0$ (bullet 2) fail whenever $s \le -n$ (respectively $\varepsilon \ge n/2$) for
  functions with $\widehat{f}(0) \neq 0$, since $|\xi|^s$ is not locally integrable at $\xi = 0$.
- **Compiling counterexample**:
  `Papers.arxiv_2512_23342.exists_remark2_negative_weight_counterexample` in
  `Papers/arxiv-2512.23342/ErrataCounterexamples.lean` proves that the normalized Gaussian
  $f(x) = e^{-\pi \|x\|^2} \in L^1(\mathbb{R}) \cap L^2(\mathbb{R}) \cap C^\infty(\mathbb{R})$
  does not belong to `MemFourierWeightSpace (-1 : ℝ) f` ($s = -1 = -n/2 - 1/2$ in dimension
  $n = 1$).
- **Amended statements** (`Papers/arxiv-2512.23342/BracketIntegrals.lean`):
  - `Papers.arxiv_2512_23342.integrableOn_closedBall_norm_rpow`,
    `Papers.arxiv_2512_23342.memFourierWeightSpace_of_weighted_memLp_two_of_gt_neg_dim`,
    `Papers.arxiv_2512_23342.memFourierWeightSpace_of_memSobolev_of_gt_neg_dim`,
    `Papers.arxiv_2512_23342.schwartz_memFourierWeightSpace_of_gt_neg_dim`,
    `Papers.arxiv_2512_23342.smooth_compactSupport_memFourierWeightSpace_of_gt_neg_dim`, and
    `Papers.arxiv_2512_23342.memFourierWeightSpace_neg_half_dim_sub_of_memLp_two`: sharp Sobolev,
    Schwartz, $C_c^\infty$, and $L^2$ inclusions into $A^s(\mathbb{R}^n)$ under the homogeneous
    weight $|\xi|^s$ across the full locally integrable range $s > -n$ (and $0 < \varepsilon < n/2$).
  - `Papers.arxiv_2512_23342.integrable_bracket_rpow_mul_fourier_of_memLp_two`: $L^1 \cap L^2$
    inclusion under the bracket weight $\langle\xi\rangle^{-n/2 - \varepsilon} |\widehat{f}(\xi)|
    \in L^1(\mathbb{R}^n)$ for every $\varepsilon > 0$.

#### 3. Theorem 2: Fourier zeros of $\gamma$ and Case (2) continuity of $\widehat{\phi}$ at $0$

- **Source location**: `main.tex`, Section 2, Theorem 2
  (lines 468–485, `arXiv:2512.23342v1`).
- **Note**: Theorem 2 states that under Assumption 1 ($\widehat{\gamma}(0) \neq 0$,
  $\widehat{\phi}(\xi) = 1 \iff \xi = 0$, $f, g \in L^1 \cap L^2$) and the hypotheses of Theorem 1,
  $\lim_{\alpha \searrow 0} R_{\alpha,\beta} g(x) = f(x)$ pointwise. Two hypotheses used in lines
  481–484 of the proof are unstated in Theorem 2:
  1. The multiplier $|\widehat{\gamma}(\xi)|^2 \widehat{\phi}(\alpha\beta(x)\xi) /
     (|\widehat{\gamma}(\xi)|^2 + |1 - \widehat{\phi}(\alpha\beta(x)\xi)|^2)$ converges to $1$ as
     $\alpha \searrow 0$ only at frequencies where $\widehat{\gamma}(\xi) \neq 0$; wherever
     $\widehat{\gamma}(\xi) = 0$, the multiplier is identically $0$ for all $\alpha > 0$, so
     frequency components of $f$ in $\{\xi : \widehat{\gamma}(\xi) = 0\}$ lie in $\ker T_\gamma$ and
     cannot be recovered from $g = \gamma \ast f$.
  2. In Case (2) of Theorem 1 ($\phi \in L^2(\mathbb{R}^n)$ without $\phi \in L^1(\mathbb{R}^n)$),
     Plancherel's theorem places $\widehat{\phi}$ in $L^2(\mathbb{R}^n)$ rather than
     $C_0(\mathbb{R}^n)$, so $\widehat{\phi}(\xi) = 1 \iff \xi = 0$ does not imply continuity of
     $\widehat{\phi}$ at $0$ ($\lim_{\alpha \searrow 0} \widehat{\phi}(\alpha\beta(x)\xi) = 1$),
     even when $\widehat{\gamma}(\xi) \neq 0$ everywhere and $\gamma, f \in \mathcal{S}(\mathbb{R}^n)$.
- **Compiling counterexamples** (`Papers/arxiv-2512.23342/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2512_23342.exists_theorem2_kernel_zeros_counterexample`: constructs a Schwartz
    kernel $\gamma \in \mathcal{S}(\mathbb{R}) \subset C^\infty(\mathbb{R}) \cap L^1(\mathbb{R})
    \cap L^2(\mathbb{R})$ whose Fourier transform $\widehat{\gamma}$ is a smooth bump supported in
    $[-1/4, 1/4]$ with $\widehat{\gamma}(0) = 1 \neq 0$, together with Gaussian $\phi = f$,
    $\beta \equiv 1$, and $g = \gamma \ast f$. All hypotheses of Assumption 1 and Theorems 1–2 hold,
    yet $\|R_{\alpha,\beta} g(0)\| \le 1/2 < 1 = f(0)$ for all $\alpha \in \mathbb{R}$, so
    $R_{\alpha,\beta} g(0)$ does not converge to $f(0)$ as $\alpha \searrow 0$.
  - `Papers.arxiv_2512_23342.exists_theorem2_case2_discontinuous_mollifier_counterexample`: on
    $\mathbb{R}^1$, with zero-free Gaussian $\gamma = f$ ($\widehat{\gamma}(\xi) \neq 0$ for all
    $\xi$), $\beta \equiv 1$, $g = \gamma \ast f$, and a genuine $L^2(\mathbb{R}^1)$ mollifier
    $\phi = \mathcal{F}^{-1} \psi$ whose $L^2$ Fourier transform $\psi$ satisfies $|\psi| \le 1$,
    $\psi(\zeta) = 1 \iff \zeta = 0$, and $\psi(\zeta) = i$ for $0 < \|\zeta\| \le 1$, the real part
    of $R_{\alpha,\beta} g(0)$ vanishes for all $\alpha > 0$ while $f(0) = 1$, giving a counterexample to Case (2)
    convergence both for $\psi$ and for the $L^2$ Fourier transform representative of $\phi$.
- **Amended statements** (`Papers/arxiv-2512.23342/PointwiseConvergence.lean`):
  - `Papers.arxiv_2512_23342.tendsto_reconstructOp_pointwise_of_ker_zero`,
    `Papers.arxiv_2512_23342.tendsto_reconstructOp_pointwise_of_bdd_kernel`, and
    `Papers.arxiv_2512_23342.tendsto_reconstructOp_pointwise_of_integrable_fourier_data`:
    pointwise convergence under continuity of $\widehat{\phi}$ at $0$ and the sharp support
    condition $\widehat{\gamma}(\xi) = 0 \implies \widehat{f}(\xi) = 0$ a.e. (covering bounded
    $\widehat{\phi}$, unbounded $\widehat{\phi} \in L^2$ with bounded $\widehat{\gamma}$, and
    unbounded $\widehat{\phi}, \widehat{\gamma}$ when $\widehat{f}, \widehat{g} \in L^1$).
  - `Papers.arxiv_2512_23342.tendsto_reconstructOp_pointwise`,
    `Papers.arxiv_2512_23342.tendsto_reconstructOp_pointwise_of_integrable`, and
    `Papers.arxiv_2512_23342.tendsto_reconstructOp_pointwise_of_memLp_two`: specializations when
    $\widehat{\gamma}(\xi) \neq 0$ a.e.

#### 4. Theorem 4: radial decay exponent $d > n$ and two-sided bound on $\Phi$

- **Source location**: `main.tex`, Section 2, Theorem 4
  (lines 525–565, `arXiv:2512.23342v1`).
- **Note**: Lines 527–544 assume only the one-sided bound $\Phi(t) \le c (1 + t)^{-d}$ for
  some $c, d > 0$ (without $d > n$ or $|\Phi(t)| \le c (1 + t)^{-d}$) and conclude that the
  Schwartz kernel $k_{\alpha,\beta}(x, y) = \int_{\mathbb{R}^n} e^{2\pi i \xi (x - y)}
  p_{\alpha,\beta}(x, \xi) \, d\xi$ is defined on $\Omega^2$ and satisfies the
  $O((\alpha \inf_{x \in \Omega} \beta(x))^{-n - b})$ $L^p(\Omega)$ stability bound; in addition,
  line 557 of the proof evaluates $\int_{\mathbb{R}^n} \langle\xi\rangle^b (1 + B |\xi|)^{-d} \,
  d\xi$, which converges only when $d > n + b$. When $0 < d \le n$, even for nonnegative continuous
  $\Phi$ with $\phi \in L^2(\mathbb{R}^n)$ and genuine $T \in \mathcal{E}'(\mathbb{R}^n)$,
  $p_{\alpha,\beta}(x, \cdot)$ can fail to be Lebesgue integrable; likewise, under a one-sided upper
  bound $\Phi(t) \le c (1 + t)^{-d}$ without a lower bound on $\Phi(t)$, negative values of $\Phi$
  prevent integrability of $p_{\alpha,\beta}(x, \cdot)$ even when $d > n + b$.
- **Compiling counterexamples** (`Papers/arxiv-2512.23342/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2512_23342.exists_theorem4_small_decay_counterexample`: on $\mathbb{R}^3$, the
    Dirac distribution $T = \delta_0 \in \mathcal{E}'(\mathbb{R}^3)$ (`compactDistribFourier T ≡ 1`,
    $a = 1, b = 1$) and a genuine $\phi \in L^2(\mathbb{R}^3)$ obtained via $L^2$ Fourier inversion
    of the continuous radial profile $\Phi(t) = (1 + |t|)^{-2} \ge 0$ ($c = 1, d = 2 \le 3$) satisfy
    all stated hypotheses of Theorem 4, yet `deconvSymbol` at $x = 0$ is not integrable on
    $\mathbb{R}^3$ (both for $\xi \mapsto \Phi(\|\xi\|)$ and for the $L^2$ Fourier transform of
    $\phi$).
  - `Papers.arxiv_2512_23342.exists_theorem4_signed_profile_counterexample`: on $\mathbb{R}^3$,
    the Dirac distribution $T = \delta_0 \in \mathcal{E}'(\mathbb{R}^3)$ ($a = 1, b = 1$) and a
    genuine $\phi \in L^2(\mathbb{R}^3)$ obtained via $L^2$ Fourier inversion of the continuous
    signed profile $\Phi(t) = (1 - 2|t|)(1 + |t|)^{-3}$ satisfy $\Phi(t) \le 8 (1 + t)^{-5}$ for
    $t \ge 0$ ($c = 8, d = 5 > 3 + 1 = n + b$) and $\Phi(\|\xi\|) = 1 \iff \xi = 0$, yet
    `deconvSymbol` at $x = 0$ is not integrable on $\mathbb{R}^3$ (both for
    $\xi \mapsto \Phi(\|\xi\|)$ and for the $L^2$ Fourier transform of $\phi$).
  - `Papers.arxiv_2512_23342.not_integrable_bracket_rpow_mul_dilated_of_le`: for all $n \ge 1$,
    $b \ge 0$, $d \le n + b$, and $B > 0$, the proof's intermediate integral
    $\int_{\mathbb{R}^n} \langle\xi\rangle^b (1 + B \|\xi\|)^{-d} \, d\xi$ diverges.
- **Amended statements** (`Papers/arxiv-2512.23342/StabilityTradeoff.lean`):
  - `Papers.arxiv_2512_23342.norm_deconvSymbol_le_of_radial_gt_dim` and
    `Papers.arxiv_2512_23342.eLpNorm_reconstructOp_sub_le_cInf_of_gt_dim`: sharp Theorem 4
    $O((\alpha \inf_{x \in \Omega} \beta(x))^{-n - b})$ $L^p(\Omega)$ stability bound across the
    full range $d > n$ under $|\Phi(t)| \le c (1 + t)^{-d}$ on finite-measure $\Omega$.
  - `Papers.arxiv_2512_23342.norm_deconvKernel_le`,
    `Papers.arxiv_2512_23342.eLpNorm_kernelOp_sub_le`,
    `Papers.arxiv_2512_23342.eLpNorm_reconstructOp_sub_le_of_support`, and
    `Papers.arxiv_2512_23342.eLpNorm_reconstructOp_sub_le_cInf`: direct radial-integral form for
    $d > n + b$ under $|\Phi(t)| \le c (1 + t)^{-d}$.

## Source & Attribution

- **Title**: *Multi-resolution deconvolution*
- **Authors**: Mirza Karamehmedović, Pierre Maréchal, Martin Sæbye Carøe, and Lara Baalbaki
- **Copyright**: Copyright © 2025–2026 Mirza Karamehmedović, Pierre Maréchal, Martin Sæbye
  Carøe, and Lara Baalbaki (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2512.23342](https://arxiv.org/abs/2512.23342)
  (`arXiv:2512.23342v1`, 2025; published 2026 in *Inverse Problems*, DOI:
  [https://doi.org/10.1088/1361-6420/ae832b](https://doi.org/10.1088/1361-6420/ae832b))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed under CC BY 4.0 without warranties
  of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2512.23342.lean`,
  `Papers/arxiv-2512.23342/*.lean`, and `README.md`) is an AI-generated adaptation
  translating and formalizing the mathematical definitions, statements, and proofs of the source
  preprint in Lean 4, including the statement clarifications and repairs documented in
  `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

This formalization covers the analytical theory in Sections 1 and 2 of `main.tex`
(`arXiv:2512.23342`):

- Standing assumptions and operator definitions (Section 1 and Assumption 1): mollifier dilation
  $\phi_\beta(x) = \beta^{-n}\phi(\beta^{-1}x)$ and its Fourier transform
  $\widehat{\phi}_\beta(\xi) = \widehat{\phi}(\beta \xi)$, bounded spatially varying resolution
  profiles $\beta$, admissible mollifiers, the filter symbol $p_{\alpha,\beta}(x,\xi)$, the
  reconstruction operator $R_{\alpha,\beta} g$, and the associated Schwartz kernel
  $k_{\alpha,\beta}(x, y)$.
- Variational optimality (Section 1): Young's $L^1 \ast L^2 \to L^2$ inequality,
  explicit $L^2(\mathbb{R}^n)$ minimizers constructed via unitary $L^2$ Fourier inversion for both
  the mollified-data and unmollified-data constant-resolution functionals over all $g, u \in
  L^2(\mathbb{R}^n)$, exact Pythagorean decompositions, global $L^2$ minimization and a.e.
  uniqueness, and almost-everywhere agreement with `reconstructOp`.
- Remark 2 (Section 2): radial integrability and explicit upper bound for
  $\int_{\mathbb{R}^n} \langle\xi\rangle^\sigma \, d\xi$ ($\sigma < -n$), Sobolev, Schwartz, and
  $C_c^\infty$ inclusions into $A^s(\mathbb{R}^n)$ across the sharp locally integrable range
  $s > -n$, bracket-weighted $L^2$ inclusion, and $L^\infty$ boundedness for $u \in L^1 \cap A^s$
  ($s \ge 0$).
- Theorem 1 and Remark 1 (Section 2): pointwise integrability and
  Cauchy–Schwarz norm bounds for $R_{\alpha,\beta} g(x)$ in both Case (1) ($\gamma \in L^2$,
  $\phi \in L^1$) and Case (2) ($\widehat{\gamma}$ a.e. well-defined, $\phi \in L^2$), together
  with the uniform positive lower bound on the filter denominator under Assumption 1 and the
  Remark 1 specializations for $C_c^\infty(\mathbb{R}^n)$, $L^p(\mathbb{R}^n)$ ($1 \le p \le 2$,
  via Hausdorff–Young), and $\mathcal{E}'(\mathbb{R}^n)$ (smoothness of the localized Fourier
  transform).
- Theorem 2 (Section 2): pointwise convergence
  $\lim_{\alpha \searrow 0} R_{\alpha,\beta} g(x) = f(x)$ via dominated convergence under
  continuity of $\widehat{\phi}$ at $0$ and the sharp kernel support condition
  $\widehat{\gamma}(\xi) = 0 \implies \widehat{f}(\xi) = 0$ a.e. (and specializations when
  $\widehat{\gamma}(\xi) \neq 0$ a.e., covering bounded $\widehat{\phi}$, unbounded
  $\widehat{\phi} \in L^2$ with bounded $\widehat{\gamma}$, and unbounded $\widehat{\phi},
  \widehat{\gamma}$ under $\widehat{f}, \widehat{g} \in L^1$), together with the explicit Fourier
  error integral bound (see `## Formalization Notes`).
- Theorem 3 (Section 2): pointwise and $L^p$ convergence rates
  $O((\alpha\beta(x))^d)$ in the noiseless regime, the sharp bias-plus-noise error decomposition
  for noisy data $g + \delta$ directly under $|1 - \widehat{\phi}(\zeta)| \le c |\zeta|^d$ and
  $\sigma < -n - b - d$ (with bounded-mollifier refinements for $\sigma < -n - b$), and the
  repaired $O((\alpha\beta(x))^d)$ pointwise and $L^p$ rates under scaled noise
  $E \le E_0 \alpha^d$ (see `## Formalization Notes`).
- Theorem 4 (Section 2): radial symbol and Schwartz kernel bounds, Fubini
  representation $R_{\alpha,\beta} g(x) = \int_\Omega k_{\alpha,\beta}(x, y) g(y) \, dy$ for data
  supported on $\Omega$, and the uniform $L^p(\Omega) \to L^p(\Omega)$ stability bound
  $O((\alpha \inf_{x \in \Omega} \beta(x))^{-n - b})$ for all $p \in [1, \infty]$ across both
  $d > n$ and $d > n + b$ under $|\Phi(t)| \le c (1 + t)^{-d}$ via Schur's test (see `## Formalization Notes`).
- Concrete intended-domain witnesses in dimensions $n \ge 1$ (including $n = 1$ and $n = 2$)
  jointly instantiating variational optimality and Theorems 1–4 (both noiseless and nonzero
  scaled-noise regimes) with non-constant two-valued region-of-interest resolution profiles $\beta$
  (from Section 3.3), Gaussian and two-sided exponential (Lorentzian) kernels, and compiling
  counterexamples for all four items in `## Formalization Notes`.

Section 3 (numerical discretization and 1D/2D MATLAB phantom experiments) is outside the analytical
theorem scope, apart from the piecewise-constant two-valued profile $\beta$ from Section 3.3.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2512_23342`:

| Module | Paper Section / Result | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2512.23342/Defs.lean` | Sections 1–2, Assumption 1, variable-resolution reconstruction formula | `bracket`, `MemFourierWeightSpace`, `dilateMollifier`, `fourier_dilateMollifier`, `IsBoundedResolution`, `IsAdmissibleMollifier`, `filterDenom`, `deconvSymbol`, `reconstructOp`, `deconvKernel` |
| `Papers/arxiv-2512.23342/BracketIntegrals.lean` | Section 2, Remark 2, dilated radial estimate | `integrable_bracket_rpow`, `integral_bracket_rpow_le`, `integrable_bracket_rpow_mul_dilated`, `integral_bracket_rpow_mul_dilated_le`, `integrableOn_closedBall_norm_rpow`, `memFourierWeightSpace_of_weighted_memLp_two_of_gt_neg_dim`, `memFourierWeightSpace_of_memSobolev_of_gt_neg_dim`, `schwartz_memFourierWeightSpace_of_gt_neg_dim`, `smooth_compactSupport_memFourierWeightSpace`, `smooth_compactSupport_memFourierWeightSpace_of_gt_neg_dim`, `memFourierWeightSpace_neg_half_dim_sub_of_memLp_two`, `integrable_bracket_rpow_mul_fourier_of_memLp_two`, `eLpNorm_top_le_of_memFourierWeightSpace`, `exists_continuous_ae_eq_of_memSobolev` |
| `Papers/arxiv-2512.23342/VariationalOptimality.lean` | Section 1 (variational mollification) | `variational_pointwise_sq_eq`, `variational_pointwise_sq_unmollified_eq`, `eLpNorm_two_convolution_le`, `memLp_two_convolution_of_integrable_left`, `fourier_toLp_convolution_ae_eq`, `variationalMinimizerLp`, `variationalUnmollifiedMinimizerLp`, `variationalFunctional_lp_eq_add`, `variationalFunctional_lp_min`, `variationalFunctional_lp_unique`, `variationalUnmollified_lp_eq_add`, `variationalUnmollified_lp_min`, `variationalUnmollified_lp_unique`, `variationalMinimizerLp_ae_eq_reconstructOp` |
| `Papers/arxiv-2512.23342/WellDefinedness.lean` | Section 2, denominator lower bound, Theorem 1 | `exists_filterDenom_pos_lower_bound`, `exists_filterDenom_pos_lower_bound_of_integrable`, `integrable_reconstructIntegrand_case1`, `integrable_reconstructIntegrand_case1_of_memLp`, `exists_norm_reconstructOp_le_case1`, `integrable_reconstructIntegrand_case2`, `integrable_reconstructIntegrand_case2_of_memLp`, `norm_reconstructOp_le_case2`, `norm_reconstructOp_le_case2_of_memLp` |
| `Papers/arxiv-2512.23342/PointwiseConvergence.lean` | Section 2, Remark 1 (`C_c^∞`, `L^p`, `\mathcal{E}'`) | `integrable_and_memLp_two_of_smooth_compactSupport`, `integrable_reconstructIntegrand_of_lp_kernel`, `contDiff_localFourier_top`, `compactDistribFourier`, `compactDistribFourier_eq_localFourier`, `contDiff_compactDistribFourier`, `integrable_reconstructIntegrand_of_compactDistrib` |
| `Papers/arxiv-2512.23342/PointwiseConvergence.lean` | Section 2, Theorem 2 (pointwise convergence) | `norm_sub_reconstructOp_le`, `tendsto_reconstructOp_pointwise_of_ker_zero`, `tendsto_reconstructOp_pointwise`, `tendsto_reconstructOp_pointwise_of_integrable`, `tendsto_reconstructOp_pointwise_of_memLp_two`, `tendsto_reconstructOp_pointwise_of_bdd_kernel`, `tendsto_reconstructOp_pointwise_of_integrable_fourier_data` |
| `Papers/arxiv-2512.23342/ConvergenceRates.lean` | Section 2, Theorem 3 | `integrable_bracket_rpow_mul_fourier`, `norm_sub_reconstructOp_noiseless_le`, `norm_sub_reconstructOp_noisy_le`, `norm_sub_reconstructOp_noisy_le_of_bdd`, `norm_sub_reconstructOp_noisy_scaled_le`, `norm_sub_reconstructOp_noisy_scaled_le_of_bdd`, `eLpNorm_sub_le_of_pointwise_rate`, `eLpNorm_sub_reconstructOp_noiseless_le`, `eLpNorm_sub_reconstructOp_noisy_scaled_le`, `eLpNorm_sub_reconstructOp_noisy_scaled_le_of_bdd` |
| `Papers/arxiv-2512.23342/StabilityTradeoff.lean` | Section 2, Theorem 4 | `norm_deconvSymbol_le_of_radial`, `norm_deconvSymbol_le_of_radial_gt_dim`, `norm_deconvKernel_le`, `reconstructOp_eq_setIntegral_deconvKernel`, `eLpNorm_kernelOp_sub_le`, `eLpNorm_reconstructOp_sub_le_of_support`, `eLpNorm_reconstructOp_sub_le_cInf`, `eLpNorm_reconstructOp_sub_le_cInf_of_gt_dim` |
| `Papers/arxiv-2512.23342/Witnesses.lean` | Section 3.3, intended-domain witnesses for variational optimality & Theorems 1–4 | `gaussKernel`, `contDiff_gaussKernel`, `expAbsKernel`, `twoValuedBeta`, `intendedDomain_variational_witness`, `intendedDomain_consistency_witness`, `intendedDomain_rate_witness`, `intendedDomain_noisy_rate_witness`, `intendedDomain_stability_witness`, `intendedDomain_multidim_stability_witness` |
| `Papers/arxiv-2512.23342/ErrataCounterexamples.lean` | Section 2 formalization notes witnesses | `exists_theorem3_unscaled_noise_counterexample`, `exists_remark2_negative_weight_counterexample`, `exists_theorem2_kernel_zeros_counterexample`, `exists_theorem2_case2_discontinuous_mollifier_counterexample`, `not_integrable_bracket_rpow_mul_dilated_of_le`, `exists_theorem4_small_decay_counterexample`, `exists_theorem4_signed_profile_counterexample` |
| `Papers/arxiv-2512.23342.lean` | Umbrella re-export | Re-exports all nine submodules above |

## Building

```bash
lake build
```
