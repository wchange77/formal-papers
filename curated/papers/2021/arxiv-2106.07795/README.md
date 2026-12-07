# Formalization of arXiv:2106.07795v1 — *Interpretation of Plug-and-Play (PnP) algorithms from a different angle*

- **Namespace**: All declarations in `Papers/arxiv_2106_07795/` live strictly inside `Papers.arxiv_2106_07795`.

## Formalization Notes

This section records five minor statement discrepancies and three benign domain/regularity clarifications identified while formalizing Abinash Nayak, *Interpretation of Plug-and-Play (PnP) algorithms from a different angle* (`arXiv:2106.07795v1`, `main.tex`). None of these affects the qualitative conclusions of the preprint; each statement discrepancy is accompanied below by a compiling full-rank counterexample on `EuclideanSpace ℝ (Fin 2)` satisfying the paper's standing assumptions together with the corresponding repaired Lean theorem(s).

---

### 1. Cauchy–Schwarz Factor in the Squared Step-Perturbation Sum (`arXiv:2106.07795v1`, Section 2.3, Eq. (2.8), `main.tex` line 274)

- **Source statement**: For $z_i^\delta = z_{i-1}^\delta + e_{i-1}^\delta$ and $x_i^\delta = x_{i-1}^\delta - \tau \nabla_x \mathcal{D}(x_{i-1}^\delta)$ with $\|e_i^\delta + \tau \nabla_x \mathcal{D}(x_i^\delta)\|_2^2 \le \epsilon_i(\delta)$, Eq. (2.8) (`main.tex` line 274) writes the unscaled sum-of-squares bound
  $$\|z_k^\delta - x_k^\delta\|_2^2 \le \|z_0^\delta - x_0^\delta\|_2^2 + \sum_{i=0}^{k-1} \|e_i^\delta + \tau \nabla_x \mathcal{D}(x_i^\delta)\|_2^2 \le \|z_0^\delta - x_0^\delta\|_2^2 + \sum_{i=0}^{k-1} \epsilon_i(\delta)$$
  as an intermediate step toward Eq. (2.9) ($\|z_k^\delta - x_k^\delta\|_2^2 \le C(k)\,\epsilon(\delta)$).
- **Note**: Telescoping $z_k^\delta - x_k^\delta = (z_0^\delta - x_0^\delta) + \sum_{i=0}^{k-1} (e_i^\delta + \tau \nabla_x \mathcal{D}(x_i^\delta))$ gives the unsquared triangle inequality $\|z_k^\delta - x_k^\delta\|_2 \le \|z_0^\delta - x_0^\delta\|_2 + \sum_{i=0}^{k-1} \|e_i^\delta + \tau \nabla_x \mathcal{D}(x_i^\delta)\|_2$, whose square requires the $(k + 1)$-term Cauchy–Schwarz factor $(k + 1)$. Without that factor, collinear step perturbations violate Eq. (2.8) at $k = 2$, although Eq. (2.9) holds as stated with $C(k) = (k + 1)^2$ (or $C(k) = k^2$ when $z_0^\delta = x_0^\delta$).
- **Lean counterexample**: `Papers.arxiv_2106_07795.erratum1_proximity_sum_sq_counterexample` (`Papers/arxiv_2106_07795/StructuredDescent.lean`), using bijective $A = I$ on `EuclideanSpace ℝ (Fin 2)`, $b_\delta = (8, 0) \ne 0$, $\tau = 1/4 < 1/(2\|A\|^2)$, $z_0 = x_0 = 0$, $\epsilon = 1$, and strict descent steps $e_0 = (3, 0)$, $e_1 = (5/2, 0)$, giving $\|z_2 - x_2\|_2^2 = 4 > 2 = \|z_0 - x_0\|_2^2 + \sum_{i=0}^1 \|e_i + \tau \nabla \mathcal{D}(x_i)\|_2^2$.
- **Amended theorems**: `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_le`, `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le`, `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le_of_eq_init`, `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le_mul_eps`, and `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le_mul_eps_of_eq_init` (`Papers/arxiv_2106_07795/StructuredDescent.lean`).

---

### 2. Cross Term in the Squared Residual Bound (`arXiv:2106.07795v1`, Section 2.3, Eq. (2.10), `main.tex` line 284)

- **Source statement**: Under $\|z_k^\delta - x_k^\delta\|_2^2 \le C(k)\,\epsilon(\delta)$ (Eq. (2.9)), Eq. (2.10) writes
  $$\|A z_k^\delta - b_\delta\|_2^2 \le \|A x_k^\delta - b_\delta\|_2^2 + C(k)\,\epsilon(\delta)\,\|A\|_2^2.$$
- **Note**: From $\|A z_k^\delta - b_\delta\|_2 \le \|A x_k^\delta - b_\delta\|_2 + \sqrt{C(k)\,\epsilon(\delta)}\,\|A\|_2$, squaring introduces the cross term $2\|A x_k^\delta - b_\delta\|_2 \sqrt{C(k)\,\epsilon(\delta)}\,\|A\|_2$. Because $\|A x_k^\delta - b_\delta\|_2$ scales with $b_\delta$ independently of $k$, no sequence $C(k)$ depending only on $k$ can absorb the cross term into an unscaled $+ C(k)\,\epsilon(\delta)\,\|A\|_2^2$ term; applying Young's inequality restores an additive bound with $(1 + \eta)$ and $(1 + \eta^{-1})$ prefactors for any $\eta > 0$.
- **Lean counterexample**: `Papers.arxiv_2106_07795.erratum2_residual_sq_add_counterexample` (`Papers/arxiv_2106_07795/StructuredDescent.lean`), proving that for **every** sequence $C : \mathbb{N} \to \mathbb{R}$, with bijective $A = I$ on `EuclideanSpace ℝ (Fin 2)`, $\tau = 1/4 < 1/(2\|A\|^2)$, $z_0 = x_0 = 0$, and $\epsilon = 1$, there exist $b_\delta \ne 0$ and a strict descent step $e_0$ satisfying $\|e_0 + \tau \nabla \mathcal{D}(x_0)\|_2^2 \le \epsilon$ and $\|z_1 - x_1\|_2^2 \le \epsilon$ while $\|A z_1 - b_\delta\|_2^2 > \|A x_1 - b_\delta\|_2^2 + C(1)\,\epsilon\,\|A\|_2^2$.
- **Amended theorems**: `Papers.arxiv_2106_07795.norm_sub_apply_le_of_norm_sub_sq_le`, `Papers.arxiv_2106_07795.lsDiscrepancy_le_sq_add_of_norm_sub_sq_le`, `Papers.arxiv_2106_07795.lsDiscrepancy_le_young_of_norm_sub_sq_le`, and `Papers.arxiv_2106_07795.lsDiscrepancy_le_two_mul_of_norm_sub_sq_le` (`Papers/arxiv_2106_07795/StructuredDescent.lean`).

---

### 3. Gradient Evaluation Point in the FBS-PnP Descent Condition (`arXiv:2106.07795v1`, Section 3.1, Eq. (3.4), `main.tex` line 354)

- **Source statement**: For the FBS-PnP iteration $x_k^\delta = z_{k-1}^\delta - \tau_k \nabla_x \mathcal{D}(z_{k-1}^\delta)$, $z_k^\delta = H_{\sigma_k}(x_k^\delta)$, and $d_{k-1}^\delta = z_k^\delta - z_{k-1}^\delta$, Eq. (3.4) writes
  $$\|H_{\sigma_k}(x_k^\delta) - x_k^\delta\| < \|-\tau \nabla_x \mathcal{D}(x_{k-1}^\delta)\|,$$
  immediately followed by the one-line proof on line 358 using $\|-\tau \nabla_x \mathcal{D}(z_{k-1}^\delta)\|$.
- **Note**: In Eq. (3.4), $x_{k-1}^\delta$ is a typographical slip for $z_{k-1}^\delta$ (carried over from Eq. (2.13) in Section 2.3 where the outer iterate was denoted $x_{k-1}^\delta$). With $x_{k-1}^\delta$ on the right-hand side literally, Eq. (3.4) can hold strictly at both $k = 1$ and $k = 2$ for a firmly nonexpansive denoiser while $d_1^\delta = z_2^\delta - z_1^\delta = 0$ fails the strict descent condition Eq. (2.6) at $z_1^\delta$.
- **Lean counterexample**: `Papers.arxiv_2106_07795.erratum3_fbsPnp_prev_x_norm_counterexample` (`Papers/arxiv_2106_07795/ForwardBackwardPnP.lean`), using bijective $A = I$ on `EuclideanSpace ℝ (Fin 2)`, $b_\delta = (8/3, 0) \ne 0$, $\tau = 3/8 < 1/(2\|A\|^2)$, $z_0 = x_0 = 0$, and the firmly nonexpansive denoiser $H(u_0, u_1) = (3/2, u_1)$, for which $\|H(x_1) - x_1\| = 1/2 < 1 = \|-\tau \nabla \mathcal{D}(x_0)\|$ and $\|H(x_2) - x_2\| = 7/16 < 5/8 = \|-\tau \nabla \mathcal{D}(x_1)\|$, yet $\nabla \mathcal{D}(z_1) \ne 0$ and $d_1^\delta = z_2 - z_1 = 0$.
- **Amended theorems**: `Papers.arxiv_2106_07795.inner_fbsPnpDir_ge`, `Papers.arxiv_2106_07795.isDescentDir_fbsPnpDir_of_norm_lt`, and `Papers.arxiv_2106_07795.fbsPnpIter_mem_structuredFamilyI3` (`Papers/arxiv_2106_07795/ForwardBackwardPnP.lean`).

---

### 4. Strictness at the Upper Attenuation Boundary $\alpha = \text{ratio}$ / $\gamma = 1$ (`arXiv:2106.07795v1`, Section 3.1.2, Eq. (3.7), `main.tex` lines 422 & 429)

- **Source statement**: When $\|H_{\sigma_k}(x_k^\delta) - x_k^\delta\| > \|-\tau \nabla_x \mathcal{D}(z_{k-1}^\delta)\|$, Eq. (3.7) (`main.tex` line 422) states that for any non-strict
  $$\alpha \le \frac{\|-\tau \nabla_x \mathcal{D}(z_{k-1}^\delta)\|}{\|H_{\sigma_k}(x_k^\delta) - x_k^\delta\|} < 1$$
  (and correspondingly $\gamma \le 1$ in $\alpha = \gamma\,\frac{\|-\tau \nabla_x \mathcal{D}(z_{k-1}^\delta)\|}{\|H_{\sigma_k}(x_k^\delta) - x_k^\delta\|}$ on line 429), the relaxed direction $d_k^\delta(\alpha) = -\tau \nabla_x \mathcal{D}(z_{k-1}^\delta) + \alpha (H_{\sigma_k}(x_k^\delta) - x_k^\delta)$ satisfies the strict descent condition Eq. (2.6).
- **Note**: At the upper endpoint $\alpha = \frac{\|-\tau \nabla_x \mathcal{D}(z_{k-1}^\delta)\|}{\|H_{\sigma_k}(x_k^\delta) - x_k^\delta\|}$ ($\gamma = 1$), Cauchy–Schwarz gives only the non-strict inequality $\langle d_k^\delta(\alpha), -\nabla_x \mathcal{D}(z_{k-1}^\delta) \rangle \ge 0$, with equality whenever $H_{\sigma_k}(x_k^\delta) - x_k^\delta$ points strictly opposite to $-\tau \nabla_x \mathcal{D}(z_{k-1}^\delta)$ (so that $d_k^\delta(\alpha) = 0$). Strict descent holds unconditionally for $0 \le \alpha < \text{ratio}$ ($\gamma < 1$), and holds at $\alpha = \text{ratio}$ if and only if $H_{\sigma_k}(x_k^\delta) - x_k^\delta$ is not a negative scalar multiple of $-\tau \nabla_x \mathcal{D}(z_{k-1}^\delta)$.
- **Lean counterexample**: `Papers.arxiv_2106_07795.erratum4_attenuation_boundary_counterexample` (`Papers/arxiv_2106_07795/ForwardBackwardPnP.lean`), using bijective $A = I$ on `EuclideanSpace ℝ (Fin 2)`, $b_\delta = (4, 0) \ne 0$, $\tau = 1/4 < 1/(2\|A\|^2)$, $z_0 = 0$, and the firmly nonexpansive, $(1/2)$-Lipschitz affine denoiser $H(u) = \frac{1}{2} u + (-3/2, 0)$, for which $\|H(x_1) - x_1\| = 2 > 1 = \|-\tau \nabla \mathcal{D}(z_0)\|$, $\alpha = 1/2 = \gamma \cdot (1/2)$ at $\gamma = 1$, and $d_0^\delta(\alpha) = 0$.
- **Amended theorems**: `Papers.arxiv_2106_07795.inner_relaxedFbsPnpDir_nonneg_of_le`, `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_of_lt`, `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_gammaAttenuation`, and `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_at_ratio_iff` (`Papers/arxiv_2106_07795/ForwardBackwardPnP.lean`).

---

### 5. Boundary Equality $\mathcal{I}_4 = \mathcal{I}_3'$ at $\epsilon_1 = \epsilon_2$ and Tikhonov Discrepancy Positivity (`arXiv:2106.07795v1`, Section 4.0, Eqs. (4.3)–(4.4), `main.tex` line 494)

- **Source statement**: Line 494 states two boundary claims for the generalized family $\mathcal{I}_4$ (Eq. (4.4)):
  1. When $\epsilon_1(\delta) = \epsilon_2(\delta)$, $\mathcal{I}_4 = \mathcal{I}_3'$;
  2. For any $\lambda(\delta) > 0$, every Tikhonov regularized solution $x^\delta(\mathcal{D}, \lambda(\delta), \mathcal{R}) \in \mathcal{T}_2$ satisfies $\mathcal{D}(x^\delta) > 0$, whence $\mathcal{T}_2 \subseteq \mathcal{I}_4$.
- **Note**:
  1. While $\mathcal{I}_3' \subseteq \mathcal{I}_4$ holds for all $\epsilon_1 \le \epsilon_2$, the reverse inclusion fails at $\epsilon_1 = \epsilon_2 = \epsilon > 0$: under Eq. (4.3), for $k(\delta) \ge 1$ a step $i < k(\delta)$ starting from $\mathcal{D}(x_i^\delta) > \epsilon$ is required to be a descent direction but is not constrained to keep $\mathcal{D}(x_i^\delta + d_i^\delta) \ge \epsilon$, while for $k(\delta) = 0$ a step starting from $\mathcal{D}(x_i^\delta) \le \epsilon$ is required to satisfy $\mathcal{D}(x_i^\delta + d_i^\delta) \ge \epsilon$ without being a descent direction.
  2. When the regularizer $\mathcal{R}(x)$ attains its global minimum at a point $\bar{x}$ with $A\bar{x} = b_\delta$ (e.g., centered quadratic Tikhonov $\|Ax - b_\delta\|_2^2 + \lambda\|x - \bar{x}\|_2^2$ with $A\bar{x} = b_\delta$), the unique minimizer for every $\lambda > 0$ is $\bar{x}$ itself with $\mathcal{D}(\bar{x}) = 0$. For quadratic Tikhonov regularization with $\lambda > 0$, $\mathcal{D}(x_\lambda^\delta) > 0$ holds if and only if $A\bar{x} \ne b_\delta$ (in particular, whenever $\bar{x} = 0$ and $b_\delta \ne 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2106_07795.erratum5a_familyI4_not_subset_familyI3Prime_eq_eps`, `Papers.arxiv_2106_07795.erratum5a_familyI4_zero_not_subset_familyI3Prime_eq_eps`, and `Papers.arxiv_2106_07795.erratum5a_one_step_non_descent_mem_familyI4` (`Papers/arxiv_2106_07795/ExpandedFamilies.lean`);
  - `Papers.arxiv_2106_07795.erratum5b_tikhonov_zero_discrepancy_counterexample` (`Papers/arxiv_2106_07795/ExpandedFamilies.lean`).
- **Amended theorems**: `Papers.arxiv_2106_07795.structuredFamilyI3Prime_subset_structuredFamilyI4`, `Papers.arxiv_2106_07795.lsDiscrepancy_tikhonovMinimizer_pos_iff`, `Papers.arxiv_2106_07795.lsDiscrepancy_tikhonovMinimizer_zero_prior_pos`, and `Papers.arxiv_2106_07795.tikhonovFamily2_subset_structuredFamilyI4` (`Papers/arxiv_2106_07795/ExpandedFamilies.lean`).

---

### 6. Benign Domain Generalizations and Explicit Non-Degeneracy Guards (`main.tex` lines 157, 432–436, 556–588)

- **Compactified attenuation domain (`Set.Icc 0 1` vs. `(0, 1]`, Eq. (3.9), `main.tex` lines 432–436)**: As `main.tex` line 436 remarks, minimizing $\alpha \mapsto \mathcal{S}(z_k^\delta(\alpha))$ over the half-open interval $(0, 1]$ need not admit a global minimizer (`Papers.arxiv_2106_07795.exists_no_isMinOn_relaxedDenoise_Ioc`). Passing to the compact closure $[0, 1]$ guarantees global attainment for every continuous selection criterion (`Papers.arxiv_2106_07795.exists_isMinOn_relaxedDenoise_Icc` in `Papers/arxiv_2106_07795/ForwardBackwardPnP.lean`).
- **Infinite-dimensional joint coercivity (`IsJointlyCoercive A L`, `main.tex` lines 157 & 584–589)**: Section 1.2 and Remark 4.3 work with finite-dimensional matrices $A, L$ satisfying $\ker A \cap \ker L = \{0\}$. In infinite-dimensional real Hilbert spaces (`Papers/arxiv_2106_07795/OperatorTikhonov.lean`), trivial kernel intersection does not by itself force coercivity of $A^* A + \rho L^* L$, so well-posedness and gradient-descent convergence explicitly assume `Papers.arxiv_2106_07795.IsJointlyCoercive A L`, which is proved equivalent to `ker A ⊓ ker L = ⊥` in finite dimensions (`Papers.arxiv_2106_07795.ker_inf_ker_eq_bot_iff_isJointlyCoercive`).
- **Non-degeneracy `A.adjoint b_δ ≠ 0` in zero-initialized ADMM-PnP (`main.tex` lines 556–558)**: Strict descent of $x_1^\delta - 0 = (A^* A + \rho I)^{-1} A^* b_\delta$ at $0$ and the necessity of $\rho(\delta) \to 0$ as $\varepsilon_2(\delta) \to 0$ fail when $A^* b_\delta = 0$ (respectively $A^* b = 0$), so this implicit non-degeneracy condition is stated explicitly in `Papers.arxiv_2106_07795.isDescentDir_admmPnp_zero_init`, `Papers.arxiv_2106_07795.admmPnpX_one_zero_init_mem_structuredFamilyI5`, and `Papers.arxiv_2106_07795.tendsto_rho_zero_of_lsDiscrepancy_admmFirstStep_le` (`Papers/arxiv_2106_07795/AdmmPnP.lean`).

## Source & Attribution

- **Title**: *Interpretation of Plug-and-Play (PnP) algorithms from a different angle*
- **Author**: Abinash Nayak
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the Creative Commons CC0 1.0 Universal Public Domain Dedication (no separate copyright notice is supplied in `main.tex`).
- **Source**: [https://arxiv.org/abs/2106.07795](https://arxiv.org/abs/2106.07795) (`arXiv:2106.07795v1`, `math.OC`, 2021-06-14; staged TeX source `main.tex`)
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication (`https://creativecommons.org/publicdomain/zero/1.0/`, legal code `https://creativecommons.org/publicdomain/zero/1.0/legalcode`)
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any kind, pursuant to Section 4(b) of the CC0 1.0 Universal legal code (`https://creativecommons.org/publicdomain/zero/1.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2106_07795/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2106.07795v1`, translating its mathematical definitions, analytical statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

This formalization covers all analytical definitions, equations, inequalities, regularized solution-family inclusions, operator-preconditioned Tikhonov properties and variational gradient-descent convergence, FBS-PnP / Fast FBS-PnP / ADMM-PnP analyses, denoiser reinforcement and attenuation schemes, continuous-time evolution stability bounds, and Remark observations in **Sections 1–4** of `arXiv:2106.07795v1`, together with the **Section 5** min-max denoiser domain rescaling, hold-out cross-validation measurement splitting, and explicit ill-conditioned planar benchmark witnesses jointly instantiating the paper's hypotheses.

The following empirical/computational components in **Section 5** are outside the formal scope:
- MATLAB numerical experiments using the third-party BM3D denoiser (`GCF-BM3D`) and `IRtools` (`PRtomo` 45-angle fan-beam Radon discretizations of the $128 \times 128$ Shepp–Logan phantom, `Examples 5.1–5.4`);
- Empirical MSE, PSNR, SSIM, discrepancy-error, and cross-validation-error tables (`Tables 1–4`) and rendered plots/reconstructions (`Figures 1–7`).

General Hilbert-space operator regularization and proximal splitting foundations used by this paper (`LandweberRegularization`, `Tikhonov`, `ProximalGradient`, `AcceleratedProximal`, and `ProximalCalculus`) are imported from `PaperLib`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2106.07795v1`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.1, Linear inverse problem (Eq. (1.1)), least-squares discrepancy (Eq. (1.2)), minimal-norm characterization, and ill-conditioned amplification | `StructuredDescent.lean` | `Papers.arxiv_2106_07795.lsDiscrepancy`, `Papers.arxiv_2106_07795.lsGrad`, `Papers.arxiv_2106_07795.hasGradientAt_lsDiscrepancy`, `Papers.arxiv_2106_07795.isMinOn_lsDiscrepancy_univ_iff`, `Papers.arxiv_2106_07795.isMinNormLeastSquares_iff_mem_orthogonal_ker`, `Papers.arxiv_2106_07795.lsDiscrepancy_eq_zero_unique_iff_ker_eq_bot`, `Papers.arxiv_2106_07795.illConditioned_amplification` |
| Secs. 1.2–1.3, Variational Tikhonov (Eq. (1.3)), gradient descent (Eq. (1.4)) and convergence, FBS (Eqs. (1.6)–(1.7)), ADMM (Eqs. (1.8)–(1.10)), and non-proximal denoisers | `StructuredDescent.lean`, `OperatorTikhonov.lean` | `Papers.arxiv_2106_07795.tikhonovVarObj`, `Papers.arxiv_2106_07795.hasGradientAt_tikhonovVarObj`, `Papers.arxiv_2106_07795.proxGradStep_tikhonovVarObj_eq_self_iff_isMinOn`, `Papers.arxiv_2106_07795.admmVarStep`, `Papers.arxiv_2106_07795.setOf_exists_admmVarStep_fixedPoint_eq_isMinOn`, `Papers.arxiv_2106_07795.rot90Denoiser`, `Papers.arxiv_2106_07795.rot90Denoiser_ne_proximalOp`, `Papers.arxiv_2106_07795.opTikhonovObj`, `Papers.arxiv_2106_07795.opTikhonovMinimizer`, `Papers.arxiv_2106_07795.tendsto_tikhonovGradIter_opTikhonovMinimizer` |
| Secs. 2.1–2.2 & Remarks 2.1–2.2, Landweber iteration (Eq. (2.1)), semi-iterative early stopping, and families $\mathcal{T}_1, \mathcal{T}_2, \mathcal{I}_2$ (Eqs. (2.2)–(2.5)) | `StructuredDescent.lean` | `Papers.arxiv_2106_07795.landweberGradStep`, `Papers.arxiv_2106_07795.landweberConstIter`, `Papers.arxiv_2106_07795.lsDiscrepancy_landweberGradStep_lt`, `Papers.arxiv_2106_07795.norm_landweberConstIter_sub_le`, `Papers.arxiv_2106_07795.tendsto_landweberConstIter_of_earlyStop`, `Papers.arxiv_2106_07795.tikhonovFamily1`, `Papers.arxiv_2106_07795.tikhonovFamily2`, `Papers.arxiv_2106_07795.landweberFamily`, `Papers.arxiv_2106_07795.landweberFamily_subset_structuredFamilyI3` |
| Sec. 2.3 & Remark 2.3, Descent directions (Eq. (2.6)), proximity (Eqs. (2.7)–(2.9)), residual bounds (Eq. (2.10)), family $\mathcal{I}_3$ (Eq. (2.11)), proximal direction (Eqs. (2.12)–(2.13)), and semi-convergence | `StructuredDescent.lean`, `ForwardBackwardPnP.lean` | `Papers.arxiv_2106_07795.IsDescentDir`, `Papers.arxiv_2106_07795.iterFromSteps`, `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le_mul_eps`, `Papers.arxiv_2106_07795.lsDiscrepancy_le_sq_add_of_norm_sub_sq_le`, `Papers.arxiv_2106_07795.lsDiscrepancy_le_young_of_norm_sub_sq_le`, `Papers.arxiv_2106_07795.structuredFamilyI3`, `Papers.arxiv_2106_07795.not_subset_structuredFamilyI3_tikhonovFamily1`, `Papers.arxiv_2106_07795.not_subset_tikhonovFamily1_structuredFamilyI3`, `Papers.arxiv_2106_07795.isDescentDir_proxStepDir_of_norm_lt`, `Papers.arxiv_2106_07795.tendsto_step_perturbation_iff_tendsto_iterFromSteps_sub`, `Papers.arxiv_2106_07795.unstopped_noisy_lsDiscrepancy_nonregularization` |
| Sec. 3.1, FBS-PnP (Eqs. (3.1)–(3.4)) and Landweber deviation (Eq. (3.5)) | `ForwardBackwardPnP.lean` | `Papers.arxiv_2106_07795.fbsPnpStep`, `Papers.arxiv_2106_07795.fbsPnpIter`, `Papers.arxiv_2106_07795.fbsPnpDir`, `Papers.arxiv_2106_07795.inner_fbsPnpDir_ge`, `Papers.arxiv_2106_07795.isDescentDir_fbsPnpDir_of_norm_lt`, `Papers.arxiv_2106_07795.fbsPnpIter_mem_structuredFamilyI3`, `Papers.arxiv_2106_07795.norm_fbsPnpIter_sub_landweberConstIter_le` |
| Secs. 3.1.1–3.1.2, Remark 3.1 & Sec. 3.2, Weak-denoiser step tuning (Sec. 3.1.1), strong-denoiser relaxation (Eqs. (3.6)–(3.11)), and Fast FBS-PnP (Eqs. (3.12)–(3.14)) | `ForwardBackwardPnP.lean` | `Papers.arxiv_2106_07795.exists_smaller_step_eq_denoising_ratio`, `Papers.arxiv_2106_07795.relaxedDenoise`, `Papers.arxiv_2106_07795.relaxedFbsPnpDir`, `Papers.arxiv_2106_07795.attenuationRatio`, `Papers.arxiv_2106_07795.gammaAttenuation`, `Papers.arxiv_2106_07795.isDescentDir_relaxedFbsPnpDir_gammaAttenuation`, `Papers.arxiv_2106_07795.exists_isMinOn_relaxedDenoise_Icc`, `Papers.arxiv_2106_07795.exists_isMinOn_denoiserStrength_Icc`, `Papers.arxiv_2106_07795.fistaMomentum`, `Papers.arxiv_2106_07795.fastFbsPnpIter`, `Papers.arxiv_2106_07795.fastFbsPnpIter_mem_structuredFamilyI3` |
| Sec. 4.0, Thresholded family $\mathcal{I}_3'$ (Eq. (4.1)), discrepancy bands (Eqs. (4.2)–(4.3)), families $\mathcal{I}_4, \mathcal{I}_5$ (Eqs. (4.4)–(4.5)), and state-dependent discrete stability | `ExpandedFamilies.lean` | `Papers.arxiv_2106_07795.structuredFamilyI3Prime`, `Papers.arxiv_2106_07795.biUnion_nonneg_structuredFamilyI3Prime_eq_structuredFamilyI3`, `Papers.arxiv_2106_07795.IsDiscrepancyBand`, `Papers.arxiv_2106_07795.IsGenDescentStep`, `Papers.arxiv_2106_07795.structuredFamilyI4`, `Papers.arxiv_2106_07795.structuredFamilyI5`, `Papers.arxiv_2106_07795.structuredFamilyI3Prime_subset_structuredFamilyI4`, `Papers.arxiv_2106_07795.lsDiscrepancy_tikhonovMinimizer_pos_iff`, `Papers.arxiv_2106_07795.tikhonovFamily2_subset_structuredFamilyI4`, `Papers.arxiv_2106_07795.norm_stateStepIter_sub_le_pow_mul` |
| Sec. 4.1, Evolution equations (Eq. (4.6)), integral/Grönwall perturbation bounds (Eqs. (4.7)–(4.8)), and family $\mathcal{I}_6$ (Eq. (4.9)) | `ExpandedFamilies.lean` | `Papers.arxiv_2106_07795.IsEvolutionTrajectory`, `Papers.arxiv_2106_07795.antitoneOn_comp_of_steepestDescentFlow`, `Papers.arxiv_2106_07795.strictAntiOn_comp_of_continuousDescentFlow`, `Papers.arxiv_2106_07795.norm_evolution_sub_le_integral_eps`, `Papers.arxiv_2106_07795.norm_evolution_sub_le_mul_exp_of_lipschitz`, `Papers.arxiv_2106_07795.evolutionFamilyI6`, `Papers.arxiv_2106_07795.norm_evolution_sub_le_gronwallBound`, `Papers.arxiv_2106_07795.tendsto_evolution_of_uniform_drift_tendsto`, `Papers.arxiv_2106_07795.tendsto_of_mem_evolutionFamilyI6`, `Papers.arxiv_2106_07795.evolutionFamilyI6_ne_univ` |
| Sec. 4.2 & Remarks 4.1–4.3 (Eqs. (4.10)–(4.18)), ADMM-PnP data-consistency/denoising/noise updates, closed-form $x$-step, Ivanov ball equivalence, large/small-$\rho$ limits, and operator-preconditioned $x_1^\delta$ | `AdmmPnP.lean`, `OperatorTikhonov.lean` | `Papers.arxiv_2106_07795.tikhonovResolvent`, `Papers.arxiv_2106_07795.tikhonovMinimizer_eq_tikhonovResolvent_symm`, `Papers.arxiv_2106_07795.admmPnpStep`, `Papers.arxiv_2106_07795.admmPnpStep_proximalOp_eq_admmVarStep`, `Papers.arxiv_2106_07795.admmPnpX_succ_succ_sub_eq`, `Papers.arxiv_2106_07795.isDescentDir_admmPnp_zero_init`, `Papers.arxiv_2106_07795.admmPnpX_one_zero_init_mem_structuredFamilyI5`, `Papers.arxiv_2106_07795.exists_rho_lsDiscrepancy_admmFirstStep_mem_Icc`, `Papers.arxiv_2106_07795.isMinOn_lsDiscrepancy_ball_tikhonovMinimizer`, `Papers.arxiv_2106_07795.tendsto_tikhonovMinimizer_atTop`, `Papers.arxiv_2106_07795.tendsto_tikhonovMinimizer_lsMinimizer_zero`, `Papers.arxiv_2106_07795.existsUnique_isMinOn_opTikhonovObj`, `Papers.arxiv_2106_07795.ker_inf_ker_eq_bot_iff_isJointlyCoercive` |
| Sec. 5, `[0, 1]` min-max denoiser rescaling, hold-out cross-validation discrepancy splitting, and joint ill-conditioned PnP benchmark witnesses | `ScalingAndBenchmarks.lean` | `Papers.arxiv_2106_07795.minMaxScale`, `Papers.arxiv_2106_07795.minMaxUnscale`, `Papers.arxiv_2106_07795.rescaledDenoiser`, `Papers.arxiv_2106_07795.rescaledDenoiser_smul_add_oneVec`, `Papers.arxiv_2106_07795.coordMaskProj`, `Papers.arxiv_2106_07795.lsDiscrepancy_eq_add_coordMaskProj_sq`, `Papers.arxiv_2106_07795.illCondPlanarOp`, `Papers.arxiv_2106_07795.planarGradOp`, `Papers.arxiv_2106_07795.isJointlyCoercive_fstProjFinTwo_planarGradOp`, `Papers.arxiv_2106_07795.exists_joint_illConditioned_pnp_benchmark` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2106_07795/StructuredDescent.lean` | 1,432 |
| `Papers/arxiv_2106_07795/ForwardBackwardPnP.lean` | 1,428 |
| `Papers/arxiv_2106_07795/ExpandedFamilies.lean` | 1,024 |
| `Papers/arxiv_2106_07795/AdmmPnP.lean` | 976 |
| `Papers/arxiv_2106_07795/ScalingAndBenchmarks.lean` | 623 |
| `Papers/arxiv_2106_07795/OperatorTikhonov.lean` | 627 |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
```
