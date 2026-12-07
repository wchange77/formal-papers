# On Uncertainty Calibration for Equivariant Functions (`arXiv:2510.21691v4`)

## Source & Attribution

- **Title**: *On Uncertainty Calibration for Equivariant Functions*
- **Author(s)**: Edward Berman, Jacob Ginesin, Marco Pacini, Robin Walters
- **Copyright**: Copyright © 2026 Edward Berman, Jacob Ginesin, Marco Pacini, Robin Walters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21691 (`arXiv:2510.21691v4`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, symmetry taxonomy, equivariant error bounds, classification and regression calibration theorems, coarea/Lipschitz bounds, finite-sample concentration bounds, and analytical worked examples of *On Uncertainty Calibration for Equivariant Functions* (`arXiv:2510.21691v4`) inside `namespace Papers.arxiv_2510_21691`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical results in Sections 3–6 and Appendices A and C are formalized, including complete first-principles proofs of the cited error lower bounds (Theorems 4.3, 4.8, and 4.9 of Wang et al. 2024 as used in Section 3.4) and Normal-Inverse-Gamma / Student-$t$ marginalization (Section 3.5). Eight statements or intermediate steps in `arXiv:2510.21691v4` whose literal text fails on continuous or discrete instances are accompanied by machine-checked counterexamples and sharp repaired theorems documented in [Formalization Notes](#formalization-notes). Empirical neural-network training runs, experimental setups, and benchmark plots in Section 4.7, the experimental evaluations of Section 6.1, the Swiss-roll training setup of Appendix C, and Appendices B and D–F are outside the scope of mathematical theorem proving.

## Module Map

All modules live under `Papers/arxiv-2510.21691/` and are re-exported by [`Papers.arxiv_2510_21691`](Papers/arxiv_2510_21691/):

| Module | Paper Coverage | Main Contents |
| --- | --- | --- |
| `Defs` | Sections 3.1–3.5, 4.1, 4.5, 5.1, 6, Appendix A | Equivariance/invariance taxonomy (`IsEquivariant`, `IsInvariant`, `IsRepEquivariant`, `HasCorrectEquivariance`), `IsOrbitDecomposition`, `orbitMeasure`, `majorityOrbitDissent`, `minorityOrbitDissent`, `orbitMean`, `orbitVariance`, `equivariantOrbitGram`, `equivariantOrbitMean`, `NormalInverseGammaPrior`, `fiberAcc`, `ece`, `fiberErrReg`, `gence`, `genceSq`, `genceSqScalar`, `aleatoricBleed`. |
| `OrbitDecomposition` | Section 3.1, Assumption 2, Appendix A | Constructors for `IsOrbitDecomposition` from `MeasureTheory.IsFundamentalDomain`, finite groups with stabilizers (`stabilizerInvWeight`), and measurable product actions; measurability of orbit measures and orbit moments. |
| `EquivariantErrorBounds` | Sections 3.4–3.5 | First-principles proofs of `thm:cls_lwr` (`errCls_withDensity_ge_integral_majorityOrbitDissent`), `thm:invreg` (`errReg_withDensity_ge_integral_orbitVariance`), `thm:equivareg` (`errReg_withDensity_ge_equivariant_orbitBound`), Normal-Inverse-Gamma prior moments, `integral_marginal_eq_studentTPDFReal`, evidential non-identifiability, and `counterexample_studentT_scale_unsquared`. |
| `ClassificationUpperBounds` | Sections 4.1–4.2 | ECE `[0, 1]` bounds, binned conditional accuracy/ECE limits (`eq:well_def`), unconstrained `prop:naive` (`ece_le_half_add_integral_abs_sub_half`), and repaired invariant upper bounds (`ece_le_integral_fiber_majorityOrbitDissent`, `ece_le_min_fiber_dissent`, `ece_le_one_sub_min_fiber_dissent_of_card_two`, `ece_le_rescaled_orbitDissent`). |
| `ClassificationLowerBounds` | Section 4.5, Appendix C | Minority orbit dissent error upper bound and accuracy lower bound (`prop:cls_acc_up`), `nt:note` identity (`minorityOrbitDissent_eq_orbitDensity_of_omits_label`) and `counterexample_nt_note_zero_claim`, `thm:ece_lb` (`ece_ge_integral_sub_of_fiber_minorityOrbitDissent`), finite-sample `sampleBinnedECE`, and Hoeffding calibration concentration (`measure_abs_sampleCE_sub_ece_gt_le`). |
| `DiscreteClassificationBounds` | Section 4.2 | Exact finite-domain bounds `ece_le_discrete_min_orbitDissent` and `ece_le_one_sub_discrete_min_orbitDissent_of_card_two`, plus the 2D reflection counterexample `counterexample_thm_inc_bound_and_binary_cor` refuting unnormalized continuous `q(F_p) > 1` substitutions. |
| `CoareaBounds` | Section 4.3 | Submersion coarea pushforward density (`eq:reparam_density`, `map_withDensity_eq_withDensity_coareaFiberDensity`), Lipschitz/anti-Lipschitz gradient bounds and `d ≥ 2` obstruction, repaired `prop:bilipschitzbounds` (`ece_le_coarea_gradient_bounds`), and 1D bi-Lipschitz `counterexample_prop_bilipschitzbounds`. |
| `LipschitzLowerBounds` | Section 4.5 | Exact discrete and repaired continuous Hausdorff-fiber bounds for `prop:h_p_low` and `prop:lowest` (`ece_ge_setIntegral_coareaFiberDensity_of_fiber_orbitDecomposition`, `ece_ge_lipschitz_fiberMass_bounds`), and 2D reflection `counterexample_prop_h_p_low_and_lowest`. |
| `RegressionCalibration` | Sections 5.1–5.3, 5.5, 6.1 | Geary `√(2/π)` MAD identity (`rmk:clarify_factor`), invariant and equivariant `GENCE` upper bounds (`thm:GENCE_UB`, `thm:equi_UQ_final_thm`) with divergence/convergence analysis (`rmk:converge`), scalar `GENCE_sq` lower bound (Theorem 5), `aleatoricBleed` lower bounds, and `SO(3)`/`O(3)` equivariance taxonomy for `spiralVectorField` and `sinusoidalVectorField`. |
| `EquivariantExamples` | Sections 4.6, 5.4 | Permutation-invariant shallow DeepSets Lipschitz (`K = 25 √24`, `K⁻¹ < 9 / 1000 < 0.03`) and discrete classification/ECE lower bounds (`ex:deep_sets`), and 5-point-cloud `E(2)`-invariant `GENCE` calculation (`ex:invariant_regression`, `fig:spectra`, `gence_pointCloud5_bounds_and_limits`). |
| `ClassificationExamples` | Section 4.4 | Unit-square binary classification (`ex:comparison`, `fig:unitsquare`) with truncated-normal confidence distributions (`μ ∈ {0.5, 0.25, 0.75}`, `σ = 0.1`), horizontal-orbit disintegration, and uniform `(1 - r)` ECE tightening. |
| `CircleClassificationExamples` | Sections 4.2, 4.4, 4.5 | 20-point circle reflection (`ex:reflect`, `fig:circle` (a)–(b)) and rotation (`ex:rotate`, `fig:circle` (c)) calibration bounds, and 12-class rotation-invariant sharpness and erratum witness (`Example 5`, `circle12_rotate_calibration_bounds`). |

## Canonical Upstream Carriers

- **Group actions & equivariance**: `Group`, `MulAction`, `DistribMulAction`, `LinearIsometryEquiv`, `Matrix.orthogonalGroup`, `Matrix.specialOrthogonalGroup`, `Circle`, `ZMod.toCircle`.
- **Measure theory & disintegration**: `MeasureTheory.Measure`, `Measure.map`, `Measure.withDensity`, `Measure.bind`, `MeasureTheory.IsFundamentalDomain`, `MeasureTheory.IsFiberwiseDisintegration` (`PaperLib.MeasureTheory.Constructions.MeasureDisintegration`), `Measure.euclideanHausdorffMeasure`.
- **Coarea & Euclidean geometry**: `TauCeti.MeasureTheory.Function.Coarea.Real`, `TauCeti.Analysis.InnerProductSpace.NormDet`, `TauCeti.Geometry.Euclidean.Volume.Measure`, `EuclideanSpace ℝ (Fin d)`.
- **Metric / Lipschitz spaces**: `LipschitzWith`, `AntilipschitzWith`, `BiLipschitzWith` (`PaperLib.Topology.MetricSpace.BiLipschitz`).
- **Probability & concentration**: `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.studentTPDFReal`, `TauCeti.Probability.inverseGammaMeasure`, `TauCeti.Probability.truncatedNormalMeasure`, `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`, `ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun`.

## Formalization Notes

This document records mathematical inaccuracies identified during Lean 4 formalization of Edward Berman, Jacob Ginesin, Marco Pacini, and Robin Walters, *On Uncertainty Calibration for Equivariant Functions* (`arXiv:2510.21691v4`), together with compiling genuine-carrier counterexamples and sharp repaired theorems in `namespace Papers.arxiv_2510_21691`.

### 1. Section 3.5 & Section 6.1 — Student-$t$ marginal scale parameter (`main.tex:333, 986`)

* **Compiled source claim**: Section 3.5 (`sec:der`, `main.tex:333`) and Section 6.1 (`sec:tax_ab`, `main.tex:986`) state that integrating a Normal-Inverse-Gamma prior $(\gamma, \nu, \alpha, \beta)$ produces the marginal predictive density
  $$p(y_i \mid m) = \mathrm{St}\!\left(y_i;\, \gamma,\, \frac{\beta(1 + \nu)}{\alpha \nu},\, 2\alpha\right),$$
  passing $\sigma_{\mathrm{raw}} = \beta(1 + \nu) / (\alpha \nu)$ in the linear scale slot of `eq:st` (`St(x; μ, σ, ν) ∝ (1 + ((x - μ)/σ)² / ν)^{-(ν+1)/2} / σ`).
* **Mathematical issue**: Matching the Normal-Inverse-Gamma marginal integral $\int_0^\infty \mathcal{N}(y \mid \gamma, s (1 + \nu)/\nu)\, \mathrm{InvGamma}(s; \alpha, \beta)\, ds$ against the Student-$t$ density with $2\alpha$ degrees of freedom yields the scale parameter $\sigma = \sqrt{\beta(1 + \nu) / (\alpha \nu)}$, not $\beta(1 + \nu) / (\alpha \nu)$ (which is $\sigma^2$).
* **Counterexample**: `EquivariantErrorBounds.lean`, theorem `counterexample_studentT_scale_unsquared`, exhibits $m = (\gamma = 0, \nu = 1, \alpha = 2, \beta = 2)$ where `m.studentTScale = √2 ≠ 2 = σ_raw` and the true marginal density at $y = 0$ strictly differs from substituting $\sigma_{\mathrm{raw}} = 2$ into `eq:st`.
* **Repaired formalization**: `NormalInverseGammaPrior.studentTScale` ($\sqrt{\beta(1 + \nu)/(\alpha \nu)}$) and `NormalInverseGammaPrior.integral_marginal_eq_studentTPDFReal` in `EquivariantErrorBounds.lean`.

### 2. Section 4.2 — Unnormalized fiber density in `thm:inc_bound` and `cor:binary_cor` (`main.tex:447–448, 475`)

* **Compiled source claim**: In the proof of Theorem 1 (`thm:inc_bound`, `main.tex:447–448`), after replacing the renormalized conditional fiber density $q_p(z) = q(z) / q(\mathcal{F}_p)$ with $q(z)$, the paper bounds $-\int_{P_2} r(p) \int_{F_p} k_p(Gx)\, dx\, dp \leq -k(Gx^*) \int_{P_2} r(p)\, dp$, and deduces $\mathrm{ECE} \leq 1 - k(Gx^*)$ in Corollary 2 (`cor:binary_cor`, `main.tex:475`).
* **Mathematical issue**: Because $q_p(z) = q(z) / \int_{\mathcal{F}_p} q(w)\, dw_p$, the pointwise inequality $q_p(z) \geq q(z)$ holds on finite discrete spaces where $q(\mathcal{F}_p) \leq 1$, but reverses on continuous spaces whenever a fiber density integral $q(\mathcal{F}_p)$ exceeds $1$ (indeed, on continuous domains $q_p$ is a $(d-1)$-dimensional Hausdorff fiber density while $q$ is a $d$-dimensional volume density).
* **Counterexample**: `DiscreteClassificationBounds.lean`, theorem `counterexample_thm_inc_bound_and_binary_cor`, constructs a smooth `horizReflectSubgroup`-invariant binary classification problem on `EuclideanSpace ℝ (Fin 2)` with $h_P(x) = 10 x_1$ (`fderiv ℝ hP x ≠ 0`), density $q = 10$ on $([-1/2, 1/2] \setminus \{0\}) \times [0, 1/10]$, and explicit `IsFiberwiseDisintegration`, achieving `k(Gx^*) = 10` on every in-support orbit, `μP.real P₂ = 1`, `ece = 1 / 4`, literal Theorem 1 bound `-37 / 4 < 1 / 4`, and literal Corollary 2 bound `-9 < 1 / 4`.
* **Repaired formalization**: Exact finite-domain statements `ece_le_discrete_min_orbitDissent` and `ece_le_one_sub_discrete_min_orbitDissent_of_card_two` (`DiscreteClassificationBounds.lean`); sharp continuous fiber-density and rescaled bounds `ece_le_integral_fiber_majorityOrbitDissent`, `ece_le_min_fiber_dissent`, `ece_le_one_sub_min_fiber_dissent_of_card_two`, and `ece_le_rescaled_orbitDissent` (`ClassificationUpperBounds.lean`).

### 3. Section 4.3 — Bi-Lipschitz constant bound in `prop:bilipschitzbounds` (`main.tex:508–534`)

* **Compiled source claim**: Proposition 2 (`prop:bilipschitzbounds`, `main.tex:508–534`) assumes $h_P$ is differentiable, has nowhere-vanishing gradient, and is $(K_1, K_2)$-bi-Lipschitz ($\frac{1}{K_2} d_X(x_1, x_2) \leq d_Y(h_P x_1, h_P x_2) \leq K_1 d_X(x_1, x_2)$), and claims
  $$\mathrm{ECE} \leq \frac{1}{2} + \frac{K_2}{4} + \min\!\left\{0,\, -k(Gx^*) K_2 \int_{P_2} dp \int_{Gx^\diamond} q(x)\, dx\right\}.$$
* **Mathematical issue**:
  1. In the proof (`main.tex:520–522`), $\int_0^1 \int_{\mathcal{F}_p} K_2 q(x)\, dx_p \left|\frac{1}{2} - p\right| dp$ is bounded above by $\int_0^1 \int_X K_2 q(x)\, dx \left|\frac{1}{2} - p\right| dp = K_2 / 4$. However, the $(d-1)$-dimensional Hausdorff fiber mass $\int_{\mathcal{F}_p} q(x)\, dx_p$ is not bounded by the $d$-dimensional total integral $\int_X q(x)\, dx = 1$ (for example, concentrating $q$ in a thin interval in $d = 1$ makes the zero-dimensional fiber sum $\int_{\mathcal{F}_p} q(x)\, dx_p$ arbitrarily large).
  2. Symmetrically, the second proof inequality (`main.tex:525–532`) bounds $\int_{\mathcal{F}_p} K_2 q(x)\, dx_p$ below using $K_2$ (the upper bound on $|\nabla h_P|^{-1}$) rather than $K_1^{-1}$ (the lower bound on $|\nabla h_P|^{-1}$), and bounds a $(d-1)$-dimensional Hausdorff integral below by a $d$-dimensional orbit integral.
  3. Moreover, `not_biLipschitzWith_euclidean_to_real_of_two_le` establishes that no map $\mathbb{R}^d \to \mathbb{R}$ is bi-Lipschitz for $d \geq 2$, rendering the bi-Lipschitz assumption vacuous in dimension $d \geq 2$ and motivating the pointwise gradient-norm formulation in `ece_le_coarea_gradient_bounds`.
* **Counterexample**: `CoareaBounds.lean`, theorem `counterexample_prop_bilipschitzbounds`, constructs on `EuclideanSpace ℝ (Fin 1)` (trivial symmetry group `⊥`) the differentiable, nowhere-critical bi-Lipschitz map $h_P(x) = 2x_0$ (`BiLipschitzWith 2⁻¹ 2 hP`, corresponding to paper parameters $K_1 = 2$, $K_2 = 1/2$), density $q = 20 \cdot \mathbf{1}_{[9/20, 1/2]}$, and exact `IsFiberwiseDisintegration`, yielding $k = 0$, $P_2 = \emptyset$, and `ece = 19 / 20 > 5 / 8 = 1 / 2 + K₂ / 4`.
* **Repaired formalization**: `not_biLipschitzWith_euclidean_to_real_of_two_le` and `ece_le_coarea_gradient_bounds` in `CoareaBounds.lean`, replacing the vacuous $d \geq 2$ bi-Lipschitz hypothesis with pointwise gradient bounds, conditioning on explicit fiber Hausdorff mass bounds $M$ (upper on $[0, 1]$) and $q_{\mathrm{diam}}$ (lower on $P_2$), and using $K_2$ for the upper bound and $K_1^{-1}$ for the lower bound.

### 4. Section 4.5 — Value of $\kappa(Gx)$ when every orbit omits a label (`nt:note`, `main.tex:621–623`)

* **Compiled source claim**: After stating in the first sentence that Proposition 3 (`prop:cls_acc_up`) is vacuous when every orbit omits at least one label, Note `nt:note` (`main.tex:622`) writes: *"In that case, the total minority dissent $\kappa(Gx)$ for each orbit is $0$."*
* **Mathematical issue**: The minority dissent $\kappa(Gx) = \max_{y \in Y} \int_{Gx} q(z)\mathbf{1}(f(z) \neq y)\, dz$ attains its maximum at any omitted label $y_0 \notin f(Gx)$, where $\mathbf{1}(f(z) \neq y_0) = 1$ for all $z \in Gx$. Thus $\kappa(Gx)$ equals the full orbit density $p(Gx) = \int_{Gx} q(z)\, dz$ (making the integrated bound $\int_F \kappa(Gx)\, dx = \int_F p(Gx)\, dx = 1$, which is why Proposition 3 becomes vacuous $\mathrm{err}_{\mathrm{cls}}(h) \leq 1$), not $0$.
* **Counterexample**: `ClassificationLowerBounds.lean`, theorem `counterexample_nt_note_zero_claim`, exhibits $X = \mathrm{Bool}$, $Y = \mathrm{Fin}\, 3$, uniform probability mass $q = 1/2$, and $f(\mathrm{true}) = 0$, $f(\mathrm{false}) = 1$ (omitting class $2$), giving `minorityOrbitDissent = 1 ≠ 0`.
* **Repaired formalization**: `minorityOrbitDissent_eq_orbitDensity_of_omits_label` in `ClassificationLowerBounds.lean`.

### 5. Section 4.5 — Classification error in the 12-class circle example (`Example 5`, `main.tex:625–627`)

* **Compiled source claim**: Example 5 (`main.tex:626`) describes a rotation-invariant classifier predicting 1 of 12 classes on 12 uniformly distributed points along $S^1$ with a bijection between points and classes, and states: *"Here, the minority label can be any $1$ of the $12$ labels, resulting in an error of $1/12$."*
* **Mathematical issue**: Any rotation-invariant classifier on the transitive $C_{12}$-orbit is constant, predicting a single label $y_0$. Under a bijection between the 12 points and 12 classes, the classifier is correct on only 1 point and wrong on the remaining 11 points: its classification *accuracy* is $1/12$, while its classification *error* is $11/12$ (matching $\kappa(Gx) = 11/12$ in Proposition 3 and the "broken clock" footnote).
* **Counterexample & repaired formalization**: `CircleClassificationExamples.lean`, theorem `circle12_rotate_calibration_bounds`, proves for every `CircleRot 12`-invariant `h : Circle12 → ZMod 12 × ℝ` that `minorityOrbitDissent = 11 / 12`, `accCls = 1 / 12`, `errCls = 11 / 12 ≠ 1 / 12`, the Theorem 2 ECE lower bound (`m = 1 / 12`), and exact calibration error `ece = |1 / 12 - p₀|`.

### 6. Section 4.5 — Unadjusted orbit mass and Hausdorff fiber integrals in `prop:h_p_low` and `prop:lowest` (`main.tex:644–683`)

* **Compiled source claim**: Proposition 4 (`prop:h_p_low`, `main.tex:644–663`) sets $m' = 1 - \left(\int_{Gx^*} q(z)\, dz\right)^{-1} \int_F \kappa(Gx)\, dx$ and claims $\mathrm{ECE} \geq \int_0^{m'} \int_{\mathcal{F}_p} |\nabla h_P(x)|^{-1} q(x)\, dx_p\, (m' - p)\, dp$. Proposition 5 (`prop:lowest`, `main.tex:669–683`) further assumes $h_P$ is $K$-Lipschitz and claims $\mathrm{ECE} \geq \int_0^{m'} \int_{Gx^*} \frac{q(x)}{K}\, dx\, (m' - p)\, dp$.
* **Mathematical issue**:
  1. In `prop:h_p_low` (`main.tex:658–660`), $\int_{\mathcal{F}_{p^*}} q(z)\, dz_{p^*}$ is the $(d-1)$-dimensional Hausdorff fiber mass of $\mathcal{F}_{p^*}$, which can be strictly smaller than the $d$-dimensional orbit integral $\int_{Gx^*} q(z)\, dz$ even for transitive / finite-orbit symmetries, so $m \geq m'$ fails when $\int_{\mathcal{F}_{p^*}} q < \int_{Gx^*} q$.
  2. In `prop:lowest` (`main.tex:677–681`), the $(d-1)$-dimensional Hausdorff integral $\int_{\mathcal{F}_p} \frac{q(x)}{K}\, dx_p$ is again replaced by the $d$-dimensional orbit integral $\int_{Gx^*} \frac{q(x)}{K}\, dx$.
* **Counterexample**: `LipschitzLowerBounds.lean`, theorem `counterexample_prop_h_p_low_and_lowest`, constructs a smooth, nowhere-critical, $1$-Lipschitz map $h_P(x) = x_1$ on `EuclideanSpace ℝ (Fin 2)` invariant under horizontal reflection `horizReflectGroup ≤ O(2)`, with `orbitDensity = 40`, $m' = 79/80$, and exact `IsFiberwiseDisintegration`, giving `ece = 1 / 8`, whereas the literal Proposition 4 integral equals `29 / 80 > 1 / 8` and the literal Proposition 5 integral equals `6241 / 320 > 1 / 8`.
* **Repaired formalization**: Exact finite-domain lower bound `ece_ge_setIntegral_sub_of_fintype_orbitDensity_min` and repaired continuous Hausdorff-fiber lower bounds `ece_ge_setIntegral_coareaFiberDensity_of_fiber_orbitDecomposition` and `ece_ge_lipschitz_fiberMass_bounds` in `LipschitzLowerBounds.lean`.

### 7. Section 5.4 — Dropped `0.5` factor in `ex:invariant_regression` (`main.tex:922`)

* **Compiled source claim**: In Example 7 (`ex:invariant_regression`, `main.tex:922`), the displayed computation simplifies
  $$\mathrm{GENCE} \leq 1 + \left(0.5 \cdot \frac{0}{\lVert \sqrt{\frac{2}{\pi} s_2} \rVert_2^2}\right) + \left(0.5 \cdot \frac{\pi / 8}{\lVert \sqrt{\frac{2}{\pi} s_1} \rVert_2^2}\right) = 1 + \frac{\pi / 8}{\lVert \sqrt{\frac{2}{\pi} s_1} \rVert_2^2}.$$
* **Mathematical issue**: Simplifying the second parenthesized term preserves the fiber probability weight $0.5$, yielding $1 + \frac{\pi / 16}{\lVert \sqrt{\frac{2}{\pi} s_1} \rVert_2^2}$, strictly sharper than $1 + \frac{\pi / 8}{\lVert \sqrt{\frac{2}{\pi} s_1} \rVert_2^2}$. (The paper's displayed inequality remains true and both expressions share the same $D_1 \to \infty$ and $D_1 \to 0^+$ asymptotics.)
* **Formalization**: `EquivariantExamples.lean`, theorem `gence_pointCloud5_bounds_and_limits`, proves the exact inequality `gence ≤ 1 + (π / 16) / ‖√((2/π) s₁)‖²`, the displayed bound `gence ≤ 1 + (π / 8) / ‖√((2/π) s₁)‖²`, the discrepancy `(1/2) * ((π/8)/D₁) = (π/16)/D₁ ≠ (π/8)/D₁`, and both limits.

### 8. Section 4.6 — Lipschitz reciprocal `0.03` and discrete domain in `ex:deep_sets` (`main.tex:727–738`)

* **Compiled source claim**: Example 6 (`ex:deep_sets`, `main.tex:727–738`) computes for $n = 24$ that $\sigma_{\max}(11^\top) = 24$ and $\sigma_{\max}(1^\top) \approx 4.9$ (exact $\sqrt{24}$), giving Lipschitz constant $K = \sigma_{\max}(1^\top)(1 + \sigma_{\max}(11^\top)) = 25\sqrt{24} \approx 122.47$, then substitutes $0.03$ for $1/K$ in Proposition 5 (`prop:lowest`) to write $\int_0^{0.25} 0.03(0.25 - p)\,dp = 0.001$.
* **Mathematical issue**:
  1. The reciprocal of $K = 25\sqrt{24}$ is $1/K = 1/(25\sqrt{24}) \approx 0.008165 < 0.009$, strictly smaller than $0.03$, so $\int_0^{0.25} K^{-1}(0.25 - p)\,dp = (25\sqrt{24})^{-1}/32 \approx 0.000255 < 3/10000 < 3/3200 = \int_0^{0.25} 0.03(0.25 - p)\,dp \approx 0.001$ (using $0.03 > K^{-1}$ reverses the lower bound direction).
  2. Proposition 5 is a continuous coarea theorem (Section 4.5, refuted in literal continuous form in Section 6 above), whereas the $24$-element permutation dataset $S_4$ is finite and discrete (`n = 4` elements per permutation versus `4! = 24` dataset size), so the exact discrete Proposition 4 bound applies directly with $m' = 1/4$ and no $1/K$ factor.
* **Formalization & verification**: `EquivariantExamples.lean` proves `K = 25 * √24`, `K⁻¹ < 9 / 1000 < 3 / 100`, and `∫_{[0, 1/4]} K⁻¹ (1/4 - p) dp < 3 / 10000 < ∫_{[0, 1/4]} (3/100)(1/4 - p) dp` in `deepSets_lipschitz_24_reciprocal_and_integral`, together with the exact discrete calibration lower bound `ece_deepSets_discrete_lower_bound` (and `ece_deepSetsConfidence_discrete_lower_bound` for `deepSetsConfidence 4`) on `Equiv.Perm (Fin 4)`.
