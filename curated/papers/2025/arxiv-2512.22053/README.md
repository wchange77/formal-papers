# Local Identifiability of a Parameter Function in a System of Differential Equations (`arXiv:2512.22053v1`)

Lean 4 formalization of V. S. Shalgin (В. С. Шалгин), *"Local identifiability of a parameter function in a system of differential equations"* (*"Локальная идентифицируемость параметра-функции в системе дифференциальных уравнений"*), `arXiv:2512.22053v1` (submitted 2025-12-26).

## Formalization Notes

Source paper: V. S. Shalgin (В. С. Шалгин), *"Local identifiability of a parameter function in a system of differential equations"* (*"Локальная идентифицируемость параметра-функции в системе дифференциальных уравнений"*), `arXiv:2512.22053v1` (submitted 2025-12-26; compiled source `main.tex`).

### 1. Quantifier Order for the Subinterval Constants $(\alpha_k, \beta_k, \gamma_k, \kappa_k)$ in $K(\tau_k, \tau_{k+1})$ and $H(\tau_k, \tau_{k+1})$

- **Compiled source location (`arXiv:2512.22053v1`)**:
  - Section 2, `main.tex` lines 226–253 and Theorem 1 (`main.tex:333–339`), compared with lines 288 and 528–554.
  - Section 3, `main.tex` lines 597–624 and Theorem 2 (`main.tex:631–637`), compared with line 887.
- **Note**:
  - When introducing membership of $p \in C^1(\mathcal{I})$ in the subinterval classes $K(\tau, \theta)$ (lines 226–253) and $H(\tau, \theta)$ (lines 597–624), the text writes *"существуют такие числа $\alpha > 0$, $\beta > 0$, зависящие от промежутка $[\tau, \theta]$, что $\|\Delta p\|_{i,\tau,\theta} \ge \alpha \|\Delta p\|_{\tau,\theta}$, $|\Psi_{\tau,\theta}(\Delta p)| \ge \beta \|\mathcal{D}\Delta p\|_{i,\tau,\theta}$"* (and similarly *"существуют такие $\gamma > 0$ и $\kappa > 0$, зависящие от промежутка $[\tau, \theta]$"* in $(K_1)$–$(K_3)$ and $(H_1)$–$(H_3)$), without displaying $(\alpha, \beta, \gamma, \kappa)$ in the notation $K(\tau, \theta)$, $\mathcal{P}_K$, $H(\tau, \theta)$, or $\mathcal{P}_H$.
  - Read literally as an existential quantifier inside set comprehension ($\{p \in C^1(\mathcal{I}) : \exists \alpha, \beta, \gamma, \kappa > 0, \dots\}$), the constants $(\alpha, \beta, \gamma, \kappa)$ may depend on the individual parameter function $p$, allowing $\beta(p) \to 0$ as $\|p - p_0\|_{0, T} \to 0$ so that the quadratic linearization remainder $G_{\tau_k, \tau_{k+1}}(\Delta p) = o(\|\Delta p\|_{\tau_k, \tau_{k+1}})$ cancels the linear variational term $Y_{\tau_k}(\tau_{k+1}) \Psi_{\tau_k, \tau_{k+1}}(\Delta p)$.
  - By contrast, both the perturbation stability calculation (`main.tex` line 288, showing that a perturbed parameter $p + q$ lies in a class with rescaled constants $\widetilde{\alpha} \le \alpha/4$, $\widetilde{\beta} \le \beta/4$, $\widetilde{\gamma} \le \gamma$, $\widetilde{\kappa} \ge 4\kappa$) and the proof of Theorem 1 (`main.tex` lines 528–554, selecting a single uniform threshold $\delta_k > 0$ for $0 < \epsilon_k < \alpha_k \lambda_k \beta_k \nu_k$ from fixed positive constants $\alpha_k, \beta_k, \lambda_k, \nu_k$) treat $(\alpha_k, \beta_k, \gamma_k, \kappa_k)$ as fixed subinterval parameters of the class.
- **Counterexample under standing hypotheses (`Papers/arxiv_2512_22053/QuantifierCounterexamples.lean`)**:
  - Consider $n = l = 1$, $T = 1$, $D = \mathbb{R} \times \mathbb{R} \times \mathbb{R}$, $x_0 = 0$, $p_0(t) \equiv 0$, and the smooth scalar nonlinear system
    $$\dot{x}(t) = f(t, x(t), p(t)) = p(t) + p(t)^2$$
    (`Papers.arxiv_2512_22053.quadParamField`). Every standing regularity and global Cauchy solvability hypothesis holds (`standingHypotheses_quadParamField`), and along $x(t, \{p_0\}) \equiv 0$ one has $\mathcal{D}(t) = [1]$ and $\mathcal{B}(t) = [1]$ with $\det \mathcal{D}(t) = \det \mathcal{B}(t) = 1 \neq 0$ for all $t \in [0, 1]$, so the system belongs to both $\mathcal{K}(p_0)$ (`inClassK_quadParamField`) and $\mathcal{H}(p_0)$ (`inClassH_quadParamField`) in boundary case $(K_4)$ / $(H_4)$ with finite observation sets $\Theta_{\mathcal{K}}(p_0) = \Theta(p_0) = \{0, 1\}$ (`thetaK_quadParamField`, `thetaH_quadParamField`).
  - For any neighborhood radius $\varepsilon > 0$, choose $r \in (0, \min(\varepsilon, 1))$ and define the smooth affine parameter
    $$p_r(t) = r\left(t - \frac{1}{2}\right) - \frac{1 - \sqrt{1 - r^2 / 3}}{2}.$$
    Then $0 < \|p_r - p_0\|_{0, 1} < \varepsilon$, $\|p_r\|_{i, 0, 1} > 0$, and $|\Psi_{0, 1}(p_r)| = \left|\int_0^1 p_r(t)\,dt\right| = \frac{1 - \sqrt{1 - r^2 / 3}}{2} > 0$, so $p_r$ belongs to both per-parameter existential classes `existentialClassPK` and `existentialClassPH` (with per-parameter constant $\beta_r = |\Psi_{0, 1}(p_r)| / \|p_r\|_{i, 0, 1} = O(r) \to 0$ as $r \to 0^+$). However,
    $$x(0, \{p_r\}) = 0 = x(0, \{p_0\}) \qquad \text{and} \qquad x(1, \{p_r\}) = \int_0^1 \bigl(p_r(t) + p_r(t)^2\bigr)\,dt = 0 = x(1, \{p_0\}),$$
    so $p_r$ is indistinguishable from $p_0$ on $\Theta_{\mathcal{K}}(p_0) = \Theta(p_0) = \{0, 1\}$. This yields the formal disproofs `Papers.arxiv_2512_22053.not_isLocallyIdentifiable_existentialClassPK` and `Papers.arxiv_2512_22053.not_isLocallyIdentifiable_existentialClassPH` under standard Lean axioms.
- **Formalized resolution**:
  - In `Papers/arxiv_2512_22053/IdentifiabilityDefs.lean` and `Papers/arxiv_2512_22053/GramClassH.lean`, the subinterval predicates `InKInterval` and `InHInterval` take explicit scalar subinterval constants $\alpha, \beta, \gamma, \kappa \in \mathbb{R}$ and the intersection classes `classPK` and `classPH` take explicit subinterval parameter tuples $\alpha, \beta, \gamma, \kappa : \mathrm{Fin}(s + 1) \to \mathbb{R}$, matching lines 288 and 528–554 of `main.tex`. Under positive subinterval constants (`∀ k, 0 < α k`, `0 < β k`, `0 < γ k`, `0 < κ k`), `IdentifiabilityTheorems.lean` proves Theorems 1 and 2 (`Papers.arxiv_2512_22053.isLocallyIdentifiable_classPK` and `Papers.arxiv_2512_22053.isLocallyIdentifiable_classPH`), while `classPK_subset_existentialClassPK` and `classPH_subset_existentialClassPH` link the fixed-constant classes to their per-parameter existential counterparts.

## Source & Attribution

- **Title**: *Local identifiability of a parameter function in a system of differential equations* (*Локальная идентифицируемость параметра-функции в системе дифференциальных уравнений*)
- **Author(s)**: V. S. Shalgin (В. С. Шалгин)
- **Copyright**: Copyright © 2025 V. S. Shalgin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22053 (`arXiv:2512.22053v1`, submitted 2025-12-26); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2512_22053` across the concrete leaf modules under `Papers/arxiv_2512_22053/`, and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorem axioms or unproved open-conjecture hypotheses are used; in particular, the spectral continuation and one-sided differentiability results for singular values / matrix mininorms cited from Kato (1966) and Dieci–Eirola (1999) in Section 3 are proved from first principles on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

One statement-level quantifier-order clarification for the subinterval constants $(\alpha_k, \beta_k, \gamma_k, \kappa_k)$ in the classes $K(\tau_k, \tau_{k+1})$ and $H(\tau_k, \tau_{k+1})$ — matching the paper's perturbation calculation (`main.tex` line 288) and main proof (`main.tex` lines 528–554), together with compiling smooth nonlinear counterexamples to the per-parameter existential reading — is documented in `## Formalization Notes` and formalized in `Papers/arxiv_2512_22053/QuantifierCounterexamples.lean`.

## Mathematical Overview & Shared Carriers

The paper studies local parametric identifiability of an infinite-dimensional $C^1$ parameter function $p : \mathbb{R} \to \mathbb{R}^l$ in the nonlinear system of ordinary differential equations
$$\dot{x}(t) = f(t, x(t), p(t)), \qquad t \in [0, T], \quad x(0) = x_0,$$
from observations of the state trajectory $x(t, \{p\}) \in \mathbb{R}^n$ at a finite set of times $\Theta \subset [0, T]$:

1. **Square-dimension case ($l = n$, Section 2)**: When every zero $\tau \in [0, T]$ of $\det \mathcal{D}(t) = \det \frac{\partial f}{\partial p}(t, x(t, \{p_0\}), p_0(t))$ has finite asymptotic multiplicity $\det \mathcal{D}(\tau + t) = h_\tau t^{\nu_\tau} + o(t^{\nu_\tau})$ ($h_\tau \neq 0$, $\nu_\tau \in \mathbb{N}_+$), the interior zeros $0 < \tau_1 < \dots < \tau_s < T$ are finite in number and partition $[0, T]$ via $\Theta_{\mathcal{K}}(p_0) = \{0 = \tau_0 < \tau_1 < \dots < \tau_{s+1} = T\}$. Using a weighted $L^1$ coercivity estimate for $\mathcal{D}(t)$ (`l1Norm_mulVec_ge_of_det_asymp`, Lemma 1) and Duhamel linearization (`linearizationRemainder_o_supNormOn`), Theorem 1 (`isLocallyIdentifiable_classPK`) proves local parametric identifiability of $p_0$ in $\mathcal{P}_K = \bigcap_{k=0}^s K(\tau_k, \tau_{k+1})$ from observations on $\Theta_{\mathcal{K}}(p_0)$ (or $\Theta_{\mathcal{K}}(p_0) \setminus \{0\}$ since $x(0, \{p\}) = x_0$).
2. **Rectangular-dimension case ($l \le n$, Section 3)**: When $l \le n$ and every zero $\tau \in [0, T]$ of the Gram determinant $\det \mathcal{B}(t) = \det(\mathcal{D}(t)^T \mathcal{D}(t))$ is of second order $\det \mathcal{B}(\tau + t) = h_\tau^2 t^2 + o(t^2)$ ($h_\tau > 0$), Lemma 2 (`contDiffOn_mininorm_of_det_asymp_left`, `contDiffOn_mininorm_of_det_asymp_right`) establishes one-sided $C^1$ differentiability of the matrix mininorm $\mu(\mathcal{D}(t)) = \sqrt{\lambda_{\min}(\mathcal{B}(t))}$ up to the singular endpoint via implicit-function continuation of the simple zero eigenpair, Lemma 3 (`l1Norm_mulVec_ge_of_det_transpose_mul_self_asymp`) proves the resulting $L^1$ coercivity inequality, and Theorem 2 (`isLocallyIdentifiable_classPH`) deduces local parametric identifiability in $\mathcal{P}_H = \bigcap_{k=0}^s H(\tau_k, \tau_{k+1})$ from observations on $\Theta(p_0)$.

Canonical upstream carriers reused across the formalization include:
- Euclidean state and parameter spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin l)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), bridged with matrices via `Matrix.toEuclideanLin` / `Matrix.toEuclideanCLM` (`TauCeti.Analysis.Matrix.EuclideanLin`).
- Linearized fundamental matrix via `TauCeti.linearPropagator` and `TauCeti.extendIcc` (`PaperLib.Analysis.ODE.ParametricLinear`), and two-sided Gronwall bounds via `TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le` (`TauCeti.Analysis.ODE.Gronwall.TwoSided`).
- Matrix spectra, singular values, compact/full SVD, and min-eigenvalue APIs via `Matrix.IsHermitian.eigenvalues₀` (`TauCeti.Analysis.Matrix.Eigenvalues.Basic`), `LinearMap.singularValues` (`TauCeti.Analysis.Matrix.SingularValues`), `Matrix.CompactSVD` / `Matrix.FullSVD` (`PaperLib.Analysis.Matrix.CompactSVD`), and `Matrix.minEigenvalue` (`PaperLib.Analysis.Matrix.MinEigenvalueViscosity`).
- Implicit function theorem and closed-interval $C^1$ jet assembly via `ContDiffAt.implicitFunction` (`TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`) and `TauCeti.contDiffOn_Icc_of_continuous_jet` (`TauCeti.Analysis.Calculus.ContDiff.ClosedInterval`).

## Module Map

| Module (`Papers/arxiv_2512_22053/`) | Source (`main.tex` lines) | Key Declarations (`namespace Papers.arxiv_2512_22053`) |
|:--- |:--- |:--- |
| `FunctionNorms.lean` | 126–129, 221–224 | `supNormOn`, `l1NormOn`, norm/seminorm properties, `l1NormOn_le_sub_mul_supNormOn`, `l1NormOn_split` |
| `AsymptoticZeros.lean` | 202–220, 357–360, 577–595 | `HasZeroAsympOrder`, `HasAbsZeroAsympOrder`, `HasZeroAsympOrder.unique_exponent`, `finite_interiorZeros_of_continuousOn_of_asymp`, `zeroPartition`, `strictMono_zeroPartition`, `ne_zero_on_Ioo_zeroPartition` |
| `MatrixMininorm.lean` | 341–349, 399–407, 575, 589–590, 639–674 | `mininorm`, `mininorm_eq_inv_l2OpNorm_inv`, `mininorm_ge_abs_det_div_l2OpNorm_adjugate`, `posSemidef_transpose_mul_self_rect`, `ker_toEuclideanLin_transpose_mul_self`, `mininorm_eq_sqrt_minEigenvalue`, `mininorm_eq_singularValues_last`, `mininorm_eq_compactSVD_last`, `mininorm_eq_fullSVD_last` |
| `RegularODE.lean` | 101–125 | `IsRegularField`, `IsCauchySolOn`, `eqOn_Icc_of_isCauchySolOn`, `cauchySol`, `contDiffOn_cauchySol` |
| `VariationalOperator.lean` | 145–162, 198, 512–520 | `dfdxMatrix`, `dfdpMatrix`, `amat`, `dmat`, `fundamentalMatrix`, `exists_pos_mininorm_fundamentalMatrix`, `psiOp` |
| `OperatorL1Norms.lean` | 255–266 | `psiL1Norm`, `norm_psiOp_le_psiL1Norm_mul`, `psiL1Norm_pos`, `dmatL1Norm`, `l1NormOn_dmat_le_dmatL1Norm_mul`, `dmatL1Norm_pos` |
| `LinearizationRemainder.lean` | 116–125, 163–183 | `linearizationRemainder`, `cauchySol_sub_eq_fundamentalMatrix_psiOp_add_linearizationRemainder`, `linearizationRemainder_o_supNormOn`, `exists_isCauchySolOn_of_supNormOn_sub_le` |
| `MininormSpectralDeriv.lean` | 696, 700–724 | `nonzeroEigenvalueProd`, `simple_zero_eigenvalue_of_det_asymp`, `exists_implicit_eigenpair_of_simple_zero` |
| `MininormEndpointDeriv.lean` | 675–757 (Lemma 2) | `contDiffOn_mininorm_of_det_asymp_left`, `contDiffOn_mininorm_of_det_asymp_right` |
| `WeightedCoercivity.lean` | 351–492 (Lemma 1), 759–885 (Lemma 3) | `exists_pos_l1Norm_mulVec_ge_of_ker_eq_bot`, `l1Norm_mulVec_ge_of_det_asymp`, `l1Norm_mulVec_ge_of_det_transpose_mul_self_asymp` |
| `IdentifiabilityDefs.lean` | 131–138 (Def. 1), 202–253, 336 (Def. 2) | `IsDistinguishableOn`, `IsLocallyIdentifiable`, `InClassK`, `thetaK`, `varthetaK`, `InKInterval`, `classPK`, `mem_classPK_self` |
| `GramClassH.lean` | 572–637 (Def. 3; Remark 1) | `bmat`, `InClassH`, `thetaH`, `InHInterval`, `classPH`, `mem_classPH_self`, `ker_bmat_eq_ker_dmat`, `det_bmat_eq_det_dmat_sq`, `inClassH_iff_simple_zero_dmat` |
| `ClassNondegeneracy.lean` | 255–331, 626–628 (Remark 2) | `exists_seed_with_support_in_interior`, `exists_radius_for_poly_mode`, `inKInterval_add_of_perturbation`, `inKInterval_add_of_l1NormOn_le_min`, `inHInterval_add_of_perturbation`, `inHInterval_add_of_l1NormOn_le_min`, `exists_infiniteDimensional_family_inKInterval`, `exists_infiniteDimensional_family_inHInterval` |
| `GlobalClassNondegeneracy.lean` | 341, 626–628 (Remark 2), 634 | `exists_infiniteDimensional_family_classPK`, `exists_infiniteDimensional_family_classPH` |
| `IdentifiabilityTheorems.lean` | 333–339, 496–557 (Thm. 1); 631–637, 887 (Thm. 2) | `isLocallyIdentifiable_classPK`, `isLocallyIdentifiable_classPH`, `benchmarkFieldK` (`inClassK_benchmarkFieldK`, `not_inClassH_benchmarkFieldK`, `isLocallyIdentifiable_benchmarkFieldK`), `benchmarkFieldH` (`inClassH_benchmarkFieldH`, `isLocallyIdentifiable_benchmarkFieldH`) |
| `QuantifierCounterexamples.lean` | 226–253, 333–339, 597–624, 631–637 | `existentialClassPK`, `existentialClassPH`, `quadParamField`, `standingHypotheses_quadParamField`, `not_isLocallyIdentifiable_existentialClassPK`, `not_isLocallyIdentifiable_existentialClassPH` |

## Intended-Domain Nonlinear Singular Benchmarks

`IdentifiabilityTheorems.lean` instantiates both main theorems on concrete nonlinear ODE systems with interior determinant degeneracies (writing 0-indexed coordinates $x = (x_0, x_1)$ and $p = (p_0, \dots)$):

- **Strict square class $\mathcal{K}(p_0) \setminus \mathcal{H}(p_0)$ (`benchmarkFieldK`)**: $n = l = 2$, $T = 2$, initial datum $x(0) = 0$, reference parameter $p_{\mathrm{ref}}(t) \equiv 0$, with nonlinear vector field $f(t, x, p) = ((t - 1)^2 p_0,\; p_1 + x_0^2)$ on $\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}^2$. Here $\det \mathcal{D}(t) = (t - 1)^2$ has an interior multiplicity-2 zero at $t = 1$, so the system belongs to $\mathcal{K}(0)$ with $\Theta_{\mathcal{K}}(0) = \{0, 1, 2\}$ (`inClassK_benchmarkFieldK`, `thetaK_benchmarkFieldK`) while $\det \mathcal{B}(t) = (t - 1)^4$ has order 4 rather than 2 (`not_inClassH_benchmarkFieldK`), witnessing $\mathcal{H}(0) \subsetneq \mathcal{K}(0)$ alongside nontrivial perturbations `benchmarkParamK` in `classPK` and `isLocallyIdentifiable_benchmarkFieldK`.
- **Strictly rectangular class $\mathcal{H}(p_0)$ (`benchmarkFieldH`)**: $l = 1 < n = 2$, $T = 2$, initial datum $x(0) = 0$, reference parameter $p_{\mathrm{ref}}(t) \equiv 0$, with nonlinear vector field $f(t, x, p) = ((t - 1) p_0,\; x_0^2)$ on $\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}^1$. Here $\mathcal{D}(t) = ((t - 1),\; 0)^T$ and $\det \mathcal{B}(t) = (t - 1)^2$ has an interior second-order zero at $t = 1$ with $\Theta(0) = \{0, 1, 2\}$ (`inClassH_benchmarkFieldH`, `thetaH_benchmarkFieldH`), nontrivial perturbations `benchmarkParamH` in `classPH`, and `isLocallyIdentifiable_benchmarkFieldH`.
