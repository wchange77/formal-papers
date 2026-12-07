# Preservation of Second Integrals by Runge–Kutta Methods

Lean 4 (`v4.36.0`, `module` system) formalization of Benjamin K Tapley,
*"On the preservation of second integrals by Runge–Kutta methods"* (`arXiv:2105.10929v1`).
All formalization results are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using shared canonical carriers from `Mathlib`, `TauCeti`,
and `PaperLib`.

## Module Map

- [Papers/arxiv_2105_10929.lean](Papers/arxiv_2105_10929/): root export module re-exporting all eight
  paper modules.
- [Defs.lean](Papers/arxiv_2105_10929/Defs.lean): continuous and discrete first and second integrals (`IsFirstIntegral`,
  `IsFirstIntegralOn`, `IsSecondIntegral`, `IsSecondIntegralOn`, `IsDiscreteFirstIntegral`,
  `IsDiscreteFirstIntegralOn`, `IsDiscreteSecondIntegral`, `IsDiscreteSecondIntegralOn`),
  affine forms (`affineForm`), multivariate Darboux polynomials (`IsDarbouxPolynomial`, recalling
  `MvPolynomial.IsDarbouxPoly`, and `IsDiscreteDarbouxPolynomial`), discrete affine cofactor
  pencils (`discreteCofactorPencil`, `discreteAffineCofactor`), and polynomial/matrix
  stability-function representations.
- [QuadraticNonPreservation.lean](Papers/arxiv_2105_10929/QuadraticNonPreservation.lean): Section 2 quadratic form
  stage/step expansions (`quadForm_stageOut_eq_sum_stage`, `quadForm_stage_expansion`,
  `quadForm_stageOut_cofactor_expansion`), coefficient-vanishing conditions
  (`burrageButcher_and_quadStageTensor_eq_zero_iff`), irreducibility of
  `x₀² + x₁² - x₂²` (`irreducible_lightConeQuad`), preservation of reducible products of affine
  second integrals, counterexample to the literal universal-ODE reading
  (`exists_forwardEuler_irreducible_quad_preserved`), sharp general non-preservation with nonzero
  cofactor for all nonzero-weight-sum tableaux (`not_forall_preserves_lightConeQuad`,
  `isOrderOne_not_forall_preserves_lightConeQuad`), and zero-weight-sum sharpness witness
  (`exists_zeroWeightSum_preserves_all_quad`).
- [AffinePreservation.lean](Papers/arxiv_2105_10929/AffinePreservation.lean): Section 3 affine preservation by implicit and
  explicit Runge–Kutta methods (`stageOut_affineForm_eq_discreteAffineCofactor_on`,
  `isDiscreteSecondIntegral_rkStep_affineForm`, `isDiscreteSecondIntegral_explicitStep_affineForm`),
  polynomiality of the discrete cofactor for explicit methods on polynomial ODEs
  (`isDiscreteDarbouxPolynomial_explicitStep_of_affine`), preservation of rational first integrals
  `Q / R` directly from the first-integral hypothesis
  (`isSecondIntegralOn_of_isFirstIntegralOn_div_affineForm`,
  `stageOut_div_affineForm_eq_of_isFirstIntegralOn`,
  `isDiscreteFirstIntegralOn_explicitStep_div_affineForm_of_isFirstIntegralOn`) and via
  skew-symmetric Poisson fields (`polyRescaledSkewField_isSecondIntegral`), and Jacobian
  determinant divisibility by `cTilde^(m - 1)` both in `MvPolynomial (Fin n) ℝ`
  (`det_jacobianMatrix_dvd_of_linearIndependent_affine_discreteDarboux`,
  `det_jacobianMatrix_explicitStepPoly_dvd_of_affine`,
  `exists_det_jacobianMatrix_explicitStepPoly_dvd_witness`) and with a global `ContinuousOn`
  quotient on open domains for `C¹` maps
  (`det_fderiv_dvd_of_linearIndependent_affine_discreteSecondIntegral_contDiffOn`).
- [ConstantCofactor.lean](Papers/arxiv_2105_10929/ConstantCofactor.lean): Subsection 3.1 and Appendix A on constant
  cofactors (`IsDiscreteSecondIntegral.iterate_const_cofactor_step_inv`,
  `isDiscreteSecondIntegral_explicitStep_const_cofactor`,
  `linear_test_stageOut_eq_stabilityFunction`), general continuum cofactor limit
  `tendsto_discreteAffineCofactor_sub_one_div`, modified non-rational integrals
  (`stageOut_rpow_div_preserved`, `isDiscreteFirstIntegralOn_explicitStep_rpow_div`,
  `stageOut_rpow_div_preserved_nonvacuous`), and continuum exponent and integral limits as `h → 0`
  (`tendsto_modifiedExponent_zero`, `tendsto_modifiedIntegral_zero`).
- [HigherIntegrals.lean](Papers/arxiv_2105_10929/HigherIntegrals.lean): Section 4 (before Subsection 4.1) on
  constant-coefficient linear higher integral subsystems
  (`stageOut_affineVec_eq_matrixStabilityFunction`,
  `explicitStep_affineVec_eq_matrixStabilityFunction`), diagonal Padé Runge–Kutta methods recalling
  `Matrix.diagPadeCoeff` and `Matrix.diagPadePoly` (`IsDiagonalPadeTableau`,
  `implicitMidpointTableau_isDiagonalPade`, `thetaPadeTableau`,
  `thetaPadeTableau_isDiagonalPade`, `isThetaPadeStep_iff_exists_stageSolution`,
  `IsThetaPadeStep`), exact preservation of skew-symmetric quadratic integrals
  (`stageOut_skewSymm_quadForm_preserved`, `thetaPadeStep_skewSymm_quadForm_preserved`,
  `stageOut_skewSymm_quadForm_preserved_nonvacuous`), and full Corollary 6 for arbitrary linear
  ODEs with arbitrary (possibly singular or inhomogeneous) quadratic first integrals
  (`isFirstIntegral_linear_quad_iff`, `linear_quadForm_preserved_of_isFirstIntegral`,
  `linear_eq_skew_mul_of_isUnit_det`, `linear_skewSymm_quadForm_preserved`).
- [Decoupling.lean](Papers/arxiv_2105_10929/Decoupling.lean): Subsection 4.1 decoupling counterexample
  (`genOdeCounterexample_not_decouplable`), repaired range-invariant decoupling theorem
  (`decouple_ode_of_range_invariant`, `decouple_ode_of_range_invariant_nonvacuous`), and
  Algorithm 1 decoupling step verification with affine-necessity counterexample and non-vacuity
  witness (`algorithm1_decouple_step`, `algorithm1_requires_affine_constraint`,
  `algorithm1_decouple_step_nonvacuous`).
- [Examples.lean](Papers/arxiv_2105_10929/Examples.lean): worked ODE examples 1–5 from Section 3 (including Subsection 3.1)
  (`example1_ralston_integrals`, `rk2ThetaTableau_specializations`,
  `example2_lv2D_rational_integral`, `example3_nonPoly2D_rational_integral`,
  `example4_ratOde3D_jacobian_and_integral`, `example5_lv3D_constant_cofactor`).
- [ExamplesAdvanced.lean](Papers/arxiv_2105_10929/ExamplesAdvanced.lean): worked ODE examples 6–10 from Subsections 3.1
  and 4–4.1 (`example6_nonRat3D_integral` through `example10_algorithm1_decoupling`).

## Mathematical Scope

Every compiled definition, lemma, proposition, corollary, theorem, algorithm verification, and
worked example in `AffineDPs.tex` (`arXiv:2105.10929v1`) is formalized under standard Lean axioms.
Two compiled theorems in the source preprint admit counterexamples under their literal hypotheses
and are formalized in sharp, amended form alongside verified counterexamples in
`## Formalization Notes`. Note that Figures 1(a) and 1(b) are empirical/numerical trajectory plots
rather than mathematical statements and are not formalized beyond the exact analytical invariants
in `example1_ralston_integrals`.

## Formalization Notes

The notes below record compiled mathematical statements in Benjamin K Tapley,
*"On the preservation of second integrals by Runge-Kutta methods"* (`arXiv:2105.10929v1`,
`AffineDPs.tex`) that fail under their literal standing assumptions, together with verified
counterexamples and sharp amended formulations in Lean 4.

### 1. Theorem 1 (``, lines 91–93 & 126–128 of `AffineDPs.tex`)

- **Compiled statement**: Theorem 1 asserts that given *any* autonomous ODE with an irreducible
  quadratic Darboux polynomial $p(\bx) \in \mathbb{K}_2[\bx]$, no Runge–Kutta method can preserve
  $p(\bx)$; its proof (lines 124–128) argues that preservation requires vanishing of both the
  Burrage–Butcher matrix $b_i b_j - b_i a_{ij} - b_j a_{ji} = 0$ and the stage tensor
  $a_{ij} a_{ik} - a_{ij} a_{jk} - a_{ik} a_{kj} = 0$, which holds iff $a_{ij} = 0$ and $b_j = 0$.
- **Why the literal universal-ODE statement and non-zero tableau claim need sharpening**:
  1. For specific ODEs (for instance linear or skew-symmetric systems, as the paper itself observes
     later in Corollary 6 and Examples 8–9, and even nonlinear quadratic ODEs), Runge–Kutta methods
     *can* preserve irreducible quadratic Darboux polynomials. Specifically, Forward Euler preserves
     the irreducible homogeneous quadratic Darboux polynomial $p(x_0, x_1, x_2) = x_0^2 + x_1^2 -
     x_2^2$ on the quadratic vector field $\dot{\bx} = x_0 \bx$ (`rayQuadField`) with nonzero
     cofactor $2 x_0$ and discrete cofactor $\tilde{c}(\bx) = (1 + h x_0)^2$.
  2. For the universal-method statement ("no consistent Runge–Kutta method preserves all irreducible
     quadratic second integrals"), the condition $b \ne 0$ alone is not sufficient: the 2-stage
     explicit tableau with $A = 0$ and $b = (1, -1)$ has $b \ne 0$ and nonzero Burrage–Butcher
     matrix yet $\sum_i b_i = 0$, so its step map is the identity and preserves every polynomial on
     every ODE. The sharp condition is $\sum_i b_i \ne 0$ (which holds for every order-1 method).
- **Counterexamples & formal repair** ([QuadraticNonPreservation.lean](Papers/arxiv_2105_10929/QuadraticNonPreservation.lean)):
  - `forwardEulerTableau_preserves_lightConeQuad` and
    `exists_forwardEuler_irreducible_quad_preserved` prove that Forward Euler preserves the
    irreducible quadratic `lightConeQuad` ($x_0^2 + x_1^2 - x_2^2$) with nonzero cofactor $2 x_0$
    on `rayQuadField`.
  - `burrageButcher_and_quadStageTensor_eq_zero_iff` characterizes eq. (126) exactly by
    `T.matrix = 0 ∧ T.weights = 0`, `exists_zeroWeightSum_preserves_all_quad` proves sharpness of
    $\sum_i b_i \ne 0$, and `not_forall_preserves_lightConeQuad` /
    `isOrderOne_not_forall_preserves_lightConeQuad` prove the sharp general non-preservation
    theorem: for every Runge–Kutta tableau with $\sum_i b_i \ne 0$ (in particular every order-1
    method) and every step size $h \ne 0$, there exists a globally Lipschitz linear polynomial ODE
    admitting `lightConeQuad` as an irreducible quadratic Darboux polynomial with nonzero cofactor
    whose zero level set is not preserved.

### 2. Theorem 4 (``, lines 770–796 of `AffineDPs.tex`)

- **Compiled statement**: Theorem 4 claims that if an $n$-dimensional ODE can be expressed as
  $\dot{\bx} = A\bx + \sum_{i=1}^k b_i(\bx)\bv_i$ where $V = [\bv_1, \dots, \bv_k] \in \R^{n \times k}$
  has rank $n - m$ ($m < n$), then choosing $Q \in \R^{m \times n}$ with $\bv_i \in \ker(Q)$ produces
  a decoupled linear subsystem $\dot{\underline{\bp}} = L\underline{\bp}$ for
  $\underline{\bp} = Q\bx$ and a nonlinear subsystem $\dot{\by} = \bg(\underline{\bp}, \by)$.
- **Why it fails**: Because $\mathrm{rank}(Q) = m$ and $\mathrm{rank}(V) = n - m$ with
  $Q V = 0$ gives $\ker(Q) = \mathrm{range}(V)$, writing $Q A \bx = L Q \bx$ for all
  $\bx \in \R^n$ is equivalent to $Q A (\mathrm{range}(V)) = 0$, i.e., the subspace
  $\mathrm{range}(V)$ must be $A$-invariant ($A(\mathrm{range}(V)) \subseteq \mathrm{range}(V)$,
  equivalently $\ker(Q)$ is $A$-invariant). Whenever $A$ mixes $\mathrm{range}(V)$ into its
  complement, $\dot{\underline{\bp}} = Q A \bx$ still depends on $\by$ and cannot be written as
  $L \underline{\bp}$.
- **Counterexample & formal repair** ([Decoupling.lean](Papers/arxiv_2105_10929/Decoupling.lean)):
  - `genOdeCounterexample_not_decouplable` exhibits a concrete 2D ODE $\dot{\bx} = A\bx + b(\bx)\bv$
    with $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and $\bv = (0, 1)^T$
    ($\mathrm{rank}(V) = 1$, $m = 1$) for which no nonzero $Q \in \R^{1 \times 2}$ admits
    $L \in \R^{1 \times 1}$ satisfying $Q f(\bx) = L Q \bx$.
  - `decouple_ode_of_range_invariant` proves Theorem 4 cleanly under the sharp missing hypothesis
    that $\mathrm{range}(V)$ is $A$-invariant (witnessed unconditionally by
    `decouple_ode_of_range_invariant_nonvacuous`), and `algorithm1_decouple_step` /
    `algorithm1_requires_affine_constraint` / `algorithm1_decouple_step_nonvacuous` formalize
    Algorithm 1 (``) and the sharpness of its affine hypothesis.

### 3. Compiled Typographic Slips Accounted For in Lean Statements

- **Line 176 (`Theorem \ref{thm: lin RK cofactors}`)**: $\dsone \in \R^n$ should be $\dsone \in \R^s$
  (matching line 193 $\dsone_s$).
- **Line 271 (Example 3)**: inside the square root defining $a(\bx)$, $(x - y)^{1/2}$ is a
  typographic slip for $(x - y)$ (refuted at `x = ![4, 0], θ = 1, h = 1` by
  `example3_literal_a_counterexample`, since $(x - y)^{-1/2}((x - y)^{3/2} + 2 h \theta) =
  (x - y) + 2 h \theta (x - y)^{-1/2}$ matches the stage-2 denominator); formalized with the exact
  algebraic cofactor and its closed-form expression for all $\theta > 0$ in
  `example3_nonPoly2D_rational_integral`.
- **Line 416 (Example 5)**: $\tilde{H} = \tilde{c}_1^k p_1(x)$ omits the minus sign on the exponent
  (refuted at `a₁ = a₂ = a₃ = 0, b = 1, h = 1, k = 1, x = ![1, 0, 0]` by
  `example5_literal_positive_exponent_counterexample`, vs. line 391 $\tilde{c}^{-k} p(\bx)$);
  formalized accurately in `example5_lv3D_constant_cofactor` with $(1 + b h)^{-k}$.
- **Line 573 (Example 7)**: $R'(h\sigma)$ in the $(1,2)$ entry of $R(h L)$ is missing the scaling
  factor $h$; formalized with the exact matrix entry $4 h / (h\sigma - 2)^2 = h R'(h\sigma)$ and
  its identity with `matrixStabilityFunction (thetaPadeTableau (-1/2)) (h • L)` in
  `example7_jordan3D_kahan`.
- **Lines 653–656 (Corollary 6 proof)**: the proof factors a linear ODE with quadratic first
  integral $\frac{1}{2} \bx^T S \bx$ as $\dot{\bx} = A S \bx$ ($A^T = -A$), which holds whenever
  $S$ is invertible (`linear_eq_skew_mul_of_isUnit_det`);
  `linear_quadForm_preserved_of_isFirstIntegral` proves Corollary 6 directly from
  `Mᵀ * S + S * M = 0` and `Mᵀ *ᵥ q = 0` without requiring invertibility of $S$.
- **Lines 964–967 (Example 10)**: the transformed $\dot{y}_1$ and $\dot{y}_2$ expressions substitute
  incorrect linear combinations for $x_1, x_2, x_3$ and mix indices $y_4, y_5$ (refuted at
  `p = ![0, 0, 0], y = ![1, 0]` by `example10_literal_decoupled_counterexample`); the exact
  coordinate-transformed equations under `invCoord` are verified in
  `example10_algorithm1_decoupling`.

## Source & Attribution

- **Title**: *On the preservation of second integrals by Runge-Kutta methods*
- **Author / Creator**: Benjamin K Tapley (Department of Mathematical Sciences, The Norwegian
  University of Science and Technology, Trondheim, Norway)
- **Source**: <https://arxiv.org/abs/2105.10929> (`arXiv:2105.10929v1`)
- **Copyright Notice**: Copyright © 2021 Benjamin K Tapley
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5,
  Disclaimer of Warranties and Limitation of Liability).
- **Modification Notice**: This directory and [Papers/arxiv_2105_10929.lean](Papers/arxiv_2105_10929/)
  contain an AI-generated Lean 4 translation and formalization adapted from the original `LaTeX`
  preprint, including minor mathematical repairs documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: Neither the original author nor his institution endorses this Lean 4
  formalization or any modified claims herein.
