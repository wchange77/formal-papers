# Quantitative Lipschitz Stability of Second-Order Parametric Ordinary Differential Equations

Lean 4 formalization of Z. Mazgouri and A. El Ayoubi, *On the stability of second order parametric ordinary differential equations and applications* (`arXiv:2401.11593`, 2024).

## Formalization Notes

All citations below refer to the compiled source `ME-Stability_of_ODE.tex` (`arXiv:2401.11593`, 2024).

### 1. Exponential Rate and Time-Integration Factor in Theorem 3.1 (Eq. (3.1))

- **Source location**: `ME-Stability_of_ODE.tex`, Section 3, Theorem 3.1 (Eq. (3.1), lines 295–298) and proof (lines 323, 331–349).
- **Note**:
  1. In line 323 (Eq. (3.3)), the Lipschitz constant `L` is omitted from the diagonal energy term `2 L φ_λ(t)` (printed as `2 φ_λ(t)`), leading to the exponential rate `2 + L T` instead of `M = L (2 + T) = 2 L + L T` in lines 331–349 and Eq. (3.1).
  2. When integrating `(2 / M) (exp(M s / 2) - 1)` from `0` to `t` (lines 346–348), factoring out `2 / M` yields `(2 / M) ((2 / M) (exp(M t / 2) - 1) - t)`, whereas Eq. (3.1) prints `(2 / (2 + L T))² (exp((2 + L T) t / 2) - 1 - t)` (omitting the factor `M / 2` multiplying `t`).
  The same constants are inherited in Theorem 4.1 (Eq. (4.1), lines 391–394) and Theorem 4.2 (Eq. (4.6), lines 493–496).
- **Counterexample**: Formalized in `Papers.arxiv_2401_11593.counterexample_main_th_unrepaired` (`Papers/arxiv_2401_11593/ExamplesAndErrata.lean`). Taking the scalar linear ODE `ẍ_λ(t) = 10 ẋ_λ(t)` on `[0, 1]` with `L = 10`, `T = 1`, `x₀ = x₀_λ = 0`, `ẋ₀ = 0`, `ẋ₀_λ = 1`, and `λ = λ̄ = 0` gives exact solutions `x(t) = 0` and `x_λ(t) = (1 / 10) (exp(10 t) - 1)`. At `t = 1`, `‖x_λ(1) - x(1)‖ = (1 / 10) (exp 10 - 1) > (1 / 6) (exp 6 - 1)`, strictly violating the un-repaired right-hand side of Eq. (3.1).
- **Formalized statement**: Proved in `Papers.arxiv_2401_11593.velocity_parametric_lipschitz_stability` and `Papers.arxiv_2401_11593.secondOrder_parametric_lipschitz_stability` (`Papers/arxiv_2401_11593/MainStability.lean`) with `M = L (2 + T)` and time factor `(2 / M) ((2 / M) (exp(M t / 2) - 1) - t)`.

### 2. Sign Slip in the Parameter Coefficient `c₃` of Theorem 4.3 (Eq. (4.7))

- **Source location**: `ME-Stability_of_ODE.tex`, Section 4.3, Theorem 4.3 (Eq. (4.7), line 587).
- **Note**: In line 587, the coefficient `c₃` multiplying `‖λ - λ̄‖` is printed as
  `c₃ = β + 4 ‖C‖ L' (1 - L') / (2 + L T)² * exp((2 + L T) T / 2)`,
  where `L' = r + ‖x₀‖ + β`. Whenever `L' > 1`, the factor `1 - L'` is negative, making `c₃ < β` (and negative for moderate `T`). Combining the bounds on `‖x - x_λ‖_∞` and `‖ẋ - ẋ_λ‖_∞` (lines 607 and 611) instead yields the positive factor `(2 L' / M) (1 + 2 / M) (exp(M T / 2) - 1)`.
- **Counterexample**: Formalized in `Papers.arxiv_2401_11593.counterexample_appcont_unrepaired` (`Papers/arxiv_2401_11593/ExamplesAndErrata.lean`). On `EuclideanSpace ℝ (Fin 2)` with `T = 1`, `γ = 0`, `r = 1`, `α = 1`, `β = 1`, `A_λ = 0`, `B_λ = 0`, `C = I₂`, `D_λ = λ I₂`, `u(t) = (1, 0)ᵀ`, `x₀ = x₀_λ = (1, 0)ᵀ`, `ẋ₀ = ẋ₀_λ = 0`, `λ̄ = 0`, and `λ = 1 / 4`, we have `L = 1` and `L' = 3 > 1`. The printed formula gives `c₃ = 1 - (8 / 3) exp(3 / 2) < 0`, so `c₁ ‖x₀_λ - x₀‖ + c₂ ‖ẋ₀_λ - ẋ₀‖ + c₃ ‖λ - λ̄‖ < 0 < 1 / 4 = ‖z(0) - z_λ(0)‖`.
- **Formalized statement**: Proved in `Papers.arxiv_2401_11593.linearControl_observability_lipschitz_stability` (`Papers/arxiv_2401_11593/Applications.lean`).

### 3. Uniqueness Hypotheses in Theorem 2.1 and Corollary 2.1 (and Minor Conventions)

- **Source location**: `ME-Stability_of_ODE.tex`, Section 2, Theorem 2.1 (lines 177–180) and Corollary 2.1 (lines 199–211); Section 1 (line 97) and Section 4.3, Eq. `(LCS_λ)` (line 554).
- **Formalization note**:
  1. In Theorem 2.1 (lines 177–180), the $L^1$-Carathéodory conditions `(i)–(iii)` alone (without the spatial Lipschitz bound of Theorem 2.2) are stated as yielding a unique solution on `[0, d]`; without a spatial Lipschitz or Osgood modulus condition, $L^1$-Carathéodory hypotheses guarantee existence rather than uniqueness. Corollary 2.1 (lines 199–211) shares the same missing-Lipschitz uniqueness gap (and also omits a velocity bound for the lifted first-order system). In `Papers/arxiv_2401_11593/Preliminaries.lean`, `IsL1CaratheodoryOn` (Theorem 2.1) and `uniqueness_firstOrderCauchy_of_l1_lipschitz` (Theorem 2.2) are separated cleanly, and both Theorem 2.1 (`existsUnique_firstOrderCauchy_of_caratheodoryLipschitz`) and Corollary 2.1 (`existsUnique_secondOrderCauchy_of_caratheodoryLipschitz`, via the state-space equivalence `isSecondOrderSol_iff_firstOrderSol` on `WithLp 2 (E × E)`) are formalized globally on `[0, T]` under `ODE.IsCaratheodoryLipschitzOn` rather than locally on a ball `B(x₀, r)` and subinterval `[0, d]`.
  2. In Section 4.3, Eq. `(LCS_λ)` prints `A_λ x(t)` instead of `A_λ x_λ(t)` on the right-hand side of the perturbed state equation; `linearControl_observability_lipschitz_stability` uses the intended perturbed state `A_λ x_λ(t)` (consistent with `f_λ` immediately below Eq. `(LCS_λ)`).
  3. Although Section 1 informally mentions the supremum norm on `ℝⁿ`, the energy proof of Theorem 3.1 differentiates `φ_λ(t) = ‖ẋ_λ(t) - ẋ(t)‖²` using the Euclidean inner product `⟨·, ·⟩`; accordingly, the stability results are formalized in a real Hilbert space `H` (and `EuclideanSpace ℝ (Fin n)`) equipped with its inner-product norm.

## Source & Attribution

- **Title**: *On the stability of second order parametric ordinary differential equations and applications*
- **Author(s)**: Z. Mazgouri, A. El Ayoubi
- **Copyright**: Copyright © 2024 Z. Mazgouri, A. El Ayoubi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11593 (`arXiv:2401.11593`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, corollaries, and benchmark witnesses are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms:

- **Section 2 (Preliminaries)**: $L^1$-Carathéodory conditions (Theorem 2.1), first-order Carathéodory–Lipschitz existence and uniqueness (Theorem 2.2), first-order state-space augmentation `(x, v)` on `WithLp 2 (E × E)` and second-order Cauchy problem well-posedness (Corollary 2.1), Perov's nonlinear integral inequality (Theorem 2.3, Mitrinović–Pečarić–Fink 1991, Theorem 1, p. 360), and the energy-dissipation integral inequality (Lemma 2.1).
- **Section 3 (Main Stability Result)**: Velocity Lipschitz stability (Eq. (3.4)) and trajectory Lipschitz stability (Theorem 3.1, Eq. (3.1)) on real Hilbert spaces and `EuclideanSpace ℝ (Fin n)`. Two algebraic constant slips in Eq. (3.1) (`2 + L T` vs. `M = L (2 + T)`, and the time-integration factor `(2 / M) ((2 / M) (exp(M t / 2) - 1) - t)`) are repaired and accompanied by a compiling Lean counterexample in `## Formalization Notes`.
- **Section 4 (Applications)**:
  - *Section 4.1*: Existence, uniqueness, and quantitative Lipschitz stability (Theorem 4.1, Eq. (4.1), and Remark 4.1(2)) for damped second-order dynamical systems governed by cocoercive operators (`IsCocoercive`).
  - *Section 4.2*: Green's function integral equivalence (Eqs. (4.2)–(4.4)), existence, uniqueness, and Lipschitz stability (Theorem 4.2, Eq. (4.6)) for RLC parallel circuit currents, and the series RLC reduction (Remark 4.2).
  - *Section 4.3*: Observability Lipschitz stability (Theorem 4.3, Eq. (4.7)) for second-order parametric linear control systems, repairing the sign slip `(1 - L')` in the coefficient `c₃` (see `## Formalization Notes`).
- **Section 5 (Numerical Experiment Benchmark)**: Formalization of the $2 \times 2$ linear control matrices `A`, `C`, `A_λ`, `B_λ`, `D_λ` and parameter-Lipschitz estimates, together with an intended-domain joint non-vacuity witness and compiling counterexamples for the two algebraic slips in `ME-Stability_of_ODE.tex`.

## Module Overview

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2401_11593.lean` | Re-exports all four modules below |
| Section 2 (Theorems 2.1–2.3, Corollary 2.1, Lemma 2.1) | `Papers/arxiv_2401_11593/Preliminaries.lean` | `IsL1CaratheodoryOn`, `IsFirstOrderSol`, `uniqueness_firstOrderCauchy_of_l1_lipschitz`, `existsUnique_firstOrderCauchy_of_caratheodoryLipschitz`, `IsSecondOrderSol`, `firstOrderLift`, `isSecondOrderSol_iff_firstOrderSol`, `existsUnique_secondOrderCauchy_of_caratheodoryLipschitz`, `perov_inequality`, `integral_norm_mul_norm_deriv_le` |
| Section 3 (Theorem 3.1, Eqs. (3.1), (3.4)) | `Papers/arxiv_2401_11593/MainStability.lean` | `IsParametricSecondOrderRegular`, `velocity_parametric_lipschitz_stability`, `secondOrder_parametric_lipschitz_stability`, `secondOrder_parametric_lipschitz_stability_euclidean` |
| Sections 4.1–4.3 (Theorems 4.1–4.3, Remarks 4.1–4.2) | `Papers/arxiv_2401_11593/Applications.lean` | `IsCocoerciveSecondOrderSol`, `existsUnique_cocoerciveSecondOrderSol`, `cocoerciveSecondOrder_lipschitz_stability`, `cocoerciveSecondOrder_lipschitz_stability_fixed_initial`, `rlcGreen`, `rlcODE_iff_integralEq`, `rlcCircuit_lipschitz_stability`, `seriesRLC_reduction`, `linearControl_observability_lipschitz_stability` |
| Section 5 & Formalization Notes Witnesses | `Papers/arxiv_2401_11593/ExamplesAndErrata.lean` | `section5MatrixA`, `section5MatrixC`, `section5MatrixAParam`, `section5MatrixBDParam`, `section5_parametric_matrices_lipschitz`, `intendedDomain_joint_nonvacuity_witness`, `counterexample_main_th_unrepaired`, `counterexample_appcont_unrepaired` |
