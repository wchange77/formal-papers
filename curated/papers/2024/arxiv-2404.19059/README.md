# Convergence and Stability of Randomized Implicit Two-Stage Runge–Kutta Schemes (`arXiv:2404.19059v1`)

Lean 4 (`v4.36.0`, module system) formalization of Tomasz Bochacik and Paweł Przybyłowicz,
*"Convergence and stability of randomized implicit two-stage Runge-Kutta schemes"*
(`arXiv:2404.19059v1`, published in *BIT Numerical Mathematics* 65, 7 (2025), DOI
`10.1007/s10543-024-01050-9`).

## Source & Attribution

- **Title**: *Convergence and stability of randomized implicit two-stage Runge-Kutta schemes*
- **Author(s)**: Tomasz Bochacik, Paweł Przybyłowicz
- **Copyright**: Copyright © 2024 Tomasz Bochacik, Paweł Przybyłowicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.19059 (`arXiv:2404.19059v1`); DOI: https://doi.org/10.1007/s10543-024-01050-9; Bit Numer Math 65, 7 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live strictly in `Papers.arxiv_2404_19059`.
- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms. In particular, both cited error-analysis tools—Lemma 2(ii)/(43) of Bochacik–Przybyłowicz (2022) and Theorem 3.1 of Kruse–Wu (2017)—as well as the mean-square boundedness/formula/interval results and the strong-law stability arguments of Higham (2000) and Bochacik–Goćwin–Morkisz–Przybyłowicz (2021) are proved directly from Mathlib, TauCeti, and `PaperLib` foundations.
- **Full `L * h < 1` Regime**: Both `theorem_error_1` and `theorem_error_2` are proved uniformly across the entire contractivity regime `L * h < 1` via the step-size-independent bound `implicitContractionFactor` (the preprint text passes through `h * L ≤ 1 / 2` in an intermediate step).
- **Non-Theorem Sections (4 & 5)**: Section 4's stiff test IVP `(T)` (`eq:num-test`) and its closed-form exact solution are formalized in `AsymptoticStability.lean` and `StiffTest.lean`; the accompanying trajectory plots (`fig:stability-semiimpl`, `fig:stability-impl` in `main.tex`) are empirical numerical experiments, and Section 5 (`sec:conclusions`) consists of summary remarks and future research directions (`L^p` stability regions for `p ∈ [1, ∞)` and higher-order randomized schemes).

## Module Architecture

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2404_19059.lean` | Public entrypoint exporting all modules of the paper |
| `Papers/arxiv_2404_19059/Defs.lean` | Completed filtration, mesh points, IVP class `F^ϱ`, `(S1)`/`(S2)`/`(det S1)`/`(det S2)`/`(det RK2)`/`(rand expl RK2)` predicates, and Dahlquist stability regions |
| `Papers/arxiv_2404_19059/SchemeExistence.lean` | Existence, `ℱ_j`-adaptedness, and a.e.-uniqueness for `(S1)` and `(S2)` (Lemmas 1–2) and deterministic `(det S1)`/`(det S2)` |
| `Papers/arxiv_2404_19059/ODEBounds.lean` | Global IVP existence/uniqueness, Grönwall bounds, solution Lipschitz regularity, derivative `ϱ`-Hölder regularity (`norm_f_odeSolution_sub_le`), and deterministic quadrature defect bounds |
| `Papers/arxiv_2404_19059/QuadratureMartingale.lean` | Martingale decomposition of `quadratureErrorSum` and proof of Kruse–Wu maximal `L^p` quadrature bound (`eLpNorm_sup_quadratureErrorSum_le`) |
| `Papers/arxiv_2404_19059/MeanSquareStability.lean` | Dahlquist closed form (`eq:test_V1`), `ℛ_{ref} = ℂ_-`, single-step `ℛ_{MS}` equivalence, conjugation symmetry, `ℛ_{MS} ⊆ ℂ_-`, boundedness, explicit integral formulas, and openness of `ℛ_{MS}` |
| `Papers/arxiv_2404_19059/AsymptoticStability.lean` | Real stability interval `ℐ_{MS} = (-x₀, 0)` with `4.03 < x₀ < 4.04`, equivalence `ℛ_{AS} = ℛ_{SP} = {E[log |...|] < 0} = ℂ_-`, A-stability comparison (`rem:A-stab`), and scalar stiff IVP `(T)` |
| `Papers/arxiv_2404_19059/ErrorBounds.lean` | Explicit constants and maximal `L^p` convergence Theorems 1 and 2 (`theorem_error_1`, `theorem_error_2`) for `(S1)` and `(S2)` |
| `Papers/arxiv_2404_19059/StiffTest.lean` | Vector stiff test IVP `(T)` in `F^1(0, 50, 1, 50, 50)` (`inClassF_stiffTest`, `isODESolution_stiffTest`) and joint non-vacuity witness (`exists_nonvacuous_s1_s2_setup`) |

## Source Correspondence (`main.tex`, `arXiv:2404.19059v1`)

| Source item / label | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| Sec 1 (`sec:prel`) | IVP on `[a, b]`, uniform grid `t_j`, `θ_j`, completed filtration `(ℱ_j)` | `IsODESolution`, `gridStep`, `gridPoint`, `randGridPoint`, `IsUniformIID`, `completedGenFiltration`, `indep_completedGenFiltration_succ` |
| `eq:detRK2`, `eq:explRK2` | Deterministic midpoint and explicit randomized RK2 schemes | `detRK2Iterate`, `explRK2Iterate` |
| `eq:S1`, `eq:S2` | Semi-implicit `(S1)` and implicit `(S2)` randomized RK2 schemes | `IsS1Sol`, `IsS2Sol` |
| `eq:detS1`, `eq:detS2` | Deterministic implicit counterparts `(det S1)` and `(det S2)` | `IsDetS1Sol`, `IsDetS2Sol`, `existsUnique_isDetS1Sol`, `existsUnique_isDetS2Sol` |
| Sec 2.1 (`itm:A0`–`itm:A4`) | Hölder–Lipschitz IVP class `F^ϱ(a, b, d, K, L)` | `InClassF`, `existsUnique_isODESolution`, `norm_f_odeSolution_sub_le` |
| `lm:s1` | Lemma 1: existence, a.e.-uniqueness, and `ℱ_j`-measurability of `(S1)` | `s1Step_ae_unique`, `exists_s1Step`, `existsUnique_isS1Sol`, `isS1Sol_measurable` |
| `lm:s2`, `eq:lm-s2` | Lemma 2: existence, a.e.-uniqueness, and `ℱ_j`-measurability of `(S2)` | `s2Step_ae_unique`, `exists_s2Step`, `existsUnique_isS2Sol`, `isS2Sol_measurable` |
| `eq:semi:bound_S1` | Maximal `L^p` bound on randomized quadrature error `S_1^k` (Kruse–Wu Thm 3.1) | `quadratureErrorSum`, `quadratureBoundConst`, `eLpNorm_sup_quadratureErrorSum_le` |
| `theorem-error-1`, `eq:theorem-error-1` | Theorem 1: `O(h^(ϱ + 1/2))` maximal `L^p` error bound for `(S1)` | `eLpNorm_sup_sub_s1_le`, `theorem_error_1` |
| `theorem-error-2`, `eq:theorem-error-2` | Theorem 2: `O(h^(ϱ + 1/2))` maximal `L^p` error bound for `(S2)` | `eLpNorm_sup_sub_s2_le`, `theorem_error_2` |
| `TEST_PROBLEM`, `eq:test_V1` | Dahlquist test IVP `(D)`, `z(t) → 0 ↔ Re(λ) < 0`, closed form for `(S1)`/`(S2)` | `dahlquistExact`, `tendsto_dahlquistExact_zero_iff`, `dahlquistIterate`, `isDahlquistS1Sol_ae_eq_dahlquistIterate`, `isDahlquistS2Sol_ae_eq_dahlquistIterate` |
| `eq:regMS`, `eq:regAS`, `eq:regSP`, `eq:ref1` | Stability regions `ℛ_{MS}`, `ℛ_{AS}`, `ℛ_{SP}`, and `ℛ_{ref} = ℂ_-` | `regionMS`, `regionAS`, `regionSP`, `regionRef`, `regionRef_eq_norm_lt`, `regionRef_eq_leftHalfPlane` |
| `eq:regMS2` | Single-step `L²` characterization `E\lvert 1 + z/(1 - z τ₁)\rvert² < 1` | `eLpNorm_dahlquistIterate_sq`, `mem_regionMS_iff_msFactorIntegral_lt_one`, `mem_regionMS_iff_msFactorReal_lt_one` |
| `f:MS:conjugate` | Fact 1: conjugation symmetry of `ℛ_{MS}` | `regionMS_conj` |
| `f:MS:C-`, `fig:MS:C-` | Fact 2: inclusion `ℛ_{MS} ⊆ ℂ_-` | `regionMS_subset_leftHalfPlane` |
| `f:MS:bounded`, Remark 1 | Fact 3 & Remark 1: boundedness of `ℛ_{MS}` and failure of mean-square A-stability | `isBounded_regionMS`, `not_leftHalfPlane_subset_regionMS` |
| `f:MS:interval`, `eq:MS:interval` | Fact 4: `ℐ_{MS} = (-x₀, 0)` with `4.03 < x₀ < 4.04` | `msIntervalFn`, `strictAntiOn_msIntervalFn`, `strictMonoOn_msIntervalFn`, `exists_regionMSInterval_eq_Ioo` |
| `f:MS:formula` | Fact 5: explicit integral formula for `E\lvert 1 + z/(1 - z τ₁)\rvert²` | `msFactor_real_formula`, `msFactor_complex_formula` |
| `f:MS:open` | Fact 6: `ℛ_{MS}` is open in `ℂ` | `continuousOn_leftHalfPlane_msFactorReal`, `isOpen_regionMS` |
| `f:AS=SP`, `eq:as-sp-1`, `rem:A-stab` | Fact 7 & Remark 2: `ℛ_{AS} = ℛ_{SP} = {E[log\lvert...\rvert] < 0} = ℂ_-`; asymptotic & in-probability A-stability | `integrable_log_sq_dahlquistFactor`, `regionAS_eq_regionSP`, `regionSP_eq_leftHalfPlane`, `regionAS_eq_leftHalfPlane`, `regionAS_eq_log_lt_zero`, `a_stable_AS_and_SP_not_MS` |
| `eq:num-test` (Sec 4) | Stiff test IVP `(T)`, closed-form solution, and joint non-vacuity witness | `stiffTestRHS`, `stiffTestExact`, `hasDerivAt_stiffTestExact`, `inClassF_stiffTest`, `isODESolution_stiffTest`, `exists_nonvacuous_s1_s2_setup` |
