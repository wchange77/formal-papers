# Efficient Error Certification for Physics-Informed Neural Networks (`arXiv:2305.10157v2`)

Lean 4 (`v4.36.0`, `module` system) formalization of *Efficient Error Certification for Physics-Informed Neural Networks* by Francisco Eiras, Adel Bibi, Rudy Bunel, Krishnamurthy Dj Dvijotham, Philip H.S. Torr, and M. Pawan Kumar (`arXiv:2305.10157v2`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Efficient Error Certification for Physics-Informed Neural Networks*
- **Author(s)**: Francisco Eiras, Adel Bibi, Rudy Bunel, Krishnamurthy Dj Dvijotham, Philip H.S. Torr, M. Pawan Kumar
- **Copyright**: Copyright © 2023 Francisco Eiras, Adel Bibi, Rudy Bunel, Krishnamurthy Dj Dvijotham, Philip H.S. Torr, M. Pawan Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.10157 (`arXiv:2305.10157v2`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, assumptions, lemmas, theorems, algorithms, PDE residual formulations, and activation/initial-condition relaxation tables in `main.tex` (Sections 3–5 and the proof and relaxation appendices), together with end-to-end `tanh` `∂`-CROWN certification for Burgers' equation and a non-degenerate `2 → 2 → 1` Burgers PINN witness, with zero `sorry`. All localized discrepancies in the source preprint are repaired in the main modules and independently verified via genuine-carrier counterexamples in [`Errata.lean`](Papers/arxiv_2305_10157/Errata.lean) and [`InitialRelaxations.lean`](Papers/arxiv_2305_10157/InitialRelaxations.lean) (detailed under `## Formalization Notes`). In Section 4.3 Algorithm 1 (`GreedyBranching.lean`, re-exported in `ResidualAndBranching.lean`), `greedyInputBranching` pops the subdomain maximizing the empirical gap `e.gap` (`\mathcal{B}_\Delta`); in Section 5.1 Diffusion–Sorption (`ResidualAndBranching.lean`), the retardation-factor and residual bounds take the explicit positivity condition `0 < uL` (`u^{n_f - 1}` with `n_f = 0.874`, where Section 5.1 prints `u(t, 0) = 0` while Table 1 certifies `|u_\theta(t, 0) - 1|^2`). Empirical runtime measurements, plots, and numerical benchmark tables (Sections 5.1–5.4 and Appendices A–C) are non-theorem experimental reports and are not part of the deductive formalization.

## Formalization Notes

The following localized typographical and algebraic discrepancies in the compiled source (`main.tex`, `arXiv:2305.10157v2`) were identified during formalization; each is repaired in the main development and accompanied by a genuine-carrier counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Proof of Theorem 1 (Appendix D.3, lower bias `β^{(k)}_{4, j, n}`)**:
   - The printed formula for `\beta^{(k)}_{4, j, n}` in the first-derivative McCormick bound derivation contains `+ \alpha^{(k)}_{2, j, n}` instead of `+ \beta^{(k)}_{2, j, n}`.
   - Counterexample: `Papers.arxiv_2305_10157.erratum_appB3_eq8_beta4_counterexample` constructs a 3-layer `Real.tanh` `ANN` (`1 → 1 → 1 → 1`, layer `k = 1`, `x = ![1]`, `η = 0`, `ζ = 0`) where the literal `\alpha^{(k)}_{2, j, n}` expression strictly exceeds `layerJacobian * firstDerivPost`.
   - Repair: `Papers.arxiv_2305_10157.firstDerivBeta4` (`FirstDerivBounds.lean`) uses `+ firstDerivBeta2`, verified in `firstDerivLayerStepAt_sound` and `firstDerivBound_sound`. (Minor index slips in the Theorem 1 proof—writing `y^{(k-1)}` for `y^{(k)}`, swapping `L`/`U` labels in prose, writing sum upper limit `d_{L-1}`, and starting the hidden-layer recurrence at `k = L` instead of `k = L - 1`—are likewise resolved in `FirstDerivBounds.lean`.)

2. **Proof of Theorem 1 (Appendix D.3, distributed averaging denominator)**:
   - The two-layer coordinatewise expansion divides the distributed `(k-1)`-th layer bias/input terms by `1 / d_{L-2}` (`1 / dCur`), whereas the general back-substitution recurrences divide by the preceding layer dimension `1 / d_{k-2}` (`1 / dPrev`).
   - Counterexample: `Papers.arxiv_2305_10157.erratum_appB3_avg_denominator_counterexample` exhibits `cb : HybridCoordBound 1 2 1` and `s : HybridLayerStep 3 2 1` (`dPrev = 3`, `dCur = 2`) where dividing by `1 / (2 : ℝ)` disagrees with `(cb.toLinearBound.stepBackward s).biasL 0` by a factor of `3 / 2`.
   - Repair: `HybridCoordBound.stepBackwardAvg` (`HybridBackprop.lean`) divides by `1 / (dPrev : ℝ)`, and `HybridCoordBound.toLinearBound_stepBackwardAvg` proves exact equality with `cb.toLinearBound.stepBackward s` for `0 < dPrev`.

3. **Proof of Theorem 2 (Appendix D, `\nu^{(k), U}_{1, j, n}`)**:
   - The printed formula for `\nu^{(k), U}_{1, j, n}` writes `\rho^{(k)}_j \theta^{(k), L}_j + (1 - \rho^{(k)}_j) \iota^{(k), U}_j` (with a spurious `, n` subscript) instead of `\rho^{(k)}_j \theta^{(k), L}_j + (1 - \rho^{(k)}_j) \theta^{(k), U}_j`.
   - Counterexample: `Papers.arxiv_2305_10157.erratum_appB4_nuU1_counterexample` constructs a 2-layer `Real.tanh` `ANN` (`1 → 1 → 1`, `W^{(1)} = [[5]]`, `x = ![-1/5]`, `ρ = 0`) where the literal `\iota^{(k), U}_j` formula strictly underestimates `layerMixedDeriv`.
   - Repair: `Papers.arxiv_2305_10157.secondDerivNuU1` (`SecondDerivBounds.lean`) uses `mcUpperB θL θU ιL ιU (1 - ρ) = ρ * θL + (1 - ρ) * θU`, verified in `layerMixedDerivBound_sound` and `secondDerivBound_sound`.

4. **Theorem 2 statement and proof (Appendix D, `\psi^{(1), U/L}_{0, j, i}` term)**:
   - The formal statement and derivation of Theorem 2 write `\partial_{x_i^2} u^{U/L}_{\theta, j} = \psi^{(1), U/L}_{0, j, i} + \sum_{r=1}^{d_0} (\psi^{(1), U/L}_{1, j, r} x + \psi^{(1), U/L}_{2, j, r})` (and analogously `\rho^{(1), U/L}_{0, j, i}`), carrying over the `\partial_{x_i} z^{(0)} = e_i` term from Theorem 1. By Lemma 2, `\partial_{x_i^2} z^{(0)} = 0`, so the `0`-th input-derivative term vanishes identically.
   - Counterexample: `Papers.arxiv_2305_10157.erratum_appB4_thm2_psi0_counterexample` constructs a 2-layer `Real.tanh` `ANN` (`1 → 1 → 1`, identity weights, zero biases, `B = [-1/10, 1/10]`, `x = ![0]`) where retaining `cb.coeffU_L 0 0` yields a lower bound strictly greater than `partialDeriv2 0 (Φ.realize Real.tanh) ![0] 0 = 0`, while the repaired `secondDerivBound_sound` holds.
   - Repair: `secondDerivBound` (`SecondDerivBounds.lean`) evaluates `toAffineVecBound 0` (`u₀ = 0`), proved in `secondDerivBound_sound` and `secondDerivBound_eq_coordSum`. (Minor notation slips in the Theorem 2 derivation—swapped `L`/`U` prose labels, `W^{(k)}_{j, n}`, omitted `, n`, `k = L` / index `n`, and overloaded `\psi^{(k-1), U/L}`—are likewise resolved in `SecondDerivBounds.lean`.)

5. **Tanh Derivative Relaxations Appendix (convex combinations, `y_{\min}` sign, and endpoint secant fallback)**:
   - For two factored linear bounds `s₁ (y + β₁)` and `s₂ (y + β₂)`, the `σ'` relaxation table cell `(R₁, R₃)` and the `σ''` relaxation table cells `(R₁, R₃)`, `(R₂, R₄)`, `(R₁, R₄)` interpolate the shift as `s₁₂ (y + α β₁ + (1 - α) β₂)` rather than taking the affine convex combination `α s₁ (y + β₁) + (1 - α) s₂ (y + β₂)`. Counterexamples: `Papers.arxiv_2305_10157.erratum_appC_factored_convexComb_defect` proves the exact discrepancy `α (1 - α) (s₁ - s₂) (β₁ - β₂)`, and `Papers.arxiv_2305_10157.erratum_appC_table2_r1r3_counterexample` shows that on `[-2, 2]` with `α = 1/2` the literal formula evaluates to `0 < 1 = deriv Real.tanh 0`.
   - The prose defines `y_{\min} = \argmin_{y \le 0} \sigma''(y)`, whereas `\sigma''(y) \ge 0` on `y \le 0` and its global minimum occurs at `y_{\min} = \mathrm{artanh}(1/\sqrt{3}) > 0`. Counterexample: `Papers.arxiv_2305_10157.erratum_appC_ymin_sign_counterexample`.
   - In crossing cells such as `(R₁, R₂)` for `σ'`, `\tau_{y_1, u_b}(\sigma', l_b, d_1) = 0` can fail to have a root `d_1 \in [y_1, u_b]`, requiring the endpoint secant fallback. Counterexample: `Papers.arxiv_2305_10157.erratum_appC_table2_r1r2_no_tangent_root` proves no root exists on `[-10, -1/2]` while `tanhDerivRelaxation` holds via the secant fallback.
   - Repair: `ActivationRelaxations.lean` combines component lines with `AffineFun.convexComb`, uses the exact inflection/extrema points, includes endpoint secant fallbacks, and repairs minor table cell notation slips (`\sigma`/`\sigma'` for `\sigma'`/`\sigma''`, `y_1` for `y_2 = 0`) across all 6 cases of `tanhDerivRelaxation` and all 10 cases of `tanhSecondDerivRelaxation`.

6. **Initial-Condition Relaxations Appendix (Burgers `-sin(πx)` convexity and Schrödinger `2 sech(x)` derivative sign)**:
   - The Burgers initial-condition appendix states that `f(x) = -sin(πx)` is convex on `[-1, 0]` and concave on `[0, 1]` (the accompanying figure plots `+sin(πx)` under the `-sin(πx)` legend). Counterexamples: `Papers.arxiv_2305_10157.not_convexOn_burgersInitFun_Icc_neg`, `Papers.arxiv_2305_10157.not_concaveOn_burgersInitFun_Icc_pos`, and `Papers.arxiv_2305_10157.burgersInitFun_gt_secantLine_neg_half` (`InitialRelaxations.lean`).
   - The Schrödinger initial-condition appendix prints `f'(x) = 2 sech(x) tanh(x)`, omitting the minus sign in `(2 sech x)' = -2 sech(x) tanh(x)`, and writes `x_1 = \max f'(x)`, `x_2 = \min f'(x)` instead of `\argmax` / `\argmin`. Counterexample: `Papers.arxiv_2305_10157.erratum_appD2_sech_deriv_sign_counterexample` (`Errata.lean`).
   - Repair: `InitialRelaxations.lean` proves `concaveOn_burgersInitFun_Icc_neg`, `convexOn_burgersInitFun_Icc_pos`, all 3 cases of `burgersInitRelaxation`, `hasDerivAt_schrodingerInitFun`, the true inflection points `±arsinh 1`, and all 6 cases of `schrodingerInitRelaxation`.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2305_10157` and are re-exported by [`Papers/arxiv_2305_10157.lean`](Papers/arxiv_2305_10157/):

| Module | Contents |
| --- | --- |
| [`Defs.lean`](Papers/arxiv_2305_10157/Defs.lean) | Coordinate partial derivatives (`partialDeriv`, `partialDeriv2`, `TauCeti.coordinateDeriv` bridge), space-time PINN problems (`PINNProblem`, `pdeResidual`, `burgersResidual`), **Definition 1** (`IsGloballyCorrectPINN`, `sSup` equivalence, `NeuralNetwork.physicsLoss` bound), and **Assumption 1** (`PreActivationBounds`, `PreActivationBounds.ofCrown`, `PreActivationBounds.ofCrownTanh`). |
| [`PartialDerivatives.lean`](Papers/arxiv_2305_10157/PartialDerivatives.lean) | **Lemma 1** (`firstDerivPost`, `firstDerivOut`, `layerJacobian`, `partialDeriv_realize_eq`) and **Lemma 2** (`secondDerivPost`, `secondDerivOut`, `layerMixedDeriv`, `partialDeriv2_realize_eq`), plus a non-vacuous `2 → 2 → 1` `Real.tanh` witness. |
| [`HybridBackprop.lean`](Papers/arxiv_2305_10157/HybridBackprop.lean) | General hybrid back-substitution engine (`HybridLayerStep`, `HybridLinearBound`, `hybridBackprop`, `hybridBackpropReadout`, `hybridBackprop_sound`), closed-form concretization (`boxMin`/`boxMax`), and distributed coordinate form (`HybridCoordBound`, `stepBackwardAvg`, `toLinearBound_stepBackwardAvg`). |
| [`FirstDerivBounds.lean`](Papers/arxiv_2305_10157/FirstDerivBounds.lean) | **Theorem 1** (`layerJacobianBound`, `firstDerivLayerStepAt`, `firstDerivBound`, `firstDerivBound_sound`, `partialDeriv_realize_bounds`) and **Lemma 3** (`firstDerivGlobalBox`, `firstDerivGlobalBox_sound`, closed-form `κ^L`/`κ^U` formulas, and `Real.tanh` witness). |
| [`SecondDerivBounds.lean`](Papers/arxiv_2305_10157/SecondDerivBounds.lean) | **Theorem 2** (`secondDerivWeightedFirstBound`, `secondDerivSigma2Bound`, `layerMixedDerivBound`, `secondDerivLayerStepAt`, `secondDerivBound`, `secondDerivBound_sound`, `secondDerivGlobalBox`, `secondDerivEndToEndBound`, `partialDeriv2_realize_bounds`). |
| [`SecondDerivWitness.lean`](Papers/arxiv_2305_10157/SecondDerivWitness.lean) | Concrete `2 → 2 → 1` `Real.tanh` non-vacuity and strict interior-gap witnesses for Theorem 2 (`exists_secondDerivEndToEnd_tanh_witness`, `exists_secondDeriv_crown_table23_witness`). |
| [`ActivationRelaxations.lean`](Papers/arxiv_2305_10157/ActivationRelaxations.lean) | Tanh derivative relaxations (`tangentSecantGap`, `factoredAffineFun`), `Real.tanh` relaxations, `1 - tanh²(y)` across all 6 region pairs (`tanhDerivRelaxation`), `-2 tanh(y)(1 - tanh²(y))` across all 10 region pairs (`tanhSecondDerivRelaxation`), and witnesses. |
| [`InitialRelaxations.lean`](Papers/arxiv_2305_10157/InitialRelaxations.lean) | Burgers initial condition (`-sin(πx)` on `[-1, 1]`, 3 cases, `burgersInitRelaxation`, `burgersInitError_sq_le`, and disproofs of swapped convexity), Schrödinger initial condition (`2 sech(x)` on `[-5, 5]`, 6 cases, `schrodingerInitRelaxation`, `schrodingerInitError_sq_le`), and Section 5.1 Allen–Cahn initial condition (`x² cos(πx)` on `[-1, 1]`, `allenCahnInitRelaxation`, `allenCahnInitError_sq_le`). |
| [`GreedyBranching.lean`](Papers/arxiv_2305_10157/GreedyBranching.lean) | Squared-error interval bounds and Section 4.3 **Algorithm 1** (`BranchEntry`, `greedyInputBranching`, max-gap selection optimality `greedyBranchStep_splits_max_gap` / `greedyBranches_succ_splits_max_gap`, soundness, monotone tightening, `isGloballyCorrectPINN_of_greedyBranching`, and multi-branch witness `exists_greedyInputBranching_selects_max_gap`). |
| [`ResidualAndBranching.lean`](Papers/arxiv_2305_10157/ResidualAndBranching.lean) | Section 4.2 linear envelopes (`ResidualEnvelope`, `substResidualAffineBound`, `substResidualBoxBounds`), Section 5.1 PDE residual relaxations (Burgers, Nonlinear Schrödinger, Allen–Cahn, Diffusion–Sorption), and re-export of `GreedyBranching`. |
| [`Certification.lean`](Papers/arxiv_2305_10157/Certification.lean) | End-to-end `Real.tanh` `∂`-CROWN pipeline (`tanhFirstDerivBound`, `tanhSecondDerivBound`) and global Burgers PINN correctness theorem (`burgersInitBounder`, `burgersBoundaryBounder`, `burgersResidualBounder`, `burgers_isGloballyCorrectPINN_of_partialCrown`). |
| [`BurgersWitnessCrown.lean`](Papers/arxiv_2305_10157/BurgersWitnessCrown.lean) | Concrete `2 → 2 → 1` `Real.tanh` Burgers witness network (`burgersWitnessANN`) with verified 0th-order CROWN and 1st-order `∂`-CROWN bounds over `[0, 1] × [-1, 1]`. |
| [`BurgersWitnessSecondDeriv.lean`](Papers/arxiv_2305_10157/BurgersWitnessSecondDeriv.lean) | Stage-0 `secondDerivLayerStep` reduction (`secondDerivLayerStep_zero_eval`) and 2nd-order `∂`-CROWN bounds for `burgersWitnessANN`. |
| [`BurgersWitness.lean`](Papers/arxiv_2305_10157/BurgersWitness.lean) | End-to-end non-degenerate certification witness (`exists_burgers_partialCrown_certified_pinn`) proving positive certified tolerances `0 < δ₀ ≤ 2`, `0 < δ_b ≤ 1`, `0 < ε ≤ 1`, `IsGloballyCorrectPINN burgersProblem`, nonvanishing PDE residual at `(0, 0)`, and the universal `NeuralNetwork.physicsLoss` bound. |
| [`Errata.lean`](Papers/arxiv_2305_10157/Errata.lean) | Genuine-carrier counterexamples and verified repairs for source-preprint discrepancies (`erratum_appB3_eq8_beta4_counterexample`, `erratum_appB3_avg_denominator_counterexample`, `erratum_appB4_nuU1_counterexample`, `erratum_appB4_thm2_psi0_counterexample`, `erratum_appC_factored_convexComb_defect`, `erratum_appC_table2_r1r3_counterexample`, `erratum_appC_ymin_sign_counterexample`, `erratum_appC_table2_r1r2_no_tangent_root`, `erratum_appD2_sech_deriv_sign_counterexample`). |

## Shared `PaperLib` Infrastructure

Paper-independent numerical analysis and neural network verification infrastructure lives in reusable leaves under `PaperLib/NumericalAnalysis/`:
- `PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalBox` (`IntervalBox`, signed matrix decomposition `matPos`/`matNeg`, closed-form affine extrema `affineBoxMin`/`affineBoxMax`, `splitAll`, `bisectAll`)
- `PaperLib.NumericalAnalysis.IntervalArithmetic.LinearRelaxation` (`AffineFun`, `LinearRelaxation`, McCormick envelopes `mcUpper*`/`mcLower*` and substitution lemmas, tangent/secant convexity constructors)
- `PaperLib.NumericalAnalysis.NeuralNetwork.LayerStates` (`ANNChain.preAct`/`postAct`, `ANN.preAct`/`postAct`, `AffineVecBound`)
- `PaperLib.NumericalAnalysis.NeuralNetwork.CrownBounds` (IBP and 0th-order CROWN backward propagation `crownBackprop`, `crownPreActBox`, `crownTanhANN`)

## Statement Correspondence Summary

| Source Item (`main.tex`) | Lean Formalization (`Papers.arxiv_2305_10157.*`) |
| --- | --- |
| Sec. 3.1–3.2 (Eqs. 1–2) | `partialDeriv`, `partialDeriv2`, `pdeResidual`, `burgersResidual`, `PINNProblem` |
| Sec. 4, **Definition 1** | `IsGloballyCorrectPINN`, `isGloballyCorrectPINN_iff_sSup`, `physicsLoss_le_of_isGloballyCorrectPINN` |
| Sec. 4.1, **Assumption 1** | `PreActivationBounds`, `PreActivationBounds.ofCrown`, `PreActivationBounds.ofCrownTanh` |
| Sec. 4.1 & App. D.1, **Lemma 1** | `firstDerivPost`, `firstDerivOut`, `partialDeriv_realize_eq` |
| Sec. 4.1 & App. D.3, **Theorem 1** | `firstDerivBound`, `firstDerivBound_sound`, `partialDeriv_realize_bounds` |
| Sec. 4.1 & App. D.2, **Lemma 2** | `secondDerivPost`, `secondDerivOut`, `partialDeriv2_realize_eq` |
| Sec. 4.1 & App. D, **Theorem 2** | `secondDerivBound`, `secondDerivBound_sound`, `secondDerivEndToEndBound_sound`, `partialDeriv2_realize_bounds` |
| App. D, **Lemma 3** | `firstDerivGlobalBox_sound`, `firstDerivGlobalBox_lo_coordSum`, `firstDerivGlobalBox_hi_coordSum`, `secondDerivGlobalBox_sound` |
| Sec. 4.2, Bounding `f_θ` | `ResidualEnvelope`, `substResidualAffineBound_soundOn`, `substResidualBoxBounds_sound` |
| Sec. 4.3, **Algorithm 1** | `greedyInputBranching`, `greedyBranchStep_splits_max_gap`, `greedyInputBranching_sound`, `greedyInputBranching_monotone_tighten`, `isGloballyCorrectPINN_of_greedyBranching` |
| Sec. 5.1, PDE case studies | `burgersResidualEnvelope`, `schrodingerResidualEnvelopeRe`/`Im`, `allenCahnCubicRelaxation`, `allenCahnInitRelaxation`, `diffusionCoeffRelaxation`, `diffusionSorptionEnvelope` |
| Tanh Derivative Relaxation Tables | `tanhActivationRelaxation`, `tanhDerivRelaxation`, `tanhSecondDerivRelaxation` |
| Initial-Condition Relaxations (`-sin(πx)` & `2 sech(x)`) | `burgersInitRelaxation`, `burgersInitError_sq_le`, `schrodingerInitRelaxationFive`, `schrodingerInitError_sq_le` |
| End-to-End Certification & Witness | `burgers_isGloballyCorrectPINN_of_partialCrown`, `exists_burgers_partialCrown_certified_pinn` |
