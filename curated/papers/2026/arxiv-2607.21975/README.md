# On the Convergence of Stochastic Low-Rank Adaptation (`arXiv:2607.21975v1`)

Lean 4 formalization of every mathematical definition, construction, intermediate lemma, proposition, algorithm, and theorem in Ru Wang, Chengchang Liu, and John C. S. Lui, *On the Convergence of Stochastic Low-Rank Adaptation* (`arXiv:2607.21975v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Convergence of Stochastic Low-Rank Adaptation*
- **Author(s)**: Ru Wang, Chengchang Liu, John C. S. Lui
- **Copyright**: Copyright © 2026 Ru Wang, Chengchang Liu, John C. S. Lui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21975 (`arXiv:2607.21975v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical claims in `main.tex` (`arXiv:2607.21975v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 & Appendix B (`FactorGeometry.lean`)**: stacked LoRA parameter geometry (`topFactor`, `bottomFactor`, `loraProduct`, `loraObj`, `loraGrad`, `IsFirstOrderStationary`, `factorStochGrad`), Proposition 2.1 (`prop:factor-geometry`), Definition 2.1 (`def:factor-stationarity`), Lemma 2.2 (`lem:factor-oracle-variance`), Proposition 5.1 (`prop:factor-mss`), and auxiliary Lemmas B.1–B.3 (`lem:appendix-modified-descent`, `lem:appendix-one-step`, `lem:appendix-gradient-bound`).
- **Section 3 & Appendix C (`Deterministic.lean`)**: deterministic LoRA gradient descent (Algorithm 1, `alg:lora-gd`) and its improved `O(ε⁻⁴)` iteration complexity (Theorem 3.1, `thm:deterministic`).
- **Section 4 & Appendix D (`PlainSgdDivergence.lean`, `NsgdmTracking.lean`, `NsgdmConvergence.lean`)**: failure of plain LoRA-SGD in expectation under heavy-tailed finite-variance noise (Proposition 4.1, `prop:plain-lora-sgd-hard-instance`), normalized SGD with momentum (Algorithm 2, `alg:lora-nsgdm`), local ball invariance, momentum tracking, and descent lemmas (Lemmas 4.2–4.4), and `O(ε⁻⁸)` stochastic oracle complexity (Theorem 4.5, `thm:stochastic`).
- **Section 5 & Appendix E (`StormTracking.lean`, `StormConvergence.lean`)**: variance-reduced LoRA-STORM (Algorithm 3, `alg:lora-storm`), recursive tracking error bound (Lemma F.1, `lem:vr-tracking`), and `O(ε⁻⁶)` stochastic oracle complexity under mean-square smoothness (Theorem 5.2, `thm:variance-reduced`).
- **Intended-domain instantiation (`NonVacuity.lean`)**: concrete non-degenerate `2 × 2` rank-`1` matrix quadratic objective with symmetric Rademacher stochastic oracle jointly satisfying every hypothesis and conclusion of Theorems 3.1, 4.5, and 5.2.
- **Empirical evaluations (Section 6 & Appendix F)**: experimental plots and hyperparameter tables on CIFAR-10, ResNet-18, and TinyLlama-1.1B are empirical benchmarks without mathematical theorem statements and are outside the formal mathematical scope.

## Module Map

| Module | Role | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2607_21975.lean`](Papers/arxiv_2607_21975/) | Root import umbrella | Imports all 9 modules in `Papers.arxiv_2607_21975` |
| [`FactorGeometry.lean`](Papers/arxiv_2607_21975/FactorGeometry.lean) | Factor geometry, smoothness, descent & oracle bounds | `loraProduct`, `loraObj`, `loraGrad`, `IsFirstOrderStationary`, `factorStochGrad`, `hasFDerivAt_loraObj`, `norm_loraGrad_sub_le_on_closedBall`, `loraObj_add_le_modified_descent`, `loraObj_sub_smul_loraGrad_le`, `norm_grad_sq_le_two_mul_rho_sub`, `integral_factorStochGrad_eq`, `integral_norm_factorStochGrad_sub_sq_le`, `integral_norm_factorStochGrad_sub_factorStochGrad_sq_le` |
| [`StochasticProduct.lean`](Papers/arxiv_2607_21975/StochasticProduct.lean) | Countably infinite i.i.d. product space & step conditioning | `iidProductMeasure`, `pastSamples`, `integral_step_iidProduct`, `lintegral_step_iidProduct`, `integral_norm_sum_sq_eq_sum_integral_norm_sq`, `uniformIterateMeasure` |
| [`Deterministic.lean`](Papers/arxiv_2607_21975/Deterministic.lean) | Algorithm 1 (LoRA-GD) & Theorem 3.1 | `loraGdStepsize`, `loraGdIterate`, `loraGdComplexity`, `loraGd_budget`, `loraGd_norm_iterate_sq_le`, `loraGd_exists_stationary` |
| [`PlainSgdDivergence.lean`](Papers/arxiv_2607_21975/PlainSgdDivergence.lean) | Proposition 4.1 (plain LoRA-SGD divergence) | `plainLoraSgdIterate`, `hardDensity`, `hardMeasure`, `plain_lora_sgd_hard_instance_diverges` |
| [`NsgdmTracking.lean`](Papers/arxiv_2607_21975/NsgdmTracking.lean) | Algorithm 2 (LoRA-NSGDM) & Lemmas 4.2–4.4 | `nsgdmIterate`, `nsgdmMomentum`, `nsgdm_norm_iterate_le`, `nsgdm_local_smoothness`, `nsgdm_oracle_control`, `nsgdm_tracking`, `nsgdm_descent` |
| [`NsgdmConvergence.lean`](Papers/arxiv_2607_21975/NsgdmConvergence.lean) | Theorem 4.5 (`O(ε⁻⁸)` LoRA-NSGDM complexity) | `nsgdmConst`, `nsgdmComplexity`, `nsgdm_convergence` |
| [`StormTracking.lean`](Papers/arxiv_2607_21975/StormTracking.lean) | Algorithm 3 (LoRA-STORM) & Lemma F.1 | `stormIterate`, `stormDirection`, `stormOracleCalls`, `storm_norm_iterate_le`, `storm_tracking` |
| [`StormConvergence.lean`](Papers/arxiv_2607_21975/StormConvergence.lean) | Theorem 5.2 (`O(ε⁻⁶)` LoRA-STORM complexity) | `stormConst`, `stormComplexity`, `storm_convergence` |
| [`NonVacuity.lean`](Papers/arxiv_2607_21975/NonVacuity.lean) | Joint non-vacuity instantiation | `witnessLoss`, `witnessGradStoch`, `witnessV0`, `joint_nonvacuity_matrix_quadratic` |
