# Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents (`arXiv:2209.03811v1`)

Formalization in Lean 4 of Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents* (`arXiv:2209.03811v1`, submitted 2022-09-08), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of `arXiv:2209.03811v1` (2022-09-08), strictly within the active compiled range before `\iffalse` (`L1571`). Every mathematical discrepancy noted below has both a compiling counterexample on genuine domain carriers satisfying the stated assumptions and a verified amended theorem inside `Papers.arxiv_2209_03811`.

### 1. Missing Factor `n` in `c₁` (Eq. (14) at `L454`, Lemma 3 at `L531`, Appendix B at `L968`, `L983`)

- **Compiled source statement**: `L454` defines `c₁ := L (1 + ε_max)² / (2 n δ ε_avg)` (`paperC1`), while Lemma 3 (`L531`) writes the consensus-error coefficient as `(c₁ γ_{t+1} + c₂ γ_{t+1}²) * (1 / n) ‖E_t‖_F²`.
- **Note**: In Appendix B (`L951`, `L965–971`), applying Young's inequality termwise to `-(L / n) (1 + ε_max) ∑_{i=1}^n ‖θ̃^t‖ ‖θ_i^t - θ̄^t‖` (where `θ̃^t := θ̄^t - θ_PS`) sums `(α / 2) ‖θ̃^t‖²` over `i = 1, …, n`, multiplying by `n` and cancelling `1 / n` to give `-(α / 2) L (1 + ε_max) ‖θ̃^t‖²` (not `-(α / (2 n)) L (1 + ε_max) ‖θ̃^t‖²` as printed on `L965`). Matching `δ L ε_avg ‖θ̃^t‖²` therefore requires `α = 2 δ ε_avg / (1 + ε_max)` (smaller by `1 / n` than `L971`), which yields `-L (1 + ε_max)² / (4 n δ ε_avg) ‖E_t‖_F²` on `L968` (not `4 n²`). Multiplying by `-2 γ_{t+1}` on `L977` contributes `(L (1 + ε_max)² / (2 n δ ε_avg)) γ_{t+1} ‖E_t‖_F² = (repairedC1 / n) γ_{t+1} ‖E_t‖_F²`, where `c₁ = L (1 + ε_max)² / (2 δ ε_avg) = n * paperC1` (`repairedC1`).
- **Counterexample**: `Errata.erratum_lemDescent_paperC1` (`Papers/arxiv_2209_03811/Errata.lean`) constructs a `2`-agent (`d = 1`) deterministic trajectory with `C¹`, `1`-strongly convex, `20`-smooth objective and Dirac performative distributions (`δ = 100, ε_i = 1/2500, W = I, γ = 10⁻⁶`) satisfying every hypothesis of Lemma 3 while strictly violating the one-step descent inequality (Lemma 3) under `paperC1`.
- **Amended formalization**: `Descent.descent_lemma` and `Descent.descent_lemma_expectation` use `repairedC1`.

### 2. Step-Size Threshold and Exponent Conditions in Lemma 6 (Appendix E at `L1172–1194`)

- **Compiled source statement**: Lemma 6 (`L1173–1176`) assumes `p ∈ ℤ_+`, `a > 0`, non-increasing `γ_t ≥ 0` with `γ₁ < 2 / a` and `γ_t^p / γ_{t+1}^p ≤ 1 + (a / 2) γ_{t+1}^p`, and concludes `∑_{j=1}^t γ_j^{p+1} ∏_{ℓ=j+1}^t (1 - γ_ℓ a) ≤ (2 / a) γ_t^p`.
- **Note**: On `L1191`, the inequality `(1 + (a / 2) γ_ℓ^p)(1 - γ_ℓ a) ≤ 1 - (a / 2) γ_ℓ` fails for `p ≥ 2` when `γ_ℓ > 1`, and the preceding product comparison (`L1184`) also requires factorwise nonnegativity `1 - γ_ℓ a ≥ 0` (i.e., `γ₁ ≤ 1 / a`) once `p ≥ 2`, since `1 / a < γ₁ < 2 / a` produces negative factors that can reverse product monotonicity.
- **Counterexamples**:
  - `Errata.erratum_lemAux_p2_gt_one`: `p = 2, a = 1/32, γ₁ = 32 > 1, γ_j = 16 (j ≥ 2), t = 2` (`20480 > 16384`).
  - `Errata.erratum_lemAux_p3_le_one`: `p = 3, a = 99/50, γ₁ = 1 ≤ 1, γ_j = 9/10 (j ≥ 2), t = 3` (`0.7545538 > 81/110`), showing the failure persists even under `γ₁ ≤ 1` when `1 / a < γ₁ < 2 / a`.
- **Amended formalization**:
  - `Auxiliary.stepSizeProdSum_le_p1`: exact Lemma 6 for `p = 1` under `γ₁ ≤ 2 / a`.
  - `Auxiliary.stepSizeProdSum_le_linearRatio`: general `p ≥ 1` under `γ₁ ≤ 1 / a` and `(γ_j / γ_{j+1})^p ≤ 1 + (a / 2) γ_{j+1}`.
  - `Auxiliary.stepSizeProdSum_le_unit`: literal ratio condition for all `p ≥ 1` under `γ₁ ≤ min 1 (1 / a)`.

### 3. Step-Size Ratio Conditions in Theorem 1 (`L467`), Lemma 5 (`L565`, `L1163–1167`), and Consensus Unrolling (`L590`)

- **Compiled source statement**: Theorem 1 (`L467`) and Lemma 5 (`L565`) assume `γ_t / γ_{t+1} ≤ min { √(1 + (μ̃ / 4) γ_{t+1}^2), ∛(1 + (μ̃ / 4) γ_{t+1}^3), 1 + ρ / (4 - 2 ρ) }`. In the proofs, `L1163–1167` invokes Lemma 6 at `p = 1` (for `γ_s^2`) and `p = 2` (for `γ_s^3`), and `L590` invokes Lemma 7 (`L1197`) at `p = 2` without squaring the ratio `γ_t / γ_{t+1}`.
- **Note**:
  - *Lyapunov `(2, 3)` root branches*: Matching the `(p + 1)` powers `γ_s^2` (`p = 1`) and `γ_s^3` (`p = 2`) in Lemma 6 requires `(γ_t / γ_{t+1}) ≤ 1 + (μ̃ / 4) γ_{t+1}` and `(γ_t / γ_{t+1})^2 ≤ 1 + (μ̃ / 4) γ_{t+1}`, rather than the literal `(2, 3)` exponents `γ_{t+1}^2, γ_{t+1}^3` when `γ₁ > 1` (which is allowed by `L463–465` when `μ, L` are small).
  - *Consensus third branch*: Although `L590` appeals to Lemma 7 (`L1197`) without squaring `γ_t / γ_{t+1}`, retaining the unrounded contraction factor `(1 - ρ) + γ_{t+1}^2 c₃ / ρ` (`Consensus.consensus_lemma_tight_expectation_exact`, `NoA6.consensus_lemma_noA6_expectation_exact`) together with a two-phase threshold argument (`Auxiliary.stepSizeGeomSum_exact_le`) establishes Eq. (17) (`L480`) under the **literal** printed condition `γ_t / γ_{t+1} ≤ 1 + ρ / (4 - 2 ρ)` with no hypothesis strengthening.
- **Counterexamples**:
  - `ErrataConvergence.erratum_thm1_rootRatio_stepSize` (`Papers/arxiv_2209_03811/ErrataConvergence.lean`): explicit step-size violation of the scalar unrolling inequality.
  - `ErrataConvergence.erratum_thm1_full_trajectory`: a complete `2`-agent Gaussian stochastic `DSGD-GD` trajectory (`μ = L = 10⁻¹⁵, ε_i = 1/4, σ = 10⁻¹⁶, ς = 0, W = J, ρ = 1`) satisfying every hypothesis of Theorem 1 (`L461–467`) while strictly violating the main iterate-error bound of Theorem 1 at `t = 29` (`t + 1 = 30`) under both `repairedC1` and `paperC1`.
- **Amended formalization**: `Lyapunov.lyapSeq_unroll` and `Convergence.dsgdGd_convergence` use `(γ_t / γ_{t+1})^2 ≤ 1 + (μ̃ / 4) γ_{t+1}` for the Lyapunov branch (note that `γ₁ ≤ ρ c₁ / (4 μ̃ c₁ + ρ c₂) < 2 / μ̃` in `L464` automatically enforces `γ₁ ≤ 1 / (μ̃ / 2)`) and the literal printed condition `γ_t / γ_{t+1} ≤ 1 + ρ / (4 - 2 ρ)` for the consensus branch (`dsgdGd_convergence`, `dsgdGd_convergence_unit_ratio`, `dsgdGd_convergence_harmonic`, and `dsgdGd_convergence_noA6`); `Lyapunov.stepSizeRatioSq_of_unit_cbrt` and `Convergence.dsgdGd_convergence_unit_ratio` prove that all literal `L467` ratio bounds remain sufficient whenever `γ₁ ≤ 1`.

### 4. Appendix F Time-Varying Graph Bounds (`L1304–1525`)

- **4a. Missing `B` in Lemma 8 (`L1306`, `L1324`, `L1343`)**: Summing `B` shifted copies of the one-step descent bound (`L1319`, each contributing `2 B σ² / n * γ_{t+1}^2`) gives `2 B² σ² / n * γ_{m+1}^2`, not `2 B σ² / n * γ_{t+1}^2` (also `γ_{t+1}` vs `γ_{t-B+2}` for decreasing step sizes). Refuted by `ErrataTimeVarying.erratum_appendixF_lemDescent2` (`B = 3, t = 3`); repaired in `TimeVarying.descent_lemma_block`.
- **4b–4c. Missing Cauchy–Schwarz `B` in Lemma 9 (`L1360–1362`, `L1390`, `L1428–1458`)**: On `L1389–1390`, bounding `‖∑_{s=t-B+1}^t γ_{s+1} A ...‖²` omits the `B`-term Cauchy–Schwarz factor `B`, understating `B³ d₁` as `B² d₁` (`L1362`). Refuted algebraically by `ErrataTimeVarying.erratum_appendixF_stepBound_L1390` (`B = 2`) and on a `2`-agent `100`-periodic `IsBConnectedMixing` trajectory by `ErrataTimeVarying.erratum_appendixF_lemConsens2` (`t = 100`); repaired in `TimeVarying.consensus_lemma_block` and `TimeVarying.consensus_lemma_block_contraction` (using uniform `ρbar` and full transition products `timeVaryingTransition W (s - 1) (k + 1)` rather than `A^{s+2}`).
- **4d. Missing `d₂` in `L1482`**: The LHS lower-bound step-size condition `L1482` omits `d₂`. Refuted by `ErrataTimeVarying.erratum_appendixF_lhs_L1482`.
- **4e. `ρ` vs `ρbar²` in `L1489–1491`**: `L1489` states `√(ρ / ((4 - ρbar) B c₃))` where dividing by `ρbar` in `1 - B c₃ γ² / ρbar` requires `√(ρbar² / ((4 - ρbar) B c₃))`. Refuted by `ErrataTimeVarying.erratum_appendixF_stepBound_L1489`.
- **4f. Equal-weight Lyapunov division in `L1523`**: Dividing `Prm + Tprm` by `1 - 2 B c₁ γ_{t+1} / n` gives contraction factor `(1 - μ̃ γ_{t+B} / 2) / (1 - 2 B c₁ γ_{t+1} / n)`, which exceeds `1` whenever `2 B c₁ / n > μ̃ / 2` (and switches `2 B σ² / n` to `2 B² σ² / n`). Refuted under both `repairedC1` and `paperC1` by `ErrataTimeVarying.erratum_appendixF_contraction_L1523`. Amended in `TimeVarying.blockLyapSeq` and `TimeVarying.dsgdGd_timeVarying_convergence` via the weighted block Lyapunov sequence `Tprm + (32 B c₁ / (n ρbar)) γ_{m+1} Prm`.

### 5. Missing Square Root in Appendix G Cauchy–Schwarz Inequality (`L1561`)

- **Compiled source statement**: `L1561` states `(1 / √n) ∑_{i=1}^n ε_i ≤ ∑_{i=1}^n ε_i^2`, omitting the square root on the right-hand side.
- **Counterexample and formalization**: Refuted by `Errata.erratum_appendixG_cauchySchwarz` (`n = 1, ε₀ = 1/2`); the sharp inequality `(1 / √n) ∑_{i=1}^n ε_i ≤ √(∑_{i=1}^n ε_i^2)` is proved in `JointDeployment.inv_sqrt_mul_sum_le_sqrt_sum_sq`.

### 6. Section 4 Gaussian Mean Estimation Fixed-Point Remark (`L632`, `L655`) and Proposition 1 Converse (`L398`, `L866`, `L884`)

- **Compiled source statement**: In Section 4 (`L632`, `Fig. 2` at `L655`) for `ℓ(θ; Z) = (θ - Z)² / 2` and `D_i(θ) = N(z̄_i + ε_i θ, σ²)`, the text writes that `θ_ps` does not exist when `ε_avg ≥ 1`. Similarly, `Proposition 1` (`L398`) states that when `ε_avg ≥ μ / L` there exists an instance where `‖M^T(θ)‖ → ∞`, while Appendix A (`L884`) executes the divergence proof assuming `ε_avg > 1`.
- **Note**: For the Gaussian model `M(θ) = ε_avg θ + z̄_avg`, when `ε_avg > 1` the unstable fixed point `θ_ps = z̄_avg / (1 - ε_avg)` still exists (nonexistence holds specifically at `ε_avg = 1, z̄_avg ≠ 0`, while repeated risk minimization `M^T(θ)` diverges whenever `θ ≠ θ_ps`).
- **Counterexample & formalization**: `Errata.erratum_gaussian_fixedPt_gt_one` exhibits an explicit `ε_avg = 2 > 1` Gaussian instance with fixed point `θ_ps = (-1) • e₀`; `Examples.gaussianMean_fixedPt_iff` and `Examples.gaussianMean_not_exists_fixedPt` characterize the exact regimes; and `Existence.exists_gaussian_instance_multiAgentMap_diverge` covers both `ε_avg = μ / L` (via `b ≠ 0`) and `ε_avg > μ / L` in `Proposition 1`.

### Minor Notation and Edge-Case Formalization Notes

- **Index subscript in Example 1 (`L262`)**: The logistic loss formula writes `Y ⟨X_i, θ⟩` where `Z_i = (X_i, Y_i)`; `Examples.strategicLogLoss` takes the sample's second coordinate `z.2`, and `norm_strategicLogGrad_sub_le` captures joint `(θ, X)` smoothness on bounded feature/parameter regions (`strongConvexOn_strategicLogLoss` holds globally for `β > 0`).
- **Exact consensus `ρ = 1` in Appendix C (`L1015`)**: Setting `α = ρ / (1 - ρ)` divides by `0` when `ρ = 1`; `Consensus.consensus_condExp_of_proj_bound` treats `ρ = 1` cleanly via a case split.
- **Typographical indices (`L497`, `L1296`)**: `L497` summarizes the leading product in Theorem 1's main bound as `∏ (1 - μ̃ γ_i)` (versus `∏ (1 - μ̃ γ_i / 2)`), and `L1296` writes `t + B` in place of `t + B - 1` from `L1289` (`TimeVarying.IsBConnectedMixing` uses `[s, s + B - 1]`).

## Source & Attribution

- **Title**: *Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents*
- **Author(s)**: Qiang Li, Chung-Yiu Yau, Hoi-To Wai
- **Copyright**: Copyright © 2022 Qiang Li, Chung-Yiu Yau, Hoi-To Wai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03811 (`arXiv:2209.03811v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem and counterexample in `Papers.arxiv_2209_03811` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
- **Formalized theorems & amended statements**: Every formalizable compiled result strictly before `\end{document}` (excluding `\iffalse` draft material) in `arXiv:2209.03811v1` is formalized inside `namespace Papers.arxiv_2209_03811`. Where the literal preprint statements have mathematical discrepancies (missing factor `n` in `c₁`, exponent/threshold conditions in Lemma 6 / Lemma 5 / Theorem 1, `B`-factors and unweighted Lyapunov division in Appendix F, unrooted right-hand side in Appendix G, and Section 4 fixed-point nonexistence for `ε_avg > 1`), the main theorems prove the amended statements (retaining the literal `L467` third step-size ratio branch `γ_t / γ_{t+1} ≤ 1 + ρ / (4 - 2 ρ)` unconditionally), `Convergence.dsgdGd_convergence_unit_ratio` recovers Theorem 1 under the literal `(2, 3)` ratio bounds when `γ₁ ≤ 1` and `σ² + ς² > 0`, and `Errata.lean` / `ErrataConvergence.lean` / `ErrataTimeVarying.lean` commit compiling counterexamples refuting the literal source inequalities on genuine canonical carriers (see Formalization Notes above).
- **Empirical sections**: Section 4 (`spambase` and synthetic Gaussian simulation plots) and the supplementary simulation section (`spambase` / `LEAF` experiments) report numerical simulations without theorem or lemma statements; the underlying mathematical models (`Example 1` and Gaussian mean estimation) and a concrete joint intended-domain stochastic trajectory witness (`exists_nontrivial_dsgdGd_convergence_witness`) are formalized in `Examples.lean`.

## Module Map

| Module | Paper Section / Appendix | Key Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2209_03811/Defs.lean) | Sections 2–3, `A1`–`A6`, Eq. (14) | `agentExpectedLoss`, `avgExpectedLoss`, `HasExpectedGradient`, `IsExpectedStronglyConvex`, `IsJointlySmoothLoss`, `IsAgentSensitive`, `IsMixingMatrix`, `HasLinearGrowthSecondMoment`, `HasLinearGrowthHeterogeneity`, `repairedC1`, `paperC1`, `lyapC2`, `lyapC3` |
| [Trajectory.lean](Papers/arxiv_2209_03811/Trajectory.lean) | Section 2 (DSGD-GD scheme), Section 3.1, Appendices B–C | `IsDsgdGdTrajectory`, `avgIterate_dsgdGd`, `consensusError_dsgdGd`, `norm_kronIdMap_le_opNorm`, `condExp_grad_ae_eq`, `condExp_sum_noise_norm_sq_ae_le` |
| [Existence.lean](Papers/arxiv_2209_03811/Existence.lean) | Section 3 & Appendix A (Lemma 2, Proposition 1) | `norm_expectedGrad_sub_le`, `multiAgentMap`, `contractingWith_multiAgentMap`, `existsUnique_isFixedPt_multiAgentMap`, `exists_gaussian_instance_multiAgentMap_diverge` |
| [JointDeployment.lean](Papers/arxiv_2209_03811/JointDeployment.lean) | Appendix G (Assumption A8, Corollary 1) | `consensusProfile`, `IsJointProfileSensitive`, `contractingWith_jointMultiAgentMap`, `existsUnique_isFixedPt_jointMultiAgentMap`, `inv_sqrt_mul_sum_le_sqrt_sum_sq` |
| [Auxiliary.lean](Papers/arxiv_2209_03811/Auxiliary.lean) | Appendix E (Lemma 6, Lemma 7) | `stepSizeProdSum_le_p1`, `stepSizeProdSum_le_linearRatio`, `stepSizeProdSum_le_unit`, `stepSizeGeomSum_le`, `stepSizeGeomSum_exact_le` |
| [Descent.lean](Papers/arxiv_2209_03811/Descent.lean) | Lemma 3 (Appendix B) | `descent_lemma`, `descent_lemma_expectation`, `integrable_norm_avgIterate_sub_sq` |
| [Consensus.lean](Papers/arxiv_2209_03811/Consensus.lean) | Lemma 4 (Appendix C) | `condExp_proj_grad_norm_sq_ae_le`, `consensus_lemma`, `consensus_lemma_expectation`, `consensus_lemma_tight_expectation`, `consensus_lemma_tight_expectation_exact` |
| [Lyapunov.lean](Papers/arxiv_2209_03811/Lyapunov.lean) | Lemma 5 (Appendix D) | `stepSizeRatioSq_of_unit_cbrt`, `lyapSeq`, `lyapSeq_one_step`, `lyapSeq_unroll` |
| [Convergence.lean](Papers/arxiv_2209_03811/Convergence.lean) | Theorem 1 & `O(1/t)` corollary | `dsgdGd_convergence`, `dsgdGd_convergence_unit_ratio`, `dsgdGd_convergence_harmonic` |
| [NoA6.lean](Papers/arxiv_2209_03811/NoA6.lean) | Section 3 & Appendix C (no-A6 consensus bound) | `norm_expectedGrad_fixedPt_sq_le_of_het`, `consensus_lemma_noA6`, `consensus_lemma_noA6_exact`, `dsgdGd_convergence_noA6` |
| [TimeVarying.lean](Papers/arxiv_2209_03811/TimeVarying.lean) | Appendix F (Assumption A7, Lemma 8, Lemma 9) | `IsBConnectedMixing`, `isBConnectedMixing_of_isPeriodicStronglyConnected`, `descent_lemma_block`, `consensus_lemma_block`, `blockLyapSeq`, `dsgdGd_timeVarying_convergence` |
| [Examples.lean](Papers/arxiv_2209_03811/Examples.lean) | Section 2 (Example 1), Section 4 Gaussian model & witness | `strategicLogLoss`, `linearUtility`, `strategicClassifyDist`, `gaussianMeanLoss`, `gaussianMeanDist`, `gaussianMean_fixedPt_iff`, `isDsgdGdTrajectory_gaussianMean`, `exists_nontrivial_dsgdGd_convergence_witness` |
| [Errata.lean](Papers/arxiv_2209_03811/Errata.lean), [ErrataConvergence.lean](Papers/arxiv_2209_03811/ErrataConvergence.lean), [ErrataTimeVarying.lean](Papers/arxiv_2209_03811/ErrataTimeVarying.lean) | Discrepancy counterexamples | `erratum_lemDescent_paperC1`, `erratum_lemAux_p2_gt_one`, `erratum_lemAux_p3_le_one`, `erratum_appendixG_cauchySchwarz`, `erratum_gaussian_fixedPt_gt_one`, `erratum_thm1_rootRatio_stepSize`, `erratum_thm1_full_trajectory`, `erratum_appendixF_*` |

## Canonical Shared Carriers

Statements use shared upstream mathematical carriers rather than bespoke local types:
- Parameter space & agent product space: `EuclideanSpace ℝ (Fin d)` and `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))`.
- Optimization & performative sensitivity: `PaperLib.Optimization.Performative.Sensitivity` (`Performative.IsEpsilonSensitive`, Kantorovich–Rubinstein expectation bounds), `PaperLib.Optimization.FirstOrder.{Smoothness,StrongSmooth,ConvexGradient}` (`TauCeti.HasLipschitzGrad`, first-order optimality and unique strong-convex minimizer), and `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution`.
- Mixing matrices & Kronecker lifting: `PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic` (`doublyStochastic`, `completeConsensus`, `consensusProjMatrix`, `kronIdMap`, `timeVaryingTransition`) and `TauCeti.Analysis.Matrix.L2OpNorm`.
- Stochastic process & conditional independence: `MeasureTheory.Filtration`, `ProbabilityTheory.condExpKernel`, `ProbabilityTheory.iCondIndepFun`, `MeasureTheory.Measure.infinitePi`, and `ProbabilityTheory.gaussianReal`.
