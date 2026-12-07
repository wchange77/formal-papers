# Synthesis of Safety Certificates for Discrete-Time Uncertain Systems via Convex Optimization (`arXiv:2505.08559`)

Formalization in Lean 4 of the definitions, convex programs, soundness and duality theorems, input/ambiguity/filter/SOS extensions, and numerical system witnesses from *Synthesis of safety certificates for discrete-time uncertain systems via convex optimization* (`arXiv:2505.08559v1`).

## Formalization Notes

The notes below record the mathematical statement discrepancies encountered while formalizing
*Synthesis of safety certificates for discrete-time uncertain systems via convex optimization*
(`arXiv:2505.08559v1`, submitted `2025-05-13`). For every discrepancy below, the repository provides
both a compiling counterexample demonstrating why the unamended statement fails under the paper's
standing assumptions and a repaired formalization proved under standard Lean axioms inside
`namespace Papers.arxiv_2505_08559`.

---

### 1. Theorem 3.3(3): Volume Maximality Over All Invariant Ellipsoids
- **Source**: Theorem 3.3, item (3) (`sections_new/synthesis_new_v2.tex:58`).
- **Note**: For a fixed `λ ∈ (0, 1)`, item (3) states that maximizing `log det(Ω)` over
  Problem `(8)` returns the ellipsoid `ℬ = {x : 1 - xᵀ Ω⁻¹ x ≥ 0}`
  of largest volume satisfying conditions (1) (robust invariance) and (2) (`ℐ ⊆ ℬ ⊆ 𝒮`) under the
  quadratic parameterization `(5)`. Because `(8c)` enforces the global decay condition `(7)` for the
  given `(β, λ)`, feasible ellipsoids of `(8)` form a proper subset of all robust invariant
  ellipsoids satisfying (1)–(2); maximization of `log det(Ω)` therefore certifies maximum volume
  among feasible solutions of `(8)`, not among all invariant ellipsoids satisfying (1)–(2).
- **Counterexample**: `Papers.arxiv_2505_08559.exists_infHorizon_not_max_volume`
  ([`DesignCounterexamples.lean`](Papers/arxiv_2505_08559/DesignCounterexamples.lean)) constructs a strictly feasible
  2D instance (`A = [[0, 1], [0, 0]]`, `B = 0`, `D = (1/10) I₂`, `R = 16 I₂`, `𝒮 = [-1, 1]²`,
  `β = 1/2`, `λ = 1/4`) where every feasible `(Ω, Y)` of `(8)` satisfies `det Ω ≤ 1/4`, whereas
  `Ω₂ = diag(1, 1/2)` satisfies (1)–(2) with `det Ω₂ = 1/2` and strictly larger volume.
- **Amended result**: `convex_design_max_volume` ([`InfiniteHorizon.lean`](Papers/arxiv_2505_08559/InfiniteHorizon.lean)).

### 2. Infinite-Horizon Parameter Feasibility and Global Decay vs. Invariance
- **Source**: Remark 3.4 on optimizing over `λ` and `β` (`sections_new/synthesis_new_v2.tex:66-68`)
  and Appendix A.1, Proof of Theorem 3.3 (`sections_new/appendix_new.tex:4-44`).
- **Discrepancies**:
  1. Appendix A.1 splits on `x ∉ ℬ` vs `x ∈ ℬ` and establishes the global CBF inequality
     `b(Ax + Bu(x) + Dw) - b(x) ≥ -β b(x)` (eq. `(7)`) only outside `ℬ`; inside `ℬ`,
     `V(x_{t+1}) ≤ λ wᵀ w + (1 - λ) V(x) ≤ 1` establishes invariance `(6)` for all `λ ∈ (0, 1]`,
     whereas global CBF decay `(7)` across all `x ∈ ℝⁿ` additionally requires `λ ≤ β`.
  2. Remark 3.4 writes `λ ∈ (0, 1]` and states `(8)` becomes infeasible for `λ ≤ 0` or `λ > 1`;
     in fact `(8)` is already infeasible whenever `λ > 1 - β` (hence at `λ = 1` whenever `β > 0`),
     as well as for `λ < 0` or `λ = 0` when `D ≠ 0`.
- **Counterexamples**: `exists_infHorizonInvarianceLMI_not_isGlobalCBFDecay`,
  `isInfHorizonFeasible_false_of_one_sub_beta_lt_lam`, `isInfHorizonFeasible_false_of_one_le_lam`
  ([`InfiniteHorizon.lean`](Papers/arxiv_2505_08559/InfiniteHorizon.lean)).
- **Amended results**: `isRobustInvariantStep_of_infHorizonInvarianceLMI` (valid for `λ ∈ (0, 1]`)
  and `isGlobalCBFDecay_of_infHorizonInvarianceLMI` (requiring `λ ≤ β`) in
  [`InfiniteHorizon.lean`](Papers/arxiv_2505_08559/InfiniteHorizon.lean).

### 3. Lemma 3.5(iii): Supermartingale Summand Inequality
- **Source**: Lemma 3.5, condition (iii) (`sections_new/synthesis_new_v2.tex:104`).
- **Note**: Condition (iii) prints
  `(∏_{i=1}^{t+1} g_i(β, δ)) ψ ≤ h_{t+1}(β, δ) - h_t(β, δ)`, whereas Appendix A.2
  (`appendix_new.tex:87`) and Example 1 (`synthesis_new_v2.tex:123-127`, `g_i = η > 1`,
  `h_i = ψ η^i`) require `(∏_{i=1}^{t+1} g_i(β, δ)) ψ ≤ h_{t+1}(β, δ)`. The difference-form
  condition fails for every `t ≥ 0` on Example 1's own sequence whenever `ψ > 0` and `η > 1`.
  (Example 1 lines 124–145 also write `H = ψ ∑_{i=0}^T η^i` alongside `∑_{i=1}^T η^i`.)
- **Counterexample**: `Papers.arxiv_2505_08559.exists_geom_supermartingale_violates_sub_cond`
  ([`DesignCounterexamples.lean`](Papers/arxiv_2505_08559/DesignCounterexamples.lean)).
- **Amended results**: `supermartingale_zetaProcess` and `supermartingale_zetaProcess_of_sub_le`
  ([`FiniteHorizon.lean`](Papers/arxiv_2505_08559/FiniteHorizon.lean)).

### 4. Finite-Horizon Covariance LMI `(14d)–(14e)`: Omitted `D` and Scalar `λ I`
- **Source**: Equations `(14d)`–`(14e)` (`sections_new/synthesis_new_v2.tex:200-204`).
- **Discrepancies**: The printed finite-horizon SDP constrains
  `fromBlocks (λ I) (Σ^{1/2}) ★ Ω ⪰ 0` and `β - δ - λ ≥ 0`:
  1. The disturbance input matrix `D` from `(1)` is omitted; the conditional second-moment bound
     requires `Tr(Dᵀ Ω⁻¹ D Σ) ≤ β - δ` with off-diagonal block `D Σ^{1/2}`.
  2. Using scalar `λ I` instead of a symmetric matrix slack `Λ` bounds the operator norm
     `‖(D Σ^{1/2})ᵀ Ω⁻¹ (D Σ^{1/2})‖_2 ≤ λ` rather than its trace when `dim(w) ≥ 2`, allowing
     `Tr(Dᵀ Ω⁻¹ D Σ) > β - δ` and violating `SatisfiesStochasticCBF`.
- **Counterexamples**: `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_covLMI_missing_D`
  (1D with `D = 2 I₁`, `Ω = 2 I₁`, `β = 3/4`, `δ = 1/4`, `λ = 1/2`) and
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_covLMI_fin_two`
  (2D Rademacher `IsDisturbanceLaw` with `D = I₂`, `Ω = 2 I₂`, `β = 3/4`, `δ = 1/4`, `λ = 1/2`) in
  [`DesignCounterexamples.lean`](Papers/arxiv_2505_08559/DesignCounterexamples.lean).
- **Formalized statement**: `IsFinHorizonFeasible` and `covLMI_iff_trace_le` in
  [`FiniteHorizon.lean`](Papers/arxiv_2505_08559/FiniteHorizon.lean), replacing `(λ, λ I)` by `Λ : Matrix ιw ιw ℝ` with
  `fromBlocks Λ (D Σ^{1/2})ᵀ (D Σ^{1/2}) Ω ⪰ 0` and `Tr(Λ) ≤ β - δ`.

### 5. Off-Diagonal LMI Block `(14f)` (and `(22)`): `Bᵀ Yᵀ` vs. `Yᵀ Bᵀ`
- **Source**: Equation `(14f)` (`sections_new/synthesis_new_v2.tex:206`) and
  Equation `(22)` (`sections_new/extensions.tex:120`).
- **Note**: Both blocks print `Ω Aᵀ + Bᵀ Yᵀ` instead of `Ω Aᵀ + Yᵀ Bᵀ` (`(A Ω + B Y)ᵀ`).
  For rectangular `B ∈ ℝ^{n×m}`, `Y ∈ ℝ^{m×n}` (`m ≠ n`), `Bᵀ Yᵀ` is non-conformable; even when
  `m = n`, `Bᵀ Yᵀ` misrepresents the closed-loop term `A + B Y Ω⁻¹`.
- **Counterexample**: `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_offdiag_lmi`
  ([`DesignCounterexamples.lean`](Papers/arxiv_2505_08559/DesignCounterexamples.lean)) constructs a 2D i.i.d. Rademacher
  system where `Bᵀ Yᵀ = 0` satisfies the printed LMI while `SatisfiesStochasticCBF` fails.
- **Amended definitions**: `IsFinHorizonFeasible` ([`FiniteHorizon.lean`](Papers/arxiv_2505_08559/FiniteHorizon.lean)) and
  `IsRepairedGelbrichLMI` ([`InputAndAmbiguity.lean`](Papers/arxiv_2505_08559/InputAndAmbiguity.lean)).

### 6. Finite-Horizon Initial-Set LMI `(14g)`: Rescaling `R / (1 - σ)`
- **Source**: Equation `(14g)` (`sections_new/synthesis_new_v2.tex:210`).
- **Note**: For `ℐ = {x : 1 - xᵀ R x ≥ σ} = {x : xᵀ R x ≤ 1 - σ}`, `(14g)` writes
  `fromBlocks (R / (1 - σ)) I I Ω ⪰ 0`, giving `Ω⁻¹ ≤ R / (1 - σ)`, which only guarantees
  `b(x₀) ≥ 0` on `ℐ` (instead of `b(x₀) ≥ σ` required in Theorem 3.7).
- **Counterexample**: `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_initLMI`
  ([`DesignCounterexamples.lean`](Papers/arxiv_2505_08559/DesignCounterexamples.lean)) exhibits a 1D `IsDisturbanceLaw`
  satisfying the printed `(14a)–(14h)` with `R / (1 - σ)` where `(1 - α)`-safety fails at `T = 1`
  both for every `η ∈ (1, 1 / (1 - β)]` and at `finHorizonOptAlpha`.
- **Formalized statement**: `IsFinHorizonFeasible` uses `0 ≤ Matrix.fromBlocks R 1 1 Ω`
  (`quadCBF_ge_of_fromBlocks_le` in [`FiniteHorizon.lean`](Papers/arxiv_2505_08559/FiniteHorizon.lean)).

### 7. Theorem 3.7 (`α₂(η)` Case Split) and Big-M Constraints `(15d)–(15e)`
- **Source**: Theorem 3.7 (`sections_new/synthesis_new_v2.tex:224-227`) and
  Equations `(15d)`–`(15e)` (`sections_new/synthesis_new_v2.tex:252-260`).
- **Discrepancies**:
  1. Theorem 3.7 writes `α₂(η)` whenever `δ ≥ 0`, omitting the fallback to `α₁(η)` on
     `1 < η < 1 / (1 - ψ)` noted in Example 1 (`synthesis_new_v2.tex:161`).
  2. Big-M constraints `(15d)–(15e)` write `θ₂ - θ₁ σ - αbar - θ₃ δ ≤ M(1 - z)` and
     `θ₄ + β - 1 - δ ≤ M z` alongside `δ ≥ -M(1 - z)` and `δ ≤ M z` (`z = 1` for `δ ≥ 0`, `z = 0`
     for `δ < 0`), swapping the relaxation multipliers `M z` and `M (1 - z)` on `(15d)–(15e)`.
     (Line 242 also writes `α` in `θ₄` for `αbar`, and Theorem 3.7 omits `R, σ` from `ℐ` and `a_j`.)
- **Counterexamples**: `Papers.arxiv_2505_08559.exists_counterexample_alpha2_without_fallback`
  ([`DesignCounterexamples.lean`](Papers/arxiv_2505_08559/DesignCounterexamples.lean)), and
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_bigM_unsound_neg` and
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_bigM_unsound_nonneg`
  ([`ExtensionCounterexamples.lean`](Papers/arxiv_2505_08559/ExtensionCounterexamples.lean)).
- **Amended results**: `finHorizonAlphaBound`, `finHorizon_convex_design`, `IsBigMFeasible`,
  `finHorizonOptAlpha_le_of_isBigMFeasible`, and `isFinHorizonSafe_of_isBigMFeasible`
  ([`FiniteHorizon.lean`](Papers/arxiv_2505_08559/FiniteHorizon.lean)).

### 8. Hausdorff Disturbance-Support Rescaling (§4.2 case i)
- **Source**: Section 4.2, case (i) (`sections_new/extensions.tex:80`).
- **Note**: For `x̃ = (1 + d) x`, the text states
  `xᵀ Ω⁻¹ x ≤ 1 ↔ x̃ᵀ Ω̃⁻¹ x̃ ≤ 1` with `Ω̃⁻¹ = (1 + d)² Ω⁻¹`.
  Correct scaling requires `Ω̃⁻¹ = (1 + d)⁻² Ω⁻¹` (equivalently `Ω̃ = (1 + d)² Ω`).
  Multiplying `Ω⁻¹` by `(1 + d)²` shrinks the ellipsoid and violates invariance under
  `𝒲̃ = closedBall 0 (1 + d)`.
- **Counterexample**: `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_hausdorff_rescaling`
  ([`ExtensionCounterexamples.lean`](Papers/arxiv_2505_08559/ExtensionCounterexamples.lean)).
- **Amended results**: `mem_quadraticEllipsoid_iff_smul_sq` and
  `isRobustInfHorizonSafe_inflated_of_infHorizonInvarianceLMI`
  ([`InputAndAmbiguity.lean`](Papers/arxiv_2505_08559/InputAndAmbiguity.lean)).

### 9. Proposition 4.3: Gelbrich Distributionally Robust LMI `(22)`
- **Source**: Proposition 4.3 and Equation `(22)` (`sections_new/extensions.tex:111-125`).
- **Discrepancies**: Constraint `(22)` exhibits four statement issues:
  1. `q₀ + γ(ρ - Tr(S)) + Tr(Z) ≤ 0` writes `ρ` instead of `ρ²` (`appendix_new2.tex:39` writes `ρ²`).
  2. Disturbance matrix `D` is omitted from `[γ I - Q, γ S^{1/2}; ★, Z]` (requiring `γ Dᵀ D` or
     explicit `D S^{1/2}` scaling as in `IsRepairedGelbrichLMI`).
  3. Imposing `q₀ ≥ 1 - β̃ + δ` and `q₀ I ⪰ fromBlocks (β̃ Ω) ... ★ Ω` forces
     `Ω ≤ q₀ I` (`q₀ > 0`), rendering the linear constraint `q₀ + γ(ρ - Tr(S)) + Tr(Z) ≤ 0`
     universally infeasible for all `Ω ≻ 0`, `S ⪰ 0`, `ρ ≥ 0` (whereas the dual in Appendix B
     couples `q₀ ≥ -M` via a slack scalar `t₀` in `(1 - β + δ - t₀)` rather than putting
     `q₀ I` over the entire block matrix).
  4. Uses `Bᵀ Yᵀ` in place of `Yᵀ Bᵀ`.
- **Counterexample**: `Papers.arxiv_2505_08559.unrepairedGelbrichLMI_infeasible`
  ([`ExtensionCounterexamples.lean`](Papers/arxiv_2505_08559/ExtensionCounterexamples.lean)) proves universal infeasibility
  of `(22)` in any nonempty finite dimension.
- **Amended results**: `IsRepairedGelbrichLMI`, `isGelbrichRobustCBF_iff_exists_isRepairedGelbrichLMI`,
  and `finHorizon_convex_design_opt_gelbrich` ([`InputAndAmbiguity.lean`](Papers/arxiv_2505_08559/InputAndAmbiguity.lean)).

### 10. Frobenius Covariance-Ball Robust LMI (Appendix B.2)
- **Source**: Appendix B.2, Frobenius-ball robust LMI (`sections_new/appendix_new2.tex:78-80`).
- **Note**: For `‖Σ^{1/2} - S^{1/2}‖_F ≤ ρ`, the printed LMI
  `fromBlocks ((λ - ν) I) S Sᵀ (Ω - ν I) ⪰ 0` with `ν ≥ ρ² / 2` omits the square root on `S`
  and writes `Ω - ν I` instead of `Ω - (ρ² / ν) I` (`ν > 0`).
- **Counterexample**: `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_frobenius_lmi`
  ([`InputAndAmbiguity.lean`](Papers/arxiv_2505_08559/InputAndAmbiguity.lean)) exhibits positive-definite `S = (1/16) I₁`,
  `Σ = (9/16) I₁`, `Ω = (1/2) I₁` with `λ = 1/2`, `ν = 1/8`, `ρ = 1/2` satisfying the printed LMI
  and Frobenius bound while `fromBlocks (λ I) Σ^{1/2} Σ^{1/2} Ω` fails positive semidefiniteness.
- **Amended results**: `frobenius_robust_lmi_of_repaired_lmi` and
  `satisfiesStochasticCBF_of_frobenius_sqrt_le` ([`InputAndAmbiguity.lean`](Papers/arxiv_2505_08559/InputAndAmbiguity.lean)).

### 11. Safety Filter Reformulated LMI `(25)`
- **Source**: Equation `(25)` (`sections_new/extensions.tex:409-425`).
- **Discrepancies**:
  1. The Schur block matrix prints `L + λ I` instead of `λ I - L` (`L = Dᵀ Ω⁻¹ D`).
  2. The scalar term prints `κ = xᵀ (Aᵀ Ω⁻¹ A - β Ω⁻¹) x + (β - 1)` instead of
     `κ = xᵀ (Aᵀ Ω⁻¹ A - (1 - β) Ω⁻¹) x - β`, which makes `(25)` both unsound and incomplete.
- **Counterexamples**: `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_safetyFilter_sign`,
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_safetyFilter_kappa_unsound`, and
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_safetyFilter_kappa_incomplete`
  ([`ExtensionCounterexamples.lean`](Papers/arxiv_2505_08559/ExtensionCounterexamples.lean)).
- **Amended results**: `IsSafetyFilterLMI` and `isSafetyFilterFeasible_iff_exists_lmi`
  ([`FilterAndGeneral.lean`](Papers/arxiv_2505_08559/FilterAndGeneral.lean)).

### 12. Example 2 Obstacle-Avoidance Set Identity (§4.4) and Algorithm 1 Step 2
- **Source**: Section 4.4, Example 2 (`sections_new/extensions.tex:444`) and
  Algorithm 1 Step 2, Problem `(26)` (`sections_new/extensions.tex:528-542`).
- **Discrepancies**:
  1. Example 2 (`extensions.tex:444`) writes `Ȳ ∪ (ℝⁿ ∖ ⋃_i 𝒪_i) = Ȳ ∖ ⋃_i 𝒪_i`, where `∪` should be `∩`.
  2. Algorithm 1 Step 2 (`extensions.tex:528-533`) leaves `σ_b` as a polynomial decision variable
     alongside `Ω'` (making `(26b)` bilinear/nonconvex unless `σ_b` is held fixed) and writes
     `Ω_k = Ω_{k-1}'⁻¹` on line 542 instead of `Ω_k = Ω_k'⁻¹`.
- **Counterexamples**: `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_obstacle_union`
  and `Papers.arxiv_2505_08559.exists_counterexample_alg1_step2_nonconvex_sigma_b`
  ([`ExtensionCounterexamples.lean`](Papers/arxiv_2505_08559/ExtensionCounterexamples.lean)).
- **Amended results**: `isSemialgebraic_sdiff_iUnion`, `IsAlg1Step2Feasible`,
  `isAlg1Step2Feasible_sound`, and `convex_setOf_isAlg1Step2Feasible`
  ([`FilterAndGeneral.lean`](Papers/arxiv_2505_08559/FilterAndGeneral.lean)).

### 13. Section 5 Example 1 (Inverted Pendulum): Stated `β = 0.8, δ = 0`
- **Source**: Section 5, Example 1 — Pendulum (`sections_new/simulations_new.tex:11-15`).
- **Note**: The example specifies solving Problem `(14)`
  for the linearized pendulum (`A = [[1, 0.01], [0.01, 1]]`, `B = [0, 0.01]ᵀ`, `D = I₂`,
  `Σ = diag(0.0075², 0.05²)`, safe box `[-π/6, π/6]²`) with `β = 0.8` and `δ = 0`. Under
  `β = 0.8` (`β̃ = 1 - β = 0.2`), the invariance LMI `(14f)` (`0.2 Ω ≥ ...`), covariance
  trace bound (`Tr(Ω⁻¹ Σ) ≤ 0.8`), and safe-set containment (`a_jᵀ Ω a_j ≤ 1`) are jointly
  infeasible for every `R, Ω ≻ 0` and `Y` (forcing `9/4 < Ω₁₁ ≤ (π/6)² < 4/9`). The reported
  `91%` empirical safety behavior aligns with interpreting `0.8` as `β̃ = 1 - β` (`β = 0.2`).
- **Counterexample**: `Papers.arxiv_2505_08559.pendulum_finHorizon_infeasible`
  ([`ExtensionCounterexamples.lean`](Papers/arxiv_2505_08559/ExtensionCounterexamples.lean)).

## Source & Attribution

- **Title**: *Synthesis of safety certificates for discrete-time uncertain systems via convex optimization*
- **Author(s)**: Marta Fochesato, Han Wang, Antonis Papachristodoulou, Paul Goulart
- **Copyright**: Copyright © 2025 Marta Fochesato, Han Wang, Antonis Papachristodoulou, Paul Goulart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08559 (`arXiv:2505.08559v1`); arXiv math.OC (2025), submitted `2025-05-13`, updated `2025-05-14`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical shared carriers**: Closed-loop trajectories, robust invariant sets, quadratic ellipsoids, supermartingales, Ville's maximal inequality, sub-Gaussian vector laws, covariance matrices, sum-of-squares certificates, semi-algebraic sets, log-det concavity, Hausdorff distance, and Gelbrich/Bures–Wasserstein ambiguity sets are stated directly on shared `Mathlib`, `TauCeti`, and `PaperLib` types, isolated inside `namespace Papers.arxiv_2505_08559`.
- **Formalized coverage & boundaries**:
  - Covers all compiled definitions, assumptions, lemmas, propositions, and theorems across **§§1.2–4.4** and **Appendices A–B**, together with the exact system definitions, polytopic safe-set characterizations, and feasibility/infeasibility witnesses for **§5 Examples 1–2**.
  - **Empirical simulations**: The Monte Carlo simulation campaigns and trajectory/sensitivity plots in §5 are empirical experiments outside the formal theorem scope.
  - **Algorithm 1 (§4.4)**: Formalizes soundness and convexity of the initialization subprogram, Step 1, and repaired Step 2 (Problem `(26)` with fixed `σ_b`, proving `0 ≺ Ω'` automatically when `𝒮` is bounded via `posDef_of_isSymm_isBounded_semiAlgebraicSet`). Global convergence of the alternating loop (claimed in prose without proof in §4.4) is not formalized, as the initialization problem need not satisfy `ℬ₀ ⊆ 𝒮` and Step 2 is nonconvex when `σ_b` varies jointly with `Ω'`.
  - **Amended statements & counterexamples**: Several LMI, martingale, rescaling, and case-split statements in §§3–5 exhibit statement discrepancies in `arXiv:2505.08559v1`. The main modules prove the corrected, mathematically sound versions, and `DesignCounterexamples.lean`, `ExtensionCounterexamples.lean`, `InputAndAmbiguity.lean`, and `InfiniteHorizon.lean` supply compiling genuine-carrier counterexamples to the unamended formulations; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Appendix | Module | Main Contents |
|:--- |:--- |:--- |
| §§1.2–2.2, §3 intro | [`Setup.lean`](Papers/arxiv_2505_08559/Setup.lean) | Supermartingales, Ville's inequality, polynomial S-lemma, closed-loop trajectories (`closedLoopTraj`), `disturbanceFiltration`, `IsDisturbanceLaw`, `disturbanceCov`, semi-algebraic/polytopic/ellipsoidal sets, `IsInfHorizonSafe`, `IsRobustInfHorizonSafe`, `IsFinHorizonSafe`, `quadCBF`, `linearFeedback`. |
| §3.1, App. A.1 | [`InfiniteHorizon.lean`](Papers/arxiv_2505_08559/InfiniteHorizon.lean) | `IsRobustInvariantStep`, `IsGlobalCBFDecay`, `infHorizonInvarianceLMI`, `IsInfHorizonFeasible`, joint convexity, volume/log-det equivalence, `convex_design_*`, `convex_design_max_volume`, global decay vs. invariance bounds, `exists_isInfHorizonFeasible_finTwo`. |
| §3.2, App. A.2–A.4 | [`FiniteHorizon.lean`](Papers/arxiv_2505_08559/FiniteHorizon.lean) | `SatisfiesStochasticCBF`, `L^p`/quadratic integrability, `zetaProcess`, `supermartingale_zetaProcess`, `villeThreshold`, `exitBoundAlpha1`/`2`, monotonicity & optimal `η★`, repaired `IsFinHorizonFeasible` & `covLMI_iff_trace_le`, `finHorizon_convex_design(_opt)`, repaired `IsBigMFeasible`. |
| §§4.1–4.2, App. B | [`InputAndAmbiguity.lean`](Papers/arxiv_2505_08559/InputAndAmbiguity.lean) | `polytopicInputSet`, `inputConstraintLMI`, `linfInputSet`, `l2BallInputSet`, finite-horizon input probability bounds, Hausdorff support inflation & rescaling (`mem_quadraticEllipsoid_iff_smul_sq`), `IsRepairedGelbrichLMI`, `IsGelbrichRobustCBF`, Bures–Frobenius robust LMIs. |
| — (shared library) | [`GaussianBuresQuadratic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/DistributionallyRobust/GaussianBuresQuadratic.lean) | Bures–Frobenius inequality (`Matrix.sqrt_gaussianWassersteinSq_le_frobenius`), Gelbrich balls (`ChanceConstrained.gelbrichCovBall`, `gelbrichMeanCovAmbiguitySet`), and conic-duality theorem `forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_exists_lmi`. |
| §§4.3–4.4, §5 | [`FilterAndGeneral.lean`](Papers/arxiv_2505_08559/FilterAndGeneral.lean) | `safetyFilterCost`, `optimalSafetyFilter`, repaired `IsSafetyFilterLMI` (`isSafetyFilterFeasible_iff_exists_lmi`), semi-algebraic obstacle avoidance (`isSemialgebraic_sdiff_iUnion`), SOS Gram-matrix equivalences, `IsGeneralSOSFeasible`, Algorithm 1 subprograms, Pendulum & Double Integrator systems/witnesses. |
| §3 formalization notes | [`DesignCounterexamples.lean`](Papers/arxiv_2505_08559/DesignCounterexamples.lean) | Genuine-carrier counterexamples for Theorem 3.3(3), Lemma 3.5(iii), covariance LMI `(14d)–(14e)`, off-diagonal `(14f)`, initial-set `(14g)`, and Theorem 3.7 `α₂` without fallback. |
| §§3.2, 4.2–4.4, 5 formalization notes | [`ExtensionCounterexamples.lean`](Papers/arxiv_2505_08559/ExtensionCounterexamples.lean) | Genuine-carrier counterexamples for big-M `(15d)–(15e)`, Hausdorff rescaling, Gelbrich LMI `(22)`, safety-filter `(25)`, Example 2 `∪` typo, Algorithm 1 Step 2 joint `(Ω', σ_b)` nonconvexity, and §5 Example 1 Pendulum (`β = 0.8, δ = 0`). |
| Umbrella export | [`arxiv_2505_08559.lean`](Papers/arxiv_2505_08559/) | Top-level public export of all seven paper modules. |
