# `arXiv:2505.21546v1` — *Image denoising as a conditional expectation*

**Authors**: Sajal Chakroborty, Suddhasattwa Das  
**Source**: [arXiv:2505.21546v1](https://arxiv.org/abs/2505.21546) (`arXiv:2505.21546v1`, `eess.IV`, May 2025)

## Overview & Case-2 Scope

While the probabilistic conditional-expectation framework (`eqn:scheme:1`, `eqn:odo89`, `eqn:scheme:2`), Hilbert-space Tikhonov regression (`eqn:scheme:4`), matrix solver (`algo:1`, `eqn:GM`), patch aggregation (`eqn:dpd9k`, `eqn:aed54g`, `algo:3`), and repaired kernel and convergence identities are mathematically sound and formalized with complete proofs, **six headline convergence and approximation claims in `arXiv:2505.21546v1` are irreparably false under their stated hypotheses**. Every refuted claim is formally disproved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with all standing assumptions (`A:1`–`A:5`) and local hypotheses intact, alongside unconditional non-vacuity witnesses (`Papers.arxiv_2505_21546.standingAssumptions_nonempty`, `Papers.arxiv_2505_21546.standingAssumptions_unitSquare_witness`, and `Papers.arxiv_2505_21546.isTikhonovMinimizer_witness`).

## Source & Attribution

- **Title**: *Image denoising as a conditional expectation*
- **Author(s)**: Sajal Chakroborty, Suddhasattwa Das
- **Copyright**: Copyright © 2025 Sajal Chakroborty, Suddhasattwa Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21546 (`arXiv:2505.21546v1`); arXiv eess.IV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

1. **Lemma 1 (`lem:scheme:6`, `main.tex:377–384`, `arXiv:2505.21546v1`)**: False even when `fbar ∈ ℋ` and at the exact limit measures `β = μ`, `ν = μ_X` because `A:1`–`A:5` impose no injectivity on the Markov operator `P^{μ_X}` (e.g., `p ≡ 1`), and weak convergence `β_n → μ` fails for unbounded `f(x, y) = fbar(x) + y` even with `markovGaussianKernel`. Disproved by `Papers.arxiv_2505_21546.refute_lem_scheme_6`, `Papers.arxiv_2505_21546.refute_lem_scheme_6_unsquared`, and `Papers.arxiv_2505_21546.refute_lem_scheme_6_weak_limit`.
2. **Equation `eqn:scheme:7` (`main.tex:552–554`, `arXiv:2505.21546v1`)**: False almost-sure uniform convergence `lim_{M → ∞} lim_{N → ∞, θ → 0⁺} ‖\hat{f}_{N,M,θ} - \bar{f}‖_{\sup} = 0` under `A:1`–`A:5` and `fbar ∈ ℋ`. Disproved by `Papers.arxiv_2505_21546.refute_eqn_scheme_7` and `Papers.arxiv_2505_21546.refute_eqn_scheme_7_grid`.
3. **Equation `eqn:def:err:1` (`main.tex:579–581, 586, 595`, `arXiv:2505.21546v1`)**: False noise-residual identity `\noise_β := (P̃^β - P̃^μ) f + (P^{β_X} - P^{μ_X}) fbar` (sign discrepancy on the second difference, introducing bias `2 (P^{β_X} - P^{μ_X}) fbar` even at zero noise). Disproved by `Papers.arxiv_2505_21546.refute_eqn_def_err_1`.
4. **Equation `eqn:approx:1` (`main.tex:604–610`, `arXiv:2505.21546v1`)**: False density claim `closure (⋃_N ℋ_N(ε₁)) = B(X)` (fails on discontinuous bounded functions for *every* continuous SPD kernel, and fails even on `C(X)` for non-universal continuous SPD kernels such as `nonUnivZeroMeanCosKernel`). Disproved by `Papers.arxiv_2505_21546.refute_eqn_approx_1_bounded` and `Papers.arxiv_2505_21546.refute_eqn_approx_1_continuous_nonuniversal`.
5. **Theorem 2 (`thm:2(i)–(iii)`, `main.tex:691–702`, `arXiv:2505.21546v1`)**: All three parts fail under `A:1`–`A:5` (non-universal SPD kernels refute `(i)`, non-injective Markov kernels refute `(ii)` under both error and norm readings, and omitted noise variance / `‖K^ν‖²` factors refute `(iii)` for i.i.d. `N(0, 100²)` noise). Disproved by `Papers.arxiv_2505_21546.refute_thm_2_part_i`, `Papers.arxiv_2505_21546.refute_thm_2_part_ii`, and `Papers.arxiv_2505_21546.refute_thm_2_part_iii`.
6. **Corollary 3 (`corr:3`, `main.tex:706–713`, `eqn:scheme:8`, `arXiv:2505.21546v1`)**: False uniform convergence `‖\hat{f}_{N,M,θ} - \bar{f}‖_{\sup X} < ε₁ + ε₂ + ε₃` for bounded grayscale images (and even under full `StandingAssumptions` `A:1`–`A:5`). Disproved by `Papers.arxiv_2505_21546.refute_corr_3_bounded` and `Papers.arxiv_2505_21546.refute_corr_3_standing`.

Downstream results not formalized (depend on refuted `lem:scheme:6`, `eqn:scheme:7`, `eqn:def:err:1`, `eqn:approx:1`, `thm:2`, `corr:3`): no conditional wrappers are proved for the refuted claims above; all sound upstream results and sharp repairs are proved unconditionally in `Kernels.lean` and `AlgorithmAndRegression.lean`, and all six refuted statements are explicitly disproved in `Refutations.lean` and `DiscreteRefutations.lean`.

---

## Formalization Notes

### 1. Mathematical Obstructions in Irreparably False Claims (Case 2)

1. **Operator Tikhonov Regression Limit (`lem:scheme:6`, `main.tex:377–384`, `arXiv:2505.21546v1`)**:
   - *Obstruction 1 (Non-injectivity of `P^{μ_X}`)*: Assumptions `A:1`–`A:5` place no injectivity or non-degeneracy condition on the Markov transition function `p`. For the continuous, strictly positive Markov kernel `p(x, x') ≡ 1` on `X = [0, 1]²` (`∫ p(x, x') dα(x') = 1` for every probability measure `α`), `P^{μ_X} g` is constant, so even at `β = μ` and `ν = μ_X` with `k(x, y) = exp(-‖x - y‖²)` and `fbar(x) = k(0, x) ∈ ℋ`, every `L²(μ_X)` minimizer `a` (under either squared or unsquared `L²(ν)` Tikhonov objective) is reflection-symmetric under `(1 - x₀, 1 - x₁)`, forcing `|(K^{μ_X} a)(z) - fbar(z)| ≥ 1/4` on `{ (0,0), (1,1) }` for every `θ > 0` (`Papers.arxiv_2505_21546.refute_lem_scheme_6`, `Papers.arxiv_2505_21546.refute_lem_scheme_6_unsquared`).
   - *Obstruction 2 (Unbounded integrand under weak convergence `β → μ`)*: Even for `p = markovGaussianKernel μ_X 1` (`eqn:def:GaussMrkv`) and centered Gaussian noise `N(0, 1)`, `f(x, y) = fbar(x) + y` is unbounded in `y`, so weak convergence `β_n → μ` in `ProbabilityMeasure (X × ℝ)` (via `β_n = (1 - (n+1)⁻¹) μ + (n+1)⁻¹ δ_{(0, n+1)}`) does not imply `P̃^{β_n} f → P̃^μ f` (`Papers.arxiv_2505_21546.refute_lem_scheme_6_weak_limit`).
2. **Discrete Estimator Limit (`eqn:scheme:7`, `main.tex:552–554`, `arXiv:2505.21546v1`)**:
   - Under `A:1`–`A:5` on `[0, 1]²` with `k(x, y) = exp(-‖x - y‖²)`, `fbar = k(0, ·) ∈ ℋ`, zero noise (`y_n = 0`), and `p ≡ 1`, reflection symmetry of `unitSquareDiagGrid` and of the 2D uniform `K × K` midpoint pixel grid `unitSquareGrid` (whose empirical average converges weakly to `uniformUnitSquare` via `tendsto_avg_unitSquareGrid`) forces `‖\hat{f}_{N, M, θ} - \bar{f}‖_{\sup} ≥ 1/4` for every `M ≥ 1`, `N ≥ 1`, and `θ > 0` (`Papers.arxiv_2505_21546.refute_eqn_scheme_7`, `Papers.arxiv_2505_21546.refute_eqn_scheme_7_grid`).
3. **Noise-Residual Identity (`eqn:def:err:1`, `main.tex:579–581, 586, 595`, `arXiv:2505.21546v1`)**:
   - Since `P̃^μ f = P^{μ_X} fbar` (`eqn:scheme:2`), `P̃^β f - P^{β_X} fbar = (P̃^β - P̃^μ) f - (P^{β_X} - P^{μ_X}) fbar` has a minus sign on `(P^{β_X} - P^{μ_X}) fbar`. The plus sign in `eqn:def:err:1` adds bias `2 (P^{β_X} - P^{μ_X}) fbar`, evaluating to `1` at zero noise with `fbar = exampleSinusoid π`, `p ≡ 1`, and `β = δ_{(0, 0)}` while `eqn:def:err:2` and `eqn:def:err:7` equal `0` (`Papers.arxiv_2505_21546.refute_eqn_def_err_1`; repaired empirical identity proved in `Papers.arxiv_2505_21546.empirical_markovExtendedOp_eq_add_noiseResidual`).
4. **Density of `⋃_N ℋ_N(ε₁)` in `B(X)` (`eqn:approx:1`, `main.tex:604–610`, `arXiv:2505.21546v1`)**:
   - Every element of `ℋ_N` is continuous (`A:5`), so `closure (⋃_N ℋ_N(1/8))` cannot contain the bounded discontinuous edge indicator `1_{x₀ = 0}` on `[0, 1]²` for *any* continuous SPD kernel (`Papers.arxiv_2505_21546.refute_eqn_approx_1_bounded`). Moreover, `A:5` does not imply universality: `nonUnivZeroMeanCosKernel` is continuous, symmetric, and strictly positive definite on `[0, 1]²` with zero `uniformUnitSquare`-mean per section, so `1 ∉ closure (⋃_N ℋ_N(1/4))` (`Papers.arxiv_2505_21546.refute_eqn_approx_1_continuous_nonuniversal`).
5. **Theorem 2 (`thm:2(i)–(iii)`, `main.tex:691–702`, `arXiv:2505.21546v1`)**:
   - `(i)` fails under `A:1`–`A:5` for `k = nonUnivZeroMeanCosKernel` and `fbar ≡ 1` (`Papers.arxiv_2505_21546.refute_thm_2_part_i`); `(ii)` fails for `k = gaussianKernel 1`, `p ≡ 1`, `M = 2`, `x' = [(0,0), (1,1)]`, `abar = [1, 0]` (`Papers.arxiv_2505_21546.refute_thm_2_part_ii`); `(iii)` omits noise variance `σ²` and `‖K^ν‖²` in `(θ N^{1/2} ε₄^{1/2})⁻¹`, failing for `Y_n ~ N(0, 100²)` and `ε₄ = 1/4` (`Papers.arxiv_2505_21546.refute_thm_2_part_iii`).
6. **Corollary 3 (`corr:3`, `main.tex:706–713`, `eqn:scheme:8`, `arXiv:2505.21546v1`)**:
   - Fails for bounded discontinuous `edgeIndicatorFn` even with `gaussianKernel 1` (`Papers.arxiv_2505_21546.refute_corr_3_bounded`) and under full `StandingAssumptions` with `nonUnivZeroMeanCosKernel` and `fbar ≡ 1` (`Papers.arxiv_2505_21546.refute_corr_3_standing`).

### 2. Local Repairs and Notational Discrepancies (Case 1 — Proved in Lean)

1. **Symmetrization weight inversion (`main.tex:754`)**: By `eqn:symm` (`main.tex:745`), `k_{diff}(x, y) = ρ(x)⁻¹ k̃_{diff}(x, y) ρ(y)`, so `ran K^μ_{diff} = ran (M_{ρ⁻¹} ∘ K̃^μ_{diff})` (`range_diffusionKernel_eq_inv_symmWeight`, `range_diffusionKernel_subtype_eq_inv_symmWeight`), whereas literal `M_ρ` fails on a 2-point measure on `[0, 1]²` (`not_range_diffusionKernel_eq_symmWeight_main_tex_754`).
2. **Left-degree integrand variable (`main.tex:738`)**: Literal `\deg_l(x) := ∫_X k_{Gauss, δ₂}(x, y) \deg_r(x)⁻¹ dμ(y)` collapses identically to `1` (`literalLeftDegree_eq_one`); both `literalLeftDegree` and the Coifman–Lafon `leftDegree` (`\deg_r(y)⁻¹`) are formalized in `Kernels.lean`.
3. **Matrix transpose and pre-smoothing factor in `eqn:scheme:5` (`main.tex:537–543, 548`)**: Normal equations `(Kᵀ Pᵀ P K + θ I) a = Kᵀ Pᵀ zhat` are proved in `algo1Coeffs_normalEq`, with explicit counterexamples to the untransposed second `K^ν` (`scheme5_missing_transpose_counterexample`) and pre-smoothing substitution (`algo1_vs_scheme5_presmoothing_counterexample`).
4. **Adjoint kernel `b^{β_X}_{δ₃}` variable order (`main.tex:655, 667`)**: Repaired adjoint kernel `∫_X p(x, z) p(x, x') dβ_X(x)` is proved in `adjoint_noiseResidual_eq_bKernelRepaired` alongside a 2-point counterexample for non-symmetric `p` (`bKernelLiteral_ne_repaired`).
5. **Bandwidth formula sign in `algo:2` and `algo:3` (`main.tex:516, 777`)**: For `0 < ε_{zero} < 1`, `R² / log(ε_{zero}) < 0` (`algo2BandwidthLiteral_neg`), whereas the repaired positive bandwidth `-R² / log(ε_{zero}) = R² / log(ε_{zero}⁻¹) > 0` (`algo2BandwidthRepaired_pos`) satisfies `gaussianKernel δ x y = ε_{zero}` at `dist x y = R` (`gaussianKernel_algo2BandwidthRepaired`).
6. **Chebyshev tail bound constants (`main.tex:679–686`, `eqn:def:err:6`)**: Variance-explicit Markov/Chebyshev inequalities are proved in `chebyshev_tail_prob_bound_eqn_def_err_6`, `chebyshev_strict_tail_prob_bound_eqn_def_err_6`, and `chebyshev_compl_prob_bound_eqn_def_err_6`.
7. **Minor notational discrepancies**: `main.tex:378` (`ν` on `Y` vs. intended `X`), `main.tex:401` (`β_X` projection vs. `δ_{x_n}`), `main.tex:415, 417` (duplicate `θ` parameter in `algo:1`), `main.tex:700` (`N_0 > N_0 ∈ ℕ` vs. `N_0 ∈ ℕ`), and `main.tex:806` (`N(0, σ)` variance parameter `v : ℝ≥0` in `gaussianNoiseKernel`).

---

## Module Overview

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2505_21546/Defs.lean) | Planar domain `unitSquare` (`[0, 1]²`), standing assumptions (`A:1`–`A:5`), `noisyImage`, disintegrated `jointMeasure`, `noisySamples`, benchmark models, and joint non-vacuity witness `standingAssumptions_nonempty`. |
| [ConditionalBridge.lean](Papers/arxiv_2505_21546/ConditionalBridge.lean) | Trivial extensions (`eqn:odo89`), conditional expectation identity `condExp_noisyImage_ae` (`eqn:scheme:1`), kernel integral bridge `markovExtendedOp_noisyImage_eq` (`eqn:scheme:2`), equidistribution, and empirical formulas. |
| [Kernels.lean](Papers/arxiv_2505_21546/Kernels.lean) | Gaussian kernel (`eqn:def:GaussK`), Markov-normalized Gaussian kernel (`eqn:def:GaussMrkv`), diffusion & symmetrized diffusion kernels (`eqn:def:kdiff`, `eqn:symm`), repaired range identity `M_{ρ⁻¹}`, and 2-point counterexample to literal `M_ρ`. |
| [CounterexampleKernels.lean](Papers/arxiv_2505_21546/CounterexampleKernels.lean) | Explicit continuous symmetric strictly positive definite kernel `nonUnivZeroMeanCosKernel` on `[0, 1]²` with zero spatial integral per section (`exists_one_sub_span_ge_one`). |
| [AlgorithmAndRegression.lean](Papers/arxiv_2505_21546/AlgorithmAndRegression.lean) | Operator Tikhonov regression (`eqn:def:ridge`, `eqn:scheme:4`), matrix `algo:1` (`eqn:GM`, `eqn:scheme:5`), signal–noise decompositions (`eqn:def:err:2`–`eqn:def:err:4`, `eqn:def:err:7`), patch partition (`eqn:dpd9k`, `eqn:aed54g`, `algo:3`), repaired `eqn:def:err:5` & Chebyshev bounds (`eqn:def:err:6`), and bandwidth sign repair (`algo:2`). |
| [Refutations.lean](Papers/arxiv_2505_21546/Refutations.lean) | Unconditional refutations under `StandingAssumptions` of continuum claims `eqn:def:err:1`, `eqn:approx:1`, and `lem:scheme:6`, plus `IsTikhonovMinimizer` non-vacuity witness. |
| [DiscreteRefutations.lean](Papers/arxiv_2505_21546/DiscreteRefutations.lean) | Unconditional refutations under `StandingAssumptions` of discrete convergence claims `eqn:scheme:7`, `thm:2(i)–(iii)`, and `corr:3`. |
| [../arxiv-2505.21546.lean](Papers/arxiv_2505_21546/) | Root umbrella importing all seven modules. |
