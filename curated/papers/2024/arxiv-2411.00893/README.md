# Blind Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown Kernels

Formalization of `arXiv:2411.00893v1` (compiled source: `SBD.tex`) in
Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms. All mathematical definitions, lemmas, propositions, optimization
theories, and algorithmic fixed-point recovery guarantees from Sections 2–5 are formalized
faithfully inside `namespace Papers.arxiv_2411_00893`, together with machine-checked disproofs
and sharp repairs for four technical discrepancies logged in
[Formalization Notes](#formalization-notes). (The hardware multi-path and light-in-flight plots/tables in Section 5 are
empirical apparatus measurements; Section 5's mathematical MSE, PSNR, and inter-object depth
separation quantities are formalized.)

## Source & Attribution

- **Title**: *Blind Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with Unknown Kernels*
- **Author(s)**: Ruiming Guo, Ayush Bhandari
- **Copyright**: Copyright © 2024 Ruiming Guo, Ayush Bhandari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00893 (`arXiv:2411.00893v1`); SIAM Journal on Imaging Sciences, October 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Root export module: [Papers/arxiv_2411_00893.lean](Papers/arxiv_2411_00893/).

1. [`Defs.lean`](Papers/arxiv_2411_00893/Defs.lean): Roots of unity (`xi`), DFT/Vandermonde matrices (`wMat`, `vMat`),
   circular convolution (`circConv`), Gram matrix (`gramMatrix`), `mse`/`psnr`, continuous ToF
   image formation (`irfKernel`, `srfSignal`, `tofSamples`, `tofSampleVec`), Laplace and Fourier
   series predicates (`laplaceTransform`, `fourierSeriesCoeff`, `HasBandlimitedFourierSeries`,
   `HasOneSidedFourierSeries`), Strang–Fix conditions (`HasExpPolyReprod`, `HasFiniteExpReprod`,
   `SatisfiesStrangFixLaplace`, `expMoments`), rational spike models (`pronyNodes`, `qPolyOfNodes`,
   `pPolyOfNodes`, `rationalSpikeModel`, `modulatedRationalSpikeModel`), and P1/P2 optimization blocks
   (`globalObjective`, `p1InitialEstimate`, `p1Residual`, `invDiagMat`, `p1MatA`, `p1MatB`,
   `p1MatC`, `kktMatrix`, `kktRhs`, `parsevalInner`, `residueAmplitude`, `p2LeastSquaresUpdate`,
   `initKernelEstimate`, `stoppingCriterion`).
2. [`PronyRecovery.lean`](Papers/arxiv_2411_00893/PronyRecovery.lean): Known-kernel sparse recovery (`thm:annihilation
   filter`, `\eqref{eq:kernel reproduction}`, `\eqref{eq:h filter}`, `\eqref{eq:annihilation}`):
   `expMoments_eq_pronyMoment`, `pronyFilterCoeffs`, `pronyFilterEval_eq_prod`,
   `annihilation_filter_conv_eq_zero`, `pronyNodes_and_weights_unique_of_moments`,
   `prop_annihilation_filter_recovery`, `unique_tofParams_of_expMoments_eq`, and the explicit real
   $C^1$ compact-support 3rd-order exponential B-spline witness `prop_annihilation_filter_nonvacuous`.
3. [`StrangFix.lean`](Papers/arxiv_2411_00893/StrangFix.lean): Image-formation convolution associativity
   (`srfSignal_irfKernel_eq`), Fourier decay and approximate Strang–Fix bounds
   (`fourierSeriesCoeff_deriv_bound`, `fourierSeriesCoeff_tendsto_zero`,
   `laplaceTransform_fourier_eq`, `laplaceTransform_fourier_eq_and_bound`,
   `laplaceTransform_fourier_tendsto_zero`, `laplace_fourier_literal_bound_counterexample`,
   `laplace_fourier_literal_bound_false`, `satisfiesStrangFixLaplace_one_iff_fourier`), disproofs
   of the literal Lemma 1 statements (`lemma_moment_decomp_compact_support_false`,
   `lemma_moment_decomp_wmat_false`, `lemma_moment_decomp_nonunique_of_lt`), and sharp periodic
   repairs (`moment_matrix_eq_of_periodic_reprod`, `canonicalMomentMatrix_*`,
   `strangFix_lemma1_nonvacuous`).
4. [`SignalModel.lean`](Papers/arxiv_2411_00893/SignalModel.lean): Continuous-to-discrete Fourier bridge (`dftVec_circConv_eq_mul`,
   `vMat_mul_wMat`, `wMat_mul_vMat`, `circulant_dft_diag`, `dftVec_bandlimited_eq`,
   `dftVec_oneSided_eq`), counterexample and refutation of the unmodulated bandlimited signal model
   (`prop_signal_model_counterexample`, `not_prop_signal_model`), sharp one-sided and modulated
   Nyquist repairs (`signal_model_one_sided_eq`, `signal_model_nyquist_modulated_eq`), partial-fraction
   and Prony filter identities (`rationalSpikeModel_eq_eval_div`,
   `modulatedRationalSpikeModel_eq_eval_div`, `qPolyOfNodes_eval_inv_eq_pronyFilterEval_coeffs`),
   and `signal_model_real_nonvacuous`.
5. [`Optimization.lean`](Papers/arxiv_2411_00893/Optimization.lean): Global objective properties (`globalObjective_eq_zero_iff`,
   `globalObjective_eq_mul_mse`, `circConv_comm`), `mse`/`psnr` theorems (`mse_eq_zero_iff`,
   `psnr_antitone_mse`, `psnr_smul`), P1 linearization and least-squares initialization
   (`p1Linear_eq_ratio_of_self`, `p1InitialEstimate_isLeastSquares`), Parseval circle normalization
   (`parsevalInner_eq_dotProduct`), KKT saddle-point optimality (`isUnit_kktMatrix_iff`,
   `kkt_unique_minimizer`, `p1_kkt_optimality`), residue amplitude (`residueAmplitude_eq`,
   `residueAmplitude_smul`), principal-branch delay counterexample (`delay_log_estimate_false`) and
   wrapped repair (`delayFromNode_pronyNodes`), P2 least-squares optimality
   (`p2LeastSquaresUpdate_isLeastSquares`, `p2LeastSquaresUpdate_singular_counterexample`), and
   `optimization_nonvacuous`.
6. [`Algorithm.lean`](Papers/arxiv_2411_00893/Algorithm.lean): Physical depth-delay conversion (`depthFromDelay`,
   `delayFromDepth`, `depthSeparation_eq_abs_sub`), DFT Parseval identity (`sum_norm_sq_dftVec`) and
   random-phase initialization (`initKernelComplex_energy_eq`, `initKernelEstimate_energy_le`,
   `initKernelEstimate_zero_phase`, `initKernelEstimate_hermitian_phase`), Algorithm 1
   (`BlindToFState`, `runP1Inner`, `p2OuterStep`, `runBlindToFOp`, `runBlindToF`) with termination
   soundness and descent (`runP1Inner_terminated_spec`, `p2OuterStep_descent`,
   `runBlindToF_terminates_after_p2`), and exact fixed-point recovery guarantees
   (`blindToF_oneSided_fixed_point_recovery`, `blindToF_bandlimited_fixed_point_recovery`).
7. [`BlindToFWitness.lean`](Papers/arxiv_2411_00893/BlindToFWitness.lean): KKT saddle-point invertibility criterion
   (`kktMatrix_isUnit_of_one_spike_three`) and the end-to-end physical non-vacuity witness
   (`algorithm_end_to_end_nonvacuous`, `N = 3`, `K = 1`, `L = 1`, smooth real cosine kernel,
   off-grid delay at `τ / 2`, zero-phase initialization, and zero-MSE Algorithm 1 termination).

## Canonical Upstream Carriers Used

* `Mathlib`: `AddCircle`, `fourier`, `fourierCoeffOn`, `fourierCoeffOn_of_hasDerivAt`,
  `MeasureTheory.convolution`, `Matrix.circulant`, `Matrix.vandermonde`, `Matrix.fromBlocks`,
  `Complex.log`, `Real.logb`, `EuclideanSpace`.
* `PaperLib`: `PaperLib.NumericalAnalysis.Prony.Basic` (`pronyMoment`, `pronyPoly`,
  `hankelMatrix`, `neg_inv_hankelMatrix_mulVec_pronyMoment`, `pronyMoment_eq_of_hankel_mulVec`) and
  `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` (`Matrix.IsLeastSquaresSol`,
  `Matrix.isLeastSquaresSol_iff_normal_mulVec`).

## Verification

Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_00893'
lake exe axioms --module 'Papers.arxiv_2411_00893'
```

## Formalization Notes

During formalization of *Blind Time-of-Flight Imaging: Sparse Deconvolution on the Continuum with
Unknown Kernels* by Ruiming Guo and Ayush Bhandari (`arXiv:2411.00893v1`, SIAM Journal on Imaging
Sciences, October 2024), four technical discrepancies were identified in the compiled LaTeX
manuscript (`SBD.tex`). Each is documented below alongside a
machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and a sharp repaired formulation used downstream.

---

### 1. Compact Support vs. Periodic Reproduction and Matrix Formula in Lemma 1 (`lemma:moment decomposition`)

* **Source location**: `SBD.tex:372-421`, `\eqref{eq:C formula}` (`U = (1/N) diag(φ̂)^{-1} W_M^N`),
  `\eqref{eq:C property}`, `\eqref{eq:period}`, and `\eqref{eq:moment relation}` (`arXiv:2411.00893v1`).
* **Discrepancies**:
  1. **Compact-support vs. periodic boundary wrapping**: The statement assumes
     `φ(t) = 0` outside `[0, τ)`, while the proof (`\eqref{eq:period}`, `SBD.tex:397-398`) shifts
     `φ(t - nT)` over `[0, τ)` using `τ`-periodicity. If `φ` literally vanishes outside `[0, τ)`,
     then for `t ∈ [(N - 1/2)T, τ)` and every `n ∈ {0, …, N - 1}`, `t - nT ≥ -((N - 1/2)T)` so
     `φ̄(t - nT) = φ(nT - t) = 0` whenever `t > nT`, causing the finite sum `∑ μ_{m,n} φ̄(t - nT)`
     to vanish and contradicting `e^{-ν_m t / T} ≠ 0`.
  2. **Incorrect factor `(W_M^N)` vs. `(W_N^M)ᵀ` in `\eqref{eq:C formula}`**: With `W_N^M[n, m] =
     ξ_N^{-nm}`, the matrix equation `U V_N^M diag(φ̂) = (1/N) I_M` (`SBD.tex:408`) requires
     `U = (1/N) diag(φ̂)^{-1} (W_N^M)ᵀ`, whose entries are `(1/N) φ̂[m]^{-1} ξ_N^{-mn}`. The
     stated `(1/N) diag(φ̂)^{-1} W_M^N` instead uses `ξ_M^{-mn}` (`M`-th roots of unity rather than
     `N`-th roots of unity), which fails both the matrix equation and exponential reproduction
     whenever `M ≠ N` (even in the generic regime `2K ≤ M < N`).
  3. **Non-uniqueness for `M < N`**: When `M < N`, `U` is underdetermined (`(W_N^M)ᵀ` has a
     nontrivial right-annihilator in the frequency complement), so additional reproducing matrices
     exist unless `M = N`.
* **Formal disproofs & sharp repairs** (`Papers/arxiv_2411_00893/StrangFix.lean`):
  * Disproofs: `Papers.arxiv_2411_00893.lemma_moment_decomp_compact_support_false`,
    `Papers.arxiv_2411_00893.lemma_moment_decomp_wmat_false`, and
    `Papers.arxiv_2411_00893.lemma_moment_decomp_nonunique_of_lt`.
  * Sharp repairs: `Papers.arxiv_2411_00893.moment_matrix_eq_of_periodic_reprod`,
    `Papers.arxiv_2411_00893.canonicalMomentMatrix`,
    `Papers.arxiv_2411_00893.canonicalMomentMatrix_mul_eq_one`,
    `Papers.arxiv_2411_00893.canonicalMomentMatrix_unique_of_eq`,
    `Papers.arxiv_2411_00893.canonicalMomentMatrix_reproduces`, and
    `Papers.arxiv_2411_00893.strangFix_lemma1_nonvacuous`.

---

### 2. Missing `τ` Factor in the Laplace–Fourier Decay Bound

* **Source location**: `SBD.tex:368` (`arXiv:2411.00893v1`).
* **Discrepancy**: The manuscript states that `|φ̂[m]| ≈ 0` implies `|ℒ_φ(2π i m / τ)| ≈ 0` with an
  error bounded by `τ / |2Mπ| ‖φ'‖_∞`. Because the Fourier series coefficient
  `φ̂[m] = (1/τ) ∫_0^τ φ(t) e^{-2π i m t / τ} dt` includes the `1/τ` normalization whereas the
  Laplace transform `ℒ_φ(s) = ∫_0^∞ φ(t) e^{-st} dt` does not, for kernels supported on `[0, τ]`
  one has `ℒ_φ(2π i m / τ) = τ φ̂[m]`, so the corresponding Laplace decay bound scales as
  `(τ^2 / |2Mπ|) ‖φ'‖_∞` (carrying `τ^2` rather than `τ`).
* **Formal disproofs & sharp identities/bounds** (`Papers/arxiv_2411_00893/StrangFix.lean`):
  * Disproofs: `Papers.arxiv_2411_00893.laplace_fourier_literal_bound_counterexample` and
    `Papers.arxiv_2411_00893.laplace_fourier_literal_bound_false`.
  * Sharp identities and bounds: `Papers.arxiv_2411_00893.laplaceTransform_fourier_eq`,
    `Papers.arxiv_2411_00893.laplaceTransform_fourier_eq_and_bound`, and
    `Papers.arxiv_2411_00893.laplaceTransform_fourier_tendsto_zero`.

---

### 3. DFT Scaling and Negative-Frequency Aliasing in Proposition 2 (`thm:signal model`)

* **Source location**: `SBD.tex:446-515`, `thm:signal model`, `\eqref{eq:circ model}`, `\eqref{eq:bh}`,
  and `\eqref{eq:DFT model}` (`arXiv:2411.00893v1`).
* **Discrepancies**:
  1. **DFT vs. Fourier series scaling (`N` vs. `τ`)**: `\eqref{eq:bh}` writes `φ̃[l] = τ φ̂[l]`,
     whereas substituting `\eqref{eq:LP}` with `N` uniform samples `nT` yields `φ̃[l] = N φ̂[l]` (the
     factor `τ = N T` cancels `1/T` only up to `N`).
  2. **Negative-frequency aliasing in unmodulated `\eqref{eq:circ model}`**: For any non-trivial
     real bandlimited kernel (`φ̂[-l] = conj(φ̂[l]) ≠ 0` for some `1 ≤ l ≤ L`), the negative Fourier
     modes `m ∈ [-L, -1]` alias onto DFT indices `N + m` (carrying phases `u_k^m = u_k^{l - N}`
     rather than `u_k^l`). Because the unmodulated rational spike vector `rationalSpikeModel` has
     DFT coefficients `∑ Γ_k u_k^l` for `l ∈ {0, …, N - 1}`, unmodulated `\eqref{eq:circ model}`
     fails even for smooth real cosine kernels under Nyquist sampling `2L + 1 ≤ N`.
* **Formal disproofs & sharp repairs** (`Papers/arxiv_2411_00893/SignalModel.lean` and `Algorithm.lean`):
  * Counterexamples and disproof: `Papers.arxiv_2411_00893.prop_signal_model_counterexample_at_zero`,
    `Papers.arxiv_2411_00893.prop_signal_model_counterexample`, and
    `Papers.arxiv_2411_00893.not_prop_signal_model`.
  * Sharp repairs: `Papers.arxiv_2411_00893.dftVec_bandlimited_eq`,
    `Papers.arxiv_2411_00893.dftVec_oneSided_eq`,
    `Papers.arxiv_2411_00893.signal_model_one_sided_eq` (exact for one-sided spectra on
    `{0, …, N - 1}`), `Papers.arxiv_2411_00893.signal_model_nyquist_modulated_eq` (frequency-centered
    rational spike model over `{-M, …, N - 1 - M}` covering `[-L, L]`),
    `Papers.arxiv_2411_00893.signal_model_real_nonvacuous`, and
    `Papers.arxiv_2411_00893.demodulated_signal_model_eq`.

---

### 4. Principal-Branch Logarithm Cut in Delay Estimation (`\eqref{eq:parameter estimates}`)

* **Source location**: `SBD.tex:577-580`, `\eqref{eq:parameter estimates}` (`arXiv:2411.00893v1`).
* **Discrepancy**: Extracting delays via `τ_k = -(τ / 2π) Im(log u_k)` from
  `u_k = exp(-2π i τ_k / τ)` using the principal complex logarithm branch `Im(log z) ∈ (-π, π]`
  returns `τ_k - τ` whenever `τ_k ∈ [τ/2, τ)` instead of `τ_k ∈ [0, τ)`.
* **Formal disproofs & sharp repair** (`Papers/arxiv_2411_00893/Optimization.lean`):
  * Disproofs: `Papers.arxiv_2411_00893.delay_log_estimate_false` and
    `Papers.arxiv_2411_00893.delay_log_estimate_counterexample` (alongside
    `Papers.arxiv_2411_00893.delay_log_estimate_half_interval` on `(-τ/2, τ/2)`).
  * Sharp repair: `Papers.arxiv_2411_00893.delayFromNode` (wrapping negative branch values by `+ τ`)
    and `Papers.arxiv_2411_00893.delayFromNode_pronyNodes`.
