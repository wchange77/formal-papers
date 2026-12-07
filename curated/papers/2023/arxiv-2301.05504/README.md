# Combining Dynamic Mode Decomposition with Ensemble Kalman Filtering for Tracking and Forecasting

Formalization in Lean 4 of:

> Stephen A. Falconer, David J. B. Lloyd, and Naratip Santitissadeekorn,
> *Combining Dynamic Mode Decomposition with Ensemble Kalman Filtering for Tracking and Forecasting*,
> *Physica D: Nonlinear Phenomena* (2023), DOI `10.1016/j.physd.2023.133741`, `arXiv:2301.05504v1`.

- **Compiled source**: `dave_template.tex` (lines 1–924; `NOTICE` date `2023-01-13`, `arXiv:2301.05504v1`).
- **Umbrella target**: `Papers.arxiv_2301_05504` (`Papers/arxiv_2301_05504.lean`), namespace `Papers.arxiv_2301_05504`.

## Source & Attribution

- **Title**: *Combining Dynamic Mode Decomposition with Ensemble Kalman Filtering for Tracking and Forecasting*
- **Author(s)**: Stephen A Falconer, David J. B. Lloyd, Naratip Santitissadeekorn
- **Copyright**: Copyright © 2023 Stephen A Falconer, David J. B. Lloyd, Naratip Santitissadeekorn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.05504 (`arXiv:2301.05504v1`); DOI: https://doi.org/10.1016/j.physd.2023.133741; arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, algebraic and analytic property, probabilistic filter identity, and error/baseline construction across Sections 2–4 of `dave_template.tex` (`arXiv:2301.05504v1`) is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three statement discrepancies identified in the compiled source (relating to forecast exponent indexing at Equations (2.12) and (2.22), non-injectivity of Equation (2.25) on negative real and repeated conjugate spectra, and complex vs. real matrix ambient spaces at Equation (2.28)) are documented with compiling Lean counterexamples and repaired formulations in [Formalization Notes](#formalization-notes).

Empirical Monte Carlo simulations (`1000` random draws), figure trajectories, CDC ILINet datasets (2003–2018), and reported numerical evaluation tables (Tables 1–2) are computational experiments rather than mathematical theorems; they are not included as data tables, while all underlying mathematical definitions, update equations, and scoring metrics (including batch TDMD as a mathematical model for footnote 1's Streaming TDMD proxy, particle-filter ESS resampling, Gaussian KDE historical baselines, and FluSight metrics) are formalized in full.

## Module Structure

| Paper Section | Lean Module | Mathematical Content |
| :--- | :--- | :--- |
| Section 2.1 (lines 146–240) | [`DynamicModeDecomposition.lean`](Papers/arxiv_2301_05504/DynamicModeDecomposition.lean) | Snapshot matrices (`X`, `X'`), exact DMD Frobenius optimality, rank-`r` Eckart–Young truncation, compact SVD pseudoinverse, reduced/truncated operators, exact DMD modes, linear consistency, mode amplitudes, and repaired trajectory forecast (`k - 1` shift). |
| Section 2.1 & 2.1.1 (lines 220, 242–266) | [`HankelDMD.lean`](Papers/arxiv_2301_05504/HankelDMD.lean) | Converse exact-DMD nonzero eigenvalue equivalence, Hankel time-delay embeddings (`h(x_k) ∈ ℝ^{dn}`), head projections, block-shift identities, and Kronecker block-diagonal operator lifting (`1_d ⊗ₖ A`). |
| Sections 1, 2.1.2, 3.1, 3.3, 4.2, 4.4 (lines 126, 267–269, 515, 650, 759, 873–898) | [`IterativeAndTotalDMD.lean`](Papers/arxiv_2301_05504/IterativeAndTotalDMD.lean) | Total DMD (augmented SVD `[X; X']` and Penrose right-isometry identity), Windowed DMD/TDMD, exponentially weighted Online DMD with Sherman–Morrison rank-1 updates, and cumulative SVD variance ratio. |
| Section 2.2 (lines 271–330) | [`EnsembleKalmanFilter.lean`](Papers/arxiv_2301_05504/EnsembleKalmanFilter.lean) | Stochastic EnKF forecast/perturbed-observation/innovation/analysis steps, strict determinant positivity of `H P̂ Hᵀ + R`, empirical mean and covariance decompositions, and exact posterior mean/covariance unbiasedness under uncorrelated $L^2$ and i.i.d. Gaussian perturbations. |
| Section 2.3 & 3.1–3.2 (lines 332–474, 587, 614) | [`DMDEnKF.lean`](Papers/arxiv_2301_05504/DMDEnKF.lean) | Polar representation, repaired involution encoding (`σ`, `sgn`) and Note 2 non-injectivity counterexamples, conjugate-paired real-state preservation (`Φ Λ^p Φ⁺ ∈ ℝ^{n×n}`), augmented joint state-parameter vectors, spin-up and process covariance matrices, Note 3 complex `Λ_{z_k}` counterexample, DMDEnKF and Hankel-DMDEnKF updates/forecasts, block cross-covariance parameter update law, and real-eigenvalue spectral trapping. |
| Sections 3.1, 3.3, 4.2, 4.4 (lines 478–525, 620–640, 748–757, 849–850) | [`SyntheticAndILIMetrics.lean`](Papers/arxiv_2301_05504/SyntheticAndILIMetrics.lean) | Time-varying 2D `SO(2)` rotation system (`rotMat2`), linear 500-step angle schedule, complex modal diagonalization, Perron–Frobenius normalized 3-class pandemic model (`pandemicNormMatrix`) with subcritical decay and supercritical growth, ILI positivity-preserving log-shift bijection, MSE, and FluSight log score. |
| Sections 3.1–3.3, 4.1–4.3 (lines 496–554, 596, 652, 662, 720–758, 802–818) | [`ApplicationsAndBaselines.lean`](Papers/arxiv_2301_05504/ApplicationsAndBaselines.lean) | Isotropic Gaussian measurement noise model (`σ² I_n`), eigenvalue modulus/argument/MAE metrics, particle filter ESS resampling trigger (`ESS < N_p / 2`), relative error and `p`-step operator error compounding, 4×10 ILI demographic allocation and linear interpolation, centered log-shift, Gaussian KDE baseline with unique KDE median, and Silverman rule-of-thumb bandwidth. |

## Non-Degenerate Domain Witnesses

Each module ships concrete, non-degenerate finite-dimensional witnesses verifying joint satisfiability of the hypotheses:

- `Papers.arxiv_2301_05504.dmd_nondegenerate_fin_two_witness`: non-diagonal rotation-scaling `2 × 2` matrix with rational orthogonal compact SVD (`σ₁ = 2 > σ₂ = 1`), complex conjugate modes, and exact trajectory reconstruction.
- `Papers.arxiv_2301_05504.enkf_nondegenerate_fin_two_witness`: `Fin 2` (`N = 3`) EnKF witness on a genuine probability space with coupled `H`, coupled `R.PosDef`, coupled forecast covariance, and i.i.d. Gaussian perturbations.
- `Papers.arxiv_2301_05504.hankel_iterative_nondegenerate_fin_two_witness`: `Fin 2` (`d = 2`, `w = 3`, `ρ = 1/2`) witness jointly exercising Hankel-DMD, TDMD, Windowed DMD/TDMD, Online DMD rank-1 update, and SVD cumulative variance (`0`, `4/5`, `1`).
- `Papers.arxiv_2301_05504.dmdEnkf_nondegenerate_fin_two_witness`: 4-dimensional (`n = 2`, `r = 2`, `N = 3`) DMDEnKF Gaussian probability-space witness verifying `P₀.PosDef`, `Q.PosDef`, real-valued forecasts, cross-covariance parameter updates, and posterior moments.
- `Papers.arxiv_2301_05504.pandemic_fin_three_witness`: non-symmetric `3 × 3` positive matrix with Perron root `< 1`, verifying Perron normalization (`perronRoot = 1`), supercritical exponential growth (`γ = 1.01`), and subcritical geometric decay (`γ = 0.99`).
- `Papers.arxiv_2301_05504.synthetic_noisy_compounding_fin_two_witness` and `Papers.arxiv_2301_05504.ili_baseline_fin_four_witness`: noisy `σ = 0.05` Gaussian observation model, 50-step non-commuting matrix compounding, positive Silverman bandwidth, unique Gaussian KDE median `= 2.4`, ESS trigger separation, and demographic sum conservation.

## Formalization Notes

This section records three mathematical discrepancies encountered when formalizing the compiled source `dave_template.tex` (`arXiv:2301.05504v1`, *Combining Dynamic Mode Decomposition with Ensemble Kalman Filtering for Tracking and Forecasting*, by Stephen A. Falconer, David J. B. Lloyd, and Naratip Santitissadeekorn).

Standard formatting conventions in the manuscript (such as 1-based vs. 0-based indexing on finite arrays, explicit positivity/nondegeneracy guards for denominators, and `%`-commented source text such as line 638) are handled routinely in the Lean definitions and are not listed below.

---

### 1. Initial-Condition Exponent Shift in DMD Trajectory Reconstruction

- **Source location**: `dave_template.tex`, Section 2.1, Equation (2.12) (line 236), repeated in Section 2.3, Equation (2.22) (line 341), together with Equation (2.11) (line 229).
- **Statement discrepancy**: Having defined the mode amplitude vector $\mathbf{b} = \mathbf{\Phi}^+ \mathbf{x}_1$ anchored at the first snapshot $\mathbf{x}_1$ (`k = 1, ..., m`), the compiled text writes
  $$\mathbf{x}_k = \mathbf{\Phi}\mathbf{\Lambda}^k\mathbf{b}.$$
  Evaluated at $k = 1$, this yields $\mathbf{\Phi}\mathbf{\Lambda}\mathbf{b} = \mathbf{\Phi}\mathbf{\Lambda}\mathbf{\Phi}^+\mathbf{x}_1$, which applies one forward step rather than recovering $\mathbf{x}_1 = \mathbf{\Phi}\mathbf{b}$ whenever $\mathbf{\Lambda}$ does not fix $\mathbf{b}$ (and similarly shifts every $k \ge 1$ by one time step).
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2301_05504.dmdPaperForecast_one_ne_init_fin_two` (`Papers/arxiv_2301_05504/DynamicModeDecomposition.lean`): on `Fin 2` with $\mathbf{\Phi} = I_2$, $\mathbf{\Lambda} = \mathrm{diag}(2, 2)$, and $\mathbf{x}_1 = [1, 0]^\top$, $\mathbf{\Phi}\mathbf{\Lambda}\mathbf{\Phi}^+\mathbf{x}_1 = [2, 0]^\top \ne \mathbf{x}_1$.
  - `Papers.arxiv_2301_05504.dmd_nondegenerate_fin_two_witness` (`Papers/arxiv_2301_05504/DynamicModeDecomposition.lean`): on the non-diagonal rotation-scaling matrix `A = [[0, -2], [2, 0]]` with full-rank modal matrix $\mathbf{\Phi}$ and $\mathbf{x}_1 = [3/5, 4/5]^\top$, `dmdPaperForecast` disagrees with $\mathbf{x}_1$ at $k = 1$.
- **Repaired formulation**: Replace $\mathbf{\Lambda}^k$ with $\mathbf{\Lambda}^{k-1}$ for $1 \le k$ in `Papers.arxiv_2301_05504.dmdRepairedForecast`, proved exact in `Papers.arxiv_2301_05504.dmdRepairedForecast_eq_pow_mulVec` (`Papers/arxiv_2301_05504/DynamicModeDecomposition.lean`) and `Papers.arxiv_2301_05504.dmdSpinUpRepairedForecast_eq` (`Papers/arxiv_2301_05504/DMDEnKF.lean`).

---

### 2. Non-Injectivity of the Literal Temporal-Mode Filter Parameterization

- **Source location**: `dave_template.tex`, Section 2.3, Equation (2.25) (lines 375–383).
- **Statement discrepancy**: Using polar coordinates $\lambda_i = \tau_i e^{i\theta_i}$ ($\tau_i \ge 0$, $0 \le \theta_i < 2\pi$), the compiled formula defines
  $$\mu_i = \begin{cases} \tau_i, & \text{if } \theta_i = 0 \text{ or } \nexists j < i \text{ such that } \lambda_j^* = \lambda_i, \\ \theta_i, & \text{otherwise.} \end{cases}$$
  Two failure modes prevent this literal rule from encoding the temporal modes injectively (even on genuine real diagonalizable matrices):
  1. **Repeated negative real eigenvalues**: If $\lambda_j = \lambda_i < 0$ ($j < i$), then $\theta_i = \pi \ne 0$ and $\lambda_j^* = \lambda_i$, so the "otherwise" branch emits $\mu_i = \pi$ rather than the modulus $\tau_i$. Consequently, distinct real diagonalizable spectra $[-2, -2]$ and $[-2, -\pi]$ map to the exact same parameter vector $[2, \pi]$.
  2. **Repeated complex conjugate pairs**: For a spectrum containing two copies of a non-real pair $[\lambda, \lambda^*, \lambda, \lambda^*]$, at $i = 2$ (where indices are 0-based) there already exists $j = 1 < 2$ with $\lambda_1^* = \lambda = \lambda_2$, so $\mu_2$ emits $\theta_2$ and discards the modulus $\tau_2$ completely. For instance, $[i, -i, i, -i]$ and $[i, -i, (\pi/2)i, -(\pi/2)i]$ map to the identical parameter vector $[1, 3\pi/2, \pi/2, 3\pi/2]$.
  Note that line 383 explicitly observes that recovering $\lambda_i$ requires retaining the positional indices of each complex conjugate pair.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2301_05504.dmdPaperFilterParam_noninj_real_fin_two` (`Papers/arxiv_2301_05504/DMDEnKF.lean`): compares real matrices `-2 • 1` and `Matrix.diagonal ![-2, -Real.pi]`.
  - `Papers.arxiv_2301_05504.dmdPaperFilterParam_noninj_complex_pair_fin_four` (`Papers/arxiv_2301_05504/DMDEnKF.lean`): compares $4 \times 4$ real block-rotation matrices `diag(R(π/2), R(π/2))` and `diag(R(π/2), (π/2) R(π/2))` with invertible complex modal matrix `W`.
- **Repaired formulation**: Record the pairing structure as an involution `σ : Equiv.Perm (Fin r)` (`σ * σ = 1`) together with fixed-point real signs `sgn : Fin r → ℝ` (`±1` for $\theta_i \in \{0, \pi\}$), implemented in `Papers.arxiv_2301_05504.dmdFilterEncode` and `Papers.arxiv_2301_05504.dmdFilterDecode`, with mutual-inverse bijectivity proved in `Papers.arxiv_2301_05504.dmdFilterDecode_dmdFilterEncode` and `Papers.arxiv_2301_05504.dmdFilterEncode_dmdFilterDecode` (`Papers/arxiv_2301_05504/DMDEnKF.lean`).

---

### 3. Real vs. Complex Ambient Space of $\mathbf{\Lambda}_{\mathbf{z}_k}$

- **Source location**: `dave_template.tex`, Section 2.3, line 405 and Equation (2.28) (lines 407–412).
- **Statement discrepancy**: Line 405 states $\mathbf{\Lambda}_{\mathbf{z}_k} \in \mathbb{R}^{r \times r}$ immediately before defining $\mathbf{\Lambda}_{\mathbf{z}_k} = \mathrm{diag}(\Lambda(\mathbf{z}_k^{n+1}), \dots, \Lambda(\mathbf{z}_k^{n+r}))$. Whenever any retained mode has a non-real complex conjugate pair (such as $\lambda = e^{\pm i\theta}$ in Section 3.1), the diagonal entries of $\mathbf{\Lambda}_{\mathbf{z}_k}$ are non-real complex numbers, so $\mathbf{\Lambda}_{\mathbf{z}_k} \in \mathbb{C}^{r \times r} \setminus \mathbb{R}^{r \times r}$. Only the reconstructed full-space operator $\mathbf{\Phi}\mathbf{\Lambda}_{\mathbf{z}_k}\mathbf{\Phi}^+$ (and its powers $\mathbf{\Phi}\mathbf{\Lambda}_{\mathbf{z}_k}^p\mathbf{\Phi}^+$) is real-valued in $\mathbb{R}^{n \times n}$ whenever $\mathbf{\Phi}$ has conjugate-paired columns.
- **Compiling Lean counterexample & real-state repair**:
  - `Papers.arxiv_2301_05504.dmdEnkfLambdaMat_not_real_fin_two` (`Papers/arxiv_2301_05504/DMDEnKF.lean`): at the Section 3.1 initial state $\theta = \pi/64$, `(dmdEnkfLambdaMat σ sgn z 0 0).im = Real.sin (Real.pi / 64) ≠ 0`, while `rotModeMatrix * dmdEnkfLambdaMat σ sgn z * rotModeMatrix.pinv` has vanishing imaginary part everywhere and reproduces `rotMat2 (π/64)`.
  - `Papers.arxiv_2301_05504.im_mul_diagonal_pow_mul_pinv_eq_zero` and `Papers.arxiv_2301_05504.im_dmdEnkfForecast_eq_zero` (`Papers/arxiv_2301_05504/DMDEnKF.lean`): prove unconditionally for arbitrary dimensions `n, r` and powers `p` that `Φ * Λ_{z_k}^p * Φ⁺` has zero imaginary part under conjugate pairing `σ * σ = 1`.
