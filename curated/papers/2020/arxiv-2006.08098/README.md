# Utility and Privacy in Object Tracking from Video Stream using Kalman Filter

Lean 4 formalization of Niladri Das and Raktim Bhattacharya, *Utility and Privacy in Object Tracking from Video Stream using Kalman Filter* (`arXiv:2006.08098v1`, submitted 2020-06-14; compiled LaTeX source `conference_101719.tex`).

## Formalization Notes

The notes below record four mathematical and numerical statement discrepancies observed while formalizing Niladri Das and Raktim Bhattacharya, *Utility and Privacy in Object Tracking from Video Stream using Kalman Filter* (`arXiv:2006.08098v1`, submitted 2020-06-14; compiled LaTeX source `conference_101719.tex`). All counterexamples and amended statements below are proved under standard Lean axioms in `Papers.arxiv_2006_08098.ErrataCounterexamples`, `Papers.arxiv_2006_08098.UtilityTheorem`, `Papers.arxiv_2006_08098.PrivacyTheorem`, and `Papers.arxiv_2006_08098.VideoTrackingExample`.

---

### 1. Section III, Theorem 1 and Eq. (3) — Sufficiency vs. Necessity of the Steady-State Utility LMI in State Dimension $n_x \ge 2$

#### Source Location
`conference_101719.tex` (`arXiv:2006.08098v1`), Section III, Theorem 1, Eq. (3), and proof Eqs. (4)–(7).

#### Note
Theorem 1 states that given $\Sigma^d_\infty \succ 0$, the optimal algorithmic precision $\Upsilon := R^{-1}$ satisfying the steady-state covariance constraint $\Sigma_\infty \preceq \Sigma^d_\infty$ is given by minimizing $\mathrm{tr}(W \Upsilon W^\top)$ subject to $\Upsilon \succeq 0$ and the $2 \times 2$ block LMI in Eq. (3).

By Schur complement (`posSemidef_kalmanUtilityLMI_iff_of_posDef`) and the non-commutative Woodbury matrix-inversion identity (`inv_add_inv_eq_inv_sub`), for symmetric $\Sigma^d_\infty$, $\Upsilon \succ 0$, and $L := H \Sigma^d_\infty H^\top \succ 0$, the LMI in Eq. (3) is equivalent to the one-step Kalman Riccati dissipation inequality
$$\mathcal{K}_{F, H, Q, \Upsilon^{-1}}(\Sigma^d_\infty) \preceq \Sigma^d_\infty$$
(`utilityLMIFeasible_iff_kalmanCovStep_le`). Under detectability of $(F, H)$ and stabilizability of $(F, Q^{1/2})$, Loewner monotonicity of $\mathcal{K}_{F, H, Q, \Upsilon^{-1}}$ implies that any $\Sigma^d_\infty \succeq 0$ satisfying this dissipation inequality upper-bounds the unique stabilizing steady-state covariance: $\Sigma_\infty(\Upsilon^{-1}) \preceq \Sigma^d_\infty$ (`kalmanSteadyCov_sub_of_utilityLMIFeasible`).

However, in state dimension $n_x \ge 2$, the converse implication $\Sigma_\infty(\Upsilon^{-1}) \preceq \Sigma^d_\infty \implies \mathcal{K}_{F, H, Q, \Upsilon^{-1}}(\Sigma^d_\infty) \preceq \Sigma^d_\infty$ does not hold in general, so the LMI feasible set can be a proper inner approximation of the covariance-feasible set:

1. **Arbitrary target covariance $\Sigma^d_\infty \succ 0$**: On the observable and controllable 2-state, 1-output system
   $$F = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}, \qquad H = \begin{bmatrix} 1 & 0 \end{bmatrix}, \qquad Q = I_2, \qquad \Sigma^d_\infty = \begin{bmatrix} 5/2 & 1/2 \\ 1/2 & 2 \end{bmatrix} \succ 0,$$
   every precision $\Upsilon = [u] \succ 0$ yields the stabilizing steady-state covariance $\Sigma_\infty(\Upsilon^{-1}) = \begin{bmatrix} 2 & 0 \\ 0 & 1 \end{bmatrix} \prec \Sigma^d_\infty$ (`UtilityCovFeasible`), yet `UtilityLMIFeasible` is empty for every $\Upsilon$ because $\Sigma^d_\infty$ fails the one-step dissipation inequality (`theorem1_counterexample_arbitrary_target` in `ErrataCounterexamples.lean`).

2. **Target covariance $\Sigma^d_\infty$ solving a stabilizing DARE**: Even when $\Sigma^d_\infty$ itself is the exact stabilizing Kalman DARE solution at some precision $\Upsilon^d \succ 0$ (as assumed in the proof of Theorem 1), the Loewner order on $2 \times 2$ symmetric matrices is not total. Consequently, there exist precisions $\Upsilon \succ 0$ (incomparable with $\Upsilon^d$) whose steady-state covariance satisfies $\Sigma_\infty(\Upsilon^{-1}) \prec \Sigma^d_\infty$ strictly (`UtilityCovFeasible`), while $\Sigma^d_\infty - \mathcal{K}_{F, H, Q, \Upsilon^{-1}}(\Sigma^d_\infty)$ is indefinite and hence violates Eq. (3) (`theorem1_counterexample_dare_target` in `ErrataCounterexamples.lean`, with $F = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$, $H = I_2$, $Q = \begin{bmatrix} 5/2 & -2 \\ -2 & 2 \end{bmatrix}$, $\Sigma^d_\infty = \begin{bmatrix} 6 & 0 \\ 0 & 4 \end{bmatrix}$, $\Upsilon^d = \begin{bmatrix} 1/2 & 0 \\ 0 & 1/4 \end{bmatrix}$, and $\Upsilon = \frac{1}{195}\begin{bmatrix} 224 & -136 \\ -136 & 194 \end{bmatrix}$).

3. **Singular boundary $\Upsilon \succeq 0$**: The constraint $\Upsilon \succeq 0$ in Eq. (3) permits singular precision matrices where $\Upsilon^{-1}$ is undefined. Using the nonsingular Woodbury identity $L^{-1} - (L + L \Upsilon L)^{-1} = \Upsilon(I + L \Upsilon)^{-1}$ (`inv_sub_inv_mul_eq`), `UtilityLMIFeasible` is characterized for all $\Upsilon \succeq 0$ by `UtilityDissipationFeasible` (`utilityLMIFeasible_iff_dissipationFeasible`).

#### Amended Statements
- **General-dimension inner approximation**: Every positive-definite LMI-feasible precision is covariance-feasible (`kalmanSteadyCov_sub_of_utilityLMIFeasible`), and the LMI infimum upper-bounds the covariance-constrained infimum (`weightedTraceCost_cov_inf_le_utilityLMI_inf`).
- **Monotone cone sufficiency**: Whenever $\Sigma^d_\infty \succeq 0$ solves the DARE at some $\Upsilon^d \succ 0$ with $H \Sigma^d_\infty H^\top \succ 0$, every precision $\Upsilon \succeq \Upsilon^d$ is both LMI-feasible (`utilityLMIFeasible_of_dare_of_le`) and covariance-feasible (`utilityCovFeasible_of_dare_of_le`), matching the proof's actual scope.
- **Exact scalar-state equivalence**: In state dimension $n_x = 1$, subhomogeneity of the Kalman covariance step (`kalmanCovStep_smul_le_of_one_le`) yields unconditional equivalence `UtilityLMIFeasible ↔ UtilityCovFeasible` for all $\Upsilon \succ 0$ (`utilityLMIFeasible_iff_utilityCovFeasible_fin_one`).

---

### 2. Subsection III-A and Eq. (8) — Positive Semidefiniteness vs. Strict Positive Definiteness of the Noiseless DARE Solution

#### Source Location
`conference_101719.tex` (`arXiv:2006.08098v1`), Subsection III-A ("Theoretical Bound on Utility", Eq. (8)).

#### Note
Subsection III-A states that a *positive* unique solution $\Sigma_\infty \succ 0$ to the noiseless ($R = 0$) DARE Eq. (8) exists whenever $(F, H)$ is detectable, $(F, Q^{1/2})$ is stabilizable, and $H \Sigma_\infty H^\top$ is full-rank.

When $Q \succeq 0$ is positive semidefinite (rank-deficient) rather than strictly positive definite, these hypotheses ensure existence and uniqueness of a *positive semidefinite* stabilizing solution $\Sigma_\infty \succeq 0$, which need not be strictly positive definite. Specifically, on the observable and controllable 2-state, 1-output system
$$F = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}, \qquad H = \begin{bmatrix} 1 & 0 \end{bmatrix}, \qquad G = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}, \qquad Q = G G^\top = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix} \succeq 0,$$
the unique stabilizing noiseless DARE solution is $\Sigma_\infty = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$, which satisfies $H \Sigma_\infty H^\top = [1] \succ 0$ and has nilpotent closed-loop predictor $F - F K_0 H = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$, yet is singular (`section3_1_noiseless_dare_singular_cov_counterexample` in `ErrataCounterexamples.lean`).

#### Amended Statements
- Strict positive definiteness $\Sigma_\infty \succ 0$ holds unconditionally whenever $Q \succ 0$ (`posDef_noiselessSteadyCov_of_posDef` in `UtilityTheorem.lean`).
- The universal noiseless lower bound $\Sigma_0 \preceq \Sigma_R$ holds for every stabilizing $\Sigma_0 \succeq 0$ with $H \Sigma_0 H^\top \succ 0$ (`noiselessSteadyCov_le_of_isStabilizingKalmanDARE`, `noiselessSteadyCov_le_of_utilityLMIFeasible`).

---

### 3. Section II (Privacy), Section IV Theorem 2 and Eq. (9), and Remark 2 — Predicted vs. Posterior Error Covariance and Index Notation

#### Source Location
`conference_101719.tex` (`arXiv:2006.08098v1`), Section II (Privacy paragraph), Section IV, Theorem 2, Eq. (9) (and proof), and Remark 2.

#### Note
1. **Predicted vs. posterior error covariance**: Section II (Privacy) and Remark 2 describe the privacy objective as enforcing a lower bound on the *posterior* error covariance $\Sigma^+_{k+1} \succeq \Sigma^d_{k+1}$ in frame $k+1$, whereas Theorem 2 and Eq. (9) formulate the LMI for the *predicted* error covariance $\Sigma^-_{k+1} = F \Sigma^+_k F^\top + Q \succeq \Sigma^d_{k+1}$ parameterized by the noise $R_p$ added at step $k$. Because propagating from posterior to predicted covariance adds $+Q \succeq 0$ (and transforms via $F$), predicted-covariance feasibility $\Sigma^-_{k+1} \succeq \Sigma^d$ does not imply posterior-covariance feasibility $\Sigma^+_k \succeq \Sigma^d$ or $\Sigma^+_{k+1} \succeq \Sigma^d$. In `section4_predicted_vs_posterior_privacy_counterexample` (`ErrataCounterexamples.lean`), on the observable and controllable system
   $$F = \begin{bmatrix} 1/3 & 2/3 \\ -4/3 & 1/3 \end{bmatrix}, \quad H = \begin{bmatrix} 1 & 0 \end{bmatrix}, \quad Q = I_2, \quad R_s = [1], \quad \Sigma^-_k = 2 I_2, \quad \Sigma^d = \begin{bmatrix} 3/2 & 0 \\ 0 & 2 \end{bmatrix}, \quad R_p = [1],$$
   the predicted covariance $\Sigma^-_{k+1} = \begin{bmatrix} 2 & 0 \\ 0 & 3 \end{bmatrix} \succeq \Sigma^d$ satisfies both `PrivacyLMIFeasible` and `PrivacyCovFeasible`, whereas the posterior covariances $\Sigma^+_k = \begin{bmatrix} 1 & 0 \\ 0 & 2 \end{bmatrix}$ and $\Sigma^+_{k+1} = \begin{bmatrix} 1 & 0 \\ 0 & 3 \end{bmatrix}$ both violate $\Sigma^+ \succeq \Sigma^d$ (`¬ PrivacyPosteriorCovFeasible` and `¬ PrivacyPosteriorLMIFeasible`).
2. **Proof symbol typos**: In the proof of Theorem 2, the state transition matrix $F$ is written as $\mathbf{A}$ on the left of $\mathbf{A} \Sigma^-_k \mathbf{A}^\top$ and $\mathbf{A} \Sigma^-_k H^\top (\cdots)^{-1} H \Sigma^-_k F^\top$, and in Eq. (9) the off-diagonal block is written $\mathbf{L}$ where the text defines $\mathbf{L}_1 := F \Sigma^-_k H^\top$.

#### Amended Statements
Both formulations are formalized with exact Schur-complement, feasible-set, optimal-value, and optimizer equivalences in `PrivacyTheorem.lean`:
- Predicted error covariance ($\Sigma^-_{k+1} \succeq \Sigma^d_{k+1}$): `PrivacyLMIFeasible`, `PrivacyCovFeasible`, `privacyLMIFeasible_iff_privacyCovFeasible`, `isPrivacyLMIOptimal_iff_isPrivacyCovOptimal`.
- Posterior error covariance ($\Sigma^+_{k+1} \succeq \Sigma^d_{k+1}$): `PrivacyPosteriorLMIFeasible`, `PrivacyPosteriorCovFeasible`, `privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible`, `isPrivacyPosteriorLMIOptimal_iff_isPrivacyPosteriorCovOptimal`.

---

### 4. Subsections V-A & V-B — Spatial Covariance Conversion and Noiseless DARE Numerical Values

#### Source Location
`conference_101719.tex` (`arXiv:2006.08098v1`), Section V, Subsection V-A ("Utility results") and Subsection V-B ("Privacy results").

#### Note
1. **Pixel-to-spatial covariance congruence**: For image dimensions $n_r = 425$, $n_c = 570$, linear homography $U = \begin{bmatrix} 0 & n_r / 4 \\ -n_c / 4 & 0 \end{bmatrix}$, and pixel covariance $\Sigma_{\mathbf{x}^p\mathbf{x}^p}^{\mathrm{lb}} = \mathbf{diag}([54.891, 54.891])$, the inverse homography is $U^{-1} = \begin{bmatrix} 0 & -4/n_c \\ 4/n_r & 0 \end{bmatrix}$, so the exact congruence transformation $\Sigma_{\mathbf{x}\mathbf{x}}^{\mathrm{lb}} = U^{-1} \Sigma_{\mathbf{x}^p\mathbf{x}^p}^{\mathrm{lb}} (U^{-1})^\top$ evaluates in exact rational arithmetic (`section5_1_spatial_conversion_exact` in `ErrataCounterexamples.lean`) to
   $$\Sigma_{\mathbf{x}\mathbf{x}}^{\mathrm{lb}} = \mathbf{diag}\!\left(\left[\frac{6099}{2256250},\, \frac{109782}{22578125}\right]\right) \approx \mathbf{diag}([2.703158 \times 10^{-3},\, 4.862317 \times 10^{-3}])\text{ m}^2.$$
   This matches the rounded values $\mathbf{diag}([2.703\text{e-}03, 4.862\text{e-}03])\text{ m}^2$ reported in Subsection V-B rather than the values $\mathbf{diag}([2.693\text{e-}3, 4.845\text{e-}3])\text{ m}^2$ printed in Subsection V-A.
2. **Noiseless ($R = 0$) vs. unit-noise ($R = I_2$) DARE position variance**: For the 4-state constant-velocity system Eqs. (11)–(12) with $Q = \mathbf{diag}([0.1, 0.1, 50, 50])$, the exact stabilizing solution to the noiseless ($R = 0$) DARE Eq. (8) is block-decoupled with position variance $\frac{251}{10} + \sqrt{630} \approx 50.1998$, position-velocity covariance $25 + \sqrt{630} \approx 50.0998$, and velocity variance $75 + \sqrt{630} \approx 100.0998$ (`pixelTrackNoiselessCov` and `isStabilizingNoiselessKalmanDARE_pixelTrackNoiselessCov` in `VideoTrackingExample.lean`). The value $54.8918$ (printed as $54.891$ in Subsection V-A) is instead the stabilizing DARE position variance for unit measurement noise $R = I_2$ (MATLAB `idare`'s default when $R$ is omitted).

## Source & Attribution

- **Title**: *Utility and Privacy in Object Tracking from Video Stream using Kalman Filter*
- **Author(s)**: Niladri Das, Raktim Bhattacharya
- **Copyright**: Copyright © 2020 Niladri Das, Raktim Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.08098 (`arXiv:2006.08098v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Summary

This formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

### What Is Formalized

1. **Discrete-Time LTI Model and Kalman Filter Recursions** (`ProblemSetup.lean`, `VideoTrackingExample.lean`):
   - State and observation trajectories (`ltiState`, `ltiOutput`, `ltiState_eq_controlTrajectory`), Kalman filter prior/posterior mean and error-covariance recursions (`kalmanPriorMean`, `kalmanPriorCov`, `kalmanPostMean`, `kalmanPriorCovSeq`, `kalmanPostCovSeq`, `kalmanPriorMeanSeq`, `kalmanPostMeanSeq`), and identification with zero-initialized dual LQR Riccati iterations (`kalmanPriorCovSeq_zero_init_eq_riccatiIter`).
   - Exact posterior and one-step-ahead prior state estimation error propagation (`kalmanPostError_eq`, `kalmanPriorError_succ_eq`).
   - Weighted quadratic trace cost (`weightedTraceCost`, `weightedTraceCost_nonneg_of_posSemidef`, `weightedTraceCost_mono`) and utility/privacy feasibility and optimality predicates (`UtilityLMIFeasible`, `UtilityDissipationFeasible`, `UtilityCovFeasible`, `IsUtilityLMIOptimal`, `PrivacyLMIFeasible`, `PrivacyCovFeasible`, `IsPrivacyLMIOptimal`, `IsPrivacyCovOptimal`).

2. **Steady-State Utility LMI Theorem and Noiseless Lower Bound** (`UtilityTheorem.lean`, backed by general discrete-time Kalman–LQR Riccati duality in `PaperLib.Optimization.Control.KalmanRiccati`):
   - **Schur-complement and non-commutative Woodbury equivalences**: `utilityLMIFeasible_iff_kalmanCovStep_le` equates `UtilityLMIFeasible` (for positive-definite precision $\Upsilon \succ 0$ and $H \Sigma^d_\infty H^\top \succ 0$) with the one-step Kalman Riccati dissipation inequality $\mathcal{K}_{F, H, Q, \Upsilon^{-1}}(\Sigma^d_\infty) \preceq \Sigma^d_\infty$; `utilityLMIFeasible_iff_dissipationFeasible` extends this equivalence via `UtilityDissipationFeasible` to general positive-semidefinite precisions $\Upsilon \succeq 0$ where $\Upsilon^{-1}$ need not exist.
   - **Inner approximation and optimal-value bound**: `isStabilizingKalmanDARE_sub_of_utilityLMIFeasible`, `kalmanSteadyCov_sub_of_utilityLMIFeasible`, `kalmanSteadyCov_sub_of_utilityLMIFeasible_of_factor`, and `weightedTraceCost_cov_inf_le_utilityLMI_inf` prove that under detectability of $(F, H)$ and stabilizability of $(F, Q^{1/2})$, every positive-definite LMI-feasible precision yields $\Sigma_\infty(\Upsilon^{-1}) \preceq \Sigma^d_\infty$, so the LMI optimal value upper-bounds the true covariance-constrained infimum.
   - **Monotone precision cone**: `utilityLMIFeasible_of_dare_of_le`, `utilityCovFeasible_of_dare_of_le`, and `utilityCovFeasible_of_dare_of_le_of_factor` prove that if $\Sigma^d_\infty$ solves the DARE at some precision $\Upsilon^d \succ 0$, then every $\Upsilon \succeq \Upsilon^d$ is both LMI-feasible and covariance-feasible.
   - **Subhomogeneity and 1D exact equivalence**: `kalmanCovStep_smul_le_of_one_le` establishes subhomogeneity $\mathcal{K}_{F, H, Q, R}(c \Sigma) \preceq c \, \mathcal{K}_{F, H, Q, R}(\Sigma)$ for $c \ge 1$ in arbitrary dimension, and `utilityLMIFeasible_iff_utilityCovFeasible_fin_one` deduces unconditional equivalence between `UtilityLMIFeasible` and `UtilityCovFeasible` for scalar states ($n_x = 1$).
   - **Noiseless ($R = 0$) theoretical lower bound**: `noiselessSteadyCov_le_of_isStabilizingKalmanDARE`, `noiselessSteadyCov_le_of_utilityLMIFeasible`, `noiselessSteadyCov_le_of_utilityLMIFeasible_of_factor`, and `posDef_noiselessSteadyCov_of_posDef` prove that any stabilizing noiseless DARE solution $\Sigma_0$ lower-bounds every stabilizing noisy steady-state covariance $\Sigma_0 \preceq \Sigma_R$ and every LMI-feasible target $\Sigma_0 \preceq \Sigma^d_\infty$, and is strictly positive definite whenever $Q \succ 0$.

3. **Finite-Horizon Privacy LMI Theorems** (`PrivacyTheorem.lean`):
   - **Predicted-covariance privacy theorem**: exact Schur-complement equivalence (`privacyLMIFeasible_iff_privacyCovFeasible`), feasible-set equality (`privacyLMIFeasibleSet_eq_privacyCovFeasibleSet`), optimal-value equality (`privacyLMIOptimalValue_eq_privacyCovOptimalValue`), global-optimizer equivalence (`isPrivacyLMIOptimal_iff_isPrivacyCovOptimal`), feasible-set convexity (`convex_privacyLMIFeasibleSet`, `convex_privacyCovFeasibleSet`), Loewner monotonicity in injected noise (`privacyLMIFeasible_mono_noise`, `privacyCovFeasible_mono_noise`), zero-noise optimality (`isPrivacyCovOptimal_zero_of_cov_le`, `isPrivacyLMIOptimal_zero_of_cov_le`), and single-step sequence guarantee (`kalmanPriorCovSeq_succ_sub_posSemidef_of_privacyLMIFeasible`).
   - **Posterior-covariance privacy LMI**: parallel complete theory for the posterior covariance constraint $\Sigma_{k+1}^+ \succeq \Sigma_{k+1}^d$ (`PrivacyPosteriorLMIFeasible`, `PrivacyPosteriorCovFeasible`, `posSemidef_privacyPosteriorLMIBlock_iff`, `privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible`, `privacyPosteriorLMIOptimalValue_eq_privacyPosteriorCovOptimalValue`, `isPrivacyPosteriorLMIOptimal_iff_isPrivacyPosteriorCovOptimal`, `convex_privacyPosteriorLMIFeasibleSet`, `convex_privacyPosteriorCovFeasibleSet`, `kalmanPostCovSeq_sub_posSemidef_of_privacyPosteriorLMIFeasible`).

4. **Synthetic 4-State Video-Tracking Numerical Example** (`VideoTrackingExample.lean`):
   - Constant-velocity 4-state, 2-output pixel-frame dynamics (`pixelTrackF`, `pixelTrackH`, `pixelTrackQ`, `decoupledTrackMatrix`), pixel-to-spatial affine homography and covariance congruence (`pixelToSpatialHomography`, `pixelToSpatialAffine`, `pixelToSpatialCov`, `isUnit_pixelToSpatialHomography`, `pixelToSpatialCov_le_iff`), and rectangular privacy zone (`pixelPrivacyRegion`).
   - Proofs of observability, detectability, controllability, stabilizability, and DARE uniqueness (`isObservable_pixelTrack`, `isDetectable_pixelTrack`, `isControllable_pixelTrack`, `isStabilizable_pixelTrack`, `existsUnique_steadyCov_pixelTrack`).
   - Exact closed-form stabilizing noiseless ($R = 0$) DARE solution (`pixelTrackNoiselessCov`, `isStabilizingNoiselessKalmanDARE_pixelTrackNoiselessCov`, `posDef_pixelTrackNoiselessCov`) and concrete utility and privacy design witnesses (`section5_1_utility_tracking_witness`, `section5_2_privacy_tracking_witness`).

5. **Counterexamples and Exact Rational Verifications** (`ErrataCounterexamples.lean`, `## Formalization Notes`):
   - Compiling counterexamples for the steady-state utility LMI necessity gap in state dimension $n_x \ge 2$ (`theorem1_counterexample_arbitrary_target`, `theorem1_counterexample_dare_target`), singular noiseless DARE solutions under rank-deficient $Q \succeq 0$ (`section3_1_noiseless_dare_singular_cov_counterexample`), predicted vs. posterior privacy covariance separation (`section4_predicted_vs_posterior_privacy_counterexample`), and exact rational arithmetic verification of the spatial covariance conversion (`section5_1_spatial_conversion_exact`).

### Scope and Modeling Choices

- **Deterministic state/error and covariance equations vs. Monte-Carlo simulation**: Stochastic probability-space random variables and empirical Monte-Carlo trajectory plots (Figs. 2–3 in the preprint) are represented via deterministic state/error recursions (`ltiState`, `ltiOutput`, `kalmanPostError_eq`, `kalmanPriorError_succ_eq`) and exact Kalman covariance matrix equations rather than Monte-Carlo sampling.
- **Exact algebraic/rational certificates vs. numerical SDP solvers**: MATLAB `idare` and CVX/SDPT3 numerical solver runs in Section V are replaced by exact closed-form radical and rational matrix certificates in Lean.

## Section-to-Module Mapping

| Preprint Section (`conference_101719.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General Kalman–LQR Riccati duality & Schur/Woodbury LMIs | `PaperLib.Optimization.Control.KalmanRiccati` | `kalmanCovStep_eq_riccatiStep`, `posSemidef_sub_of_kalmanCovStep_le`, `posSemidef_sub_noiseless_of_isStabilizingKalmanDARE`, `posSemidef_kalmanUtilityLMI_iff_of_posDef`, `posSemidef_kalmanPrivacyLMI_iff` |
| Section II, Eqs. (1a)–(1b) | `Papers.arxiv_2006_08098.ProblemSetup`, `Papers.arxiv_2006_08098.VideoTrackingExample` | `ltiState`, `ltiOutput`, `kalmanPriorMean`, `kalmanPriorCov`, `kalmanPostMean`, `kalmanPriorCovSeq`, `kalmanPostCovSeq`, `kalmanPostError_eq`, `kalmanPriorError_succ_eq` |
| Section III, Theorem 1, Eq. (3) & Remark 1 | `Papers.arxiv_2006_08098.ProblemSetup`, `Papers.arxiv_2006_08098.UtilityTheorem` | `UtilityLMIFeasible`, `UtilityDissipationFeasible`, `UtilityCovFeasible`, `IsUtilityLMIOptimal`, `utilityLMIFeasible_iff_kalmanCovStep_le`, `kalmanSteadyCov_sub_of_utilityLMIFeasible`, `weightedTraceCost_cov_inf_le_utilityLMI_inf`, `utilityLMIFeasible_of_dare_of_le`, `utilityLMIFeasible_iff_utilityCovFeasible_fin_one` |
| Subsection III-A, Eq. (8) | `Papers.arxiv_2006_08098.UtilityTheorem` | `noiselessSteadyCov_le_of_isStabilizingKalmanDARE`, `noiselessSteadyCov_le_of_utilityLMIFeasible`, `posDef_noiselessSteadyCov_of_posDef` |
| Section IV, Theorem 2, Eq. (9) & Remark 2 | `Papers.arxiv_2006_08098.ProblemSetup`, `Papers.arxiv_2006_08098.PrivacyTheorem` | `PrivacyLMIFeasible`, `PrivacyCovFeasible`, `privacyLMIFeasible_iff_privacyCovFeasible`, `privacyLMIOptimalValue_eq_privacyCovOptimalValue`, `isPrivacyLMIOptimal_iff_isPrivacyCovOptimal`, `convex_privacyLMIFeasibleSet`, `PrivacyPosteriorLMIFeasible`, `privacyPosteriorLMIFeasible_iff_privacyPosteriorCovFeasible` |
| Section V, Subsections V-A–V-B, Eqs. (11)–(12) | `Papers.arxiv_2006_08098.VideoTrackingExample` | `pixelToSpatialHomography`, `pixelToSpatialCov`, `pixelToSpatialCov_le_iff`, `pixelTrackF`, `pixelTrackH`, `pixelTrackQ`, `existsUnique_steadyCov_pixelTrack`, `pixelTrackNoiselessCov`, `isStabilizingNoiselessKalmanDARE_pixelTrackNoiselessCov`, `section5_1_utility_tracking_witness`, `section5_2_privacy_tracking_witness` |
| Statement discrepancies & counterexamples | `Papers.arxiv_2006_08098.ErrataCounterexamples`, `## Formalization Notes` | `theorem1_counterexample_arbitrary_target`, `theorem1_counterexample_dare_target`, `section3_1_noiseless_dare_singular_cov_counterexample`, `section4_predicted_vs_posterior_privacy_counterexample`, `section5_1_spatial_conversion_exact` |
