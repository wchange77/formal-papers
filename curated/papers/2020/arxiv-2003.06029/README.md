# Eigen Value Analysis in Lower Bounding Uncertainty of Kalman Filter Estimates (`arXiv:2003.06029v1`)

## Formalization Notes

Source: `ifacconf_EALB.tex` (*Eigen Value Analysis in Lower Bounding Uncertainty of Kalman Filter Estimates*, Niladri Das and Raktim Bhattacharya, `arXiv:2003.06029v1`).

- **Theorem 1 (Section 5.2, Eqs. (5)–(8); `uarer_phi_le_minEigenvalue`, `uarer_lowerBound₀_le`, `uarer_lowerBound₁_le`, `dare_lowerBound₁_le`)**: The Lean formalization makes explicit the boundary, positivity, and invertibility hypotheses used in the proof (Eqs. (9)–(21)):
  - `0 < Δ` (strictly positive sampling period, used when scaling `UARE-R` by `Δ` in Eqs. (9)–(12) and dividing by `Δ` after Eq. (17));
  - `B ≠ 0` (ensuring `σ₁(B) > 0`, so the denominator `2 λ₁(R⁻¹) σ₁²(B)` of `φ` in Eq. (7) is strictly positive);
  - `Q ⪰ 0` (`Q.PosSemidef`, standing assumption from Section 5.1) and `R ≻ 0` (`R.PosDef`, required for `R⁻¹` and positive definiteness of `R + Δ Bᵀ P B` in Eq. (12));
  - `0 < φ` (`0 < uarerPhi A B Q R Δ`, stated in Theorem 1 as "the positive constant `φ`" and required to invert `φ` in Eq. (19) and Eq. (6)). When `Q` is singular positive semidefinite (`λ_{n_x}(Q) = 0`), `φ` can vanish even for a positive-definite `UARE-R` solution `P` (e.g., at `Δ = 1`, `A = A_DAREᵀ - I` with `A_DARE = [[0, 1], [1/2, 0]]`, `B = I`, `Q = diag(16/9, 0)`, `R = 2 I`, and `P = diag(2, 1/4)`, where `φ = 0` so `φ⁻¹` is undefined);
  - `Q.PosDef ∨ IsUnit (Δ • A + 1)` in `uarer_lowerBound₁_le` (and `Q.PosDef ∨ IsUnit A` in `dare_lowerBound₁_le`), which explicitly ensures `P_{l0} ≻ 0` (`posDef_uarerLowerBound₀`) before taking `P_{l0}⁻¹` in Eq. (5). Mathematically, this disjunction is implied by `0 < Δ`, `Q ⪰ 0`, and `0 < φ` (if `Q` is singular then `λ_{n_x}(Q) = 0`, so `φ > 0` requires `λ_{n_x}(A + Aᵀ + Δ Aᵀ A) > 0`, giving `(Δ A + I)ᵀ(Δ A + I) ≻ I ≻ 0`).
- **Theorem 2 (Section 6.1; `darePhiPrime_le_uarerPhi`, `dareLowerBound₀Prime_le`, `dare_lower_bound_of_isFeasibleNoiseCov`, `dare_optimal_noiseCov_lower_bound`)**: The formalization makes explicit the boundary and invertibility conditions used in the proof, together with an explicit sufficiency/conditional-minimizer framing:
  - `C ≠ 0` and `0 < λ_u^f` (`0 < lamU`), ensuring both the denominator `2 λ_u^f σ₁²(Cᵀ)` of `φ'` and the lower bound `(1 / λ_u^f) I` on `R` are strictly positive;
  - `Q ⪰ 0` (`Q.PosSemidef`) and `0 < φ'` (`0 < darePhiPrime A C Q lamU`, required to invert `φ'` in `P'_{l0}`; automatically satisfied whenever `I ⪯ Q` via `one_le_darePhiPrime_of_one_le_Q`);
  - `IsUnit A` (invertibility of the discrete-time state transition matrix `A`), already assumed in the paper's proof in Section 6.1 (where `Δ A + I`, corresponding to `Aᵀ` at `Δ = 1`, is inverted) and also ensuring `P'_{l0} ≻ 0`;
  - `P_l^f - Q ≻ 0` (`(Plf - Q).PosDef`), required so `(P_l^f - Q)⁻¹` exists and is positive definite when reversing the Loewner inequality in Eq. (23) and forming the LMI block `T₁` (at the boundary `P_l^f = Q`, `(P_l^f - Q)⁻¹` is undefined and the LMI degenerates);
  - Sufficiency and conditional minimizer: because the proof in Section 6.1 establishes `P_l^f ⪯ P` from LMI feasibility alone without imposing continuity or coercivity on a generic scalar cost `c(R)`, the formalization proves the LMI feasibility guarantee (`dare_lower_bound_of_isFeasibleNoiseCov`) and packages it into the conditional minimizer statement (`dare_optimal_noiseCov_lower_bound`) for any feasible minimizer `R*` of `c(R)`.
- **Sections 6.1–6.2 conventions (`existsUnique_kalmanDARE_of_detectable_stabilizable`, `existsUnique_infiniteNoiseLyapunov`, `zeroNoiseRiccatiStep_le_of_isDARESolution`, `zeroNoiseDARE_eq_Q_and_le_dare_of_isUnit`)**:
  - Steady-state DARE existence and uniqueness under detectability of `(A, C)` and stabilizability of `(A, B Q^{1/2})` is formalized for the unique positive-semidefinite stabilizing solution (`Matrix.IsStabilizingDARE`), matching Anderson & Moore (1979).
  - Uniqueness of the infinite-noise bound `P^{ub}` is stated under Schur stability (`A.IsSchurStable`), and the zero-noise comparison `P^{lb} ⪯ P` is formalized via the one-step zero-noise inequality (`zeroNoiseRiccatiStep_le_of_isDARESolution`) together with the closed-form invertible-`C` identity `P^{lb} = Q ⪯ P` (`zeroNoiseDARE_eq_Q_and_le_dare_of_isUnit`, covering Section 7's `C = 2 I`).

## Source & Attribution

- **Title**: *Eigen Value Analysis in Lower Bounding Uncertainty of Kalman Filter Estimates*
- **Author(s)**: Niladri Das, Raktim Bhattacharya
- **Copyright**: Copyright © 2020 Niladri Das, Raktim Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.06029 (`arXiv:2003.06029v1`); arXiv eess.SP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package contains a complete Lean 4 formalization of the mathematical definitions, lemmas, and theorems in Niladri Das and Raktim Bhattacharya, *Eigen Value Analysis in Lower Bounding Uncertainty of Kalman Filter Estimates* (`arXiv:2003.06029v1`, compiled source `ifacconf_EALB.tex`). All declarations live inside `namespace Papers.arxiv_2003_06029` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2003_06029/KalmanFilter.lean`](Papers/arxiv_2003_06029/KalmanFilter.lean): Discrete-time linear time-invariant Kalman filter recursion (Section 3), Joseph-form covariance update, Discrete Algebraic Riccati Equation (DARE) characterization and uniqueness under detectability and stabilizability (Section 6 and Section 6.1), and Hermitian/singular-value Loewner inequalities (Section 5.2, Eqs. (13)–(14)).
- [`Papers/arxiv_2003_06029/UareLowerBound.lean`](Papers/arxiv_2003_06029/UareLowerBound.lean): Unified Algebraic Riccati Equation with measurement noise covariance `R` (`UARE-R`, Section 5.1, Eqs. (3)–(4)), CARE/DARE specializations (Section 5.1, Remarks 1(a)–(b)), Woodbury reformulation (Section 5.2, Eq. (12)), quadratic root analysis, scalar eigenvalue bound `φ`, and matrix lower bounds `P_{l0} ⪯ P` and `P_{l1} ⪯ P` (Section 5.2, Theorem 1, Eqs. (5)–(21)).
- [`Papers/arxiv_2003_06029/SensorCovarianceDesign.lean`](Papers/arxiv_2003_06029/SensorCovarianceDesign.lean): Linear matrix inequality (LMI) feasibility region and minimum-cost noise covariance design enforcing `P_l^f ⪯ P` (Section 6.1, Theorem 2), zero-noise and infinite-noise covariance bounds `[P^{lb}, P^{ub}]` (Section 6.2), diagonal covariance / `ℓ₁`-trace / synthetic privacy noise specialization (Section 6, Remarks 2, and Section 7), and concrete `Fin 2` non-vacuity witnesses.

## Formalized Results

| Paper Location | Lean Declaration (`Papers.arxiv_2003_06029.*`) | Summary |
|:--- |:--- |:--- |
| Section 3 (Kalman filter equations) | `kalmanGain`, `kalmanPriorMean`, `kalmanPriorCov`, `kalmanPostMean`, `kalmanPostCov`, `kalmanFilterSeq` | Discrete-time LTI Kalman filter time/measurement updates |
| Section 3 | `kalmanPostCov_eq_joseph`, `posSemidef_kalmanPostCov`, `kalmanPriorCov_kalmanPostCov_eq_riccatiStep` | Joseph-form posterior covariance and reduction to `Matrix.riccatiStep` |
| Section 5.1 (Eqs. (3)–(4)) | `uareResidual`, `IsUARESolution`, `uarerResidual`, `IsUARERSolution` | `UARE` and `UARE-R` residuals and positive-definite solution predicates |
| Section 5.1 (Remarks 1(a)–(b)) | `uarerResidual_one_eq_uareResidual`, `uarerResidual_zero_eq_care`, `uarerResidual_one_eq_dareResidual` | Reduction of `UARE-R` to `UARE` (`R = I`), `CARE` (`Δ = 0`), and `DARE` (`Δ = 1`) |
| Section 5.2 (Eqs. (13)–(14)) | `posDef_inv_le_minEigenvalue_inv_smul_one`, `mul_transpose_le_sq_singularValues_zero`, `mul_posSemidef_mul_transpose_le` | Spectral and singular-value Loewner inequalities |
| Section 5.2 (Eqs. (9), (12), (15)) | `uarer_quad_identity`, `uarer_woodbury_form`, `uarer_step_lower_bound` | Quadratic expansion, Woodbury inverse identity, and step lower bound |
| Section 5.2 (Eqs. (7)–(8), (19)) | `uarerQuadRoot`, `uarerPhi`, `uarer_phi_le_minEigenvalue` | Quadratic-root lower bound `φ ≤ λ_{min}(P)` |
| Section 5.2 (Theorem 1, Eqs. (5)–(6), (20)–(21)) | `uarerLowerBound₀`, `uarerLowerBound₁`, `uarer_lowerBound₀_le`, `uarer_lowerBound₁_le`, `dare_lowerBound₁_le` | Matrix lower bounds `P_{l0} ⪯ P` and `P_{l1} ⪯ P` for `UARE-R` and `DARE` |
| Section 6 & Section 6.1 (DARE) | `dareResidual`, `IsDARESolution`, `existsUnique_kalmanDARE_of_detectable_stabilizable` | Steady-state Kalman DARE existence and uniqueness under detectability and stabilizability |
| Section 6.1 (Theorem 2 proof, Eqs. (22)–(23) & LMI displays) | `darePhiPrime`, `dareLowerBound₀Prime`, `dareLmiBlock₁₁`, `IsFeasibleNoiseCov`, `darePhiPrime_le_uarerPhi`, `dareLowerBound₀Prime_le`, `fromBlocks_lmi_iff_quadOverLin_le` | Monotone parameter bound `φ' ≤ φ`, `P'_{l0} ⪯ P_{l0}`, and Schur-complement LMI equivalence |
| Section 6.1 (Theorem 2) | `dare_lower_bound_of_isFeasibleNoiseCov`, `dare_optimal_noiseCov_lower_bound` | LMI feasibility and cost-optimal noise covariance guarantee `P_l^f ⪯ P` |
| Section 6.2 (`P^{lb}`, `P^{ub}`) | `IsZeroNoiseDARE`, `IsInfiniteNoiseLyapunov`, `existsUnique_infiniteNoiseLyapunov`, `dare_le_infiniteNoiseLyapunov`, `zeroNoiseRiccatiStep_le_of_isDARESolution`, `zeroNoiseDARE_eq_Q_and_le_dare_of_isUnit`, `convex_comb_mem_covariance_interval` | Zero-noise and infinite-noise covariance interval `[P^{lb}, P^{ub}]` and convex interpolation |
| Section 6 (Remarks 2) & Section 7 (`R = diag(λ)`, `R = R_a + R_s`) | `isFeasibleNoiseCov_diagonal_iff`, `trace_diagonal_eq_l1`, `synthetic_noise_posSemidef` | Diagonal covariance LMI, `ℓ₁` trace objective, and additive synthetic privacy noise decomposition |
| Section 7 (Non-vacuity) | `fin2_thm2_feasible_witness`, `fin2_thm2_lower_bound_witness` | Explicit `Fin 2` linear-Gaussian system witnessing joint satisfaction of Theorem 2 hypotheses and `P_l^f ⪯ P` |

## Scope

- Every mathematical definition, lemma, and theorem in the compiled TeX source (`ifacconf_EALB.tex`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- Section 7 also reports a 10-sensor MATLAB/CVX numerical experiment (`onlyplot.eps`, with unspecified matrix `A`); the mathematical structure of Section 7 (diagonal covariance specialization, `ℓ₁` trace cost, convex interpolation between `P^{lb}` and `P^{ub}`, additive synthetic noise `R = R_a + R_s`, and a concrete `Fin 2` analytical witness) is formalized in `SensorCovarianceDesign.lean`.
