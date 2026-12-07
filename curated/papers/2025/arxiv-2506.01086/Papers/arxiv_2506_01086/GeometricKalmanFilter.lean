module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Baran, Ronny Bergmann, "A geometric perspective of state estimation using Kalman filters",
arXiv:2506.01086 (v1), https://arxiv.org/abs/2506.01086v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2506_01086.ManifoldFoundations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Geometric Discrete Kalman Filters, Extended Kalman Filter, and Specializations
(`arXiv:2506.01086v1`)

Formalization of Section III.A (Discrete Kalman filters, Eqs. (9)–(16)), Section III.A.1 (Extended
Kalman filter, Eqs. (17)–(22)), and Section III.B (Specializations: Euclidean EKF, Euclidean
error-state Kalman filter, and Lie-group invariant Kalman filter) of Mateusz Baran and Ronny
Bergmann, *A geometric perspective of state estimation using Kalman filters* (`arXiv:2506.01086v1`,
`content.tex`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Discrete geometric Kalman filter update & MAP objectives (Section III.A)**:
  - `Papers.arxiv_2506_01086.expectedObservation`,
    `Papers.arxiv_2506_01086.measurementResidual`,
    `Papers.arxiv_2506_01086.concentratedGaussianCost`,
    `Papers.arxiv_2506_01086.expWrappedGaussianCost`,
    `Papers.arxiv_2506_01086.expWrappedFlatMeasCost`,
    `Papers.arxiv_2506_01086.expWrappedQuadraticCost`,
    `Papers.arxiv_2506_01086.concentratedGaussianCost_nonneg`,
    `Papers.arxiv_2506_01086.expWrappedGaussianCost_eq_concentrated_of_flat`,
    `Papers.arxiv_2506_01086.expWrappedQuadraticCost_eq_concentrated_of_flat`,
    `Papers.arxiv_2506_01086.neg_two_mul_log_concentratedGaussian_bayes`,
    `Papers.arxiv_2506_01086.isMaxOn_concentratedGaussian_bayes_iff_isMinOn_cost`,
    `Papers.arxiv_2506_01086.neg_two_mul_log_expWrappedNormal_bayes`,
    `Papers.arxiv_2506_01086.isMaxOn_expWrappedNormal_bayes_iff_isMinOn_cost`,
    `Papers.arxiv_2506_01086.printed_c2_cost_at_pPred_eq_zero`,
    `Papers.arxiv_2506_01086.printed_c2_trivial_minimizer`,
    `Papers.arxiv_2506_01086.printed_c2_vs_observation_counterexample`,
    `Papers.arxiv_2506_01086.geometricStateUpdate`,
    `Papers.arxiv_2506_01086.geometricCovReset`.
- **Geometric Extended Kalman Filter & Gauss–Newton MAP optimality (Section III.A.1)**:
  - `Papers.arxiv_2506_01086.ekfPredictMean`,
    `Papers.arxiv_2506_01086.chartParamDynamics`,
    `Papers.arxiv_2506_01086.chartParamMeas`,
    `Papers.arxiv_2506_01086.ekfPredictCov`,
    `Papers.arxiv_2506_01086.ekfInnovCov`,
    `Papers.arxiv_2506_01086.ekfGain`,
    `Papers.arxiv_2506_01086.posSemidef_ekfPredictCov`,
    `Papers.arxiv_2506_01086.posDef_ekfInnovCov`,
    `Papers.arxiv_2506_01086.ekf_preTransport_cov_eq_measUpdateCov`,
    `Papers.arxiv_2506_01086.posDef_posteriorPrecision`,
    `Papers.arxiv_2506_01086.posteriorPrecision_mul_kalmanGain`,
    `Papers.arxiv_2506_01086.concentratedGaussianCost_linear_eq_add_quad`,
    `Papers.arxiv_2506_01086.isMinOn_concentratedGaussianCost_kalmanUpdate`.
- **Specializations (Section III.B)**:
  - `Papers.arxiv_2506_01086.euclidean_ekf_stateUpdate`,
    `Papers.arxiv_2506_01086.euclidean_ekf_covUpdate`,
    `Papers.arxiv_2506_01086.eskf_fderiv_state_eq`,
    `Papers.arxiv_2506_01086.eskf_fderiv_noise_eq`,
    `Papers.arxiv_2506_01086.ikf_leftInvariant_chartDynamics_eq`,
    `Papers.arxiv_2506_01086.ikf_rightInvariant_chartDynamics_eq`,
    `Papers.arxiv_2506_01086.groupAffine_leftError_eq`,
    `Papers.arxiv_2506_01086.groupAffine_rightError_eq`,
    `Papers.arxiv_2506_01086.mkf_unitary_rightError_eq`.
- **Non-vacuity witnesses**:
  - `Papers.arxiv_2506_01086.witness_ekf_and_kalman_map_2x2`.

## Source correspondence

`content.tex`:
- Section III.A, expected observation, residual, Bayes-to-MAP equivalence, MAP cost objectives,
  state update, and covariance parallel-transport reset (lines 268–337, Eqs. (9)–(16)):
  `expectedObservation`, `measurementResidual`, `concentratedGaussianCost`,
  `expWrappedGaussianCost`, `expWrappedQuadraticCost`,
  `isMaxOn_concentratedGaussian_bayes_iff_isMinOn_cost`,
  `isMaxOn_expWrappedNormal_bayes_iff_isMinOn_cost`, `geometricStateUpdate`,
  `geometricCovReset`.
- Section III.A.1, Extended Kalman filter and linear-Gaussian Gauss–Newton MAP optimality
  (lines 341–383, Eqs. (17)–(22)): `ekfPredictMean`, `chartParamDynamics`, `chartParamMeas`,
  `ekfPredictCov`, `ekfInnovCov`, `ekfGain`, `isMinOn_concentratedGaussianCost_kalmanUpdate`.
- Section III.B, specializations to Euclidean EKF, Euclidean ESKF, Multiplicative KF on unitary
  groups, and Lie-group invariant KF (lines 436–448): `euclidean_ekf_stateUpdate`,
  `eskf_fderiv_state_eq`, `mkf_unitary_rightError_eq`, `ikf_leftInvariant_chartDynamics_eq`,
  `ikf_rightInvariant_chartDynamics_eq`, `groupAffine_leftError_eq`, `groupAffine_rightError_eq`.

## Formalization notes

1. In Section III.A (line 294 of `content.tex`), the measurement
   residual coordinate vector $c_2(p)$ in Eq. (12) is printed as
   $c_{B_{o_{\mathrm{e}}}}(\log_{o_{\mathrm{e}}} h(p, q_n, 0, t_n))$ with
   $o_{\mathrm{e}} = h(p_{n|n-1}, q_n, 0, t_n)$, omitting the observation $z_n$ (cf. Eq. (10),
   line 274). `printed_c2_trivial_minimizer` proves that $p_{n|n-1}$ trivially minimizes the
   printed objective with value `0` for every $z_n$, while
   `printed_c2_vs_observation_counterexample` demonstrates on $\mathbb{R}^1$ that incorporating
   $z_n$ moves the minimizer away from $p_{n|n-1}$.
2. In Section III.A.1 (line 375 of `content.tex`), the measurement
   noise Jacobian is introduced as $V_n$ (evaluated at $\varphi_{n,1}(p_{p|p-1})$) and subsequently
   written $W_n$ in Eq. (21) (line 379), Eq. (27) (line 428), and Eq. (29) (line 461). We use the
   consistent symbol `W` throughout `ekfInnovCov` and `ekfGain`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2506_01086

section DiscreteGeometricKF

/-- Expected observation $o_{\mathrm{e}} = h(p_{n|n-1}, q_n, 0, t_n) \in \mathcal{N}$ at zero
measurement noise (Eq. (9), line 269). -/
def expectedObservation {M N Q : Type*} {dN : ℕ}
    (hMeas : M → Q → (Fin dN → ℝ) → ℝ → N) (pPred : M) (qn : Q) (tn : ℝ) : N :=
  hMeas pPred qn 0 tn

/-- Definitional expansion of `expectedObservation`. -/
theorem expectedObservation_def {M N Q : Type*} {dN : ℕ}
    (hMeas : M → Q → (Fin dN → ℝ) → ℝ → N) (pPred : M) (qn : Q) (tn : ℝ) :
    expectedObservation hMeas pPred qn tn = hMeas pPred qn 0 tn := by
  rw [expectedObservation]

/-- Measurement residual $y_n = \log_{o_{\mathrm{e}}}(z_n) \in T_{o_{\mathrm{e}}}\mathcal{N}$
(Eq. (10), line 274). -/
def measurementResidual {N VN : Type*} (logN : N → N → VN) (oExp z : N) : VN :=
  logN oExp z

/-- Definitional expansion of `measurementResidual`. -/
theorem measurementResidual_def {N VN : Type*} (logN : N → N → VN) (oExp z : N) :
    measurementResidual logN oExp z = logN oExp z := by
  rw [measurementResidual]

/-- Concentrated Gaussian MAP optimization objective
$J_c(p) = c_1(p)^{\mathrm{T}} P_{n|n-1}^{-1} c_1(p) + c_2(p)^{\mathrm{T}} R_n^{-1} c_2(p)$
(Eq. (12), line 288). -/
def concentratedGaussianCost {M : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ) (p : M) : ℝ :=
  (c₁ p) ⬝ᵥ (PPredInv *ᵥ (c₁ p)) + (c₂ p) ⬝ᵥ (RInv *ᵥ (c₂ p))

/-- Definitional expansion of `concentratedGaussianCost`. -/
theorem concentratedGaussianCost_def {M : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ) (p : M) :
    concentratedGaussianCost c₁ c₂ PPredInv RInv p =
      (c₁ p) ⬝ᵥ (PPredInv *ᵥ (c₁ p)) + (c₂ p) ⬝ᵥ (RInv *ᵥ (c₂ p)) := by
  rw [concentratedGaussianCost]

/-- Exponential wrapped normal MAP optimization objective
$J_w(p) = c_1(p)^{\mathrm{T}} P_{n|n-1}^{-1} c_1(p) + c_2(p)^{\mathrm{T}} R_n^{-1} c_2(p)
- 2 \log \nu_{p_{n|n-1}}(p) - 2 \log \nu_{o_{\mathrm{e}}}(h(p, q_n, 0, t_n))$
(Eq. (13), line 304). -/
noncomputable def expWrappedGaussianCost {M N : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    (νM : M → ℝ) (νN : N → ℝ) (h₀ : M → N) (p : M) : ℝ :=
  concentratedGaussianCost c₁ c₂ PPredInv RInv p - 2 * Real.log (νM p) - 2 * Real.log (νN (h₀ p))

/-- Definitional expansion of `expWrappedGaussianCost`. -/
theorem expWrappedGaussianCost_def {M N : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    (νM : M → ℝ) (νN : N → ℝ) (h₀ : M → N) (p : M) :
    expWrappedGaussianCost c₁ c₂ PPredInv RInv νM νN h₀ p =
      concentratedGaussianCost c₁ c₂ PPredInv RInv p -
        2 * Real.log (νM p) - 2 * Real.log (νN (h₀ p)) := by
  rw [expWrappedGaussianCost]

/-- Flat-measurement specialization of `expWrappedGaussianCost` keeping only the state-space
volume density correction $-2 \log \nu_{p_{n|n-1}}(p)$ (line 310). -/
noncomputable def expWrappedFlatMeasCost {M : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    (νM : M → ℝ) (p : M) : ℝ :=
  concentratedGaussianCost c₁ c₂ PPredInv RInv p - 2 * Real.log (νM p)

/-- Definitional expansion of `expWrappedFlatMeasCost`. -/
theorem expWrappedFlatMeasCost_def {M : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    (νM : M → ℝ) (p : M) :
    expWrappedFlatMeasCost c₁ c₂ PPredInv RInv νM p =
      concentratedGaussianCost c₁ c₂ PPredInv RInv p - 2 * Real.log (νM p) := by
  rw [expWrappedFlatMeasCost]

/-- Quadratic Taylor approximation of `expWrappedFlatMeasCost` around $p_{n|n-1}$ using the
gradient and Hessian of $\log \nu_{p_{n|n-1}}$ (Eq. (14), line 315). -/
def expWrappedQuadraticCost {M : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    (gradLogν : Fin d → ℝ) (hessLogν : Matrix (Fin d) (Fin d) ℝ) (p : M) : ℝ :=
  concentratedGaussianCost c₁ c₂ PPredInv RInv p -
    2 * (gradLogν ⬝ᵥ (c₁ p)) - (c₁ p) ⬝ᵥ (hessLogν *ᵥ (c₁ p))

/-- Definitional expansion of `expWrappedQuadraticCost`. -/
theorem expWrappedQuadraticCost_def {M : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    (gradLogν : Fin d → ℝ) (hessLogν : Matrix (Fin d) (Fin d) ℝ) (p : M) :
    expWrappedQuadraticCost c₁ c₂ PPredInv RInv gradLogν hessLogν p =
      concentratedGaussianCost c₁ c₂ PPredInv RInv p -
        2 * (gradLogν ⬝ᵥ (c₁ p)) - (c₁ p) ⬝ᵥ (hessLogν *ᵥ (c₁ p)) := by
  rw [expWrappedQuadraticCost]

/-- When `PPredInv` and `RInv` are positive semidefinite, `concentratedGaussianCost` is
nonnegative everywhere. -/
theorem concentratedGaussianCost_nonneg {M : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    {PPredInv : Matrix (Fin d) (Fin d) ℝ} (hP : PPredInv.PosSemidef)
    {RInv : Matrix (Fin dN) (Fin dN) ℝ} (hR : RInv.PosSemidef) (p : M) :
    0 ≤ concentratedGaussianCost c₁ c₂ PPredInv RInv p := by
  rw [concentratedGaussianCost_def]
  have h1 : 0 ≤ (c₁ p) ⬝ᵥ (PPredInv *ᵥ (c₁ p)) := by
    have h0 := hP.2 (Finsupp.equivFunOnFinite.symm (c₁ p))
    simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h0
  have h2 : 0 ≤ (c₂ p) ⬝ᵥ (RInv *ᵥ (c₂ p)) := by
    have h0 := hR.2 (Finsupp.equivFunOnFinite.symm (c₂ p))
    simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h0
  exact add_nonneg h1 h2

/-- At a point `p₀` with `c₁ p₀ = 0` and `c₂ p₀ = 0`, `concentratedGaussianCost` vanishes. -/
theorem concentratedGaussianCost_eq_zero_of_zero {M : Type*} {d dN : ℕ}
    {c₁ : M → Fin d → ℝ} {c₂ : M → Fin dN → ℝ}
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ) {p₀ : M}
    (h1 : c₁ p₀ = 0) (h2 : c₂ p₀ = 0) :
    concentratedGaussianCost c₁ c₂ PPredInv RInv p₀ = 0 := by
  simp [concentratedGaussianCost_def, h1, h2]

/-- When the measurement-space volume density satisfies `νN (h₀ p) = 1`, `expWrappedGaussianCost`
reduces to `expWrappedFlatMeasCost`. -/
theorem expWrappedGaussianCost_eq_flatMeas_of_unit {M N : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    (νM : M → ℝ) {νN : N → ℝ} {h₀ : M → N} {p : M} (hνN : νN (h₀ p) = 1) :
    expWrappedGaussianCost c₁ c₂ PPredInv RInv νM νN h₀ p =
      expWrappedFlatMeasCost c₁ c₂ PPredInv RInv νM p := by
  simp [expWrappedGaussianCost_def, expWrappedFlatMeasCost_def, hνN]

/-- On flat manifolds where `νM p = 1` and `νN (h₀ p) = 1`, `expWrappedGaussianCost` reduces
identically to `concentratedGaussianCost` (line 308). -/
theorem expWrappedGaussianCost_eq_concentrated_of_flat {M N : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    {νM : M → ℝ} {νN : N → ℝ} {h₀ : M → N} {p : M}
    (hνM : νM p = 1) (hνN : νN (h₀ p) = 1) :
    expWrappedGaussianCost c₁ c₂ PPredInv RInv νM νN h₀ p =
      concentratedGaussianCost c₁ c₂ PPredInv RInv p := by
  simp [expWrappedGaussianCost_def, hνM, hνN]

/-- When `gradLogν = 0` and `hessLogν = 0`, `expWrappedQuadraticCost` reduces identically to
`concentratedGaussianCost`. -/
theorem expWrappedQuadraticCost_eq_concentrated_of_flat {M : Type*} {d dN : ℕ}
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ) (p : M) :
    expWrappedQuadraticCost c₁ c₂ PPredInv RInv 0 0 p =
      concentratedGaussianCost c₁ c₂ PPredInv RInv p := by
  simp [expWrappedQuadraticCost_def]

/-- Bayes posterior negative log-likelihood identity for concentrated Gaussians (Section III.A,
Eq. (11) $\to$ Eq. (12), lines 278–288):
$-2 \log(p_{\mathrm{pdf},c}(c_2(p); R) \cdot p_{\mathrm{pdf},c}(c_1(p); P))
= -2 \log(A_2 A_1) + J_c(p)$. -/
theorem neg_two_mul_log_concentratedGaussian_bayes {M : Type*} {d dN : ℕ}
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPred : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin dN) (Fin dN) ℝ) (p : M) :
    -(2 : ℝ) * Real.log (concentratedGaussianDensity A₂ (c₂ p) R *
        concentratedGaussianDensity A₁ (c₁ p) PPred) =
      -(2 : ℝ) * Real.log (A₂ * A₁) + concentratedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ p := by
  rw [concentratedGaussianDensity_def, concentratedGaussianDensity_def,
    concentratedGaussianCost_def]
  have hprod :
      (A₂ * Real.exp (-(1 / 2 : ℝ) * ((c₂ p) ⬝ᵥ (R⁻¹ *ᵥ (c₂ p))))) *
          (A₁ * Real.exp (-(1 / 2 : ℝ) * ((c₁ p) ⬝ᵥ (PPred⁻¹ *ᵥ (c₁ p))))) =
        (A₂ * A₁) * Real.exp (-(1 / 2 : ℝ) * ((c₂ p) ⬝ᵥ (R⁻¹ *ᵥ (c₂ p))) +
          -(1 / 2 : ℝ) * ((c₁ p) ⬝ᵥ (PPred⁻¹ *ᵥ (c₁ p)))) := by
    rw [Real.exp_add]
    ring
  rw [hprod, Real.log_mul (mul_ne_zero hA₂.ne' hA₁.ne') (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Equivalence between maximizing the concentrated Gaussian Bayes posterior density and
minimizing the MAP cost `concentratedGaussianCost` on any subset `S : Set M` (Eq. (12),
lines 285–288). -/
theorem isMaxOn_concentratedGaussian_bayes_iff_isMinOn_cost {M : Type*} {d dN : ℕ}
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPred : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin dN) (Fin dN) ℝ)
    (S : Set M) (pStar : M) :
    IsMaxOn (fun p ↦ concentratedGaussianDensity A₂ (c₂ p) R *
        concentratedGaussianDensity A₁ (c₁ p) PPred) S pStar ↔
      IsMinOn (concentratedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹) S pStar := by
  have hpos : ∀ p : M, 0 < concentratedGaussianDensity A₂ (c₂ p) R *
      concentratedGaussianDensity A₁ (c₁ p) PPred := fun p ↦ by
    rw [concentratedGaussianDensity_def, concentratedGaussianDensity_def]
    exact mul_pos (mul_pos hA₂ (Real.exp_pos _)) (mul_pos hA₁ (Real.exp_pos _))
  constructor <;> intro h p hp
  · have hle : concentratedGaussianDensity A₂ (c₂ p) R *
        concentratedGaussianDensity A₁ (c₁ p) PPred ≤
        concentratedGaussianDensity A₂ (c₂ pStar) R *
        concentratedGaussianDensity A₁ (c₁ pStar) PPred := h hp
    have hlog : Real.log (concentratedGaussianDensity A₂ (c₂ p) R *
        concentratedGaussianDensity A₁ (c₁ p) PPred) ≤
        Real.log (concentratedGaussianDensity A₂ (c₂ pStar) R *
        concentratedGaussianDensity A₁ (c₁ pStar) PPred) :=
      Real.log_le_log (hpos p) hle
    have hneg : -(2 : ℝ) * Real.log (concentratedGaussianDensity A₂ (c₂ pStar) R *
        concentratedGaussianDensity A₁ (c₁ pStar) PPred) ≤
        -(2 : ℝ) * Real.log (concentratedGaussianDensity A₂ (c₂ p) R *
        concentratedGaussianDensity A₁ (c₁ p) PPred) :=
      mul_le_mul_of_nonpos_left hlog (by norm_num)
    rw [neg_two_mul_log_concentratedGaussian_bayes hA₁ hA₂ c₁ c₂ PPred R pStar,
      neg_two_mul_log_concentratedGaussian_bayes hA₁ hA₂ c₁ c₂ PPred R p] at hneg
    exact le_of_add_le_add_left hneg
  · have hcost : concentratedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ pStar ≤
        concentratedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ p := h hp
    have hadd : -(2 : ℝ) * Real.log (A₂ * A₁) +
        concentratedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ pStar ≤
        -(2 : ℝ) * Real.log (A₂ * A₁) +
        concentratedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ p :=
      add_le_add_right hcost _
    rw [← neg_two_mul_log_concentratedGaussian_bayes hA₁ hA₂ c₁ c₂ PPred R pStar,
      ← neg_two_mul_log_concentratedGaussian_bayes hA₁ hA₂ c₁ c₂ PPred R p] at hadd
    have hlog : Real.log (concentratedGaussianDensity A₂ (c₂ p) R *
        concentratedGaussianDensity A₁ (c₁ p) PPred) ≤
        Real.log (concentratedGaussianDensity A₂ (c₂ pStar) R *
        concentratedGaussianDensity A₁ (c₁ pStar) PPred) := by linarith
    exact (Real.log_le_log_iff (hpos p) (hpos pStar)).mp hlog

/-- Bayes posterior negative log-likelihood identity for exponential wrapped normal densities
(Section III.A, Eq. (11) $\to$ Eq. (13), lines 300–307):
$-2 \log(p_{\mathrm{pdf},w}(c_2(p); \nu_{\mathcal{N}}(h_0(p)), R) \cdot
p_{\mathrm{pdf},w}(c_1(p); \nu_{\mathcal{M}}(p), P)) = -2 \log(B_2 B_1) + J_w(p)$. -/
theorem neg_two_mul_log_expWrappedNormal_bayes {M N : Type*} {d dN : ℕ}
    {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    {νM : M → ℝ} {νN : N → ℝ} {h₀ : M → N} {p : M}
    (hνM : 0 < νM p) (hνN : 0 < νN (h₀ p))
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPred : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin dN) (Fin dN) ℝ) :
    -(2 : ℝ) * Real.log (expWrappedNormalDensity B₂ (νN (h₀ p)) (c₂ p) R *
        expWrappedNormalDensity B₁ (νM p) (c₁ p) PPred) =
      -(2 : ℝ) * Real.log (B₂ * B₁) +
        expWrappedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ νM νN h₀ p := by
  rw [expWrappedNormalDensity_def, expWrappedNormalDensity_def,
    expWrappedGaussianCost_def, concentratedGaussianCost_def]
  have hprod :
      (B₂ * νN (h₀ p) * Real.exp (-(1 / 2 : ℝ) * ((c₂ p) ⬝ᵥ (R⁻¹ *ᵥ (c₂ p))))) *
          (B₁ * νM p * Real.exp (-(1 / 2 : ℝ) * ((c₁ p) ⬝ᵥ (PPred⁻¹ *ᵥ (c₁ p))))) =
        ((B₂ * B₁) * νM p * νN (h₀ p)) *
          Real.exp (-(1 / 2 : ℝ) * ((c₂ p) ⬝ᵥ (R⁻¹ *ᵥ (c₂ p))) +
            -(1 / 2 : ℝ) * ((c₁ p) ⬝ᵥ (PPred⁻¹ *ᵥ (c₁ p)))) := by
    rw [Real.exp_add]
    ring
  have hB12 : B₂ * B₁ ≠ 0 := mul_ne_zero hB₂.ne' hB₁.ne'
  rw [hprod, Real.log_mul (mul_ne_zero (mul_ne_zero hB12 hνM.ne') hνN.ne') (Real.exp_ne_zero _),
    Real.log_mul (mul_ne_zero hB12 hνM.ne') hνN.ne',
    Real.log_mul hB12 hνM.ne', Real.log_exp]
  ring

/-- Equivalence between maximizing the exponential wrapped normal Bayes posterior density and
minimizing the MAP cost `expWrappedGaussianCost` on any subset `S : Set M` containing `pStar`
(Eq. (13), lines 300–307). -/
theorem isMaxOn_expWrappedNormal_bayes_iff_isMinOn_cost {M N : Type*} {d dN : ℕ}
    {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    {νM : M → ℝ} {νN : N → ℝ} {h₀ : M → N} {S : Set M}
    (hνM : ∀ p ∈ S, 0 < νM p) (hνN : ∀ p ∈ S, 0 < νN (h₀ p))
    (c₁ : M → Fin d → ℝ) (c₂ : M → Fin dN → ℝ)
    (PPred : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin dN) (Fin dN) ℝ)
    {pStar : M} (hpStar : pStar ∈ S) :
    IsMaxOn (fun p ↦ expWrappedNormalDensity B₂ (νN (h₀ p)) (c₂ p) R *
        expWrappedNormalDensity B₁ (νM p) (c₁ p) PPred) S pStar ↔
      IsMinOn (expWrappedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ νM νN h₀) S pStar := by
  have hpos : ∀ p ∈ S, 0 < expWrappedNormalDensity B₂ (νN (h₀ p)) (c₂ p) R *
      expWrappedNormalDensity B₁ (νM p) (c₁ p) PPred := fun p hp ↦ by
    rw [expWrappedNormalDensity_def, expWrappedNormalDensity_def]
    exact mul_pos (mul_pos (mul_pos hB₂ (hνN p hp)) (Real.exp_pos _))
      (mul_pos (mul_pos hB₁ (hνM p hp)) (Real.exp_pos _))
  constructor <;> intro h p hp
  · have hle : expWrappedNormalDensity B₂ (νN (h₀ p)) (c₂ p) R *
        expWrappedNormalDensity B₁ (νM p) (c₁ p) PPred ≤
        expWrappedNormalDensity B₂ (νN (h₀ pStar)) (c₂ pStar) R *
        expWrappedNormalDensity B₁ (νM pStar) (c₁ pStar) PPred := h hp
    have hlog : Real.log (expWrappedNormalDensity B₂ (νN (h₀ p)) (c₂ p) R *
        expWrappedNormalDensity B₁ (νM p) (c₁ p) PPred) ≤
        Real.log (expWrappedNormalDensity B₂ (νN (h₀ pStar)) (c₂ pStar) R *
        expWrappedNormalDensity B₁ (νM pStar) (c₁ pStar) PPred) :=
      Real.log_le_log (hpos p hp) hle
    have hneg : -(2 : ℝ) * Real.log (expWrappedNormalDensity B₂ (νN (h₀ pStar)) (c₂ pStar) R *
        expWrappedNormalDensity B₁ (νM pStar) (c₁ pStar) PPred) ≤
        -(2 : ℝ) * Real.log (expWrappedNormalDensity B₂ (νN (h₀ p)) (c₂ p) R *
        expWrappedNormalDensity B₁ (νM p) (c₁ p) PPred) :=
      mul_le_mul_of_nonpos_left hlog (by norm_num)
    rw [neg_two_mul_log_expWrappedNormal_bayes hB₁ hB₂ (hνM pStar hpStar) (hνN pStar hpStar)
        c₁ c₂ PPred R,
      neg_two_mul_log_expWrappedNormal_bayes hB₁ hB₂ (hνM p hp) (hνN p hp)
        c₁ c₂ PPred R] at hneg
    exact le_of_add_le_add_left hneg
  · have hcost : expWrappedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ νM νN h₀ pStar ≤
        expWrappedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ νM νN h₀ p := h hp
    have hadd : -(2 : ℝ) * Real.log (B₂ * B₁) +
        expWrappedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ νM νN h₀ pStar ≤
        -(2 : ℝ) * Real.log (B₂ * B₁) +
        expWrappedGaussianCost c₁ c₂ PPred⁻¹ R⁻¹ νM νN h₀ p :=
      add_le_add_right hcost _
    rw [← neg_two_mul_log_expWrappedNormal_bayes hB₁ hB₂ (hνM pStar hpStar) (hνN pStar hpStar)
        c₁ c₂ PPred R,
      ← neg_two_mul_log_expWrappedNormal_bayes hB₁ hB₂ (hνM p hp) (hνN p hp)
        c₁ c₂ PPred R] at hadd
    have hlog : Real.log (expWrappedNormalDensity B₂ (νN (h₀ p)) (c₂ p) R *
        expWrappedNormalDensity B₁ (νM p) (c₁ p) PPred) ≤
        Real.log (expWrappedNormalDensity B₂ (νN (h₀ pStar)) (c₂ pStar) R *
        expWrappedNormalDensity B₁ (νM pStar) (c₁ pStar) PPred) := by linarith
    exact (Real.log_le_log_iff (hpos p hp) (hpos pStar hpStar)).mp hlog

/-- Counterexample witness for Eq. (12) (`content.tex:294`): with the printed
observation-independent residual $c_2(p) = c_{B_{o_{\mathrm{e}}}}(\log_{o_{\mathrm{e}}}
h(p, q_n, 0, t_n))$ where $o_{\mathrm{e}} = h(p_{n|n-1}, q_n, 0, t_n)$, the MAP objective vanishes
identically at $p = p_{n|n-1}$. -/
theorem printed_c2_cost_at_pPred_eq_zero {M N V VN : Type*} [Zero V] [Zero VN] {d dN : ℕ}
    (logM : M → M → V) (coordM : V → Fin d → ℝ)
    (logN : N → N → VN) (coordN : VN → Fin dN → ℝ)
    (h₀ : M → N) (pPred : M)
    (PPredInv : Matrix (Fin d) (Fin d) ℝ) (RInv : Matrix (Fin dN) (Fin dN) ℝ)
    (hlogM : logM pPred pPred = 0) (hlogN : logN (h₀ pPred) (h₀ pPred) = 0)
    (hcoordM : coordM 0 = 0) (hcoordN : coordN 0 = 0) :
    concentratedGaussianCost (fun p ↦ coordM (logM pPred p))
      (fun p ↦ coordN (logN (h₀ pPred) (h₀ p))) PPredInv RInv pPred = 0 :=
  concentratedGaussianCost_eq_zero_of_zero PPredInv RInv
    (by rw [hlogM, hcoordM]) (by rw [hlogN, hcoordN])

/-- Counterexample for Eq. (12) (`content.tex:294`): because the printed formula for
$c_2(p)$ omits the measurement $z_n$ and evaluates $\log_{o_{\mathrm{e}}}$ at
$o_{\mathrm{e}} = h(p_{n|n-1}, q_n, 0, t_n)$, the prior prediction $p_{n|n-1}$ is unconditionally
a global minimizer of the printed MAP cost with minimum value `0` for every observation $z_n$. -/
theorem printed_c2_trivial_minimizer {M N V VN : Type*} [Zero V] [Zero VN] {d dN : ℕ}
    (logM : M → M → V) (coordM : V → Fin d → ℝ)
    (logN : N → N → VN) (coordN : VN → Fin dN → ℝ)
    (h₀ : M → N) (pPred : M)
    {PPredInv : Matrix (Fin d) (Fin d) ℝ} (hP : PPredInv.PosSemidef)
    {RInv : Matrix (Fin dN) (Fin dN) ℝ} (hR : RInv.PosSemidef)
    (hlogM : logM pPred pPred = 0) (hlogN : logN (h₀ pPred) (h₀ pPred) = 0)
    (hcoordM : coordM 0 = 0) (hcoordN : coordN 0 = 0) :
    IsMinOn (concentratedGaussianCost (fun p ↦ coordM (logM pPred p))
      (fun p ↦ coordN (logN (h₀ pPred) (h₀ p))) PPredInv RInv) Set.univ pPred := by
  intro p _
  rw [printed_c2_cost_at_pPred_eq_zero logM coordM logN coordN h₀ pPred PPredInv RInv
    hlogM hlogN hcoordM hcoordN]
  exact concentratedGaussianCost_nonneg _ _ hP hR p

/-- Concrete Euclidean counterexample showing that once the observation $z = [2]$ enters the
measurement residual $c_2(p) = z - H p$ (with $p_{n|n-1} = 0$, $H = I_1$, $P = I_1$, $R = I_1$),
the state $p = [1]$ achieves cost `2 < 4` at $p = 0$, so $p_{n|n-1} = 0$ is no longer a global
minimizer. -/
theorem printed_c2_vs_observation_counterexample :
    let J := concentratedGaussianCost (fun p : Fin 1 → ℝ ↦ p - 0)
      (fun p : Fin 1 → ℝ ↦ (![2] : Fin 1 → ℝ) - (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ p)
      (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
    J ![1] = 2 ∧ J 0 = 4 ∧ J ![1] < J 0 ∧ ¬IsMinOn J Set.univ 0 := by
  intro J
  have h1 : J ![1] = 2 := by
    simp only [J, concentratedGaussianCost_def, inv_one, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.cons_val_zero, Pi.sub_apply, Pi.zero_apply]
    norm_num
  have h0 : J 0 = 4 := by
    simp only [J, concentratedGaussianCost_def, inv_one, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.cons_val_zero, Pi.sub_apply, Pi.zero_apply]
    norm_num
  refine ⟨h1, h0, by linarith, fun hmin ↦ ?_⟩
  have hle : J 0 ≤ J ![1] := hmin (Set.mem_univ (![1] : Fin 1 → ℝ))
  linarith

/-- Posterior state update $p_{n|n} = \exp_{p_{n|n-1}}(K_n y_n)$ (Eq. (15), line 326), expressed
in tangent coordinates via `basisInv : (Fin d → ℝ) → VM`. -/
def geometricStateUpdate {M VM : Type*} {d dN : ℕ}
    (expM : M → VM → M) (basisInv : (Fin d → ℝ) → VM)
    (pPred : M) (K : Matrix (Fin d) (Fin dN) ℝ) (y : Fin dN → ℝ) : M :=
  expM pPred (basisInv (K *ᵥ y))

/-- Definitional expansion of `geometricStateUpdate`. -/
theorem geometricStateUpdate_def {M VM : Type*} {d dN : ℕ}
    (expM : M → VM → M) (basisInv : (Fin d → ℝ) → VM)
    (pPred : M) (K : Matrix (Fin d) (Fin dN) ℝ) (y : Fin dN → ℝ) :
    geometricStateUpdate expM basisInv pPred K y = expM pPred (basisInv (K *ᵥ y)) := by
  rw [geometricStateUpdate]

/-- Zero residual `y = 0` leaves the predicted state unchanged whenever `basisInv 0 = 0` and
`expM pPred 0 = pPred`. -/
@[simp]
theorem geometricStateUpdate_zero_residual {M VM : Type*} [Zero VM] {d dN : ℕ}
    {expM : M → VM → M} {basisInv : (Fin d → ℝ) → VM}
    (hexp : ∀ p, expM p 0 = p) (hbas : basisInv 0 = 0)
    (pPred : M) (K : Matrix (Fin d) (Fin dN) ℝ) :
    geometricStateUpdate expM basisInv pPred K 0 = pPred := by
  simp [geometricStateUpdate_def, hbas, hexp]

/-- Covariance parallel-transport reset $P_{n|n} = \mathrm{PT}_{p_{n|n-1} \to p_{n|n}}
(P_{n|n-1} - K_n S_n K_n^{\mathrm{T}})$ (Eq. (16), line 332). -/
def geometricCovReset {d dN : ℕ}
    (pt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (PPred : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin d) (Fin dN) ℝ)
    (S : Matrix (Fin dN) (Fin dN) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  pt (PPred - K * S * Kᵀ)

/-- Definitional expansion of `geometricCovReset`. -/
theorem geometricCovReset_def {d dN : ℕ}
    (pt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (PPred : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin d) (Fin dN) ℝ)
    (S : Matrix (Fin dN) (Fin dN) ℝ) :
    geometricCovReset pt PPred K S = pt (PPred - K * S * Kᵀ) := by
  rw [geometricCovReset]

end DiscreteGeometricKF

section ExtendedKalmanFilter

/-- EKF predicted mean $p_{n|n-1} = \tilde{f}(p_{n-1|n-1}, q_n, 0, t_n)$ at zero process noise
(Eq. (17), line 343). -/
def ekfPredictMean {M Q : Type*} {d : ℕ}
    (fTilde : M → Q → (Fin d → ℝ) → ℝ → M) (pPrev : M) (qn : Q) (tn : ℝ) : M :=
  fTilde pPrev qn 0 tn

/-- Definitional expansion of `ekfPredictMean`. -/
theorem ekfPredictMean_def {M Q : Type*} {d : ℕ}
    (fTilde : M → Q → (Fin d → ℝ) → ℝ → M) (pPrev : M) (qn : Q) (tn : ℝ) :
    ekfPredictMean fTilde pPrev qn tn = fTilde pPrev qn 0 tn := by
  rw [ekfPredictMean]

/-- Local chart-parametrized discrete dynamics
$\hat{f}(p_c, q_n, w_n, t_n) = \varphi_{n,2}(\tilde{f}(\varphi_{n,1}^{-1}(p_c), q_n, w_n, t_n))$
(Eq. (18), line 351). -/
def chartParamDynamics {M Q : Type*} {d : ℕ}
    (φ₁Inv : (Fin d → ℝ) → M) (φ₂ : M → Fin d → ℝ)
    (fTilde : M → Q → (Fin d → ℝ) → ℝ → M)
    (pc : Fin d → ℝ) (qn : Q) (wn : Fin d → ℝ) (tn : ℝ) : Fin d → ℝ :=
  φ₂ (fTilde (φ₁Inv pc) qn wn tn)

/-- Definitional expansion of `chartParamDynamics`. -/
theorem chartParamDynamics_def {M Q : Type*} {d : ℕ}
    (φ₁Inv : (Fin d → ℝ) → M) (φ₂ : M → Fin d → ℝ)
    (fTilde : M → Q → (Fin d → ℝ) → ℝ → M)
    (pc : Fin d → ℝ) (qn : Q) (wn : Fin d → ℝ) (tn : ℝ) :
    chartParamDynamics φ₁Inv φ₂ fTilde pc qn wn tn = φ₂ (fTilde (φ₁Inv pc) qn wn tn) := by
  rw [chartParamDynamics]

/-- Local chart-parametrized measurement function
$\hat{h}(p_c, q_n, v_n, t_n) =
\eta_{n, o_{\mathrm{e}}}(h(\varphi_{n,1}^{-1}(p_c), q_n, v_n, t_n))$
(Eq. (20), line 373). -/
def chartParamMeas {M N Q : Type*} {d dN : ℕ}
    (φ₁Inv : (Fin d → ℝ) → M) (η : N → Fin dN → ℝ)
    (hMeas : M → Q → (Fin dN → ℝ) → ℝ → N)
    (pc : Fin d → ℝ) (qn : Q) (vn : Fin dN → ℝ) (tn : ℝ) : Fin dN → ℝ :=
  η (hMeas (φ₁Inv pc) qn vn tn)

/-- Definitional expansion of `chartParamMeas`. -/
theorem chartParamMeas_def {M N Q : Type*} {d dN : ℕ}
    (φ₁Inv : (Fin d → ℝ) → M) (η : N → Fin dN → ℝ)
    (hMeas : M → Q → (Fin dN → ℝ) → ℝ → N)
    (pc : Fin d → ℝ) (qn : Q) (vn : Fin dN → ℝ) (tn : ℝ) :
    chartParamMeas φ₁Inv η hMeas pc qn vn tn = η (hMeas (φ₁Inv pc) qn vn tn) := by
  rw [chartParamMeas]

/-- EKF predicted covariance
$P_{n|n-1} = F_n P_{n-1|n-1} F_n^{\mathrm{T}} + L_n Q_n L_n^{\mathrm{T}}$
(Eq. (19), line 363), realized via `ProbabilityTheory.kalmanTimeUpdateCov`. -/
def ekfPredictCov {d : ℕ}
    (F PPrev L Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ProbabilityTheory.kalmanTimeUpdateCov F L Q PPrev

/-- Matrix expansion of `ekfPredictCov`. -/
theorem ekfPredictCov_eq {d : ℕ} (F PPrev L Q : Matrix (Fin d) (Fin d) ℝ) :
    ekfPredictCov F PPrev L Q = F * PPrev * Fᵀ + L * Q * Lᵀ := by
  rw [ekfPredictCov, ProbabilityTheory.kalmanTimeUpdateCov_def]

/-- Positive semidefiniteness of `ekfPredictCov` when `PPrev` and `Q` are positive semidefinite. -/
theorem posSemidef_ekfPredictCov {d : ℕ} (F L : Matrix (Fin d) (Fin d) ℝ)
    {PPrev Q : Matrix (Fin d) (Fin d) ℝ} (hP : PPrev.PosSemidef) (hQ : Q.PosSemidef) :
    (ekfPredictCov F PPrev L Q).PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanTimeUpdateCov F L hP hQ

/-- EKF innovation covariance $S_n = H_n P_{n|n-1} H_n^{\mathrm{T}} + W_n R_n W_n^{\mathrm{T}}$
(Eq. (21), line 379), realized via `ProbabilityTheory.kalmanInnovCov`. -/
def ekfInnovCov {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) (PPred : Matrix (Fin d) (Fin d) ℝ)
    (W R : Matrix (Fin dN) (Fin dN) ℝ) : Matrix (Fin dN) (Fin dN) ℝ :=
  ProbabilityTheory.kalmanInnovCov H (W * R * Wᵀ) PPred

/-- Matrix expansion of `ekfInnovCov`. -/
theorem ekfInnovCov_eq {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) (PPred : Matrix (Fin d) (Fin d) ℝ)
    (W R : Matrix (Fin dN) (Fin dN) ℝ) :
    ekfInnovCov H PPred W R = H * PPred * Hᵀ + W * R * Wᵀ := by
  rw [ekfInnovCov, ProbabilityTheory.kalmanInnovCov_def]

/-- Positive definiteness of `ekfInnovCov` when `PPred` is positive semidefinite, `R` is positive
definite, and `W` is invertible. -/
theorem posDef_ekfInnovCov {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) {PPred : Matrix (Fin d) (Fin d) ℝ} (hP : PPred.PosSemidef)
    {W R : Matrix (Fin dN) (Fin dN) ℝ} (hW : IsUnit W) (hR : R.PosDef) :
    (ekfInnovCov H PPred W R).PosDef := by
  have hWRW : (W * R * Wᵀ).PosDef := by
    have hinj : Function.Injective W.vecMul := Matrix.vecMul_injective_of_isUnit hW
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.mul_mul_conjTranspose_same hinj
  exact ProbabilityTheory.posDef_kalmanInnovCov H hP hWRW

/-- EKF Kalman gain $K_n = P_{n|n-1} H_n^{\mathrm{T}} S_n^{-1}$ (Eq. (22), line 380), realized
via `ProbabilityTheory.kalmanFilterGain`. -/
noncomputable def ekfGain {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) (PPred : Matrix (Fin d) (Fin d) ℝ)
    (W R : Matrix (Fin dN) (Fin dN) ℝ) : Matrix (Fin d) (Fin dN) ℝ :=
  ProbabilityTheory.kalmanFilterGain H (W * R * Wᵀ) PPred

/-- Matrix expansion of `ekfGain`. -/
theorem ekfGain_eq {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) (PPred : Matrix (Fin d) (Fin d) ℝ)
    (W R : Matrix (Fin dN) (Fin dN) ℝ) :
    ekfGain H PPred W R = PPred * Hᵀ * (ekfInnovCov H PPred W R)⁻¹ := by
  rw [ekfGain, ekfInnovCov, ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov]

/-- Prior to parallel transport to $p_{n|n}$, the EKF covariance downdate
$P_{n|n-1} - K_n S_n K_n^{\mathrm{T}}$ equals `ProbabilityTheory.kalmanMeasUpdateCov`
$(I - K_n H_n) P_{n|n-1}$ whenever $P_{n|n-1} \succeq 0$, $R \succ 0$, and $W$ is invertible. -/
theorem ekf_preTransport_cov_eq_measUpdateCov {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) {PPred : Matrix (Fin d) (Fin d) ℝ} (hP : PPred.PosSemidef)
    {W R : Matrix (Fin dN) (Fin dN) ℝ} (hW : IsUnit W) (hR : R.PosDef) :
    PPred - ekfGain H PPred W R * ekfInnovCov H PPred W R * (ekfGain H PPred W R)ᵀ =
      ProbabilityTheory.kalmanMeasUpdateCov H (W * R * Wᵀ) PPred := by
  have hWRW : (W * R * Wᵀ).PosDef := by
    have hinj : Function.Injective W.vecMul := Matrix.vecMul_injective_of_isUnit hW
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.mul_mul_conjTranspose_same hinj
  exact (ProbabilityTheory.kalmanMeasUpdateCov_eq_sub_quad H hP hWRW).symm

/-- When $P_{n|n-1} \succ 0$ and $R_n \succ 0$, the posterior precision matrix
$P_{n|n-1}^{-1} + H_n^{\mathrm{T}} R_n^{-1} H_n$ is symmetric positive definite. -/
theorem posDef_posteriorPrecision {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) {PPred : Matrix (Fin d) (Fin d) ℝ} (hP : PPred.PosDef)
    {R : Matrix (Fin dN) (Fin dN) ℝ} (hR : R.PosDef) :
    (PPred⁻¹ + Hᵀ * R⁻¹ * H).PosDef :=
  ProbabilityTheory.posDef_precision_of_posDef H hP hR

/-- Information-form gain identity
$(P_{n|n-1}^{-1} + H_n^{\mathrm{T}} R_n^{-1} H_n) K_n = H_n^{\mathrm{T}} R_n^{-1}$
connecting the precision matrix of the MAP quadratic form to the EKF gain `ekfGain H PPred 1 R`
(Section III.A.1, line 369, Eqs. (12), (21)–(22)). -/
theorem posteriorPrecision_mul_kalmanGain {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) {PPred : Matrix (Fin d) (Fin d) ℝ} (hP : PPred.PosDef)
    {R : Matrix (Fin dN) (Fin dN) ℝ} (hR : R.PosDef) :
    (PPred⁻¹ + Hᵀ * R⁻¹ * H) * ekfGain H PPred 1 R = Hᵀ * R⁻¹ := by
  have h1R : (1 : Matrix (Fin dN) (Fin dN) ℝ) * R * (1 : Matrix (Fin dN) (Fin dN) ℝ)ᵀ = R := by
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have hK : ekfGain H PPred 1 R =
      ProbabilityTheory.kalmanMeasUpdateCov H R PPred * Hᵀ * R⁻¹ := by
    rw [ekfGain, h1R]
    exact ProbabilityTheory.kalmanFilterGain_eq_mul_inv H hP.posSemidef hR
  have hPrec : PPred⁻¹ + Hᵀ * R⁻¹ * H =
      (ProbabilityTheory.kalmanMeasUpdateCov H R PPred)⁻¹ :=
    (ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision H hP hR).symm
  have hPos : (ProbabilityTheory.kalmanMeasUpdateCov H R PPred).PosDef :=
    ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef H hP hR
  have hInvMul : (ProbabilityTheory.kalmanMeasUpdateCov H R PPred)⁻¹ *
      ProbabilityTheory.kalmanMeasUpdateCov H R PPred = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPos.isUnit)
  rw [hPrec, hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hInvMul, Matrix.one_mul]

private lemma dotProduct_mulVec_comm_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

private lemma quad_add_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (a u : Fin n → ℝ) :
    (a + u) ⬝ᵥ (A *ᵥ (a + u)) =
      a ⬝ᵥ (A *ᵥ a) + 2 * (u ⬝ᵥ (A *ᵥ a)) + u ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_comm_of_isSymm hA a u]
  ring

private lemma quad_sub_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (a u : Fin n → ℝ) :
    (a - u) ⬝ᵥ (A *ᵥ (a - u)) =
      a ⬝ᵥ (A *ᵥ a) - 2 * (u ⬝ᵥ (A *ᵥ a)) + u ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_comm_of_isSymm hA a u]
  ring

/-- Exact quadratic completion identity for the linear-Gaussian MAP objective
(Section III.A.1, line 369, connecting Eqs. (12), (15), (21)–(22)):
$J_c(p) = J_c(p^*) + (p - p^*)^{\mathrm{T}}(P_{n|n-1}^{-1} + H_n^{\mathrm{T}} R_n^{-1} H_n)(p -
p^*)$
where $p^* = p_{n|n-1} + K_n (z_n - (H_n p_{n|n-1} + b_n))$ and $K_n =
  \text{ekfGain}(H_n, P_{n|n-1}, I, R_n)$. -/
theorem concentratedGaussianCost_linear_eq_add_quad {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) {PPred : Matrix (Fin d) (Fin d) ℝ} (hP : PPred.PosDef)
    {R : Matrix (Fin dN) (Fin dN) ℝ} (hR : R.PosDef)
    (pPred : Fin d → ℝ) (b z : Fin dN → ℝ) (p : Fin d → ℝ) :
    let pStar := pPred + ekfGain H PPred 1 R *ᵥ (z - (H *ᵥ pPred + b))
    concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b)) PPred⁻¹ R⁻¹ p =
      concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b)) PPred⁻¹ R⁻¹ pStar +
        (p - pStar) ⬝ᵥ ((PPred⁻¹ + Hᵀ * R⁻¹ * H) *ᵥ (p - pStar)) := by
  intro pStar
  set K := ekfGain H PPred 1 R
  set y := z - (H *ᵥ pPred + b)
  set u := p - pStar
  set a := pStar - pPred
  set c := z - (H *ᵥ pStar + b)
  have hPinvSymm : PPred⁻¹.IsSymm := hP.inv.isHermitian.isSymm
  have hRinvSymm : R⁻¹.IsSymm := hR.inv.isHermitian.isSymm
  have hp_sub : p - pPred = a + u := by
    dsimp only [a, u]
    abel
  have hmeas_sub : z - (H *ᵥ p + b) = c - H *ᵥ u := by
    have hp_eq : p = pStar + u := by
      dsimp only [u]
      abel
    rw [hp_eq, Matrix.mulVec_add]
    dsimp only [c]
    abel
  have hquad1 : (p - pPred) ⬝ᵥ (PPred⁻¹ *ᵥ (p - pPred)) =
      a ⬝ᵥ (PPred⁻¹ *ᵥ a) + 2 * (u ⬝ᵥ (PPred⁻¹ *ᵥ a)) + u ⬝ᵥ (PPred⁻¹ *ᵥ u) := by
    rw [hp_sub]
    exact quad_add_of_isSymm hPinvSymm a u
  have hquad2 : (z - (H *ᵥ p + b)) ⬝ᵥ (R⁻¹ *ᵥ (z - (H *ᵥ p + b))) =
      c ⬝ᵥ (R⁻¹ *ᵥ c) - 2 * ((H *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ c)) + (H *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ (H *ᵥ u)) := by
    rw [hmeas_sub]
    exact quad_sub_of_isSymm hRinvSymm c (H *ᵥ u)
  have hHu_c : (H *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ c) = u ⬝ᵥ ((Hᵀ * R⁻¹) *ᵥ c) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm]
  have hHu_Hu : (H *ᵥ u) ⬝ᵥ (R⁻¹ *ᵥ (H *ᵥ u)) = u ⬝ᵥ ((Hᵀ * R⁻¹ * H) *ᵥ u) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
  have hcross : PPred⁻¹ *ᵥ a - (Hᵀ * R⁻¹) *ᵥ c = 0 := by
    have ha_eq : a = K *ᵥ y := add_sub_cancel_left pPred (K *ᵥ y)
    have hc_eq : c = y - (H * K) *ᵥ y := by
      have hpStar_eq : pStar = pPred + K *ᵥ y := rfl
      rw [show c = z - (H *ᵥ pStar + b) from rfl, hpStar_eq, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, show y = z - (H *ᵥ pPred + b) from rfl]
      abel
    have hcross_gen : ∀ v : Fin dN → ℝ,
        PPred⁻¹ *ᵥ (K *ᵥ v) - (Hᵀ * R⁻¹) *ᵥ (v - (H * K) *ᵥ v) = 0 := by
      intro v
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc (Hᵀ * R⁻¹) H K, sub_sub_eq_add_sub, ← Matrix.add_mulVec,
        ← Matrix.add_mul, posteriorPrecision_mul_kalmanGain H hP hR, sub_self]
    rw [ha_eq, hc_eq]
    exact hcross_gen y
  have hcross_dot : u ⬝ᵥ (PPred⁻¹ *ᵥ a) - u ⬝ᵥ ((Hᵀ * R⁻¹) *ᵥ c) = 0 := by
    rw [← dotProduct_sub, hcross, dotProduct_zero]
  rw [concentratedGaussianCost_def, concentratedGaussianCost_def, hquad1, hquad2, hHu_c, hHu_Hu,
    Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Gauss–Newton / linear-Gaussian exact MAP optimality (Section III.A.1, line 369, Eqs. (12),
(15), (21)–(22)): when $P_{n|n-1} \succ 0$ and $R_n \succ 0$, the Kalman state update
$p^* = p_{n|n-1} + K_n (z_n - (H_n p_{n|n-1} + b_n))$ is the unique global minimizer of the
concentrated Gaussian MAP cost `concentratedGaussianCost`. -/
theorem isMinOn_concentratedGaussianCost_kalmanUpdate {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) {PPred : Matrix (Fin d) (Fin d) ℝ} (hP : PPred.PosDef)
    {R : Matrix (Fin dN) (Fin dN) ℝ} (hR : R.PosDef)
    (pPred : Fin d → ℝ) (b z : Fin dN → ℝ) :
    let pStar := pPred + ekfGain H PPred 1 R *ᵥ (z - (H *ᵥ pPred + b))
    IsMinOn (concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
      PPred⁻¹ R⁻¹) Set.univ pStar ∧
      ∀ p : Fin d → ℝ,
        concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
          PPred⁻¹ R⁻¹ p =
        concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
          PPred⁻¹ R⁻¹ pStar → p = pStar := by
  dsimp only
  set pStar := pPred + ekfGain H PPred 1 R *ᵥ (z - (H *ᵥ pPred + b))
  have hPrec : (PPred⁻¹ + Hᵀ * R⁻¹ * H).PosDef := posDef_posteriorPrecision H hP hR
  refine ⟨fun p _ ↦ ?_, fun p heq ↦ ?_⟩
  · have hquad : 0 ≤ (p - pStar) ⬝ᵥ ((PPred⁻¹ + Hᵀ * R⁻¹ * H) *ᵥ (p - pStar)) := by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPrec.posSemidef).2 (p - pStar)
      simpa only [star_trivial] using h0
    have hcomp :
        concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
          PPred⁻¹ R⁻¹ p =
        concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
          PPred⁻¹ R⁻¹ pStar +
          (p - pStar) ⬝ᵥ ((PPred⁻¹ + Hᵀ * R⁻¹ * H) *ᵥ (p - pStar)) :=
      concentratedGaussianCost_linear_eq_add_quad H hP hR pPred b z p
    change concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
      PPred⁻¹ R⁻¹ pStar ≤
      concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
        PPred⁻¹ R⁻¹ p
    rw [hcomp]
    exact le_add_of_nonneg_right hquad
  · have hcomp :
        concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
          PPred⁻¹ R⁻¹ p =
        concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
          PPred⁻¹ R⁻¹ pStar +
          (p - pStar) ⬝ᵥ ((PPred⁻¹ + Hᵀ * R⁻¹ * H) *ᵥ (p - pStar)) :=
      concentratedGaussianCost_linear_eq_add_quad H hP hR pPred b z p
    have hzero : (p - pStar) ⬝ᵥ ((PPred⁻¹ + Hᵀ * R⁻¹ * H) *ᵥ (p - pStar)) = 0 := by linarith
    by_contra hne
    have hdiff : p - pStar ≠ 0 := by
      intro h0
      exact hne (by rw [← sub_add_cancel p pStar, h0, zero_add])
    have hpos : 0 < (p - pStar) ⬝ᵥ ((PPred⁻¹ + Hᵀ * R⁻¹ * H) *ᵥ (p - pStar)) := by
      have h0 := (Matrix.posDef_iff_dotProduct_mulVec.mp hPrec).2 hdiff
      simpa only [star_trivial] using h0
    linarith

end ExtendedKalmanFilter

section Specializations

/-- Specialization 1 (Section III.B, lines 439–440): On Euclidean space $\mathbb{R}^d$ with
global identity charts $\varphi_{n,1} = \varphi_{n,2} = \mathrm{id}$, `chartParamDynamics`
coincides identically with $\tilde{f}$. -/
theorem euclidean_ekf_chartParamDynamics {Q : Type*} {d : ℕ}
    (fTilde : (Fin d → ℝ) → Q → (Fin d → ℝ) → ℝ → (Fin d → ℝ)) :
    chartParamDynamics id id fTilde = fTilde := by
  ext pc qn wn tn
  rw [chartParamDynamics_def, id_eq, id_eq]

/-- Specialization 1 (Section III.B, lines 439–440): On Euclidean space $\mathbb{R}^d$ with
$\exp_p(v) = p + v$, `geometricStateUpdate` reduces to $p_{n|n-1} + K_n y_n$. -/
theorem euclidean_ekf_stateUpdate {d dN : ℕ}
    (pPred : Fin d → ℝ) (K : Matrix (Fin d) (Fin dN) ℝ) (y : Fin dN → ℝ) :
    geometricStateUpdate (fun p v ↦ p + v) id pPred K y = pPred + K *ᵥ y := by
  rw [geometricStateUpdate_def, id_eq]

/-- Specialization 1 (Section III.B, lines 439–440): On Euclidean space with trivial parallel
transport `pt = id`, `geometricCovReset` with `ekfGain` and `ekfInnovCov` reduces to the
standard Joseph/linear Kalman measurement update $(I - K_n H_n) P_{n|n-1}$. -/
theorem euclidean_ekf_covUpdate {d dN : ℕ}
    (H : Matrix (Fin dN) (Fin d) ℝ) {PPred : Matrix (Fin d) (Fin d) ℝ} (hP : PPred.PosSemidef)
    {W R : Matrix (Fin dN) (Fin dN) ℝ} (hW : IsUnit W) (hR : R.PosDef) :
    geometricCovReset id PPred (ekfGain H PPred W R) (ekfInnovCov H PPred W R) =
      ProbabilityTheory.kalmanMeasUpdateCov H (W * R * Wᵀ) PPred := by
  rw [geometricCovReset_def, id_eq, ekf_preTransport_cov_eq_measUpdateCov H hP hW hR]

/-- Specialization 2 (Section III.B, line 441): In the Euclidean error-state Kalman filter
(ESKF) with centered charts $\varphi_{n,1}(q) = q - p_{n-1|n-1}$ and
$\varphi_{n,2}(q) = q - p_{n|n-1}$, the state Jacobian at `0` coincides identically with the
standard Euclidean EKF state Jacobian at $p_{n-1|n-1}$. -/
theorem eskf_fderiv_state_eq {Q : Type*} {d : ℕ}
    (fTilde : (Fin d → ℝ) → Q → (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (pPrev pPred : Fin d → ℝ) (qn : Q) (wn : Fin d → ℝ) (tn : ℝ) :
    fderiv ℝ (fun pc ↦ chartParamDynamics (fun e ↦ pPrev + e) (fun q ↦ q - pPred)
      fTilde pc qn wn tn) 0 =
      fderiv ℝ (fun x ↦ fTilde x qn wn tn) pPrev := by
  have hfun : (fun pc ↦ chartParamDynamics (fun e ↦ pPrev + e) (fun q ↦ q - pPred)
      fTilde pc qn wn tn) = (fun pc ↦ fTilde (pc + pPrev) qn wn tn - pPred) := by
    ext pc
    simp [chartParamDynamics_def, add_comm]
  rw [hfun, fderiv_sub_const pPred,
    fderiv_comp_add_right (f := fun x ↦ fTilde x qn wn tn) pPrev, zero_add]

/-- Specialization 2 (Section III.B, line 441): In the Euclidean ESKF, the process-noise
Jacobian at `(0, 0)` coincides identically with the standard Euclidean EKF noise Jacobian at
`(pPrev, 0)`. -/
theorem eskf_fderiv_noise_eq {Q : Type*} {d : ℕ}
    (fTilde : (Fin d → ℝ) → Q → (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (pPrev pPred : Fin d → ℝ) (qn : Q) (tn : ℝ) :
    fderiv ℝ (fun wn ↦ chartParamDynamics (fun e ↦ pPrev + e) (fun q ↦ q - pPred)
      fTilde 0 qn wn tn) 0 =
      fderiv ℝ (fun wn ↦ fTilde pPrev qn wn tn) 0 := by
  have hfun : (fun wn ↦ chartParamDynamics (fun e ↦ pPrev + e) (fun q ↦ q - pPred)
      fTilde 0 qn wn tn) = (fun wn ↦ fTilde pPrev qn wn tn - pPred) := by
    ext wn
    simp [chartParamDynamics_def]
  rw [hfun]
  exact fderiv_sub_const pPred

/-- Specialization 4 (Section III.B, lines 445–447): In the Invariant Kalman Filter (IKF) on a
Lie group $G$ with left-invariant dynamics $\tilde{f}(p, q, w, t) = p \cdot \psi(q, w, t)$ and
left-invariant error coordinates $\varphi_p(q) = \log_G(p^{-1} q)$, the chart-parametrized
error dynamics $\hat{f}(p_c, q_n, w_n, t_n) = \log_G(\psi(q_n, 0, t_n)^{-1} \exp_G(p_c)
\psi(q_n, w_n, t_n))$ is completely independent of the state estimate $p_{n-1|n-1}$. -/
theorem ikf_leftInvariant_chartDynamics_eq {G Q : Type*} [Group G] {d : ℕ}
    (expG : (Fin d → ℝ) → G) (logG : G → Fin d → ℝ)
    (ψ : Q → (Fin d → ℝ) → ℝ → G)
    (pPrev : G) (pc : Fin d → ℝ) (qn : Q) (wn : Fin d → ℝ) (tn : ℝ) :
    chartParamDynamics (fun e ↦ pPrev * expG e)
      (fun q ↦ logG ((pPrev * ψ qn 0 tn)⁻¹ * q))
      (fun p q w t ↦ p * ψ q w t) pc qn wn tn =
      logG ((ψ qn 0 tn)⁻¹ * expG pc * ψ qn wn tn) := by
  rw [chartParamDynamics_def, mul_inv_rev, mul_assoc, ← mul_assoc pPrev⁻¹,
    inv_mul_cancel_left, ← mul_assoc]

/-- Specialization 4 (Section III.B, lines 445–447): In the Invariant Kalman Filter (IKF) on a
Lie group $G$ with right-invariant dynamics $\tilde{f}(p, q, w, t) = \psi(q, w, t) \cdot p$ and
right-invariant error coordinates $\varphi_p(q) = \log_G(q \cdot p^{-1})$, the chart-parametrized
error dynamics $\hat{f}(p_c, q_n, w_n, t_n) = \log_G(\psi(q_n, w_n, t_n) \exp_G(p_c)
\psi(q_n, 0, t_n)^{-1})$ is completely independent of the state estimate $p_{n-1|n-1}$. -/
theorem ikf_rightInvariant_chartDynamics_eq {G Q : Type*} [Group G] {d : ℕ}
    (expG : (Fin d → ℝ) → G) (logG : G → Fin d → ℝ)
    (ψ : Q → (Fin d → ℝ) → ℝ → G)
    (pPrev : G) (pc : Fin d → ℝ) (qn : Q) (wn : Fin d → ℝ) (tn : ℝ) :
    chartParamDynamics (fun e ↦ expG e * pPrev)
      (fun q ↦ logG (q * (ψ qn 0 tn * pPrev)⁻¹))
      (fun p q w t ↦ ψ q w t * p) pc qn wn tn =
      logG (ψ qn wn tn * expG pc * (ψ qn 0 tn)⁻¹) := by
  simp only [chartParamDynamics_def, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Specialization 4 (Section III.B, lines 445–447): For Barrau–Bonnabel group-affine dynamics
$f_{\mathrm{aff}}(p, q, w, t) = g_L(q, t) \, \alpha(p) \, g_R(q, w, t)$ on a Lie group $G$ where
$\alpha \colon G \to G$ is a group homomorphism, the left-invariant error propagation
$f_{\mathrm{aff}}(p_{\mathrm{ref}}, q, 0, t)^{-1} f_{\mathrm{aff}}(p_{\mathrm{ref}} e, q, w, t) =
g_R(q, 0, t)^{-1} \alpha(e) \, g_R(q, w, t)$ is independent of the reference trajectory
$p_{\mathrm{ref}}$. -/
theorem groupAffine_leftError_eq {G Q W : Type*} [Group G] [Zero W]
    (gL : Q → ℝ → G) (α : G →* G) (gR : Q → W → ℝ → G)
    (pRef e : G) (q : Q) (w : W) (t : ℝ) :
    let fAff : G → Q → W → ℝ → G := fun p q' w' t' ↦ gL q' t' * α p * gR q' w' t'
    (fAff pRef q 0 t)⁻¹ * fAff (pRef * e) q w t =
      (gR q 0 t)⁻¹ * α e * gR q w t := by
  intro fAff
  dsimp only [fAff]
  simp only [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Specialization 4 (Section III.B, lines 445–447): For Barrau–Bonnabel group-affine dynamics
$f_{\mathrm{aff}}(p, q, w, t) = g_L(q, t) \, \alpha(p) \, g_R(q, w, t)$ on a Lie group $G$ where
$\alpha \colon G \to G$ is a group homomorphism, the noise-free right-invariant error propagation
$f_{\mathrm{aff}}(e \, p_{\mathrm{ref}}, q, 0, t) \,
f_{\mathrm{aff}}(p_{\mathrm{ref}}, q, 0, t)^{-1} =
g_L(q, t) \, \alpha(e) \, g_L(q, t)^{-1}$ is independent of both $p_{\mathrm{ref}}$ and $g_R$. -/
theorem groupAffine_rightError_eq {G Q W : Type*} [Group G] [Zero W]
    (gL : Q → ℝ → G) (α : G →* G) (gR : Q → W → ℝ → G)
    (pRef e : G) (q : Q) (t : ℝ) :
    let fAff : G → Q → W → ℝ → G := fun p q' w' t' ↦ gL q' t' * α p * gR q' w' t'
    fAff (e * pRef) q 0 t * (fAff pRef q 0 t)⁻¹ =
      gL q t * α e * (gL q t)⁻¹ := by
  intro fAff
  dsimp only [fAff]
  simp only [map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Specialization 3 (Section III.B, lines 443–444): In the Multiplicative Kalman Filter (MKF) on a
unitary group `unitary A` (such as unit quaternions `unitary (Quaternion ℝ)`), the
right-multiplicative error $(p \delta_1)^{-1} (p \delta_2) = \delta_1^{-1} \delta_2$ is completely
independent of the reference attitude $p$. -/
theorem mkf_unitary_rightError_eq {A : Type*} [Monoid A] [StarMul A]
    (p δ₁ δ₂ : unitary A) :
    (p * δ₁)⁻¹ * (p * δ₂) = δ₁⁻¹ * δ₂ := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end Specializations

section Witness

/-- Non-vacuity witness instantiating `posDef_ekfInnovCov`, `ekf_preTransport_cov_eq_measUpdateCov`,
and `isMinOn_concentratedGaussianCost_kalmanUpdate` on concrete non-diagonal `2 × 2` positive
definite covariance matrices `P = !![2, 1; 1, 2]`, `R = !![3, 1; 1, 3]`, non-diagonal
observation/noise Jacobians `H = !![1, 1; 0, 1]`, `W = !![1, 1; 0, 2]`, prior mean
`pPred = ![1, -1]`, observation `z = ![2, 0]`, and offset `b = ![0, 0]`, with non-trivial
posterior MAP optimizer `pStar ≠ pPred`. -/
theorem witness_ekf_and_kalman_map_2x2 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![(3 : ℝ), 1; 1, 3]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 2]
    let pPred : Fin 2 → ℝ := ![(1 : ℝ), -1]
    let z : Fin 2 → ℝ := ![(2 : ℝ), 0]
    let b : Fin 2 → ℝ := ![(0 : ℝ), 0]
    let pStar := pPred + ekfGain H P 1 R *ᵥ (z - (H *ᵥ pPred + b))
    (ekfInnovCov H P W R).PosDef ∧
      (P - ekfGain H P W R * ekfInnovCov H P W R * (ekfGain H P W R)ᵀ =
        ProbabilityTheory.kalmanMeasUpdateCov H (W * R * Wᵀ) P) ∧
      IsMinOn (concentratedGaussianCost (fun x ↦ x - pPred) (fun x ↦ z - (H *ᵥ x + b))
        P⁻¹ R⁻¹) Set.univ pStar ∧
      pStar ≠ pPred := by
  intro P R H W pPred z b pStar
  have hP : P.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
    · have hquad : star v ⬝ᵥ (P *ᵥ v) = (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, P,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        ring
      rw [hquad]
      rcases Function.ne_iff.mp hv with ⟨i, hi⟩
      fin_cases i
      · have hv0 : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
      · have hv1 : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hR : R.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [R]
    · have hquad : star v ⬝ᵥ (R *ᵥ v) =
          (v 0 + v 1) ^ 2 + 2 * (v 0) ^ 2 + 2 * (v 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, R,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        ring
      rw [hquad]
      rcases Function.ne_iff.mp hv with ⟨i, hi⟩
      fin_cases i
      · have hv0 : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
      · have hv1 : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hW : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two, W])
  refine ⟨posDef_ekfInnovCov H hP.posSemidef hW hR,
    ekf_preTransport_cov_eq_measUpdateCov H hP.posSemidef hW hR,
    (isMinOn_concentratedGaussianCost_kalmanUpdate H hP hR pPred b z).1, fun heq ↦ ?_⟩
  have hKy : ekfGain H P 1 R *ᵥ (z - (H *ᵥ pPred + b)) = 0 := by
    have hdiff : pStar - pPred = 0 := sub_eq_zero.mpr heq
    dsimp only [pStar] at hdiff
    simpa only [add_sub_cancel_left] using hdiff
  have hHRy : Hᵀ *ᵥ (R⁻¹ *ᵥ (z - (H *ᵥ pPred + b))) = 0 := by
    rw [Matrix.mulVec_mulVec, ← posteriorPrecision_mul_kalmanGain H hP hR,
      ← Matrix.mulVec_mulVec, hKy, Matrix.mulVec_zero]
  have hRy : R⁻¹ *ᵥ (z - (H *ᵥ pPred + b)) = 0 := by
    set w := R⁻¹ *ᵥ (z - (H *ᵥ pPred + b))
    have hw : Hᵀ *ᵥ w = 0 := hHRy
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two,
      Pi.zero_apply, H, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one] <;> linarith
  have hy : z - (H *ᵥ pPred + b) = 0 := by
    have hRinv : R * R⁻¹ = 1 :=
      Matrix.mul_nonsing_inv R (Matrix.isUnit_iff_isUnit_det _ |>.mp hR.isUnit)
    calc
      z - (H *ᵥ pPred + b) = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (z - (H *ᵥ pPred + b)) := by
        rw [Matrix.one_mulVec]
      _ = (R * R⁻¹) *ᵥ (z - (H *ᵥ pPred + b)) := by rw [hRinv]
      _ = R *ᵥ (R⁻¹ *ᵥ (z - (H *ᵥ pPred + b))) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hRy, Matrix.mulVec_zero]
  have hy0 := congrFun hy 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply,
    Pi.zero_apply, z, H, pPred, b, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one] at hy0
  norm_num at hy0

end Witness

end Papers.arxiv_2506_01086
