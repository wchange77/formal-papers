module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya, "Utility
   and Privacy in Object Tracking from Video Stream using Kalman Filter", arXiv:2006.08098 (v1),
   https://arxiv.org/abs/2006.08098. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_08098.ProblemSetup

import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Steady-State Utility LMI Theorem and Noiseless Performance Lower Bound

Formalizes Section III (Theorem 1, Eq. (3), Remark 1, and Subsection III-A, Eq. (8)) of
Das & Bhattacharya (`arXiv:2006.08098v1`), establishing the relationship between the steady-state
Kalman filter error covariance constraint $\Sigma_\infty \preceq \Sigma^d_\infty$ and the utility
linear matrix inequality (LMI), together with the fundamental noiseless (`R = 0`) lower bound:

1. **Schur-complement and Woodbury LMI equivalences**:
   `utilityLMIFeasible_iff_dissipationFeasible` equates `UtilityLMIFeasible` with the singular-valid
   Riccati dissipation inequality `UtilityDissipationFeasible`;
   `utilityLMIFeasible_iff_kalmanCovStep_le` equates `UtilityLMIFeasible` (for `Ups > 0`) with the
   one-step Riccati dissipation inequality `kalmanCovStep F H Q Ups⁻¹ SigmaD ≤ SigmaD`.
2. **Soundness / inner approximation of the utility LMI in general dimension**:
   `isStabilizingKalmanDARE_sub_of_utilityLMIFeasible`,
   `kalmanSteadyCov_sub_of_utilityLMIFeasible`,
   `kalmanSteadyCov_sub_of_utilityLMIFeasible_of_factor`, and
   `weightedTraceCost_cov_inf_le_utilityLMI_inf` prove that every positive-definite LMI-feasible
   precision `Ups` yields a steady-state covariance `kalmanSteadyCov F H Q Ups⁻¹ ≤ SigmaD`, so the
   LMI optimum upper-bounds the true covariance-constrained infimum.
3. **Monotone precision family**:
   `utilityLMIFeasible_of_dare_of_le` and `utilityCovFeasible_of_dare_of_le` reconstruct the
   source proof of Theorem 1: if `SigmaD` solves the DARE at precision `UpsD > 0`, then every
   precision `Ups ≥ UpsD` is both LMI-feasible and covariance-feasible.
4. **Subhomogeneity of `kalmanCovStep` and 1D exact equivalence**:
   `kalmanCovStep_smul_le_of_one_le` proves subhomogeneity
   `kalmanCovStep F H Q R (c • Sigma) ≤ c • kalmanCovStep F H Q R Sigma` for `c ≥ 1` in arbitrary
   dimension, and `utilityLMIFeasible_iff_utilityCovFeasible_fin_one` deduces exact equivalence
   `UtilityLMIFeasible ↔ UtilityCovFeasible` for scalar states (`Fin 1`).
5. **Noiseless DARE lower bound**:
   `noiselessSteadyCov_le_of_isStabilizingKalmanDARE`,
   `noiselessSteadyCov_le_of_utilityLMIFeasible`, and
   `posDef_noiselessSteadyCov_of_posDef` formalize Subsection III-A, Eq. (8), proving
   that any stabilizing noiseless DARE solution `Sigma0` satisfies `Sigma0 ≤ SigmaR` for every
   stabilizing noisy steady-state covariance and `Sigma0 ≤ SigmaD` for every LMI-feasible target.

## Main declarations

- `Papers.arxiv_2006_08098.utilityLMIFeasible_iff_dissipationFeasible`
- `Papers.arxiv_2006_08098.utilityLMIFeasible_iff_kalmanCovStep_le`
- `Papers.arxiv_2006_08098.isStabilizingKalmanDARE_sub_of_utilityLMIFeasible`
- `Papers.arxiv_2006_08098.kalmanSteadyCov_sub_of_utilityLMIFeasible`
- `Papers.arxiv_2006_08098.kalmanSteadyCov_sub_of_utilityLMIFeasible_of_factor`
- `Papers.arxiv_2006_08098.weightedTraceCost_cov_inf_le_utilityLMI_inf`
- `Papers.arxiv_2006_08098.utilityLMIFeasible_of_dare_of_le`
- `Papers.arxiv_2006_08098.utilityCovFeasible_of_dare_of_le`
- `Papers.arxiv_2006_08098.kalmanCovStep_smul_le_of_one_le`
- `Papers.arxiv_2006_08098.utilityLMIFeasible_iff_utilityCovFeasible_fin_one`
- `Papers.arxiv_2006_08098.noiselessSteadyCov_le_of_isStabilizingKalmanDARE`
- `Papers.arxiv_2006_08098.noiselessSteadyCov_le_of_utilityLMIFeasible`
- `Papers.arxiv_2006_08098.posDef_noiselessSteadyCov_of_posDef`

## Source correspondence

- Source preprint `arXiv:2006.08098v1` (`conference_101719.tex`):
  - Section III, Theorem 1, Eq. (3), and Remark 1:
    `utilityLMIFeasible_iff_dissipationFeasible`, `utilityLMIFeasible_iff_kalmanCovStep_le`,
    `isStabilizingKalmanDARE_sub_of_utilityLMIFeasible`,
    `kalmanSteadyCov_sub_of_utilityLMIFeasible`,
    `kalmanSteadyCov_sub_of_utilityLMIFeasible_of_factor`,
    `weightedTraceCost_cov_inf_le_utilityLMI_inf`,
    `utilityLMIFeasible_of_dare_of_le`, `utilityCovFeasible_of_dare_of_le`,
    `kalmanCovStep_smul_le_of_one_le`,
    `utilityLMIFeasible_iff_utilityCovFeasible_fin_one`.
  - Subsection III-A, Theoretical Bound on Utility, Eq. (8):
    `noiselessSteadyCov_le_of_isStabilizingKalmanDARE`,
    `noiselessSteadyCov_le_of_utilityLMIFeasible`,
    `posDef_noiselessSteadyCov_of_posDef`.

## Implementation notes

In general state dimension $n \ge 2$, the steady-state Riccati dissipation inequality
$\mathcal{K}_{F, H, Q, \Upsilon^{-1}}(\Sigma^d_\infty) \preceq \Sigma^d_\infty$ is sufficient
for $\Sigma_\infty(\Upsilon^{-1}) \preceq \Sigma^d_\infty$ for any $\Sigma^d_\infty \succeq 0$ via
Riccati monotonicity, and holds on the monotone cone $\Upsilon \succeq \Upsilon^d$ whenever
$\Sigma^d_\infty$ solves the DARE at $\Upsilon^d \succ 0$. Conversely, when $n \ge 2$, the
condition $\Sigma_\infty(\Upsilon^{-1}) \preceq \Sigma^d_\infty$ does not in general imply
$\mathcal{K}_{F, H, Q, \Upsilon^{-1}}(\Sigma^d_\infty) \preceq \Sigma^d_\infty$, both for
arbitrary positive-definite $\Sigma^d_\infty$ (`theorem1_counterexample_arbitrary_target`) and
even when $\Sigma^d_\infty$ is itself a stabilizing Kalman DARE solution
(`theorem1_counterexample_dare_target`). In scalar dimension ($n = 1$), exact equivalence holds
unconditionally (`utilityLMIFeasible_iff_utilityCovFeasible_fin_one`). See the Formalization Notes
section of `README.md` for full details.
-/

@[expose] public section

open Filter
open scoped Topology Matrix MatrixOrder

namespace Papers.arxiv_2006_08098

section PrivateHelpers

private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

private lemma inv_le_inv_of_posDef_of_le {p : Type*} [Fintype p] [DecidableEq p]
    {A B : Matrix p p ℝ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by
    have heq : B = A + (B - A) := by abel
    rw [heq]
    exact hA.add_posSemidef hBA
  have hAinv : A⁻¹.IsSymm := hA.isHermitian.isSymm.inv
  have hBinv : B⁻¹.IsSymm := hB.isHermitian.isSymm.inv
  have hAunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBunit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have h2 : (B⁻¹ * (B - A) * B⁻¹).PosSemidef := by
    simpa [hBinv.eq] using posSemidef_mul_mul_transpose B⁻¹ hBA
  have hAB : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
    calc A⁻¹ - B⁻¹ = B⁻¹ * B * A⁻¹ - B⁻¹ * A * A⁻¹ := by
          rw [Matrix.nonsing_inv_mul B hBunit, Matrix.one_mul,
            Matrix.mul_assoc B⁻¹ A A⁻¹, Matrix.mul_nonsing_inv A hAunit, Matrix.mul_one]
      _ = B⁻¹ * (B - A) * A⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hmid : (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) = B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹ := by
    calc (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹)
        = (B⁻¹ * (B - A) * A⁻¹) * A * (A⁻¹ - B⁻¹) := by rw [hAB]
      _ = B⁻¹ * (B - A) * (A⁻¹ * A) * (A⁻¹ - B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (B - A) * (A⁻¹ - B⁻¹) := by rw [Matrix.nonsing_inv_mul A hAunit, Matrix.mul_one]
      _ = B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹ := by rw [Matrix.mul_sub]
  have hid : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) := by
    calc A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := hAB
      _ = B⁻¹ * (B - A) * B⁻¹ + (B⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * B⁻¹) := by abel
      _ = B⁻¹ * (B - A) * B⁻¹ + (A⁻¹ - B⁻¹) * A * (A⁻¹ - B⁻¹) := by rw [hmid]
  rw [hid]
  refine h2.add ?_
  simpa [(hAinv.sub hBinv).eq] using posSemidef_mul_mul_transpose (A⁻¹ - B⁻¹) hA.posSemidef

private lemma smul_kalmanCovStep {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) {R : Matrix p p ℝ} {Sigma : Matrix n n ℝ}
    (hR : R.PosDef) (hSigma : Sigma.PosSemidef) {c : ℝ} (hc : c ≠ 0) :
    c • Matrix.kalmanCovStep F H Q R Sigma =
      Matrix.kalmanCovStep F H (c • Q) (c • R) (c • Sigma) := by
  rw [Matrix.kalmanCovStep_def, Matrix.kalmanCovStep_def,
    Matrix.kalmanCovUpdate_eq_sub, Matrix.kalmanCovUpdate_eq_sub,
    Matrix.kalmanInnovationCov_def, Matrix.kalmanInnovationCov_def]
  have hS : H * (c • Sigma) * Hᵀ + c • R = c • (H * Sigma * Hᵀ + R) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have hS_pos : (H * Sigma * Hᵀ + R).PosDef := by
    rw [← Matrix.kalmanInnovationCov_def]
    exact Matrix.posDef_kalmanInnovationCov H hSigma hR
  have hS_unit : IsUnit (H * Sigma * Hᵀ + R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS_pos.isUnit
  have hSinv : (c • (H * Sigma * Hᵀ + R))⁻¹ = c⁻¹ • (H * Sigma * Hᵀ + R)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact Matrix.nonsing_inv_mul _ hS_unit
  have hmul : c * (c⁻¹ * c) = c := by rw [inv_mul_cancel₀ hc, mul_one]
  rw [hS, hSinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hmul]
  rw [← smul_sub, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]

private lemma finOne_pow_eq_smul_one (F : Matrix (Fin 1) (Fin 1) ℝ) (k : ℕ) :
    F ^ k = (F 0 0) ^ k • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply]

private lemma finOne_sq_lt_one_of_isSchurStable {F : Matrix (Fin 1) (Fin 1) ℝ}
    (hF : F.IsSchurStable) : (F 0 0) ^ 2 < 1 := by
  have htend : Tendsto (fun k : ℕ ↦ F ^ k) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hF
  have hev : Tendsto (fun k : ℕ ↦ (F ^ k) 0 0) atTop (𝓝 0) := by
    have hcont : Continuous fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0 :=
      (continuous_apply 0).comp (continuous_apply 0)
    simpa only [Function.comp_def, Matrix.zero_apply] using (hcont.tendsto 0).comp htend
  have hpow : Tendsto (fun k : ℕ ↦ (F 0 0) ^ k) atTop (𝓝 0) := by
    refine hev.congr fun k ↦ ?_
    rw [finOne_pow_eq_smul_one F k, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have habs : |F 0 0| < 1 := tendsto_pow_atTop_nhds_zero_iff.mp hpow
  nlinarith [sq_abs (F 0 0), abs_nonneg (F 0 0)]

private lemma finOne_sub_mul_transpose_eq_smul (F Sigma : Matrix (Fin 1) (Fin 1) ℝ) :
    Sigma - F * Sigma * Fᵀ = (1 - (F 0 0) ^ 2) • Sigma := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]
  ring

end PrivateHelpers

section UtilityLMIEquivalences

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- **Woodbury/Schur equivalence for general precision `Ups`**: for symmetric `SigmaD` and
positive-definite innovation block `L := H * SigmaD * Hᵀ`, feasibility of the `2 × 2` utility
LMI (`UtilityLMIFeasible`) holds if and only if `Ups ≥ 0` satisfies the nonsingular-valid
Riccati dissipation inequality (`UtilityDissipationFeasible`). -/
theorem utilityLMIFeasible_iff_dissipationFeasible {F Q SigmaD : Matrix n n ℝ}
    {H : Matrix p n ℝ} {Ups : Matrix p p ℝ}
    (hSigmaD : SigmaD.IsSymm) (hL : (H * SigmaD * Hᵀ).PosDef) :
    UtilityLMIFeasible F H Q SigmaD Ups ↔ UtilityDissipationFeasible F H Q SigmaD Ups := by
  rw [utilityLMIFeasible_iff, utilityDissipationFeasible_iff, utilityLMIBlock_def]
  exact and_congr_right fun hUps ↦ Matrix.posSemidef_kalmanUtilityLMI_iff F H hSigmaD hUps hL

variable [DecidableEq n]

/-- **Schur-complement equivalence for positive-definite precision `Ups > 0`** (Theorem 1, Eq. (3)
of `arXiv:2006.08098v1`): when `SigmaD` is symmetric, `Ups > 0`, and `H * SigmaD * Hᵀ > 0`,
`UtilityLMIFeasible F H Q SigmaD Ups` is equivalent to the one-step Kalman Riccati dissipation
inequality `kalmanCovStep F H Q Ups⁻¹ SigmaD ≤ SigmaD`. -/
theorem utilityLMIFeasible_iff_kalmanCovStep_le {F Q SigmaD : Matrix n n ℝ}
    {H : Matrix p n ℝ} {Ups : Matrix p p ℝ}
    (hSigmaD : SigmaD.IsSymm) (hUps : Ups.PosDef) (hL : (H * SigmaD * Hᵀ).PosDef) :
    UtilityLMIFeasible F H Q SigmaD Ups ↔
      (SigmaD - Matrix.kalmanCovStep F H Q Ups⁻¹ SigmaD).PosSemidef := by
  rw [utilityLMIFeasible_iff, utilityLMIBlock_def, and_iff_right hUps.posSemidef]
  exact Matrix.posSemidef_kalmanUtilityLMI_iff_of_posDef F H hSigmaD hUps hL

end UtilityLMIEquivalences

section UtilityLMISoundness

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- **Riccati DARE upper bound from the utility LMI**: if `SigmaInf` is any stabilizing Kalman
DARE solution for `(F, H, Q, Ups⁻¹)` with `Q ≥ 0`, `(F, CFC.sqrt Q)` stabilizable, `SigmaD ≥ 0`,
`H * SigmaD * Hᵀ > 0`, `Ups > 0`, and `UtilityLMIFeasible F H Q SigmaD Ups`, then
`SigmaInf ≤ SigmaD`. -/
theorem isStabilizingKalmanDARE_sub_of_utilityLMIFeasible {F Q SigmaD SigmaInf : Matrix n n ℝ}
    {H : Matrix p n ℝ} {Ups : Matrix p p ℝ}
    (hSigmaD : SigmaD.PosSemidef) (hL : (H * SigmaD * Hᵀ).PosDef) (hUps : Ups.PosDef)
    (hlmi : UtilityLMIFeasible F H Q SigmaD Ups)
    (hstab : Matrix.IsStabilizable F (CFC.sqrt Q)) (hQ : Q.PosSemidef)
    (hInf : Matrix.IsStabilizingKalmanDARE F H Q Ups⁻¹ SigmaInf) :
    (SigmaD - SigmaInf).PosSemidef := by
  have hdiss : (SigmaD - Matrix.kalmanCovStep F H Q Ups⁻¹ SigmaD).PosSemidef :=
    (utilityLMIFeasible_iff_kalmanCovStep_le hSigmaD.isHermitian.isSymm hUps hL).mp hlmi
  exact Matrix.posSemidef_sub_of_kalmanCovStep_le hQ hUps.inv hstab hInf hSigmaD hdiss

/-- **Inner approximation / soundness of Theorem 1, Eq. (3)**: under `Q ≥ 0`,
detectability of `(F, H)`, stabilizability of `(F, CFC.sqrt Q)`, `SigmaD ≥ 0`, and
`H * SigmaD * Hᵀ > 0`, every positive-definite precision `Ups` satisfying
`UtilityLMIFeasible F H Q SigmaD Ups` guarantees `kalmanSteadyCov F H Q Ups⁻¹ ≤ SigmaD`. -/
theorem kalmanSteadyCov_sub_of_utilityLMIFeasible {F Q SigmaD : Matrix n n ℝ}
    {H : Matrix p n ℝ} {Ups : Matrix p p ℝ}
    (hQ : Q.PosSemidef) (hdet : Matrix.IsDetectable F H)
    (hstab : Matrix.IsStabilizable F (CFC.sqrt Q))
    (hSigmaD : SigmaD.PosSemidef) (hL : (H * SigmaD * Hᵀ).PosDef) (hUps : Ups.PosDef)
    (hlmi : UtilityLMIFeasible F H Q SigmaD Ups) :
    UtilityCovFeasible F H Q SigmaD Ups := by
  rw [utilityCovFeasible_iff]
  refine ⟨hUps, isStabilizingKalmanDARE_sub_of_utilityLMIFeasible hSigmaD hL hUps hlmi hstab hQ
    (Matrix.isStabilizingKalmanDARE_kalmanSteadyCov hQ hUps.inv hdet hstab)⟩

/-- **Factorized inner approximation of Theorem 1, Eq. (3)**: for `Q = G * Gᵀ`, under
detectability of `(F, H)`, stabilizability of `(F, G)`, `SigmaD ≥ 0`, and `H * SigmaD * Hᵀ > 0`,
every positive-definite `Ups` satisfying `UtilityLMIFeasible F H (G * Gᵀ) SigmaD Ups` is
covariance-feasible. -/
theorem kalmanSteadyCov_sub_of_utilityLMIFeasible_of_factor [Fintype m]
    {F SigmaD : Matrix n n ℝ} {H : Matrix p n ℝ} {G : Matrix n m ℝ} {Ups : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable F H) (hstab : Matrix.IsStabilizable F G)
    (hSigmaD : SigmaD.PosSemidef) (hL : (H * SigmaD * Hᵀ).PosDef) (hUps : Ups.PosDef)
    (hlmi : UtilityLMIFeasible F H (G * Gᵀ) SigmaD Ups) :
    UtilityCovFeasible F H (G * Gᵀ) SigmaD Ups := by
  rw [utilityCovFeasible_iff]
  have hdiss : (SigmaD - Matrix.kalmanCovStep F H (G * Gᵀ) Ups⁻¹ SigmaD).PosSemidef :=
    (utilityLMIFeasible_iff_kalmanCovStep_le hSigmaD.isHermitian.isSymm hUps hL).mp hlmi
  exact ⟨hUps, Matrix.posSemidef_kalmanSteadyCov_sub_of_kalmanCovStep_le_of_factor
    hUps.inv hdet hstab hSigmaD hdiss⟩

/-- **Optimal objective upper bound for Theorem 1, Eq. (3)**: for any weight matrix
`W : Matrix p p ℝ`, when the positive-definite utility LMI feasible set is nonempty, the infimum
of `weightedTraceCost W` over covariance-feasible precisions is bounded above by the infimum over
positive-definite LMI-feasible precisions. -/
theorem weightedTraceCost_cov_inf_le_utilityLMI_inf {F Q SigmaD : Matrix n n ℝ}
    {H : Matrix p n ℝ} (hQ : Q.PosSemidef) (hdet : Matrix.IsDetectable F H)
    (hstab : Matrix.IsStabilizable F (CFC.sqrt Q)) (hSigmaD : SigmaD.PosSemidef)
    (hL : (H * SigmaD * Hᵀ).PosDef)
    (hne : ∃ Ups₀ : Matrix p p ℝ, Ups₀.PosDef ∧ UtilityLMIFeasible F H Q SigmaD Ups₀)
    (W : Matrix p p ℝ) :
    sInf (weightedTraceCost W '' {Ups | UtilityCovFeasible F H Q SigmaD Ups}) ≤
      sInf (weightedTraceCost W '' {Ups | Ups.PosDef ∧ UtilityLMIFeasible F H Q SigmaD Ups}) := by
  have hBdd : BddBelow (weightedTraceCost W '' {Ups | UtilityCovFeasible F H Q SigmaD Ups}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Ups, hUps, rfl⟩
    exact weightedTraceCost_nonneg_of_posSemidef W (utilityCovFeasible_iff.mp hUps).1.posSemidef
  have hNonempty :
      (weightedTraceCost W ''
        {Ups | Ups.PosDef ∧ UtilityLMIFeasible F H Q SigmaD Ups}).Nonempty :=
    let ⟨Ups₀, hUps₀, hlmi₀⟩ := hne
    ⟨weightedTraceCost W Ups₀, Ups₀, ⟨hUps₀, hlmi₀⟩, rfl⟩
  have hSub : weightedTraceCost W '' {Ups | Ups.PosDef ∧ UtilityLMIFeasible F H Q SigmaD Ups} ⊆
      weightedTraceCost W '' {Ups | UtilityCovFeasible F H Q SigmaD Ups} :=
    Set.image_mono fun _ ⟨hUps, hlmi⟩ ↦
      kalmanSteadyCov_sub_of_utilityLMIFeasible hQ hdet hstab hSigmaD hL hUps hlmi
  exact csInf_le_csInf hBdd hNonempty hSub

end UtilityLMISoundness

section MonotonePrecisionFamily

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- **Monotone precision family for the utility LMI** (reconstructing the proof of Theorem 1
in `arXiv:2006.08098v1`): if `SigmaD ≥ 0` solves the DARE at precision `UpsD > 0`
(`kalmanCovStep F H Q UpsD⁻¹ SigmaD = SigmaD`) and `H * SigmaD * Hᵀ > 0`, then every precision
`Ups ≥ UpsD` satisfies `Ups > 0` and `UtilityLMIFeasible F H Q SigmaD Ups`. -/
theorem utilityLMIFeasible_of_dare_of_le {F Q SigmaD : Matrix n n ℝ} {H : Matrix p n ℝ}
    {UpsD Ups : Matrix p p ℝ} (hSigmaD : SigmaD.PosSemidef)
    (hL : (H * SigmaD * Hᵀ).PosDef) (hUpsD : UpsD.PosDef)
    (hdare : Matrix.kalmanCovStep F H Q UpsD⁻¹ SigmaD = SigmaD)
    (hle : (Ups - UpsD).PosSemidef) :
    Ups.PosDef ∧ UtilityLMIFeasible F H Q SigmaD Ups := by
  have hUps : Ups.PosDef := by
    have heq : Ups = UpsD + (Ups - UpsD) := by abel
    rw [heq]
    exact hUpsD.add_posSemidef hle
  have hinv_le : (UpsD⁻¹ - Ups⁻¹).PosSemidef := inv_le_inv_of_posDef_of_le hUpsD hle
  have hstep_le :
      (Matrix.kalmanCovStep F H Q UpsD⁻¹ SigmaD -
        Matrix.kalmanCovStep F H Q Ups⁻¹ SigmaD).PosSemidef :=
    Matrix.posSemidef_kalmanCovStep_sub_of_noise_le F H Q hSigmaD hUps.inv hinv_le
  rw [hdare] at hstep_le
  exact ⟨hUps, (utilityLMIFeasible_iff_kalmanCovStep_le
    hSigmaD.isHermitian.isSymm hUps hL).mpr hstep_le⟩

/-- **Steady-state covariance feasibility for higher precisions**: under `Q ≥ 0`, detectability of
`(F, H)`, and stabilizability of `(F, CFC.sqrt Q)`, if `SigmaD ≥ 0` solves the DARE at precision
`UpsD > 0` with `H * SigmaD * Hᵀ > 0`, then every `Ups ≥ UpsD` satisfies
`kalmanSteadyCov F H Q Ups⁻¹ ≤ SigmaD`. -/
theorem utilityCovFeasible_of_dare_of_le {F Q SigmaD : Matrix n n ℝ} {H : Matrix p n ℝ}
    {UpsD Ups : Matrix p p ℝ} (hQ : Q.PosSemidef) (hdet : Matrix.IsDetectable F H)
    (hstab : Matrix.IsStabilizable F (CFC.sqrt Q)) (hSigmaD : SigmaD.PosSemidef)
    (hL : (H * SigmaD * Hᵀ).PosDef) (hUpsD : UpsD.PosDef)
    (hdare : Matrix.kalmanCovStep F H Q UpsD⁻¹ SigmaD = SigmaD)
    (hle : (Ups - UpsD).PosSemidef) :
    UtilityCovFeasible F H Q SigmaD Ups := by
  obtain ⟨hUps, hlmi⟩ := utilityLMIFeasible_of_dare_of_le hSigmaD hL hUpsD hdare hle
  exact kalmanSteadyCov_sub_of_utilityLMIFeasible hQ hdet hstab hSigmaD hL hUps hlmi

/-- **Factorized steady-state covariance feasibility for higher precisions**: factor form
(`Q = G * Gᵀ`) of `utilityCovFeasible_of_dare_of_le`. -/
theorem utilityCovFeasible_of_dare_of_le_of_factor [Fintype m] {F SigmaD : Matrix n n ℝ}
    {H : Matrix p n ℝ} {G : Matrix n m ℝ} {UpsD Ups : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable F H) (hstab : Matrix.IsStabilizable F G)
    (hSigmaD : SigmaD.PosSemidef) (hL : (H * SigmaD * Hᵀ).PosDef) (hUpsD : UpsD.PosDef)
    (hdare : Matrix.kalmanCovStep F H (G * Gᵀ) UpsD⁻¹ SigmaD = SigmaD)
    (hle : (Ups - UpsD).PosSemidef) :
    UtilityCovFeasible F H (G * Gᵀ) SigmaD Ups := by
  obtain ⟨hUps, hlmi⟩ := utilityLMIFeasible_of_dare_of_le hSigmaD hL hUpsD hdare hle
  exact kalmanSteadyCov_sub_of_utilityLMIFeasible_of_factor hdet hstab hSigmaD hL hUps hlmi

end MonotonePrecisionFamily

section SubhomogeneityAndOneDimEquivalence

/-- **Subhomogeneity of `Matrix.kalmanCovStep` under scaling `c ≥ 1`**: for any state and
observation dimensions `n, p`, if `Q ≥ 0`, `R > 0`, `Sigma ≥ 0`, and `1 ≤ c`, then
`kalmanCovStep F H Q R (c • Sigma) ≤ c • kalmanCovStep F H Q R Sigma`. -/
theorem kalmanCovStep_smul_le_of_one_le {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    {Q Sigma : Matrix n n ℝ} {R : Matrix p p ℝ} {c : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hSigma : Sigma.PosSemidef) (hc : 1 ≤ c) :
    (c • Matrix.kalmanCovStep F H Q R Sigma -
      Matrix.kalmanCovStep F H Q R (c • Sigma)).PosSemidef := by
  have hc_pos : 0 < c := by linarith
  have hc_sub : 0 ≤ c - 1 := by linarith
  have hQ_step :
      (Matrix.kalmanCovStep F H (c • Q) (c • R) (c • Sigma) -
        Matrix.kalmanCovStep F H Q (c • R) (c • Sigma)).PosSemidef := by
    have heq :
        Matrix.kalmanCovStep F H (c • Q) (c • R) (c • Sigma) -
          Matrix.kalmanCovStep F H Q (c • R) (c • Sigma) = (c - 1) • Q := by
      rw [Matrix.kalmanCovStep_def, Matrix.kalmanCovStep_def]
      rw [sub_smul, one_smul]
      abel
    rw [heq]
    exact hQ.smul hc_sub
  have hcR : (c • R - R).PosSemidef := by
    have heq : c • R - R = (c - 1) • R := by rw [sub_smul, one_smul]
    rw [heq]
    exact hR.posSemidef.smul hc_sub
  have hR_step :
      (Matrix.kalmanCovStep F H Q (c • R) (c • Sigma) -
        Matrix.kalmanCovStep F H Q R (c • Sigma)).PosSemidef :=
    Matrix.posSemidef_kalmanCovStep_sub_of_noise_le F H Q (hSigma.smul hc_pos.le) hR hcR
  have hsplit :
      c • Matrix.kalmanCovStep F H Q R Sigma -
        Matrix.kalmanCovStep F H Q R (c • Sigma) =
      (Matrix.kalmanCovStep F H (c • Q) (c • R) (c • Sigma) -
        Matrix.kalmanCovStep F H Q (c • R) (c • Sigma)) +
      (Matrix.kalmanCovStep F H Q (c • R) (c • Sigma) -
        Matrix.kalmanCovStep F H Q R (c • Sigma)) := by
    rw [smul_kalmanCovStep F H Q hR hSigma hc_pos.ne']
    abel
  rw [hsplit]
  exact hQ_step.add hR_step

/-- **Exact equivalence of Theorem 1, Eq. (3) in scalar state dimension (`n = Fin 1`)**:
under `Q ≥ 0`, detectability of `(F, H)`, stabilizability of `(F, CFC.sqrt Q)`, `SigmaD ≥ 0`,
`H * SigmaD * Hᵀ > 0`, and `Ups > 0`, feasibility of the utility LMI (`UtilityLMIFeasible`) is
equivalent to steady-state covariance feasibility (`UtilityCovFeasible`). -/
theorem utilityLMIFeasible_iff_utilityCovFeasible_fin_one {p : Type*} [Fintype p] [DecidableEq p]
    {F Q SigmaD : Matrix (Fin 1) (Fin 1) ℝ} {H : Matrix p (Fin 1) ℝ} {Ups : Matrix p p ℝ}
    (hQ : Q.PosSemidef) (hdet : Matrix.IsDetectable F H)
    (hstab : Matrix.IsStabilizable F (CFC.sqrt Q)) (hSigmaD : SigmaD.PosSemidef)
    (hL : (H * SigmaD * Hᵀ).PosDef) (hUps : Ups.PosDef) :
    UtilityLMIFeasible F H Q SigmaD Ups ↔ UtilityCovFeasible F H Q SigmaD Ups := by
  refine ⟨kalmanSteadyCov_sub_of_utilityLMIFeasible hQ hdet hstab hSigmaD hL hUps, fun hcov ↦ ?_⟩
  rw [utilityCovFeasible_iff] at hcov
  obtain ⟨_, hsub⟩ := hcov
  set SigmaInf := Matrix.kalmanSteadyCov F H Q Ups⁻¹
  have hInf : Matrix.IsStabilizingKalmanDARE F H Q Ups⁻¹ SigmaInf :=
    Matrix.isStabilizingKalmanDARE_kalmanSteadyCov hQ hUps.inv hdet hstab
  obtain ⟨hInf_psd, hdare, hFcl⟩ := Matrix.isStabilizingKalmanDARE_iff.mp hInf
  have hInf_nonneg : 0 ≤ SigmaInf 0 0 := hInf_psd.diag_nonneg
  have hsub_nonneg : 0 ≤ SigmaD 0 0 - SigmaInf 0 0 := by
    have hd := hsub.diag_nonneg (i := (0 : Fin 1))
    simpa only [Matrix.sub_apply] using hd
  by_cases hsInf : SigmaInf 0 0 = 0
  · have hSigmaInf0 : SigmaInf = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      exact hsInf
    have hQ0 : Q = 0 := by
      have hd0 := hdare
      rw [hSigmaInf0, Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_eq_sub] at hd0
      simpa only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, zero_add] using hd0
    have hF_stab : F.IsSchurStable := by
      have hK0 : Matrix.kalmanGain H SigmaInf Ups⁻¹ = 0 := by
        rw [hSigmaInf0, Matrix.kalmanGain_def, Matrix.zero_mul, Matrix.zero_mul]
      rw [hK0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hFcl
      exact hFcl
    have hF_quad : (SigmaD - F * SigmaD * Fᵀ).PosSemidef := by
      rw [finOne_sub_mul_transpose_eq_smul]
      exact hSigmaD.smul (sub_nonneg.mpr (finOne_sq_lt_one_of_isSchurStable hF_stab).le)
    have hgain_psd :
        ((F * SigmaD * Hᵀ) * (H * SigmaD * Hᵀ + Ups⁻¹)⁻¹ *
          (F * SigmaD * Hᵀ)ᵀ).PosSemidef :=
      posSemidef_mul_mul_transpose (F * SigmaD * Hᵀ) (hL.add hUps.inv).inv.posSemidef
    have htr : (F * SigmaD * Hᵀ)ᵀ = H * SigmaD * Fᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hSigmaD.isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hdiss : (SigmaD - Matrix.kalmanCovStep F H Q Ups⁻¹ SigmaD).PosSemidef := by
      rw [hQ0, Matrix.kalmanCovStep_def, Matrix.kalmanCovUpdate_eq_sub,
        Matrix.kalmanInnovationCov_def]
      have heq :
          SigmaD - (F * (SigmaD - SigmaD * Hᵀ * (H * SigmaD * Hᵀ + Ups⁻¹)⁻¹ * H * SigmaD) *
            Fᵀ + 0) =
          (SigmaD - F * SigmaD * Fᵀ) +
            (F * SigmaD * Hᵀ) * (H * SigmaD * Hᵀ + Ups⁻¹)⁻¹ * (F * SigmaD * Hᵀ)ᵀ := by
        rw [htr]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, add_zero]
        abel
      rw [heq]
      exact hF_quad.add hgain_psd
    exact (utilityLMIFeasible_iff_kalmanCovStep_le
      hSigmaD.isHermitian.isSymm hUps hL).mpr hdiss
  · have hsInf_pos : 0 < SigmaInf 0 0 := lt_of_le_of_ne hInf_nonneg (Ne.symm hsInf)
    set c : ℝ := SigmaD 0 0 / SigmaInf 0 0
    have hc_ge : 1 ≤ c := (one_le_div hsInf_pos).mpr (by linarith)
    have hcSigma : c • SigmaInf = SigmaD := by
      ext i j
      fin_cases i
      fin_cases j
      simp [c, div_mul_cancel₀ _ hsInf]
    have hscale := kalmanCovStep_smul_le_of_one_le F H hQ hUps.inv hInf_psd hc_ge
    rw [hdare, hcSigma] at hscale
    exact (utilityLMIFeasible_iff_kalmanCovStep_le
      hSigmaD.isHermitian.isSymm hUps hL).mpr hscale

end SubhomogeneityAndOneDimEquivalence

section NoiselessTheoreticalBound

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- **Universal steady-state noiseless lower bound** (Subsection III-A, Eq. (8) of
`arXiv:2006.08098v1`): if `Sigma0` is a stabilizing noiseless Kalman DARE solution (`R = 0`) and
`SigmaR` is any stabilizing Kalman DARE solution for measurement noise `R ≥ 0` with
`H * SigmaR * Hᵀ + R > 0`, then `Sigma0 ≤ SigmaR`. -/
theorem noiselessSteadyCov_le_of_isStabilizingKalmanDARE {F Q Sigma0 SigmaR : Matrix n n ℝ}
    {H : Matrix p n ℝ} {R : Matrix p p ℝ}
    (h0 : Matrix.IsStabilizingNoiselessKalmanDARE F H Q Sigma0)
    (hR : R.PosSemidef) (hSR_pos : (H * SigmaR * Hᵀ + R).PosDef)
    (hSigmaR : Matrix.IsStabilizingKalmanDARE F H Q R SigmaR) :
    (SigmaR - Sigma0).PosSemidef :=
  Matrix.posSemidef_sub_noiseless_of_isStabilizingKalmanDARE h0 hR hSR_pos hSigmaR

/-- **Noiseless theoretical lower bound on LMI-feasible targets** (Subsection III-A,
Eq. (8) of `arXiv:2006.08098v1`): if `Sigma0` is a stabilizing noiseless Kalman DARE
solution for `(F, H, Q)` and `Ups > 0` satisfies `UtilityLMIFeasible F H Q SigmaD Ups`, then
`Sigma0 ≤ SigmaD`. -/
theorem noiselessSteadyCov_le_of_utilityLMIFeasible {F Q Sigma0 SigmaD : Matrix n n ℝ}
    {H : Matrix p n ℝ} {Ups : Matrix p p ℝ}
    (h0 : Matrix.IsStabilizingNoiselessKalmanDARE F H Q Sigma0)
    (hQ : Q.PosSemidef) (hdet : Matrix.IsDetectable F H)
    (hstab : Matrix.IsStabilizable F (CFC.sqrt Q))
    (hSigmaD : SigmaD.PosSemidef) (hL : (H * SigmaD * Hᵀ).PosDef) (hUps : Ups.PosDef)
    (hlmi : UtilityLMIFeasible F H Q SigmaD Ups) :
    (SigmaD - Sigma0).PosSemidef := by
  set SigmaR := Matrix.kalmanSteadyCov F H Q Ups⁻¹
  have hSigmaR : Matrix.IsStabilizingKalmanDARE F H Q Ups⁻¹ SigmaR :=
    Matrix.isStabilizingKalmanDARE_kalmanSteadyCov hQ hUps.inv hdet hstab
  have hSR_pos : (H * SigmaR * Hᵀ + Ups⁻¹).PosDef := by
    rw [← Matrix.kalmanInnovationCov_def]
    exact Matrix.posDef_kalmanInnovationCov H hSigmaR.1 hUps.inv
  have h1 : (SigmaR - Sigma0).PosSemidef :=
    noiselessSteadyCov_le_of_isStabilizingKalmanDARE h0 hUps.inv.posSemidef hSR_pos hSigmaR
  have h2 : (SigmaD - SigmaR).PosSemidef :=
    (utilityCovFeasible_iff.mp
      (kalmanSteadyCov_sub_of_utilityLMIFeasible hQ hdet hstab hSigmaD hL hUps hlmi)).2
  have heq : SigmaD - Sigma0 = (SigmaD - SigmaR) + (SigmaR - Sigma0) := by abel
  rw [heq]
  exact h2.add h1

/-- **Factorized noiseless theoretical lower bound on LMI-feasible targets**: factor form
(`Q = G * Gᵀ`) of `noiselessSteadyCov_le_of_utilityLMIFeasible`. -/
theorem noiselessSteadyCov_le_of_utilityLMIFeasible_of_factor [Fintype m]
    {F Sigma0 SigmaD : Matrix n n ℝ} {H : Matrix p n ℝ} {G : Matrix n m ℝ} {Ups : Matrix p p ℝ}
    (h0 : Matrix.IsStabilizingNoiselessKalmanDARE F H (G * Gᵀ) Sigma0)
    (hdet : Matrix.IsDetectable F H) (hstab : Matrix.IsStabilizable F G)
    (hSigmaD : SigmaD.PosSemidef) (hL : (H * SigmaD * Hᵀ).PosDef) (hUps : Ups.PosDef)
    (hlmi : UtilityLMIFeasible F H (G * Gᵀ) SigmaD Ups) :
    (SigmaD - Sigma0).PosSemidef := by
  set SigmaR := Matrix.kalmanSteadyCov F H (G * Gᵀ) Ups⁻¹
  have hSigmaR : Matrix.IsStabilizingKalmanDARE F H (G * Gᵀ) Ups⁻¹ SigmaR :=
    Matrix.isStabilizingKalmanDARE_kalmanSteadyCov_of_factor hUps.inv hdet hstab
  have hSR_pos : (H * SigmaR * Hᵀ + Ups⁻¹).PosDef := by
    rw [← Matrix.kalmanInnovationCov_def]
    exact Matrix.posDef_kalmanInnovationCov H hSigmaR.1 hUps.inv
  have h1 : (SigmaR - Sigma0).PosSemidef :=
    noiselessSteadyCov_le_of_isStabilizingKalmanDARE h0 hUps.inv.posSemidef hSR_pos hSigmaR
  have h2 : (SigmaD - SigmaR).PosSemidef :=
    (utilityCovFeasible_iff.mp
      (kalmanSteadyCov_sub_of_utilityLMIFeasible_of_factor
        hdet hstab hSigmaD hL hUps hlmi)).2
  have heq : SigmaD - Sigma0 = (SigmaD - SigmaR) + (SigmaR - Sigma0) := by abel
  rw [heq]
  exact h2.add h1

/-- **Strict positivity of the noiseless steady-state covariance**: whenever `Q > 0`, any
stabilizing noiseless Kalman DARE solution `Sigma0` is strictly positive definite (`Sigma0 > 0`). -/
theorem posDef_noiselessSteadyCov_of_posDef {F Q Sigma0 : Matrix n n ℝ} {H : Matrix p n ℝ}
    (hQ : Q.PosDef) (h0 : Matrix.IsStabilizingNoiselessKalmanDARE F H Q Sigma0) :
    Sigma0.PosDef := by
  obtain ⟨hSigma0_psd, hHS0, hdare0, -⟩ := (Matrix.isStabilizingNoiselessKalmanDARE_iff).mp h0
  have hS0_unit : IsUnit (Matrix.kalmanInnovationCov H Sigma0 0) := by
    simpa only [Matrix.kalmanInnovationCov_def, add_zero] using hHS0.isUnit
  have hj0 := Matrix.kalmanCovStep_eq_joseph F H Q hS0_unit
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at hj0
  have hstep :
      Sigma0 =
        (F - F * Matrix.kalmanGain H Sigma0 0 * H) * Sigma0 *
          (F - F * Matrix.kalmanGain H Sigma0 0 * H)ᵀ + Q :=
    hdare0.symm.trans hj0
  have hsub_eq :
      Sigma0 - Q =
        (F - F * Matrix.kalmanGain H Sigma0 0 * H) * Sigma0 *
          (F - F * Matrix.kalmanGain H Sigma0 0 * H)ᵀ := by
    nth_rw 1 [hstep]
    exact add_sub_cancel_right _ Q
  have hsub : (Sigma0 - Q).PosSemidef := by
    rw [hsub_eq]
    exact posSemidef_mul_mul_transpose _ hSigma0_psd
  have heq : Sigma0 = Q + (Sigma0 - Q) := by abel
  rw [heq]
  exact hQ.add_posSemidef hsub

end NoiselessTheoreticalBound

end Papers.arxiv_2006_08098
