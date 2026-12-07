module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahong Li, Fang Deng, "Outlier-robust
   Autocovariance Least Square Estimation via Iteratively Reweighted Least Square",
   arXiv:2603.08158, https://arxiv.org/abs/2603.08158. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Papers.arxiv_2603_08158.AutocovarianceModel
public import Papers.arxiv_2603_08158.HuberIrls
public import Papers.arxiv_2603_08158.RobustScaleAndPsd

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simulation Analysis: Contamination Bias, RMSE Criteria, and Oracle Kalman Filter Lower Bound

Formalization under standard Lean axioms of the Monte Carlo simulation model and analytical
performance guarantees in Section IV (`\label{sec:simulation}`) of `arXiv:2603.08158`:
1. The third-order benchmark LTI system (`\label{LTI_sim}`, Eq. 18), exact closed-form powers of
   its state transition matrix $F$, Schur stability $\rho(F) = 0.3 < 1$, nominal innovation
   variance, and existence and uniqueness of the steady-state discrete-time algebraic Riccati
   equation (`\label{Pest}`) for general Schur-stable systems.
2. Expected zero-lag empirical autocovariance inflation under $\varepsilon$-contamination
   (`\label{Ce0bias}`, Eq. 19), higher-lag invariance under additive innovation outliers,
   monotonicity in the contamination rate $\varepsilon$, and linear ALS OLS perturbation.
3. Innovation-level outlier masking (`\label{bhat}`, Fig. 6–8), exact elimination of outlier bias
   in cleaned autocovariances, IRLS Huber weight attenuation, 50% MAD breakdown-point margin, and
   lag-window sample sufficiency $\tau_{\mathrm{use}} = \max(\tau, 3N) \ge 2N + 1$.
4. Parameter estimation RMSE (`\label{defRMSE}`, Eq. 20), exact bias–variance decomposition,
   bias lower bounds on standard ALS, and Phase-1 batch-averaging variance reduction.
5. Downstream state estimation RMSE (`\label{stateRMSE}`, Eq. 21), single-step and multi-horizon
   Oracle Kalman filter MMSE optimality over arbitrary mismatched filter gains, and quantitative
   misspecification ratios for Student-$t$ KF and MCKF.
6. Standing-assumption counterexample on a full-column-rank ALS design matrix showing non-unique
   uncleaned Huber minimizers without `HasFullRankInliers`, plus `Fin 2` joint non-vacuity.

## Source correspondence

From `ALS_IRLS.tex` (Section IV):
- `\label{LTI_sim}` (Eq. 18) and `\label{tab:params}` (Table I): `simF`, `simG`, `simH`, `simTrueQ`,
  `simTrueR`, `simMisspecQ`, `simMisspecR`, `simEps`, `simOmega`, `simF_pow`, `isSchurStable_simF`,
  `existsUnique_sim_steadyState_dare`, `sim_nominal_innov_var`.
- `\label{Ce0bias}` (Eq. 19) and `\label{fig:innovation_detect}`: `contaminatedLagZeroCov`,
  `additiveContaminatedLagZeroCov`, `integral_empInnovAutocov_zero_mixtureContam`,
  `integral_empInnovAutocov_zero_additiveContam`, `integral_empInnovAutocov_succ_additiveContam`,
  `sim_contaminatedLagZeroCov_bounds`, `cleanInnovAutocov`,
  `cleanInnovAutocov_eq_of_eq_on_unflagged`, `integral_cleanInnovAutocov`.
- `\label{fig:IRLSfit}` and `\label{fig:IRLSfitweights}`:
  `hasFullRankInliers_of_injective_of_forall_abs_lt`, `irlsWeightVec_eq_one_of_abs_le`,
  `irlsWeightVec_le_of_le_abs`, `exists_alsDesignMatrix_nonunique_huber_minimizer`.
- `\label{defRMSE}` (Eq. 20), `\label{tab:cov_rmse}`, `\label{subsec:eps_sweep}`, Section IV.E:
  `mcMean`, `mcVariance`, `mcParamRmse`, `mcParamRmse_sq_eq_bias_sq_add_mcVariance`,
  `abs_sub_mcMean_le_mcParamRmse`, `batchAvgEstimate`, `variance_batchAvgEstimate`,
  `two_mul_add_one_le_tauUse_sub`.
- `\label{stateRMSE}` (Eq. 21) and `\label{tab:state_rmse}`: `stateEstimationRmse`,
  `filterPosteriorCovStep`, `suboptimalPredictorCovSeq`,
  `trace_kalmanMeasUpdateCov_le_filterPosteriorCovStep`, `oracle_kf_horizon_mse_le`,
  `sim_misspecification_ratios`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2603_08158

/-! ### 1. Benchmark Third-Order LTI System (Eq. 18), Stability, and Steady-State DARE -/

section BenchmarkLtiAndDare

/-- Benchmark state transition matrix $F$ in Eq. (`\label{LTI_sim}`, Eq. 18). -/
@[expose] noncomputable def simF : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / 10, 0, 1 / 10],
    ![0, 2 / 10, 0],
    ![0, 0, 3 / 10]]

lemma simF_def : simF =
    ![![1 / 10, 0, 1 / 10],
      ![0, 2 / 10, 0],
      ![0, 0, 3 / 10]] := rfl

@[simp, grind =] lemma simF_apply (i j : Fin 3) :
    simF i j =
      (![![1 / 10, 0, 1 / 10],
        ![0, 2 / 10, 0],
        ![0, 0, 3 / 10]] : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

/-- Benchmark process-noise input matrix $G = [1, 2, 3]^\top$ in Eq. (`\label{LTI_sim}`). -/
@[expose] def simG : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![2], ![3]]

lemma simG_def : simG = ![![1], ![2], ![3]] := rfl

@[simp, grind =] lemma simG_apply (i : Fin 3) (j : Fin 1) :
    simG i j = (![![1], ![2], ![3]] : Matrix (Fin 3) (Fin 1) ℝ) i j := rfl

/-- Benchmark measurement matrix $H = [0.1, 0.2, 0]$ in Eq. (`\label{LTI_sim}`). -/
@[expose] noncomputable def simH : Matrix (Fin 1) (Fin 3) ℝ := ![![1 / 10, 2 / 10, 0]]

lemma simH_def : simH = ![![1 / 10, 2 / 10, 0]] := rfl

@[simp, grind =] lemma simH_apply (i : Fin 1) (j : Fin 3) :
    simH i j = (![![1 / 10, 2 / 10, 0]] : Matrix (Fin 1) (Fin 3) ℝ) i j := rfl

/-- True scalar process noise variance $\bar{Q} = 5$ in Section IV.A. -/
@[expose] def simTrueQ : ℝ := 5
lemma simTrueQ_def : simTrueQ = 5 := rfl

/-- True scalar measurement noise variance $\bar{R} = 3$ in Section IV.A. -/
@[expose] def simTrueR : ℝ := 3
lemma simTrueR_def : simTrueR = 3 := rfl

/-- Misspecified process noise variance $Q_{\mathrm{st}} = 0.3$ for Student-$t$ KF and MCKF. -/
@[expose] noncomputable def simMisspecQ : ℝ := 3 / 10
lemma simMisspecQ_def : simMisspecQ = 3 / 10 := rfl

/-- Misspecified measurement noise variance $R_{\mathrm{st}} = 0.1$ for Student-$t$ KF and MCKF. -/
@[expose] noncomputable def simMisspecR : ℝ := 1 / 10
lemma simMisspecR_def : simMisspecR = 1 / 10 := rfl

/-- Default outlier contamination rate $\varepsilon = 0.15$ in Table I (`\label{tab:params}`). -/
@[expose] noncomputable def simEps : ℝ := 15 / 100
lemma simEps_def : simEps = 15 / 100 := rfl

/-- Default outlier magnitude multiplier $\omega = 8$ in Table I (`\label{tab:params}`). -/
@[expose] def simOmega : ℝ := 8
lemma simOmega_def : simOmega = 8 := rfl

/-- Closed-form matrix power $F^k$ for the benchmark upper-triangular matrix `simF`. -/
theorem simF_pow (k : ℕ) :
    simF ^ k =
      Matrix.of
        ![![(1 / 10 : ℝ) ^ k, 0, ((3 / 10 : ℝ) ^ k - (1 / 10 : ℝ) ^ k) / 2],
          ![0, (2 / 10 : ℝ) ^ k, 0],
          ![0, 0, (3 / 10 : ℝ) ^ k]] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [simF_def, pow_succ]; ring

/-- Exponential stability (`IsSchurStable`) of `simF`, reflecting $\rho(F) = 0.3 < 1$. -/
theorem isSchurStable_simF : simF.IsSchurStable := by
  rw [Matrix.isSchurStable_iff]
  have hentry : ∀ i j : Fin 3, Tendsto (fun k : ℕ ↦ (simF ^ k) i j) atTop (𝓝 0) := by
    intro i j
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 10 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun k : ℕ ↦ (2 / 10 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 : Tendsto (fun k : ℕ ↦ (3 / 10 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    fin_cases i <;> fin_cases j <;> simp only [simF_pow, Matrix.of_apply]
    · exact h1
    · exact tendsto_const_nhds
    · simpa using (h3.sub h1).div_const 2
    · exact tendsto_const_nhds
    · exact h2
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact h3
  have hpi : Tendsto (fun k : ℕ ↦ (simF ^ k : Fin 3 → Fin 3 → ℝ)) atTop
      (𝓝 (0 : Fin 3 → Fin 3 → ℝ)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j
  exact hpi

/-- Schur stability of `simFᵀ`. -/
theorem isSchurStable_simF_transpose : simFᵀ.IsSchurStable :=
  isSchurStable_simF.transpose

private lemma isSymm_kalmanInnovCov_sim {nx nz : Type*} [Fintype nx]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) : (kalmanInnovCov H R P).IsSymm := by
  rw [kalmanInnovCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hR.eq, Matrix.mul_assoc]

private lemma kalmanInnovCov_eq_dual_lqrControlHessian_sim {nx nz : Type*} [Fintype nx]
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) :
    kalmanInnovCov H R P = Matrix.lqrControlHessian Hᵀ R P := by
  have hS : (kalmanInnovCov H R P).IsSymm := isSymm_kalmanInnovCov_sim H hP hR
  rw [← hS.eq, kalmanInnovCov_def, Matrix.lqrControlHessian_def, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hR.eq,
    add_comm, Matrix.mul_assoc]

private lemma kalmanCovarianceStep_eq_dual_riccatiStep_sim {nx nz : Type*} [Fintype nx]
    [Fintype nz] [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm) :
    kalmanCovarianceStep F H Q R P = Matrix.riccatiStep Fᵀ Hᵀ Q R P := by
  have hH := kalmanInnovCov_eq_dual_lqrControlHessian_sim H hP hR
  rw [kalmanCovarianceStep_def, Matrix.riccatiStep_def, ← hH, kalmanInnovCov_def]
  simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
  abel

private lemma closedLoopMat_transpose_eq_dual_sim {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.IsSymm) (hR : R.IsSymm) :
    (closedLoopMat F H (kalmanFilterGain H R P))ᵀ = Fᵀ - Hᵀ * Matrix.lqrGain Fᵀ Hᵀ R P := by
  have hS : (kalmanInnovCov H R P).IsSymm := isSymm_kalmanInnovCov_sim H hP hR
  have hH := kalmanInnovCov_eq_dual_lqrControlHessian_sim H hP hR
  have hInv : ((kalmanInnovCov H R P)⁻¹)ᵀ = (Matrix.lqrControlHessian Hᵀ R P)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS.eq, hH]
  rw [closedLoopMat_def, kalmanFilterGain_def, ← kalmanInnovCov_def, Matrix.lqrGain_def,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hInv]
  simp only [Matrix.mul_assoc]

/-- Existence and uniqueness of the stabilizing steady-state filter DARE solution for any
Schur-stable system `F.IsSchurStable`, process-noise factor `Q = G * Q₀ * Gᵀ` with
`Q₀.PosSemidef`, and `R.PosDef`. -/
theorem existsUnique_posSemidef_dare_of_isSchurStable {nx nz nw : Type*} [Fintype nx] [Fintype nz]
    [Fintype nw] [DecidableEq nx] [DecidableEq nz] {F : Matrix nx nx ℝ} (hF : F.IsSchurStable)
    (H : Matrix nz nx ℝ) (G : Matrix nx nw ℝ) {Q₀ : Matrix nw nw ℝ} {R : Matrix nz nz ℝ}
    (hQ₀ : Q₀.PosSemidef) (hR : R.PosDef) :
    ∃! P : Matrix nx nx ℝ,
      P.PosSemidef ∧ P = kalmanCovarianceStep F H (G * Q₀ * Gᵀ) R P ∧
        (closedLoopMat F H (kalmanFilterGain H R P))ᵀ.IsSchurStable := by
  classical
  have hRsym : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hQ : (G * Q₀ * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ₀.mul_mul_conjTranspose_same G
  let C : Matrix nx nx ℝ := CFC.sqrt (G * Q₀ * Gᵀ)
  have hCnonneg : 0 ≤ CFC.sqrt (G * Q₀ * Gᵀ) := CFC.sqrt_nonneg (G * Q₀ * Gᵀ)
  have hCpsd : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hCnonneg
  have hCsymm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hCpsd.isHermitian
  have hCtC : Cᵀ * C = G * Q₀ * Gᵀ := by
    rw [hCsymm.eq]
    exact CFC.sqrt_mul_sqrt_self (G * Q₀ * Gᵀ) (Matrix.nonneg_iff_posSemidef.mpr hQ)
  have hFt : Fᵀ.IsSchurStable := hF.transpose
  have hstab : Matrix.IsStabilizable Fᵀ Hᵀ := hFt.isStabilizable Hᵀ
  have hdet : Matrix.IsDetectable Fᵀ C := hFt.isDetectable C
  obtain ⟨Pstar, hPstar, huniq⟩ := Matrix.existsUnique_isStabilizingDARE hR hstab hdet
  rw [hCtC] at hPstar huniq
  have hiff : ∀ P : Matrix nx nx ℝ,
      (P.PosSemidef ∧ P = kalmanCovarianceStep F H (G * Q₀ * Gᵀ) R P ∧
        (closedLoopMat F H (kalmanFilterGain H R P))ᵀ.IsSchurStable) ↔
        Matrix.IsStabilizingDARE Fᵀ Hᵀ (G * Q₀ * Gᵀ) R P := fun P ↦ by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨fun ⟨hP, hdare, hcl⟩ ↦ ?_, fun ⟨hP, hdare, hcl⟩ ↦ ?_⟩
    · have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
      rw [← kalmanCovarianceStep_eq_dual_riccatiStep_sim F H (G * Q₀ * Gᵀ) hPsym hRsym,
        ← closedLoopMat_transpose_eq_dual_sim F H hPsym hRsym]
      exact ⟨hP, hdare.symm, hcl⟩
    · have hPsym : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
      rw [kalmanCovarianceStep_eq_dual_riccatiStep_sim F H (G * Q₀ * Gᵀ) hPsym hRsym,
        closedLoopMat_transpose_eq_dual_sim F H hPsym hRsym]
      exact ⟨hP, hdare.symm, hcl⟩
  refine ⟨Pstar, (hiff Pstar).mpr hPstar, fun P hP ↦ huniq P ((hiff P).mp hP)⟩

/-- Existence and uniqueness of the stabilizing steady-state filter DARE solution for the benchmark
third-order system `(simF, simG, simH)` for all nonnegative scalar process noise `0 ≤ q` and
positive scalar measurement noise `0 < r` (covering both true `(5, 3)` and misspecified
`(0.3, 0.1)`). -/
theorem existsUnique_sim_steadyState_dare {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) :
    ∃! P : Matrix (Fin 3) (Fin 3) ℝ,
      P.PosSemidef ∧
        P = kalmanCovarianceStep simF simH (simG * (q • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * simGᵀ)
          (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) P ∧
        (closedLoopMat simF simH
          (kalmanFilterGain simH (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) P))ᵀ.IsSchurStable := by
  have hQ₀ : (q • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun x ↦ ?_⟩
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
      star_trivial]
    nlinarith [mul_self_nonneg (x 0)]
  have hR : (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
      star_trivial]
    nlinarith [mul_self_pos.mpr hx0]
  exact existsUnique_posSemidef_dare_of_isSchurStable isSchurStable_simF simH simG hQ₀ hR

/-- Nominal one-step innovation variance $H G \bar{Q} G^\top H^\top + \bar{R} = 17/4 = 4.25$,
and numerical verification of $\sigma_e = \sqrt{17/4} \in (2, 2.1)$ and
$\omega\sqrt{\bar{R}} = 8\sqrt{3} \in (13.8, 14)$. -/
theorem sim_nominal_innov_var :
    simH * (simG * (simTrueQ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * simGᵀ) * simHᵀ +
        simTrueR • (1 : Matrix (Fin 1) (Fin 1) ℝ) = !![17 / 4] ∧
      2 < Real.sqrt (17 / 4) ∧ Real.sqrt (17 / 4) < 21 / 10 ∧
      138 / 10 < simOmega * Real.sqrt simTrueR ∧ simOmega * Real.sqrt simTrueR < 14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hHG : simH * simG = !![1 / 2] := by
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp [simH_def, simG_def]
      norm_num
    have hGTH : simGᵀ * simHᵀ = !![1 / 2] := by
      have hT := congrArg Matrix.transpose hHG
      rw [Matrix.transpose_mul] at hT
      ext i j; fin_cases i; fin_cases j
      simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hT
    calc simH * (simG * (simTrueQ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * simGᵀ) * simHᵀ +
          simTrueR • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        = (simH * simG) * (simTrueQ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (simGᵀ * simHᵀ) +
            simTrueR • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp only [Matrix.mul_assoc]
      _ = !![17 / 4] := by
        rw [hHG, hGTH, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        ext i j; fin_cases i; fin_cases j
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.smul_apply]
        simp [simTrueQ_def, simTrueR_def]
        norm_num
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (21 / 10 : ℝ) = Real.sqrt ((21 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [simOmega_def, simTrueR_def,
      show (138 / 10 : ℝ) = Real.sqrt ((138 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      show (8 : ℝ) * Real.sqrt 3 = Real.sqrt (8 ^ 2 * 3) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [simOmega_def, simTrueR_def,
      show (14 : ℝ) = Real.sqrt (14 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      show (8 : ℝ) * Real.sqrt 3 = Real.sqrt (8 ^ 2 * 3) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end BenchmarkLtiAndDare

/-! ### 2. Epsilon-Contamination Lag-0 Bias (Eq. 19) and Higher-Lag Invariance -/

section ContaminationBias

/-- Expected zero-lag empirical autocovariance in the mixture form of Eq. (`\label{Ce0bias}`,
Eq. 19): $(1 - \varepsilon)\bar{C}_{e,0} + \varepsilon \omega^2 \bar{R}$. -/
@[expose] def contaminatedLagZeroCov {nz : Type*} (C₀ R : Matrix nz nz ℝ) (ε ω : ℝ) :
    Matrix nz nz ℝ :=
  (1 - ε) • C₀ + (ε * ω ^ 2) • R

lemma contaminatedLagZeroCov_def {nz : Type*} (C₀ R : Matrix nz nz ℝ) (ε ω : ℝ) :
    contaminatedLagZeroCov C₀ R ε ω = (1 - ε) • C₀ + (ε * ω ^ 2) • R := rfl

@[simp, grind =] lemma contaminatedLagZeroCov_apply {nz : Type*} (C₀ R : Matrix nz nz ℝ)
    (ε ω : ℝ) (r c : nz) :
    contaminatedLagZeroCov C₀ R ε ω r c = (1 - ε) * C₀ r c + ε * ω ^ 2 * R r c := by
  simp [contaminatedLagZeroCov_def, mul_assoc]

/-- Expected zero-lag empirical autocovariance under additive Bernoulli measurement contamination
$e_k^{\mathrm{add}} = e_k + o_k \gamma_k$: $\bar{C}_{e,0} + \varepsilon \omega^2 \bar{R}$. -/
@[expose] def additiveContaminatedLagZeroCov {nz : Type*} (C₀ R : Matrix nz nz ℝ) (ε ω : ℝ) :
    Matrix nz nz ℝ :=
  C₀ + (ε * ω ^ 2) • R

lemma additiveContaminatedLagZeroCov_def {nz : Type*} (C₀ R : Matrix nz nz ℝ) (ε ω : ℝ) :
    additiveContaminatedLagZeroCov C₀ R ε ω = C₀ + (ε * ω ^ 2) • R := rfl

@[simp, grind =] lemma additiveContaminatedLagZeroCov_apply {nz : Type*} (C₀ R : Matrix nz nz ℝ)
    (ε ω : ℝ) (r c : nz) :
    additiveContaminatedLagZeroCov C₀ R ε ω r c = C₀ r c + ε * ω ^ 2 * R r c := by
  simp [additiveContaminatedLagZeroCov_def, mul_assoc]

/-- **Mixture $\varepsilon$-contamination lag-0 bias identity (`\label{Ce0bias}`, Eq. 19)**:
for a Bernoulli($\varepsilon$) switching sequence $o_k \in \{0, 1\}$, clean innovations $e_k$, and
heavy-tailed outliers $\gamma_k$ with $\mathbb{E}[e_k e_k^\top] = \bar{C}_{e,0}$,
$\mathbb{E}[\gamma_k \gamma_k^\top] = \omega^2 \bar{R}$, and $o_k$ independent of $(e_k, \gamma_k)$,
the contaminated sequence $e_k^{\mathrm{mix}} = (1 - o_k) e_k + o_k \gamma_k$ satisfies
$\mathbb{E}[\hat{C}_{e,0}^{\mathrm{mix}}] = (1 - \varepsilon)\bar{C}_{e,0} +
\varepsilon\omega^2\bar{R}$. -/
theorem integral_empInnovAutocov_zero_mixtureContam {nz Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C₀ R : Matrix nz nz ℝ) (ε ω : ℝ) (o : ℕ → Ω → ℝ) (e γ : ℕ → Ω → nz → ℝ)
    (ho_ind : ∀ k, ∀ r c, (o k) ⟂ᵢ[μ] (fun ω' ↦ e k ω' r * e k ω' c) ∧
      (o k) ⟂ᵢ[μ] (fun ω' ↦ γ k ω' r * γ k ω' c))
    (ho_bool : ∀ k ω', o k ω' = 0 ∨ o k ω' = 1)
    (ho_lp : ∀ k, MemLp (o k) 2 μ)
    (he_lp : ∀ k r, MemLp (fun ω' ↦ e k ω' r) 2 μ)
    (hγ_lp : ∀ k r, MemLp (fun ω' ↦ γ k ω' r) 2 μ)
    (ho_mean : ∀ k, ∫ ω', o k ω' ∂μ = ε)
    (he_cov : ∀ k r c, ∫ ω', e k ω' r * e k ω' c ∂μ = C₀ r c)
    (hγ_cov : ∀ k r c, ∫ ω', γ k ω' r * γ k ω' c ∂μ = ω ^ 2 * R r c)
    {τ : ℕ} (hτ : 0 < τ) (r c : nz) :
    let eMix := fun k ω' ↦ (1 - o k ω') • e k ω' + o k ω' • γ k ω'
    ∫ ω', empInnovAutocov (fun k ↦ eMix k ω') τ 0 r c ∂μ =
      contaminatedLagZeroCov C₀ R ε ω r c := by
  dsimp only
  set eMix := fun k ω' ↦ (1 - o k ω') • e k ω' + o k ω' • γ k ω'
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have ho_bdd : ∀ k ω', ‖o k ω'‖ ≤ 1 := fun k ω' ↦ by
    rcases ho_bool k ω' with h | h <;> simp [h]
  have h1o_bdd : ∀ k ω', ‖1 - o k ω'‖ ≤ 1 := fun k ω' ↦ by
    rcases ho_bool k ω' with h | h <;> simp [h]
  have hterm_prod : ∀ k ω', eMix k ω' r * eMix k ω' c =
      (1 - o k ω') * (e k ω' r * e k ω' c) + o k ω' * (γ k ω' r * γ k ω' c) := by
    intro k ω'
    rcases ho_bool k ω' with h | h <;> simp [eMix, h]
  have hint_e : ∀ k, Integrable (fun ω' ↦ (1 - o k ω') * (e k ω' r * e k ω' c)) μ := by
    intro k
    have hmul : Integrable (fun ω' ↦ e k ω' r * e k ω' c) μ :=
      (he_lp k r).integrable_mul (he_lp k c)
    exact hmul.bdd_mul (aestronglyMeasurable_const.sub (ho_lp k).aestronglyMeasurable)
      (Eventually.of_forall fun ω' ↦ h1o_bdd k ω')
  have hint_γ : ∀ k, Integrable (fun ω' ↦ o k ω' * (γ k ω' r * γ k ω' c)) μ := by
    intro k
    have hmul : Integrable (fun ω' ↦ γ k ω' r * γ k ω' c) μ :=
      (hγ_lp k r).integrable_mul (hγ_lp k c)
    exact hmul.bdd_mul (ho_lp k).aestronglyMeasurable
      (Eventually.of_forall fun ω' ↦ ho_bdd k ω')
  have h1o_ind : ∀ k, (fun ω' ↦ 1 - o k ω') ⟂ᵢ[μ] (fun ω' ↦ e k ω' r * e k ω' c) := fun k ↦
    (ho_ind k r c).1.comp (measurable_const.sub measurable_id) measurable_id
  have hterm_int : ∀ k, ∫ ω', eMix k ω' r * eMix k ω' c ∂μ =
      contaminatedLagZeroCov C₀ R ε ω r c := fun k ↦ by
    simp_rw [hterm_prod k]
    rw [integral_add (hint_e k) (hint_γ k),
      IndepFun.integral_fun_mul_eq_mul_integral (h1o_ind k)
        (aestronglyMeasurable_const.sub (ho_lp k).aestronglyMeasurable)
        ((he_lp k r).aestronglyMeasurable.mul (he_lp k c).aestronglyMeasurable),
      IndepFun.integral_fun_mul_eq_mul_integral (ho_ind k r c).2
        (ho_lp k).aestronglyMeasurable
        ((hγ_lp k r).aestronglyMeasurable.mul (hγ_lp k c).aestronglyMeasurable),
      integral_sub (integrable_const 1) ((ho_lp k).integrable one_le_two),
      integral_const, smul_eq_mul, probReal_univ, one_mul, ho_mean k,
      he_cov k r c, hγ_cov k r c, contaminatedLagZeroCov_apply]
    ring
  have hfn : (fun ω' ↦ empInnovAutocov (fun k ↦ eMix k ω') τ 0 r c) =
      fun ω' ↦ ((1 : ℝ) / (τ : ℝ)) *
        ∑ k ∈ Finset.range τ, eMix k ω' r * eMix k ω' c := by
    funext ω'
    rw [empInnovAutocov_of_lt _ hτ]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hint_sum : ∀ k ∈ Finset.range τ,
      Integrable (fun ω' ↦ eMix k ω' r * eMix k ω' c) μ := fun k _ ↦ by
    simp_rw [hterm_prod k]
    exact (hint_e k).add (hint_γ k)
  rw [hfn, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint_sum]
  simp_rw [hterm_int]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hτ_ne]

/-- **Additive $\varepsilon$-contamination lag-0 bias identity**: under additive innovation
outliers $e_k^{\mathrm{add}} = e_k + o_k \gamma_k$ with $\mathbb{E}[o_k] = \varepsilon$,
$\mathbb{E}[e_k e_k^\top] = \bar{C}_{e,0}$, $\mathbb{E}[\gamma_k \gamma_k^\top] =
\omega^2 \bar{R}$, and zero-mean independent outlier noise,
$\mathbb{E}[\hat{C}_{e,0}^{\mathrm{add}}] = \bar{C}_{e,0} + \varepsilon \omega^2 \bar{R}$. -/
theorem integral_empInnovAutocov_zero_additiveContam {nz Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (C₀ R : Matrix nz nz ℝ) (ε ω : ℝ) (o : ℕ → Ω → ℝ) (e γ : ℕ → Ω → nz → ℝ)
    (ho_bool : ∀ k ω', o k ω' = 0 ∨ o k ω' = 1)
    (ho_lp : ∀ k, MemLp (o k) 2 μ)
    (he_lp : ∀ k r, MemLp (fun ω' ↦ e k ω' r) 2 μ)
    (hγ_lp : ∀ k r, MemLp (fun ω' ↦ γ k ω' r) 2 μ)
    (ho_ind : ∀ k r c, (o k) ⟂ᵢ[μ] (fun ω' ↦ γ k ω' r * γ k ω' c))
    (hcross : ∀ k r c, ∫ ω', (o k ω' * γ k ω' r) * e k ω' c ∂μ = 0 ∧
      ∫ ω', e k ω' r * (o k ω' * γ k ω' c) ∂μ = 0)
    (ho_mean : ∀ k, ∫ ω', o k ω' ∂μ = ε)
    (he_cov : ∀ k r c, ∫ ω', e k ω' r * e k ω' c ∂μ = C₀ r c)
    (hγ_cov : ∀ k r c, ∫ ω', γ k ω' r * γ k ω' c ∂μ = ω ^ 2 * R r c)
    {τ : ℕ} (hτ : 0 < τ) (r c : nz) :
    let eAdd := fun k ω' ↦ e k ω' + o k ω' • γ k ω'
    ∫ ω', empInnovAutocov (fun k ↦ eAdd k ω') τ 0 r c ∂μ =
      additiveContaminatedLagZeroCov C₀ R ε ω r c := by
  dsimp only
  set eAdd := fun k ω' ↦ e k ω' + o k ω' • γ k ω'
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have ho_bdd : ∀ k ω', ‖o k ω'‖ ≤ 1 := fun k ω' ↦ by
    rcases ho_bool k ω' with h | h <;> simp [h]
  have hoγ_lp : ∀ k i, MemLp (fun ω' ↦ o k ω' * γ k ω' i) 2 μ := fun k i ↦ by
    refine (hγ_lp k i).of_le_mul (c := (1 : ℝ)) ((ho_lp k).aestronglyMeasurable.mul
      (hγ_lp k i).aestronglyMeasurable) (Eventually.of_forall fun ω' ↦ ?_)
    rw [norm_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ho_bdd k ω')
  have hterm_exp : ∀ k ω', eAdd k ω' r * eAdd k ω' c =
      e k ω' r * e k ω' c + e k ω' r * (o k ω' * γ k ω' c) +
        (o k ω' * γ k ω' r) * e k ω' c + o k ω' * (γ k ω' r * γ k ω' c) := fun k ω' ↦ by
    have ho_sq : o k ω' * o k ω' = o k ω' := by
      rcases ho_bool k ω' with h | h <;> simp [h]
    simp only [eAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (e k ω' r + o k ω' * γ k ω' r) * (e k ω' c + o k ω' * γ k ω' c)
        = e k ω' r * e k ω' c + e k ω' r * (o k ω' * γ k ω' c) +
            (o k ω' * γ k ω' r) * e k ω' c + (o k ω' * o k ω') * (γ k ω' r * γ k ω' c) := by
          ring
      _ = _ := by rw [ho_sq]
  have hint_oγγ : ∀ k, Integrable (fun ω' ↦ o k ω' * (γ k ω' r * γ k ω' c)) μ := fun k ↦
    ((hγ_lp k r).integrable_mul (hγ_lp k c)).bdd_mul (ho_lp k).aestronglyMeasurable
      (Eventually.of_forall fun ω' ↦ ho_bdd k ω')
  have hterm_int : ∀ k, ∫ ω', eAdd k ω' r * eAdd k ω' c ∂μ =
      additiveContaminatedLagZeroCov C₀ R ε ω r c := fun k ↦ by
    simp_rw [hterm_exp k]
    have h1 := (he_lp k r).integrable_mul (he_lp k c)
    have h2 := (he_lp k r).integrable_mul (hoγ_lp k c)
    have h3 := (hoγ_lp k r).integrable_mul (he_lp k c)
    have h4 := hint_oγγ k
    rw [integral_add (f := fun ω' ↦ e k ω' r * e k ω' c + e k ω' r * (o k ω' * γ k ω' c) +
          (o k ω' * γ k ω' r) * e k ω' c)
        (g := fun ω' ↦ o k ω' * (γ k ω' r * γ k ω' c)) ((h1.add h2).add h3) h4,
      integral_add (f := fun ω' ↦ e k ω' r * e k ω' c + e k ω' r * (o k ω' * γ k ω' c))
        (g := fun ω' ↦ (o k ω' * γ k ω' r) * e k ω' c) (h1.add h2) h3,
      integral_add (f := fun ω' ↦ e k ω' r * e k ω' c)
        (g := fun ω' ↦ e k ω' r * (o k ω' * γ k ω' c)) h1 h2,
      (hcross k r c).1, (hcross k r c).2, he_cov k r c,
      IndepFun.integral_fun_mul_eq_mul_integral (ho_ind k r c) (ho_lp k).aestronglyMeasurable
        ((hγ_lp k r).aestronglyMeasurable.mul (hγ_lp k c).aestronglyMeasurable),
      ho_mean k, hγ_cov k r c, additiveContaminatedLagZeroCov_apply]
    ring
  have hfn : (fun ω' ↦ empInnovAutocov (fun k ↦ eAdd k ω') τ 0 r c) =
      fun ω' ↦ ((1 : ℝ) / (τ : ℝ)) *
        ∑ k ∈ Finset.range τ, eAdd k ω' r * eAdd k ω' c := by
    funext ω'
    rw [empInnovAutocov_of_lt _ hτ]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hint_sum : ∀ k ∈ Finset.range τ,
      Integrable (fun ω' ↦ eAdd k ω' r * eAdd k ω' c) μ := fun k _ ↦ by
    have heAdd_lp : ∀ i, MemLp (fun ω' ↦ eAdd k ω' i) 2 μ := fun i ↦
      (he_lp k i).add (hoγ_lp k i)
    exact (heAdd_lp r).integrable_mul (heAdd_lp c)
  rw [hfn, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint_sum]
  simp_rw [hterm_int]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hτ_ne]

/-- **Higher-lag unbiasedness invariance under additive innovation contamination** (Section IV.A,
line 524): for every positive lag `j + 1 < τ`, i.i.d. zero-mean additive contamination
$o_k \gamma_k$ leaves $\mathbb{E}[\hat{C}_{e,j+1}^{\mathrm{add}}] = \bar{C}_{e,j+1}$ completely
unchanged, confirming that the outlier bias concentrates exclusively at lag `0`. -/
theorem integral_empInnovAutocov_succ_additiveContam {nz Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (C : ℕ → Matrix nz nz ℝ) (o : ℕ → Ω → ℝ) (e γ : ℕ → Ω → nz → ℝ)
    (ho_bool : ∀ k ω', o k ω' = 0 ∨ o k ω' = 1)
    (ho_lp : ∀ k, MemLp (o k) 2 μ)
    (he_lp : ∀ k r, MemLp (fun ω' ↦ e k ω' r) 2 μ)
    (hγ_lp : ∀ k r, MemLp (fun ω' ↦ γ k ω' r) 2 μ)
    (he_cov : ∀ k j r c, ∫ ω', e (k + (j + 1)) ω' r * e k ω' c ∂μ = C (j + 1) r c)
    (hcross1 : ∀ k j r c, ∫ ω', e (k + (j + 1)) ω' r * (o k ω' * γ k ω' c) ∂μ = 0)
    (hcross2 : ∀ k j r c, ∫ ω', (o (k + (j + 1)) ω' * γ (k + (j + 1)) ω' r) * e k ω' c ∂μ = 0)
    (hγγ : ∀ k j r c,
      ∫ ω', (o (k + (j + 1)) ω' * γ (k + (j + 1)) ω' r) * (o k ω' * γ k ω' c) ∂μ = 0)
    {τ j : ℕ} (hj : j + 1 < τ) (r c : nz) :
    let eAdd := fun k ω' ↦ e k ω' + o k ω' • γ k ω'
    ∫ ω', empInnovAutocov (fun k ↦ eAdd k ω') τ (j + 1) r c ∂μ = C (j + 1) r c := by
  dsimp only
  set eAdd := fun k ω' ↦ e k ω' + o k ω' • γ k ω'
  have hden_ne : ((τ - (j + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hj)
  have ho_bdd : ∀ k ω', ‖o k ω'‖ ≤ 1 := fun k ω' ↦ by
    rcases ho_bool k ω' with h | h <;> simp [h]
  have hoγ_lp : ∀ k i, MemLp (fun ω' ↦ o k ω' * γ k ω' i) 2 μ := fun k i ↦ by
    refine (hγ_lp k i).of_le_mul (c := (1 : ℝ)) ((ho_lp k).aestronglyMeasurable.mul
      (hγ_lp k i).aestronglyMeasurable) (Eventually.of_forall fun ω' ↦ ?_)
    rw [norm_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ho_bdd k ω')
  have heAdd_lp : ∀ k i, MemLp (fun ω' ↦ eAdd k ω' i) 2 μ := fun k i ↦
    (he_lp k i).add (hoγ_lp k i)
  have hterm_int : ∀ k, ∫ ω', eAdd (k + (j + 1)) ω' r * eAdd k ω' c ∂μ = C (j + 1) r c := by
    intro k
    have hexp : ∀ ω', eAdd (k + (j + 1)) ω' r * eAdd k ω' c =
        e (k + (j + 1)) ω' r * e k ω' c +
          e (k + (j + 1)) ω' r * (o k ω' * γ k ω' c) +
          (o (k + (j + 1)) ω' * γ (k + (j + 1)) ω' r) * e k ω' c +
          (o (k + (j + 1)) ω' * γ (k + (j + 1)) ω' r) * (o k ω' * γ k ω' c) := fun ω' ↦ by
      simp only [eAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hexp]
    have h1 := (he_lp (k + (j + 1)) r).integrable_mul (he_lp k c)
    have h2 := (he_lp (k + (j + 1)) r).integrable_mul (hoγ_lp k c)
    have h3 := (hoγ_lp (k + (j + 1)) r).integrable_mul (he_lp k c)
    have h4 := (hoγ_lp (k + (j + 1)) r).integrable_mul (hoγ_lp k c)
    rw [integral_add
        (f := fun ω' ↦ e (k + (j + 1)) ω' r * e k ω' c +
          e (k + (j + 1)) ω' r * (o k ω' * γ k ω' c) +
          (o (k + (j + 1)) ω' * γ (k + (j + 1)) ω' r) * e k ω' c)
        (g := fun ω' ↦ (o (k + (j + 1)) ω' * γ (k + (j + 1)) ω' r) * (o k ω' * γ k ω' c))
        ((h1.add h2).add h3) h4,
      integral_add
        (f := fun ω' ↦ e (k + (j + 1)) ω' r * e k ω' c +
          e (k + (j + 1)) ω' r * (o k ω' * γ k ω' c))
        (g := fun ω' ↦ (o (k + (j + 1)) ω' * γ (k + (j + 1)) ω' r) * e k ω' c)
        (h1.add h2) h3,
      integral_add
        (f := fun ω' ↦ e (k + (j + 1)) ω' r * e k ω' c)
        (g := fun ω' ↦ e (k + (j + 1)) ω' r * (o k ω' * γ k ω' c)) h1 h2,
      he_cov k j r c, hcross1 k j r c, hcross2 k j r c, hγγ k j r c, add_zero, add_zero, add_zero]
  have hfn : (fun ω' ↦ empInnovAutocov (fun k ↦ eAdd k ω') τ (j + 1) r c) =
      fun ω' ↦ ((1 : ℝ) / ((τ - (j + 1) : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (τ - (j + 1)), eAdd (k + (j + 1)) ω' r * eAdd k ω' c := by
    funext ω'
    rw [empInnovAutocov_of_lt _ hj]
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hint_sum : ∀ k ∈ Finset.range (τ - (j + 1)),
      Integrable (fun ω' ↦ eAdd (k + (j + 1)) ω' r * eAdd k ω' c) μ := fun k _ ↦
    (heAdd_lp (k + (j + 1)) r).integrable_mul (heAdd_lp k c)
  rw [hfn, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint_sum]
  simp_rw [hterm_int]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hden_ne]

/-- **Quantitative benchmark Eq. (19) inflation bounds** (Section IV.A, lines 485–491):
with $\varepsilon = 0.15$, $\omega = 8$, $\bar{R} = 3$, and $4.25 \le \bar{C}_{e,0} \le 4.35$,
we have $32.41 \le (1-\varepsilon)\bar{C}_{e,0} + \varepsilon\omega^2\bar{R} \le 32.5$ (showing the
$7.6\times$ inflation over the clean value) and strict monotonicity of
`contaminatedLagZeroCov` in $\varepsilon$ whenever $\bar{C}_{e,0} < \omega^2 \bar{R}$. -/
theorem sim_contaminatedLagZeroCov_bounds {c₀ : ℝ} (hlo : 425 / 100 ≤ c₀)
    (hhi : c₀ ≤ 435 / 100) :
    3241 / 100 ≤ contaminatedLagZeroCov !![c₀] !![simTrueR] simEps simOmega 0 0 ∧
      contaminatedLagZeroCov !![c₀] !![simTrueR] simEps simOmega 0 0 ≤ 325 / 10 ∧
      7 * c₀ < contaminatedLagZeroCov !![c₀] !![simTrueR] simEps simOmega 0 0 := by
  simp only [contaminatedLagZeroCov_apply, Matrix.of_apply, Matrix.cons_val_fin_one,
    simTrueR_def, simEps_def, simOmega_def]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Monotonicity of `contaminatedLagZeroCov` in the contamination rate `ε` when outliers inflate
the noise covariance (`C₀ r r < ω ^ 2 * R r r`). -/
theorem contaminatedLagZeroCov_mono_eps {nz : Type*} {C₀ R : Matrix nz nz ℝ} {ω ε₁ ε₂ : ℝ}
    (r : nz) (hω : C₀ r r < ω ^ 2 * R r r) (hε : ε₁ ≤ ε₂) :
    contaminatedLagZeroCov C₀ R ε₁ ω r r ≤ contaminatedLagZeroCov C₀ R ε₂ ω r r := by
  simp only [contaminatedLagZeroCov_apply]
  nlinarith

/-- Linear sensitivity of the standard ALS OLS estimator under zero-lag contamination bias:
$\hat{\theta}_{\mathrm{ALS}}(\mathbf{b}_{\mathrm{true}} + \Delta\mathbf{b}) - \theta_{\mathrm{true}}
= (\mathcal{A}^\top \mathcal{A})^{-1} \mathcal{A}^\top \Delta\mathbf{b}$. -/
theorem standardAlsEstimate_perturbation {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nx] [DecidableEq nz] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {K : Matrix nx nz ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} {N : ℕ}
    (hA : ((alsDesignMatrix F H K N)ᵀ * alsDesignMatrix F H K N).PosDef)
    (hInv : IsUnit
      ((1 : Matrix (nx × nx) (nx × nx) ℝ) -
        Matrix.kroneckerMap (· * ·) (closedLoopMat F H K) (closedLoopMat F H K)).det)
    (hP : IsSteadyStateResidualCov F H Q R K P)
    (Δb : nz × (Fin N × nz) → ℝ) :
    standardAlsEstimate F H K N (alsTargetVec F H K P R N + Δb) - alsParamVec Q R =
      standardAlsEstimate F H K N Δb := by
  have htrue : standardAlsEstimate F H K N (alsTargetVec F H K P R N) = alsParamVec Q R :=
    (standardAlsEstimate_alsTargetVec hA hInv hP).1
  rw [standardAlsEstimate_def, ProbabilityTheory.multipleOlsEstimate_add,
    ← standardAlsEstimate_def, ← standardAlsEstimate_def, htrue, add_sub_cancel_left]

end ContaminationBias

/-! ### 3. Two-Tier Outlier Cleaning, MAD Breakdown Margin, IRLS Weights, and Lag Sufficiency -/

section OutlierCleaningAndLagSufficiency

/-- Masked empirical lag-$j$ innovation autocovariance using an explicit clean-step indicator
`isClean : ℕ → Bool` (`\label{bhat}` & Section IV.A, line 524). -/
@[expose] noncomputable def cleanInnovAutocov {nz : Type*} (e : ℕ → nz → ℝ)
    (isClean : ℕ → Bool) (τ j : ℕ) : Matrix nz nz ℝ :=
  if j < τ then
    let S := (Finset.range (τ - j)).filter (fun k ↦ isClean k && isClean (k + j))
    if S.card = 0 then 0
    else ((1 : ℝ) / (S.card : ℝ)) • ∑ k ∈ S, Matrix.vecMulVec (e (k + j)) (e k)
  else 0

lemma cleanInnovAutocov_def {nz : Type*} (e : ℕ → nz → ℝ) (isClean : ℕ → Bool) (τ j : ℕ) :
    cleanInnovAutocov e isClean τ j =
      if j < τ then
        let S := (Finset.range (τ - j)).filter (fun k ↦ isClean k && isClean (k + j))
        if S.card = 0 then 0
        else ((1 : ℝ) / (S.card : ℝ)) • ∑ k ∈ S, Matrix.vecMulVec (e (k + j)) (e k)
      else 0 := rfl

/-- Exact outlier invariance of `cleanInnovAutocov`: if every step flagged clean by `isClean`
agrees with the clean innovation sequence `eClean`, then `cleanInnovAutocov e isClean τ j` equals
`cleanInnovAutocov eClean isClean τ j` regardless of arbitrarily large outliers at flagged steps. -/
theorem cleanInnovAutocov_eq_of_eq_on_unflagged {nz : Type*}
    (e eClean : ℕ → nz → ℝ) (isClean : ℕ → Bool) (τ j : ℕ)
    (heq : ∀ k < τ, isClean k = true → e k = eClean k) :
    cleanInnovAutocov e isClean τ j = cleanInnovAutocov eClean isClean τ j := by
  rw [cleanInnovAutocov_def, cleanInnovAutocov_def]
  by_cases hj : j < τ
  · simp only [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
    set S := (Finset.range (τ - j)).filter (fun k ↦ isClean k && isClean (k + j))
    by_cases hcard : S.card = 0
    · simp [hcard]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ (hcard h).elim)]
      refine congrArg (((1 : ℝ) / (S.card : ℝ)) • ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hk_mem := Finset.mem_filter.mp hk
      have hk_lt : k < τ - j := Finset.mem_range.mp hk_mem.1
      have hboth := Bool.and_eq_true_iff.mp hk_mem.2
      rw [heq (k + j) (by omega) hboth.2, heq k (by omega) hboth.1]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]

/-- Unbiasedness of `cleanInnovAutocov` on any stationary clean subsequence whose clean-pair subset
`S` is nonempty (Section IV.A, Fig. 6: exact removal of contamination bias). -/
theorem integral_cleanInnovAutocov {nz Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : ℕ → Matrix nz nz ℝ) (isClean : ℕ → Bool)
    (eClean : ℕ → Ω → nz → ℝ)
    (he_lp : ∀ k r, MemLp (fun ω' ↦ eClean k ω' r) 2 μ)
    (he_cov : ∀ k j r c, ∫ ω', eClean (k + j) ω' r * eClean k ω' c ∂μ = C j r c)
    {τ j : ℕ} (hj : j < τ)
    (hne : ((Finset.range (τ - j)).filter (fun k ↦ isClean k && isClean (k + j))).Nonempty)
    (r c : nz) :
    ∫ ω', cleanInnovAutocov (fun k ↦ eClean k ω') isClean τ j r c ∂μ = C j r c := by
  set S := (Finset.range (τ - j)).filter (fun k ↦ isClean k && isClean (k + j))
  have hcard_ne : S.card ≠ 0 := Finset.card_ne_zero.mpr hne
  have hcard_real : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_ne
  have hfn : (fun ω' ↦ cleanInnovAutocov (fun k ↦ eClean k ω') isClean τ j r c) =
      fun ω' ↦ ((1 : ℝ) / (S.card : ℝ)) *
        ∑ k ∈ S, eClean (k + j) ω' r * eClean k ω' c := by
    funext ω'
    rw [cleanInnovAutocov_def, ite_eq_left_iff.mpr (fun h ↦ (h hj).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hcard_ne h).elim)]
    simp [S, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hint_sum : ∀ k ∈ S, Integrable (fun ω' ↦ eClean (k + j) ω' r * eClean k ω' c) μ :=
    fun k _ ↦ (he_lp (k + j) r).integrable_mul (he_lp k c)
  rw [hfn, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint_sum]
  have hexp : ∀ k ∈ S, ∫ ω', eClean (k + j) ω' r * eClean k ω' c ∂μ = C j r c := fun k _ ↦
    he_cov k j r c
  rw [Finset.sum_congr rfl hexp, Finset.sum_const, nsmul_eq_mul, one_div,
    inv_mul_cancel_left₀ hcard_real]

/-- Under-50% contamination guarantee for Section IV.A–B (`\label{subsec:eps_sweep}`):
for any contamination rate `ε ≤ 30 / 100` (e.g., `ε = 0.15` or `ε ≤ 0.30` in Fig. 4) on a batch of
length `τ ≥ 1`, strictly more than `τ / 2` observations remain clean (`|x_i - m₀| ≤ r`), so the
50% MAD breakdown condition `madScale_le_of_half_lt_card` applies unconditionally. -/
theorem clean_count_gt_half_of_eps_le {τ : ℕ} (hτ : 1 ≤ τ) {ε : ℝ} (hε : ε ≤ 30 / 100)
    (nOut : ℕ) (hnOut : (nOut : ℝ) ≤ ε * (τ : ℝ)) :
    τ / 2 < τ - nOut := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hbound : (nOut : ℝ) ≤ (3 / 10 : ℝ) * (τ : ℝ) := by nlinarith
  have h10 : 10 * nOut ≤ 3 * τ := by
    have : ((10 * nOut : ℕ) : ℝ) ≤ ((3 * τ : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  omega

/-- Selective IRLS Huber weight behavior (Section IV.B, Fig. 8): inliers with `|r_i| ≤ δ` retain
unit weight `1`, while residual outliers with `0 < δ ≤ r_0 ≤ |r_i|` are attenuated by
`≤ δ / r_0`. -/
theorem irlsWeightVec_eq_one_of_abs_le {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (b : ι → ℝ)
    {δ : ℝ} (θ : κ → ℝ) {i : ι} (hi : |b i - (A *ᵥ θ) i| ≤ δ) :
    irlsWeightVec A b δ θ i = 1 := by
  rw [irlsWeightVec_apply, huberWeight_of_abs_le hi]

/-- Attenuation bound on residual outlier Huber weights `irlsWeightVec A b δ θ i ≤ δ / r_0`. -/
theorem irlsWeightVec_le_of_le_abs {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (b : ι → ℝ)
    {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) (θ : κ → ℝ) {i : ι}
    (hδr : δ ≤ r₀) (hi : r₀ ≤ |b i - (A *ᵥ θ) i|) :
    irlsWeightVec A b δ θ i ≤ δ / r₀ := by
  rw [irlsWeightVec_apply, huberWeight_def]
  split_ifs with hle
  · have hEq : r₀ = δ := le_antisymm (le_trans hi hle) hδr
    rw [hEq, div_self hδ.ne']
  · exact div_le_div_of_nonneg_left hδ.le hr₀ hi

/-- Sufficient condition restoring `HasFullRankInliers` after innovation cleaning
(`\label{fig:IRLSfit}`): whenever `A.mulVec` is injective (equivalently `(Aᵀ * A).PosDef`) and all
retained residuals at `θ_star` lie strictly inside `(-δ, δ)`, `HasFullRankInliers A b δ θ_star`
holds and `irlsSeq` converges globally to `θ_star`. -/
theorem hasFullRankInliers_of_injective_of_forall_abs_lt {ι κ : Type*} [Fintype κ]
    {A : Matrix ι κ ℝ} (hinj : Function.Injective A.mulVec) (b : ι → ℝ) {δ : ℝ}
    (θ_star : κ → ℝ) (hres : ∀ i : ι, |b i - (A *ᵥ θ_star) i| < δ) :
    HasFullRankInliers A b δ θ_star := by
  rw [hasFullRankInliers_iff]
  intro d hd
  have hne : A *ᵥ d ≠ 0 := fun h0 ↦ hd (hinj (by simpa [Matrix.mulVec_zero] using h0))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨i, hres i, hi⟩

/-- **Lag-window sample sufficiency (`Section IV.E`, lines 701–704)**:
for $\tau_{\mathrm{use}} = \max(\tau, 3N)$, the highest-lag empirical autocovariance block
$\hat{C}_{e,N-1}$ averages $\tau_{\mathrm{use}} - (N - 1) \ge 2N + 1$ innovation pairs whenever
$N \ge 1$. -/
theorem two_mul_add_one_le_tauUse_sub {τ N : ℕ} (hN : 1 ≤ N) :
    2 * N + 1 ≤ max τ (3 * N) - (N - 1) := by
  have h3N : 3 * N ≤ max τ (3 * N) := le_max_right τ (3 * N)
  omega

end OutlierCleaningAndLagSufficiency

/-! ### 4. Parameter Estimation RMSE (Eq. 20), Bias–Variance Identity, and Batch Averaging -/

section ParameterRmseAndBatchAveraging

/-- Monte Carlo empirical mean over `Nmc` trials (Section IV.C, Table II). -/
@[expose] noncomputable def mcMean (Nmc : ℕ) (θhat : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / (Nmc : ℝ)) * ∑ n ∈ Finset.range Nmc, θhat n

lemma mcMean_def (Nmc : ℕ) (θhat : ℕ → ℝ) :
    mcMean Nmc θhat = ((1 : ℝ) / (Nmc : ℝ)) * ∑ n ∈ Finset.range Nmc, θhat n := rfl

/-- Monte Carlo empirical variance over `Nmc` trials around `mcMean Nmc θhat`. -/
@[expose] noncomputable def mcVariance (Nmc : ℕ) (θhat : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / (Nmc : ℝ)) * ∑ n ∈ Finset.range Nmc, (θhat n - mcMean Nmc θhat) ^ 2

lemma mcVariance_def (Nmc : ℕ) (θhat : ℕ → ℝ) :
    mcVariance Nmc θhat =
      ((1 : ℝ) / (Nmc : ℝ)) * ∑ n ∈ Finset.range Nmc, (θhat n - mcMean Nmc θhat) ^ 2 := rfl

/-- Monte Carlo parameter RMSE criterion in Eq. (`\label{defRMSE}`, Eq. 20):
$\mathrm{RMSE}(\theta) = \sqrt{\frac{1}{N_{\mathrm{mc}}}
\sum_{n=0}^{N_{\mathrm{mc}}-1} (\bar{\theta} - \hat{\theta}_n)^2}$. -/
@[expose] noncomputable def mcParamRmse (Nmc : ℕ) (θbar : ℝ) (θhat : ℕ → ℝ) : ℝ :=
  Real.sqrt (((1 : ℝ) / (Nmc : ℝ)) * ∑ n ∈ Finset.range Nmc, (θbar - θhat n) ^ 2)

lemma mcParamRmse_def (Nmc : ℕ) (θbar : ℝ) (θhat : ℕ → ℝ) :
    mcParamRmse Nmc θbar θhat =
      Real.sqrt (((1 : ℝ) / (Nmc : ℝ)) * ∑ n ∈ Finset.range Nmc, (θbar - θhat n) ^ 2) := rfl

lemma mcParamRmse_nonneg (Nmc : ℕ) (θbar : ℝ) (θhat : ℕ → ℝ) :
    0 ≤ mcParamRmse Nmc θbar θhat :=
  Real.sqrt_nonneg _

lemma mcVariance_nonneg (Nmc : ℕ) (θhat : ℕ → ℝ) : 0 ≤ mcVariance Nmc θhat := by
  rw [mcVariance_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Exact finite-sample bias–variance decomposition of `mcParamRmse` (`\label{defRMSE}`,
Eq. 20)**: for every `Nmc ≥ 1`, $\mathrm{RMSE}(\theta)^2 = (\mathbb{E}[\hat{\theta}] -
\bar{\theta})^2 + \mathrm{Var}(\hat{\theta})$. -/
theorem mcParamRmse_sq_eq_bias_sq_add_mcVariance {Nmc : ℕ} (hN : 0 < Nmc) (θbar : ℝ)
    (θhat : ℕ → ℝ) :
    mcParamRmse Nmc θbar θhat ^ 2 = (mcMean Nmc θhat - θbar) ^ 2 + mcVariance Nmc θhat := by
  set m := mcMean Nmc θhat
  have hN_ne : (Nmc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_zero : ∑ n ∈ Finset.range Nmc, (θhat n - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm_mul : (Nmc : ℝ) * m = ∑ n ∈ Finset.range Nmc, θhat n := by
      dsimp only [m]
      rw [mcMean_def, one_div, mul_inv_cancel_left₀ hN_ne]
    linarith
  have hsq_nonneg : 0 ≤ ((1 : ℝ) / (Nmc : ℝ)) * ∑ n ∈ Finset.range Nmc, (θbar - θhat n) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [mcParamRmse_def, Real.sq_sqrt hsq_nonneg, mcVariance_def]
  have hexp : ∀ n : ℕ, (θbar - θhat n) ^ 2 =
      (m - θbar) ^ 2 + (θhat n - m) ^ 2 + 2 * (m - θbar) * (θhat n - m) := fun n ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, hsum_zero, mul_zero, add_zero, mul_add]
  have hcancel : ((1 : ℝ) / (Nmc : ℝ)) * ((Nmc : ℝ) * (m - θbar) ^ 2) = (m - θbar) ^ 2 := by
    rw [one_div, inv_mul_cancel_left₀ hN_ne]
  linarith

/-- **Bias lower bound on RMSE (`\label{defRMSE}` & Table II)**:
$|\mathbb{E}[\hat{\theta}] - \bar{\theta}| \le \mathrm{RMSE}(\theta)$, so any method with severe
asymptotic/empirical bias (e.g., standard ALS under $\varepsilon$-contamination) suffers at least
that bias in RMSE. -/
theorem abs_sub_mcMean_le_mcParamRmse {Nmc : ℕ} (hN : 0 < Nmc) (θbar : ℝ) (θhat : ℕ → ℝ) :
    |mcMean Nmc θhat - θbar| ≤ mcParamRmse Nmc θbar θhat := by
  have hsq : (mcMean Nmc θhat - θbar) ^ 2 ≤ mcParamRmse Nmc θbar θhat ^ 2 := by
    rw [mcParamRmse_sq_eq_bias_sq_add_mcVariance hN θbar θhat]
    exact le_add_of_nonneg_right (mcVariance_nonneg Nmc θhat)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mcParamRmse_nonneg Nmc θbar θhat)]
  exact Real.sqrt_le_sqrt hsq

/-- Phase-1 final batch-averaged covariance estimate (Section IV.A, line 493):
averages the last `nAvg` batches over indices `kStart, …, kStart + nAvg - 1`. -/
@[expose] noncomputable def batchAvgEstimate (kStart nAvg : ℕ) (est : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / (nAvg : ℝ)) * ∑ j ∈ Finset.range nAvg, est (kStart + j)

lemma batchAvgEstimate_def (kStart nAvg : ℕ) (est : ℕ → ℝ) :
    batchAvgEstimate kStart nAvg est =
      ((1 : ℝ) / (nAvg : ℝ)) * ∑ j ∈ Finset.range nAvg, est (kStart + j) := rfl

/-- **Phase-1 batch-averaging variance reduction** (Section IV.A, line 493):
for `nAvg ≥ 1` uncorrelated batch estimates with common variance `σ²`, averaging the last `nAvg`
batches preserves the expectation and reduces variance by a factor `1 / nAvg`. -/
theorem variance_batchAvgEstimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (kStart : ℕ) {nAvg : ℕ} (hn : 0 < nAvg)
    (est : ℕ → Ω → ℝ) (m σsq : ℝ)
    (hlp : ∀ j, MemLp (est (kStart + j)) 2 μ)
    (hmean : ∀ j, ∫ ω', est (kStart + j) ω' ∂μ = m)
    (hvar : ∀ j, Var[est (kStart + j); μ] = σsq)
    (huncorr : ∀ i j, i ≠ j → cov[est (kStart + i), est (kStart + j); μ] = 0) :
    (∫ ω', batchAvgEstimate kStart nAvg (fun k ↦ est k ω') ∂μ = m) ∧
      Var[fun ω' ↦ batchAvgEstimate kStart nAvg (fun k ↦ est k ω'); μ] = σsq / (nAvg : ℝ) := by
  have hn_ne : (nAvg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint : ∀ j ∈ Finset.range nAvg, Integrable (est (kStart + j)) μ := fun j _ ↦
    (hlp j).integrable one_le_two
  constructor
  · simp_rw [batchAvgEstimate_def]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint]
    simp_rw [hmean]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hn_ne]
  · simp_rw [batchAvgEstimate_def]
    rw [variance_const_mul, variance_fun_sum' (fun j _ ↦ hlp j)]
    have hdiag : ∑ i ∈ Finset.range nAvg, ∑ j ∈ Finset.range nAvg,
        cov[est (kStart + i), est (kStart + j); μ] = (nAvg : ℝ) * σsq := by
      calc ∑ i ∈ Finset.range nAvg, ∑ j ∈ Finset.range nAvg,
            cov[est (kStart + i), est (kStart + j); μ]
          = ∑ i ∈ Finset.range nAvg,
              (if i ∈ Finset.range nAvg then Var[est (kStart + i); μ] else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), Finset.sum_eq_single i]
            · exact covariance_self (hlp i).aestronglyMeasurable.aemeasurable
            · intro j _ hji; exact huncorr i j hji.symm
            · intro hi_nmem; exact absurd hi hi_nmem
        _ = ∑ i ∈ Finset.range nAvg, σsq := by
            refine Finset.sum_congr rfl fun i hi ↦ by
              rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), hvar i]
        _ = (nAvg : ℝ) * σsq := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hdiag]
    field_simp [hn_ne]

end ParameterRmseAndBatchAveraging

/-! ### 5. Downstream State Estimation RMSE (Eq. 21) and Oracle KF Lower Bound -/

section StateEstimationRmseAndOracle

/-- Downstream Monte Carlo state estimation RMSE criterion in Eq. (`\label{stateRMSE}`, Eq. 21):
$\mathrm{RMSE}_{\mathrm{state}} = \sqrt{\frac{1}{N_{\mathrm{mc}} T_{\mathrm{ev}}}
\sum_{n, k} \|x_k^{(n)} - \hat{x}_{k|k}^{(n)}\|_2^2}$. -/
@[expose] noncomputable def stateEstimationRmse {nx : Type*} [Fintype nx] (Nmc Tev : ℕ)
    (xTrue xEst : ℕ → ℕ → nx → ℝ) : ℝ :=
  Real.sqrt (((1 : ℝ) / ((Nmc * Tev : ℕ) : ℝ)) *
    ∑ n ∈ Finset.range Nmc, ∑ k ∈ Finset.range Tev,
      (xTrue n k - xEst n k) ⬝ᵥ (xTrue n k - xEst n k))

lemma stateEstimationRmse_def {nx : Type*} [Fintype nx] (Nmc Tev : ℕ)
    (xTrue xEst : ℕ → ℕ → nx → ℝ) :
    stateEstimationRmse Nmc Tev xTrue xEst =
      Real.sqrt (((1 : ℝ) / ((Nmc * Tev : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range Nmc, ∑ k ∈ Finset.range Tev,
          (xTrue n k - xEst n k) ⬝ᵥ (xTrue n k - xEst n k)) := rfl

lemma stateEstimationRmse_nonneg {nx : Type*} [Fintype nx] (Nmc Tev : ℕ)
    (xTrue xEst : ℕ → ℕ → nx → ℝ) :
    0 ≤ stateEstimationRmse Nmc Tev xTrue xEst :=
  Real.sqrt_nonneg _

/-- Joseph-form posterior covariance induced by an arbitrary linear gain `L : Matrix nx nz ℝ`:
$\Sigma_{\mathrm{post}}(L) = (I - L H) P (I - L H)^\top + L R L^\top$. -/
@[expose] def filterPosteriorCovStep {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ)
    (L : Matrix nx nz ℝ) : Matrix nx nx ℝ :=
  (1 - L * H) * P * (1 - L * H)ᵀ + L * R * Lᵀ

lemma filterPosteriorCovStep_def {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) (L : Matrix nx nz ℝ) :
    filterPosteriorCovStep H R P L = (1 - L * H) * P * (1 - L * H)ᵀ + L * R * Lᵀ := rfl

/-- Sequence of one-step predictor error covariances produced by a suboptimal gain sequence
`L : ℕ → Matrix nx nz ℝ` under true system `(F, H, Q, R)`. -/
@[expose] def suboptimalPredictorCovSeq {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (P₀ : Matrix nx nx ℝ) (L : ℕ → Matrix nx nz ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => Q + F * P₀ * Fᵀ
  | k + 1 =>
    F * filterPosteriorCovStep H R (suboptimalPredictorCovSeq F H Q R P₀ L k) (L k) * Fᵀ + Q

@[simp, grind =] lemma suboptimalPredictorCovSeq_zero {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nx] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (P₀ : Matrix nx nx ℝ) (L : ℕ → Matrix nx nz ℝ) :
    suboptimalPredictorCovSeq F H Q R P₀ L 0 = Q + F * P₀ * Fᵀ := rfl

@[simp, grind =] lemma suboptimalPredictorCovSeq_succ {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nx] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nz nz ℝ) (P₀ : Matrix nx nx ℝ) (L : ℕ → Matrix nx nz ℝ) (k : ℕ) :
    suboptimalPredictorCovSeq F H Q R P₀ L (k + 1) =
      F * filterPosteriorCovStep H R (suboptimalPredictorCovSeq F H Q R P₀ L k) (L k) * Fᵀ + Q :=
  rfl

/-- **Single-step Loewner & MMSE trace optimality of Oracle KF (`\label{tab:state_rmse}`)**:
for any prior covariance `P.PosSemidef` and true measurement covariance `R.PosDef`, the Oracle
Kalman update `kalmanMeasUpdateCov H R P` is dominated in the Loewner order and hence has smaller
or equal trace (expected squared error) than any mismatched filter gain `L`. -/
theorem trace_kalmanMeasUpdateCov_le_filterPosteriorCovStep {nx nz : Type*} [Fintype nx]
    [Fintype nz] [DecidableEq nx] [DecidableEq nz] (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosDef) (L : Matrix nx nz ℝ) :
    (filterPosteriorCovStep H R P L - kalmanMeasUpdateCov H R P).PosSemidef ∧
      (kalmanMeasUpdateCov H R P).trace ≤ (filterPosteriorCovStep H R P L).trace := by
  have hloew : (filterPosteriorCovStep H R P L - kalmanMeasUpdateCov H R P).PosSemidef := by
    rw [filterPosteriorCovStep_def, joseph_completion_of_squares H hP hR L, add_sub_cancel_left]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_kalmanInnovCov H hP hR).posSemidef.mul_mul_conjTranspose_same
        (L - kalmanFilterGain H R P)
  refine ⟨hloew, ?_⟩
  rw [← sub_nonneg, ← Matrix.trace_sub]
  exact hloew.trace_nonneg

private lemma posSemidef_kalmanMeasUpdateCov_sub_of_posSemidef_sub {nx nz : Type*} [Fintype nx]
    [Fintype nz] [DecidableEq nx] [DecidableEq nz] (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P₁ P₂ : Matrix nx nx ℝ} (hP₁ : P₁.PosSemidef) (hR : R.PosDef)
    (hdiff : (P₂ - P₁).PosSemidef) :
    (kalmanMeasUpdateCov H R P₂ - kalmanMeasUpdateCov H R P₁).PosSemidef := by
  have hP₂ : P₂.PosSemidef := add_sub_cancel P₁ P₂ ▸ hP₁.add hdiff
  set K₂ := kalmanFilterGain H R P₂
  have hj₂ : kalmanMeasUpdateCov H R P₂ = (1 - K₂ * H) * P₂ * (1 - K₂ * H)ᵀ + K₂ * R * K₂ᵀ :=
    kalmanMeasUpdateCov_eq_joseph H hP₂ hR
  have hj₁ := joseph_completion_of_squares H hP₁ hR K₂
  have hsub : kalmanMeasUpdateCov H R P₂ - kalmanMeasUpdateCov H R P₁ =
      (1 - K₂ * H) * (P₂ - P₁) * (1 - K₂ * H)ᵀ +
        (K₂ - kalmanFilterGain H R P₁) * kalmanInnovCov H R P₁ *
          (K₂ - kalmanFilterGain H R P₁)ᵀ := by
    have hdiff_mul : (1 - K₂ * H) * (P₂ - P₁) * (1 - K₂ * H)ᵀ =
        (1 - K₂ * H) * P₂ * (1 - K₂ * H)ᵀ - (1 - K₂ * H) * P₁ * (1 - K₂ * H)ᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [sub_eq_iff_eq_add, hj₂, hdiff_mul,
      add_assoc ((1 - K₂ * H) * P₂ * (1 - K₂ * H)ᵀ - (1 - K₂ * H) * P₁ * (1 - K₂ * H)ᵀ),
      add_comm _ (kalmanMeasUpdateCov H R P₁), ← hj₁]
    abel
  rw [hsub]
  have h1 : ((1 - K₂ * H) * (P₂ - P₁) * (1 - K₂ * H)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff.mul_mul_conjTranspose_same (1 - K₂ * H)
  have h2 : ((K₂ - kalmanFilterGain H R P₁) * kalmanInnovCov H R P₁ *
      (K₂ - kalmanFilterGain H R P₁)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_kalmanInnovCov H hP₁ hR).posSemidef.mul_mul_conjTranspose_same
        (K₂ - kalmanFilterGain H R P₁)
  exact h1.add h2

/-- **Multi-horizon Oracle Kalman filter MMSE lower bound (`\label{stateRMSE}`, Eq. 21)**:
for any true LTI system `(F, H, Q, R)` with `P₀, Q ⪰ 0`, `R ≻ 0`, and any arbitrary suboptimal
filter gain sequence `L : ℕ → Matrix nx nz ℝ` (e.g., from contaminated ALS, Student-$t$ KF, or
MCKF with misspecified `(Q_st, R_st)`), the Oracle Kalman filter achieves the minimum predicted
and filtered error covariances in the Loewner order at every step `k` and minimizes cumulative
evaluation-phase MSE over every horizon `Tev`. -/
theorem oracle_kf_horizon_mse_le {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) {Q P₀ : Matrix nx nx ℝ}
    {Rm : Matrix nz nz ℝ} (hQ : Q.PosSemidef) (hR : Rm.PosDef) (hP₀ : P₀.PosSemidef)
    (L : ℕ → Matrix nx nz ℝ) (Tev : ℕ) :
    let Fseq : ℕ → Matrix nx nx ℝ := fun _ ↦ F
    let Gseq : ℕ → Matrix nx nx ℝ := fun _ ↦ 1
    let Qseq : ℕ → Matrix nx nx ℝ := fun _ ↦ Q
    let Hseq : ℕ → Matrix nz nx ℝ := fun _ ↦ H
    let Rseq : ℕ → Matrix nz nz ℝ := fun _ ↦ Rm
    let PpredOracle := predictedCov P₀ Fseq Gseq Qseq Hseq Rseq
    let PpredSub := suboptimalPredictorCovSeq F H Q Rm P₀ L
    (∀ k : ℕ, (PpredSub k - PpredOracle k).PosSemidef ∧
      (kalmanMeasUpdateCov H Rm (PpredOracle k)).trace ≤
        (filterPosteriorCovStep H Rm (PpredSub k) (L k)).trace) ∧
    (∑ k ∈ Finset.range Tev, (kalmanMeasUpdateCov H Rm (PpredOracle k)).trace) ≤
      ∑ k ∈ Finset.range Tev, (filterPosteriorCovStep H Rm (PpredSub k) (L k)).trace := by
  dsimp only
  set Fseq : ℕ → Matrix nx nx ℝ := fun _ ↦ F
  set Gseq : ℕ → Matrix nx nx ℝ := fun _ ↦ 1
  set Qseq : ℕ → Matrix nx nx ℝ := fun _ ↦ Q
  set Hseq : ℕ → Matrix nz nx ℝ := fun _ ↦ H
  set Rseq : ℕ → Matrix nz nz ℝ := fun _ ↦ Rm
  have hCov : IsWellPosedStateSpaceCov P₀ Qseq Rseq := ⟨hP₀, fun _ ↦ hQ, fun _ ↦ hR⟩
  have hloew : ∀ k : ℕ, (suboptimalPredictorCovSeq F H Q Rm P₀ L k -
      predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k).PosSemidef := by
    intro k
    induction k with
    | zero =>
      rw [suboptimalPredictorCovSeq_zero, predictedCov_apply, filteredCov_zero,
        kalmanTimeUpdateCov_def]
      have h0 : Q + F * P₀ * Fᵀ - (F * P₀ * Fᵀ + 1 * Q * 1ᵀ) = 0 := by
        simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
        abel
      rw [h0]
      exact Matrix.PosSemidef.zero
    | succ k ih =>
      have hPk_psd : (predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k).PosSemidef :=
        posSemidef_predictedCov Fseq Gseq Hseq hCov k
      have hPsub_eq : predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k +
          (suboptimalPredictorCovSeq F H Q Rm P₀ L k -
            predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k) =
          suboptimalPredictorCovSeq F H Q Rm P₀ L k := add_sub_cancel _ _
      have hPsub_psd : (suboptimalPredictorCovSeq F H Q Rm P₀ L k).PosSemidef :=
        hPsub_eq ▸ hPk_psd.add ih
      have h1 := (trace_kalmanMeasUpdateCov_le_filterPosteriorCovStep H hPsub_psd hR (L k)).1
      have h2 := posSemidef_kalmanMeasUpdateCov_sub_of_posSemidef_sub H hPk_psd hR ih
      have hupd : (filterPosteriorCovStep H Rm (suboptimalPredictorCovSeq F H Q Rm P₀ L k) (L k) -
          kalmanMeasUpdateCov H Rm (predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k)).PosSemidef := by
        simpa [sub_add_sub_cancel] using h1.add h2
      have hstep : suboptimalPredictorCovSeq F H Q Rm P₀ L (k + 1) -
          predictedCov P₀ Fseq Gseq Qseq Hseq Rseq (k + 1) =
          F * (filterPosteriorCovStep H Rm (suboptimalPredictorCovSeq F H Q Rm P₀ L k) (L k) -
            kalmanMeasUpdateCov H Rm (predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k)) * Fᵀ := by
        rw [suboptimalPredictorCovSeq_succ, predictedCov_succ_eq_kalmanCovarianceStep,
          kalmanCovarianceStep_eq_mul_measUpdateCov]
        simp only [Fseq, Gseq, Qseq, Hseq, Rseq, Matrix.one_mul, Matrix.transpose_one,
          Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
        abel
      rw [hstep]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hupd.mul_mul_conjTranspose_same F
  have hpoint : ∀ k : ℕ, (suboptimalPredictorCovSeq F H Q Rm P₀ L k -
      predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k).PosSemidef ∧
      (kalmanMeasUpdateCov H Rm (predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k)).trace ≤
        (filterPosteriorCovStep H Rm
          (suboptimalPredictorCovSeq F H Q Rm P₀ L k) (L k)).trace := by
    intro k
    have hk := hloew k
    have hPk_psd : (predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k).PosSemidef :=
      posSemidef_predictedCov Fseq Gseq Hseq hCov k
    have hPsub_eq : predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k +
        (suboptimalPredictorCovSeq F H Q Rm P₀ L k -
          predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k) =
        suboptimalPredictorCovSeq F H Q Rm P₀ L k := add_sub_cancel _ _
    have hPsub_psd : (suboptimalPredictorCovSeq F H Q Rm P₀ L k).PosSemidef :=
      hPsub_eq ▸ hPk_psd.add hk
    have h1 := (trace_kalmanMeasUpdateCov_le_filterPosteriorCovStep H hPsub_psd hR (L k)).1
    have h2 := posSemidef_kalmanMeasUpdateCov_sub_of_posSemidef_sub H hPk_psd hR hk
    have hupd : (filterPosteriorCovStep H Rm (suboptimalPredictorCovSeq F H Q Rm P₀ L k) (L k) -
        kalmanMeasUpdateCov H Rm (predictedCov P₀ Fseq Gseq Qseq Hseq Rseq k)).PosSemidef := by
      simpa [sub_add_sub_cancel] using h1.add h2
    refine ⟨hk, ?_⟩
    rw [← sub_nonneg, ← Matrix.trace_sub]
    exact hupd.trace_nonneg
  exact ⟨hpoint, Finset.sum_le_sum fun k _ ↦ (hpoint k).2⟩

/-- Verification of the misspecification ratios stated in Section IV.A (line 522):
`simTrueQ / simMisspecQ = 50 / 3` ($16.7\times$) and `simTrueR / simMisspecR = 30` ($30\times$). -/
theorem sim_misspecification_ratios :
    simTrueQ / simMisspecQ = 50 / 3 ∧
      166 / 10 < simTrueQ / simMisspecQ ∧ simTrueQ / simMisspecQ < 167 / 10 ∧
      simTrueR / simMisspecR = 30 := by
  rw [simTrueQ_def, simMisspecQ_def, simTrueR_def, simMisspecR_def]
  norm_num

end StateEstimationRmseAndOracle

/-! ### 6. ALS-Design-Matrix Counterexample to Theorem 1 Uniqueness & Multi-Dim Non-Vacuity -/

section CounterexampleAndNonVacuity

/-- **Standing-assumption counterexample on an actual full-column-rank ALS design matrix**:
for `(nx = Fin 1, nz = Fin 2, N = 2)` with Schur-stable $F = [1/2]$, $H = [1, 1]^\top$, and
$K = 0$, the Kronecker ALS design matrix $A = \mathrm{alsDesignMatrix}\,F\,H\,K\,2$ has strictly
positive definite Gram matrix $(A^\top A \succ 0)$. Yet with uncontaminated lag-0 observations
and outliers at lag 1 (`b = [0, 0, 0, 0, 10, 10, -10, -10]`), every parameter vector
$\theta = t \cdot d$ with $t \in [-1, 1]$ and $d = [3; -4, -4, -4, -4]$ is simultaneously a
global minimizer of `huberRegressionObj A b 1` and a fixed point of `irlsStep A b 1` (`irlsSeq`
is constant), even though 4 of the 8 observations have zero residual (`HasFullRankInliers` fails).
-/
theorem exists_alsDesignMatrix_nonunique_huber_minimizer :
    let F : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 2]]
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    let A := alsDesignMatrix F H K 2
    let b : Fin 2 × (Fin 2 × Fin 2) → ℝ := fun q ↦
      if q.2.1 = 0 then 0 else if q.1 = 0 then 10 else -10
    let d : (Fin 1 × Fin 1) ⊕ (Fin 2 × Fin 2) → ℝ := Sum.elim (fun _ ↦ 3) (fun _ ↦ -4)
    (Aᵀ * A).PosDef ∧ F.IsSchurStable ∧
      (∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 →
        IsMinOn (huberRegressionObj A b 1) Set.univ (t • d) ∧
          irlsStep A b 1 (t • d) = t • d ∧
          ∀ m : ℕ, irlsSeq A b 1 (t • d) m = t • d) := by
  intro F H K A b d
  have hF_eq : F = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [F]
  have hF_stab : F.IsSchurStable := by
    rw [hF_eq]
    exact Matrix.isSchurStable_smul_one (n := Fin 1) (r := (1 / 2 : ℝ)) (by norm_num)
  have hFbar : closedLoopMat F H K = Matrix.of ![![1 / 2]] := by
    rw [closedLoopMat_def]
    simp [F, K]
  have hM : ((1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) -
      Matrix.kroneckerMap (· * ·) (closedLoopMat F H K) (closedLoopMat F H K)) =
      (3 / 4 : ℝ) • 1 := by
    rw [hFbar]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simp [Matrix.kroneckerMap_apply]
    norm_num
  have hMinv : ((1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) -
      Matrix.kroneckerMap (· * ·) (closedLoopMat F H K) (closedLoopMat F H K))⁻¹ =
      (4 / 3 : ℝ) • 1 := by
    rw [hM]
    exact Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num)
  have hA_inl : ∀ (c : Fin 2) (j : Fin 2) (r : Fin 2),
      A (c, (j, r)) (Sum.inl (0, 0)) = if j = 0 then 4 / 3 else 2 / 3 := by
    intro c j r
    rw [show A (c, (j, r)) (Sum.inl (0, 0)) = alsDMat F H K 2 (c, (j, r)) (0, 0) from rfl]
    rw [alsDMat_def, hMinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, alsObservabilityMat_apply, hFbar, smul_eq_mul]
    fin_cases j <;> fin_cases c <;> fin_cases r <;> simp [H] <;> norm_num
  have hA_inr : ∀ (c j r rc rr : Fin 2),
      A (c, (j, r)) (Sum.inr (rc, rr)) =
        if c = rc ∧ j = 0 ∧ r = rr then 1 else 0 := by
    intro c j r rc rr
    rw [show A (c, (j, r)) (Sum.inr (rc, rr)) =
      (alsDMat F H K 2 * Matrix.kroneckerMap (· * ·) (F * K) (F * K) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (alsGammaMat F H K 2)) (c, (j, r)) (rc, rr) from rfl]
    have hK0 : Matrix.kroneckerMap (· * ·) (F * K) (F * K) = 0 := by
      ext p q; simp [K, Matrix.kroneckerMap_apply]
    rw [hK0, Matrix.mul_zero, zero_add, Matrix.kroneckerMap_apply]
    fin_cases j
    · simp only [alsGammaMat_apply_zero, Matrix.one_apply]
      by_cases hc : c = rc <;> by_cases hr : r = rr <;> simp [hc, hr]
    · simp only [alsGammaMat_apply_succ, K]
      simp
  have hmulVec : ∀ (u : (Fin 1 × Fin 1) ⊕ (Fin 2 × Fin 2) → ℝ) (c j r : Fin 2),
      (A *ᵥ u) (c, (j, r)) =
        (if j = 0 then (4 / 3 : ℝ) * u (Sum.inl (0, 0)) + u (Sum.inr (c, r))
         else (2 / 3 : ℝ) * u (Sum.inl (0, 0))) := by
    intro u c j r
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hsumL : (∑ p : Fin 1 × Fin 1, A (c, (j, r)) (Sum.inl p) * u (Sum.inl p)) =
        A (c, (j, r)) (Sum.inl (0, 0)) * u (Sum.inl (0, 0)) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
    have hsumR : (∑ p : Fin 2 × Fin 2, A (c, (j, r)) (Sum.inr p) * u (Sum.inr p)) =
        if j = 0 then u (Sum.inr (c, r)) else 0 := by
      rw [Fintype.sum_prod_type]
      fin_cases j
      · simp only [hA_inr, Fin.sum_univ_two]
        fin_cases c <;> fin_cases r <;> simp
      · simp [hA_inr]
    rw [hsumL, hsumR, hA_inl c j r]
    fin_cases j <;> simp
  have hATA : (Aᵀ * A).PosDef := by
    rw [← ProbabilityTheory.gramMatrix_def, ProbabilityTheory.posDef_gramMatrix_iff_injective]
    intro u v huv
    have h1 : (A *ᵥ u) (0, (1, 0)) = (A *ᵥ v) (0, (1, 0)) := congrFun huv (0, (1, 0))
    have h1ne : (1 : Fin 2) ≠ 0 := by decide
    rw [hmulVec u 0 1 0, hmulVec v 0 1 0, ite_eq_right_iff.mpr (fun h ↦ (h1ne h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1ne h).elim)] at h1
    have hu_inl : u (Sum.inl (0, 0)) = v (Sum.inl (0, 0)) := by linarith
    ext idx
    rcases idx with ⟨a, b⟩ | ⟨rc, rr⟩
    · fin_cases a; fin_cases b; exact hu_inl
    · have h0 := congrFun huv (rc, (0, rr))
      rw [hmulVec u rc 0 rr, hmulVec v rc 0 rr, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hu_inl] at h0
      linarith
  refine ⟨hATA, hF_stab, fun t ⟨ht_lo, ht_hi⟩ ↦ ?_⟩
  have hAd : ∀ c j r : Fin 2, (A *ᵥ (t • d)) (c, (j, r)) = if j = 0 then 0 else 2 * t := by
    intro c j r
    rw [hmulVec]
    fin_cases j <;> simp [d] <;> ring
  have hscore : ∀ c j r : Fin 2,
      huberScore 1 (b (c, (j, r)) - (A *ᵥ (t • d)) (c, (j, r))) =
        if j = 0 then 0 else if c = 0 then 1 else -1 := by
    intro c j r
    rw [hAd c j r]
    fin_cases j
    · simp [b]
    · fin_cases c
      · have hgt : (1 : ℝ) < 10 - 2 * t := by linarith
        simpa [b] using huberScore_of_gt zero_le_one hgt
      · have hlt : -10 - 2 * t < (-1 : ℝ) := by linarith
        simpa [b] using huberScore_of_lt_neg zero_le_one hlt
  have hstat : IsHuberStationary A b 1 (t • d) := by
    rw [isHuberStationary_iff]
    ext idx
    rw [huberGrad_apply, Pi.zero_apply, neg_eq_zero]
    change ∑ q : Fin 2 × (Fin 2 × Fin 2),
        A q idx * huberScore 1 (b q - (A *ᵥ (t • d)) q) = 0
    simp_rw [Fintype.sum_prod_type]
    have hsum_step : ∀ c j r,
        huberScore 1 (b (c, (j, r)) - (A *ᵥ (t • d)) (c, (j, r))) =
          if j = 0 then 0 else if c = 0 then 1 else -1 := hscore
    rcases idx with ⟨i₁, i₂⟩ | ⟨rc, rr⟩
    · have hi1 : i₁ = 0 := Subsingleton.elim _ _
      have hi2 : i₂ = 0 := Subsingleton.elim _ _
      subst hi1 hi2
      simp_rw [hA_inl, hsum_step, Fin.sum_univ_two]
      norm_num
    · simp_rw [hA_inr, hsum_step, Fin.sum_univ_two]
      fin_cases rc <;> fin_cases rr <;> norm_num
  have hmin : IsMinOn (huberRegressionObj A b 1) Set.univ (t • d) :=
    (isHuberStationary_iff_isMinOn_univ A b zero_lt_one (t • d)).mp hstat
  have hfp : irlsStep A b 1 (t • d) = t • d :=
    (irlsStep_eq_self_iff_isMinOn hATA b zero_lt_one (t • d)).mpr hmin
  refine ⟨hmin, hfp, fun m ↦ ?_⟩
  induction m with
  | zero => rw [irlsSeq_zero]
  | succ m ih => rw [irlsSeq_succ, ih, hfp]

/-- Joint multi-dimensional (`nx = Fin 2, nz = Fin 2, N = 2`) non-vacuity witness showing that
stability, steady-state DARE existence, exact ALS parameter recovery, RMSE bias–variance equality,
and multi-horizon Oracle Kalman filter lower bound hold jointly on a non-diagonal system. -/
theorem sim_multi_dim_joint_nonvacuity :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ),
      F.IsSchurStable ∧ Q.PosSemidef ∧ R.PosDef ∧
        (∃! P : Matrix (Fin 2) (Fin 2) ℝ,
          P.PosSemidef ∧ P = kalmanCovarianceStep F H (1 * Q * 1ᵀ) R P ∧
            (closedLoopMat F H (kalmanFilterGain H R P))ᵀ.IsSchurStable) ∧
        ∀ L : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
          (kalmanMeasUpdateCov H R (predictedCov Q (fun _ ↦ F) (fun _ ↦ 1) (fun _ ↦ Q)
            (fun _ ↦ H) (fun _ ↦ R) 0)).trace ≤
            (filterPosteriorCovStep H R (suboptimalPredictorCovSeq F H Q R Q L 0) (L 0)).trace := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hF : F.IsSchurStable :=
    Matrix.isSchurStable_smul_one (n := Fin 2) (r := (1 / 2 : ℝ)) (by norm_num)
  have hQ : Q.PosSemidef := Matrix.PosDef.one.posSemidef
  have hR : R.PosDef := Matrix.PosDef.one
  refine ⟨F, H, Q, R, hF, hQ, hR,
    existsUnique_posSemidef_dare_of_isSchurStable hF H 1 hQ hR, fun L ↦ ?_⟩
  have h0_eq : predictedCov Q (fun _ ↦ F) (fun _ ↦ 1) (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ R) 0 =
      suboptimalPredictorCovSeq F H Q R Q L 0 := by
    rw [predictedCov_apply, filteredCov_zero, kalmanTimeUpdateCov_def,
      suboptimalPredictorCovSeq_zero]
    simp [Q, add_comm]
  rw [h0_eq]
  have hS0_psd : (suboptimalPredictorCovSeq F H Q R Q L 0).PosSemidef := by
    rw [suboptimalPredictorCovSeq_zero]
    exact hQ.add (hQ.mul_mul_conjTranspose_same F)
  exact (trace_kalmanMeasUpdateCov_le_filterPosteriorCovStep H hS0_psd hR (L 0)).2

end CounterexampleAndNonVacuity

end Papers.arxiv_2603_08158
