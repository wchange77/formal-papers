module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05675.KalmanFilter

/-!
# Low-Rank Discrete-Time Kalman Filter Recursion, Complexity, and Error Propagation

This module formalizes the projected low-rank discrete-time Kalman filter recursion, the
Sherman–Morrison–Woodbury gain inversion identity, the per-step arithmetic operation count
comparison, and the exact second-order estimation-error covariance propagation from Section 3.1 of
Daiki Tsuzuki and Kentaro Ohki, *Low-rank approximated Kalman filter using Oja's principal
component flow for discrete-time linear systems* (`arXiv:2407.05675v1`), proved in Lean with
standard axioms.

## Main declarations

- **Projected / reduced system matrices**:
  `reducedObsMat`, `reducedStateMat`, `reducedNoiseMat`, together with their definitional,
  entrywise, and noise-covariance projection identities (`reducedNoiseMat_mul_transpose`).
- **Low-rank Kalman filter recursion**:
  `lowRankKalmanGain`, `lowRankRiccatiStep`, `lowRankPredCov`, `lowRankFiltCov`,
  `lowRankGainSeq`, `lowRankApproxCov`, `lowRankPredState`, `lowRankFiltState`, positive
  semidefiniteness and symmetry preservation (`posSemidef_lowRankPredCov`,
  `isSymm_lowRankPredCov`, `posSemidef_lowRankFiltCov`, `posSemidef_lowRankApproxCov`), and
  reduction to `kalmanPredCov` for a time-invariant basis (`lowRankPredCov_const_eq_kalmanPredCov`).
- **Sherman–Morrison–Woodbury identity**:
  `woodbury_inv_eq` and `woodbury_posDef_of_posDef`.
- **Per-step arithmetic complexity comparison**:
  `kfFlops`, `ifFlops`, `lkfFlops`, the exact polynomial difference `lkfFlops_sub_kfFlops`,
  the leading-order rank criterion `leading_lkfFlops_lt_leading_kfFlops`, and asymptotic dominance
  `eventually_lkfFlops_lt_kfFlops`.
- **Second-order error and error-covariance propagation**:
  `lowRankPredError`, `lowRankErrorCovStep`, `lowRankErrorCov`, exact zero-mean and covariance
  identities (`vecMean_sub_lowRankPredState_eq_zero`,
  `vecCov_sub_lowRankPredState_eq_lowRankErrorCov`,
  `integral_dotProduct_sub_lowRankPredState_eq_trace`), and the $1 \times 1$ counterexample
  `exists_errata_eq_Vs_plus_1_counterexample` to the paper's omitted leading $A_d$ on the
  measurement-noise term in the error-covariance recursion.

## Source correspondence

Corresponds to `SICE24.tex`, Section 3.1 (lines 178–269):
- Projected matrices $C_{U_k}$, $A_{U_k}$, $G_{U_k}$ (lines 199, 211):
  `reducedObsMat`, `reducedStateMat`, `reducedNoiseMat`.
- Steps 1–5, Equations `(eq:LKFini)`–`(eq:Rs+1)` (lines 188–212):
  `lowRankKalmanGain`, `lowRankRiccatiStep`, `lowRankPredCov`, `lowRankFiltCov`,
  `lowRankGainSeq`, `lowRankApproxCov`, `lowRankPredState`, `lowRankFiltState`.
- Sherman–Morrison–Woodbury gain inversion (lines 215–221):
  `woodbury_inv_eq`, `woodbury_posDef_of_posDef`.
- Table 1 (`table:per_step_cal`, lines 228–244) and complexity difference (line 232):
  `kfFlops`, `ifFlops`, `lkfFlops`, `lkfFlops_sub_kfFlops`,
  `leading_lkfFlops_lt_leading_kfFlops`, `eventually_lkfFlops_lt_kfFlops`.
- Error and error-covariance propagation (lines 253–265, Equation `(eq:Vs+1)`):
  `lowRankPredError`, `lowRankErrorCovStep`, `lowRankErrorCov`,
  `vecMean_sub_lowRankPredState_eq_zero`, `vecCov_sub_lowRankPredState_eq_lowRankErrorCov`,
  `exists_errata_eq_Vs_plus_1_counterexample`.

## Formalization Notes

In `SICE24.tex` (lines 257, 263–264, Equation `(eq:Vs+1)`),
substituting the measurement update $\tilde{x}_{k|k} = \tilde{x}_{k|k-1} + U_k \tilde{F}_k
(y[k] - C \tilde{x}_{k|k-1})$ into $\tilde{x}_{k+1|k} = A_d \tilde{x}_{k|k}$ yields
$\tilde{e}_{k+1} = A_d(I_n - U_k \tilde{F}_k C)\tilde{e}_k + G_d w_d[k] - A_d U_k \tilde{F}_k H
v_d[k]$ and $\tilde{V}_{k+1|k} = A_d(I_n - U_k \tilde{F}_k C)\tilde{V}_{k|k-1}(A_d(I_n - U_k
\tilde{F}_k C))^\top + G_d G_d^\top + A_d U_k \tilde{F}_k M \tilde{F}_k^\top U_k^\top A_d^\top$;
the paper omits the leading $A_d$ on the measurement-noise term. See
`exists_errata_eq_Vs_plus_1_counterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2407_05675

open Filter MeasureTheory
open scoped Matrix Topology

/-! ### 1. Projected / Reduced System Matrices -/

section ReducedMatrices

section ObsMat
variable {n p r : Type*} [Fintype n]

/-- Projected observation matrix $C_U = C U \in M_{p \times r}(\mathbb{R})$. -/
def reducedObsMat (C : Matrix p n ℝ) (U : Matrix n r ℝ) : Matrix p r ℝ := C * U

/-- Definitional unfolding of `reducedObsMat`. -/
theorem reducedObsMat_def (C : Matrix p n ℝ) (U : Matrix n r ℝ) :
    reducedObsMat C U = C * U := rfl

/-- Entrywise evaluation of `reducedObsMat C U`. -/
@[simp, grind =]
theorem reducedObsMat_apply (C : Matrix p n ℝ) (U : Matrix n r ℝ) (i : p) (j : r) :
    reducedObsMat C U i j = (C * U) i j := rfl

end ObsMat

section StateMat
variable {n r : Type*} [Fintype n]

/-- Projected state transition matrix $A_U = U^\top A_d U \in M_r(\mathbb{R})$. -/
def reducedStateMat (Ad : Matrix n n ℝ) (U : Matrix n r ℝ) : Matrix r r ℝ := Uᵀ * Ad * U

/-- Definitional unfolding of `reducedStateMat`. -/
theorem reducedStateMat_def (Ad : Matrix n n ℝ) (U : Matrix n r ℝ) :
    reducedStateMat Ad U = Uᵀ * Ad * U := rfl

/-- Entrywise evaluation of `reducedStateMat Ad U`. -/
@[simp, grind =]
theorem reducedStateMat_apply (Ad : Matrix n n ℝ) (U : Matrix n r ℝ) (i j : r) :
    reducedStateMat Ad U i j = (Uᵀ * Ad * U) i j := rfl

end StateMat

section NoiseMat
variable {n m r : Type*} [Fintype n]

/-- Projected process-noise matrix $G_U = U^\top G_d \in M_{r \times m}(\mathbb{R})$. -/
def reducedNoiseMat (Gd : Matrix n m ℝ) (U : Matrix n r ℝ) : Matrix r m ℝ := Uᵀ * Gd

/-- Definitional unfolding of `reducedNoiseMat`. -/
theorem reducedNoiseMat_def (Gd : Matrix n m ℝ) (U : Matrix n r ℝ) :
    reducedNoiseMat Gd U = Uᵀ * Gd := rfl

/-- Entrywise evaluation of `reducedNoiseMat Gd U`. -/
@[simp, grind =]
theorem reducedNoiseMat_apply (Gd : Matrix n m ℝ) (U : Matrix n r ℝ) (i : r) (j : m) :
    reducedNoiseMat Gd U i j = (Uᵀ * Gd) i j := rfl

/-- Projected process-noise covariance identity $G_U G_U^\top = U^\top (G_d G_d^\top) U$. -/
theorem reducedNoiseMat_mul_transpose [Fintype m] (Gd : Matrix n m ℝ) (U : Matrix n r ℝ) :
    reducedNoiseMat Gd U * (reducedNoiseMat Gd U)ᵀ = Uᵀ * (Gd * Gdᵀ) * U := by
  rw [reducedNoiseMat_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of $G_U G_U^\top$. -/
theorem posSemidef_reducedNoiseMat_mul_transpose [Fintype m] [Finite r] (Gd : Matrix n m ℝ)
    (U : Matrix n r ℝ) :
    (reducedNoiseMat Gd U * (reducedNoiseMat Gd U)ᵀ).PosSemidef := by
  let _ := Fintype.ofFinite r
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (reducedNoiseMat Gd U)

/-- Symmetry of $G_U G_U^\top$. -/
theorem isSymm_reducedNoiseMat_mul_transpose [Fintype m] [Finite r] (Gd : Matrix n m ℝ)
    (U : Matrix n r ℝ) :
    (reducedNoiseMat Gd U * (reducedNoiseMat Gd U)ᵀ).IsSymm :=
  (posSemidef_reducedNoiseMat_mul_transpose Gd U).isHermitian.isSymm

end NoiseMat

end ReducedMatrices

/-! ### 2. Low-Rank Kalman Filter Recursion -/

section LowRankFilterRecursion

section GainDef
variable {n p r : Type*} [Fintype n] [Fintype p] [DecidableEq p] [Fintype r]

/-- Single-step low-rank Kalman gain
$\tilde{F}(C, M, U, R) = R C_U^\top (C_U R C_U^\top + M)^{-1} \in M_{r \times p}(\mathbb{R})$. -/
noncomputable def lowRankKalmanGain (C : Matrix p n ℝ) (M : Matrix p p ℝ) (U : Matrix n r ℝ)
    (R : Matrix r r ℝ) : Matrix r p ℝ :=
  kalmanGain (reducedObsMat C U) M R

/-- Definitional unfolding of `lowRankKalmanGain`. -/
theorem lowRankKalmanGain_def (C : Matrix p n ℝ) (M : Matrix p p ℝ) (U : Matrix n r ℝ)
    (R : Matrix r r ℝ) :
    lowRankKalmanGain C M U R = kalmanGain (reducedObsMat C U) M R := rfl

/-- Expanded matrix formula for `lowRankKalmanGain`. -/
theorem lowRankKalmanGain_eq_mul_inv (C : Matrix p n ℝ) (M : Matrix p p ℝ) (U : Matrix n r ℝ)
    (R : Matrix r r ℝ) :
    lowRankKalmanGain C M U R =
      R * (reducedObsMat C U)ᵀ * (reducedObsMat C U * R * (reducedObsMat C U)ᵀ + M)⁻¹ := by
  rw [lowRankKalmanGain_def, kalmanGain_def]

/-- Entrywise evaluation of `lowRankKalmanGain`. -/
@[simp, grind =]
theorem lowRankKalmanGain_apply (C : Matrix p n ℝ) (M : Matrix p p ℝ) (U : Matrix n r ℝ)
    (R : Matrix r r ℝ) (i : r) (j : p) :
    lowRankKalmanGain C M U R i j =
      (R * (reducedObsMat C U)ᵀ * (reducedObsMat C U * R * (reducedObsMat C U)ᵀ + M)⁻¹) i j := rfl

end GainDef

section SequentialDefs
variable {n p m r : Type*} [Fintype n] [Fintype p] [DecidableEq p]
  [Fintype m] [Fintype r] [DecidableEq r]

/-- Single-step low-rank Riccati operator
$\tilde{R}_{k+1|k} = A_{U_k} (I_r - \tilde{F}_k C_{U_k}) \tilde{R}_{k|k-1} A_{U_k}^\top
  + G_{U_k} G_{U_k}^\top$. -/
noncomputable def lowRankRiccatiStep (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : Matrix n r ℝ) (R : Matrix r r ℝ) : Matrix r r ℝ :=
  kalmanRiccatiStep (reducedStateMat Ad U) (reducedObsMat C U)
    (reducedNoiseMat Gd U * (reducedNoiseMat Gd U)ᵀ) M R

/-- Definitional unfolding of `lowRankRiccatiStep`. -/
theorem lowRankRiccatiStep_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : Matrix n r ℝ) (R : Matrix r r ℝ) :
    lowRankRiccatiStep Ad Gd C M U R =
      kalmanRiccatiStep (reducedStateMat Ad U) (reducedObsMat C U)
        (reducedNoiseMat Gd U * (reducedNoiseMat Gd U)ᵀ) M R := rfl

/-- Expanded matrix formula for `lowRankRiccatiStep`. -/
theorem lowRankRiccatiStep_eq_mul (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : Matrix n r ℝ) (R : Matrix r r ℝ) :
    lowRankRiccatiStep Ad Gd C M U R =
      reducedStateMat Ad U * (1 - lowRankKalmanGain C M U R * reducedObsMat C U) * R *
        (reducedStateMat Ad U)ᵀ + reducedNoiseMat Gd U * (reducedNoiseMat Gd U)ᵀ := by
  rw [lowRankRiccatiStep_def, kalmanRiccatiStep_def, lowRankKalmanGain_def]

/-- Entrywise evaluation of `lowRankRiccatiStep`. -/
@[simp, grind =]
theorem lowRankRiccatiStep_apply (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : Matrix n r ℝ) (R : Matrix r r ℝ) (i j : r) :
    lowRankRiccatiStep Ad Gd C M U R i j =
      (reducedStateMat Ad U * ((1 : Matrix r r ℝ) - lowRankKalmanGain C M U R * reducedObsMat C U) *
        R * (reducedStateMat Ad U)ᵀ + reducedNoiseMat Gd U * (reducedNoiseMat Gd U)ᵀ) i j := rfl

/-- Positive-semidefiniteness preservation of `lowRankRiccatiStep` when $R \succeq 0$ and
$M \succ 0$. -/
theorem posSemidef_lowRankRiccatiStep (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : Matrix n r ℝ) {R : Matrix r r ℝ}
    (hR : R.PosSemidef) (hM : M.PosDef) :
    (lowRankRiccatiStep Ad Gd C M U R).PosSemidef := by
  rw [lowRankRiccatiStep_def]
  exact posSemidef_kalmanRiccatiStep (reducedStateMat Ad U) (reducedObsMat C U) hR
    (posSemidef_reducedNoiseMat_mul_transpose Gd U) hM

/-- Symmetry preservation of `lowRankRiccatiStep` when $M$ and $R$ are symmetric. -/
theorem isSymm_lowRankRiccatiStep (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : Matrix n r ℝ) {R : Matrix r r ℝ}
    (hM : M.IsSymm) (hR : R.IsSymm) :
    (lowRankRiccatiStep Ad Gd C M U R).IsSymm := by
  rw [lowRankRiccatiStep_def]
  exact isSymm_kalmanRiccatiStep (reducedStateMat Ad U) (reducedObsMat C U)
    (isSymm_reducedNoiseMat_mul_transpose Gd U) hM hR

/-- Reduced predicted error-covariance sequence $\tilde{R}_{k|k-1}$ initialized at $R_0$. -/
noncomputable def lowRankPredCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) : ℕ → Matrix r r ℝ
  | 0 => R₀
  | k + 1 => lowRankRiccatiStep Ad Gd C M (U k) (lowRankPredCov Ad Gd C M U R₀ k)

/-- Structural recursion characterization of `lowRankPredCov`. -/
theorem lowRankPredCov_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) :
    lowRankPredCov Ad Gd C M U R₀ =
      Nat.rec R₀ fun k Rk ↦ lowRankRiccatiStep Ad Gd C M (U k) Rk := by
  funext k; induction k with | zero => rfl | succ k ih => exact congr_arg _ ih

/-- Initial condition $\tilde{R}_{0|-1} = R_0$ of `lowRankPredCov`. -/
@[simp, grind =]
theorem lowRankPredCov_zero (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) :
    lowRankPredCov Ad Gd C M U R₀ 0 = R₀ := rfl

/-- One-step recursion $\tilde{R}_{k+1|k} = \mathrm{lowRankRiccatiStep}\,A_d\,G_d\,C\,M\,U_k\,
\tilde{R}_{k|k-1}$. -/
@[simp, grind =]
theorem lowRankPredCov_succ (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) :
    lowRankPredCov Ad Gd C M U R₀ (k + 1) =
      lowRankRiccatiStep Ad Gd C M (U k) (lowRankPredCov Ad Gd C M U R₀ k) := rfl

/-- Low-rank Kalman gain sequence
$\tilde{F}_k = \tilde{R}_{k|k-1} C_{U_k}^\top (C_{U_k} \tilde{R}_{k|k-1} C_{U_k}^\top + M)^{-1}$. -/
noncomputable def lowRankGainSeq (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) : Matrix r p ℝ :=
  lowRankKalmanGain C M (U k) (lowRankPredCov Ad Gd C M U R₀ k)

/-- Definitional unfolding of `lowRankGainSeq`. -/
theorem lowRankGainSeq_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) :
    lowRankGainSeq Ad Gd C M U R₀ k =
      lowRankKalmanGain C M (U k) (lowRankPredCov Ad Gd C M U R₀ k) := rfl

/-- Entrywise evaluation of `lowRankGainSeq`. -/
@[simp, grind =]
theorem lowRankGainSeq_apply (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) (i : r) (j : p) :
    lowRankGainSeq Ad Gd C M U R₀ k i j =
      lowRankKalmanGain C M (U k) (lowRankPredCov Ad Gd C M U R₀ k) i j := rfl

/-- Reduced filtered covariance sequence
$\tilde{R}_{k|k} = (I_r - \tilde{F}_k C_{U_k}) \tilde{R}_{k|k-1}$. -/
noncomputable def lowRankFiltCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) : Matrix r r ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov (reducedObsMat C (U k)) M
    (lowRankPredCov Ad Gd C M U R₀ k)

/-- Definitional unfolding of `lowRankFiltCov`. -/
theorem lowRankFiltCov_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) :
    lowRankFiltCov Ad Gd C M U R₀ k =
      ProbabilityTheory.kalmanMeasUpdateCov (reducedObsMat C (U k)) M
        (lowRankPredCov Ad Gd C M U R₀ k) := rfl

/-- Time-update decomposition $\tilde{R}_{k+1|k} = A_{U_k} \tilde{R}_{k|k} A_{U_k}^\top +
G_{U_k} G_{U_k}^\top$. -/
theorem lowRankPredCov_succ_eq_mul_lowRankFiltCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) :
    lowRankPredCov Ad Gd C M U R₀ (k + 1) =
      reducedStateMat Ad (U k) * lowRankFiltCov Ad Gd C M U R₀ k *
        (reducedStateMat Ad (U k))ᵀ + reducedNoiseMat Gd (U k) * (reducedNoiseMat Gd (U k))ᵀ := by
  rw [lowRankPredCov_succ, lowRankRiccatiStep_def, kalmanRiccatiStep_eq_mul_kalmanMeasUpdateCov,
    lowRankFiltCov_def]

/-- Low-rank covariance approximation $\tilde{P}_{k|k-1} = U_k \tilde{R}_{k|k-1} U_k^\top$. -/
noncomputable def lowRankApproxCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) : Matrix n n ℝ :=
  U k * lowRankPredCov Ad Gd C M U R₀ k * (U k)ᵀ

/-- Definitional unfolding of `lowRankApproxCov`. -/
theorem lowRankApproxCov_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) :
    lowRankApproxCov Ad Gd C M U R₀ k =
      U k * lowRankPredCov Ad Gd C M U R₀ k * (U k)ᵀ := rfl

/-- Entrywise evaluation of `lowRankApproxCov`. -/
@[simp, grind =]
theorem lowRankApproxCov_apply (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) (i j : n) :
    lowRankApproxCov Ad Gd C M U R₀ k i j =
      (U k * lowRankPredCov Ad Gd C M U R₀ k * (U k)ᵀ) i j := rfl

/-- Positive semidefiniteness of $\tilde{R}_{k|k-1}$ when $R_0 \succeq 0$ and $M \succ 0$. -/
theorem posSemidef_lowRankPredCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : ℕ → Matrix n r ℝ) {R₀ : Matrix r r ℝ}
    (hR₀ : R₀.PosSemidef) (hM : M.PosDef) (k : ℕ) :
    (lowRankPredCov Ad Gd C M U R₀ k).PosSemidef := by
  induction k with
  | zero => exact hR₀
  | succ k ih => exact posSemidef_lowRankRiccatiStep Ad Gd C (U k) ih hM

/-- Symmetry of $\tilde{R}_{k|k-1}$ when $R_0$ and $M$ are symmetric. -/
theorem isSymm_lowRankPredCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : ℕ → Matrix n r ℝ) {R₀ : Matrix r r ℝ}
    (hR₀ : R₀.IsSymm) (hM : M.IsSymm) (k : ℕ) :
    (lowRankPredCov Ad Gd C M U R₀ k).IsSymm := by
  induction k with
  | zero => exact hR₀
  | succ k ih => exact isSymm_lowRankRiccatiStep Ad Gd C (U k) hM ih

/-- Positive semidefiniteness of $\tilde{R}_{k|k}$ when $R_0 \succeq 0$ and $M \succ 0$. -/
theorem posSemidef_lowRankFiltCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : ℕ → Matrix n r ℝ) {R₀ : Matrix r r ℝ}
    (hR₀ : R₀.PosSemidef) (hM : M.PosDef) (k : ℕ) :
    (lowRankFiltCov Ad Gd C M U R₀ k).PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanMeasUpdateCov (reducedObsMat C (U k))
    (posSemidef_lowRankPredCov Ad Gd C U hR₀ hM k) hM

/-- Positive semidefiniteness of $\tilde{P}_{k|k-1} = U_k \tilde{R}_{k|k-1} U_k^\top$ when
$R_0 \succeq 0$ and $M \succ 0$. -/
theorem posSemidef_lowRankApproxCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : ℕ → Matrix n r ℝ) {R₀ : Matrix r r ℝ}
    (hR₀ : R₀.PosSemidef) (hM : M.PosDef) (k : ℕ) :
    (lowRankApproxCov Ad Gd C M U R₀ k).PosSemidef := by
  rw [lowRankApproxCov_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_lowRankPredCov Ad Gd C U hR₀ hM k).mul_mul_conjTranspose_same (U k)

/-- Symmetry of $\tilde{P}_{k|k-1} = U_k \tilde{R}_{k|k-1} U_k^\top$ when $R_0$ and $M$ are
symmetric. -/
theorem isSymm_lowRankApproxCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : ℕ → Matrix n r ℝ) {R₀ : Matrix r r ℝ}
    (hR₀ : R₀.IsSymm) (hM : M.IsSymm) (k : ℕ) :
    (lowRankApproxCov Ad Gd C M U R₀ k).IsSymm := by
  rw [lowRankApproxCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_lowRankPredCov Ad Gd C U hR₀ hM k).eq,
    Matrix.mul_assoc]

/-- Time-invariant basis specialization: when $U_k = \bar{U}$ is constant, `lowRankPredCov`
coincides with `kalmanPredCov` for the reduced system $(A_{\bar{U}}, C_{\bar{U}},
G_{\bar{U}} G_{\bar{U}}^\top, M)$. -/
theorem lowRankPredCov_const_eq_kalmanPredCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (Ubar : Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) :
    lowRankPredCov Ad Gd C M (fun _ ↦ Ubar) R₀ k =
      kalmanPredCov (reducedStateMat Ad Ubar) (reducedObsMat C Ubar)
        (reducedNoiseMat Gd Ubar * (reducedNoiseMat Gd Ubar)ᵀ) M R₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lowRankPredCov_succ, lowRankRiccatiStep_def, ih, kalmanPredCov_succ]

/-- Time-invariant basis specialization for `lowRankGainSeq`. -/
theorem lowRankGainSeq_const_eq_kalmanGainSeq (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (M : Matrix p p ℝ) (Ubar : Matrix n r ℝ) (R₀ : Matrix r r ℝ) (k : ℕ) :
    lowRankGainSeq Ad Gd C M (fun _ ↦ Ubar) R₀ k =
      kalmanGainSeq (reducedStateMat Ad Ubar) (reducedObsMat C Ubar)
        (reducedNoiseMat Gd Ubar * (reducedNoiseMat Gd Ubar)ᵀ) M R₀ k := by
  rw [lowRankGainSeq_def, lowRankKalmanGain_def, lowRankPredCov_const_eq_kalmanPredCov,
    kalmanGainSeq_def]

/-- Low-rank predicted state-estimate sequence $\tilde{x}_{k|k-1}$ initialized at
$\tilde{x}_{0|-1} = \bar{x}_0$. -/
noncomputable def lowRankPredState (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (y : ℕ → p → ℝ) : ℕ → n → ℝ
  | 0 => xBar₀
  | k + 1 =>
      let xPred := lowRankPredState Ad Gd C M U R₀ xBar₀ y k
      Ad *ᵥ (xPred + U k *ᵥ (lowRankGainSeq Ad Gd C M U R₀ k *ᵥ (y k - C *ᵥ xPred)))

/-- Structural recursion characterization of `lowRankPredState`. -/
theorem lowRankPredState_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (y : ℕ → p → ℝ) :
    lowRankPredState Ad Gd C M U R₀ xBar₀ y = Nat.rec xBar₀ fun k xPred ↦
      Ad *ᵥ (xPred + U k *ᵥ (lowRankGainSeq Ad Gd C M U R₀ k *ᵥ (y k - C *ᵥ xPred))) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [lowRankPredState, ih]

/-- Low-rank filtered state-estimate sequence
$\tilde{x}_{k|k} = \tilde{x}_{k|k-1} + U_k \tilde{F}_k (y[k] - C \tilde{x}_{k|k-1})$. -/
noncomputable def lowRankFiltState (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (y : ℕ → p → ℝ) (k : ℕ) : n → ℝ :=
  let xPred := lowRankPredState Ad Gd C M U R₀ xBar₀ y k
  xPred + U k *ᵥ (lowRankGainSeq Ad Gd C M U R₀ k *ᵥ (y k - C *ᵥ xPred))

/-- Definitional unfolding of `lowRankFiltState`. -/
theorem lowRankFiltState_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (y : ℕ → p → ℝ) (k : ℕ) :
    lowRankFiltState Ad Gd C M U R₀ xBar₀ y k =
      lowRankPredState Ad Gd C M U R₀ xBar₀ y k +
        U k *ᵥ (lowRankGainSeq Ad Gd C M U R₀ k *ᵥ
          (y k - C *ᵥ lowRankPredState Ad Gd C M U R₀ xBar₀ y k)) := rfl

/-- Initial condition $\tilde{x}_{0|-1} = \bar{x}_0$ of `lowRankPredState`. -/
@[simp, grind =]
theorem lowRankPredState_zero (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (y : ℕ → p → ℝ) :
    lowRankPredState Ad Gd C M U R₀ xBar₀ y 0 = xBar₀ := rfl

/-- Measurement-update equation
$\tilde{x}_{k|k} = \tilde{x}_{k|k-1} + U_k \tilde{F}_k (y[k] - C \tilde{x}_{k|k-1})$. -/
@[simp, grind =]
theorem lowRankFiltState_apply (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (y : ℕ → p → ℝ) (k : ℕ) :
    lowRankFiltState Ad Gd C M U R₀ xBar₀ y k =
      lowRankPredState Ad Gd C M U R₀ xBar₀ y k +
        U k *ᵥ (lowRankGainSeq Ad Gd C M U R₀ k *ᵥ
          (y k - C *ᵥ lowRankPredState Ad Gd C M U R₀ xBar₀ y k)) := rfl

/-- Time-update equation $\tilde{x}_{k+1|k} = A_d \tilde{x}_{k|k}$. -/
@[simp, grind =]
theorem lowRankPredState_succ (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (y : ℕ → p → ℝ) (k : ℕ) :
    lowRankPredState Ad Gd C M U R₀ xBar₀ y (k + 1) =
      Ad *ᵥ lowRankFiltState Ad Gd C M U R₀ xBar₀ y k := rfl

end SequentialDefs

end LowRankFilterRecursion

/-! ### 3. Sherman–Morrison–Woodbury Matrix Inversion Identity -/

section WoodburyIdentity

section GeneralInvertible
variable {p r : Type*} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]

/-- **Sherman–Morrison–Woodbury identity**: for invertible $M \in M_p(\mathbb{R})$, invertible
$R \in M_r(\mathbb{R})$, and invertible $R^{-1} + C_U^\top M^{-1} C_U \in M_r(\mathbb{R})$,
$(C_U R C_U^\top + M)^{-1} = M^{-1} - M^{-1} C_U (R^{-1} + C_U^\top M^{-1} C_U)^{-1}
C_U^\top M^{-1}$. -/
theorem woodbury_inv_eq (Cu : Matrix p r ℝ) {M : Matrix p p ℝ} {R : Matrix r r ℝ}
    (hM : IsUnit M) (hR : IsUnit R) (hS : IsUnit (R⁻¹ + Cuᵀ * M⁻¹ * Cu)) :
    (Cu * R * Cuᵀ + M)⁻¹ =
      M⁻¹ - M⁻¹ * Cu * (R⁻¹ + Cuᵀ * M⁻¹ * Cu)⁻¹ * Cuᵀ * M⁻¹ := by
  set S : Matrix r r ℝ := R⁻¹ + Cuᵀ * M⁻¹ * Cu
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hCu_eq : Cuᵀ * M⁻¹ * Cu = S - R⁻¹ := by
    simp only [S, add_sub_cancel_left]
  have hinner : (1 - Cuᵀ * M⁻¹ * Cu * S⁻¹) = R⁻¹ * S⁻¹ := by
    rw [hCu_eq, Matrix.sub_mul, hSS, sub_sub_cancel]
  have hright :
      (Cu * R * Cuᵀ + M) * (M⁻¹ - M⁻¹ * Cu * S⁻¹ * Cuᵀ * M⁻¹) = 1 := by
    calc (Cu * R * Cuᵀ + M) * (M⁻¹ - M⁻¹ * Cu * S⁻¹ * Cuᵀ * M⁻¹)
        = (Cu * R * Cuᵀ * M⁻¹ - Cu * R * Cuᵀ * M⁻¹ * Cu * S⁻¹ * Cuᵀ * M⁻¹) +
            (M * M⁻¹ - M * M⁻¹ * Cu * S⁻¹ * Cuᵀ * M⁻¹) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
      _ = Cu * R * (1 - Cuᵀ * M⁻¹ * Cu * S⁻¹) * Cuᵀ * M⁻¹ +
            (1 - Cu * S⁻¹ * Cuᵀ * M⁻¹) := by
          rw [hMM, Matrix.one_mul]
          congr 1
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
      _ = Cu * (R * R⁻¹) * S⁻¹ * Cuᵀ * M⁻¹ + (1 - Cu * S⁻¹ * Cuᵀ * M⁻¹) := by
          rw [hinner]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hRR, Matrix.mul_one]
          abel
  exact Matrix.inv_eq_right_inv hright

end GeneralInvertible

section PosDefGain
variable {n p r : Type*} [Fintype n] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]

/-- When $M \succ 0$ and $R \succ 0$, the reduced precision matrix
$R^{-1} + C_U^\top M^{-1} C_U$ is positive definite (hence invertible), and `lowRankKalmanGain`
rewrites via the Sherman–Morrison–Woodbury formula. -/
theorem woodbury_posDef_of_posDef (C : Matrix p n ℝ) {M : Matrix p p ℝ} (U : Matrix n r ℝ)
    {R : Matrix r r ℝ} (hM : M.PosDef) (hR : R.PosDef) :
    (R⁻¹ + (reducedObsMat C U)ᵀ * M⁻¹ * reducedObsMat C U).PosDef ∧
      lowRankKalmanGain C M U R =
        R * (reducedObsMat C U)ᵀ *
          (M⁻¹ - M⁻¹ * reducedObsMat C U *
            (R⁻¹ + (reducedObsMat C U)ᵀ * M⁻¹ * reducedObsMat C U)⁻¹ *
            (reducedObsMat C U)ᵀ * M⁻¹) := by
  have hS : (R⁻¹ + (reducedObsMat C U)ᵀ * M⁻¹ * reducedObsMat C U).PosDef :=
    ProbabilityTheory.posDef_precision_of_posDef (reducedObsMat C U) hR hM
  refine ⟨hS, ?_⟩
  rw [lowRankKalmanGain_eq_mul_inv,
    woodbury_inv_eq (reducedObsMat C U) hM.isUnit hR.isUnit hS.isUnit]

end PosDefGain

end WoodburyIdentity

/-! ### 4. Per-Step Computational Complexity (Table 1) -/

section ComputationalComplexity

/-- Per-step arithmetic operation count of the standard Kalman filter (Table 1). -/
def kfFlops (n p : ℚ) : ℚ :=
  4 * n ^ 3 + (7 / 2 : ℚ) * n ^ 2 - (3 / 2 : ℚ) * n +
    4 * n ^ 2 * p + n * p + 3 * n * p ^ 2 +
    (1 / 6 : ℚ) * (16 * p ^ 3 - 3 * p ^ 2 - p)

/-- Definitional unfolding of `kfFlops`. -/
theorem kfFlops_def (n p : ℚ) :
    kfFlops n p =
      4 * n ^ 3 + (7 / 2 : ℚ) * n ^ 2 - (3 / 2 : ℚ) * n +
        4 * n ^ 2 * p + n * p + 3 * n * p ^ 2 +
        (1 / 6 : ℚ) * (16 * p ^ 3 - 3 * p ^ 2 - p) := rfl

/-- Per-step arithmetic operation count of the information filter (Table 1). -/
def ifFlops (n p : ℚ) : ℚ :=
  (1 / 6 : ℚ) * (50 * n ^ 3 + 45 * n ^ 2 - 23 * n) + 2 * n ^ 2 * p + n * p

/-- Definitional unfolding of `ifFlops`. -/
theorem ifFlops_def (n p : ℚ) :
    ifFlops n p =
      (1 / 6 : ℚ) * (50 * n ^ 3 + 45 * n ^ 2 - 23 * n) + 2 * n ^ 2 * p + n * p := rfl

/-- Per-step arithmetic operation count of the low-rank Kalman filter with $s$ Euler steps
per sampling interval (Table 1). -/
def lkfFlops (n p r s : ℚ) : ℚ :=
  (4 * r + s * r + 2 * p + 4 - s / 2) * n ^ 2 +
    (3 * r ^ 2 + 4 * s * r ^ 2 - r + 4 * p * r + p - 2 + s / 2) * n +
    (5 * r + 1 / 2) * p ^ 2 + (7 * r ^ 2 - 3 * r - 1 / 2) * p +
    (1 / 6 : ℚ) * (56 * r ^ 3 - 15 * r ^ 2 - 5 * r)

/-- Definitional unfolding of `lkfFlops`. -/
theorem lkfFlops_def (n p r s : ℚ) :
    lkfFlops n p r s =
      (4 * r + s * r + 2 * p + 4 - s / 2) * n ^ 2 +
        (3 * r ^ 2 + 4 * s * r ^ 2 - r + 4 * p * r + p - 2 + s / 2) * n +
        (5 * r + 1 / 2) * p ^ 2 + (7 * r ^ 2 - 3 * r - 1 / 2) * p +
        (1 / 6 : ℚ) * (56 * r ^ 3 - 15 * r ^ 2 - 5 * r) := rfl

/-- Exact polynomial difference $\mathrm{lkfFlops}(n, p, r, s) - \mathrm{kfFlops}(n, p)$
arranged in descending powers of $r$ and $n$. -/
theorem lkfFlops_sub_kfFlops (n p r s : ℚ) :
    lkfFlops n p r s - kfFlops n p =
      (28 / 3 : ℚ) * r ^ 3 + (3 * n + 4 * s * n + 7 * p - 5 / 2) * r ^ 2 +
        (4 * n ^ 2 + s * n ^ 2 - n + 4 * p * n + 5 * p ^ 2 - 3 * p - 5 / 6) * r -
        4 * n ^ 3 - (2 * p - (1 - s) / 2) * n ^ 2 -
        (3 * p ^ 2 + (1 - s) / 2) * n - (8 / 3 : ℚ) * p ^ 3 + p ^ 2 - (1 / 3 : ℚ) * p := by
  rw [lkfFlops_def, kfFlops_def]
  ring

/-- Leading-order complexity comparison: for $n > 0$ and $s \ge 0$, the $O(r n^2)$ term
$(4 + s) r n^2$ of `lkfFlops` is strictly smaller than the $4 n^3$ term of `kfFlops` if and
only if $r < \frac{4n}{4 + s}$. -/
theorem leading_lkfFlops_lt_leading_kfFlops {n r s : ℚ} (hn : 0 < n) (hs : 0 ≤ s) :
    (4 + s) * r * n ^ 2 < 4 * n ^ 3 ↔ r < 4 * n / (4 + s) := by
  have hs4 : 0 < 4 + s := by linarith
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  rw [lt_div_iff₀ hs4]
  constructor
  · intro h
    have hmul : (4 + s) * r * n ^ 2 < 4 * n * n ^ 2 := by
      calc (4 + s) * r * n ^ 2 < 4 * n ^ 3 := h
        _ = 4 * n * n ^ 2 := by ring
    nlinarith
  · intro h
    have h' : (4 + s) * r < 4 * n := by linarith
    have hmul : (4 + s) * r * n ^ 2 < 4 * n * n ^ 2 := mul_lt_mul_of_pos_right h' hn2
    linarith [show 4 * n * n ^ 2 = 4 * n ^ 3 by ring]

/-- Asymptotic computational superiority: for fixed output dimension $p$, rank bound $r_{\max}$,
and Euler step count $s$, for all sufficiently large state dimensions $n$, every rank
$0 \le r \le r_{\max}$ satisfies `lkfFlops n p r s < kfFlops n p`. -/
theorem eventually_lkfFlops_lt_kfFlops (p rMax s : ℚ) :
    ∀ᶠ n : ℚ in atTop, ∀ r : ℚ, 0 ≤ r → r ≤ rMax → lkfFlops n p r s < kfFlops n p := by
  let c2 : ℚ := |4 + s| * max rMax 0 + |2 * p - (1 - s) / 2|
  let c1 : ℚ := |(3 + 4 * s) * (max rMax 0) ^ 2| + |4 * p - 1| * max rMax 0 +
    |3 * p ^ 2 + (1 - s) / 2|
  let c0 : ℚ := (28 / 3 : ℚ) * (max rMax 0) ^ 3 + |7 * p - 5 / 2| * (max rMax 0) ^ 2 +
    |5 * p ^ 2 - 3 * p - 5 / 6| * max rMax 0 + |(8 / 3 : ℚ) * p ^ 3 - p ^ 2 + (1 / 3 : ℚ) * p|
  filter_upwards [eventually_ge_atTop (max 1 (c2 + c1 + c0 + 1))] with n hn r hr0 hrr
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnc : c2 + c1 + c0 + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : 0 < n := by linarith
  have hrM : r ≤ max rMax 0 := le_trans hrr (le_max_left _ _)
  have hM0 : 0 ≤ max rMax 0 := le_max_right _ _
  have hr2 : r ^ 2 ≤ (max rMax 0) ^ 2 := by nlinarith
  have hr3 : r ^ 3 ≤ (max rMax 0) ^ 3 := by nlinarith
  have hdiff : lkfFlops n p r s - kfFlops n p =
      -4 * n ^ 3 +
        ((4 + s) * r - (2 * p - (1 - s) / 2)) * n ^ 2 +
        ((3 + 4 * s) * r ^ 2 + (4 * p - 1) * r - (3 * p ^ 2 + (1 - s) / 2)) * n +
        ((28 / 3 : ℚ) * r ^ 3 + (7 * p - 5 / 2) * r ^ 2 + (5 * p ^ 2 - 3 * p - 5 / 6) * r -
          ((8 / 3 : ℚ) * p ^ 3 - p ^ 2 + (1 / 3 : ℚ) * p)) := by
    rw [lkfFlops_sub_kfFlops]
    ring
  have ha2 : (4 + s) * r - (2 * p - (1 - s) / 2) ≤ c2 := by
    have h1 : (4 + s) * r ≤ |4 + s| * max rMax 0 :=
      mul_le_mul (le_abs_self _) hrM hr0 (abs_nonneg _)
    have h2 : -(2 * p - (1 - s) / 2) ≤ |2 * p - (1 - s) / 2| := neg_le_abs _
    dsimp only [c2]
    linarith
  have ha1 : (3 + 4 * s) * r ^ 2 + (4 * p - 1) * r - (3 * p ^ 2 + (1 - s) / 2) ≤ c1 := by
    have h1 : (3 + 4 * s) * r ^ 2 ≤ |(3 + 4 * s) * (max rMax 0) ^ 2| := by
      by_cases hs : 0 ≤ 3 + 4 * s
      · exact (mul_le_mul_of_nonneg_left hr2 hs).trans (le_abs_self _)
      · have hneg : (3 + 4 * s) * r ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)
        exact hneg.trans (abs_nonneg _)
    have h2 : (4 * p - 1) * r ≤ |4 * p - 1| * max rMax 0 :=
      mul_le_mul (le_abs_self _) hrM hr0 (abs_nonneg _)
    have h3 : -(3 * p ^ 2 + (1 - s) / 2) ≤ |3 * p ^ 2 + (1 - s) / 2| := neg_le_abs _
    dsimp only [c1]
    linarith
  have ha0 : (28 / 3 : ℚ) * r ^ 3 + (7 * p - 5 / 2) * r ^ 2 + (5 * p ^ 2 - 3 * p - 5 / 6) * r -
      ((8 / 3 : ℚ) * p ^ 3 - p ^ 2 + (1 / 3 : ℚ) * p) ≤ c0 := by
    have h1 : (28 / 3 : ℚ) * r ^ 3 ≤ (28 / 3 : ℚ) * (max rMax 0) ^ 3 := by linarith
    have h2 : (7 * p - 5 / 2) * r ^ 2 ≤ |7 * p - 5 / 2| * (max rMax 0) ^ 2 :=
      mul_le_mul (le_abs_self _) hr2 (sq_nonneg r) (abs_nonneg _)
    have h3 : (5 * p ^ 2 - 3 * p - 5 / 6) * r ≤ |5 * p ^ 2 - 3 * p - 5 / 6| * max rMax 0 :=
      mul_le_mul (le_abs_self _) hrM hr0 (abs_nonneg _)
    have h4 : -((8 / 3 : ℚ) * p ^ 3 - p ^ 2 + (1 / 3 : ℚ) * p) ≤
        |(8 / 3 : ℚ) * p ^ 3 - p ^ 2 + (1 / 3 : ℚ) * p| := neg_le_abs _
    dsimp only [c0]
    linarith
  have hc_nn : 0 ≤ c2 ∧ 0 ≤ c1 ∧ 0 ≤ c0 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [c2]; positivity
    · dsimp only [c1]; positivity
    · dsimp only [c0]; positivity
  have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
  have hn_le_n2 : n ≤ n ^ 2 := by nlinarith
  have h1_le_n2 : 1 ≤ n ^ 2 := by nlinarith
  have hrem : ((4 + s) * r - (2 * p - (1 - s) / 2)) * n ^ 2 +
      ((3 + 4 * s) * r ^ 2 + (4 * p - 1) * r - (3 * p ^ 2 + (1 - s) / 2)) * n +
      ((28 / 3 : ℚ) * r ^ 3 + (7 * p - 5 / 2) * r ^ 2 + (5 * p ^ 2 - 3 * p - 5 / 6) * r -
        ((8 / 3 : ℚ) * p ^ 3 - p ^ 2 + (1 / 3 : ℚ) * p)) < n ^ 3 := by
    have ht2 : ((4 + s) * r - (2 * p - (1 - s) / 2)) * n ^ 2 ≤ c2 * n ^ 2 :=
      mul_le_mul_of_nonneg_right ha2 hn2
    have ht1 : ((3 + 4 * s) * r ^ 2 + (4 * p - 1) * r - (3 * p ^ 2 + (1 - s) / 2)) * n ≤
        c1 * n ^ 2 := by
      calc _ ≤ c1 * n := mul_le_mul_of_nonneg_right ha1 hn0.le
        _ ≤ c1 * n ^ 2 := mul_le_mul_of_nonneg_left hn_le_n2 hc_nn.2.1
    have ht0 : ((28 / 3 : ℚ) * r ^ 3 + (7 * p - 5 / 2) * r ^ 2 + (5 * p ^ 2 - 3 * p - 5 / 6) * r -
        ((8 / 3 : ℚ) * p ^ 3 - p ^ 2 + (1 / 3 : ℚ) * p)) ≤ c0 * n ^ 2 := by
      calc _ ≤ c0 := ha0
        _ = c0 * 1 := (mul_one _).symm
        _ ≤ c0 * n ^ 2 := mul_le_mul_of_nonneg_left h1_le_n2 hc_nn.2.2
    have hsum : (c2 + c1 + c0) * n ^ 2 < n * n ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hn0)
    linarith [show (c2 + c1 + c0) * n ^ 2 = c2 * n ^ 2 + c1 * n ^ 2 + c0 * n ^ 2 by ring,
      show n * n ^ 2 = n ^ 3 by ring]
  linarith [show 0 < n ^ 3 by positivity]

end ComputationalComplexity

/-! ### 5. Estimation Error and Second-Order Error Covariance Propagation -/

section LowRankErrorPropagation

section ErrorSeqDefs
variable {n p m r Ω : Type*} [Fintype n] [Fintype p] [DecidableEq p]
  [Fintype m] [Fintype r] [DecidableEq r]

/-- One-step low-rank prediction error $\tilde{e}_k = x[k] - \tilde{x}_{k|k-1}$. -/
noncomputable def lowRankPredError (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (H : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (x₀ : Ω → n → ℝ) (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) : n → ℝ :=
  sampledStateSeq Ad Gd x₀ wd k ω -
    lowRankPredState Ad Gd C (obsNoiseCov H) U R₀ xBar₀
      (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k

/-- Definitional unfolding of `lowRankPredError`. -/
theorem lowRankPredError_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (H : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (x₀ : Ω → n → ℝ) (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ) (k : ℕ) (ω : Ω) :
    lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k ω =
      sampledStateSeq Ad Gd x₀ wd k ω -
        lowRankPredState Ad Gd C (obsNoiseCov H) U R₀ xBar₀
          (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k := rfl

/-- Initial prediction error $\tilde{e}_0 = x_0 - \bar{x}_0$. -/
@[simp, grind =]
theorem lowRankPredError_zero (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (H : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (xBar₀ : n → ℝ)
    (x₀ : Ω → n → ℝ) (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ) (ω : Ω) :
    lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd 0 ω = x₀ ω - xBar₀ := rfl

private lemma pred_to_filt_lowRankError_step [DecidableEq n] (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (H : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ)
    (xBar₀ : n → ℝ) (x₀ : Ω → n → ℝ) (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ)
    (k : ℕ) (ω : Ω) :
    let M := obsNoiseCov H
    let Fk := lowRankGainSeq Ad Gd C M U R₀ k
    sampledStateSeq Ad Gd x₀ wd k ω -
        lowRankFiltState Ad Gd C M U R₀ xBar₀
          (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k =
      (1 - U k * Fk * C) *ᵥ lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k ω +
        (-(U k * Fk * H)) *ᵥ vd k ω := by
  intro M Fk
  set xk := sampledStateSeq Ad Gd x₀ wd k ω
  set xtilde := lowRankPredState Ad Gd C M U R₀ xBar₀
    (fun j ↦ sampledObsSeq Ad Gd C H x₀ wd vd j ω) k
  have hinn : sampledObsSeq Ad Gd C H x₀ wd vd k ω - C *ᵥ xtilde =
      C *ᵥ (xk - xtilde) + H *ᵥ vd k ω := by
    rw [sampledObsSeq_def, Matrix.mulVec_sub]
    abel
  rw [lowRankFiltState_def, lowRankPredError_def, hinn, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Exact one-step prediction-error recursion
$\tilde{e}_{k+1} = A_d (I_n - U_k \tilde{F}_k C) \tilde{e}_k + G_d w_d[k] -
A_d U_k \tilde{F}_k H v_d[k]$. -/
theorem lowRankPredError_succ [DecidableEq n] (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ)
    (C : Matrix p n ℝ) (H : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ)
    (xBar₀ : n → ℝ) (x₀ : Ω → n → ℝ) (wd : ℕ → Ω → m → ℝ) (vd : ℕ → Ω → p → ℝ)
    (k : ℕ) (ω : Ω) :
    lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd (k + 1) ω =
      (Ad * (1 - U k * lowRankGainSeq Ad Gd C (obsNoiseCov H) U R₀ k * C)) *ᵥ
          lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k ω +
        Gd *ᵥ wd k ω -
        (Ad * (U k * lowRankGainSeq Ad Gd C (obsNoiseCov H) U R₀ k * H)) *ᵥ vd k ω := by
  rw [lowRankPredError_def, sampledStateSeq_succ, lowRankPredState_succ, add_sub_right_comm,
    ← Matrix.mulVec_sub, pred_to_filt_lowRankError_step, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  abel

end ErrorSeqDefs

section ErrorCovStepDefs
variable {n p m r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype m] [Fintype r]

/-- One-step true error-covariance update operator for the low-rank Kalman filter:
$\mathcal{V}(V) = A_d (I_n - U F C) V (A_d (I_n - U F C))^\top + G_d G_d^\top +
A_d U F M (A_d U F)^\top$. -/
def lowRankErrorCovStep (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : Matrix n r ℝ) (F : Matrix r p ℝ) (V : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (Ad * (1 - U * F * C)) * V * (Ad * (1 - U * F * C))ᵀ +
    Gd * Gdᵀ + (Ad * U * F) * M * (Ad * U * F)ᵀ

/-- Definitional unfolding of `lowRankErrorCovStep`. -/
theorem lowRankErrorCovStep_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : Matrix n r ℝ) (F : Matrix r p ℝ) (V : Matrix n n ℝ) :
    lowRankErrorCovStep Ad Gd C M U F V =
      (Ad * (1 - U * F * C)) * V * (Ad * (1 - U * F * C))ᵀ +
        Gd * Gdᵀ + (Ad * U * F) * M * (Ad * U * F)ᵀ := rfl

/-- Entrywise evaluation of `lowRankErrorCovStep`. -/
@[simp, grind =]
theorem lowRankErrorCovStep_apply (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : Matrix n r ℝ) (F : Matrix r p ℝ) (V : Matrix n n ℝ) (i j : n) :
    lowRankErrorCovStep Ad Gd C M U F V i j =
      ((Ad * ((1 : Matrix n n ℝ) - U * F * C)) * V * (Ad * ((1 : Matrix n n ℝ) - U * F * C))ᵀ +
        Gd * Gdᵀ + (Ad * U * F) * M * (Ad * U * F)ᵀ) i j := rfl

/-- Positive-semidefiniteness preservation of `lowRankErrorCovStep` when $V \succeq 0$ and
$M \succeq 0$. -/
theorem posSemidef_lowRankErrorCovStep (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : Matrix n r ℝ) (F : Matrix r p ℝ) {V : Matrix n n ℝ}
    (hV : V.PosSemidef) (hM : M.PosSemidef) :
    (lowRankErrorCovStep Ad Gd C M U F V).PosSemidef := by
  rw [lowRankErrorCovStep_def]
  have h1 : ((Ad * (1 - U * F * C)) * V * (Ad * (1 - U * F * C))ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hV.mul_mul_conjTranspose_same (Ad * (1 - U * F * C))
  have h2 : (Gd * Gdᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Gd
  have h3 : ((Ad * U * F) * M * (Ad * U * F)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.mul_mul_conjTranspose_same (Ad * U * F)
  exact (h1.add h2).add h3

/-- Symmetry preservation of `lowRankErrorCovStep` when $V$ and $M$ are symmetric. -/
theorem isSymm_lowRankErrorCovStep (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : Matrix n r ℝ) (F : Matrix r p ℝ) {V : Matrix n n ℝ}
    (hV : V.IsSymm) (hM : M.IsSymm) :
    (lowRankErrorCovStep Ad Gd C M U F V).IsSymm := by
  rw [lowRankErrorCovStep_def, Matrix.IsSymm]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hV.eq, hM.eq, Matrix.mul_assoc]

end ErrorCovStepDefs

section ErrorCovDefs
variable {n p m r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [Fintype m] [Fintype r] [DecidableEq r]

/-- True one-step-ahead error-covariance sequence
$\tilde{V}_{k|k-1} = \mathbb{E}[(x[k] - \tilde{x}_{k|k-1})(x[k] - \tilde{x}_{k|k-1})^\top]$
initialized at $\tilde{V}_{0|-1} = P_0$. -/
noncomputable def lowRankErrorCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (P₀ : Matrix n n ℝ) :
    ℕ → Matrix n n ℝ
  | 0 => P₀
  | k + 1 =>
      lowRankErrorCovStep Ad Gd C M (U k) (lowRankGainSeq Ad Gd C M U R₀ k)
        (lowRankErrorCov Ad Gd C M U R₀ P₀ k)

/-- Structural recursion characterization of `lowRankErrorCov`. -/
theorem lowRankErrorCov_def (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (P₀ : Matrix n n ℝ) :
    lowRankErrorCov Ad Gd C M U R₀ P₀ =
      Nat.rec P₀ fun k Vk ↦
        lowRankErrorCovStep Ad Gd C M (U k) (lowRankGainSeq Ad Gd C M U R₀ k) Vk := by
  funext k; induction k with | zero => rfl | succ k ih => exact congr_arg _ ih

/-- Initial condition $\tilde{V}_{0|-1} = P_0$ of `lowRankErrorCov`. -/
@[simp, grind =]
theorem lowRankErrorCov_zero (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (P₀ : Matrix n n ℝ) :
    lowRankErrorCov Ad Gd C M U R₀ P₀ 0 = P₀ := rfl

/-- One-step recursion
$\tilde{V}_{k+1|k} = \mathrm{lowRankErrorCovStep}\,A_d\,G_d\,C\,M\,U_k\,\tilde{F}_k\,
\tilde{V}_{k|k-1}$. -/
@[simp, grind =]
theorem lowRankErrorCov_succ (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    (M : Matrix p p ℝ) (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) (P₀ : Matrix n n ℝ) (k : ℕ) :
    lowRankErrorCov Ad Gd C M U R₀ P₀ (k + 1) =
      lowRankErrorCovStep Ad Gd C M (U k) (lowRankGainSeq Ad Gd C M U R₀ k)
        (lowRankErrorCov Ad Gd C M U R₀ P₀ k) := rfl

/-- Positive semidefiniteness of $\tilde{V}_{k|k-1}$ when $P_0 \succeq 0$ and $M \succeq 0$. -/
theorem posSemidef_lowRankErrorCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosSemidef) (hM : M.PosSemidef) (k : ℕ) :
    (lowRankErrorCov Ad Gd C M U R₀ P₀ k).PosSemidef := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact posSemidef_lowRankErrorCovStep Ad Gd C (U k) _ ih hM

/-- Symmetry of $\tilde{V}_{k|k-1}$ when $P_0$ and $M$ are symmetric. -/
theorem isSymm_lowRankErrorCov (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ)
    {M : Matrix p p ℝ} (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.IsSymm) (hM : M.IsSymm) (k : ℕ) :
    (lowRankErrorCov Ad Gd C M U R₀ P₀ k).IsSymm := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact isSymm_lowRankErrorCovStep Ad Gd C (U k) _ ih hM

end ErrorCovDefs

section ErrorMoments
variable {n p m r Ω : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [MeasurableSpace Ω]

private theorem lowRank_error_propagation_aux {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) (H : Matrix p p ℝ)
    (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ)
    {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ} {vd : ℕ → Ω → p → ℝ}
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    let ePred := lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k
    (∀ i, MemLp (fun ω ↦ ePred ω i) 2 P) ∧
      ProbabilityTheory.vecMean P ePred = 0 ∧
      ProbabilityTheory.vecCov P ePred = lowRankErrorCov Ad Gd C (obsNoiseCov H) U R₀ P₀ k ∧
      (∀ j, k ≤ j → ProbabilityTheory.IsVecUncorrelated P ePred (wd j)) ∧
      (∀ j, k ≤ j → ProbabilityTheory.IsVecUncorrelated P ePred (vd j)) := by
  rcases hSO with ⟨hx₀_lp, hwd_lp, hvd_lp, hx₀_mean, hwd_mean, hvd_mean, hx₀_cov, hwd_cov,
    hvd_cov, hx₀_wd, hx₀_vd, hwd_vd, hwd_wd, hvd_vd⟩
  induction k with
  | zero =>
    let e0 : Ω → n → ℝ := fun ω ↦ x₀ ω - xBar₀
    have he0_lp : ∀ i, MemLp (fun ω ↦ e0 ω i) 2 P := fun i ↦ (hx₀_lp i).sub (memLp_const _)
    have he0_mean : ProbabilityTheory.vecMean P e0 = 0 := by
      have hsub := ProbabilityTheory.vecMean_sub (fun i ↦ (hx₀_lp i).integrable one_le_two)
        (fun _ ↦ integrable_const _) (Y := fun _ ↦ xBar₀)
      simpa [e0, hx₀_mean, ProbabilityTheory.vecMean_const] using hsub
    have he0_cov : ProbabilityTheory.vecCov P e0 = P₀ := by
      rw [ProbabilityTheory.vecCov_sub_const (fun i ↦ (hx₀_lp i).integrable one_le_two), hx₀_cov]
    refine ⟨he0_lp, he0_mean, he0_cov, fun j _ ↦ ?_, fun j _ ↦ ?_⟩
    · exact ProbabilityTheory.isVecUncorrelated_sub_left hx₀_lp (fun _ ↦ memLp_const _)
        (hwd_lp j) (hx₀_wd j) (ProbabilityTheory.isVecUncorrelated_const_left _ _)
    · exact ProbabilityTheory.isVecUncorrelated_sub_left hx₀_lp (fun _ ↦ memLp_const _)
        (hvd_lp j) (hx₀_vd j) (ProbabilityTheory.isVecUncorrelated_const_left _ _)
  | succ k ih =>
    rcases ih with ⟨he_lp, he_mean, he_cov, he_wd, he_vd⟩
    let M := obsNoiseCov H
    let Fk := lowRankGainSeq Ad Gd C M U R₀ k
    let ePred_k := lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k
    let A_upd := (1 : Matrix n n ℝ) - U k * Fk * C
    let B_upd := -(U k * Fk * H)
    let eFilt_k : Ω → n → ℝ := fun ω ↦ A_upd *ᵥ ePred_k ω + B_upd *ᵥ vd k ω
    have hA_lp := ProbabilityTheory.memLp_mulVec A_upd he_lp
    have hB_lp := ProbabilityTheory.memLp_mulVec B_upd (hvd_lp k)
    have heF_lp : ∀ i, MemLp (fun ω ↦ eFilt_k ω i) 2 P :=
      fun i ↦ (hA_lp i).add (hB_lp i)
    have hAB_unc := ProbabilityTheory.isVecUncorrelated_mulVec_right hA_lp (hvd_lp k)
      (ProbabilityTheory.isVecUncorrelated_mulVec_left he_lp (hvd_lp k)
        (he_vd k le_rfl) A_upd) B_upd
    have heF_mean : ProbabilityTheory.vecMean P eFilt_k = 0 := by
      rw [ProbabilityTheory.vecMean_add (fun i ↦ (hA_lp i).integrable one_le_two)
        (fun i ↦ (hB_lp i).integrable one_le_two),
        ProbabilityTheory.vecMean_mulVec A_upd (fun i ↦ (he_lp i).integrable one_le_two),
        ProbabilityTheory.vecMean_mulVec B_upd (fun i ↦ (hvd_lp k i).integrable one_le_two),
        he_mean, hvd_mean k, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have heF_cov : ProbabilityTheory.vecCov P eFilt_k =
        A_upd * lowRankErrorCov Ad Gd C M U R₀ P₀ k * A_updᵀ +
          (U k * Fk) * M * (U k * Fk)ᵀ := by
      rw [ProbabilityTheory.vecCov_add_of_isVecUncorrelated hA_lp hB_lp hAB_unc,
        ProbabilityTheory.vecCov_mulVec A_upd he_lp,
        ProbabilityTheory.vecCov_mulVec B_upd (hvd_lp k), he_cov, hvd_cov k, Matrix.mul_one]
      congr 1
      dsimp only [B_upd, M]
      rw [obsNoiseCov_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have heF_wd : ∀ j, k ≤ j →
        ProbabilityTheory.IsVecUncorrelated P eFilt_k (wd j) := fun j hkj ↦
      ProbabilityTheory.isVecUncorrelated_add_left hA_lp hB_lp (hwd_lp j)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left he_lp (hwd_lp j) (he_wd j hkj) A_upd)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left (hvd_lp k) (hwd_lp j)
          (hwd_vd j k).symm B_upd)
    have heF_vd : ∀ j, k + 1 ≤ j →
        ProbabilityTheory.IsVecUncorrelated P eFilt_k (vd j) := fun j hkj ↦
      ProbabilityTheory.isVecUncorrelated_add_left hA_lp hB_lp (hvd_lp j)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left he_lp (hvd_lp j)
          (he_vd j (Nat.le_of_succ_le hkj)) A_upd)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left (hvd_lp k) (hvd_lp j)
          (hvd_vd k j (by omega)) B_upd)
    have hstep_p : lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd (k + 1) =
        fun ω ↦ Ad *ᵥ eFilt_k ω + Gd *ᵥ wd k ω := by
      funext ω
      rw [lowRankPredError_succ]
      dsimp only [eFilt_k, A_upd, B_upd, Fk, M, ePred_k]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
      abel
    have hAd_lp := ProbabilityTheory.memLp_mulVec Ad heF_lp
    have hGd_lp := ProbabilityTheory.memLp_mulVec Gd (hwd_lp k)
    have heP_lp : ∀ i, MemLp (fun ω ↦ lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd (k + 1) ω i)
        2 P := by
      rw [hstep_p]; exact fun i ↦ (hAd_lp i).add (hGd_lp i)
    have hAdGd_unc := ProbabilityTheory.isVecUncorrelated_mulVec_right hAd_lp (hwd_lp k)
      (ProbabilityTheory.isVecUncorrelated_mulVec_left heF_lp (hwd_lp k) (heF_wd k le_rfl) Ad) Gd
    have heP_mean : ProbabilityTheory.vecMean P
        (lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd (k + 1)) = 0 := by
      rw [hstep_p, ProbabilityTheory.vecMean_add (fun i ↦ (hAd_lp i).integrable one_le_two)
        (fun i ↦ (hGd_lp i).integrable one_le_two),
        ProbabilityTheory.vecMean_mulVec Ad (fun i ↦ (heF_lp i).integrable one_le_two),
        ProbabilityTheory.vecMean_mulVec Gd (fun i ↦ (hwd_lp k i).integrable one_le_two),
        heF_mean, hwd_mean k, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have heP_cov : ProbabilityTheory.vecCov P
        (lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd (k + 1)) =
        lowRankErrorCov Ad Gd C M U R₀ P₀ (k + 1) := by
      rw [hstep_p, ProbabilityTheory.vecCov_add_of_isVecUncorrelated hAd_lp hGd_lp hAdGd_unc,
        ProbabilityTheory.vecCov_mulVec Ad heF_lp,
        ProbabilityTheory.vecCov_mulVec Gd (hwd_lp k), heF_cov, hwd_cov k, Matrix.mul_one,
        lowRankErrorCov_succ, lowRankErrorCovStep_def]
      rw [Matrix.mul_add, Matrix.add_mul]
      dsimp only [A_upd, Fk, M]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      abel
    refine ⟨heP_lp, heP_mean, heP_cov, fun j hkj ↦ ?_, fun j hkj ↦ ?_⟩
    · rw [hstep_p]
      exact ProbabilityTheory.isVecUncorrelated_add_left hAd_lp hGd_lp (hwd_lp j)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left heF_lp (hwd_lp j)
          (heF_wd j (Nat.le_of_succ_le hkj)) Ad)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left (hwd_lp k) (hwd_lp j)
          (hwd_wd k j (by omega)) Gd)
    · rw [hstep_p]
      exact ProbabilityTheory.isVecUncorrelated_add_left hAd_lp hGd_lp (hvd_lp j)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left heF_lp (hvd_lp j) (heF_vd j hkj) Ad)
        (ProbabilityTheory.isVecUncorrelated_mulVec_left (hwd_lp k) (hvd_lp j) (hwd_vd k j) Gd)

omit [DecidableEq n] in
/-- Along any second-order white-noise realization `(x₀, wd, vd)`, the low-rank one-step
prediction error $x[k] - \tilde{x}_{k|k-1}$ has zero mean for every $k \in \mathbb{N}$. -/
theorem vecMean_sub_lowRankPredState_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) (H : Matrix p p ℝ)
    (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ)
    {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ} {vd : ℕ → Ω → p → ℝ}
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    ProbabilityTheory.vecMean P (lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k) = 0 := by
  classical
  exact (lowRank_error_propagation_aux Ad Gd C H U R₀ xBar₀ hSO k).2.1

/-- **Exact second-order low-rank prediction error-covariance identity**: along any second-order
white-noise realization `(x₀, wd, vd)`, `ProbabilityTheory.vecCov` of
$x[k] - \tilde{x}_{k|k-1}$ equals `lowRankErrorCov` at every step $k$. -/
theorem vecCov_sub_lowRankPredState_eq_lowRankErrorCov {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) (H : Matrix p p ℝ)
    (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ)
    {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ} {vd : ℕ → Ω → p → ℝ}
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    ProbabilityTheory.vecCov P (lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k) =
      lowRankErrorCov Ad Gd C (obsNoiseCov H) U R₀ P₀ k :=
  (lowRank_error_propagation_aux Ad Gd C H U R₀ xBar₀ hSO k).2.2.1

/-- Mean-square low-rank prediction error identity
$\mathbb{E}[\|x[k] - \tilde{x}_{k|k-1}\|_2^2] = \mathrm{tr}(\tilde{V}_{k|k-1})$ along any
second-order white-noise realization. -/
theorem integral_dotProduct_sub_lowRankPredState_eq_trace {P : Measure Ω} [IsProbabilityMeasure P]
    (Ad : Matrix n n ℝ) (Gd : Matrix n m ℝ) (C : Matrix p n ℝ) (H : Matrix p p ℝ)
    (U : ℕ → Matrix n r ℝ) (R₀ : Matrix r r ℝ) {P₀ : Matrix n n ℝ} (xBar₀ : n → ℝ)
    {x₀ : Ω → n → ℝ} {wd : ℕ → Ω → m → ℝ} {vd : ℕ → Ω → p → ℝ}
    (hSO : ProbabilityTheory.IsSecondOrderRealization xBar₀ P₀
      (fun _ ↦ (1 : Matrix m m ℝ)) (fun _ ↦ (1 : Matrix p p ℝ)) P x₀ wd vd) (k : ℕ) :
    (∫ ω, lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k ω ⬝ᵥ
      lowRankPredError Ad Gd C H U R₀ xBar₀ x₀ wd vd k ω ∂P) =
      (lowRankErrorCov Ad Gd C (obsNoiseCov H) U R₀ P₀ k).trace := by
  obtain ⟨he_lp, he_mean, he_cov, _, _⟩ :=
    lowRank_error_propagation_aux Ad Gd C H U R₀ xBar₀ hSO k
  rw [ProbabilityTheory.integral_dotProduct_self_eq_vecMean_add_trace_vecCov he_lp,
    he_mean, he_cov, zero_dotProduct, zero_add]

end ErrorMoments

end LowRankErrorPropagation

/-! ### 6. Counterexample to the Omitted $A_d$ Factor in Equation `(eq:Vs+1)` -/

section ErrataCounterexample

/-- **Erratum counterexample**: on a $1 \times 1$ system with $A_d = 2$, $G_d = C = H = U_0 = 1$,
$P_0 = 0$, and $R_0 = 1$, the true one-step error covariance $\tilde{V}_{1|0}$ equals $2$, whereas
the paper's formula without the leading $A_d$ on the $M = H H^\top$ term evaluates to $5 / 4$. -/
theorem exists_errata_eq_Vs_plus_1_counterexample :
    ∃ (Ad Gd C H : Matrix (Fin 1) (Fin 1) ℝ) (U : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (P₀ R₀ : Matrix (Fin 1) (Fin 1) ℝ),
      P₀.PosSemidef ∧ R₀.PosDef ∧ H.det ≠ 0 ∧ (U 0)ᵀ * U 0 = 1 ∧
      let M := obsNoiseCov H
      let F₀ := lowRankGainSeq Ad Gd C M U R₀ 0
      lowRankErrorCov Ad Gd C M U R₀ P₀ 1 0 0 = 2 ∧
      ((Ad - Ad * U 0 * F₀ * C) * P₀ * (Ad - Ad * U 0 * F₀ * C)ᵀ +
        Gd ^ 2 + U 0 * F₀ * M * F₀ᵀ * (U 0)ᵀ) 0 0 = 5 / 4 ∧
      lowRankErrorCov Ad Gd C M U R₀ P₀ 1 0 0 ≠
        ((Ad - Ad * U 0 * F₀ * C) * P₀ * (Ad - Ad * U 0 * F₀ * C)ᵀ +
          Gd ^ 2 + U 0 * F₀ * M * F₀ᵀ * (U 0)ᵀ) 0 0 := by
  let Ad : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let Gd : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let U : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let R₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hP₀ : P₀.PosSemidef := Matrix.PosSemidef.zero
  have hR₀ : R₀.PosDef := Matrix.PosDef.one
  have hH : H.det ≠ 0 := by simp [H]
  have hU : (U 0)ᵀ * U 0 = 1 := by simp [U]
  have hM : obsNoiseCov H = 1 := by simp [obsNoiseCov_def, H]
  have hF₀ : lowRankGainSeq Ad Gd C (obsNoiseCov H) U R₀ 0 = ((1 / 2 : ℝ) • 1) := by
    rw [lowRankGainSeq_def, lowRankKalmanGain_eq_mul_inv, lowRankPredCov_zero,
      reducedObsMat_def, hM]
    have hS : (C * U 0 * R₀ * (C * U 0)ᵀ + (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [C, U, R₀]; norm_num
    rw [hS]
    ext i j; fin_cases i; fin_cases j
    simp [R₀, C, U]
  have htrue : lowRankErrorCov Ad Gd C (obsNoiseCov H) U R₀ P₀ 1 0 0 = 2 := by
    rw [lowRankErrorCov_succ, lowRankErrorCov_zero, lowRankErrorCovStep_def, hF₀, hM]
    simp [Ad, Gd, C, U, P₀]
    norm_num
  have hpaper : ((Ad - Ad * U 0 * lowRankGainSeq Ad Gd C (obsNoiseCov H) U R₀ 0 * C) * P₀ *
      (Ad - Ad * U 0 * lowRankGainSeq Ad Gd C (obsNoiseCov H) U R₀ 0 * C)ᵀ +
      Gd ^ 2 + U 0 * lowRankGainSeq Ad Gd C (obsNoiseCov H) U R₀ 0 * obsNoiseCov H *
      (lowRankGainSeq Ad Gd C (obsNoiseCov H) U R₀ 0)ᵀ * (U 0)ᵀ) 0 0 = 5 / 4 := by
    rw [hF₀, hM]
    simp [Ad, Gd, C, U, P₀]
    norm_num
  refine ⟨Ad, Gd, C, H, U, P₀, R₀, hP₀, hR₀, hH, hU, ?_⟩
  dsimp only
  rw [htrue, hpaper]
  exact ⟨rfl, rfl, by norm_num⟩

end ErrataCounterexample

end Papers.arxiv_2407_05675
