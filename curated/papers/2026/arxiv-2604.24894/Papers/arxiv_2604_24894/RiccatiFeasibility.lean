module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Shuyu Zhan, Melanie N.
   Zeilinger, Glen Chou, "VISION-SLS: Safe Perception-Based Control from Learned Visual
   Representations via System Level Synthesis", arXiv:2604.24894 (v1),
   https://arxiv.org/abs/2604.24894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24894.Defs
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Double-Riccati Feasibility for Output-Feedback SLS (`arXiv:2604.24894v1`)

Construction and feasibility proof for the double-Riccati / Kalman output-feedback System Level
Parameterization (SLP) response in Section VI-A (`prop:riccati`) and Appendix B
(`appA_proof_SLP`) of `arXiv:2604.24894v1`, with a formal counterexample for `eq:riccati_obs`
(L839) and a coupled 2D non-vacuity witness.

## Main declarations

- `lqrBackRiccatiS`, `lqrBackGainK`, `posSemidef_lqrBackRiccatiS`,
  `lqrBackRiccatiS_eq_riccatiIter_const`: backward finite-horizon LQR Riccati recursion
  (`eq:riccati`, L809–813) bridged to `Matrix.riccatiStep`, `Matrix.lqrGain`, `Matrix.riccatiIter`.
- `kalmanPredCov`, `kalmanPredGainL`, `isSymm_kalmanPredCov`, `posSemidef_kalmanPredCov`,
  `kalmanPredCov_eq_predictedCov`, `transpose_kalmanPredGainL_eq_neg_mul_seqKalmanGain`: forward
  Kalman predictor recursion (`eq:kalman_riccati_indices`, L818–822) bridged to
  `ProbabilityTheory.kalmanCovarianceStep`, `kalmanFilterGain`, `predictedCov`, `seqKalmanGain`.
- `ctrlStateResp`, `ctrlInputResp`, `ctrlResp_left_inv`: control forward pass (`eq:lyap_forward`)
  and left-inverse identity (`eq:bar_phi_id`).
- `obsStateResp`, `obsMeasResp`, `obsResp_right_inv`: repaired observer backward pass
  (`eq:riccati_obs`) and right-inverse identity (`eq:hat_phi_id`).
- `assembleDoubleRiccatiResponse`, `doubleRiccatiSLSResponse`,
  `isCausalSLSResponse_doubleRiccatiSLSResponse`,
  `satisfiesSLPConstraints_doubleRiccatiSLSResponse`: assembly (`eq:slp_fast_1`–`eq:slp_fast_4`)
  and verification of `IsCausalSLSResponse` and `SatisfiesSLPConstraints` (`appA_proof_SLP`).
- `riccati_obs_literal_index_shift_fails`, `exists_coupled_doubleRiccati_feasible_fin_two`:
  counterexample for `eq:riccati_obs` (L839) and coupled 2D non-vacuity witness.

## Source correspondence

- `main_arxiv.tex`, Section VI-A (`prop:riccati`, `eq:riccati`–
  `eq:slp_fast`, L804–861) and Appendix B (`appA_proof_SLP`, `eq:bar_phi_id`, `eq:hat_phi_id`,
  L1032–1097).

## Formalization Notes

- In `eq:riccati_obs` (L839), the literal recursion writes
  $\hat{\Phi}^{\mathrm{y}}_{k,j} = \hat{\Phi}^{\mathrm{x}}_{k,j} L_{k,j}^\top$ and
  $\hat{\Phi}^{\mathrm{x}}_{k,j} = \hat{\Phi}^{\mathrm{x}}_{k,j+1} A_j +
  \hat{\Phi}^{\mathrm{y}}_{k,j+1} C_j$, leaving $L_{k,0}$ undefined, referencing out-of-range
  $\hat{\Phi}^{\mathrm{y}}_{T,T}$, and shifting the $\hat{\Phi}^{\mathrm{y}}$ index. The
  repaired causal recursion uses
  $\hat{\Phi}^{\mathrm{y}}_{k,j} = \hat{\Phi}^{\mathrm{x}}_{k,j+1} L_{j+1}^\top$ and
  $\hat{\Phi}^{\mathrm{x}}_{k,j} = \hat{\Phi}^{\mathrm{x}}_{k,j+1} A_j +
  \hat{\Phi}^{\mathrm{y}}_{k,j} C_j$ for $j < k$ ($\hat{\Phi}^{\mathrm{y}}_{k,j} = 0$ for
  $j \ge k$). See `riccati_obs_literal_index_shift_fails` and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2604_24894

open Matrix BigOperators

public section

section LQRBackwardRiccati

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [DecidableEq nu]

private noncomputable def lqrBackAux (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => P
  | d + 1 =>
    if hd : d < T then
      Matrix.riccatiStep (sys.A ⟨T - 1 - d, by omega⟩) (sys.B ⟨T - 1 - d, by omega⟩)
        Q R (lqrBackAux sys Q P R d)
    else P

/-- Backward finite-horizon LQR Riccati cost-to-go matrix $S_k$ initialized at $S_T = P$
(`eq:riccati`, L810–813). Note that $S_{k,j}$ is independent of column index $j$. -/
noncomputable def lqrBackRiccatiS (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (k : Fin (T + 1)) : Matrix nx nx ℝ :=
  lqrBackAux sys Q P R (T - k.1)

/-- Definitional characterization of `lqrBackRiccatiS` at the terminal horizon `Fin.last T`. -/
@[simp]
theorem lqrBackRiccatiS_last (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    lqrBackRiccatiS sys Q P R (Fin.last T) = P := by
  simp [lqrBackRiccatiS, lqrBackAux]

/-- Backward Riccati step equation for `lqrBackRiccatiS` at `k : Fin T`. -/
theorem lqrBackRiccatiS_castSucc (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (k : Fin T) :
    lqrBackRiccatiS sys Q P R k.castSucc =
      Matrix.riccatiStep (sys.A k) (sys.B k) Q R (lqrBackRiccatiS sys Q P R k.succ) := by
  have hk_lt : T - k.succ.1 < T := by rw [Fin.val_succ]; omega
  have hsub : T - k.castSucc.1 = (T - k.succ.1) + 1 := by
    rw [Fin.val_castSucc, Fin.val_succ]; omega
  have hk_eq : (⟨T - 1 - (T - k.succ.1), by omega⟩ : Fin T) = k :=
    Fin.ext (by dsimp only; rw [Fin.val_succ]; omega)
  simp only [lqrBackRiccatiS, hsub, lqrBackAux, hk_lt, ↓reduceDIte, hk_eq]

/-- Backward finite-horizon LQR feedback gain $K_k = -(R + B_k^\top S_{k+1} B_k)^{-1}
(B_k^\top S_{k+1} A_k)$ (`eq:riccati`, L811). Note that $K_{k,j}$ is independent of $j$. -/
noncomputable def lqrBackGainK (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (k : Fin T) : Matrix nu nx ℝ :=
  -Matrix.lqrGain (sys.A k) (sys.B k) R (lqrBackRiccatiS sys Q P R k.succ)

/-- Definitional relation between `lqrBackGainK` and `Matrix.lqrGain`. -/
theorem lqrBackGainK_def (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (k : Fin T) :
    lqrBackGainK sys Q P R k =
      -Matrix.lqrGain (sys.A k) (sys.B k) R (lqrBackRiccatiS sys Q P R k.succ) := by
  rw [lqrBackGainK]

/-- Explicit matrix formula for `lqrBackGainK` matching `eq:riccati` (L811). -/
theorem lqrBackGainK_eq_paper (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (k : Fin T) :
    lqrBackGainK sys Q P R k =
      -(R + (sys.B k)ᵀ * lqrBackRiccatiS sys Q P R k.succ * sys.B k)⁻¹ *
        ((sys.B k)ᵀ * lqrBackRiccatiS sys Q P R k.succ * sys.A k) := by
  rw [lqrBackGainK_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def, Matrix.neg_mul]

/-- Backward Riccati step equation for `lqrBackRiccatiS` in terms of `lqrBackGainK`
(`eq:riccati`, L812). -/
theorem lqrBackRiccatiS_castSucc_eq_paper (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (k : Fin T) :
    lqrBackRiccatiS sys Q P R k.castSucc =
      Q + (sys.A k)ᵀ * lqrBackRiccatiS sys Q P R k.succ * sys.A k +
        (sys.A k)ᵀ * lqrBackRiccatiS sys Q P R k.succ * sys.B k * lqrBackGainK sys Q P R k := by
  rw [lqrBackRiccatiS_castSucc, Matrix.riccatiStep_def, lqrBackGainK_def, Matrix.lqrGain_def,
    Matrix.lqrControlHessian_def, Matrix.mul_neg, ← sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

private lemma posSemidef_lqrBackAux (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef) (d : ℕ) :
    (lqrBackAux sys Q P R d).PosSemidef := by
  induction d with
  | zero => exact hP
  | succ d ih =>
    by_cases hd : d < T
    · simp only [lqrBackAux, hd, ↓reduceDIte]; exact Matrix.posSemidef_riccatiStep _ _ hQ hR ih
    · simp only [lqrBackAux, hd, ↓reduceDIte]; exact hP

/-- Under $Q \succeq 0$, $P \succeq 0$, and $R \succ 0$, every backward LQR Riccati iterate
`lqrBackRiccatiS sys Q P R k` is positive semidefinite. -/
theorem posSemidef_lqrBackRiccatiS (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef) (k : Fin (T + 1)) :
    (lqrBackRiccatiS sys Q P R k).PosSemidef :=
  posSemidef_lqrBackAux sys hQ hP hR (T - k.1)

/-- Under $Q \succeq 0$, $P \succeq 0$, and $R \succ 0$, the control-Hessian
$R + B_k^\top S_{k+1} B_k$ is invertible (`IsUnit`) for every $k \in \mathrm{Fin}\,T$. -/
theorem isUnit_lqrControlHessian_lqrBackRiccatiS (sys : LTVSystemData T nx nu ny)
    {Q P : Matrix nx nx ℝ} {R : Matrix nu nu ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hR : R.PosDef) (k : Fin T) :
    IsUnit (Matrix.lqrControlHessian (sys.B k) R (lqrBackRiccatiS sys Q P R k.succ)) :=
  Matrix.isUnit_lqrControlHessian (sys.B k) hR
    (posSemidef_lqrBackRiccatiS sys hQ hP hR k.succ)

/-- For a time-invariant plant $(A_k, B_k) = (A_0, B_0)$, `lqrBackRiccatiS` agrees with
`Matrix.riccatiIter A₀ B₀ Q R P (T - k)`. -/
theorem lqrBackRiccatiS_eq_riccatiIter_const (sys : LTVSystemData T nx nu ny)
    (A₀ : Matrix nx nx ℝ) (B₀ : Matrix nx nu ℝ)
    (hA : ∀ k : Fin T, sys.A k = A₀) (hB : ∀ k : Fin T, sys.B k = B₀)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (k : Fin (T + 1)) :
    lqrBackRiccatiS sys Q P R k = Matrix.riccatiIter A₀ B₀ Q R P (T - k.1) := by
  have haux : ∀ d ≤ T, lqrBackAux sys Q P R d = Matrix.riccatiIter A₀ B₀ Q R P d := by
    intro d hd; induction d with
    | zero => rfl
    | succ d ih =>
      have hdlt : d < T := Nat.lt_of_succ_le hd
      simp only [lqrBackAux, hdlt, ↓reduceDIte, Matrix.riccatiIter_succ,
        hA ⟨T - 1 - d, by omega⟩, hB ⟨T - 1 - d, by omega⟩, ih (Nat.le_of_lt hdlt)]
  exact haux (T - k.1) (Nat.sub_le T k.1)

end LQRBackwardRiccati

section KalmanForwardPredictor

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq ny]

private noncomputable def kalmanPredAux (sys : LTVSystemData T nx nu ny) : ℕ → Matrix nx nx ℝ
  | 0 => sys.Ξ * sys.Ξᵀ
  | j + 1 =>
    if hj : j < T then
      ProbabilityTheory.kalmanCovarianceStep (sys.A ⟨j, hj⟩) (sys.C ⟨j, hj⟩)
        (sys.E ⟨j, hj⟩ * (sys.E ⟨j, hj⟩)ᵀ) (sys.F ⟨j, hj⟩ * (sys.F ⟨j, hj⟩)ᵀ)
        (kalmanPredAux sys j)
    else kalmanPredAux sys j

/-- Forward finite-horizon Kalman predictor error covariance $\Pi_j$ initialized at
$\Pi_0 = \Xi \Xi^\top$ (`eq:kalman_riccati_indices`, L819–822). Note that $\Pi_{k,j}$ is
independent of row index $k$. -/
noncomputable def kalmanPredCov (sys : LTVSystemData T nx nu ny) (j : Fin (T + 1)) :
    Matrix nx nx ℝ := kalmanPredAux sys j.1

/-- Initial Kalman predictor covariance $\Pi_0 = \Xi \Xi^\top$ (`eq:kalman_riccati_indices`,
L819). -/
@[simp]
theorem kalmanPredCov_zero (sys : LTVSystemData T nx nu ny) :
    kalmanPredCov sys 0 = sys.Ξ * sys.Ξᵀ := by
  simp [kalmanPredCov, kalmanPredAux]

/-- One-step forward Kalman covariance recursion for `kalmanPredCov` in terms of
`ProbabilityTheory.kalmanCovarianceStep`. -/
theorem kalmanPredCov_succ (sys : LTVSystemData T nx nu ny) (j : Fin T) :
    kalmanPredCov sys j.succ =
      ProbabilityTheory.kalmanCovarianceStep (sys.A j) (sys.C j)
        (sys.E j * (sys.E j)ᵀ) (sys.F j * (sys.F j)ᵀ) (kalmanPredCov sys j.castSucc) := by
  simp [kalmanPredCov, kalmanPredAux, j.isLt]

/-- Kalman predictor observer gain $L_{j+1} = -(F_j F_j^\top + C_j \Pi_j C_j^\top)^{-1}
C_j \Pi_j A_j^\top$ (`eq:kalman_riccati_indices`, L820). Note that $L_{k, j+1}$ is independent
of row index $k$. -/
noncomputable def kalmanPredGainL (sys : LTVSystemData T nx nu ny) (j : Fin T) :
    Matrix ny nx ℝ :=
  -(sys.F j * (sys.F j)ᵀ + sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ)⁻¹ *
    (sys.C j * kalmanPredCov sys j.castSucc * (sys.A j)ᵀ)

/-- Definitional formula for `kalmanPredGainL` matching `eq:kalman_riccati_indices` (L820). -/
theorem kalmanPredGainL_def (sys : LTVSystemData T nx nu ny) (j : Fin T) :
    kalmanPredGainL sys j =
      -(sys.F j * (sys.F j)ᵀ + sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ)⁻¹ *
        (sys.C j * kalmanPredCov sys j.castSucc * (sys.A j)ᵀ) := by
  rw [kalmanPredGainL]

/-- Forward Kalman covariance step for `kalmanPredCov` in terms of `kalmanPredGainL`
(`eq:kalman_riccati_indices`, L821). -/
theorem kalmanPredCov_succ_eq_paper (sys : LTVSystemData T nx nu ny) (j : Fin T) :
    kalmanPredCov sys j.succ =
      sys.E j * (sys.E j)ᵀ + sys.A j * kalmanPredCov sys j.castSucc * (sys.A j)ᵀ +
        sys.A j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ * kalmanPredGainL sys j := by
  rw [kalmanPredCov_succ, ProbabilityTheory.kalmanCovarianceStep_def, kalmanPredGainL_def,
    add_comm (sys.F j * (sys.F j)ᵀ) _, Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg,
    add_comm (sys.E j * (sys.E j)ᵀ) _]
  simp only [Matrix.mul_assoc]

private lemma isSymm_mul_transpose_self {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    (M * Mᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of every Kalman predictor error covariance `kalmanPredCov sys j`. -/
theorem isSymm_kalmanPredCov (sys : LTVSystemData T nx nu ny) (j : Fin (T + 1)) :
    (kalmanPredCov sys j).IsSymm := by
  induction j using Fin.induction with
  | zero => rw [kalmanPredCov_zero]; exact isSymm_mul_transpose_self sys.Ξ
  | succ j ih =>
    have hS : (sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ +
        sys.F j * (sys.F j)ᵀ).IsSymm := by
      rw [Matrix.IsSymm]
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, ih.eq,
        Matrix.mul_assoc]
    rw [kalmanPredCov_succ, ProbabilityTheory.kalmanCovarianceStep_def, Matrix.IsSymm]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, ih.eq]
    rw [hS.inv.eq]
    simp only [Matrix.mul_assoc]

/-- Relationship between `(kalmanPredGainL sys j)ᵀ` and `ProbabilityTheory.kalmanFilterGain`. -/
theorem transpose_kalmanPredGainL_eq_neg_mul_kalmanFilterGain (sys : LTVSystemData T nx nu ny)
    (j : Fin T) :
    (kalmanPredGainL sys j)ᵀ =
      -(sys.A j) * ProbabilityTheory.kalmanFilterGain (sys.C j) (sys.F j * (sys.F j)ᵀ)
        (kalmanPredCov sys j.castSucc) := by
  have hsymm := isSymm_kalmanPredCov sys j.castSucc
  have hS : (sys.F j * (sys.F j)ᵀ +
      sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ).IsSymm :=
    (isSymm_mul_transpose_self (sys.F j)).add
      (by rw [Matrix.IsSymm]; simp [Matrix.transpose_mul, hsymm.eq, Matrix.mul_assoc])
  rw [kalmanPredGainL_def, ProbabilityTheory.kalmanFilterGain_def, Matrix.neg_mul,
    Matrix.transpose_neg, Matrix.transpose_mul, hS.inv.eq,
    add_comm (sys.F j * (sys.F j)ᵀ) _, Matrix.neg_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsymm.eq, Matrix.mul_assoc]

/-- Under $F_j F_j^\top \succ 0$, every `kalmanPredCov sys j` is positive semidefinite. -/
theorem posSemidef_kalmanPredCov (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef) (j : Fin (T + 1)) :
    (kalmanPredCov sys j).PosSemidef := by
  classical
  induction j using Fin.induction with
  | zero =>
    rw [kalmanPredCov_zero]; simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same sys.Ξ
  | succ j ih =>
    rw [kalmanPredCov_succ]
    refine ProbabilityTheory.posSemidef_kalmanCovarianceStep (sys.A j) (sys.C j) ih ?_ (hF j)
    simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same (sys.E j)

/-- Nonsingularity of $F_j$ suffices for $(F_j F_j^\top) \succ 0$. -/
theorem posDef_mul_transpose_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) : (M * Mᵀ).PosDef := by
  have hT : IsUnit Mᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  simpa using Matrix.PosDef.one.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hT)

/-- Exact identification of `kalmanPredCov` with `ProbabilityTheory.predictedCov` for any
matching `ℕ`-indexed extension of `sys`. -/
theorem kalmanPredCov_eq_predictedCov [DecidableEq nx] (sys : LTVSystemData T nx nu ny)
    (F G Θ : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ) (R : ℕ → Matrix ny ny ℝ)
    (h0 : G 0 * Θ 0 * (G 0)ᵀ = sys.Ξ * sys.Ξᵀ) (hF : ∀ j : Fin T, F (j.1 + 1) = sys.A j)
    (hG : ∀ j : Fin T, G (j.1 + 1) * Θ (j.1 + 1) * (G (j.1 + 1))ᵀ = sys.E j * (sys.E j)ᵀ)
    (hH : ∀ j : Fin T, H j.1 = sys.C j) (hR : ∀ j : Fin T, R j.1 = sys.F j * (sys.F j)ᵀ)
    (j : Fin (T + 1)) :
    kalmanPredCov sys j = ProbabilityTheory.predictedCov 0 F G Θ H R j.1 := by
  induction j using Fin.induction with
  | zero =>
    simp [kalmanPredCov_zero, ProbabilityTheory.predictedCov_apply,
      ProbabilityTheory.kalmanTimeUpdateCov_def, h0]
  | succ j ih =>
    rw [kalmanPredCov_succ, ih, Fin.val_succ,
      ProbabilityTheory.predictedCov_succ_eq_kalmanCovarianceStep, hF j, hG j, hH j, hR j,
      Fin.val_castSucc]

/-- Identification of `(kalmanPredGainL sys j)ᵀ` with `-sys.A j * seqKalmanGain ... j`. -/
theorem transpose_kalmanPredGainL_eq_neg_mul_seqKalmanGain [DecidableEq nx]
    (sys : LTVSystemData T nx nu ny)
    (F G Θ : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix ny nx ℝ) (R : ℕ → Matrix ny ny ℝ)
    (h0 : G 0 * Θ 0 * (G 0)ᵀ = sys.Ξ * sys.Ξᵀ) (hF : ∀ j : Fin T, F (j.1 + 1) = sys.A j)
    (hG : ∀ j : Fin T, G (j.1 + 1) * Θ (j.1 + 1) * (G (j.1 + 1))ᵀ = sys.E j * (sys.E j)ᵀ)
    (hH : ∀ j : Fin T, H j.1 = sys.C j) (hR : ∀ j : Fin T, R j.1 = sys.F j * (sys.F j)ᵀ)
    (j : Fin T) :
    (kalmanPredGainL sys j)ᵀ =
      -(sys.A j) * ProbabilityTheory.seqKalmanGain 0 F G Θ H R j.1 := by
  have hj := kalmanPredCov_eq_predictedCov sys F G Θ H R h0 hF hG hH hR j.castSucc
  rw [Fin.val_castSucc] at hj
  rw [transpose_kalmanPredGainL_eq_neg_mul_kalmanFilterGain, ProbabilityTheory.seqKalmanGain_def]
  dsimp only; rw [hH j, hR j, ← hj]

end KalmanForwardPredictor

section ControlForwardPass

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [DecidableEq nx]

private def ctrlStateBlock (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ)
    (j : Fin (T + 1)) : ℕ → Matrix nx nx ℝ
  | 0 => if j.1 = 0 then 1 else 0
  | k + 1 =>
    if k + 1 = j.1 then 1
    else if hk : k < T then
      (sys.A ⟨k, hk⟩ + sys.B ⟨k, hk⟩ * K ⟨k, hk⟩) * ctrlStateBlock sys K j k
    else 0

private lemma ctrlStateBlock_self (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ)
    (j : Fin (T + 1)) : ctrlStateBlock sys K j j.1 = 1 := by
  cases hj : j.1 <;> simp [ctrlStateBlock, hj]

private lemma ctrlStateBlock_of_lt (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ)
    {k : ℕ} {j : Fin (T + 1)} (hkj : k < j.1) : ctrlStateBlock sys K j k = 0 := by
  induction k with
  | zero => have hj0 : j.1 ≠ 0 := Nat.ne_of_gt hkj; simp [ctrlStateBlock, hj0]
  | succ m ih =>
    have hm1 : m + 1 ≠ j.1 := Nat.ne_of_lt hkj
    have ihm : ctrlStateBlock sys K j m = 0 := ih (Nat.lt_of_succ_lt hkj)
    by_cases hmT : m < T <;> simp [ctrlStateBlock, hm1, hmT, ihm]

private lemma ctrlStateBlock_succ_of_ne (sys : LTVSystemData T nx nu ny)
    (K : Fin T → Matrix nu nx ℝ) {k : Fin T} {j : Fin (T + 1)} (hkj : k.1 + 1 ≠ j.1) :
    ctrlStateBlock sys K j (k.1 + 1) =
      (sys.A k + sys.B k * K k) * ctrlStateBlock sys K j k.1 := by
  simp [ctrlStateBlock, hkj, k.isLt]

/-- Control-side state response $\bar{\mathbf{\Phi}}^{\mathrm{x}}$ via forward pass
(`eq:lyap_forward`, L829–831). -/
def ctrlStateResp (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ) :
    Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ := blkOf fun k j ↦ ctrlStateBlock sys K j k.1

/-- Control-side input response $\bar{\mathbf{\Phi}}^{\mathrm{u}}$ via forward pass
(`eq:lyap_forward`, L830). -/
def ctrlInputResp (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ) :
    Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ := blkOf fun k j ↦ K k * ctrlStateBlock sys K j k.1

@[simp]
lemma blkGet_ctrlStateResp_self (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ)
    (j : Fin (T + 1)) : blkGet (ctrlStateResp sys K) j j = 1 := by
  rw [ctrlStateResp, blkGet_blkOf, ctrlStateBlock_self]

lemma blkGet_ctrlStateResp_of_lt (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ)
    {k j : Fin (T + 1)} (hkj : k.1 < j.1) : blkGet (ctrlStateResp sys K) k j = 0 := by
  rw [ctrlStateResp, blkGet_blkOf, ctrlStateBlock_of_lt sys K hkj]

lemma blkGet_ctrlStateResp_succ (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ)
    {k : Fin T} {j : Fin (T + 1)} (hjk : j.1 ≤ k.1) :
    blkGet (ctrlStateResp sys K) k.succ j =
      (sys.A k + sys.B k * K k) * blkGet (ctrlStateResp sys K) k.castSucc j := by
  rw [ctrlStateResp, blkGet_blkOf, blkGet_blkOf, Fin.val_succ, Fin.val_castSucc]
  exact ctrlStateBlock_succ_of_ne sys K (by omega)

@[simp]
lemma blkGet_ctrlInputResp_apply (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ)
    (k : Fin T) (j : Fin (T + 1)) :
    blkGet (ctrlInputResp sys K) k j = K k * blkGet (ctrlStateResp sys K) k.castSucc j := by
  rw [ctrlInputResp, ctrlStateResp, blkGet_blkOf, blkGet_blkOf, Fin.val_castSucc]

/-- `ctrlStateResp` is block lower triangular. -/
theorem isBlockLowerTri_ctrlStateResp (sys : LTVSystemData T nx nu ny)
    (K : Fin T → Matrix nu nx ℝ) : IsBlockLowerTri (ctrlStateResp sys K) :=
  fun _ _ hkj ↦ blkGet_ctrlStateResp_of_lt sys K hkj

/-- `ctrlInputResp` is block lower triangular. -/
theorem isBlockLowerTri_ctrlInputResp (sys : LTVSystemData T nx nu ny)
    (K : Fin T → Matrix nu nx ℝ) : IsBlockLowerTri (ctrlInputResp sys K) := by
  intro k j hkj
  rw [blkGet_ctrlInputResp_apply, blkGet_ctrlStateResp_of_lt sys K hkj, Matrix.mul_zero]

/-- Left-inverse identity $(\mathbf{I} - \mathbf{Z}\mathbf{A})\bar{\mathbf{\Phi}}^{\mathrm{x}} -
\mathbf{Z}\mathbf{B}\bar{\mathbf{\Phi}}^{\mathrm{u}} = \mathbf{I}$ (`eq:bar_phi_id`,
L1041–1043). -/
theorem ctrlResp_left_inv (sys : LTVSystemData T nx nu ny) (K : Fin T → Matrix nu nx ℝ) :
    stateTransitionOp sys * ctrlStateResp sys K -
      inputShiftOp sys * ctrlInputResp sys K = 1 := by
  refine blkMatrix_ext fun k j ↦ ?_
  rw [blkGet_sub, blkGet_mul, blkGet_mul, blkGet_one]
  refine Fin.cases ?_ ?_ k
  · have h1 : ∑ r : Fin (T + 1), blkGet (stateTransitionOp sys) 0 r *
        blkGet (ctrlStateResp sys K) r j = blkGet (ctrlStateResp sys K) 0 j := by
      rw [Finset.sum_eq_single (0 : Fin (T + 1))]
      · simp [blkGet_stateTransitionOp]
      · intro r _ hr; simp [blkGet_stateTransitionOp, hr.symm]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have h2 : ∑ r : Fin T, blkGet (inputShiftOp sys) 0 r *
        blkGet (ctrlInputResp sys K) r j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [blkGet_inputShiftOp]
    rw [h1, h2, sub_zero]
    by_cases hj : (0 : Fin (T + 1)) = j
    · subst hj; simp
    · have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h.symm)
      simp [hj, ctrlStateResp, ctrlStateBlock, hj0]
  · intro m
    have h1 : ∑ r : Fin (T + 1), blkGet (stateTransitionOp sys) m.succ r *
        blkGet (ctrlStateResp sys K) r j =
        blkGet (ctrlStateResp sys K) m.succ j -
          sys.A m * blkGet (ctrlStateResp sys K) m.castSucc j := by
      have hsplit : ∀ r : Fin (T + 1),
          blkGet (stateTransitionOp sys) m.succ r * blkGet (ctrlStateResp sys K) r j =
            (if m.succ = r then 1 else 0) * blkGet (ctrlStateResp sys K) r j -
              (if hr : m.succ.1 = r.1 + 1 then sys.A ⟨r.1, by omega⟩ else 0) *
                blkGet (ctrlStateResp sys K) r j := by
        intro r; rw [blkGet_stateTransitionOp, sub_mul]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single m.succ]
        · simp
        · intro r _ hr; simp [hr.symm]
        · intro h; exact absurd (Finset.mem_univ m.succ) h
      · rw [Finset.sum_eq_single m.castSucc]
        · simp
        · intro r _ hr; have hne : m.1 ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm); simp [hne]
        · intro h; exact absurd (Finset.mem_univ m.castSucc) h
    have h2 : ∑ r : Fin T, blkGet (inputShiftOp sys) m.succ r *
        blkGet (ctrlInputResp sys K) r j =
        sys.B m * (K m * blkGet (ctrlStateResp sys K) m.castSucc j) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hr; have hne : m.1 ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm); simp [hne]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [h1, h2]
    by_cases hmj : m.succ = j
    · subst hmj; simp [blkGet_ctrlStateResp_of_lt sys K (by simp : m.castSucc.1 < m.succ.1)]
    · have hne : m.1 + 1 ≠ j.1 := fun heq ↦ hmj (Fin.ext heq)
      have hstep : blkGet (ctrlStateResp sys K) m.succ j =
          (sys.A m + sys.B m * K m) * blkGet (ctrlStateResp sys K) m.castSucc j := by
        rw [ctrlStateResp, blkGet_blkOf, blkGet_blkOf, Fin.val_succ, Fin.val_castSucc]
        exact ctrlStateBlock_succ_of_ne sys K hne
      rw [hstep, Matrix.add_mul, Matrix.mul_assoc, ite_eq_right_iff.mpr (fun h ↦ absurd h hmj)]
      abel

end ControlForwardPass

section ObserverBackwardPass

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx]

private def obsStateByDist (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ)
    (k : Fin (T + 1)) : ℕ → Matrix nx nx ℝ
  | 0 => 1
  | d + 1 =>
    if h : k.1 - (d + 1) < T then
      obsStateByDist sys L k d *
        (sys.A ⟨k.1 - (d + 1), h⟩ + (L ⟨k.1 - (d + 1), h⟩)ᵀ * sys.C ⟨k.1 - (d + 1), h⟩)
    else 0

private def obsStateBlock (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ)
    (k : Fin (T + 1)) (j : ℕ) : Matrix nx nx ℝ :=
  if j ≤ k.1 then obsStateByDist sys L k (k.1 - j) else 0

/-- Repaired observer-side state response $\hat{\mathbf{\Phi}}^{\mathrm{x}}$ (`eq:riccati_obs`
repaired): $\hat{\Phi}^{\mathrm{x}}_{k,k} = I$ and
$\hat{\Phi}^{\mathrm{x}}_{k,j} = \hat{\Phi}^{\mathrm{x}}_{k,j+1} A_j +
\hat{\Phi}^{\mathrm{y}}_{k,j} C_j$ for $j < k$. -/
def obsStateResp (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ) :
    Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ := blkOf fun k j ↦ obsStateBlock sys L k j.1

/-- Repaired strictly causal observer measurement response $\hat{\mathbf{\Phi}}^{\mathrm{y}}$
(`eq:riccati_obs` repaired): $\hat{\Phi}^{\mathrm{y}}_{k,j} = \hat{\Phi}^{\mathrm{x}}_{k,j+1}
L_{j+1}^\top$ for $j < k$ and $0$ for $j \ge k$. -/
def obsMeasResp (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ) :
    Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ :=
  blkOf fun k j ↦ if j.1 < k.1 then obsStateBlock sys L k j.succ.1 * (L j)ᵀ else 0

@[simp]
lemma blkGet_obsStateResp_self (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ)
    (k : Fin (T + 1)) : blkGet (obsStateResp sys L) k k = 1 := by
  simp [obsStateResp, obsStateBlock, obsStateByDist]

lemma blkGet_obsStateResp_of_lt (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ)
    {k j : Fin (T + 1)} (hkj : k.1 < j.1) : blkGet (obsStateResp sys L) k j = 0 := by
  have hnot : ¬ (j ≤ k) := not_le_of_gt hkj
  simp [obsStateResp, obsStateBlock, hnot]

lemma blkGet_obsMeasResp_of_le (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ)
    {k : Fin (T + 1)} {j : Fin T} (hkj : k.1 ≤ j.1) : blkGet (obsMeasResp sys L) k j = 0 := by
  simp [obsMeasResp, Nat.not_lt.mpr hkj]

lemma blkGet_obsMeasResp_of_lt (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ)
    {k : Fin (T + 1)} {j : Fin T} (hjk : j.1 < k.1) :
    blkGet (obsMeasResp sys L) k j = blkGet (obsStateResp sys L) k j.succ * (L j)ᵀ := by
  simp [obsMeasResp, obsStateResp, hjk]

lemma blkGet_obsStateResp_castSucc_of_lt (sys : LTVSystemData T nx nu ny)
    (L : Fin T → Matrix ny nx ℝ) {k : Fin (T + 1)} {j : Fin T} (hjk : j.1 < k.1) :
    blkGet (obsStateResp sys L) k j.castSucc =
      blkGet (obsStateResp sys L) k j.succ * sys.A j +
        blkGet (obsMeasResp sys L) k j * sys.C j := by
  have hle1 : j.castSucc.1 ≤ k.1 := by rw [Fin.val_castSucc]; omega
  have hle2 : j.succ.1 ≤ k.1 := by rw [Fin.val_succ]; omega
  have hsub : k.1 - j.castSucc.1 = (k.1 - j.succ.1) + 1 := by
    rw [Fin.val_castSucc, Fin.val_succ]; omega
  have hj_lt : k.1 - (k.1 - j.succ.1 + 1) < T := by rw [Fin.val_succ]; omega
  have hj_fin : (⟨k.1 - (k.1 - j.succ.1 + 1), hj_lt⟩ : Fin T) = j :=
    Fin.ext (by dsimp only; rw [Fin.val_succ]; omega)
  rw [blkGet_obsMeasResp_of_lt sys L hjk]
  simp only [obsStateResp, blkGet_blkOf, obsStateBlock, hle1, hle2, ↓reduceIte, hsub,
    obsStateByDist, hj_lt, ↓reduceDIte, hj_fin]
  rw [Matrix.mul_add, Matrix.mul_assoc]

/-- `obsStateResp` is block lower triangular. -/
theorem isBlockLowerTri_obsStateResp (sys : LTVSystemData T nx nu ny)
    (L : Fin T → Matrix ny nx ℝ) : IsBlockLowerTri (obsStateResp sys L) :=
  fun _ _ hkj ↦ blkGet_obsStateResp_of_lt sys L hkj

/-- `obsMeasResp` is strictly block lower triangular. -/
theorem isStrictBlockLowerTri_obsMeasResp (sys : LTVSystemData T nx nu ny)
    (L : Fin T → Matrix ny nx ℝ) : IsStrictBlockLowerTri (obsMeasResp sys L) :=
  fun _ _ hkj ↦ blkGet_obsMeasResp_of_le sys L hkj

/-- Right-inverse identity $\hat{\mathbf{\Phi}}^{\mathrm{x}}(\mathbf{I} - \mathbf{Z}\mathbf{A}) -
\hat{\mathbf{\Phi}}^{\mathrm{y}}\mathbf{Z}\mathbf{C} = \mathbf{I}$ (`eq:hat_phi_id`,
L1046–1048). -/
theorem obsResp_right_inv (sys : LTVSystemData T nx nu ny) (L : Fin T → Matrix ny nx ℝ) :
    obsStateResp sys L * stateTransitionOp sys - obsMeasResp sys L * obsShiftOp sys = 1 := by
  refine blkMatrix_ext fun k j ↦ ?_
  rw [blkGet_sub, blkGet_mul, blkGet_mul, blkGet_one]
  refine Fin.lastCases ?_ ?_ j
  · have h1 : ∑ r : Fin (T + 1), blkGet (obsStateResp sys L) k r *
        blkGet (stateTransitionOp sys) r (Fin.last T) =
        blkGet (obsStateResp sys L) k (Fin.last T) := by
      rw [Finset.sum_eq_single (Fin.last T)]
      · have hnot : (Fin.last T).1 ≠ (Fin.last T).1 + 1 := by rw [Fin.val_last]; omega
        rw [blkGet_stateTransitionOp, dite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_zero, Matrix.mul_one]
      · intro r _ hr
        have hnot : r.1 ≠ (Fin.last T).1 + 1 := by rw [Fin.val_last]; omega
        rw [blkGet_stateTransitionOp, dite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hr), sub_self, Matrix.mul_zero]
      · intro h; exact absurd (Finset.mem_univ (Fin.last T)) h
    have h2 : ∑ r : Fin T, blkGet (obsMeasResp sys L) k r *
        blkGet (obsShiftOp sys) r (Fin.last T) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [blkGet_obsShiftOp, Nat.ne_of_lt r.isLt]
    rw [h1, h2, sub_zero]
    by_cases hk : k = Fin.last T
    · subst hk; simp
    · have hk_lt : k.1 < (Fin.last T).1 :=
        lt_of_le_of_ne (Fin.is_le k) (fun h ↦ hk (Fin.ext h))
      simp [hk, blkGet_obsStateResp_of_lt sys L hk_lt]
  · intro m
    have h1 : ∑ r : Fin (T + 1), blkGet (obsStateResp sys L) k r *
        blkGet (stateTransitionOp sys) r m.castSucc =
        blkGet (obsStateResp sys L) k m.castSucc -
          blkGet (obsStateResp sys L) k m.succ * sys.A m := by
      have hsplit : ∀ r : Fin (T + 1),
          blkGet (obsStateResp sys L) k r * blkGet (stateTransitionOp sys) r m.castSucc =
            blkGet (obsStateResp sys L) k r * (if r = m.castSucc then 1 else 0) -
              blkGet (obsStateResp sys L) k r *
                (if hr : r.1 = m.castSucc.1 + 1 then sys.A ⟨m.castSucc.1, by omega⟩ else 0) :=
        fun r ↦ by rw [blkGet_stateTransitionOp, mul_sub]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single m.castSucc]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ m.castSucc) h
      · rw [Finset.sum_eq_single m.succ]
        · simp
        · intro r _ hr
          have hne : r.1 ≠ m.1 + 1 := fun heq ↦ hr (Fin.ext (by simpa [Fin.val_succ] using heq))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ m.succ) h
    have h2 : ∑ r : Fin T, blkGet (obsMeasResp sys L) k r *
        blkGet (obsShiftOp sys) r m.castSucc = blkGet (obsMeasResp sys L) k m * sys.C m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hr; have hne : r.1 ≠ m.1 := fun heq ↦ hr (Fin.ext heq); simp [hne]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [h1, h2]
    rcases lt_trichotomy k.1 m.1 with hkm | hkm | hmk
    · have hkne : k ≠ m.castSucc := fun h ↦ Nat.ne_of_lt hkm (congrArg Fin.val h)
      rw [blkGet_obsStateResp_of_lt sys L hkm,
        blkGet_obsStateResp_of_lt sys L (Nat.lt_trans hkm (by simp)),
        blkGet_obsMeasResp_of_le sys L (Nat.le_of_lt hkm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkne)]
      simp
    · have hkeq : k = m.castSucc := Fin.ext hkm
      subst hkeq
      rw [blkGet_obsStateResp_self,
        blkGet_obsStateResp_of_lt sys L (by simp : m.castSucc.1 < m.succ.1),
        blkGet_obsMeasResp_of_le sys L le_rfl]
      simp
    · have hkne : k ≠ m.castSucc := fun h ↦ Nat.ne_of_gt hmk (congrArg Fin.val h)
      rw [blkGet_obsStateResp_castSucc_of_lt sys L hmk,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkne)]
      abel

end ObserverBackwardPass

section AssemblyAndFeasibility

section AssemblyDefs

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [DecidableEq nx]

/-- Double-Riccati assembly of output-feedback SLS closed-loop responses from controller
$(\bar{\mathbf{\Phi}}^{\mathrm{x}}, \bar{\mathbf{\Phi}}^{\mathrm{u}})$ and observer
$(\hat{\mathbf{\Phi}}^{\mathrm{x}}, \hat{\mathbf{\Phi}}^{\mathrm{y}})$
(`eq:slp_fast_1`–`eq:slp_fast_4`, L845–859). -/
def assembleDoubleRiccatiResponse (sys : LTVSystemData T nx nu ny)
    (Φbx Φhx : Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ)
    (Φbu : Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ)
    (Φhy : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ) : SLSResponse T nx nu ny where
  Φxw := Φbx + Φhx - Φbx * stateTransitionOp sys * Φhx
  Φuw := Φbu * (1 - stateTransitionOp sys * Φhx)
  Φxe := Φhy - Φbx * stateTransitionOp sys * Φhy
  Φue := -(Φbu * stateTransitionOp sys * Φhy)

@[simp]
lemma assembleDoubleRiccatiResponse_Φxw (sys : LTVSystemData T nx nu ny)
    (Φbx Φhx : Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ)
    (Φbu : Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ)
    (Φhy : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ) :
    (assembleDoubleRiccatiResponse sys Φbx Φhx Φbu Φhy).Φxw =
      Φbx + Φhx - Φbx * stateTransitionOp sys * Φhx := by rw [assembleDoubleRiccatiResponse]

@[simp]
lemma assembleDoubleRiccatiResponse_Φuw (sys : LTVSystemData T nx nu ny)
    (Φbx Φhx : Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ)
    (Φbu : Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ)
    (Φhy : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ) :
    (assembleDoubleRiccatiResponse sys Φbx Φhx Φbu Φhy).Φuw =
      Φbu * (1 - stateTransitionOp sys * Φhx) := by rw [assembleDoubleRiccatiResponse]

@[simp]
lemma assembleDoubleRiccatiResponse_Φxe (sys : LTVSystemData T nx nu ny)
    (Φbx Φhx : Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ)
    (Φbu : Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ)
    (Φhy : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ) :
    (assembleDoubleRiccatiResponse sys Φbx Φhx Φbu Φhy).Φxe =
      Φhy - Φbx * stateTransitionOp sys * Φhy := by rw [assembleDoubleRiccatiResponse]

@[simp]
lemma assembleDoubleRiccatiResponse_Φue (sys : LTVSystemData T nx nu ny)
    (Φbx Φhx : Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ)
    (Φbu : Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ)
    (Φhy : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ) :
    (assembleDoubleRiccatiResponse sys Φbx Φhx Φbu Φhy).Φue =
      -(Φbu * stateTransitionOp sys * Φhy) := by rw [assembleDoubleRiccatiResponse]

/-- Closure of block-lower-triangular and strictly-block-lower-triangular causality under
`assembleDoubleRiccatiResponse` (`appA_proof_SLP`, L1096). -/
theorem isCausalSLSResponse_assembleDoubleRiccatiResponse (sys : LTVSystemData T nx nu ny)
    {Φbx Φhx : Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ}
    {Φbu : Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ}
    {Φhy : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ}
    (hbx : IsBlockLowerTri Φbx) (hbu : IsBlockLowerTri Φbu)
    (hhx : IsBlockLowerTri Φhx) (hhy : IsStrictBlockLowerTri Φhy) :
    IsCausalSLSResponse (assembleDoubleRiccatiResponse sys Φbx Φhx Φbu Φhy) := by
  have hM : IsBlockLowerTri (stateTransitionOp sys) := isBlockLowerTri_stateTransitionOp sys
  exact ⟨(hbx.add hhx).sub ((hbx.mul hM).mul hhx),
    hbu.mul (isBlockLowerTri_one.sub (hM.mul hhx)),
    hhy.sub ((hbx.mul hM).mul_isStrictBlockLowerTri hhy),
    ((hbu.mul hM).mul_isStrictBlockLowerTri hhy).neg⟩

end AssemblyDefs

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]

/-- Verification of all four affine SLP feasibility constraints `SatisfiesSLPConstraints` for
`assembleDoubleRiccatiResponse` (`appA_proof_SLP`, L1052–1095). -/
theorem satisfiesSLPConstraints_assembleDoubleRiccatiResponse (sys : LTVSystemData T nx nu ny)
    {Φbx Φhx : Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ}
    {Φbu : Matrix (Fin T × nu) (Fin (T + 1) × nx) ℝ}
    {Φhy : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ}
    (hbar : stateTransitionOp sys * Φbx - inputShiftOp sys * Φbu = 1)
    (hhat : Φhx * stateTransitionOp sys - Φhy * obsShiftOp sys = 1) :
    SatisfiesSLPConstraints sys (assembleDoubleRiccatiResponse sys Φbx Φhx Φbu Φhy) := by
  set M := stateTransitionOp sys; set ZB := inputShiftOp sys; set ZC := obsShiftOp sys
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      M * (Φbx + Φhx - Φbx * M * Φhx) - ZB * (Φbu * (1 - M * Φhx))
          = (M * Φbx - ZB * Φbu) + M * Φhx - (M * Φbx - ZB * Φbu) * (M * Φhx) := by
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      _ = 1 + M * Φhx - M * Φhx := by rw [hbar, Matrix.one_mul]
      _ = 1 := add_sub_cancel_right 1 (M * Φhx)
  · calc
      M * (Φhy - Φbx * M * Φhy) - ZB * (-(Φbu * M * Φhy))
          = M * Φhy - (M * Φbx - ZB * Φbu) * (M * Φhy) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
      _ = M * Φhy - M * Φhy := by rw [hbar, Matrix.one_mul]
      _ = 0 := sub_self (M * Φhy)
  · calc
      (Φbx + Φhx - Φbx * M * Φhx) * M - (Φhy - Φbx * M * Φhy) * ZC
          = Φbx * M + (Φhx * M - Φhy * ZC) - Φbx * M * (Φhx * M - Φhy * ZC) := by
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = Φbx * M + 1 - Φbx * M := by rw [hhat, Matrix.mul_one]
      _ = 1 := by rw [add_sub_cancel_left]
  · calc
      (Φbu * (1 - M * Φhx)) * M - (-(Φbu * M * Φhy)) * ZC
          = Φbu * M - Φbu * M * (Φhx * M - Φhy * ZC) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc]
        abel
      _ = Φbu * M - Φbu * M := by rw [hhat, Matrix.mul_one]
      _ = 0 := sub_self (Φbu * M)

/-- The double-Riccati output-feedback SLS response constructed from backward LQR gains
`lqrBackGainK` and forward Kalman predictor gains `kalmanPredGainL` (`prop:riccati`,
`eq:slp_fast`). -/
noncomputable def doubleRiccatiSLSResponse [DecidableEq nu] [DecidableEq ny]
    (sys : LTVSystemData T nx nu ny) (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    SLSResponse T nx nu ny :=
  assembleDoubleRiccatiResponse sys
    (ctrlStateResp sys (lqrBackGainK sys Q P R)) (obsStateResp sys (kalmanPredGainL sys))
    (ctrlInputResp sys (lqrBackGainK sys Q P R)) (obsMeasResp sys (kalmanPredGainL sys))

/-- Definitional expansion of `doubleRiccatiSLSResponse`. -/
theorem doubleRiccatiSLSResponse_def [DecidableEq nu] [DecidableEq ny]
    (sys : LTVSystemData T nx nu ny) (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    doubleRiccatiSLSResponse sys Q P R =
      assembleDoubleRiccatiResponse sys
        (ctrlStateResp sys (lqrBackGainK sys Q P R)) (obsStateResp sys (kalmanPredGainL sys))
        (ctrlInputResp sys (lqrBackGainK sys Q P R)) (obsMeasResp sys (kalmanPredGainL sys)) := by
  rw [doubleRiccatiSLSResponse]

/-- The double-Riccati SLS response satisfies one-step delayed causality `IsCausalSLSResponse`
(`appA_proof_SLP`, L1096). -/
theorem isCausalSLSResponse_doubleRiccatiSLSResponse [DecidableEq nu] [DecidableEq ny]
    (sys : LTVSystemData T nx nu ny) (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    IsCausalSLSResponse (doubleRiccatiSLSResponse sys Q P R) :=
  isCausalSLSResponse_assembleDoubleRiccatiResponse sys
    (isBlockLowerTri_ctrlStateResp sys (lqrBackGainK sys Q P R))
    (isBlockLowerTri_ctrlInputResp sys (lqrBackGainK sys Q P R))
    (isBlockLowerTri_obsStateResp sys (kalmanPredGainL sys))
    (isStrictBlockLowerTri_obsMeasResp sys (kalmanPredGainL sys))

/-- The double-Riccati SLS response satisfies all four affine SLP feasibility equations
`SatisfiesSLPConstraints` (`appA_proof_SLP`, Feasibility, L1037–1097). -/
theorem satisfiesSLPConstraints_doubleRiccatiSLSResponse [DecidableEq nu] [DecidableEq ny]
    (sys : LTVSystemData T nx nu ny) (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) :
    SatisfiesSLPConstraints sys (doubleRiccatiSLSResponse sys Q P R) :=
  satisfiesSLPConstraints_assembleDoubleRiccatiResponse sys
    (ctrlResp_left_inv sys (lqrBackGainK sys Q P R))
    (obsResp_right_inv sys (kalmanPredGainL sys))

end AssemblyAndFeasibility

section ErrataCounterexampleAndNonVacuity

private def twoDimIdSys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2) :=
  { A := fun _ ↦ 1, B := fun _ ↦ 1, C := fun _ ↦ 1, Ξ := 1, E := fun _ ↦ 1, F := fun _ ↦ 1 }

private lemma kalmanPredGainL_twoDimIdSys_zero :
    kalmanPredGainL twoDimIdSys 0 = -((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h0 : kalmanPredCov twoDimIdSys (0 : Fin 2).castSucc = 1 := by
    change kalmanPredCov twoDimIdSys 0 = 1; simp [twoDimIdSys]
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  have hsum : twoDimIdSys.F 0 * (twoDimIdSys.F 0)ᵀ +
      twoDimIdSys.C 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (twoDimIdSys.C 0)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [twoDimIdSys, two_smul]
  rw [kalmanPredGainL_def, h0, hsum, hinv]; simp [twoDimIdSys]

/-- Counterexample for `eq:riccati_obs` (L839): there exists a well-posed `T = 2`, 2D LTV
system `sys` (`Ξ Ξᵀ ≻ 0`, `F_j F_jᵀ ≻ 0`) such that (1) any strictly causal `(Φhx, Φhy)`
following the literal index pattern $\hat{\Phi}^{\mathrm{x}}_{k,j} =
\hat{\Phi}^{\mathrm{x}}_{k,j+1} A_j + \hat{\Phi}^{\mathrm{y}}_{k,j+1} C_j$,
$\hat{\Phi}^{\mathrm{y}}_{k,j} = \hat{\Phi}^{\mathrm{x}}_{k,j} L_{j+1}^\top$ ($j < k$) fails
`eq:hat_phi_id`; and (2) evaluating $\hat{\Phi}^{\mathrm{y}}_{0,0} =
\hat{\Phi}^{\mathrm{x}}_{0,0} L_1^\top$ violates both strict causality and `eq:hat_phi_id`. -/
theorem riccati_obs_literal_index_shift_fails :
    ∃ sys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2),
      (sys.Ξ * sys.Ξᵀ).PosDef ∧ (∀ j : Fin 2, (sys.F j * (sys.F j)ᵀ).PosDef) ∧
      (∀ (Φhx : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ)
         (Φhy : Matrix (Fin 3 × Fin 2) (Fin 2 × Fin 2) ℝ),
        IsBlockLowerTri Φhx → IsStrictBlockLowerTri Φhy → (∀ k : Fin 3, blkGet Φhx k k = 1) →
        (∀ (k : Fin 3) (j : Fin 2), j.1 < k.1 →
          blkGet Φhx k j.castSucc = blkGet Φhx k j.succ * sys.A j +
            (if hj : j.1 + 1 < 2 then blkGet Φhy k ⟨j.1 + 1, hj⟩ else 0) * sys.C j) →
        (∀ (k : Fin 3) (j : Fin 2), j.1 < k.1 →
          blkGet Φhy k j = blkGet Φhx k j.castSucc * (kalmanPredGainL sys j)ᵀ) →
        Φhx * stateTransitionOp sys - Φhy * obsShiftOp sys ≠ 1) ∧
      (∀ (Φhx : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ)
         (Φhy : Matrix (Fin 3 × Fin 2) (Fin 2 × Fin 2) ℝ),
        IsBlockLowerTri Φhx → blkGet Φhx 0 0 = 1 →
        blkGet Φhy 0 0 = blkGet Φhx 0 0 * (kalmanPredGainL sys 0)ᵀ →
        ¬ IsStrictBlockLowerTri Φhy ∧
          Φhx * stateTransitionOp sys - Φhy * obsShiftOp sys ≠ 1) := by
  refine ⟨twoDimIdSys, by simpa [twoDimIdSys] using Matrix.PosDef.one,
    fun _ ↦ by simpa [twoDimIdSys] using Matrix.PosDef.one, ?_, ?_⟩
  · intro Φhx Φhy _ hhy_strict hdiag hrec_x hrec_y heq
    have hblk := congrArg (fun M ↦ blkGet M (1 : Fin 3) (0 : Fin 3)) heq
    rw [blkGet_sub, blkGet_mul, blkGet_mul, blkGet_one, Fin.sum_univ_three, Fin.sum_univ_two]
      at hblk
    have hsum1 : blkGet Φhx 1 0 * blkGet (stateTransitionOp twoDimIdSys) 0 0 +
        blkGet Φhx 1 1 * blkGet (stateTransitionOp twoDimIdSys) 1 0 +
        blkGet Φhx 1 2 * blkGet (stateTransitionOp twoDimIdSys) 2 0 = blkGet Φhx 1 0 - 1 := by
      simp [blkGet_stateTransitionOp, twoDimIdSys, hdiag 1, ← sub_eq_add_neg]
    have hsum2 : blkGet Φhy 1 0 * blkGet (obsShiftOp twoDimIdSys) 0 0 +
        blkGet Φhy 1 1 * blkGet (obsShiftOp twoDimIdSys) 1 0 = blkGet Φhy 1 0 := by
      simp [blkGet_obsShiftOp, twoDimIdSys]
    have hx10 : blkGet Φhx 1 0 = 1 := by
      have h := hrec_x 1 0 (by decide)
      have hstrict11 : blkGet Φhy 1 1 = 0 := hhy_strict 1 1 le_rfl
      simpa [twoDimIdSys, hdiag 1, hstrict11] using h
    have hy10 : blkGet Φhy 1 0 = -((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      have h := hrec_y 1 0 (by decide)
      change blkGet Φhy 1 0 = blkGet Φhx 1 0 * (kalmanPredGainL twoDimIdSys 0)ᵀ at h
      rw [h, hx10, Matrix.one_mul, kalmanPredGainL_twoDimIdSys_zero]; simp
    rw [hsum1, hsum2, hx10, hy10] at hblk
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hblk
    norm_num at h00
  · intro Φhx Φhy hhx_tri hdiag0 hrec_y0
    refine ⟨fun hstrict ↦ ?_, fun heq ↦ ?_⟩
    · have h0 := hstrict (0 : Fin 3) (0 : Fin 2) le_rfl
      rw [hrec_y0, hdiag0, Matrix.one_mul, kalmanPredGainL_twoDimIdSys_zero] at h0
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
      norm_num at h00
    · have hblk := congrArg (fun M ↦ blkGet M (0 : Fin 3) (0 : Fin 3)) heq
      rw [blkGet_sub, blkGet_mul, blkGet_mul, blkGet_one, Fin.sum_univ_three, Fin.sum_univ_two]
        at hblk
      have h01 : blkGet Φhx 0 1 = 0 := hhx_tri 0 1 (by decide)
      have hsum1 : blkGet Φhx 0 0 * blkGet (stateTransitionOp twoDimIdSys) 0 0 +
          blkGet Φhx 0 1 * blkGet (stateTransitionOp twoDimIdSys) 1 0 +
          blkGet Φhx 0 2 * blkGet (stateTransitionOp twoDimIdSys) 2 0 = 1 := by
        simp [blkGet_stateTransitionOp, twoDimIdSys, hdiag0, h01]
      have hsum2 : blkGet Φhy 0 0 * blkGet (obsShiftOp twoDimIdSys) 0 0 +
          blkGet Φhy 0 1 * blkGet (obsShiftOp twoDimIdSys) 1 0 =
          -((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        have hy00 : blkGet Φhy 0 0 = -((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
          rw [hrec_y0, hdiag0, Matrix.one_mul, kalmanPredGainL_twoDimIdSys_zero]; simp
        simp [blkGet_obsShiftOp, twoDimIdSys, hy00]
      rw [hsum1, hsum2] at hblk
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hblk
      norm_num at h00

private def coupledUnipotent : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private def coupledUnipotentInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => 1

private lemma isUnit_coupledUnipotent : IsUnit coupledUnipotent := by
  have h1 : coupledUnipotent * coupledUnipotentInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coupledUnipotent, coupledUnipotentInv, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : coupledUnipotentInv * coupledUnipotent = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coupledUnipotent, coupledUnipotentInv, Matrix.mul_apply, Fin.sum_univ_two]
  exact (⟨coupledUnipotent, coupledUnipotentInv, h1, h2⟩ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ).isUnit

private def coupledSPD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1

private lemma posDef_coupledSPD : coupledSPD.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledSPD], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ coupledSPD *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, coupledSPD,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Positive non-vacuity witness on `T = 2`, `nx = nu = ny = Fin 2`: there exists a coupled
non-diagonal LTV system and coupled positive-definite cost matrices `(Q, P, R)` whose backward
LQR Riccati iterates, forward Kalman predictor covariances, and double-Riccati response satisfy
positivity, `IsCausalSLSResponse`, `SatisfiesSLPConstraints`, and `Φ.Φxw ≠ 1`. -/
theorem exists_coupled_doubleRiccati_feasible_fin_two :
    ∃ (sys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2)) (Q P R : Matrix (Fin 2) (Fin 2) ℝ),
      Q.PosDef ∧ P.PosDef ∧ R.PosDef ∧ (∀ j : Fin 2, (sys.F j * (sys.F j)ᵀ).PosDef) ∧
      sys.A 0 0 1 ≠ 0 ∧ sys.B 0 0 1 ≠ 0 ∧ sys.C 0 0 1 ≠ 0 ∧
      Q 0 1 ≠ 0 ∧ P 0 1 ≠ 0 ∧ R 0 1 ≠ 0 ∧
      (∀ k : Fin 3, (lqrBackRiccatiS sys Q P R k).PosSemidef) ∧
      (∀ j : Fin 3, (kalmanPredCov sys j).PosSemidef) ∧
      IsCausalSLSResponse (doubleRiccatiSLSResponse sys Q P R) ∧
      SatisfiesSLPConstraints sys (doubleRiccatiSLSResponse sys Q P R) ∧
      (doubleRiccatiSLSResponse sys Q P R).Φxw ≠ 1 := by
  let sys : LTVSystemData 2 (Fin 2) (Fin 2) (Fin 2) :=
    { A := fun _ ↦ coupledUnipotent, B := fun _ ↦ coupledUnipotent,
      C := fun _ ↦ coupledUnipotent, Ξ := coupledUnipotent,
      E := fun _ ↦ coupledUnipotent, F := fun _ ↦ coupledUnipotent }
  have hF : ∀ j : Fin 2, (sys.F j * (sys.F j)ᵀ).PosDef :=
    fun _ ↦ posDef_mul_transpose_of_isUnit isUnit_coupledUnipotent
  let Φ := doubleRiccatiSLSResponse sys coupledSPD coupledSPD coupledSPD
  have hΦ_ne_one : Φ.Φxw ≠ 1 := by
    intro h1
    have hblk := congrArg (fun M ↦ blkGet M (1 : Fin 3) (0 : Fin 3)) h1
    have hobs10 : blkGet (obsStateResp sys (kalmanPredGainL sys)) 1 0 =
        sys.A 0 + (kalmanPredGainL sys 0)ᵀ * sys.C 0 := by
      have h := blkGet_obsStateResp_castSucc_of_lt sys (kalmanPredGainL sys)
        (k := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide)
      have hm := blkGet_obsMeasResp_of_lt sys (kalmanPredGainL sys)
        (k := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide)
      change blkGet (obsStateResp sys (kalmanPredGainL sys)) 1 0 =
        blkGet (obsStateResp sys (kalmanPredGainL sys)) 1 1 * sys.A 0 +
          blkGet (obsMeasResp sys (kalmanPredGainL sys)) 1 0 * sys.C 0 at h
      change blkGet (obsMeasResp sys (kalmanPredGainL sys)) 1 0 =
        blkGet (obsStateResp sys (kalmanPredGainL sys)) 1 1 * (kalmanPredGainL sys 0)ᵀ at hm
      rw [blkGet_obsStateResp_self, Matrix.one_mul] at h hm; rw [h, hm]
    have hmul10 : blkGet (ctrlStateResp sys (lqrBackGainK sys coupledSPD coupledSPD coupledSPD) *
        stateTransitionOp sys * obsStateResp sys (kalmanPredGainL sys)) 1 0 =
        blkGet (ctrlStateResp sys (lqrBackGainK sys coupledSPD coupledSPD coupledSPD)) 1 0 +
          (kalmanPredGainL sys 0)ᵀ * sys.C 0 := by
      rw [Matrix.mul_assoc, blkGet_mul, Fin.sum_univ_three]
      set Φbx := ctrlStateResp sys (lqrBackGainK sys coupledSPD coupledSPD coupledSPD)
      set Φhx := obsStateResp sys (kalmanPredGainL sys)
      have hbx0 : blkGet Φbx 1 2 = 0 := blkGet_ctrlStateResp_of_lt sys _ (by decide)
      have hbx1 : blkGet Φbx 1 1 = 1 := blkGet_ctrlStateResp_self sys _ 1
      have hhx00 : blkGet Φhx 0 0 = 1 := blkGet_obsStateResp_self sys _ 0
      have hM0 : blkGet (stateTransitionOp sys * Φhx) 0 0 = 1 := by
        rw [blkGet_mul, Fin.sum_univ_three]; simp [blkGet_stateTransitionOp, hhx00]
      have hM1 : blkGet (stateTransitionOp sys * Φhx) 1 0 = (kalmanPredGainL sys 0)ᵀ * sys.C 0 := by
        rw [blkGet_mul, Fin.sum_univ_three]
        simp only [blkGet_stateTransitionOp, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Fin.val_zero, Fin.val_one, Nat.reduceAdd, ↓reduceDIte, sub_zero, zero_sub,
          Fin.val_two, OfNat.one_ne_ofNat, Matrix.zero_mul, add_zero, Matrix.neg_mul,
          Matrix.one_mul, hobs10]
        rw [hhx00, Matrix.mul_one]; abel
      rw [hbx0, hbx1, hM0, hM1, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, add_zero]
    have hΦ10 : blkGet Φ.Φxw 1 0 = sys.A 0 := by
      dsimp only [Φ]
      rw [doubleRiccatiSLSResponse_def, assembleDoubleRiccatiResponse_Φxw, blkGet_sub, blkGet_add,
        hmul10, hobs10]
      abel
    rw [hΦ10, blkGet_one, ite_eq_right_iff.mpr (by decide)] at hblk
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hblk
    simp [sys, coupledUnipotent] at h01
  exact ⟨sys, coupledSPD, coupledSPD, coupledSPD, posDef_coupledSPD, posDef_coupledSPD,
    posDef_coupledSPD, hF, by simp [sys, coupledUnipotent], by simp [sys, coupledUnipotent],
    by simp [sys, coupledUnipotent], by simp [coupledSPD], by simp [coupledSPD],
    by simp [coupledSPD],
    fun k ↦ posSemidef_lqrBackRiccatiS sys posDef_coupledSPD.posSemidef
      posDef_coupledSPD.posSemidef posDef_coupledSPD k,
    fun j ↦ posSemidef_kalmanPredCov sys hF j,
    isCausalSLSResponse_doubleRiccatiSLSResponse sys coupledSPD coupledSPD coupledSPD,
    satisfiesSLPConstraints_doubleRiccatiSLSResponse sys coupledSPD coupledSPD coupledSPD,
    hΦ_ne_one⟩

end ErrataCounterexampleAndNonVacuity

end

end Papers.arxiv_2604_24894
