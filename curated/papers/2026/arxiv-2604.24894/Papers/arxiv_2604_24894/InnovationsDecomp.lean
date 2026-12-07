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
public import Papers.arxiv_2604_24894.SystemLevelParam
public import Papers.arxiv_2604_24894.RiccatiFeasibility

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kalman Innovation Orthogonalization & LQG Cost Decomposition (`arXiv:2604.24894v1`)

Kalman innovation orthogonalization (`eq:quad_split`), exact innovation representation of any
causal SLP-feasible closed-loop response, and additive LQG objective separation
(`eq:cost_decomposition`) for Proposition 4 (`prop:riccati`).

## Main declarations

- `innovCovBlock`, `posDef_innovCovBlock`, `innovGainOp`,
  `obsMeasResp_eq_neg_obsStateResp_mul_innovGainOp`, `innov_error_dynamics_identity`: innovation
  covariance blocks $S_{\nu, j} = F_j F_j^\top + C_j \Pi_j C_j^\top$ and innovation injection
  operator $\mathbf{L}_{\mathrm{op}}$.
- `estErrorProcResp`, `estErrorMeasResp`, `innovProcResp`, `innovMeasResp`,
  `estErrorCov_diag_eq_kalmanPredCov`, `innov_estError_crossCov_eq_zero`, `innovCov_blkGet`:
  orthogonal innovation-error cross-covariance splitting (`eq:quad_split`).
- `innovStateGain`, `innovInputGain`, `slpResponse_eq_innov_decomp`,
  `trajectory_eq_innov_add_estError`, `ctrlInnovCost`, `obsErrorCost`,
  `lqgObjectiveCost_eq_ctrlInnovCost_add_obsErrorCost`: exact LQG cost decomposition into
  innovation control cost plus Kalman estimation error cost (`eq:cost_decomposition`).

## Source correspondence

- `main_arxiv.tex`, Section IV (`eq:lqg`, L442–477), Section VI-A
  (`prop:riccati`, `eq:riccati`–`eq:slp_fast`, L804–864), and Appendix B (`appA_proof_SLP`,
  `eq:quad_split`–`eq:observer_optimization`, L1121–1264).

## Formalization Notes

- Uses the repaired causal observer recursion `obsStateResp` / `obsMeasResp` from
  `RiccatiFeasibility.lean` (see `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2604_24894

open Matrix BigOperators

public section

section InnovationOrthogonality

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

omit [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma procNoiseScaleOp_eq_blkDiag (sys : LTVSystemData T nx nu ny) :
    procNoiseScaleOp sys = blkDiagOp (fun r ↦ blkGet (procNoiseScaleOp sys) r r) := by
  refine blkMatrix_ext fun k j ↦ ?_
  have hk : blkGet (procNoiseScaleOp sys) k k = Fin.cases sys.Ξ (fun s ↦ sys.E s) k := by
    cases k using Fin.cases with
    | zero => exact blkGet_procNoiseScaleOp_zero sys
    | succ s => exact blkGet_procNoiseScaleOp_succ sys s
  rw [blkGet_blkDiagOp, hk]
  exact blkGet_blkDiagOp (fun s ↦ Fin.cases sys.Ξ (fun t ↦ sys.E t) s) k j

omit [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma measNoiseScaleOp_eq_blkDiag (sys : LTVSystemData T nx nu ny) :
    measNoiseScaleOp sys = blkDiagOp sys.F := by
  refine blkMatrix_ext fun k j ↦ ?_
  rw [blkGet_blkDiagOp]; exact blkGet_blkDiagOp sys.F k j

private lemma blkGet_mul_transpose_self {m p : ℕ} {α β : Type*} [Fintype β]
    (M : Matrix (Fin m × α) (Fin p × β) ℝ) (k : Fin m) :
    blkGet (M * Mᵀ) k k = ∑ r : Fin p, blkGet M k r * (blkGet M k r)ᵀ := by
  rw [blkGet_mul]; exact Finset.sum_congr rfl fun r _ ↦ rfl

/-- Innovation covariance block $S_{\nu, j} = F_j F_j^\top + C_j \Pi_j C_j^\top$ at step
$j \in \mathrm{Fin}\,T$ (`eq:kalman_riccati_indices`, L820). -/
noncomputable def innovCovBlock (sys : LTVSystemData T nx nu ny) (j : Fin T) : Matrix ny ny ℝ :=
  sys.F j * (sys.F j)ᵀ + sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ

omit [DecidableEq nx] in
/-- Definitional formula for `innovCovBlock`. -/
theorem innovCovBlock_def (sys : LTVSystemData T nx nu ny) (j : Fin T) :
    innovCovBlock sys j =
      sys.F j * (sys.F j)ᵀ + sys.C j * kalmanPredCov sys j.castSucc * (sys.C j)ᵀ := by
  rw [innovCovBlock]

omit [DecidableEq nx] in
/-- Identification of `innovCovBlock sys j` with `ProbabilityTheory.kalmanInnovCov`. -/
theorem innovCovBlock_eq_kalmanInnovCov (sys : LTVSystemData T nx nu ny) (j : Fin T) :
    innovCovBlock sys j =
      ProbabilityTheory.kalmanInnovCov (sys.C j) (sys.F j * (sys.F j)ᵀ)
        (kalmanPredCov sys j.castSucc) := by
  rw [innovCovBlock_def, ProbabilityTheory.kalmanInnovCov_def, add_comm]

omit [DecidableEq nx] in
/-- Under $F_j F_j^\top \succ 0$, every `innovCovBlock sys j` is positive definite. -/
theorem posDef_innovCovBlock (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef) (j : Fin T) :
    (innovCovBlock sys j).PosDef := by
  rw [innovCovBlock_eq_kalmanInnovCov]
  exact ProbabilityTheory.posDef_kalmanInnovCov (sys.C j)
    (posSemidef_kalmanPredCov sys hF j.castSucc) (hF j)

/-- Innovation injection operator $\mathbf{L}_{\mathrm{op}}$ placing $-L_{j+1}^\top$ at block
$(j+1, j)$ (`eq:estimator_dyn`, L1166–1169). -/
noncomputable def innovGainOp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ :=
  blkOf fun k j ↦ if k.1 = j.1 + 1 then -(kalmanPredGainL sys j)ᵀ else 0

omit [DecidableEq nx] in
@[simp]
lemma blkGet_innovGainOp (sys : LTVSystemData T nx nu ny) (k : Fin (T + 1)) (j : Fin T) :
    blkGet (innovGainOp sys) k j = if k.1 = j.1 + 1 then -(kalmanPredGainL sys j)ᵀ else 0 := by
  rw [innovGainOp, blkGet_blkOf]

omit [DecidableEq nx] in
/-- `innovGainOp sys` is strictly block lower triangular. -/
theorem isStrictBlockLowerTri_innovGainOp (sys : LTVSystemData T nx nu ny) :
    IsStrictBlockLowerTri (innovGainOp sys) :=
  fun k j hkj ↦ by rw [blkGet_innovGainOp]; exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Factorization $\hat{\mathbf{\Phi}}^{\mathrm{y}} = -\hat{\mathbf{\Phi}}^{\mathrm{x}}
\mathbf{L}_{\mathrm{op}}$ (`eq:riccati_obs`). -/
theorem obsMeasResp_eq_neg_obsStateResp_mul_innovGainOp (sys : LTVSystemData T nx nu ny) :
    obsMeasResp sys (kalmanPredGainL sys) =
      -(obsStateResp sys (kalmanPredGainL sys) * innovGainOp sys) := by
  refine blkMatrix_ext fun k j ↦ ?_
  rw [blkGet_neg, blkGet_mul, Finset.sum_eq_single j.succ]
  · simp only [blkGet_innovGainOp, Fin.val_succ, ↓reduceIte, Matrix.mul_neg, neg_neg]
    by_cases hjk : j.1 < k.1
    · rw [blkGet_obsMeasResp_of_lt sys (kalmanPredGainL sys) hjk]
    · rw [blkGet_obsMeasResp_of_le sys (kalmanPredGainL sys) (Nat.le_of_not_gt hjk),
        blkGet_obsStateResp_of_lt sys (kalmanPredGainL sys) (by rw [Fin.val_succ]; omega),
        Matrix.zero_mul]
  · intro r _ hr
    have hne : r.1 ≠ j.1 + 1 := fun h ↦ hr (Fin.ext (by simpa [Fin.val_succ] using h))
    simp [blkGet_innovGainOp, hne]
  · intro h; exact absurd (Finset.mem_univ j.succ) h

/-- Left-inverse observer operator identity
$(\mathbf{M} + \mathbf{L}_{\mathrm{op}}\mathbf{Z}\mathbf{C})\hat{\mathbf{\Phi}}^{\mathrm{x}}
= \mathbf{I}$. -/
theorem obsStateResp_left_inv_innov (sys : LTVSystemData T nx nu ny) :
    (stateTransitionOp sys + innovGainOp sys * obsShiftOp sys) *
      obsStateResp sys (kalmanPredGainL sys) = 1 := by
  have hhy : obsStateResp sys (kalmanPredGainL sys) * innovGainOp sys =
      -obsMeasResp sys (kalmanPredGainL sys) := by
    rw [obsMeasResp_eq_neg_obsStateResp_mul_innovGainOp sys, neg_neg]
  have hright : obsStateResp sys (kalmanPredGainL sys) *
      (stateTransitionOp sys + innovGainOp sys * obsShiftOp sys) = 1 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hhy, Matrix.neg_mul, ← sub_eq_add_neg,
      obsResp_right_inv sys (kalmanPredGainL sys)]
  exact _root_.mul_eq_one_comm.mp hright

/-- Operator identity $\mathbf{I} - \mathbf{M}\hat{\mathbf{\Phi}}^{\mathrm{x}} =
\mathbf{L}_{\mathrm{op}}\mathbf{Z}\mathbf{C}\hat{\mathbf{\Phi}}^{\mathrm{x}}$. -/
theorem one_sub_stateTransitionOp_mul_obsStateResp (sys : LTVSystemData T nx nu ny) :
    1 - stateTransitionOp sys * obsStateResp sys (kalmanPredGainL sys) =
      innovGainOp sys * obsShiftOp sys * obsStateResp sys (kalmanPredGainL sys) := by
  have h := obsStateResp_left_inv_innov sys; rw [Matrix.add_mul] at h
  exact sub_eq_of_eq_add' h.symm

/-- Operator identity $-\mathbf{M}\hat{\mathbf{\Phi}}^{\mathrm{y}} =
\mathbf{L}_{\mathrm{op}}(\mathbf{I} + \mathbf{Z}\mathbf{C}\hat{\mathbf{\Phi}}^{\mathrm{y}})$. -/
theorem neg_stateTransitionOp_mul_obsMeasResp (sys : LTVSystemData T nx nu ny) :
    -(stateTransitionOp sys * obsMeasResp sys (kalmanPredGainL sys)) =
      innovGainOp sys * (1 + obsShiftOp sys * obsMeasResp sys (kalmanPredGainL sys)) := by
  have hhy := obsMeasResp_eq_neg_obsStateResp_mul_innovGainOp sys
  have h1 : stateTransitionOp sys * obsStateResp sys (kalmanPredGainL sys) =
      1 - innovGainOp sys * obsShiftOp sys * obsStateResp sys (kalmanPredGainL sys) := by
    rw [← one_sub_stateTransitionOp_mul_obsStateResp sys, sub_sub_cancel]
  calc
    -(stateTransitionOp sys * obsMeasResp sys (kalmanPredGainL sys))
        = (stateTransitionOp sys * obsStateResp sys (kalmanPredGainL sys)) * innovGainOp sys := by
          rw [hhy, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = (1 - innovGainOp sys * obsShiftOp sys *
          obsStateResp sys (kalmanPredGainL sys)) * innovGainOp sys := by
          rw [h1]
    _ = innovGainOp sys * (1 + obsShiftOp sys * obsMeasResp sys (kalmanPredGainL sys)) := by
          rw [hhy]
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
            Matrix.mul_neg, Matrix.mul_assoc]; abel

/-- Innovation driving identity for the state estimation error
$\mathbf{d} = \hat{\mathbf{\Phi}}^{\mathrm{x}}\mathbf{E}\mathbf{w} +
\hat{\mathbf{\Phi}}^{\mathrm{y}}\mathbf{F}\mathbf{e}$ (`eq:estimator_dyn`, L1166–1169). -/
theorem innov_error_dynamics_identity (sys : LTVSystemData T nx nu ny)
    (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ) :
    ((1 - stateTransitionOp sys * obsStateResp sys (kalmanPredGainL sys)) *
        procNoiseScaleOp sys) *ᵥ w -
      (stateTransitionOp sys * obsMeasResp sys (kalmanPredGainL sys) *
        measNoiseScaleOp sys) *ᵥ e =
      innovGainOp sys *ᵥ
        (obsShiftOp sys *ᵥ
          (obsStateResp sys (kalmanPredGainL sys) *ᵥ (procNoiseScaleOp sys *ᵥ w) +
            obsMeasResp sys (kalmanPredGainL sys) *ᵥ (measNoiseScaleOp sys *ᵥ e)) +
          measNoiseScaleOp sys *ᵥ e) := by
  rw [one_sub_stateTransitionOp_mul_obsStateResp, sub_eq_add_neg, ← neg_mulVec,
    ← Matrix.neg_mul, neg_stateTransitionOp_mul_obsMeasResp]
  simp only [mulVec_add, add_mulVec, mulVec_mulVec, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.mul_assoc]; abel

/-- Process-to-estimation-error response
$\mathbf{D}_w = \hat{\mathbf{\Phi}}^{\mathrm{x}}\mathbf{E}$. -/
noncomputable def estErrorProcResp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin (T + 1) × nx) (Fin (T + 1) × nx) ℝ :=
  obsStateResp sys (kalmanPredGainL sys) * procNoiseScaleOp sys

/-- Measurement-to-estimation-error response
$\mathbf{D}_e = \hat{\mathbf{\Phi}}^{\mathrm{y}}\mathbf{F}$. -/
noncomputable def estErrorMeasResp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ :=
  obsMeasResp sys (kalmanPredGainL sys) * measNoiseScaleOp sys

/-- Process-to-innovation response $\mathbf{N}_w = \mathbf{Z}\mathbf{C}\mathbf{D}_w$. -/
noncomputable def innovProcResp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin T × ny) (Fin (T + 1) × nx) ℝ :=
  obsShiftOp sys * estErrorProcResp sys

/-- Measurement-to-innovation response
$\mathbf{N}_e = \mathbf{Z}\mathbf{C}\mathbf{D}_e + \mathbf{F}$. -/
noncomputable def innovMeasResp (sys : LTVSystemData T nx nu ny) :
    Matrix (Fin T × ny) (Fin T × ny) ℝ :=
  obsShiftOp sys * estErrorMeasResp sys + measNoiseScaleOp sys

omit [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma isBlockLowerTri_procNoiseScaleOp (sys : LTVSystemData T nx nu ny) :
    IsBlockLowerTri (procNoiseScaleOp sys) := fun k j hkj ↦ by
  rw [procNoiseScaleOp_eq_blkDiag sys, blkGet_blkDiagOp]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hkj)

omit [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny] in
private lemma isBlockLowerTri_measNoiseScaleOp (sys : LTVSystemData T nx nu ny) :
    IsBlockLowerTri (measNoiseScaleOp sys) := fun k j hkj ↦ by
  rw [measNoiseScaleOp_eq_blkDiag sys, blkGet_blkDiagOp]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hkj)

private lemma isBlockLowerTri_estErrorProcResp (sys : LTVSystemData T nx nu ny) :
    IsBlockLowerTri (estErrorProcResp sys) :=
  (isBlockLowerTri_obsStateResp sys _).mul (isBlockLowerTri_procNoiseScaleOp sys)

private lemma isStrictBlockLowerTri_estErrorMeasResp (sys : LTVSystemData T nx nu ny) :
    IsStrictBlockLowerTri (estErrorMeasResp sys) :=
  (isStrictBlockLowerTri_obsMeasResp sys _).mul_isBlockLowerTri
    (isBlockLowerTri_measNoiseScaleOp sys)

private lemma isBlockLowerTri_innovProcResp (sys : LTVSystemData T nx nu ny) :
    IsBlockLowerTri (innovProcResp sys) :=
  (isBlockLowerTri_obsShiftOp sys).mul (isBlockLowerTri_estErrorProcResp sys)

private lemma isBlockLowerTri_innovMeasResp (sys : LTVSystemData T nx nu ny) :
    IsBlockLowerTri (innovMeasResp sys) :=
  ((isBlockLowerTri_obsShiftOp sys).mul_isStrictBlockLowerTri
    (isStrictBlockLowerTri_estErrorMeasResp sys)).isBlockLowerTri.add
    (isBlockLowerTri_measNoiseScaleOp sys)

private lemma blkGet_innovProcResp (sys : LTVSystemData T nx nu ny) (j : Fin T) (r : Fin (T + 1)) :
    blkGet (innovProcResp sys) j r = sys.C j * blkGet (estErrorProcResp sys) j.castSucc r := by
  rw [innovProcResp, blkGet_mul, Finset.sum_eq_single j.castSucc]
  · simp [blkGet_obsShiftOp]
  · intro s _ hs
    have hne : j.1 ≠ s.1 := fun h ↦ hs (Fin.ext (by simpa [Fin.val_castSucc] using h.symm))
    simp [blkGet_obsShiftOp, hne]
  · intro h; exact absurd (Finset.mem_univ j.castSucc) h

private lemma blkGet_innovMeasResp (sys : LTVSystemData T nx nu ny) (j r : Fin T) :
    blkGet (innovMeasResp sys) j r =
      sys.C j * blkGet (estErrorMeasResp sys) j.castSucc r + (if j = r then sys.F j else 0) := by
  rw [innovMeasResp, blkGet_add, blkGet_mul, measNoiseScaleOp_eq_blkDiag sys, blkGet_blkDiagOp]
  congr 1; rw [Finset.sum_eq_single j.castSucc]
  · simp [blkGet_obsShiftOp]
  · intro s _ hs
    have hne : j.1 ≠ s.1 := fun h ↦ hs (Fin.ext (by simpa [Fin.val_castSucc] using h.symm))
    simp [blkGet_obsShiftOp, hne]
  · intro h; exact absurd (Finset.mem_univ j.castSucc) h

omit [Fintype ny] [DecidableEq ny] in
private lemma sum_stateTransitionOp_succ (sys : LTVSystemData T nx nu ny) {p : ℕ} {γ : Type*}
    (M : Matrix (Fin (T + 1) × nx) (Fin p × γ) ℝ) (m : Fin T) (r : Fin p) :
    ∑ s : Fin (T + 1), blkGet (stateTransitionOp sys) m.succ s * blkGet M s r =
      blkGet M m.succ r - sys.A m * blkGet M m.castSucc r := by
  have hsplit : ∀ s : Fin (T + 1),
      blkGet (stateTransitionOp sys) m.succ s * blkGet M s r =
        (if m.succ = s then (1 : Matrix nx nx ℝ) else 0) * blkGet M s r -
          (if hs : m.succ.1 = s.1 + 1 then sys.A ⟨s.1, by omega⟩ else 0) * blkGet M s r :=
    fun s ↦ by rw [blkGet_stateTransitionOp, Matrix.sub_mul]
  simp_rw [hsplit, Finset.sum_sub_distrib]; congr 1
  · rw [Finset.sum_eq_single m.succ]
    · simp [Matrix.one_mul]
    · intro s _ hs; simp [hs.symm, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ m.succ) h
  · rw [Finset.sum_eq_single m.castSucc]
    · simp
    · intro s _ hs
      have hne : m.1 ≠ s.1 := fun h ↦ hs (Fin.ext (by simpa [Fin.val_castSucc] using h.symm))
      simp [hne, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ m.castSucc) h

omit [DecidableEq nx] in
private lemma sum_innovGainOp_obsShiftOp_succ (sys : LTVSystemData T nx nu ny) {p : ℕ} {γ : Type*}
    (M : Matrix (Fin (T + 1) × nx) (Fin p × γ) ℝ) (m : Fin T) (r : Fin p) :
    ∑ s : Fin (T + 1), blkGet (innovGainOp sys * obsShiftOp sys) m.succ s * blkGet M s r =
      -((kalmanPredGainL sys m)ᵀ * sys.C m) * blkGet M m.castSucc r := by
  have hrow : ∀ s : Fin (T + 1), blkGet (innovGainOp sys * obsShiftOp sys) m.succ s =
      if m.castSucc = s then -((kalmanPredGainL sys m)ᵀ * sys.C m) else 0 := by
    intro s; rw [blkGet_mul, Finset.sum_eq_single m]
    · simp only [blkGet_innovGainOp, Fin.val_succ, ↓reduceIte, blkGet_obsShiftOp,
        Fin.val_castSucc, Fin.ext_iff, Matrix.neg_mul]
      by_cases hms : m.1 = s.1 <;> simp [hms]
    · intro t _ ht
      have hne : m.succ.1 ≠ t.1 + 1 := fun h ↦ ht (Fin.ext (by rw [Fin.val_succ] at h; omega))
      rw [blkGet_innovGainOp, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ m) h
  simp_rw [hrow]; rw [Finset.sum_eq_single m.castSucc]
  · simp
  · intro s _ hs; simp [hs.symm, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ m.castSucc) h

private lemma blkGet_estErrorProcResp_succ (sys : LTVSystemData T nx nu ny)
    (m : Fin T) (r : Fin (T + 1)) :
    blkGet (estErrorProcResp sys) m.succ r =
      (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m) *
          blkGet (estErrorProcResp sys) m.castSucc r + (if m.succ = r then sys.E m else 0) := by
  have hid : (stateTransitionOp sys + innovGainOp sys * obsShiftOp sys) *
      estErrorProcResp sys = procNoiseScaleOp sys := by
    rw [estErrorProcResp, ← Matrix.mul_assoc, obsStateResp_left_inv_innov, Matrix.one_mul]
  have hblk := congrArg (fun M ↦ blkGet M m.succ r) hid
  rw [Matrix.add_mul, blkGet_add, blkGet_mul, blkGet_mul,
    sum_stateTransitionOp_succ, sum_innovGainOp_obsShiftOp_succ, procNoiseScaleOp_eq_blkDiag sys,
    blkGet_blkDiagOp] at hblk
  have hrhs : (if m.succ = r then blkGet (procNoiseScaleOp sys) m.succ m.succ else 0) =
      if m.succ = r then sys.E m else 0 := by simp [blkGet_procNoiseScaleOp_succ]
  rw [hrhs] at hblk
  have hsol : blkGet (estErrorProcResp sys) m.succ r = (if m.succ = r then sys.E m else 0) +
      (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m) *
        blkGet (estErrorProcResp sys) m.castSucc r := by
    rw [← hblk, Matrix.add_mul, Matrix.neg_mul]; abel
  rw [hsol, add_comm]

private lemma blkGet_estErrorMeasResp_succ (sys : LTVSystemData T nx nu ny) (m r : Fin T) :
    blkGet (estErrorMeasResp sys) m.succ r =
      (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m) *
          blkGet (estErrorMeasResp sys) m.castSucc r +
        (if m = r then (kalmanPredGainL sys m)ᵀ * sys.F m else 0) := by
  have hid : (stateTransitionOp sys + innovGainOp sys * obsShiftOp sys) *
      estErrorMeasResp sys = -(innovGainOp sys * measNoiseScaleOp sys) := by
    rw [estErrorMeasResp, ← Matrix.mul_assoc, obsMeasResp_eq_neg_obsStateResp_mul_innovGainOp,
      Matrix.mul_neg, ← Matrix.mul_assoc, obsStateResp_left_inv_innov, Matrix.one_mul,
      Matrix.neg_mul]
  have hblk := congrArg (fun M ↦ blkGet M m.succ r) hid
  rw [Matrix.add_mul, blkGet_neg, blkGet_add, blkGet_mul, blkGet_mul,
    sum_stateTransitionOp_succ, sum_innovGainOp_obsShiftOp_succ] at hblk
  have hrhs : blkGet (innovGainOp sys * measNoiseScaleOp sys) m.succ r =
      if m = r then -((kalmanPredGainL sys m)ᵀ * sys.F m) else 0 := by
    rw [measNoiseScaleOp_eq_blkDiag sys, blkGet_mul, Finset.sum_eq_single r]
    · simp only [blkGet_innovGainOp, Fin.val_succ, blkGet_blkDiagOp, ↓reduceIte, Fin.ext_iff]
      by_cases hmr : m.1 = r.1
      · simp [Fin.ext hmr]
      · simp [hmr]
    · intro t _ ht; simp [blkGet_blkDiagOp, ht]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hrhs] at hblk
  have hsol : blkGet (estErrorMeasResp sys) m.succ r =
      -(if m = r then -((kalmanPredGainL sys m)ᵀ * sys.F m) else 0) +
        (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m) *
          blkGet (estErrorMeasResp sys) m.castSucc r := by
    rw [← hblk, Matrix.add_mul, Matrix.neg_mul]; abel
  rw [hsol, add_comm]; congr 1; by_cases hmr : m = r <;> simp [hmr]

private lemma estError_row_quad_step (sys : LTVSystemData T nx nu ny) (m : Fin T) :
    blkGet (estErrorProcResp sys * (estErrorProcResp sys)ᵀ +
        estErrorMeasResp sys * (estErrorMeasResp sys)ᵀ) m.succ m.succ =
      (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m) *
        blkGet (estErrorProcResp sys * (estErrorProcResp sys)ᵀ +
          estErrorMeasResp sys * (estErrorMeasResp sys)ᵀ) m.castSucc m.castSucc *
        (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m)ᵀ +
      (kalmanPredGainL sys m)ᵀ * (sys.F m * (sys.F m)ᵀ) * kalmanPredGainL sys m +
      sys.E m * (sys.E m)ᵀ := by
  set Am := sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m
  rw [blkGet_add, blkGet_add, blkGet_mul_transpose_self, blkGet_mul_transpose_self,
    blkGet_mul_transpose_self, blkGet_mul_transpose_self, Matrix.mul_add, Matrix.add_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  have hw : ∑ r : Fin (T + 1), blkGet (estErrorProcResp sys) m.succ r *
      (blkGet (estErrorProcResp sys) m.succ r)ᵀ =
      (∑ r : Fin (T + 1), Am * (blkGet (estErrorProcResp sys) m.castSucc r *
        (blkGet (estErrorProcResp sys) m.castSucc r)ᵀ) * Amᵀ) + sys.E m * (sys.E m)ᵀ := by
    have hsp : ∀ r : Fin (T + 1), blkGet (estErrorProcResp sys) m.succ r *
        (blkGet (estErrorProcResp sys) m.succ r)ᵀ =
        Am * (blkGet (estErrorProcResp sys) m.castSucc r *
          (blkGet (estErrorProcResp sys) m.castSucc r)ᵀ) * Amᵀ +
        (if m.succ = r then sys.E m * (sys.E m)ᵀ else 0) := fun r ↦ by
      rw [blkGet_estErrorProcResp_succ]; by_cases hmr : m.succ = r
      · subst hmr; rw [isBlockLowerTri_estErrorProcResp sys m.castSucc m.succ
          (Nat.lt_succ_self m.1)]; simp
      · simp only [hmr, ↓reduceIte, add_zero, Matrix.transpose_mul, Matrix.mul_assoc, Am]
    simp_rw [hsp, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single m.succ]; · simp
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ m.succ) h
  have he : ∑ r : Fin T, blkGet (estErrorMeasResp sys) m.succ r *
      (blkGet (estErrorMeasResp sys) m.succ r)ᵀ =
      (∑ r : Fin T, Am * (blkGet (estErrorMeasResp sys) m.castSucc r *
        (blkGet (estErrorMeasResp sys) m.castSucc r)ᵀ) * Amᵀ) +
      (kalmanPredGainL sys m)ᵀ * (sys.F m * (sys.F m)ᵀ) * kalmanPredGainL sys m := by
    have hsp : ∀ r : Fin T, blkGet (estErrorMeasResp sys) m.succ r *
        (blkGet (estErrorMeasResp sys) m.succ r)ᵀ =
        Am * (blkGet (estErrorMeasResp sys) m.castSucc r *
          (blkGet (estErrorMeasResp sys) m.castSucc r)ᵀ) * Amᵀ +
        (if m = r then
          (kalmanPredGainL sys m)ᵀ * (sys.F m * (sys.F m)ᵀ) * kalmanPredGainL sys m else 0) :=
      fun r ↦ by
        rw [blkGet_estErrorMeasResp_succ]; by_cases hmr : m = r
        · subst hmr; rw [isStrictBlockLowerTri_estErrorMeasResp sys m.castSucc m le_rfl]
          simp [Matrix.mul_assoc]
        · simp only [hmr, ↓reduceIte, add_zero, Matrix.transpose_mul, Matrix.mul_assoc, Am]
    simp_rw [hsp, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single m]; · simp
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ m) h
  rw [hw, he]; abel

private lemma crossCov_step_eq (sys : LTVSystemData T nx nu ny) {j : Fin T} {m : Fin T}
    (hj : j.1 < m.succ.1) :
    blkGet (innovProcResp sys * (estErrorProcResp sys)ᵀ +
        innovMeasResp sys * (estErrorMeasResp sys)ᵀ) j m.succ =
      blkGet (innovProcResp sys * (estErrorProcResp sys)ᵀ +
          innovMeasResp sys * (estErrorMeasResp sys)ᵀ) j m.castSucc *
        (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m)ᵀ +
      (if j = m then sys.F m * (sys.F m)ᵀ * kalmanPredGainL sys m else 0) := by
  rw [blkGet_add, blkGet_mul, blkGet_mul, blkGet_add, blkGet_mul, blkGet_mul]
  have hw : ∑ r : Fin (T + 1), blkGet (innovProcResp sys) j r *
      blkGet (estErrorProcResp sys)ᵀ r m.succ =
      (∑ r : Fin (T + 1), blkGet (innovProcResp sys) j r *
        blkGet (estErrorProcResp sys)ᵀ r m.castSucc) *
        (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m)ᵀ := by
    rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [blkGet_transpose, blkGet_transpose, blkGet_estErrorProcResp_succ, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
    by_cases hmr : m.succ = r
    · subst hmr; rw [isBlockLowerTri_innovProcResp sys j m.succ hj,
        Matrix.zero_mul, Matrix.zero_mul, add_zero]
    · simp [hmr]
  have he : ∑ r : Fin T, blkGet (innovMeasResp sys) j r *
      blkGet (estErrorMeasResp sys)ᵀ r m.succ =
      (∑ r : Fin T, blkGet (innovMeasResp sys) j r *
        blkGet (estErrorMeasResp sys)ᵀ r m.castSucc) *
        (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m)ᵀ +
      (if j = m then sys.F m * (sys.F m)ᵀ * kalmanPredGainL sys m else 0) := by
    have hsplit : ∀ r : Fin T,
        blkGet (innovMeasResp sys) j r * blkGet (estErrorMeasResp sys)ᵀ r m.succ =
          blkGet (innovMeasResp sys) j r * blkGet (estErrorMeasResp sys)ᵀ r m.castSucc *
            (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m)ᵀ +
          blkGet (innovMeasResp sys) j r *
            (if m = r then (kalmanPredGainL sys m)ᵀ * sys.F m else 0)ᵀ := fun r ↦ by
      rw [blkGet_transpose, blkGet_transpose, blkGet_estErrorMeasResp_succ, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Matrix.sum_mul]; congr 1
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, Matrix.transpose_mul, blkGet_innovMeasResp]
      by_cases hjm : j = m
      · subst hjm; rw [isStrictBlockLowerTri_estErrorMeasResp sys j.castSucc j le_rfl]
        simp [Matrix.mul_assoc]
      · have hjlt : j.1 < m.1 := by
          rw [Fin.val_succ] at hj
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h ↦ hjm (Fin.ext h)
        rw [isStrictBlockLowerTri_estErrorMeasResp sys j.castSucc m (Nat.le_of_lt hjlt)]
        simp [hjm]
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (Finset.mem_univ m) h
  rw [hw, he, Matrix.add_mul]; abel

private lemma estErrorCov_and_crossCov_ind (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef) (k : Fin (T + 1)) :
    blkGet (estErrorProcResp sys * (estErrorProcResp sys)ᵀ +
        estErrorMeasResp sys * (estErrorMeasResp sys)ᵀ) k k = kalmanPredCov sys k ∧
      ∀ j : Fin T, j.1 < k.1 →
        blkGet (innovProcResp sys * (estErrorProcResp sys)ᵀ +
          innovMeasResp sys * (estErrorMeasResp sys)ᵀ) j k = 0 := by
  induction k using Fin.induction with
  | zero =>
    refine ⟨?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)⟩
    rw [blkGet_add, blkGet_mul_transpose_self, blkGet_mul_transpose_self, kalmanPredCov_zero,
      Finset.sum_eq_single (0 : Fin (T + 1)), Finset.sum_eq_zero, add_zero]
    · rw [estErrorProcResp, blkGet_mul, Finset.sum_eq_single (0 : Fin (T + 1))]
      · simp [blkGet_procNoiseScaleOp_zero]
      · intro s _ hs; rw [isBlockLowerTri_obsStateResp sys _ 0 s
          (Nat.pos_of_ne_zero fun h ↦ hs (Fin.ext h)), Matrix.zero_mul]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro r _; rw [isStrictBlockLowerTri_estErrorMeasResp sys 0 r (Nat.zero_le r.1),
        Matrix.transpose_zero, Matrix.mul_zero]
    · intro r _ hr; rw [isBlockLowerTri_estErrorProcResp sys 0 r
        (Nat.pos_of_ne_zero fun h ↦ hr (Fin.ext h)), Matrix.transpose_zero, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  | succ m ih =>
    rcases ih with ⟨hcov_m, hcross_m⟩
    have hS_unit : IsUnit (innovCovBlock sys m) := (posDef_innovCovBlock sys hF m).isUnit
    have hSL : innovCovBlock sys m * kalmanPredGainL sys m =
        -(sys.C m * kalmanPredCov sys m.castSucc * (sys.A m)ᵀ) := by
      rw [kalmanPredGainL_def, ← innovCovBlock_def, Matrix.neg_mul, Matrix.mul_neg,
        ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (innovCovBlock sys m)
          ((isUnit_iff_isUnit_det (innovCovBlock sys m)).mp hS_unit),
        Matrix.one_mul]
    refine ⟨?_, ?_⟩
    · rw [estError_row_quad_step, hcov_m, kalmanPredCov_succ_eq_paper]
      have h1 : (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m) *
          kalmanPredCov sys m.castSucc *
          (sys.A m + (kalmanPredGainL sys m)ᵀ * sys.C m)ᵀ +
          (kalmanPredGainL sys m)ᵀ * (sys.F m * (sys.F m)ᵀ) * kalmanPredGainL sys m =
          sys.A m * kalmanPredCov sys m.castSucc * (sys.A m)ᵀ +
            sys.A m * kalmanPredCov sys m.castSucc * (sys.C m)ᵀ * kalmanPredGainL sys m +
            (kalmanPredGainL sys m)ᵀ *
              (sys.C m * kalmanPredCov sys m.castSucc * (sys.A m)ᵀ +
                innovCovBlock sys m * kalmanPredGainL sys m) := by
        rw [innovCovBlock_def, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_transpose]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
      rw [h1, hSL, add_neg_cancel, Matrix.mul_zero, add_zero]; abel
    · intro j hj; rw [crossCov_step_eq sys hj]
      by_cases hjm : j = m
      · subst hjm
        have hjm_cast : blkGet (innovProcResp sys * (estErrorProcResp sys)ᵀ +
            innovMeasResp sys * (estErrorMeasResp sys)ᵀ) j j.castSucc =
            sys.C j * kalmanPredCov sys j.castSucc := by
          rw [blkGet_add, blkGet_mul, blkGet_mul, ← hcov_m, blkGet_add,
            blkGet_mul_transpose_self, blkGet_mul_transpose_self, Matrix.mul_add, Matrix.mul_sum,
            Matrix.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [blkGet_innovProcResp, blkGet_transpose, Matrix.mul_assoc]
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [blkGet_innovMeasResp, blkGet_transpose, Matrix.add_mul, Matrix.mul_assoc]
            by_cases hjr : j = r
            · subst hjr; rw [isStrictBlockLowerTri_estErrorMeasResp sys j.castSucc j le_rfl]
              simp
            · simp [hjr]
        rw [hjm_cast, ite_eq_left rfl, Matrix.transpose_add,
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add]
        calc
          sys.C j * kalmanPredCov sys j.castSucc * (sys.A j)ᵀ +
              sys.C j * kalmanPredCov sys j.castSucc * ((sys.C j)ᵀ * kalmanPredGainL sys j) +
              sys.F j * (sys.F j)ᵀ * kalmanPredGainL sys j
              = sys.C j * kalmanPredCov sys j.castSucc * (sys.A j)ᵀ +
                  innovCovBlock sys j * kalmanPredGainL sys j := by
                rw [innovCovBlock_def, Matrix.add_mul]; simp only [Matrix.mul_assoc]; abel
          _ = 0 := by rw [hSL, add_neg_cancel]
      · have hjlt : j.1 < m.castSucc.1 := by
          rw [Fin.val_castSucc]; rw [Fin.val_succ] at hj
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h ↦ hjm (Fin.ext h)
        rw [hcross_m j hjlt, ite_eq_right_iff.mpr (fun h ↦ absurd h hjm),
          Matrix.zero_mul, add_zero]

/-- Diagonal blocks of the estimation-error covariance equal `kalmanPredCov sys k`. -/
theorem estErrorCov_diag_eq_kalmanPredCov (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef) (k : Fin (T + 1)) :
    blkGet (estErrorProcResp sys * (estErrorProcResp sys)ᵀ +
        estErrorMeasResp sys * (estErrorMeasResp sys)ᵀ) k k = kalmanPredCov sys k :=
  (estErrorCov_and_crossCov_ind sys hF k).1

/-- Orthogonality of innovations and future estimation errors (`eq:quad_split`): for all
$j < k$, the $(j, k)$ cross-covariance block between $\bm{\nu}$ and $\mathbf{d}$ vanishes. -/
theorem innov_estError_crossCov_eq_zero (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef)
    {j : Fin T} {k : Fin (T + 1)} (hjk : j.1 < k.1) :
    blkGet (innovProcResp sys * (estErrorProcResp sys)ᵀ +
        innovMeasResp sys * (estErrorMeasResp sys)ᵀ) j k = 0 :=
  (estErrorCov_and_crossCov_ind sys hF k).2 j hjk

/-- Block-diagonal structure of the innovation covariance: block $(j, m)$ equals
`innovCovBlock sys j` if $j = m$ and $0$ otherwise. -/
theorem innovCov_blkGet (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef) (j m : Fin T) :
    blkGet (innovProcResp sys * (innovProcResp sys)ᵀ +
        innovMeasResp sys * (innovMeasResp sys)ᵀ) j m =
      if j = m then innovCovBlock sys j else 0 := by
  have hlt : ∀ a b : Fin T, a.1 < b.1 →
      blkGet (innovProcResp sys * (innovProcResp sys)ᵀ +
        innovMeasResp sys * (innovMeasResp sys)ᵀ) a b = 0 := by
    intro a b hab; rw [blkGet_add, blkGet_mul, blkGet_mul]
    have h1 : ∑ r : Fin (T + 1), blkGet (innovProcResp sys) a r *
        blkGet (innovProcResp sys)ᵀ r b =
        (∑ r : Fin (T + 1), blkGet (innovProcResp sys) a r *
          blkGet (estErrorProcResp sys)ᵀ r b.castSucc) * (sys.C b)ᵀ := by
      rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [blkGet_transpose, blkGet_transpose, blkGet_innovProcResp sys a r,
        blkGet_innovProcResp sys b r, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have h2 : ∑ r : Fin T, blkGet (innovMeasResp sys) a r *
        blkGet (innovMeasResp sys)ᵀ r b =
        (∑ r : Fin T, blkGet (innovMeasResp sys) a r *
          blkGet (estErrorMeasResp sys)ᵀ r b.castSucc) * (sys.C b)ᵀ := by
      rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [blkGet_transpose, blkGet_transpose, blkGet_innovMeasResp sys a r,
        blkGet_innovMeasResp sys b r, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.mul_add, Matrix.mul_assoc]
      by_cases hbr : b = r
      · have hab_ne : a ≠ b := fun h ↦ Nat.ne_of_lt hab (congrArg Fin.val h)
        rw [← hbr, isStrictBlockLowerTri_estErrorMeasResp sys a.castSucc b
          (by rw [Fin.val_castSucc]; exact le_of_lt hab)]
        simp [hab_ne]
      · simp [hbr]
    rw [h1, h2, ← Matrix.add_mul, ← blkGet_mul, ← blkGet_mul, ← blkGet_add,
      innov_estError_crossCov_eq_zero sys hF (by rw [Fin.val_castSucc]; exact hab),
      Matrix.zero_mul]
  rcases lt_trichotomy j.1 m.1 with hjm | hjm | hmj
  · rw [hlt j m hjm, ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hjm)]
  · have hjeq : j = m := Fin.ext hjm
    subst hjeq
    rw [ite_eq_left rfl, blkGet_add, blkGet_mul_transpose_self,
      blkGet_mul_transpose_self, innovCovBlock_def,
      ← estErrorCov_diag_eq_kalmanPredCov sys hF j.castSucc, blkGet_add,
      blkGet_mul_transpose_self, blkGet_mul_transpose_self, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
    have hw : ∑ r : Fin (T + 1), blkGet (innovProcResp sys) j r *
        (blkGet (innovProcResp sys) j r)ᵀ =
        ∑ r : Fin (T + 1), sys.C j * (blkGet (estErrorProcResp sys) j.castSucc r *
          (blkGet (estErrorProcResp sys) j.castSucc r)ᵀ) * (sys.C j)ᵀ := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [blkGet_innovProcResp, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have he : ∑ r : Fin T, blkGet (innovMeasResp sys) j r *
        (blkGet (innovMeasResp sys) j r)ᵀ = sys.F j * (sys.F j)ᵀ +
          (∑ r : Fin T, sys.C j * (blkGet (estErrorMeasResp sys) j.castSucc r *
            (blkGet (estErrorMeasResp sys) j.castSucc r)ᵀ)) * (sys.C j)ᵀ := by
      rw [Matrix.sum_mul]
      have hsp : ∀ r : Fin T, blkGet (innovMeasResp sys) j r *
          (blkGet (innovMeasResp sys) j r)ᵀ =
          sys.C j * (blkGet (estErrorMeasResp sys) j.castSucc r *
            (blkGet (estErrorMeasResp sys) j.castSucc r)ᵀ) * (sys.C j)ᵀ +
          (if j = r then sys.F j * (sys.F j)ᵀ else 0) := fun r ↦ by
        rw [blkGet_innovMeasResp]; by_cases hjr : j = r
        · subst hjr; rw [isStrictBlockLowerTri_estErrorMeasResp sys j.castSucc j le_rfl]; simp
        · simp only [hjr, ↓reduceIte, add_zero, Matrix.transpose_mul, Matrix.mul_assoc]
      simp_rw [hsp, Finset.sum_add_distrib]; rw [add_comm]; congr 1
      rw [Finset.sum_eq_single j]; · simp
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hw, he]; abel
  · have hsymm : (innovProcResp sys * (innovProcResp sys)ᵀ +
        innovMeasResp sys * (innovMeasResp sys)ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
    have htr := congrArg (fun M ↦ blkGet M j m) hsymm.eq
    rw [blkGet_transpose, hlt m j hmj, Matrix.transpose_zero] at htr
    rw [htr, ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hmj)]

end InnovationOrthogonality

section CostDecomposition

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny]
  [DecidableEq nx] [DecidableEq nu] [DecidableEq ny]

/-- Innovation-to-state control response $\mathbf{G}_x(\mathbf{\Phi})$. -/
noncomputable def innovStateGain (sys : LTVSystemData T nx nu ny)
    (Φ : SLSResponse T nx nu ny) : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ :=
  let K := recoverControllerGain Φ
  (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹ *
    (innovGainOp sys + inputShiftOp sys * K)

/-- Innovation-to-input control response $\mathbf{G}_u(\mathbf{\Phi})$. -/
noncomputable def innovInputGain (sys : LTVSystemData T nx nu ny)
    (Φ : SLSResponse T nx nu ny) : Matrix (Fin T × nu) (Fin T × ny) ℝ :=
  let K := recoverControllerGain Φ
  K * (obsShiftOp sys * innovStateGain sys Φ + 1)

omit [DecidableEq nu] in
/-- Strict block lower triangularity of `innovStateGain sys Φ` for causal SLP-feasible `Φ`. -/
theorem isStrictBlockLowerTri_innovStateGain {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) : IsStrictBlockLowerTri (innovStateGain sys Φ) := by
  have hK := isBlockLowerTri_recoverControllerGain hCausal hSLP
  exact (isBlockLowerTri_inv_closedLoopStateOp sys hK).mul_isStrictBlockLowerTri
    ((isStrictBlockLowerTri_innovGainOp sys).add
      ((isStrictBlockLowerTri_inputShiftOp sys).mul_isBlockLowerTri hK))

omit [DecidableEq nu] in
/-- Strict block lower triangularity of `innovInputGain sys Φ` for causal SLP-feasible `Φ`. -/
theorem isStrictBlockLowerTri_innovInputGain {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) : IsStrictBlockLowerTri (innovInputGain sys Φ) := by
  have hK := isStrictBlockLowerTri_recoverControllerGain hCausal hSLP
  exact hK.mul_isBlockLowerTri (((isBlockLowerTri_obsShiftOp sys).mul_isStrictBlockLowerTri
    (isStrictBlockLowerTri_innovStateGain hCausal hSLP)).isBlockLowerTri.add isBlockLowerTri_one)

omit [DecidableEq nu] in
/-- State-input dynamics identity $\mathbf{M}\mathbf{G}_x(\mathbf{\Phi}) -
\mathbf{Z}\mathbf{B}\mathbf{G}_u(\mathbf{\Phi}) = \mathbf{L}_{\mathrm{op}}$. -/
theorem innovGain_dynamics_eq {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) :
    stateTransitionOp sys * innovStateGain sys Φ -
      inputShiftOp sys * innovInputGain sys Φ = innovGainOp sys := by
  let K := recoverControllerGain Φ
  let Acl := stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys
  have hdet := (Matrix.isUnit_iff_isUnit_det Acl).mp
    (isUnit_closedLoopStateOp sys (isBlockLowerTri_recoverControllerGain hCausal hSLP))
  calc
    stateTransitionOp sys * innovStateGain sys Φ - inputShiftOp sys * innovInputGain sys Φ
        = Acl * (Acl⁻¹ * (innovGainOp sys + inputShiftOp sys * K)) - inputShiftOp sys * K := by
          dsimp only [innovStateGain, innovInputGain, Acl, K]
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel
    _ = innovGainOp sys := by
          rw [← Matrix.mul_assoc Acl Acl⁻¹, Matrix.mul_nonsing_inv Acl hdet,
            Matrix.one_mul, add_sub_cancel_right]

omit [DecidableEq nu] in
/-- Initial innovation impulse column `blkGet (innovStateGain sys Φ) j.succ j = -(L_j)ᵀ`. -/
theorem blkGet_innovStateGain_succ {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) (j : Fin T) :
    blkGet (innovStateGain sys Φ) j.succ j = -(kalmanPredGainL sys j)ᵀ := by
  have hblk := congrArg (fun M ↦ blkGet M j.succ j) (innovGain_dynamics_eq hCausal hSLP)
  rw [blkGet_sub, blkGet_mul, blkGet_mul, blkGet_innovGainOp] at hblk
  have h1 : ∑ r : Fin (T + 1), blkGet (stateTransitionOp sys) j.succ r *
      blkGet (innovStateGain sys Φ) r j = blkGet (innovStateGain sys Φ) j.succ j := by
    rw [Finset.sum_eq_single j.succ]
    · simp [blkGet_stateTransitionOp]
    · intro r _ hr
      by_cases hrc : r = j.castSucc
      · subst hrc; rw [isStrictBlockLowerTri_innovStateGain hCausal hSLP j.castSucc j
          (by simp [Fin.val_castSucc]), Matrix.mul_zero]
      · have hne : j.succ.1 ≠ r.1 + 1 := fun h ↦
          hrc (Fin.ext (by rw [Fin.val_succ] at h; simp [Fin.val_castSucc]; omega))
        rw [blkGet_stateTransitionOp, ite_eq_right_iff.mpr (fun h ↦ absurd h hr.symm),
          dite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_self, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ j.succ) h
  have h2 : ∑ r : Fin T, blkGet (inputShiftOp sys) j.succ r *
      blkGet (innovInputGain sys Φ) r j = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      by_cases hjr : j = r
      · subst hjr
        rw [isStrictBlockLowerTri_innovInputGain hCausal hSLP j j le_rfl, Matrix.mul_zero]
      · have hne : j.succ.1 ≠ r.1 + 1 := fun h ↦ hjr (Fin.ext (by rw [Fin.val_succ] at h; omega))
        rw [blkGet_inputShiftOp, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Matrix.zero_mul]
  rw [h1, h2, sub_zero] at hblk; simpa using hblk

omit [DecidableEq nu] in
/-- Forward linear state recursion along innovation channel $j < k$:
$G_{x, k+1, j} = A_k G_{x, k, j} + B_k G_{u, k, j}$. -/
theorem blkGet_innovStateGain_step_of_lt {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) {k j : Fin T} (hjk : j.1 < k.1) :
    blkGet (innovStateGain sys Φ) k.succ j =
      sys.A k * blkGet (innovStateGain sys Φ) k.castSucc j +
        sys.B k * blkGet (innovInputGain sys Φ) k j := by
  have hblk := congrArg (fun M ↦ blkGet M k.succ j) (innovGain_dynamics_eq hCausal hSLP)
  rw [blkGet_sub, blkGet_mul, blkGet_mul, blkGet_innovGainOp, sum_stateTransitionOp_succ] at hblk
  have h2 : ∑ r : Fin T, blkGet (inputShiftOp sys) k.succ r *
      blkGet (innovInputGain sys Φ) r j = sys.B k * blkGet (innovInputGain sys Φ) k j := by
    rw [Finset.sum_eq_single k]; · simp
    · intro r _ hr
      have hne : k.succ.1 ≠ r.1 + 1 := fun h ↦ hr (Fin.ext (by rw [Fin.val_succ] at h; omega))
      rw [blkGet_inputShiftOp, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hne : k.succ.1 ≠ j.1 + 1 := by rw [Fin.val_succ]; omega
  rw [h2, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_sub, sub_eq_zero] at hblk
  exact hblk

omit [DecidableEq nu] in
/-- Exact innovation decomposition of any causal SLP-feasible SLS response `Φ`. -/
theorem slpResponse_eq_innov_decomp {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) :
    Φ.Φxw = innovStateGain sys Φ * obsShiftOp sys * obsStateResp sys (kalmanPredGainL sys) +
        obsStateResp sys (kalmanPredGainL sys) ∧
      Φ.Φuw = innovInputGain sys Φ * obsShiftOp sys * obsStateResp sys (kalmanPredGainL sys) ∧
      Φ.Φxe = innovStateGain sys Φ *
          (obsShiftOp sys * obsMeasResp sys (kalmanPredGainL sys) + 1) +
        obsMeasResp sys (kalmanPredGainL sys) ∧
      Φ.Φue = innovInputGain sys Φ *
          (obsShiftOp sys * obsMeasResp sys (kalmanPredGainL sys) + 1) := by
  let K := recoverControllerGain Φ
  let Acl := stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys
  have hdet := (Matrix.isUnit_iff_isUnit_det Acl).mp
    (isUnit_closedLoopStateOp sys (isBlockLowerTri_recoverControllerGain hCausal hSLP))
  have hinv : Acl⁻¹ * Acl = 1 := Matrix.nonsing_inv_mul Acl hdet
  have huw_K : Φ.Φuw = K * obsShiftOp sys * Φ.Φxw := by
    have hΦxw_det := (Matrix.isUnit_iff_isUnit_det Φ.Φxw).mp (isUnit_Φxw hCausal hSLP)
    rw [recoverControllerGain_mul_obsShiftOp hCausal hSLP, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Φ.Φxw hΦxw_det, Matrix.mul_one]
  have hue_K : Φ.Φue = K * (1 + obsShiftOp sys * Φ.Φxe) := by
    have h1 : Φ.Φue = K + Φ.Φuw * Φ.Φxw⁻¹ * Φ.Φxe := by
      dsimp only [K]; rw [recoverControllerGain_def]; abel
    rw [h1, ← recoverControllerGain_mul_obsShiftOp hCausal hSLP, Matrix.mul_assoc]
    nth_rw 1 [← Matrix.mul_one K]
    rw [← Matrix.mul_add, add_comm]
  set Φhx := obsStateResp sys (kalmanPredGainL sys)
  set Φhy := obsMeasResp sys (kalmanPredGainL sys)
  set Gx := innovStateGain sys Φ
  set Gu := innovInputGain sys Φ
  have hGu_def : Gu = K * (obsShiftOp sys * Gx + 1) := rfl
  have hAclGx : Acl * Gx = innovGainOp sys + inputShiftOp sys * K := by
    calc
      Acl * Gx = (stateTransitionOp sys * Gx - inputShiftOp sys * Gu) + inputShiftOp sys * K := by
        dsimp only [Acl]; rw [hGu_def]
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel
      _ = innovGainOp sys + inputShiftOp sys * K := by rw [innovGain_dynamics_eq hCausal hSLP]
  have hxw : Φ.Φxw = Gx * obsShiftOp sys * Φhx + Φhx := by
    have hAcl_eq : Acl * (Φ.Φxw - (Gx * obsShiftOp sys * Φhx + Φhx)) = 0 := by
      have hL1 : Acl * Φ.Φxw = 1 := by
        rw [← hSLP.1]; dsimp only [Acl]; rw [huw_K]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
      have hR : Acl * (Gx * obsShiftOp sys * Φhx + Φhx) = 1 := by
        calc
          Acl * (Gx * obsShiftOp sys * Φhx + Φhx)
              = (Acl * Gx) * obsShiftOp sys * Φhx + Acl * Φhx := by
                simp only [Matrix.mul_add, Matrix.mul_assoc]
          _ = (stateTransitionOp sys + innovGainOp sys * obsShiftOp sys) * Φhx := by
                rw [hAclGx]; dsimp only [Acl]
                simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]; abel
          _ = 1 := obsStateResp_left_inv_innov sys
      rw [Matrix.mul_sub, hL1, hR, sub_self]
    exact sub_eq_zero.mp (by simpa only [← Matrix.mul_assoc, hinv, Matrix.one_mul,
      Matrix.mul_zero] using congrArg (Acl⁻¹ * ·) hAcl_eq)
  have huw : Φ.Φuw = Gu * obsShiftOp sys * Φhx := by
    rw [huw_K, hxw, hGu_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hxe : Φ.Φxe = Gx * (obsShiftOp sys * Φhy + 1) + Φhy := by
    have hAcl_eq : Acl * (Φ.Φxe - (Gx * (obsShiftOp sys * Φhy + 1) + Φhy)) = 0 := by
      have hL2 : Acl * Φ.Φxe = inputShiftOp sys * K := by
        have h2 := hSLP.2.1; rw [hue_K] at h2
        calc
          Acl * Φ.Φxe = stateTransitionOp sys * Φ.Φxe -
              inputShiftOp sys * (K * (1 + obsShiftOp sys * Φ.Φxe)) + inputShiftOp sys * K := by
            dsimp only [Acl]
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel
          _ = inputShiftOp sys * K := by rw [h2, zero_add]
      have hR : Acl * (Gx * (obsShiftOp sys * Φhy + 1) + Φhy) = inputShiftOp sys * K := by
        calc
          Acl * (Gx * (obsShiftOp sys * Φhy + 1) + Φhy)
              = (Acl * Gx) * (obsShiftOp sys * Φhy + 1) + Acl * Φhy := by
                rw [Matrix.mul_add, Matrix.mul_assoc]
          _ = (innovGainOp sys * (1 + obsShiftOp sys * Φhy) + stateTransitionOp sys * Φhy) +
                inputShiftOp sys * K := by
                rw [hAclGx]; dsimp only [Acl]
                simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one,
                  Matrix.mul_assoc]; abel
          _ = inputShiftOp sys * K := by
                rw [← neg_stateTransitionOp_mul_obsMeasResp sys, neg_add_cancel, zero_add]
      rw [Matrix.mul_sub, hL2, hR, sub_self]
    exact sub_eq_zero.mp (by simpa only [← Matrix.mul_assoc, hinv, Matrix.one_mul,
      Matrix.mul_zero] using congrArg (Acl⁻¹ * ·) hAcl_eq)
  have hue : Φ.Φue = Gu * (obsShiftOp sys * Φhy + 1) := by
    rw [hue_K, hxe, hGu_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  exact ⟨hxw, huw, hxe, hue⟩

omit [DecidableEq nu] in
/-- Trajectory-level orthogonal decomposition $\Delta\mathbf{x} = \mathbf{G}_x\bm{\nu} +
\mathbf{d}$ and $\Delta\mathbf{u} = \mathbf{G}_u\bm{\nu}$ (`eq:quad_split`, L1121–1125). -/
theorem trajectory_eq_innov_add_estError {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ)
    (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ) :
    let d := estErrorProcResp sys *ᵥ w + estErrorMeasResp sys *ᵥ e
    let ν := obsShiftOp sys *ᵥ d + measNoiseScaleOp sys *ᵥ e
    Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e) =
        innovStateGain sys Φ *ᵥ ν + d ∧
      Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e) =
        innovInputGain sys Φ *ᵥ ν := by
  intro d ν; rcases slpResponse_eq_innov_decomp hCausal hSLP with ⟨hxw, huw, hxe, hue⟩
  dsimp only [ν, d, estErrorProcResp, estErrorMeasResp]; rw [hxw, huw, hxe, hue]
  refine ⟨?_, ?_⟩ <;>
    (simp only [add_mulVec, mulVec_add, mulVec_mulVec, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]; abel)

/-- Control-subproblem innovation cost $J_{\mathrm{ctrl}}$ (`eq:J_ctrl`, L1147–1154). -/
noncomputable def ctrlInnovCost (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (Gx : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ)
    (Gu : Matrix (Fin T × nu) (Fin T × ny) ℝ) : ℝ :=
  (∑ k : Fin T,
    ((Q * ∑ j : Fin T,
        blkGet Gx k.castSucc j * innovCovBlock sys j * (blkGet Gx k.castSucc j)ᵀ).trace +
     (R * ∑ j : Fin T,
        blkGet Gu k j * innovCovBlock sys j * (blkGet Gu k j)ᵀ).trace)) +
  (P * ∑ j : Fin T,
    blkGet Gx (Fin.last T) j * innovCovBlock sys j * (blkGet Gx (Fin.last T) j)ᵀ).trace

/-- Estimation-subproblem cost $J_{\mathrm{obs}}$ (`eq:J_obs`, L1155–1158). -/
noncomputable def obsErrorCost (sys : LTVSystemData T nx nu ny) (Q P : Matrix nx nx ℝ) : ℝ :=
  (∑ k : Fin T, (Q * kalmanPredCov sys k.castSucc).trace) +
    (P * kalmanPredCov sys (Fin.last T)).trace

omit [DecidableEq nx] [DecidableEq nu] in
/-- Unfolding equation for `ctrlInnovCost`. -/
theorem ctrlInnovCost_def (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (Gx : Matrix (Fin (T + 1) × nx) (Fin T × ny) ℝ)
    (Gu : Matrix (Fin T × nu) (Fin T × ny) ℝ) :
    ctrlInnovCost sys Q P R Gx Gu =
      (∑ k : Fin T,
        ((Q * ∑ j : Fin T,
            blkGet Gx k.castSucc j * innovCovBlock sys j * (blkGet Gx k.castSucc j)ᵀ).trace +
         (R * ∑ j : Fin T,
            blkGet Gu k j * innovCovBlock sys j * (blkGet Gu k j)ᵀ).trace)) +
      (P * ∑ j : Fin T,
        blkGet Gx (Fin.last T) j * innovCovBlock sys j * (blkGet Gx (Fin.last T) j)ᵀ).trace := by
  unfold ctrlInnovCost; rfl

omit [Fintype nu] [DecidableEq nx] [DecidableEq nu] in
/-- Unfolding equation for `obsErrorCost`. -/
theorem obsErrorCost_def (sys : LTVSystemData T nx nu ny) (Q P : Matrix nx nx ℝ) :
    obsErrorCost sys Q P =
      (∑ k : Fin T, (Q * kalmanPredCov sys k.castSucc).trace) +
        (P * kalmanPredCov sys (Fin.last T)).trace := by
  unfold obsErrorCost; rfl

private lemma gram_blkDiagOp_blkGet {m p : ℕ} {α β : Type*} [Fintype β]
    (X : Matrix (Fin m × α) (Fin p × β) ℝ) (D : Fin p → Matrix β β ℝ) (k : Fin m) :
    ∑ j : Fin p, blkGet X k j * D j * (D j)ᵀ * (blkGet X k j)ᵀ =
      blkGet (X * blkDiagOp D * (X * blkDiagOp D)ᵀ) k k := by
  rw [blkGet_mul_transpose_self]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : blkGet (X * blkDiagOp D) k j = blkGet X k j * D j := by
    rw [blkGet_mul, Finset.sum_eq_single j]; · rw [blkGet_blkDiagOp_self]
    · intro r _ hr
      rw [blkGet_blkDiagOp, ite_eq_right_iff.mpr (fun h ↦ absurd h hr), Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hj]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype nu] [DecidableEq nu] in
private lemma blkGet_sandwich_innovCov {m : ℕ} {α : Type*} (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef)
    (G : Matrix (Fin m × α) (Fin T × ny) ℝ) (k : Fin m) :
    blkGet (G * (innovProcResp sys * (innovProcResp sys)ᵀ +
        innovMeasResp sys * (innovMeasResp sys)ᵀ) * Gᵀ) k k =
      ∑ j : Fin T, blkGet G k j * innovCovBlock sys j * (blkGet G k j)ᵀ := by
  rw [blkGet_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blkGet_transpose, blkGet_mul, Finset.sum_eq_single j]
  · rw [innovCov_blkGet sys hF j j, ite_eq_left rfl]
  · intro r _ hr; rw [innovCov_blkGet sys hF r j, ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
      Matrix.mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

omit [DecidableEq nu] in
private lemma state_cov_split (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef)
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) (k : Fin (T + 1)) :
    (∑ j : Fin (T + 1), blkGet Φ.Φxw k j * blkGet (procNoiseScaleOp sys) j j *
        (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φxw k j)ᵀ) +
      (∑ j : Fin T, blkGet Φ.Φxe k j * sys.F j * (sys.F j)ᵀ * (blkGet Φ.Φxe k j)ᵀ) =
      (∑ j : Fin T, blkGet (innovStateGain sys Φ) k j * innovCovBlock sys j *
        (blkGet (innovStateGain sys Φ) k j)ᵀ) + kalmanPredCov sys k := by
  rw [gram_blkDiagOp_blkGet Φ.Φxw _, ← procNoiseScaleOp_eq_blkDiag sys,
    gram_blkDiagOp_blkGet Φ.Φxe sys.F, ← measNoiseScaleOp_eq_blkDiag sys]
  rcases slpResponse_eq_innov_decomp hCausal hSLP with ⟨hxw, _, hxe, _⟩
  set Gx := innovStateGain sys Φ
  have hXw : Φ.Φxw * procNoiseScaleOp sys = Gx * innovProcResp sys + estErrorProcResp sys := by
    rw [hxw]; dsimp only [innovProcResp, estErrorProcResp]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hXe : Φ.Φxe * measNoiseScaleOp sys = Gx * innovMeasResp sys + estErrorMeasResp sys := by
    rw [hxe]; dsimp only [innovMeasResp, estErrorMeasResp]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
  have hexp : Φ.Φxw * procNoiseScaleOp sys * (Φ.Φxw * procNoiseScaleOp sys)ᵀ +
      Φ.Φxe * measNoiseScaleOp sys * (Φ.Φxe * measNoiseScaleOp sys)ᵀ =
      Gx * (innovProcResp sys * (innovProcResp sys)ᵀ +
          innovMeasResp sys * (innovMeasResp sys)ᵀ) * Gxᵀ +
        (estErrorProcResp sys * (estErrorProcResp sys)ᵀ +
          estErrorMeasResp sys * (estErrorMeasResp sys)ᵀ) +
        Gx * (innovProcResp sys * (estErrorProcResp sys)ᵀ +
          innovMeasResp sys * (estErrorMeasResp sys)ᵀ) +
        (Gx * (innovProcResp sys * (estErrorProcResp sys)ᵀ +
          innovMeasResp sys * (estErrorMeasResp sys)ᵀ))ᵀ := by
    rw [hXw, hXe]; simp only [Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have hcross0 : blkGet (Gx * (innovProcResp sys * (estErrorProcResp sys)ᵀ +
      innovMeasResp sys * (estErrorMeasResp sys)ᵀ)) k k = 0 := by
    rw [blkGet_mul]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j.1 < k.1
    · rw [innov_estError_crossCov_eq_zero sys hF hjk, Matrix.mul_zero]
    · rw [isStrictBlockLowerTri_innovStateGain hCausal hSLP k j (Nat.le_of_not_gt hjk),
        Matrix.zero_mul]
  have hblk := congrArg (fun M ↦ blkGet M k k) hexp
  rw [blkGet_add, blkGet_add, blkGet_add, blkGet_add, blkGet_transpose, hcross0,
    Matrix.transpose_zero, add_zero, add_zero, blkGet_sandwich_innovCov sys hF Gx k,
    estErrorCov_diag_eq_kalmanPredCov sys hF k] at hblk
  exact hblk

omit [DecidableEq nu] in
private lemma input_cov_split (sys : LTVSystemData T nx nu ny)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef)
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) (k : Fin T) :
    (∑ j : Fin (T + 1), blkGet Φ.Φuw k j * blkGet (procNoiseScaleOp sys) j j *
        (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φuw k j)ᵀ) +
      (∑ j : Fin T, blkGet Φ.Φue k j * sys.F j * (sys.F j)ᵀ * (blkGet Φ.Φue k j)ᵀ) =
      ∑ j : Fin T, blkGet (innovInputGain sys Φ) k j * innovCovBlock sys j *
        (blkGet (innovInputGain sys Φ) k j)ᵀ := by
  rw [gram_blkDiagOp_blkGet Φ.Φuw _, ← procNoiseScaleOp_eq_blkDiag sys,
    gram_blkDiagOp_blkGet Φ.Φue sys.F, ← measNoiseScaleOp_eq_blkDiag sys]
  rcases slpResponse_eq_innov_decomp hCausal hSLP with ⟨_, huw, _, hue⟩
  set Gu := innovInputGain sys Φ
  have hUw : Φ.Φuw * procNoiseScaleOp sys = Gu * innovProcResp sys := by
    rw [huw]; dsimp only [innovProcResp, estErrorProcResp]; simp only [Matrix.mul_assoc]
  have hUe : Φ.Φue * measNoiseScaleOp sys = Gu * innovMeasResp sys := by
    rw [hue]; dsimp only [innovMeasResp, estErrorMeasResp]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
  have hexp : Φ.Φuw * procNoiseScaleOp sys * (Φ.Φuw * procNoiseScaleOp sys)ᵀ +
      Φ.Φue * measNoiseScaleOp sys * (Φ.Φue * measNoiseScaleOp sys)ᵀ =
      Gu * (innovProcResp sys * (innovProcResp sys)ᵀ +
        innovMeasResp sys * (innovMeasResp sys)ᵀ) * Guᵀ := by
    rw [hUw, hUe]
    simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hblk := congrArg (fun M ↦ blkGet M k k) hexp
  rw [blkGet_add, blkGet_sandwich_innovCov sys hF Gu k] at hblk; exact hblk

omit [DecidableEq nx] [DecidableEq nu] [DecidableEq ny] in
/-- Expanded block-trace expression for `lqgObjectiveCost`. -/
theorem lqgObjectiveCost_eq_expanded (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (Φ : SLSResponse T nx nu ny) :
    lqgObjectiveCost sys Q P R Φ =
      (∑ k : Fin T,
        ((Q * ((∑ j : Fin (T + 1), blkGet Φ.Φxw k.castSucc j * blkGet (procNoiseScaleOp sys) j j *
              (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φxw k.castSucc j)ᵀ) +
            ∑ j : Fin T, blkGet Φ.Φxe k.castSucc j * sys.F j * (sys.F j)ᵀ *
              (blkGet Φ.Φxe k.castSucc j)ᵀ)).trace +
         (R * ((∑ j : Fin (T + 1), blkGet Φ.Φuw k j * blkGet (procNoiseScaleOp sys) j j *
              (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φuw k j)ᵀ) +
            ∑ j : Fin T, blkGet Φ.Φue k j * sys.F j * (sys.F j)ᵀ *
              (blkGet Φ.Φue k j)ᵀ)).trace)) +
      (P * ((∑ j : Fin (T + 1), blkGet Φ.Φxw (Fin.last T) j * blkGet (procNoiseScaleOp sys) j j *
            (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φxw (Fin.last T) j)ᵀ) +
          ∑ j : Fin T, blkGet Φ.Φxe (Fin.last T) j * sys.F j * (sys.F j)ᵀ *
            (blkGet Φ.Φxe (Fin.last T) j)ᵀ)).trace := by
  rw [lqgObjectiveCost_def]; simp only [Fin.last, Matrix.mul_add]

omit [DecidableEq nu] in
/-- Exact separation decomposition of the LQG objective (`eq:cost_decomposition`, L1141–1159):
for every causal SLP-feasible `Φ`, `lqgObjectiveCost` splits into `ctrlInnovCost` plus
`obsErrorCost`. -/
theorem lqgObjectiveCost_eq_ctrlInnovCost_add_obsErrorCost (sys : LTVSystemData T nx nu ny)
    (Q P : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (hF : ∀ j : Fin T, (sys.F j * (sys.F j)ᵀ).PosDef)
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) :
    lqgObjectiveCost sys Q P R Φ =
      ctrlInnovCost sys Q P R (innovStateGain sys Φ) (innovInputGain sys Φ) +
        obsErrorCost sys Q P := by
  rw [lqgObjectiveCost_eq_expanded]
  have hsum : ∀ k : Fin T,
      (Q * ((∑ j : Fin (T + 1), blkGet Φ.Φxw k.castSucc j * blkGet (procNoiseScaleOp sys) j j *
            (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φxw k.castSucc j)ᵀ) +
          ∑ j : Fin T, blkGet Φ.Φxe k.castSucc j * sys.F j * (sys.F j)ᵀ *
            (blkGet Φ.Φxe k.castSucc j)ᵀ)).trace +
        (R * ((∑ j : Fin (T + 1), blkGet Φ.Φuw k j * blkGet (procNoiseScaleOp sys) j j *
            (blkGet (procNoiseScaleOp sys) j j)ᵀ * (blkGet Φ.Φuw k j)ᵀ) +
          ∑ j : Fin T, blkGet Φ.Φue k j * sys.F j * (sys.F j)ᵀ *
            (blkGet Φ.Φue k j)ᵀ)).trace =
      ((Q * ∑ j : Fin T, blkGet (innovStateGain sys Φ) k.castSucc j * innovCovBlock sys j *
          (blkGet (innovStateGain sys Φ) k.castSucc j)ᵀ).trace +
        (R * ∑ j : Fin T, blkGet (innovInputGain sys Φ) k j * innovCovBlock sys j *
          (blkGet (innovInputGain sys Φ) k j)ᵀ).trace) +
        (Q * kalmanPredCov sys k.castSucc).trace := fun k ↦ by
    rw [state_cov_split sys hF hCausal hSLP k.castSucc,
      input_cov_split sys hF hCausal hSLP k, Matrix.mul_add, Matrix.trace_add]; ring
  simp_rw [hsum, Finset.sum_add_distrib]
  rw [state_cov_split sys hF hCausal hSLP (Fin.last T), Matrix.mul_add, Matrix.trace_add]
  dsimp only [ctrlInnovCost, obsErrorCost]; simp only [Finset.sum_add_distrib]; abel_nf

end CostDecomposition

end

end Papers.arxiv_2604_24894
