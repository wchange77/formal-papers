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

import Mathlib.Tactic.Ring

/-!
# Output-Feedback System Level Parameterization

Block lower-triangular invertibility (`blkTriInv`) and the affine System Level Parameterization
(`prop:slp`, `eq:slp_convex`) with gain recovery $\mathbf{K} = \mathbf{\Phi}^{\mathrm{ue}} -
\mathbf{\Phi}^{\mathrm{uw}} (\mathbf{\Phi}^{\mathrm{xw}})^{-1} \mathbf{\Phi}^{\mathrm{xe}}$.

## Main declarations

- `blkTriInv`, `isUnit_of_isBlockLowerTri_diag_one`, `isUnit_blkDiagOp`, `isUnit_Φxw`,
  `isStrictBlockLowerTri_recoverControllerGain`, `isUnit_closedLoopStateOp`.
- `recoverControllerGain_mul_obsShiftOp`, `slp_realizes`, `slp_forward`, `slpResponseOfGain`,
  `slp_converse`, `slp_constraints_of_closedLoop`, `slp_iff`.

## Source correspondence

`main_arxiv.tex`, Section IV (`eq:stacked_LTV`–`eq:slp_convex`,
`prop:slp`, L396–438). Source discrepancies: None.
-/

namespace Papers.arxiv_2604_24894

open Matrix BigOperators

public section

section BlockTriangularInverse

variable {m : ℕ} {α : Type*}

/-- Diagonal blocks of a product of block lower-triangular matrices equal block products. -/
theorem blkGet_mul_diag_of_isBlockLowerTri {β γ : Type*} [Fintype β]
    {M : Matrix (Fin m × α) (Fin m × β) ℝ} {N : Matrix (Fin m × β) (Fin m × γ) ℝ}
    (hM : IsBlockLowerTri M) (hN : IsBlockLowerTri N) (k : Fin m) :
    blkGet (M * N) k k = blkGet M k k * blkGet N k k := by
  rw [blkGet_mul]
  refine Finset.sum_eq_single k (fun r _ hr ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hr (Fin.ext h)) with hrk | hkr
  · rw [hN r k hrk, Matrix.mul_zero]
  · rw [hM k r hkr, Matrix.zero_mul]

section
variable [Fintype α] [DecidableEq α]

private def blkTriInvCol (M : Matrix (Fin m × α) (Fin m × α) ℝ) (j : Fin m) : ℕ → Matrix α α ℝ
  | k => if hk : k < m then (if k = j.1 then 1 else 0) -
      ∑ r : Fin k, blkGet M ⟨k, hk⟩ ⟨r.1, Nat.lt_trans r.isLt hk⟩ * blkTriInvCol M j r.1 else 0
termination_by k => k
decreasing_by exact r.isLt

private lemma blkTriInvCol_eq (M : Matrix (Fin m × α) (Fin m × α) ℝ) (j : Fin m) {k : ℕ}
    (hk : k < m) : blkTriInvCol M j k = (if k = j.1 then 1 else 0) -
      ∑ r : Fin k, blkGet M ⟨k, hk⟩ ⟨r.1, Nat.lt_trans r.isLt hk⟩ * blkTriInvCol M j r.1 := by
  rw [blkTriInvCol]; simp only [hk, ↓reduceDIte]

/-- Forward-substitution inverse for unit-diagonal block lower-triangular matrices (`prop:slp`). -/
def blkTriInv (M : Matrix (Fin m × α) (Fin m × α) ℝ) : Matrix (Fin m × α) (Fin m × α) ℝ :=
  blkOf fun k j ↦ blkTriInvCol M j k.1

/-- Recursive block formula for `blkTriInv M`. -/
theorem blkGet_blkTriInv (M : Matrix (Fin m × α) (Fin m × α) ℝ) (k j : Fin m) :
    blkGet (blkTriInv M) k j = (if k = j then 1 else 0) - ∑ r : Fin k.1,
      blkGet M k ⟨r.1, Nat.lt_trans r.isLt k.isLt⟩ *
        blkGet (blkTriInv M) ⟨r.1, Nat.lt_trans r.isLt k.isLt⟩ j := by
  rw [blkTriInv, blkGet_blkOf, blkTriInvCol_eq M j k.isLt]
  simp only [Fin.ext_iff, Fin.eta, blkGet_blkOf]

/-- `blkTriInv M` is block lower triangular. -/
theorem isBlockLowerTri_blkTriInv (M : Matrix (Fin m × α) (Fin m × α) ℝ) :
    IsBlockLowerTri (blkTriInv M) := by
  intro k j hkj
  suffices h : ∀ n : ℕ, ∀ hn : n < m, n < j.1 → blkGet (blkTriInv M) ⟨n, hn⟩ j = 0 from
    h k.1 k.isLt hkj
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hnj; rw [blkGet_blkTriInv]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hnj)),
      Finset.sum_eq_zero fun r _ ↦ by
        rw [ih r.1 r.isLt (Nat.lt_trans r.isLt hn) (Nat.lt_trans r.isLt hnj), Matrix.mul_zero],
      sub_zero]

/-- Every diagonal block of `blkTriInv M` is `1`. -/
theorem blkGet_blkTriInv_self (M : Matrix (Fin m × α) (Fin m × α) ℝ) (k : Fin m) :
    blkGet (blkTriInv M) k k = 1 := by
  rw [blkGet_blkTriInv, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_zero fun r _ ↦
    by rw [isBlockLowerTri_blkTriInv M ⟨r.1, Nat.lt_trans r.isLt k.isLt⟩ k r.isLt,
      Matrix.mul_zero], sub_zero]

/-- Right-inverse identity `M * blkTriInv M = 1` for unit-diagonal block lower-triangular `M`. -/
theorem mul_blkTriInv {M : Matrix (Fin m × α) (Fin m × α) ℝ} (hTri : IsBlockLowerTri M)
    (hDiag : ∀ k : Fin m, blkGet M k k = 1) : M * blkTriInv M = 1 := by
  refine blkMatrix_ext fun k j ↦ ?_; rw [blkGet_mul, blkGet_one]
  have hsum : ∑ r : Fin m, blkGet M k r * blkGet (blkTriInv M) r j =
      blkGet M k k * blkGet (blkTriInv M) k j + ∑ r : Fin k.1, blkGet M k
        ⟨r.1, Nat.lt_trans r.isLt k.isLt⟩ * blkGet (blkTriInv M) ⟨r.1, Nat.lt_trans r.isLt k.isLt⟩
          j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; congr 1; symm
    refine Finset.sum_of_injOn (fun r : Fin k.1 ↦ (⟨r.1, Nat.lt_trans r.isLt k.isLt⟩ : Fin m))
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h ↦ Nat.ne_of_lt r.isLt (congrArg Fin.val h), Finset.mem_univ _⟩))
      (fun r hr him ↦ ?_) (fun _ _ ↦ rfl)
    rcases Finset.mem_erase.mp (Finset.mem_coe.mp hr) with ⟨hne, _⟩
    rw [hTri k r (Nat.lt_of_not_ge fun hle ↦ him ⟨⟨r.1, Nat.lt_of_le_of_ne hle
      (fun h ↦ hne (Fin.ext h))⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩), Matrix.zero_mul]
  rw [hsum, hDiag k, Matrix.one_mul, blkGet_blkTriInv]; abel

/-- Left-inverse identity `blkTriInv M * M = 1` for unit-diagonal block lower-triangular `M`. -/
theorem blkTriInv_mul {M : Matrix (Fin m × α) (Fin m × α) ℝ} (hTri : IsBlockLowerTri M)
    (hDiag : ∀ k : Fin m, blkGet M k k = 1) : blkTriInv M * M = 1 :=
  _root_.mul_eq_one_comm.mp (mul_blkTriInv hTri hDiag)

/-- `blkTriInv M` agrees with `M⁻¹` when `M` is block lower triangular with diagonal `1`. -/
theorem blkTriInv_eq_inv {M : Matrix (Fin m × α) (Fin m × α) ℝ} (hTri : IsBlockLowerTri M)
    (hDiag : ∀ k : Fin m, blkGet M k k = 1) : blkTriInv M = M⁻¹ :=
  (Matrix.inv_eq_right_inv (mul_blkTriInv hTri hDiag)).symm

/-- Any square block lower-triangular matrix with identity diagonal blocks is a unit. -/
theorem isUnit_of_isBlockLowerTri_diag_one {M : Matrix (Fin m × α) (Fin m × α) ℝ}
    (hTri : IsBlockLowerTri M) (hDiag : ∀ k : Fin m, blkGet M k k = 1) : IsUnit M :=
  ⟨⟨M, blkTriInv M, mul_blkTriInv hTri hDiag, blkTriInv_mul hTri hDiag⟩, rfl⟩

/-- `M⁻¹` is block lower triangular when `M` is block lower triangular with diagonal `1`. -/
theorem isBlockLowerTri_inv_of_isBlockLowerTri_diag_one {M : Matrix (Fin m × α) (Fin m × α) ℝ}
    (hTri : IsBlockLowerTri M) (hDiag : ∀ k : Fin m, blkGet M k k = 1) : IsBlockLowerTri M⁻¹ := by
  rw [← blkTriInv_eq_inv hTri hDiag]; exact isBlockLowerTri_blkTriInv M

/-- Every diagonal block of `M⁻¹` is `1` when `M` is block lower triangular with diagonal `1`. -/
theorem blkGet_inv_diag_of_isBlockLowerTri_diag_one {M : Matrix (Fin m × α) (Fin m × α) ℝ}
    (hTri : IsBlockLowerTri M) (hDiag : ∀ k : Fin m, blkGet M k k = 1) (k : Fin m) :
    blkGet M⁻¹ k k = 1 := by rw [← blkTriInv_eq_inv hTri hDiag]; exact blkGet_blkTriInv_self M k

/-- `blkDiagOp D` is a unit whenever every diagonal block `D k` is a unit. -/
theorem isUnit_blkDiagOp {D : Fin m → Matrix α α ℝ} (hD : ∀ k : Fin m, IsUnit (D k)) :
    IsUnit (blkDiagOp D) := by
  have hmul : blkDiagOp D * blkDiagOp (fun k ↦ (D k)⁻¹) = 1 := by
    refine blkMatrix_ext fun k j ↦ ?_; rw [blkGet_mul, blkGet_one]
    refine (Finset.sum_eq_single k (fun r _ hr ↦ by
      simp only [blkGet_blkDiagOp, hr.symm, ↓reduceIte, Matrix.zero_mul])
      (fun h ↦ absurd (Finset.mem_univ k) h)).trans ?_
    by_cases hkj : k = j
    · subst hkj; simpa only [blkGet_blkDiagOp_self, ↓reduceIte] using
        Matrix.mul_nonsing_inv (D k) ((Matrix.isUnit_iff_isUnit_det (D k)).mp (hD k))
    · simp only [blkGet_blkDiagOp, hkj, ↓reduceIte, Matrix.mul_zero]
  exact ⟨⟨blkDiagOp D, blkDiagOp (fun k ↦ (D k)⁻¹), hmul, _root_.mul_eq_one_comm.mp hmul⟩, rfl⟩

end
end BlockTriangularInverse

section SystemOperatorsAndCausality

variable {T : ℕ} {nx nu ny : Type*}

/-- Every diagonal block of `stateTransitionOp sys` equals `1`. -/
theorem blkGet_stateTransitionOp_self [DecidableEq nx] (sys : LTVSystemData T nx nu ny)
    (k : Fin (T + 1)) : blkGet (stateTransitionOp sys) k k = 1 := by
  rw [blkGet_stateTransitionOp, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    dite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero]

/-- `stateTransitionOp sys` ($\mathbf{I} - \mathbf{Z}\mathbf{A}$) is a unit. -/
theorem isUnit_stateTransitionOp [Fintype nx] [DecidableEq nx] (sys : LTVSystemData T nx nu ny) :
    IsUnit (stateTransitionOp sys) :=
  isUnit_of_isBlockLowerTri_diag_one (isBlockLowerTri_stateTransitionOp sys)
    (blkGet_stateTransitionOp_self sys)

/-- `(stateTransitionOp sys)⁻¹` is block lower triangular. -/
theorem isBlockLowerTri_inv_stateTransitionOp [Fintype nx] [DecidableEq nx]
    (sys : LTVSystemData T nx nu ny) : IsBlockLowerTri (stateTransitionOp sys)⁻¹ :=
  isBlockLowerTri_inv_of_isBlockLowerTri_diag_one (isBlockLowerTri_stateTransitionOp sys)
    (blkGet_stateTransitionOp_self sys)

/-- `procNoiseScaleOp sys` is a unit when `sys.Ξ` and each `sys.E j` are units. -/
theorem isUnit_procNoiseScaleOp [Fintype nx] [DecidableEq nx] {sys : LTVSystemData T nx nu ny}
    (hΞ : IsUnit sys.Ξ) (hE : ∀ j : Fin T, IsUnit (sys.E j)) : IsUnit (procNoiseScaleOp sys) :=
  isUnit_blkDiagOp (fun k ↦ Fin.cases hΞ hE k)

/-- `measNoiseScaleOp sys` is a unit when each `sys.F j` is a unit. -/
theorem isUnit_measNoiseScaleOp [Fintype ny] [DecidableEq ny] {sys : LTVSystemData T nx nu ny}
    (hF : ∀ j : Fin T, IsUnit (sys.F j)) : IsUnit (measNoiseScaleOp sys) := isUnit_blkDiagOp hF

/-- $\mathbf{M} - \mathbf{Z}\mathbf{B}\mathbf{K}\mathbf{Z}\mathbf{C}$ is block lower
triangular when $\mathbf{K}$ is block lower triangular. -/
theorem isBlockLowerTri_closedLoopStateOp [Fintype nu] [Fintype ny] [DecidableEq nx]
    (sys : LTVSystemData T nx nu ny) {K : Matrix (Fin T × nu) (Fin T × ny) ℝ}
    (hK : IsBlockLowerTri K) :
    IsBlockLowerTri (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys) :=
  (isBlockLowerTri_stateTransitionOp sys).sub
    (((isStrictBlockLowerTri_inputShiftOp sys).mul_isBlockLowerTri hK).mul_isBlockLowerTri
      (isBlockLowerTri_obsShiftOp sys)).isBlockLowerTri

/-- Diagonal blocks of $\mathbf{M} - \mathbf{Z}\mathbf{B}\mathbf{K}\mathbf{Z}\mathbf{C}$
equal `1` for block lower-triangular $\mathbf{K}$. -/
theorem blkGet_closedLoopStateOp_self [Fintype nu] [Fintype ny] [DecidableEq nx]
    (sys : LTVSystemData T nx nu ny) {K : Matrix (Fin T × nu) (Fin T × ny) ℝ}
    (hK : IsBlockLowerTri K) (k : Fin (T + 1)) :
    blkGet (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys) k k = 1 := by
  rw [blkGet_sub, blkGet_stateTransitionOp_self sys k,
    (((isStrictBlockLowerTri_inputShiftOp sys).mul_isBlockLowerTri hK).mul_isBlockLowerTri
      (isBlockLowerTri_obsShiftOp sys)) k k le_rfl, sub_zero]

section
variable [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]

/-- State-transition form of `IsStackedLTVTrajectory`. -/
theorem isStackedLTVTrajectory_iff_stateTransitionOp (sys : LTVSystemData T nx nu ny)
    (Δx : Fin (T + 1) × nx → ℝ) (Δu : Fin T × nu → ℝ) (Δy : Fin T × ny → ℝ)
    (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ) :
    IsStackedLTVTrajectory sys Δx Δu Δy w e ↔
      stateTransitionOp sys *ᵥ Δx - inputShiftOp sys *ᵥ Δu = procNoiseScaleOp sys *ᵥ w ∧
        Δy = obsShiftOp sys *ᵥ Δx + measNoiseScaleOp sys *ᵥ e := by
  rw [isStackedLTVTrajectory_def, show stateTransitionOp sys *ᵥ Δx = Δx - stateShiftA sys *ᵥ Δx by
    rw [stateTransitionOp_def, sub_mulVec, one_mulVec]]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (ext i; have hi := congr_fun h i; dsimp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith)

/-- Every diagonal block of `Φ.Φxw` is `1` for causal SLP-feasible `Φ` (`prop:slp`). -/
theorem blkGet_Φxw_self {sys : LTVSystemData T nx nu ny} {Φ : SLSResponse T nx nu ny}
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ)
    (k : Fin (T + 1)) : blkGet Φ.Φxw k k = 1 := by
  have hblk := congrArg (fun X ↦ blkGet X k k) hSLP.1
  rw [blkGet_sub, blkGet_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    blkGet_mul_diag_of_isBlockLowerTri (isBlockLowerTri_stateTransitionOp sys) hCausal.1 k,
    blkGet_stateTransitionOp_self sys k, Matrix.one_mul,
    (isStrictBlockLowerTri_inputShiftOp sys).mul_isBlockLowerTri hCausal.2.1 k k le_rfl,
    sub_zero] at hblk
  exact hblk

/-- `Φ.Φxw` is a unit for any causal SLP-feasible response (`prop:slp`). -/
theorem isUnit_Φxw {sys : LTVSystemData T nx nu ny} {Φ : SLSResponse T nx nu ny}
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ) : IsUnit Φ.Φxw :=
  isUnit_of_isBlockLowerTri_diag_one hCausal.1 (blkGet_Φxw_self hCausal hSLP)

/-- `(Φ.Φxw)⁻¹` is block lower triangular for any causal SLP-feasible response. -/
theorem isBlockLowerTri_inv_Φxw {sys : LTVSystemData T nx nu ny} {Φ : SLSResponse T nx nu ny}
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ) :
    IsBlockLowerTri Φ.Φxw⁻¹ :=
  isBlockLowerTri_inv_of_isBlockLowerTri_diag_one hCausal.1 (blkGet_Φxw_self hCausal hSLP)

/-- `recoverControllerGain Φ` is strictly block lower triangular for causal SLP-feasible `Φ`. -/
theorem isStrictBlockLowerTri_recoverControllerGain {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) : IsStrictBlockLowerTri (recoverControllerGain Φ) := by
  rw [recoverControllerGain_def]; exact hCausal.2.2.2.sub
    ((hCausal.2.1.mul (isBlockLowerTri_inv_Φxw hCausal hSLP)).mul_isStrictBlockLowerTri
      hCausal.2.2.1)

/-- `recoverControllerGain Φ` is block lower triangular for causal SLP-feasible `Φ`. -/
theorem isBlockLowerTri_recoverControllerGain {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) : IsBlockLowerTri (recoverControllerGain Φ) :=
  (isStrictBlockLowerTri_recoverControllerGain hCausal hSLP).isBlockLowerTri

/-- $\mathbf{M} - \mathbf{Z}\mathbf{B}\mathbf{K}\mathbf{Z}\mathbf{C}$ is a unit when
$\mathbf{K}$ is block lower triangular. -/
theorem isUnit_closedLoopStateOp (sys : LTVSystemData T nx nu ny)
    {K : Matrix (Fin T × nu) (Fin T × ny) ℝ} (hK : IsBlockLowerTri K) :
    IsUnit (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys) :=
  isUnit_of_isBlockLowerTri_diag_one (isBlockLowerTri_closedLoopStateOp sys hK)
    (blkGet_closedLoopStateOp_self sys hK)

/-- $(\mathbf{M} - \mathbf{Z}\mathbf{B}\mathbf{K}\mathbf{Z}\mathbf{C})^{-1}$ is block lower
triangular when $\mathbf{K}$ is block lower triangular. -/
theorem isBlockLowerTri_inv_closedLoopStateOp (sys : LTVSystemData T nx nu ny)
    {K : Matrix (Fin T × nu) (Fin T × ny) ℝ} (hK : IsBlockLowerTri K) :
    IsBlockLowerTri (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹ :=
  isBlockLowerTri_inv_of_isBlockLowerTri_diag_one (isBlockLowerTri_closedLoopStateOp sys hK)
    (blkGet_closedLoopStateOp_self sys hK)

end
end SystemOperatorsAndCausality

section SystemLevelParameterization

variable {T : ℕ} {nx nu ny : Type*} [Fintype nx] [Fintype nu] [Fintype ny] [DecidableEq nx]

private lemma matrix_eq_of_mulVec_eq {α β : Type*} [Fintype β]
    {A B : Matrix α β ℝ} (h : ∀ v : β → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i ↦ h (Pi.single i 1)

/-- Gain-observation identity $\mathbf{K}\mathbf{Z}\mathbf{C} =
\mathbf{\Phi}^{\mathrm{uw}}(\mathbf{\Phi}^{\mathrm{xw}})^{-1}$ (`prop:slp`). -/
theorem recoverControllerGain_mul_obsShiftOp {sys : LTVSystemData T nx nu ny}
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ)
    (hSLP : SatisfiesSLPConstraints sys Φ) :
    recoverControllerGain Φ * obsShiftOp sys = Φ.Φuw * Φ.Φxw⁻¹ := by
  have hInv := Matrix.nonsing_inv_mul Φ.Φxw
    ((Matrix.isUnit_iff_isUnit_det Φ.Φxw).mp (isUnit_Φxw hCausal hSLP))
  have hmul : Φ.Φuw * Φ.Φxw⁻¹ * (1 + Φ.Φxe * obsShiftOp sys) = Φ.Φue * obsShiftOp sys := by
    rw [← eq_add_of_sub_eq hSLP.2.2.1, Matrix.mul_assoc Φ.Φuw _ (Φ.Φxw * _),
      ← Matrix.mul_assoc Φ.Φxw⁻¹ Φ.Φxw, hInv, Matrix.one_mul, sub_eq_zero.mp hSLP.2.2.2]
  rw [Matrix.mul_add, Matrix.mul_one] at hmul; rw [recoverControllerGain_def, Matrix.sub_mul]
  simpa only [Matrix.mul_assoc] using (eq_sub_of_add_eq hmul).symm

/-- Realization direction of `prop:slp`: (`eq:closed_loop_phi`) satisfies (`eq:stacked_LTV`)
and $\Delta\mathbf{u} = \mathrm{recoverControllerGain}(\mathbf{\Phi})\Delta\mathbf{y}$. -/
theorem slp_realizes {sys : LTVSystemData T nx nu ny} {Φ : SLSResponse T nx nu ny}
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ)
    (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ) :
    let Δx := Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)
    let Δu := Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)
    let Δy := obsShiftOp sys *ᵥ Δx + measNoiseScaleOp sys *ᵥ e
    IsStackedLTVTrajectory sys Δx Δu Δy w e ∧ Δu = recoverControllerGain Φ *ᵥ Δy := by
  intro Δx Δu Δy
  have hInv := Matrix.nonsing_inv_mul Φ.Φxw
    ((Matrix.isUnit_iff_isUnit_det Φ.Φxw).mp (isUnit_Φxw hCausal hSLP))
  refine ⟨(isStackedLTVTrajectory_iff_stateTransitionOp sys Δx Δu Δy w e).mpr ⟨?_, rfl⟩, ?_⟩
  · have h1 : stateTransitionOp sys *ᵥ Δx - inputShiftOp sys *ᵥ Δu =
        (stateTransitionOp sys * Φ.Φxw - inputShiftOp sys * Φ.Φuw) *ᵥ (procNoiseScaleOp sys *ᵥ w) +
          (stateTransitionOp sys * Φ.Φxe - inputShiftOp sys * Φ.Φue) *ᵥ
            (measNoiseScaleOp sys *ᵥ e) := by
      dsimp only [Δx, Δu]
      simp only [mulVec_add, sub_mulVec, mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [h1, hSLP.1, hSLP.2.1, one_mulVec, zero_mulVec, add_zero]
  · have h2 : Δu = (Φ.Φuw * Φ.Φxw⁻¹ * Φ.Φxw) *ᵥ (procNoiseScaleOp sys *ᵥ w) +
        (Φ.Φuw * Φ.Φxw⁻¹ * Φ.Φxe + recoverControllerGain Φ) *ᵥ (measNoiseScaleOp sys *ᵥ e) := by
      dsimp only [Δu]; rw [Matrix.mul_assoc Φ.Φuw Φ.Φxw⁻¹ Φ.Φxw, hInv, Matrix.mul_one,
        recoverControllerGain_def, add_sub_cancel]
    rw [h2, ← recoverControllerGain_mul_obsShiftOp hCausal hSLP]; dsimp only [Δy, Δx]
    simp only [mulVec_add, add_mulVec, mulVec_mulVec, Matrix.add_mul, Matrix.mul_assoc]; abel

/-- Forward direction of `prop:slp`: any trajectory satisfying (`eq:stacked_LTV`) with
`Δu = recoverControllerGain Φ *ᵥ Δy` equals (`eq:closed_loop_phi`). -/
theorem slp_forward {sys : LTVSystemData T nx nu ny} {Φ : SLSResponse T nx nu ny}
    (hCausal : IsCausalSLSResponse Φ) (hSLP : SatisfiesSLPConstraints sys Φ)
    {Δx : Fin (T + 1) × nx → ℝ} {Δu : Fin T × nu → ℝ} {Δy : Fin T × ny → ℝ}
    {w : Fin (T + 1) × nx → ℝ} {e : Fin T × ny → ℝ}
    (hTraj : IsStackedLTVTrajectory sys Δx Δu Δy w e)
    (hCtrl : Δu = recoverControllerGain Φ *ᵥ Δy) :
    Δx = Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e) ∧
      Δu = Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e) := by
  let K := recoverControllerGain Φ
  let Acl := stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys
  have hUnitAcl := isUnit_closedLoopStateOp sys (isBlockLowerTri_recoverControllerGain hCausal hSLP)
  have hAcl : ∀ x u y, IsStackedLTVTrajectory sys x u y w e → u = K *ᵥ y → Acl *ᵥ x =
      procNoiseScaleOp sys *ᵥ w + (inputShiftOp sys * K) *ᵥ (measNoiseScaleOp sys *ᵥ e) := by
    intro x u y hT hC
    rcases (isStackedLTVTrajectory_iff_stateTransitionOp sys x u y w e).mp hT with ⟨hx, hy⟩
    rw [show Acl *ᵥ x = stateTransitionOp sys *ᵥ x - inputShiftOp sys *ᵥ
        (K *ᵥ (obsShiftOp sys *ᵥ x)) by
      dsimp only [Acl]; simp only [sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]]
    rw [eq_add_of_sub_eq hx, hC, hy]; simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]; abel
  let Δx₀ := Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)
  have hReal := slp_realizes hCausal hSLP w e
  have hxEq : Δx = Δx₀ := by
    have hEqAcl := (hAcl Δx Δu Δy hTraj hCtrl).trans (hAcl Δx₀ _ _ hReal.1 hReal.2).symm
    simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul Acl
      ((Matrix.isUnit_iff_isUnit_det Acl).mp hUnitAcl), one_mulVec] using
        congrArg (Acl⁻¹ *ᵥ ·) hEqAcl
  exact ⟨hxEq, by rw [hCtrl, hTraj.2, hxEq, ← hReal.2]⟩

section WithDecidableNy

variable [DecidableEq ny]

/-- Closed-loop SLS response associated with controller gain `K` (`prop:slp`). -/
noncomputable def slpResponseOfGain (sys : LTVSystemData T nx nu ny)
    (K : Matrix (Fin T × nu) (Fin T × ny) ℝ) : SLSResponse T nx nu ny where
  Φxw := (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹
  Φxe := (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹ * inputShiftOp sys * K
  Φuw := K * obsShiftOp sys * (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹
  Φue := K * (1 + obsShiftOp sys *
    ((stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹ * inputShiftOp sys * K))

@[simp] lemma slpResponseOfGain_Φxw (sys : LTVSystemData T nx nu ny)
    (K : Matrix (Fin T × nu) (Fin T × ny) ℝ) : (slpResponseOfGain sys K).Φxw =
      (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹ := by rw [slpResponseOfGain]

@[simp] lemma slpResponseOfGain_Φxe (sys : LTVSystemData T nx nu ny)
    (K : Matrix (Fin T × nu) (Fin T × ny) ℝ) : (slpResponseOfGain sys K).Φxe =
      (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹ *
        inputShiftOp sys * K := by rw [slpResponseOfGain]

@[simp] lemma slpResponseOfGain_Φuw (sys : LTVSystemData T nx nu ny)
    (K : Matrix (Fin T × nu) (Fin T × ny) ℝ) : (slpResponseOfGain sys K).Φuw =
      K * obsShiftOp sys * (stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹ := by
  rw [slpResponseOfGain]

@[simp] lemma slpResponseOfGain_Φue (sys : LTVSystemData T nx nu ny)
    (K : Matrix (Fin T × nu) (Fin T × ny) ℝ) : (slpResponseOfGain sys K).Φue = K * (1 +
      obsShiftOp sys * ((stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys)⁻¹ *
        inputShiftOp sys * K)) := by rw [slpResponseOfGain]

/-- When `K` is strictly block lower triangular, `slpResponseOfGain sys K` is causal. -/
theorem isCausalSLSResponse_slpResponseOfGain (sys : LTVSystemData T nx nu ny)
    {K : Matrix (Fin T × nu) (Fin T × ny) ℝ} (hK : IsStrictBlockLowerTri K) :
    IsCausalSLSResponse (slpResponseOfGain sys K) := by
  have hPhi : IsBlockLowerTri (slpResponseOfGain sys K).Φxw := by
    rw [slpResponseOfGain_Φxw]; exact isBlockLowerTri_inv_closedLoopStateOp sys hK.isBlockLowerTri
  have hxe : IsStrictBlockLowerTri (slpResponseOfGain sys K).Φxe := by
    rw [slpResponseOfGain_Φxe]
    exact ((isBlockLowerTri_inv_closedLoopStateOp sys hK.isBlockLowerTri).mul_isStrictBlockLowerTri
      (isStrictBlockLowerTri_inputShiftOp sys)).mul_isBlockLowerTri hK.isBlockLowerTri
  refine ⟨hPhi, ?_, hxe, ?_⟩
  · rw [slpResponseOfGain_Φuw]
    exact (hK.isBlockLowerTri.mul (isBlockLowerTri_obsShiftOp sys)).mul hPhi
  · rw [slpResponseOfGain_Φue]; exact hK.mul_isBlockLowerTri
      (isBlockLowerTri_one.add ((isBlockLowerTri_obsShiftOp sys).mul hxe.isBlockLowerTri))

/-- `slpResponseOfGain sys K` satisfies all four affine SLP constraints (`eq:slp_convex`). -/
theorem satisfiesSLPConstraints_slpResponseOfGain (sys : LTVSystemData T nx nu ny)
    {K : Matrix (Fin T × nu) (Fin T × ny) ℝ} (hK : IsBlockLowerTri K) :
    SatisfiesSLPConstraints sys (slpResponseOfGain sys K) := by
  let Acl := stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys
  have hdet := (Matrix.isUnit_iff_isUnit_det Acl).mp (isUnit_closedLoopStateOp sys hK)
  have hMul : Acl * Acl⁻¹ = 1 := Matrix.mul_nonsing_inv Acl hdet
  have hInv : Acl⁻¹ * Acl = 1 := Matrix.nonsing_inv_mul Acl hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [slpResponseOfGain_Φxw, slpResponseOfGain_Φuw]
    simpa only [Acl, Matrix.sub_mul, Matrix.mul_assoc] using hMul
  · rw [slpResponseOfGain_Φxe, slpResponseOfGain_Φue,
      show stateTransitionOp sys * (Acl⁻¹ * inputShiftOp sys * K) -
          inputShiftOp sys * (K * (1 + obsShiftOp sys * (Acl⁻¹ * inputShiftOp sys * K))) =
        Acl * (Acl⁻¹ * (inputShiftOp sys * K)) - inputShiftOp sys * K by
      dsimp only [Acl]; simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      abel]
    simp only [← Matrix.mul_assoc, hMul, Matrix.one_mul, sub_self]
  · rw [slpResponseOfGain_Φxw, slpResponseOfGain_Φxe]
    simpa only [Acl, Matrix.mul_sub, Matrix.mul_assoc] using hInv
  · rw [slpResponseOfGain_Φuw, slpResponseOfGain_Φue,
      show (K * obsShiftOp sys * Acl⁻¹) * stateTransitionOp sys -
          (K * (1 + obsShiftOp sys * (Acl⁻¹ * inputShiftOp sys * K))) * obsShiftOp sys =
        K * obsShiftOp sys * (Acl⁻¹ * Acl) - K * obsShiftOp sys by
      dsimp only [Acl]; simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.mul_assoc]; abel, hInv, Matrix.mul_one, sub_self]

/-- Controller recovery applied to `slpResponseOfGain sys K` equals `K` (`prop:slp`). -/
theorem recoverControllerGain_slpResponseOfGain (sys : LTVSystemData T nx nu ny)
    {K : Matrix (Fin T × nu) (Fin T × ny) ℝ} (hK : IsBlockLowerTri K) :
    recoverControllerGain (slpResponseOfGain sys K) = K := by
  let Acl := stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys
  have hdet := (Matrix.isUnit_iff_isUnit_det Acl).mp (isUnit_closedLoopStateOp sys hK)
  rw [recoverControllerGain_def, slpResponseOfGain_Φue, slpResponseOfGain_Φuw,
    slpResponseOfGain_Φxw, slpResponseOfGain_Φxe, show (Acl⁻¹ : Matrix _ _ ℝ)⁻¹ = Acl from
      Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hdet),
    Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc K (obsShiftOp sys),
    Matrix.mul_assoc (K * obsShiftOp sys) Acl⁻¹ Acl, Matrix.nonsing_inv_mul Acl hdet,
    Matrix.mul_one, add_sub_cancel_right]

/-- Converse parameterization of `prop:slp` for any strictly causal controller gain `K`. -/
theorem slp_converse (sys : LTVSystemData T nx nu ny) {K : Matrix (Fin T × nu) (Fin T × ny) ℝ}
    (hK : IsStrictBlockLowerTri K) :
    let Φ := slpResponseOfGain sys K
    IsCausalSLSResponse Φ ∧ SatisfiesSLPConstraints sys Φ ∧ recoverControllerGain Φ = K ∧
      ∀ (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ)
        (Δx : Fin (T + 1) × nx → ℝ) (Δu : Fin T × nu → ℝ) (Δy : Fin T × ny → ℝ),
        IsStackedLTVTrajectory sys Δx Δu Δy w e → Δu = K *ᵥ Δy →
        Δx = Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e) ∧
          Δu = Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e) := by
  intro Φ; have hC := isCausalSLSResponse_slpResponseOfGain sys hK
  have hS := satisfiesSLPConstraints_slpResponseOfGain sys hK.isBlockLowerTri
  have hR := recoverControllerGain_slpResponseOfGain sys hK.isBlockLowerTri
  exact ⟨hC, hS, hR, fun w e _ _ _ hT hC2 ↦ slp_forward hC hS hT (by rwa [hR])⟩

/-- Operator converse of `prop:slp`: when `procNoiseScaleOp sys` and `measNoiseScaleOp sys` are
units, realizing (`eq:stacked_LTV`) with `Δu = K *ᵥ Δy` implies (`eq:slp_convex`) and
`recoverControllerGain Φ = K`. -/
theorem slp_constraints_of_closedLoop {sys : LTVSystemData T nx nu ny}
    (hE : IsUnit (procNoiseScaleOp sys)) (hF : IsUnit (measNoiseScaleOp sys))
    {Φ : SLSResponse T nx nu ny} {K : Matrix (Fin T × nu) (Fin T × ny) ℝ}
    (hReal : ∀ (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ),
      let Δx := Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)
      let Δu := Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)
      let Δy := obsShiftOp sys *ᵥ Δx + measNoiseScaleOp sys *ᵥ e
      IsStackedLTVTrajectory sys Δx Δu Δy w e ∧ Δu = K *ᵥ Δy) :
    SatisfiesSLPConstraints sys Φ ∧ IsUnit Φ.Φxw ∧ recoverControllerGain Φ = K ∧
      (IsStrictBlockLowerTri K → IsCausalSLSResponse Φ) := by
  have hEw w' : procNoiseScaleOp sys *ᵥ ((procNoiseScaleOp sys)⁻¹ *ᵥ w') = w' := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hE),
      one_mulVec]
  have hFe e' : measNoiseScaleOp sys *ᵥ ((measNoiseScaleOp sys)⁻¹ *ᵥ e') = e' := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hF),
      one_mulVec]
  have hL1 : stateTransitionOp sys * Φ.Φxw - inputShiftOp sys * Φ.Φuw = 1 :=
    matrix_eq_of_mulVec_eq fun w' ↦ by
      have h := ((isStackedLTVTrajectory_iff_stateTransitionOp sys _ _ _ _ 0).mp
        (hReal ((procNoiseScaleOp sys)⁻¹ *ᵥ w') 0).1).1; rw [hEw w'] at h
      simpa only [mulVec_zero, add_zero, sub_mulVec, mulVec_mulVec, one_mulVec] using h
  have hL2 : stateTransitionOp sys * Φ.Φxe - inputShiftOp sys * Φ.Φue = 0 :=
    matrix_eq_of_mulVec_eq fun e' ↦ by
      have h := ((isStackedLTVTrajectory_iff_stateTransitionOp sys _ _ _ 0 _).mp
        (hReal 0 ((measNoiseScaleOp sys)⁻¹ *ᵥ e')).1).1; rw [hFe e'] at h
      simpa only [mulVec_zero, zero_add, sub_mulVec, mulVec_mulVec, zero_mulVec] using h
  have huw : Φ.Φuw = K * obsShiftOp sys * Φ.Φxw := matrix_eq_of_mulVec_eq fun w' ↦ by
    have hc := (hReal ((procNoiseScaleOp sys)⁻¹ *ᵥ w') 0).2; rw [hEw w'] at hc
    simpa only [mulVec_zero, add_zero, mulVec_mulVec, Matrix.mul_assoc] using hc
  have hue : Φ.Φue = K * (1 + obsShiftOp sys * Φ.Φxe) := matrix_eq_of_mulVec_eq fun e' ↦ by
    have hc := (hReal 0 ((measNoiseScaleOp sys)⁻¹ *ᵥ e')).2; rw [hFe e'] at hc
    simp only [mulVec_zero, zero_add, mulVec_add, mulVec_mulVec] at hc
    rw [hc, Matrix.mul_add, Matrix.mul_one, add_mulVec]; exact add_comm _ _
  let Acl := stateTransitionOp sys - inputShiftOp sys * K * obsShiftOp sys
  have hAclPhi : Acl * Φ.Φxw = 1 := by
    rw [← hL1]; dsimp only [Acl]; rw [huw]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
  have hPhiAcl : Φ.Φxw * Acl = 1 := _root_.mul_eq_one_comm.mp hAclPhi
  have hxe : Φ.Φxe = Φ.Φxw * inputShiftOp sys * K := by
    have hAclXe : Acl * Φ.Φxe = inputShiftOp sys * K := by
      rw [← zero_add (inputShiftOp sys * K), ← hL2]; dsimp only [Acl]; rw [hue]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel
    simpa only [← Matrix.mul_assoc, hPhiAcl, Matrix.one_mul] using congrArg (Φ.Φxw * ·) hAclXe
  have hR1 : Φ.Φxw * stateTransitionOp sys - Φ.Φxe * obsShiftOp sys = 1 := by
    rw [← hPhiAcl]; dsimp only [Acl]; rw [hxe]; simp only [Matrix.mul_sub, Matrix.mul_assoc]
  have hR2 : Φ.Φuw * stateTransitionOp sys - Φ.Φue * obsShiftOp sys = 0 := by
    rw [show Φ.Φuw * stateTransitionOp sys - Φ.Φue * obsShiftOp sys = K * obsShiftOp sys *
        (Φ.Φxw * stateTransitionOp sys - Φ.Φxe * obsShiftOp sys) - K * obsShiftOp sys by
      rw [huw, hue]; simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_sub,
        Matrix.mul_assoc]; abel, hR1, Matrix.mul_one, sub_self]
  have hRec : recoverControllerGain Φ = K := by
    rw [recoverControllerGain_def, hue, huw, Matrix.inv_eq_left_inv hAclPhi, Matrix.mul_add,
      Matrix.mul_one, ← Matrix.mul_assoc K (obsShiftOp sys),
      Matrix.mul_assoc (K * obsShiftOp sys) Φ.Φxw Acl, hPhiAcl, Matrix.mul_one,
      add_sub_cancel_right]
  refine ⟨⟨hL1, hL2, hR1, hR2⟩, ⟨⟨Φ.Φxw, Acl, hPhiAcl, hAclPhi⟩, rfl⟩, hRec, fun hK ↦ ?_⟩
  have hPhiInv : Φ.Φxw = Acl⁻¹ := (Matrix.inv_eq_right_inv hAclPhi).symm
  have hPhiEq : Φ = slpResponseOfGain sys K := SLSResponse.ext
    (by rw [slpResponseOfGain_Φxw, hPhiInv]) (by rw [slpResponseOfGain_Φxe, hxe, hPhiInv])
    (by rw [slpResponseOfGain_Φuw, huw, hPhiInv])
    (by rw [slpResponseOfGain_Φue, hue, hxe, hPhiInv])
  rw [hPhiEq]; exact isCausalSLSResponse_slpResponseOfGain sys hK

/-- Full if-and-only-if characterization of `prop:slp` for causal SLS responses when
`procNoiseScaleOp sys` and `measNoiseScaleOp sys` are units. -/
theorem slp_iff {sys : LTVSystemData T nx nu ny}
    (hE : IsUnit (procNoiseScaleOp sys)) (hF : IsUnit (measNoiseScaleOp sys))
    {Φ : SLSResponse T nx nu ny} (hCausal : IsCausalSLSResponse Φ) :
    SatisfiesSLPConstraints sys Φ ↔
      ∃ K : Matrix (Fin T × nu) (Fin T × ny) ℝ, IsStrictBlockLowerTri K ∧
        ∀ (w : Fin (T + 1) × nx → ℝ) (e : Fin T × ny → ℝ),
          let Δx := Φ.Φxw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φxe *ᵥ (measNoiseScaleOp sys *ᵥ e)
          let Δu := Φ.Φuw *ᵥ (procNoiseScaleOp sys *ᵥ w) + Φ.Φue *ᵥ (measNoiseScaleOp sys *ᵥ e)
          let Δy := obsShiftOp sys *ᵥ Δx + measNoiseScaleOp sys *ᵥ e
          IsStackedLTVTrajectory sys Δx Δu Δy w e ∧ Δu = K *ᵥ Δy :=
  ⟨fun hSLP ↦ ⟨recoverControllerGain Φ, isStrictBlockLowerTri_recoverControllerGain hCausal hSLP,
      fun w e ↦ slp_realizes hCausal hSLP w e⟩,
   fun ⟨_, _, hReal⟩ ↦ (slp_constraints_of_closedLoop hE hF hReal).1⟩

end WithDecidableNy
end SystemLevelParameterization
end
end Papers.arxiv_2604_24894
