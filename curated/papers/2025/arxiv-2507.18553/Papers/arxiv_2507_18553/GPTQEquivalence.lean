module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Yalda Shabanzadeh, Elvir
   Crnčević, Torsten Hoefler, Dan Alistarh, "The Geometry of LLM Quantization: GPTQ as Babai's
   Nearest Plane Algorithm", arXiv:2507.18553 (v4), https://arxiv.org/abs/2507.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18553.Defs

import TauCeti.Analysis.Matrix.LDL

/-!
# Algebraic Equivalence of GPTQ and Babai's Nearest Plane Algorithm

This module proves Theorem 4 (`thm:gptq_babai`) and the full three-step algebraic equivalence
proof in Appendix B (`sec:app_proof_gptq_babai`) of `arXiv:2507.18553v4` (*"The Geometry of LLM
Quantization: GPTQ as Babai's Nearest Plane Algorithm"*), together with the ineffectiveness of
additional GPTQ refinement on Babai's algorithm (`sec:app_gptq_babai_no_combine`). All results are
proved under standard Lean axioms and hold for arbitrary rounding functions `rnd : RoundingFn`
(covering both clipped and unclipped quantization grids).

## Main declarations

- **Appendix B Step 1 (`sec:app_proof_gptq_babai_step_1`)**:
  - `gptq1Step_res_eq_of_lt`: row-slice invariance confirming full-matrix and lower-slice updates
    agree when `L` is lower triangular.
  - `gptq1_eq_gptq2_omega`, `gptq1_eq_gptq2_intW`, `gptq1_eq_gptq2_dequant`: step-by-step
    equivalence of relative-error GPTQ (`alg:gptq_1_l2r`) and cumulative-error GPTQ Type-2
    (`alg:gptq_2_l2r`) for any unit-lower-triangular matrix `L`.
  - `gptqOriginal_eq_gptqType2Front`: `gptqOriginal = gptqType2Front`.
- **Appendix B Step 2 (`sec:app_proof_gptq_babai_step_2`)**:
  - `isUpperUnitriangular_uduUpper`, `isUpperUnitriangular_uduUpper_inv`, `uduDiagEntries_pos`,
    `uduUpper_mul_diag_mul_transpose`: complete UDU factorization `M = U * D_U * Uᵀ`.
  - `gptqAlg_revPerm_eq_gptqType2Back`: conjugating front-to-back GPTQ by the order-reversing
    permutation reproduces back-to-front GPTQ Type-2 (`alg:gptq_2_r2l`).
- **Appendix B Step 3 (`sec:app_proof_gptq_babai_step_3`)**:
  - `choleskyUpper_eq_diagInvSqrt_mul_uduUpper_inv`: exact Cholesky-UDU identity
    `A = D_U^{-1/2} * U⁻¹`.
  - `gptqType2Back_eq_babaiQuantizeDefault`: exact equivalence of `alg:gptq_2_r2l` and
    `alg:babai_quantize_1`.
- **Theorem 4 (`thm:gptq_babai`)**:
  - `gptqAlg_revPerm_eq_babaiQuantizeDefault`, `gptqOriginal_eq_babaiQuantize_revPerm`,
    `gptqAlg_eq_babaiQuantize`, `babaiQuantize_eq_gptqAlg`: exact equality of GPTQ under
    permutation `σ` and Babai-Quantize under reversed column order `Fin.revPerm * σ`.
- **Ineffectiveness of composition (`sec:app_gptq_babai_no_combine`)**:
  - `babaiQuantizeRefined_eq_babaiQuantizeDefault`: appending an extra GPTQ-style correction
    `A * U * e_j * ε^(j)` inside Babai-Quantize vanishes identically on all remaining coordinates.
  - `gptqAlg_comp_babaiQuantize`, `gptqAlg_idempotent`, `babaiQuantize_idempotent`:
    post-composition idempotence on quantized outputs for any idempotent rounding function.

## Source correspondence

- `main.tex` (`arXiv:2507.18553v4`): Section 4.3
  (`thm:gptq_babai`, ineffectiveness of composing algorithms) and Appendix B
  (`sec:app_proof_gptq_babai`, Steps 1–3, and `sec:app_gptq_babai_no_combine`).
-/

public section

namespace Papers.arxiv_2507_18553

open Matrix

section PrivateAlgebraHelpers

private lemma nat_desc_rec {c : ℕ} {P : ∀ m, m ≤ c → Prop}
    (hbase : P c le_rfl) (hstep : ∀ m (hm : m < c), P (m + 1) hm → P m hm.le) :
    ∀ m (hm : m ≤ c), P m hm := by
  suffices ∀ d m (hm : m ≤ c), c - m = d → P m hm from fun m hm ↦ this (c - m) m hm rfl
  intro d
  induction d with
  | zero =>
      intro m hm hd
      have hmc : m = c := by omega
      subst m
      exact hbase
  | succ d ih =>
      intro m hm hd
      have hlt : m < c := by omega
      exact hstep m hlt (ih (m + 1) hlt (by omega))

private lemma permMatrix_apply_eq {c : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin c)) (i j : Fin c) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_mul_apply {c r : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin c)) (M : Matrix (Fin c) (Fin r) R) (a : Fin c) (b : Fin r) :
    (σ.permMatrix R * M) a b = M (σ a) b := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ a) fun k hk ↦ by
    rw [permMatrix_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]]
  rw [permMatrix_apply_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]

private lemma permMatrix_transpose_mul_self {c : ℕ} {R : Type*} [NonAssocSemiring R]
    (σ : Equiv.Perm (Fin c)) :
    (σ.permMatrix R)ᵀ * σ.permMatrix R = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma permMatrix_mul_transpose_self {c : ℕ} {R : Type*} [NonAssocSemiring R]
    (σ : Equiv.Perm (Fin c)) :
    σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private lemma revPermMat_mul_apply {c r : ℕ} (M : Matrix (Fin c) (Fin r) ℝ)
    (a : Fin c) (b : Fin r) :
    (revPermMat c * M) a b = M a.rev b := by
  rw [revPermMat_def, permMatrix_mul_apply]
  rfl

private lemma revPermMatInt_mul_self (c : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin c)).permMatrix ℤ *
      (Fin.revPerm : Equiv.Perm (Fin c)).permMatrix ℤ = 1 := by
  rw [← Matrix.permMatrix_mul]
  have hsq : (Fin.revPerm : Equiv.Perm (Fin c)) * Fin.revPerm = 1 := by ext i; simp
  rw [hsq, Matrix.permMatrix_one]

private lemma isUpperUnitriangular_transpose_of_unitLower {c : ℕ}
    {L : Matrix (Fin c) (Fin c) ℝ} (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1) :
    Lᵀ.IsUpperUnitriangular :=
  (Matrix.isUpperUnitriangular_def _).mpr ⟨fun _ _ hij ↦ hL hij, hLdiag⟩

private lemma isUnit_det_of_unitLower {c : ℕ}
    {L : Matrix (Fin c) (Fin c) ℝ} (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1) :
    IsUnit L.det := by
  rw [← Matrix.det_transpose]
  exact (isUpperUnitriangular_transpose_of_unitLower hL hLdiag).isUnit_det

private lemma isLowerTriangular_inv_of_unitLower {c : ℕ}
    {L : Matrix (Fin c) (Fin c) ℝ} (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1) :
    L⁻¹.IsLowerTriangular := by
  have hTinv := (isUpperUnitriangular_transpose_of_unitLower hL hLdiag).inv
  rw [← Matrix.transpose_nonsing_inv] at hTinv
  exact fun _ _ hij ↦ hTinv.isUpperTriangular hij

private lemma inv_diag_of_unitLower {c : ℕ}
    {L : Matrix (Fin c) (Fin c) ℝ} (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1)
    (j : Fin c) : L⁻¹ j j = 1 := by
  have hTinv := (isUpperUnitriangular_transpose_of_unitLower hL hLdiag).inv
  rw [← Matrix.transpose_nonsing_inv] at hTinv
  simpa [Matrix.transpose_apply] using hTinv.apply_diag j

private lemma mul_inv_of_unitLower {c : ℕ}
    {L : Matrix (Fin c) (Fin c) ℝ} (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1) :
    L * L⁻¹ = 1 :=
  Matrix.mul_nonsing_inv L (isUnit_det_of_unitLower hL hLdiag)

private lemma ldl_lowerInv_mul_lower {c : ℕ} {S : Matrix (Fin c) (Fin c) ℝ} (hS : S.PosDef) :
    LDL.lowerInv hS * LDL.lower hS = 1 := by
  rw [LDL.lower, Matrix.mul_inv_eq_iff_eq_mul_of_invertible, Matrix.one_mul]

private lemma ldl_lower_inv_eq_lowerInv {c : ℕ} {S : Matrix (Fin c) (Fin c) ℝ} (hS : S.PosDef) :
    (LDL.lower hS)⁻¹ = LDL.lowerInv hS :=
  Matrix.inv_eq_left_inv (ldl_lowerInv_mul_lower hS)

end PrivateAlgebraHelpers

section BackwardSuffixHelper

/-- Suffix backward iteration `j = c - 1` down to `m`, representing the loop state immediately
after processing coordinates `c - 1, ..., m` (and before processing coordinate `m - 1`). -/
noncomputable def runBackwardFrom {c r : ℕ}
    (step : Fin c → LoopState c r → LoopState c r) :
    (m : ℕ) → m ≤ c → LoopState c r → LoopState c r
  | m, _, st =>
      if h : m < c then
        step ⟨m, h⟩ (runBackwardFrom step (m + 1) h st)
      else
        st
termination_by m => c - m

/-- Base case of `runBackwardFrom`: starting at `m = c` performs zero steps. -/
@[simp]
theorem runBackwardFrom_self {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    (st : LoopState c r) :
    runBackwardFrom step c le_rfl st = st := by
  rw [runBackwardFrom]
  simp

/-- One-step recursion of `runBackwardFrom` from `m + 1` down to `m` when `m < c`. -/
theorem runBackwardFrom_step {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    {m : ℕ} (hm : m < c) (st : LoopState c r) :
    runBackwardFrom step m hm.le st = step ⟨m, hm⟩ (runBackwardFrom step (m + 1) hm st) := by
  rw [runBackwardFrom]
  simp [hm]

private lemma runBackwardFrom_congr {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    {m₁ m₂ : ℕ} (h₁ : m₁ ≤ c) (h₂ : m₂ ≤ c) (heq : m₁ = m₂) (st : LoopState c r) :
    runBackwardFrom step m₁ h₁ st = runBackwardFrom step m₂ h₂ st := by
  subst heq
  rfl

/-- Splitting a full backward loop at intermediate index `m ≤ c`. -/
theorem runBackward_runBackwardFrom {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    (m : ℕ) (hm : m ≤ c) (st : LoopState c r) :
    runBackward step m hm (runBackwardFrom step m hm st) = runBackward step c le_rfl st := by
  refine nat_desc_rec (P := fun k hk ↦
      runBackward step k hk (runBackwardFrom step k hk st) = runBackward step c le_rfl st)
    (by simp) (fun k hk ih ↦ ?_) m hm
  rw [runBackwardFrom_step step hk st, ← runBackward_succ step k hk]
  exact ih

/-- Evaluating `runBackwardFrom` down to `0` agrees with `runBackward` over all `c` steps. -/
theorem runBackwardFrom_zero {c r : ℕ} (step : Fin c → LoopState c r → LoopState c r)
    (st : LoopState c r) :
    runBackwardFrom step 0 (Nat.zero_le c) st = runBackward step c le_rfl st := by
  simpa using runBackward_runBackwardFrom step 0 (Nat.zero_le c) st

end BackwardSuffixHelper

section Step1Equivalence

/-- Updating all rows via `W + L[:, j] ε` leaves strictly earlier rows `i < j` unchanged whenever
`L` is lower triangular, matching the lower-slice update `W[j:, :]` of original GPTQ. -/
theorem gptq1Step_res_eq_of_lt {c r : ℕ} {L : Matrix (Fin c) (Fin c) ℝ}
    (hL : L.IsLowerTriangular) (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn)
    {i j : Fin c} (hij : i < j) (st : LoopState c r) :
    (gptq1Step L S rnd j st).res i = st.res i := by
  ext col
  rw [gptq1Step_def]
  simp only [Matrix.add_apply, colMulRow_apply]
  rw [hL hij, zero_mul, add_zero]

private lemma gptq1Step_dequant_ne {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) {i j : Fin c} (hij : i ≠ j)
    (st : LoopState c r) :
    (gptq1Step L S rnd j st).dequant i = st.dequant i := by
  ext col; rw [gptq1Step_def]; simp [hij]

private lemma gptq2Step_dequant_ne {c r : ℕ} (MInv : Matrix (Fin c) (Fin c) ℝ)
    (W0 S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) {i j : Fin c} (hij : i ≠ j)
    (st : LoopState c r) :
    (gptq2Step MInv W0 S rnd j st).dequant i = st.dequant i := by
  ext col; rw [gptq2Step_def]; simp [hij]

private lemma runForward_dequant_of_le {c r : ℕ}
    (step : Fin c → LoopState c r → LoopState c r)
    (hstep : ∀ (j i : Fin c) (st : LoopState c r), i ≠ j → (step j st).dequant i = st.dequant i)
    (st0 : LoopState c r) :
    ∀ (k : ℕ) (hk : k ≤ c) (m : Fin c), k ≤ m.1 →
      (runForward step k hk st0).dequant m = st0.dequant m
  | 0, _, _, _ => by rw [runForward_zero]
  | k + 1, hk, m, hkm => by
      rw [runForward_succ]
      have hne : m ≠ ⟨k, hk⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      rw [hstep ⟨k, hk⟩ m _ hne]
      exact runForward_dequant_of_le step hstep st0 k (Nat.le_of_lt hk) m (by omega)

private lemma runForward_dequant_freeze {c r : ℕ}
    (step : Fin c → LoopState c r → LoopState c r)
    (hstep : ∀ (j i : Fin c) (st : LoopState c r), i ≠ j → (step j st).dequant i = st.dequant i)
    (st0 : LoopState c r) :
    ∀ (k₂ : ℕ) (hk₂ : k₂ ≤ c) {k₁ : ℕ} (hk₁ : k₁ ≤ k₂) (m : Fin c), m.1 < k₁ →
      (runForward step k₂ hk₂ st0).dequant m =
        (runForward step k₁ (hk₁.trans hk₂) st0).dequant m
  | k₂, hk₂, k₁, hk₁, m, hmk => by
      by_cases heq : k₁ = k₂
      · subst heq; rfl
      · obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
        rw [runForward_succ]
        have hne : m ≠ ⟨k₂', hk₂⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        rw [hstep ⟨k₂', hk₂⟩ m _ hne]
        exact runForward_dequant_freeze step hstep st0 k₂' (Nat.le_of_lt hk₂) (by omega) m hmk

private lemma gptq2_res_formula {c r : ℕ} (MInv : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c),
      (runForward (gptq2Step MInv W S rnd) k hk ⟨W, W, 0⟩).res =
        W - MInv * ((runForward (gptq2Step MInv W S rnd) k hk ⟨W, W, 0⟩).dequant - W)
  | 0, _ => by simp
  | k + 1, hk => by rw [runForward_succ, gptq2Step_def]

private lemma gptq1_res_cumulative {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c) (a : Fin c) (col : Fin r),
      (runForward (gptq1Step L S rnd) k hk ⟨W, W, 0⟩).res a col =
        W a col +
          ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.1 < k),
            L a m *
              ((runForward (gptq1Step L S rnd) (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant m col -
                (runForward (gptq1Step L S rnd) m.1 m.isLt.le ⟨W, W, 0⟩).res m col)
  | 0, _, a, col => by simp
  | k + 1, hk, a, col => by
      let j : Fin c := ⟨k, hk⟩
      have hfilt :
          Finset.univ.filter (fun m : Fin c ↦ m.1 < k + 1) =
            insert j (Finset.univ.filter (fun m : Fin c ↦ m.1 < k)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j]; omega
      rw [hfilt, Finset.sum_insert (by simp [j])]
      have ih := gptq1_res_cumulative L W S rnd k (Nat.le_of_lt hk) a col
      have hstep :
          (runForward (gptq1Step L S rnd) (k + 1) hk ⟨W, W, 0⟩).res a col =
            (runForward (gptq1Step L S rnd) k (Nat.le_of_lt hk) ⟨W, W, 0⟩).res a col +
              L a j *
                ((runForward (gptq1Step L S rnd) (k + 1) hk ⟨W, W, 0⟩).dequant j col -
                  (runForward (gptq1Step L S rnd) k (Nat.le_of_lt hk) ⟨W, W, 0⟩).res j col) := by
        rw [runForward_succ, gptq1Step_def]; simp [j]
      rw [hstep, ih]; ring

private lemma lower_mul_delta_freeze {c r : ℕ} {M : Matrix (Fin c) (Fin c) ℝ}
    (hM : M.IsLowerTriangular) (LInv : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn)
    (k : Fin c) {j : ℕ} (hj : j ≤ c) (hkj : k.1 + 1 ≤ j) (col : Fin r) :
    (M * ((runForward (gptq2Step LInv W S rnd) j hj ⟨W, W, 0⟩).dequant - W)) k col =
      (M * ((runForward (gptq2Step LInv W S rnd) (k.1 + 1) k.isLt ⟨W, W, 0⟩).dequant - W))
        k col := by
  simp only [Matrix.mul_apply, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hkm : k < m
  · simp [hM hkm]
  · have hfr := runForward_dequant_freeze (gptq2Step LInv W S rnd)
      (fun _ _ st hne ↦ gptq2Step_dequant_ne LInv W S rnd hne st) ⟨W, W, 0⟩ j hj hkj m
      (Nat.lt_succ_of_le (not_lt.mp hkm))
    rw [congrFun hfr col]

private lemma invLower_mul_delta_prev {c r : ℕ} {L : Matrix (Fin c) (Fin c) ℝ}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn)
    (m : Fin c) (col : Fin r) :
    let g := runForward (gptq2Step L⁻¹ W S rnd)
    (L⁻¹ * ((g m.1 m.isLt.le ⟨W, W, 0⟩).dequant - W)) m col =
      (L⁻¹ * ((g (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant - W)) m col -
        ((g (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant m col - W m col) := by
  intro g
  have hLinvTri : L⁻¹.IsLowerTriangular := isLowerTriangular_inv_of_unitLower hL hLdiag
  have hLinvDiag : L⁻¹ m m = 1 := inv_diag_of_unitLower hL hLdiag m
  simp only [Matrix.mul_apply, Matrix.sub_apply]
  have hsplit1 := (Finset.add_sum_erase Finset.univ
    (fun l ↦ L⁻¹ m l * ((g m.1 m.isLt.le ⟨W, W, 0⟩).dequant l col - W l col))
    (Finset.mem_univ m)).symm
  have hsplit2 := (Finset.add_sum_erase Finset.univ
    (fun l ↦ L⁻¹ m l * ((g (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant l col - W l col))
    (Finset.mem_univ m)).symm
  have hdiag0 : (g m.1 m.isLt.le ⟨W, W, 0⟩).dequant m col - W m col = 0 := by
    have hle := runForward_dequant_of_le (gptq2Step L⁻¹ W S rnd)
      (fun _ _ st hne ↦ gptq2Step_dequant_ne L⁻¹ W S rnd hne st) ⟨W, W, 0⟩ m.1 m.isLt.le m le_rfl
    rw [congrFun hle col, sub_self]
  have hsum :
      ∑ l ∈ Finset.univ.erase m,
        L⁻¹ m l * ((g m.1 m.isLt.le ⟨W, W, 0⟩).dequant l col - W l col) =
      ∑ l ∈ Finset.univ.erase m,
        L⁻¹ m l * ((g (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant l col - W l col) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : l ≠ m := Finset.ne_of_mem_erase hl
    by_cases hml : m < l
    · simp [hLinvTri hml]
    · have hlm : l.1 < m.1 := lt_of_le_of_ne (not_lt.mp hml) (Fin.val_ne_of_ne hne)
      have hfr := runForward_dequant_freeze (gptq2Step L⁻¹ W S rnd)
        (fun _ _ st hne' ↦ gptq2Step_dequant_ne L⁻¹ W S rnd hne' st) ⟨W, W, 0⟩
        (m.1 + 1) m.isLt (Nat.le_succ m.1) l hlm
      rw [congrFun hfr col]
  rw [hsplit1, hsplit2, hdiag0, mul_zero, zero_add, hLinvDiag, one_mul, hsum]
  ring

private lemma gptq1_gptq2_induction {c r : ℕ} {L : Matrix (Fin c) (Fin c) ℝ}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c),
      (∀ m : Fin c, m.1 < k →
        (runForward (gptq1Step L S rnd) m.1 m.isLt.le ⟨W, W, 0⟩).res m =
          (runForward (gptq2Step L⁻¹ W S rnd) m.1 m.isLt.le ⟨W, W, 0⟩).res m) ∧
      (runForward (gptq1Step L S rnd) k hk ⟨W, W, 0⟩).intW =
        (runForward (gptq2Step L⁻¹ W S rnd) k hk ⟨W, W, 0⟩).intW ∧
      (runForward (gptq1Step L S rnd) k hk ⟨W, W, 0⟩).dequant =
        (runForward (gptq2Step L⁻¹ W S rnd) k hk ⟨W, W, 0⟩).dequant
  | 0, _ => ⟨fun m hm ↦ (Nat.not_lt_zero m.1 hm).elim, by simp, by simp⟩
  | k + 1, hk => by
      have hk_le : k ≤ c := Nat.le_of_lt hk
      obtain ⟨ih_omega, ih_intW, ih_deq⟩ := gptq1_gptq2_induction hL hLdiag W S rnd k hk_le
      have hLinvTri : L⁻¹.IsLowerTriangular := isLowerTriangular_inv_of_unitLower hL hLdiag
      have hres_j :
          (runForward (gptq1Step L S rnd) k hk_le ⟨W, W, 0⟩).res ⟨k, hk⟩ =
            (runForward (gptq2Step L⁻¹ W S rnd) k hk_le ⟨W, W, 0⟩).res ⟨k, hk⟩ := by
        ext col
        let j : Fin c := ⟨k, hk⟩
        set Δk := (runForward (gptq2Step L⁻¹ W S rnd) k hk_le ⟨W, W, 0⟩).dequant - W
        rw [gptq1_res_cumulative L W S rnd k hk_le j col]
        have heps :
            ∀ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.1 < k),
              (runForward (gptq1Step L S rnd) (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant m col -
                (runForward (gptq1Step L S rnd) m.1 m.isLt.le ⟨W, W, 0⟩).res m col =
              (L⁻¹ * Δk) m col := by
          intro m hm
          have hmk : m.1 < k := (Finset.mem_filter.mp hm).2
          have h1 := runForward_dequant_freeze (gptq1Step L S rnd)
            (fun _ _ st hne ↦ gptq1Step_dequant_ne L S rnd hne st) ⟨W, W, 0⟩
            k hk_le hmk m (Nat.lt_succ_self m.1)
          have h2 := runForward_dequant_freeze (gptq2Step L⁻¹ W S rnd)
            (fun _ _ st hne ↦ gptq2Step_dequant_ne L⁻¹ W S rnd hne st) ⟨W, W, 0⟩
            k hk_le hmk m (Nat.lt_succ_self m.1)
          have hdeq_m :
              (runForward (gptq1Step L S rnd) (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant m col =
                (runForward (gptq2Step L⁻¹ W S rnd) (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant
                  m col := by
            rw [← congrFun h1 col, ← congrFun h2 col, ih_deq]
          rw [hdeq_m, congrFun (ih_omega m hmk) col,
            gptq2_res_formula L⁻¹ W S rnd m.1 m.isLt.le, Matrix.sub_apply]
          have hprev := invLower_mul_delta_prev hL hLdiag W S rnd m col
          have hfr := lower_mul_delta_freeze hLinvTri L⁻¹ W S rnd m hk_le hmk col
          dsimp only at hprev
          linarith
        have hsum_eq :
            ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.1 < k),
              L j m *
                ((runForward (gptq1Step L S rnd) (m.1 + 1) m.isLt ⟨W, W, 0⟩).dequant m col -
                  (runForward (gptq1Step L S rnd) m.1 m.isLt.le ⟨W, W, 0⟩).res m col) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.1 < k), L j m * (L⁻¹ * Δk) m col :=
          Finset.sum_congr rfl fun m hm ↦ by rw [heps m hm]
        have hfull :
            ∑ m : Fin c, L j m * (L⁻¹ * Δk) m col =
              (∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.1 < k), L j m * (L⁻¹ * Δk) m col) +
                L j j * (L⁻¹ * Δk) j col := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
          congr 1
          refine (Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)).symm
          · have hmk : m.1 < k := (Finset.mem_filter.mp hm).2
            exact Finset.mem_erase.mpr
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega, Finset.mem_univ m⟩
          · have hne : m.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hm (Fin.ext h)
            have hnotlt : ¬ m.1 < k := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
            have hzero : L j m = 0 := hL (show j < m by change k < m.1; omega)
            simp [hzero]
        have hmul_zero : ∑ m : Fin c, L j m * (L⁻¹ * Δk) m col = 0 := by
          rw [← Matrix.mul_apply, ← Matrix.mul_assoc, mul_inv_of_unitLower hL hLdiag,
            Matrix.one_mul]
          have hle := runForward_dequant_of_le (gptq2Step L⁻¹ W S rnd)
            (fun _ _ st hne ↦ gptq2Step_dequant_ne L⁻¹ W S rnd hne st) ⟨W, W, 0⟩ k hk_le j le_rfl
          simp only [Δk, Matrix.sub_apply, congrFun hle col, sub_self]
        rw [hsum_eq, gptq2_res_formula L⁻¹ W S rnd k hk_le, Matrix.sub_apply]
        rw [hLdiag j, one_mul] at hfull
        change W j col + ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.1 < k),
            L j m * (L⁻¹ * Δk) m col = W j col - (L⁻¹ * Δk) j col
        linarith
      refine ⟨?_, ?_, ?_⟩
      · intro m hm
        by_cases hlt : m.1 < k
        · exact ih_omega m hlt
        · have hmk : m.1 = k := by omega
          have hm_eq : m = ⟨k, hk⟩ := Fin.ext hmk
          subst hm_eq
          exact hres_j
      · rw [runForward_succ, runForward_succ, gptq1Step_def, gptq2Step_def]
        ext a b
        simp only [Matrix.of_apply, roundVec_apply, congrFun hres_j b, ih_intW]
      · rw [runForward_succ, runForward_succ, gptq1Step_def, gptq2Step_def]
        ext a b
        simp only [setRow_apply, roundVec_apply, congrFun hres_j b, ih_deq]

/-- Intermediate-row equivalence: for any unit-lower-triangular matrix `L`, relative-error GPTQ
and cumulative-error GPTQ observe identical pre-rounding rows `ω^(j)` at every step. -/
theorem gptq1_eq_gptq2_omega {c r : ℕ} {L : Matrix (Fin c) (Fin c) ℝ}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c) :
    (runForward (gptq1Step L S rnd) j.1 j.isLt.le ⟨W, W, 0⟩).res j =
      (runForward (gptq2Step L⁻¹ W S rnd) j.1 j.isLt.le ⟨W, W, 0⟩).res j :=
  (gptq1_gptq2_induction hL hLdiag W S rnd c le_rfl).1 j j.isLt

/-- Integer-weight equivalence: for any unit-lower-triangular matrix `L`, relative-error GPTQ and
cumulative-error GPTQ produce identical quantized integer matrices `Z^(k)` at every step
`0 ≤ k ≤ c`. -/
theorem gptq1_eq_gptq2_intW {c r : ℕ} {L : Matrix (Fin c) (Fin c) ℝ}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (k : ℕ) (hk : k ≤ c) :
    (runForward (gptq1Step L S rnd) k hk ⟨W, W, 0⟩).intW =
      (runForward (gptq2Step L⁻¹ W S rnd) k hk ⟨W, W, 0⟩).intW :=
  (gptq1_gptq2_induction hL hLdiag W S rnd k hk).2.1

/-- Dequantized-weight equivalence: for any unit-lower-triangular matrix `L`, relative-error GPTQ
and cumulative-error GPTQ produce identical dequantized matrices `Q^(k)` at every step
`0 ≤ k ≤ c`. -/
theorem gptq1_eq_gptq2_dequant {c r : ℕ} {L : Matrix (Fin c) (Fin c) ℝ}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ j, L j j = 1)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (k : ℕ) (hk : k ≤ c) :
    (runForward (gptq1Step L S rnd) k hk ⟨W, W, 0⟩).dequant =
      (runForward (gptq2Step L⁻¹ W S rnd) k hk ⟨W, W, 0⟩).dequant :=
  (gptq1_gptq2_induction hL hLdiag W S rnd k hk).2.2

/-- Exact equivalence of original front-to-back GPTQ and cumulative-error front-to-back GPTQ
Type-2 for any rounding function. -/
theorem gptqOriginal_eq_gptqType2Front {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqOriginal X W S hdamp rnd = gptqType2Front X W S hdamp rnd := by
  rw [gptqOriginal_def, gptqType2Front_def]
  dsimp only
  set hHinv := (posDef_dampedHessian X hdamp).inv
  have hL : (LDL.lower hHinv).IsLowerTriangular := LDL.isLowerTriangular_lower hHinv
  have hLdiag : ∀ j, LDL.lower hHinv j j = 1 := LDL.lower_apply_diag hHinv
  have hinv : (LDL.lower hHinv)⁻¹ = LDL.lowerInv hHinv := ldl_lower_inv_eq_lowerInv hHinv
  rw [← hinv]
  exact Prod.ext (gptq1_eq_gptq2_intW hL hLdiag W S rnd c le_rfl)
    (gptq1_eq_gptq2_dequant hL hLdiag W S rnd c le_rfl)

end Step1Equivalence

section Step2UDUAndReversal

/-- Conjugating a positive definite matrix by the order-reversing permutation `revPermMat c`
preserves positive definiteness. -/
theorem posDef_revPermMat_conj {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    (revPermMat c * M * revPermMat c).PosDef := by
  have hu : IsUnit (revPermMat c) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    rw [revPermMat_def, Matrix.det_permutation]
    exact Int.cast_ne_zero.mpr (Units.ne_zero _)
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hM

/-- The back-to-front UDU factor `U = uduUpper hM` is upper unitriangular. -/
theorem isUpperUnitriangular_uduUpper {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    (uduUpper hM).IsUpperUnitriangular := by
  rw [uduUpper_def, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [revPermMat_conj_apply]
    exact LDL.isLowerTriangular_lower (posDef_revPermMat_conj hM) (Fin.rev_lt_rev.mpr hij)
  · rw [revPermMat_conj_apply]
    exact LDL.lower_apply_diag (posDef_revPermMat_conj hM) i.rev

/-- The inverse `(uduUpper hM)⁻¹` of the UDU factor is upper unitriangular. -/
theorem isUpperUnitriangular_uduUpper_inv {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    ((uduUpper hM)⁻¹).IsUpperUnitriangular :=
  (isUpperUnitriangular_uduUpper hM).inv

/-- All diagonal entries of `D_U` in the UDU decomposition of a positive definite matrix are
strictly positive. -/
theorem uduDiagEntries_pos {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) (j : Fin c) :
    0 < uduDiagEntries hM j := by
  rw [uduDiagEntries_def]
  exact LDL.diagEntries_pos (posDef_revPermMat_conj hM) j.rev

/-- Conjugation formula for the inverse of `uduUpper hM` in terms of `LDL.lowerInv` on the
reversed matrix. -/
theorem uduUpper_inv_eq_revConj {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    (uduUpper hM)⁻¹ =
      revPermMat c * LDL.lowerInv (posDef_revPermMat_conj hM) * revPermMat c := by
  set hMrev := posDef_revPermMat_conj hM
  have hmul : (revPermMat c * LDL.lowerInv hMrev * revPermMat c) * uduUpper hM = 1 := by
    rw [uduUpper_def]
    calc
      revPermMat c * LDL.lowerInv hMrev * revPermMat c *
          (revPermMat c * LDL.lower hMrev * revPermMat c)
        = revPermMat c * LDL.lowerInv hMrev * (revPermMat c * revPermMat c) *
            LDL.lower hMrev * revPermMat c := by simp only [Matrix.mul_assoc]
      _ = revPermMat c * (LDL.lowerInv hMrev * LDL.lower hMrev) * revPermMat c := by
            rw [revPermMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ldl_lowerInv_mul_lower hMrev, Matrix.mul_one, revPermMat_mul_self]
  exact Matrix.inv_eq_left_inv hmul

/-- Exact UDU factorization `U * D_U * Uᵀ = M` for any positive definite matrix `M`. -/
theorem uduUpper_mul_diag_mul_transpose {c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosDef) :
    uduUpper hM * Matrix.diagonal (uduDiagEntries hM) * (uduUpper hM)ᵀ = M := by
  set hMrev := posDef_revPermMat_conj hM
  have hdiag :
      Matrix.diagonal (uduDiagEntries hM) = revPermMat c * LDL.diag hMrev * revPermMat c := by
    ext i j
    rw [revPermMat_conj_apply, uduDiagEntries_def]
    simp only [LDL.diag, Matrix.diagonal_apply, Fin.rev_inj]
  have hUtrans : (uduUpper hM)ᵀ = revPermMat c * (LDL.lower hMrev)ᴴ * revPermMat c := by
    rw [uduUpper_def, Matrix.transpose_mul, Matrix.transpose_mul, revPermMat_transpose]
    exact (Matrix.mul_assoc _ _ _).symm
  rw [hdiag, hUtrans, uduUpper_def]
  calc
    (revPermMat c * LDL.lower hMrev * revPermMat c) *
        (revPermMat c * LDL.diag hMrev * revPermMat c) *
        (revPermMat c * (LDL.lower hMrev)ᴴ * revPermMat c)
      = revPermMat c * LDL.lower hMrev * (revPermMat c * revPermMat c) * LDL.diag hMrev *
          (revPermMat c * revPermMat c) * (LDL.lower hMrev)ᴴ * revPermMat c := by
          simp only [Matrix.mul_assoc]
    _ = revPermMat c * (LDL.lower hMrev * LDL.diag hMrev * (LDL.lower hMrev)ᴴ) *
          revPermMat c := by
          simp only [revPermMat_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = revPermMat c * (revPermMat c * M * revPermMat c) * revPermMat c := by
          rw [LDL.lower_conj_diag hMrev]
    _ = (revPermMat c * revPermMat c) * M * (revPermMat c * revPermMat c) := by
          simp only [Matrix.mul_assoc]
    _ = M := by rw [revPermMat_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Permuting the columns of `X` by `P = σ.permMatrix ℝ` conjugates the damped Hessian to
`Pᵀ * dampedHessian X damp * P`. -/
theorem dampedHessian_mul_permMatrix {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (σ : Equiv.Perm (Fin c)) (damp : ℝ) :
    dampedHessian (X * σ.permMatrix ℝ) damp =
      (σ.permMatrix ℝ)ᵀ * dampedHessian X damp * σ.permMatrix ℝ := by
  rw [dampedHessian_def, dampedHessian_def, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, permMatrix_transpose_mul_self]
  simp only [Matrix.mul_assoc]

/-- Reversing the columns of `X` conjugates the damped Hessian by `revPermMat c`. -/
theorem dampedHessian_mul_revPermMat {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (damp : ℝ) :
    dampedHessian (X * revPermMat c) damp =
      revPermMat c * dampedHessian X damp * revPermMat c := by
  rw [revPermMat_def, dampedHessian_mul_permMatrix, ← revPermMat_def, revPermMat_transpose]

/-- Reversing the columns of `X` conjugates the inverse damped Hessian by `revPermMat c`. -/
theorem inv_dampedHessian_mul_revPermMat {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    {damp : ℝ} (hdamp : 0 < damp) :
    (dampedHessian (X * revPermMat c) damp)⁻¹ =
      revPermMat c * (dampedHessian X damp)⁻¹ * revPermMat c := by
  have hHdet : IsUnit (dampedHessian X damp).det :=
    isUnit_iff_ne_zero.mpr (posDef_dampedHessian X hdamp).det_pos.ne'
  refine Matrix.inv_eq_left_inv ?_
  rw [dampedHessian_mul_revPermMat]
  calc
    revPermMat c * (dampedHessian X damp)⁻¹ * revPermMat c *
        (revPermMat c * dampedHessian X damp * revPermMat c)
      = revPermMat c * (dampedHessian X damp)⁻¹ * (revPermMat c * revPermMat c) *
          dampedHessian X damp * revPermMat c := by simp only [Matrix.mul_assoc]
    _ = revPermMat c * ((dampedHessian X damp)⁻¹ * dampedHessian X damp) * revPermMat c := by
          rw [revPermMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hHdet, Matrix.mul_one, revPermMat_mul_self]

private noncomputable def revLoopState {c r : ℕ} (st : LoopState c r) : LoopState c r :=
  ⟨revPermMat c * st.res, revPermMat c * st.dequant,
    (Fin.revPerm : Equiv.Perm (Fin c)).permMatrix ℤ * st.intW⟩

private lemma gptq2Step_revEquiv {c r : ℕ} (MInv : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c) (st : LoopState c r) :
    gptq2Step (revPermMat c * MInv * revPermMat c) (revPermMat c * W) (revPermMat c * S) rnd j
      (revLoopState st) =
    revLoopState (gptq2Step MInv W S rnd j.rev st) := by
  set zRow := roundVec rnd (fun col ↦ st.res j.rev col / S j.rev col)
  set Q' := setRow st.dequant j.rev (fun col ↦ (zRow col : ℝ) * S j.rev col)
  have hz :
      roundVec rnd (fun col ↦ (revPermMat c * st.res) j col / (revPermMat c * S) j col) =
        zRow := by
    ext col; simp [zRow, revPermMat_mul_apply]
  have hQ :
      setRow (revPermMat c * st.dequant) j
        (fun col ↦ (zRow col : ℝ) * (revPermMat c * S) j col) = revPermMat c * Q' := by
    ext a b
    simp only [Q', setRow_apply, revPermMat_mul_apply, Fin.rev_inj]
  have hZ :
      Matrix.of (fun a b ↦
        if a = j then zRow b
        else ((Fin.revPerm : Equiv.Perm (Fin c)).permMatrix ℤ * st.intW) a b) =
      (Fin.revPerm : Equiv.Perm (Fin c)).permMatrix ℤ *
        Matrix.of (fun a b ↦ if a = j.rev then zRow b else st.intW a b) := by
    ext a b
    rw [permMatrix_mul_apply]
    simp only [Matrix.of_apply, permMatrix_mul_apply]
    change (if a = j then zRow b else st.intW a.rev b) =
      if a.rev = j.rev then zRow b else st.intW a.rev b
    simp [Fin.rev_inj]
  rw [gptq2Step_def, gptq2Step_def, revLoopState, revLoopState]
  dsimp only
  rw [hz, hQ, hZ]
  congr 1
  rw [← Matrix.mul_sub]
  calc
    revPermMat c * W - revPermMat c * MInv * revPermMat c * (revPermMat c * (Q' - W))
      = revPermMat c * W - revPermMat c * MInv * (revPermMat c * revPermMat c) * (Q' - W) := by
          simp only [Matrix.mul_assoc]
    _ = revPermMat c * W - revPermMat c * (MInv * (Q' - W)) := by
          rw [revPermMat_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = revPermMat c * (W - MInv * (Q' - W)) := (Matrix.mul_sub _ _ _).symm

private lemma runForward_gptq2_revEquiv {c r : ℕ} (MInv : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (st0 : LoopState c r) :
    ∀ (k : ℕ) (hk : k ≤ c),
      runForward
        (gptq2Step (revPermMat c * MInv * revPermMat c) (revPermMat c * W) (revPermMat c * S) rnd)
        k hk (revLoopState st0) =
      revLoopState (runBackwardFrom (gptq2Step MInv W S rnd) (c - k) (Nat.sub_le c k) st0)
  | 0, _ => by simp
  | k + 1, hk => by
      rw [runForward_succ, runForward_gptq2_revEquiv MInv W S rnd st0 k (Nat.le_of_lt hk),
        gptq2Step_revEquiv]
      have hlt : c - (k + 1) < c := by omega
      have hrev : (⟨k, hk⟩ : Fin c).rev = ⟨c - (k + 1), hlt⟩ := by
        apply Fin.ext; rw [Fin.val_rev]
      rw [hrev, runBackwardFrom_step (gptq2Step MInv W S rnd) hlt st0,
        runBackwardFrom_congr (gptq2Step MInv W S rnd) (Nat.sub_le c k) hlt (by omega)]

/-- Running GPTQ with the order-reversing permutation `Fin.revPerm` produces the exact same
quantized and dequantized weights as back-to-front cumulative-error GPTQ (`UDU` factor). -/
theorem gptqAlg_revPerm_eq_gptqType2Back {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqAlg X W S Fin.revPerm hdamp rnd = gptqType2Back X W S hdamp rnd := by
  rw [gptqAlg_def]
  dsimp only
  rw [← revPermMat_def, revPermMat_transpose, gptqOriginal_eq_gptqType2Front,
    gptqType2Front_def, gptqType2Back_def]
  dsimp only
  set hHinv := (posDef_dampedHessian X hdamp).inv
  set hHrevInv := (posDef_dampedHessian (X * revPermMat c) hdamp).inv
  have hinv_eq :
      (dampedHessian (X * revPermMat c) damp)⁻¹ =
        revPermMat c * (dampedHessian X damp)⁻¹ * revPermMat c :=
    inv_dampedHessian_mul_revPermMat X hdamp
  have hlowerInv :
      LDL.lowerInv hHrevInv = revPermMat c * (uduUpper hHinv)⁻¹ * revPermMat c := by
    have hconj' :
        revPermMat c * (uduUpper hHinv)⁻¹ * revPermMat c =
          LDL.lowerInv (posDef_revPermMat_conj hHinv) := by
      rw [uduUpper_inv_eq_revConj hHinv]
      calc
        revPermMat c *
            (revPermMat c * LDL.lowerInv (posDef_revPermMat_conj hHinv) * revPermMat c) *
            revPermMat c
          = (revPermMat c * revPermMat c) * LDL.lowerInv (posDef_revPermMat_conj hHinv) *
              (revPermMat c * revPermMat c) := by simp only [Matrix.mul_assoc]
        _ = LDL.lowerInv (posDef_revPermMat_conj hHinv) := by
              rw [revPermMat_mul_self, Matrix.one_mul, Matrix.mul_one]
    rw [hconj']
    congr 1
  have hst0 :
      (⟨revPermMat c * W, revPermMat c * W, 0⟩ : LoopState c r) = revLoopState ⟨W, W, 0⟩ := by
    simp [revLoopState]
  have hrun := runForward_gptq2_revEquiv (uduUpper hHinv)⁻¹ W S rnd ⟨W, W, 0⟩ c le_rfl
  rw [runBackwardFrom_congr _ (Nat.sub_le c c) (Nat.zero_le c) (Nat.sub_self c),
    runBackwardFrom_zero] at hrun
  rw [hlowerInv, hst0, hrun, revLoopState]
  refine Prod.ext ?_ ?_
  · dsimp only; rw [← Matrix.mul_assoc, revPermMatInt_mul_self, Matrix.one_mul]
  · dsimp only; rw [← Matrix.mul_assoc, revPermMat_mul_self, Matrix.one_mul]

end Step2UDUAndReversal

section Step3CholeskyAndBabai

/-- Exact Cholesky-UDU factorization identity: the unique upper-triangular positive-diagonal
Cholesky factor of a positive definite matrix `H` equals `D_U^{-1/2} * U⁻¹`. -/
theorem choleskyUpper_eq_diagInvSqrt_mul_uduUpper_inv {c : ℕ} {H : Matrix (Fin c) (Fin c) ℝ}
    (hH : H.PosDef) :
    hH.choleskyUpper =
      Matrix.diagonal (fun j ↦ (Real.sqrt (uduDiagEntries hH.inv j))⁻¹) *
        (uduUpper hH.inv)⁻¹ := by
  set U := uduUpper hH.inv
  set d := uduDiagEntries hH.inv
  set DinvSqrt := Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)
  set R := DinvSqrt * U⁻¹
  have hU : U.IsUpperUnitriangular := isUpperUnitriangular_uduUpper hH.inv
  have hUinv : U⁻¹.IsUpperUnitriangular := isUpperUnitriangular_uduUpper_inv hH.inv
  have hdpos : ∀ j, 0 < d j := uduDiagEntries_pos hH.inv
  have hD_upper : DinvSqrt.IsUpperTriangular :=
    fun _ _ hij ↦ Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  have hR_upper : R.IsUpperTriangular := hD_upper.mul hUinv.isUpperTriangular
  have hR_pos : ∀ j, 0 < R j j := fun j ↦ by
    change 0 < (DinvSqrt * U⁻¹) j j
    rw [Matrix.diagonal_mul, hUinv.apply_diag j, mul_one]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (hdpos j))
  have hR_gram : Rᴴ * R = H := by
    have hDsq : DinvSqrtᵀ * DinvSqrt = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hdpos j))]
    have hDmul : Matrix.diagonal (fun j ↦ (d j)⁻¹) * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (ne_of_gt (hdpos i))]
      · simp [hij]
    have hUdet : IsUnit U.det := hU.isUnit_det
    have hHdet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
    have hmul_inv : Rᵀ * R * H⁻¹ = 1 := by
      calc
        Rᵀ * R * H⁻¹
          = (U⁻¹)ᵀ * (DinvSqrtᵀ * DinvSqrt) * U⁻¹ * (U * Matrix.diagonal d * Uᵀ) := by
              rw [uduUpper_mul_diag_mul_transpose hH.inv]
              simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (U⁻¹)ᵀ * Matrix.diagonal (fun j ↦ (d j)⁻¹) * (U⁻¹ * U) *
              Matrix.diagonal d * Uᵀ := by rw [hDsq]; simp only [Matrix.mul_assoc]
        _ = (U⁻¹)ᵀ * (Matrix.diagonal (fun j ↦ (d j)⁻¹) * Matrix.diagonal d) * Uᵀ := by
              rw [Matrix.nonsing_inv_mul _ hUdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * U⁻¹)ᵀ := by rw [hDmul, Matrix.mul_one, Matrix.transpose_mul]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hUdet, Matrix.transpose_one]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc
      Rᵀ * R = Rᵀ * R * (H⁻¹ * H) := by rw [Matrix.nonsing_inv_mul _ hHdet, Matrix.mul_one]
      _ = (Rᵀ * R * H⁻¹) * H := by simp only [Matrix.mul_assoc]
      _ = H := by rw [hmul_inv, Matrix.one_mul]
  exact (Matrix.PosDef.eq_choleskyUpper_of_isUpperTriangular hH hR_upper hR_pos hR_gram).symm

/-- Diagonal entries of `hH.choleskyUpper` equal `(Real.sqrt (uduDiagEntries hH.inv j))⁻¹`. -/
theorem choleskyUpper_diag_eq {c : ℕ} {H : Matrix (Fin c) (Fin c) ℝ} (hH : H.PosDef) (j : Fin c) :
    hH.choleskyUpper j j = (Real.sqrt (uduDiagEntries hH.inv j))⁻¹ := by
  rw [choleskyUpper_eq_diagInvSqrt_mul_uduUpper_inv hH, Matrix.diagonal_mul,
    (isUpperUnitriangular_uduUpper_inv hH.inv).apply_diag j, mul_one]

/-- Exact cancellation `hH.choleskyUpper * uduUpper hH.inv = D_U^{-1/2}` (diagonal). -/
theorem choleskyUpper_mul_uduUpper {c : ℕ} {H : Matrix (Fin c) (Fin c) ℝ} (hH : H.PosDef) :
    hH.choleskyUpper * uduUpper hH.inv =
      Matrix.diagonal (fun j ↦ (Real.sqrt (uduDiagEntries hH.inv j))⁻¹) := by
  rw [choleskyUpper_eq_diagInvSqrt_mul_uduUpper_inv hH, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUpperUnitriangular_uduUpper hH.inv).isUnit_det, Matrix.mul_one]

private lemma babaiQuantizeStep_dequant_ne {c r : ℕ} (A : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) {i j : Fin c} (hij : i ≠ j)
    (st : LoopState c r) :
    (babaiQuantizeStep A S rnd j st).dequant i = st.dequant i := by
  ext col; rw [babaiQuantizeStep_def]; simp [hij]

private lemma runBackwardFrom_dequant_of_lt {c r : ℕ}
    (step : Fin c → LoopState c r → LoopState c r)
    (hstep : ∀ (j i : Fin c) (st : LoopState c r), i ≠ j → (step j st).dequant i = st.dequant i)
    (st0 : LoopState c r) (m : ℕ) (hm : m ≤ c) :
    ∀ (k : Fin c), k.1 < m → (runBackwardFrom step m hm st0).dequant k = st0.dequant k := by
  refine nat_desc_rec (P := fun n hn ↦
      ∀ k : Fin c, k.1 < n → (runBackwardFrom step n hn st0).dequant k = st0.dequant k)
    (fun _ _ ↦ by simp) (fun m' hm' ih k hkm ↦ ?_) m hm
  rw [runBackwardFrom_step step hm' st0]
  have hne : k ≠ ⟨m', hm'⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [hstep ⟨m', hm'⟩ k _ hne]
  exact ih k (by omega)

private lemma gptq2Back_res_formula {c r : ℕ} (UInv : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (m : ℕ) (hm : m ≤ c) :
    (runBackwardFrom (gptq2Step UInv W S rnd) m hm ⟨W, W, 0⟩).res =
      W - UInv * ((runBackwardFrom (gptq2Step UInv W S rnd) m hm ⟨W, W, 0⟩).dequant - W) := by
  by_cases hlt : m < c
  · rw [runBackwardFrom_step (gptq2Step UInv W S rnd) hlt, gptq2Step_def]
  · have hmc : m = c := by omega
    subst m
    simp

private lemma babai_res_cumulative {c r : ℕ} (A : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (m : ℕ) (hm : m ≤ c) :
    ∀ (a : Fin c) (col : Fin r),
      (runBackwardFrom (babaiQuantizeStep A S rnd) m hm ⟨A * W, W, 0⟩).res a col =
        (A * W) a col -
          ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ m ≤ k.1),
            A a k *
              (runBackwardFrom (babaiQuantizeStep A S rnd) m hm ⟨A * W, W, 0⟩).dequant k col := by
  refine nat_desc_rec (P := fun n hn ↦ ∀ (a : Fin c) (col : Fin r),
      (runBackwardFrom (babaiQuantizeStep A S rnd) n hn ⟨A * W, W, 0⟩).res a col =
        (A * W) a col -
          ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ n ≤ k.1),
            A a k *
              (runBackwardFrom (babaiQuantizeStep A S rnd) n hn ⟨A * W, W, 0⟩).dequant k col)
    (fun a col ↦ ?_) (fun m' hlt ih a col ↦ ?_) m hm
  · have hempty : Finset.univ.filter (fun k : Fin c ↦ c ≤ k.1) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [runBackwardFrom_self, hempty, Finset.sum_empty, sub_zero]
  · let j : Fin c := ⟨m', hlt⟩
    have hfilt :
        Finset.univ.filter (fun k : Fin c ↦ m' ≤ k.1) =
          insert j (Finset.univ.filter (fun k : Fin c ↦ m' + 1 ≤ k.1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j]; omega
    rw [hfilt, Finset.sum_insert (by simp [j])]
    have hstep :
        (runBackwardFrom (babaiQuantizeStep A S rnd) m' hlt.le ⟨A * W, W, 0⟩).res a col =
          (runBackwardFrom (babaiQuantizeStep A S rnd) (m' + 1) hlt ⟨A * W, W, 0⟩).res a col -
            A a j *
              (runBackwardFrom (babaiQuantizeStep A S rnd) m' hlt.le ⟨A * W, W, 0⟩).dequant
                j col := by
      rw [runBackwardFrom_step (babaiQuantizeStep A S rnd) hlt, babaiQuantizeStep_def]; simp [j]
    have hdeq_tail :
        ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ m' + 1 ≤ k.1),
          A a k *
            (runBackwardFrom (babaiQuantizeStep A S rnd) m' hlt.le ⟨A * W, W, 0⟩).dequant k col =
        ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ m' + 1 ≤ k.1),
          A a k *
            (runBackwardFrom (babaiQuantizeStep A S rnd) (m' + 1) hlt ⟨A * W, W, 0⟩).dequant
              k col := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : m' + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hne : k ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
      rw [runBackwardFrom_step (babaiQuantizeStep A S rnd) hlt,
        congrFun (babaiQuantizeStep_dequant_ne A S rnd hne _) col]
    rw [hstep, ih a col, hdeq_tail]; ring

private lemma babai_omega_formula {c r : ℕ} {UInv : Matrix (Fin c) (Fin c) ℝ}
    (hUInv : UInv.IsUpperUnitriangular) {dPos : Fin c → ℝ} (hdPos : ∀ j, dPos j ≠ 0)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c) (col : Fin r) :
    let A := Matrix.diagonal dPos * UInv
    let stB := runBackwardFrom (babaiQuantizeStep A S rnd) (j.1 + 1) j.isLt ⟨A * W, W, 0⟩
    stB.res j col / A j j = (W - UInv * (stB.dequant - W)) j col := by
  intro A stB
  have hAjj : A j j = dPos j := by simp only [A, Matrix.diagonal_mul, hUInv.apply_diag j, mul_one]
  have hres := babai_res_cumulative A W S rnd (j.1 + 1) j.isLt j col
  have hAW : (A * W) j col = dPos j * (UInv * W) j col := by
    simp only [A, Matrix.mul_assoc, Matrix.diagonal_mul]
  have hsum :
      ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ j.1 + 1 ≤ k.1), A j k * stB.dequant k col =
      dPos j *
        ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ j.1 + 1 ≤ k.1),
          UInv j k * stB.dequant k col := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [A, Matrix.diagonal_mul, mul_assoc]
  have hdiv :
      stB.res j col / A j j =
        (UInv * W) j col -
          ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ j.1 + 1 ≤ k.1),
            UInv j k * stB.dequant k col := by
    rw [hres, hAW, hsum, hAjj, ← mul_sub, mul_div_cancel_left₀ _ (hdPos j)]
  have hfull :
      (UInv * stB.dequant) j col =
        W j col +
          ∑ k ∈ Finset.univ.filter (fun k : Fin c ↦ j.1 + 1 ≤ k.1),
            UInv j k * stB.dequant k col := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hfr := runBackwardFrom_dequant_of_lt (babaiQuantizeStep A S rnd)
      (fun _ _ st hne ↦ babaiQuantizeStep_dequant_ne A S rnd hne st) ⟨A * W, W, 0⟩
      (j.1 + 1) j.isLt j (Nat.lt_succ_self j.1)
    rw [hUInv.apply_diag j, one_mul, congrFun hfr col]
    congr 1
    refine (Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)).symm
    · have hjk : j.1 + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
      exact Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; omega, Finset.mem_univ k⟩
    · have hne : k.1 ≠ j.1 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
      have hnotle : ¬ j.1 + 1 ≤ k.1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      rw [hUInv.isUpperTriangular (show k < j by change k.1 < j.1; omega), zero_mul]
  rw [hdiv, Matrix.mul_sub, Matrix.sub_apply, Matrix.sub_apply]
  linarith

private lemma gptq2Back_babai_induction {c r : ℕ} {UInv : Matrix (Fin c) (Fin c) ℝ}
    (hUInv : UInv.IsUpperUnitriangular) {dPos : Fin c → ℝ} (hdPos : ∀ j, dPos j ≠ 0)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) :
    let A := Matrix.diagonal dPos * UInv
    ∀ (m : ℕ) (hm : m ≤ c),
      (runBackwardFrom (gptq2Step UInv W S rnd) m hm ⟨W, W, 0⟩).intW =
        (runBackwardFrom (babaiQuantizeStep A S rnd) m hm ⟨A * W, W, 0⟩).intW ∧
      (runBackwardFrom (gptq2Step UInv W S rnd) m hm ⟨W, W, 0⟩).dequant =
        (runBackwardFrom (babaiQuantizeStep A S rnd) m hm ⟨A * W, W, 0⟩).dequant := by
  intro A m hm
  refine nat_desc_rec (P := fun n hn ↦
      (runBackwardFrom (gptq2Step UInv W S rnd) n hn ⟨W, W, 0⟩).intW =
        (runBackwardFrom (babaiQuantizeStep A S rnd) n hn ⟨A * W, W, 0⟩).intW ∧
      (runBackwardFrom (gptq2Step UInv W S rnd) n hn ⟨W, W, 0⟩).dequant =
        (runBackwardFrom (babaiQuantizeStep A S rnd) n hn ⟨A * W, W, 0⟩).dequant)
    (by simp) (fun m' hlt ⟨ih_intW, ih_deq⟩ ↦ ?_) m hm
  have homega :
      (runBackwardFrom (gptq2Step UInv W S rnd) (m' + 1) hlt ⟨W, W, 0⟩).res ⟨m', hlt⟩ =
        fun col ↦
          (runBackwardFrom (babaiQuantizeStep A S rnd) (m' + 1) hlt ⟨A * W, W, 0⟩).res
            ⟨m', hlt⟩ col / A ⟨m', hlt⟩ ⟨m', hlt⟩ := by
    ext col
    rw [gptq2Back_res_formula UInv W S rnd (m' + 1) hlt, ih_deq]
    exact (babai_omega_formula hUInv hdPos W S rnd ⟨m', hlt⟩ col).symm
  rw [runBackwardFrom_step (gptq2Step UInv W S rnd) hlt,
    runBackwardFrom_step (babaiQuantizeStep A S rnd) hlt, gptq2Step_def, babaiQuantizeStep_def]
  refine ⟨?_, ?_⟩
  · ext a b; simp only [Matrix.of_apply, roundVec_apply, congrFun homega b, ih_intW]
  · ext a b; simp only [setRow_apply, roundVec_apply, congrFun homega b, ih_deq]

/-- Intermediate-row equivalence: at every index `j`, back-to-front cumulative-error GPTQ and
Babai-Quantize feed identical pre-rounding row vectors `ω̂^(j) = ω̃^(j)` into scaling/rounding. -/
theorem gptq2Back_eq_babai_omega {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn)
    (j : Fin c) :
    let hH := posDef_dampedHessian X hdamp
    let UInv := (uduUpper hH.inv)⁻¹
    let A := hH.choleskyUpper
    (runBackwardFrom (gptq2Step UInv W S rnd) (j.1 + 1) j.isLt ⟨W, W, 0⟩).res j =
      fun col ↦
        (runBackwardFrom (babaiQuantizeStep A S rnd) (j.1 + 1) j.isLt ⟨A * W, W, 0⟩).res j col /
          A j j := by
  intro hH UInv A
  have hUInv : UInv.IsUpperUnitriangular := isUpperUnitriangular_uduUpper_inv hH.inv
  let dPos : Fin c → ℝ := fun i ↦ (Real.sqrt (uduDiagEntries hH.inv i))⁻¹
  have hdPos : ∀ i, dPos i ≠ 0 := fun i ↦
    ne_of_gt (inv_pos.mpr (Real.sqrt_pos.mpr (uduDiagEntries_pos hH.inv i)))
  have hAeq : A = Matrix.diagonal dPos * UInv :=
    choleskyUpper_eq_diagInvSqrt_mul_uduUpper_inv hH
  have hdeq := (gptq2Back_babai_induction hUInv hdPos W S rnd (j.1 + 1) j.isLt).2
  ext col
  rw [gptq2Back_res_formula UInv W S rnd (j.1 + 1) j.isLt, hAeq, hdeq]
  exact (babai_omega_formula hUInv hdPos W S rnd j col).symm

/-- Equivalence of back-to-front cumulative-error GPTQ and default-order Babai-Quantize for any
rounding function. -/
theorem gptqType2Back_eq_babaiQuantizeDefault {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqType2Back X W S hdamp rnd = babaiQuantizeDefault X W S hdamp rnd := by
  rw [gptqType2Back_def, babaiQuantizeDefault_def]
  dsimp only
  set hH := posDef_dampedHessian X hdamp
  have hUInv : ((uduUpper hH.inv)⁻¹).IsUpperUnitriangular :=
    isUpperUnitriangular_uduUpper_inv hH.inv
  let dPos : Fin c → ℝ := fun i ↦ (Real.sqrt (uduDiagEntries hH.inv i))⁻¹
  have hdPos : ∀ i, dPos i ≠ 0 := fun i ↦
    ne_of_gt (inv_pos.mpr (Real.sqrt_pos.mpr (uduDiagEntries_pos hH.inv i)))
  have hAeq : hH.choleskyUpper = Matrix.diagonal dPos * (uduUpper hH.inv)⁻¹ :=
    choleskyUpper_eq_diagInvSqrt_mul_uduUpper_inv hH
  obtain ⟨hintW, hdeq⟩ := gptq2Back_babai_induction hUInv hdPos W S rnd 0 (Nat.zero_le c)
  rw [runBackwardFrom_zero, runBackwardFrom_zero] at hintW hdeq
  rw [hAeq]
  exact Prod.ext hintW hdeq

end Step3CholeskyAndBabai

section MainTheoremGPTQBabai

/-- Reversing the column order of a permutation matrix `σ.permMatrix ℝ` corresponds to left
multiplication by `Fin.revPerm` in `Equiv.Perm (Fin c)`. -/
theorem permMatrix_revPerm_mul_apply {c : ℕ} (σ : Equiv.Perm (Fin c)) (i j : Fin c) :
    ((Fin.revPerm * σ).permMatrix ℝ) i j = (σ.permMatrix ℝ) i j.rev := by
  rw [permMatrix_apply_eq, permMatrix_apply_eq]
  change (if (σ i).rev = j then (1 : ℝ) else 0) = if σ i = j.rev then 1 else 0
  exact if_congr Fin.rev_eq_iff rfl rfl

/-- Babai-Quantize with the identity permutation equals default-order Babai-Quantize. -/
theorem babaiQuantize_one {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    babaiQuantize X W S 1 hdamp rnd = babaiQuantizeDefault X W S hdamp rnd := by
  rw [babaiQuantize_def]
  simp [Matrix.permMatrix_one]

/-- GPTQ with the identity permutation equals original front-to-back GPTQ. -/
theorem gptqAlg_one {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqAlg X W S 1 hdamp rnd = gptqOriginal X W S hdamp rnd := by
  rw [gptqAlg_def]
  simp [Matrix.permMatrix_one]

/-- Running GPTQ in back-to-front order (`σ = Fin.revPerm`) produces the exact same output as
default-order Babai-Quantize for any rounding function. -/
theorem gptqAlg_revPerm_eq_babaiQuantizeDefault {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqAlg X W S Fin.revPerm hdamp rnd = babaiQuantizeDefault X W S hdamp rnd :=
  (gptqAlg_revPerm_eq_gptqType2Back X W S hdamp rnd).trans
    (gptqType2Back_eq_babaiQuantizeDefault X W S hdamp rnd)

/-- Original front-to-back GPTQ equals Babai-Quantize executed in reversed coordinate order. -/
theorem gptqOriginal_eq_babaiQuantize_revPerm {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    gptqOriginal X W S hdamp rnd = babaiQuantize X W S Fin.revPerm hdamp rnd := by
  have h := gptqAlg_revPerm_eq_babaiQuantizeDefault
    (X * revPermMat c) (revPermMat c * W) (revPermMat c * S) hdamp rnd
  rw [gptqAlg_def] at h
  dsimp only at h
  rw [← revPermMat_def, revPermMat_transpose, Matrix.mul_assoc, revPermMat_mul_self,
    Matrix.mul_one, ← Matrix.mul_assoc, revPermMat_mul_self, Matrix.one_mul, ← Matrix.mul_assoc,
    revPermMat_mul_self, Matrix.one_mul] at h
  rw [babaiQuantize_def]
  dsimp only
  rw [← revPermMat_def, revPermMat_transpose]
  refine Prod.ext ?_ ?_
  · rw [← congrArg Prod.fst h, ← Matrix.mul_assoc, revPermMatInt_mul_self, Matrix.one_mul]
  · rw [← congrArg Prod.snd h, ← Matrix.mul_assoc, revPermMat_mul_self, Matrix.one_mul]

/-- Exact algebraic equivalence of GPTQ and Babai-Quantize under opposite coordinate orders: for
every permutation `σ : Equiv.Perm (Fin c)` and every rounding function `rnd`, GPTQ with order `σ`
returns the identical `(Z, Q)` pair as Babai-Quantize with reversed column order
`Fin.revPerm * σ`. -/
theorem gptqAlg_eq_babaiQuantize {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) :
    gptqAlg X W S σ hdamp rnd = babaiQuantize X W S (Fin.revPerm * σ) hdamp rnd := by
  rw [gptqAlg_def]
  dsimp only
  rw [gptqOriginal_eq_babaiQuantize_revPerm, babaiQuantize_def, babaiQuantize_def]
  dsimp only
  have hP : (Fin.revPerm * σ).permMatrix ℝ = σ.permMatrix ℝ * (Fin.revPerm).permMatrix ℝ :=
    Matrix.permMatrix_mul Fin.revPerm σ
  have hPℤ : (Fin.revPerm * σ).permMatrix ℤ = σ.permMatrix ℤ * (Fin.revPerm).permMatrix ℤ :=
    Matrix.permMatrix_mul Fin.revPerm σ
  rw [hP, hPℤ, Matrix.transpose_mul, Matrix.mul_assoc X,
    Matrix.mul_assoc ((Fin.revPerm).permMatrix ℝ)ᵀ,
    Matrix.mul_assoc ((Fin.revPerm).permMatrix ℝ)ᵀ, Matrix.mul_assoc (σ.permMatrix ℤ),
    Matrix.mul_assoc (σ.permMatrix ℝ)]

/-- Symmetric form of the GPTQ-Babai equivalence indexed by Babai's permutation `τ`. -/
theorem babaiQuantize_eq_gptqAlg {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (τ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) :
    babaiQuantize X W S τ hdamp rnd = gptqAlg X W S (Fin.revPerm * τ) hdamp rnd := by
  have hsq : (Fin.revPerm : Equiv.Perm (Fin c)) * (Fin.revPerm * τ) = τ := by ext i; simp
  rw [gptqAlg_eq_babaiQuantize, hsq]

end MainTheoremGPTQBabai

section IneffectivenessOfComposition

/-- One step of Babai-Quantize augmented with an extra GPTQ-style error propagation term
`A * U * e_j * ε^(j)`. -/
noncomputable def babaiQuantizeRefinedStep {c r : ℕ} (A U : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c)
    (st : LoopState c r) : LoopState c r :=
  let omega : Fin r → ℝ := fun col ↦ st.res j col / A j j
  let zeta : Fin r → ℝ := fun col ↦ omega col / S j col
  let zRow : Fin r → ℤ := roundVec rnd zeta
  let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
  let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col)
  let eps : Fin r → ℝ := fun col ↦ Q' j col - omega col
  let Y' := st.res - colMulRow (fun a ↦ A a j) (fun col ↦ Q' j col) +
    colMulRow (fun a ↦ (A * U) a j) eps
  ⟨Y', Q', Z'⟩

/-- Definitional expansion of `babaiQuantizeRefinedStep`. -/
theorem babaiQuantizeRefinedStep_def {c r : ℕ} (A U : Matrix (Fin c) (Fin c) ℝ)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (j : Fin c)
    (st : LoopState c r) :
    babaiQuantizeRefinedStep A U S rnd j st =
      let omega : Fin r → ℝ := fun col ↦ st.res j col / A j j
      let zeta : Fin r → ℝ := fun col ↦ omega col / S j col
      let zRow : Fin r → ℤ := roundVec rnd zeta
      let Z' := Matrix.of fun a b ↦ if a = j then zRow b else st.intW a b
      let Q' := setRow st.dequant j (fun col ↦ (zRow col : ℝ) * S j col)
      let eps : Fin r → ℝ := fun col ↦ Q' j col - omega col
      let Y' := st.res - colMulRow (fun a ↦ A a j) (fun col ↦ Q' j col) +
        colMulRow (fun a ↦ (A * U) a j) eps
      ⟨Y', Q', Z'⟩ := by rfl

/-- Babai-Quantize in default order augmented at every step with an extra GPTQ-style
error propagation term `A * U * e_j * ε^(j)`. -/
noncomputable def babaiQuantizeRefined {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    Matrix (Fin c) (Fin r) ℤ × Matrix (Fin c) (Fin r) ℝ :=
  let hH := posDef_dampedHessian X hdamp
  let A := hH.choleskyUpper
  let U := uduUpper hH.inv
  let out := runBackward (babaiQuantizeRefinedStep A U S rnd) c le_rfl ⟨A * W, W, 0⟩
  (out.intW, out.dequant)

/-- Definitional expansion of `babaiQuantizeRefined`. -/
theorem babaiQuantizeRefined_def {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    babaiQuantizeRefined X W S hdamp rnd =
      let hH := posDef_dampedHessian X hdamp
      let A := hH.choleskyUpper
      let U := uduUpper hH.inv
      let out := runBackward (babaiQuantizeRefinedStep A U S rnd) c le_rfl ⟨A * W, W, 0⟩
      (out.intW, out.dequant) := by rfl

/-- Off-diagonal entries of `hH.choleskyUpper * uduUpper hH.inv` vanish identically. -/
theorem choleskyUpper_mul_uduUpper_apply_ne {c : ℕ} {H : Matrix (Fin c) (Fin c) ℝ}
    (hH : H.PosDef) {k j : Fin c} (hkj : k ≠ j) :
    (hH.choleskyUpper * uduUpper hH.inv) k j = 0 := by
  rw [choleskyUpper_mul_uduUpper hH, Matrix.diagonal_apply_ne _ hkj]

private lemma babaiRefined_induction {c r : ℕ} {A U : Matrix (Fin c) (Fin c) ℝ}
    (hAU : ∀ k j : Fin c, k < j → (A * U) k j = 0)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (st0 : LoopState c r)
    (m : ℕ) (hm : m ≤ c) :
    (∀ i : Fin c, i.1 < m →
      (runBackwardFrom (babaiQuantizeRefinedStep A U S rnd) m hm st0).res i =
        (runBackwardFrom (babaiQuantizeStep A S rnd) m hm st0).res i) ∧
    (runBackwardFrom (babaiQuantizeRefinedStep A U S rnd) m hm st0).intW =
      (runBackwardFrom (babaiQuantizeStep A S rnd) m hm st0).intW ∧
    (runBackwardFrom (babaiQuantizeRefinedStep A U S rnd) m hm st0).dequant =
      (runBackwardFrom (babaiQuantizeStep A S rnd) m hm st0).dequant := by
  refine nat_desc_rec (P := fun n hn ↦
      (∀ i : Fin c, i.1 < n →
        (runBackwardFrom (babaiQuantizeRefinedStep A U S rnd) n hn st0).res i =
          (runBackwardFrom (babaiQuantizeStep A S rnd) n hn st0).res i) ∧
      (runBackwardFrom (babaiQuantizeRefinedStep A U S rnd) n hn st0).intW =
        (runBackwardFrom (babaiQuantizeStep A S rnd) n hn st0).intW ∧
      (runBackwardFrom (babaiQuantizeRefinedStep A U S rnd) n hn st0).dequant =
        (runBackwardFrom (babaiQuantizeStep A S rnd) n hn st0).dequant)
    (by simp) (fun m' hlt ⟨ih_res, ih_intW, ih_deq⟩ ↦ ?_) m hm
  have hres_j := ih_res ⟨m', hlt⟩ (Nat.lt_succ_self m')
  rw [runBackwardFrom_step (babaiQuantizeRefinedStep A U S rnd) hlt,
    runBackwardFrom_step (babaiQuantizeStep A S rnd) hlt,
    babaiQuantizeRefinedStep_def, babaiQuantizeStep_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i him
    ext col
    have hres_i := ih_res i (Nat.lt_succ_of_lt him)
    simp only [Matrix.add_apply, Matrix.sub_apply, colMulRow_apply, setRow_apply, roundVec_apply,
      ↓reduceIte, congrFun hres_i col, congrFun hres_j col, hAU i ⟨m', hlt⟩ him, zero_mul,
      add_zero]
  · ext a b
    simp only [Matrix.of_apply, roundVec_apply, congrFun hres_j b, ih_intW]
  · ext a b
    simp only [setRow_apply, roundVec_apply, congrFun hres_j b, ih_deq]

/-- Adding a GPTQ-style correction `A * U * e_j * ε^(j)` inside Babai-Quantize leaves every
intermediate pre-rounding row vector `ω̃^(j)` completely unchanged. -/
theorem babaiQuantizeRefined_omega_eq {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn)
    (j : Fin c) :
    let hH := posDef_dampedHessian X hdamp
    let A := hH.choleskyUpper
    let U := uduUpper hH.inv
    (fun col ↦
      (runBackwardFrom (babaiQuantizeRefinedStep A U S rnd) (j.1 + 1) j.isLt ⟨A * W, W, 0⟩).res
        j col / A j j) =
    (fun col ↦
      (runBackwardFrom (babaiQuantizeStep A S rnd) (j.1 + 1) j.isLt ⟨A * W, W, 0⟩).res
        j col / A j j) := by
  intro hH A U
  have hAU : ∀ k l : Fin c, k < l → (A * U) k l = 0 := fun k l hkl ↦
    choleskyUpper_mul_uduUpper_apply_ne hH (ne_of_lt hkl)
  have hres := (babaiRefined_induction hAU S rnd ⟨A * W, W, 0⟩ (j.1 + 1) j.isLt).1
    j (Nat.lt_succ_self j.1)
  ext col
  rw [congrFun hres col]

/-- Adding a GPTQ-style correction term at every iteration of Babai-Quantize produces the exact
same output `(Z, Q)` as unrefined Babai-Quantize. -/
theorem babaiQuantizeRefined_eq_babaiQuantizeDefault {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn) :
    babaiQuantizeRefined X W S hdamp rnd = babaiQuantizeDefault X W S hdamp rnd := by
  rw [babaiQuantizeRefined_def, babaiQuantizeDefault_def]
  dsimp only
  set hH := posDef_dampedHessian X hdamp
  have hAU : ∀ k l : Fin c, k < l → (hH.choleskyUpper * uduUpper hH.inv) k l = 0 :=
    fun k l hkl ↦ choleskyUpper_mul_uduUpper_apply_ne hH (ne_of_lt hkl)
  obtain ⟨_, hintW, hdeq⟩ :=
    babaiRefined_induction hAU S rnd ⟨hH.choleskyUpper * W, W, 0⟩ 0 (Nat.zero_le c)
  rw [runBackwardFrom_zero, runBackwardFrom_zero] at hintW hdeq
  exact Prod.ext hintW hdeq

private lemma runForward_gptq1_output_spec {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c) (a : Fin c) (b : Fin r), a.1 < k →
      (runForward (gptq1Step L S rnd) k hk ⟨W, W, 0⟩).dequant a b =
        ((runForward (gptq1Step L S rnd) k hk ⟨W, W, 0⟩).intW a b : ℝ) * S a b ∧
      ∃ x : ℝ, (runForward (gptq1Step L S rnd) k hk ⟨W, W, 0⟩).intW a b = rnd x
  | 0, _, a, _, ha => (Nat.not_lt_zero a.1 ha).elim
  | k + 1, hk, a, b, ha => by
      rw [runForward_succ, gptq1Step_def]
      by_cases heq : a = ⟨k, hk⟩
      · subst heq
        simp only [setRow_apply, Matrix.of_apply, roundVec_apply, ↓reduceIte]
        exact ⟨trivial, _, rfl⟩
      · have halt : a.1 < k := by have hne : a.1 ≠ k := fun h ↦ heq (Fin.ext h); omega
        simp only [setRow_apply, Matrix.of_apply, heq, ↓reduceIte]
        exact runForward_gptq1_output_spec L W S rnd k (Nat.le_of_lt hk) a b halt

private lemma gptqAlg_output_spec {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) (a : Fin c) (b : Fin r) :
    let res := gptqAlg X W S σ hdamp rnd
    res.2 a b = (res.1 a b : ℝ) * S a b ∧ ∃ x : ℝ, res.1 a b = rnd x := by
  dsimp only
  rw [gptqAlg_def]
  dsimp only
  rw [gptqOriginal_def]
  dsimp only
  rw [permMatrix_mul_apply, permMatrix_mul_apply]
  have hspec := runForward_gptq1_output_spec
    (LDL.lower (posDef_dampedHessian (X * σ.permMatrix ℝ) hdamp).inv)
    ((σ.permMatrix ℝ)ᵀ * W) ((σ.permMatrix ℝ)ᵀ * S) rnd c le_rfl (σ a) b (σ a).isLt
  have hS : ((σ.permMatrix ℝ)ᵀ * S) (σ a) b = S a b := by
    rw [Matrix.transpose_permMatrix, permMatrix_mul_apply]
    simp
  simpa only [hS] using hspec

private lemma runForward_gptq1_fixedPoint {c r : ℕ} (L : Matrix (Fin c) (Fin c) ℝ)
    (Z0 : Matrix (Fin c) (Fin r) ℤ) (Q0 S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn)
    (hQ0 : ∀ a b, Q0 a b = (Z0 a b : ℝ) * S a b)
    (hS : ∀ a b, S a b ≠ 0)
    (hZ0 : ∀ a b, rnd (Z0 a b : ℝ) = Z0 a b) :
    ∀ (k : ℕ) (hk : k ≤ c),
      (runForward (gptq1Step L S rnd) k hk ⟨Q0, Q0, 0⟩).res = Q0 ∧
      (runForward (gptq1Step L S rnd) k hk ⟨Q0, Q0, 0⟩).dequant = Q0 ∧
      ∀ a b, (runForward (gptq1Step L S rnd) k hk ⟨Q0, Q0, 0⟩).intW a b =
        if a.1 < k then Z0 a b else 0
  | 0, _ => ⟨by simp, by simp, fun _ _ ↦ by simp⟩
  | k + 1, hk => by
      obtain ⟨ih_res, ih_deq, ih_intW⟩ :=
        runForward_gptq1_fixedPoint L Z0 Q0 S rnd hQ0 hS hZ0 k (Nat.le_of_lt hk)
      have hzRow :
          ∀ b : Fin r,
            roundVec rnd
              (fun col ↦
                (runForward (gptq1Step L S rnd) k (Nat.le_of_lt hk) ⟨Q0, Q0, 0⟩).res ⟨k, hk⟩ col /
                  S ⟨k, hk⟩ col) b = Z0 ⟨k, hk⟩ b := fun b ↦ by
        rw [roundVec_apply, ih_res, hQ0 ⟨k, hk⟩ b, mul_div_cancel_right₀ _ (hS ⟨k, hk⟩ b),
          hZ0 ⟨k, hk⟩ b]
      rw [runForward_succ, gptq1Step_def]
      refine ⟨?_, ?_, ?_⟩
      · ext a b
        simp only [Matrix.add_apply, colMulRow_apply, setRow_apply, ↓reduceIte]
        rw [hzRow b, ← hQ0 ⟨k, hk⟩ b, ih_res, sub_self, mul_zero, add_zero]
      · ext a b
        simp only [setRow_apply]
        by_cases heq : a = ⟨k, hk⟩
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), hzRow b, heq, ← hQ0 ⟨k, hk⟩ b]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), ih_deq]
      · intro a b
        simp only [Matrix.of_apply]
        by_cases heq : a = ⟨k, hk⟩
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), hzRow b, heq,
            ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self k) h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), ih_intW a b]
          have hne : a.1 ≠ k := fun h ↦ heq (Fin.ext h)
          exact if_congr (by omega : a.1 < k ↔ a.1 < k + 1) rfl rfl

/-- Fixed-point property of GPTQ: running GPTQ with any permutation `σ` on a weight matrix `Q0`
already on the quantization grid produces zero error at every step and returns `(Z0, Q0)`. -/
theorem gptqAlg_fixedPoint {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (Z0 : Matrix (Fin c) (Fin r) ℤ) (Q0 S : Matrix (Fin c) (Fin r) ℝ)
    (σ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn)
    (hQ0 : ∀ a b, Q0 a b = (Z0 a b : ℝ) * S a b)
    (hS : ∀ a b, S a b ≠ 0)
    (hZ0 : ∀ a b, rnd (Z0 a b : ℝ) = Z0 a b) :
    gptqAlg X Q0 S σ hdamp rnd = (Z0, Q0) := by
  rw [gptqAlg_def]
  dsimp only
  rw [gptqOriginal_def]
  dsimp only
  set P := σ.permMatrix ℝ
  set Pℤ := σ.permMatrix ℤ
  have hQ0' : ∀ a b, (Pᵀ * Q0) a b = ((Pℤᵀ * Z0) a b : ℝ) * (Pᵀ * S) a b := fun a b ↦ by
    simp only [P, Pℤ, Matrix.transpose_permMatrix, permMatrix_mul_apply]; exact hQ0 (σ⁻¹ a) b
  have hS' : ∀ a b, (Pᵀ * S) a b ≠ 0 := fun a b ↦ by
    simp only [P, Matrix.transpose_permMatrix, permMatrix_mul_apply]; exact hS (σ⁻¹ a) b
  have hZ0' : ∀ a b, rnd ((Pℤᵀ * Z0) a b : ℝ) = (Pℤᵀ * Z0) a b := fun a b ↦ by
    simp only [Pℤ, Matrix.transpose_permMatrix, permMatrix_mul_apply]; exact hZ0 (σ⁻¹ a) b
  obtain ⟨_, hdeq, hintW⟩ := runForward_gptq1_fixedPoint
    (LDL.lower (posDef_dampedHessian (X * P) hdamp).inv)
    (Pℤᵀ * Z0) (Pᵀ * Q0) (Pᵀ * S) rnd hQ0' hS' hZ0' c le_rfl
  have hintW_eq :
      (runForward (gptq1Step (LDL.lower (posDef_dampedHessian (X * P) hdamp).inv) (Pᵀ * S) rnd)
        c le_rfl ⟨Pᵀ * Q0, Pᵀ * Q0, 0⟩).intW = Pℤᵀ * Z0 := by
    ext a b; rw [hintW a b, ite_eq_left_iff.mpr (fun h ↦ absurd a.isLt h)]
  rw [hintW_eq, hdeq]
  refine Prod.ext ?_ ?_
  · dsimp only [Pℤ]; rw [← Matrix.mul_assoc, permMatrix_mul_transpose_self, Matrix.one_mul]
  · dsimp only [P]; rw [← Matrix.mul_assoc, permMatrix_mul_transpose_self, Matrix.one_mul]

/-- Post-composition idempotence of GPTQ on Babai-Quantize output: for any idempotent rounding
function and nonzero scales, applying GPTQ in any order `σ` to the dequantized output of
Babai-Quantize (in any order `τ`) returns the exact same `(Z, Q)` pair. -/
theorem gptqAlg_comp_babaiQuantize {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ τ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) (hS : ∀ a b, S a b ≠ 0) (hrnd : ∀ x : ℝ, rnd (rnd x : ℝ) = rnd x) :
    gptqAlg X (babaiQuantize X W S τ hdamp rnd).2 S σ hdamp rnd =
      babaiQuantize X W S τ hdamp rnd := by
  rw [babaiQuantize_eq_gptqAlg X W S τ hdamp rnd]
  set res := gptqAlg X W S (Fin.revPerm * τ) hdamp rnd
  have hQ0 : ∀ a b, res.2 a b = (res.1 a b : ℝ) * S a b := fun a b ↦
    (gptqAlg_output_spec X W S (Fin.revPerm * τ) hdamp rnd a b).1
  have hZ0 : ∀ a b, rnd (res.1 a b : ℝ) = res.1 a b := fun a b ↦ by
    obtain ⟨x, hx⟩ := (gptqAlg_output_spec X W S (Fin.revPerm * τ) hdamp rnd a b).2
    rw [hx, hrnd x]
  exact gptqAlg_fixedPoint X res.1 res.2 S σ hdamp rnd hQ0 hS hZ0

/-- Idempotence of GPTQ across arbitrary coordinate orderings for idempotent rounding. -/
theorem gptqAlg_idempotent {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (σ₁ σ₂ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) (hS : ∀ a b, S a b ≠ 0) (hrnd : ∀ x : ℝ, rnd (rnd x : ℝ) = rnd x) :
    gptqAlg X (gptqAlg X W S σ₁ hdamp rnd).2 S σ₂ hdamp rnd =
      gptqAlg X W S σ₁ hdamp rnd := by
  rw [gptqAlg_eq_babaiQuantize X W S σ₁ hdamp rnd]
  exact gptqAlg_comp_babaiQuantize X W S σ₂ (Fin.revPerm * σ₁) hdamp rnd hS hrnd

/-- Idempotence of Babai-Quantize across arbitrary coordinate orderings for idempotent
rounding. -/
theorem babaiQuantize_idempotent {n c r : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (W S : Matrix (Fin c) (Fin r) ℝ) (τ₁ τ₂ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp)
    (rnd : RoundingFn) (hS : ∀ a b, S a b ≠ 0) (hrnd : ∀ x : ℝ, rnd (rnd x : ℝ) = rnd x) :
    babaiQuantize X (babaiQuantize X W S τ₁ hdamp rnd).2 S τ₂ hdamp rnd =
      babaiQuantize X W S τ₁ hdamp rnd := by
  rw [babaiQuantize_eq_gptqAlg X _ S τ₂ hdamp rnd]
  exact gptqAlg_comp_babaiQuantize X W S (Fin.revPerm * τ₂) τ₁ hdamp rnd hS hrnd

end IneffectivenessOfComposition

section NonVacuityWitness

/-- Concrete non-diagonal `2 × 2` positive-definite witness verifying non-vacuity of the
GPTQ-Babai equivalence, refined Babai invariance, and post-composition idempotence. -/
theorem gptq_babai_equivalence_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 3, -7 / 4], ![5 / 2, 2 / 3]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1], ![1, 1 / 4]]
    let hdamp : (0 : ℝ) < 1 := zero_lt_one
    dampedHessian X 1 0 1 ≠ 0 ∧
      gptqAlg X W S 1 hdamp round = babaiQuantize X W S Fin.revPerm hdamp round ∧
      gptqAlg X W S Fin.revPerm hdamp round = babaiQuantizeDefault X W S hdamp round ∧
      babaiQuantizeRefined X W S hdamp round = babaiQuantizeDefault X W S hdamp round ∧
      gptqAlg X (babaiQuantizeDefault X W S hdamp round).2 S 1 hdamp round =
        babaiQuantizeDefault X W S hdamp round := by
  intro X W S hdamp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dampedHessian_def]
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  · simpa using gptqAlg_eq_babaiQuantize X W S 1 hdamp round
  · exact gptqAlg_revPerm_eq_babaiQuantizeDefault X W S hdamp round
  · exact babaiQuantizeRefined_eq_babaiQuantizeDefault X W S hdamp round
  · have hS : ∀ a b, S a b ≠ 0 := fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [S]
    have hrnd : ∀ x : ℝ, round (round x : ℝ) = round x := fun x ↦ round_intCast (round x)
    rw [← babaiQuantize_one X W S hdamp round]
    exact gptqAlg_comp_babaiQuantize X W S 1 1 hdamp round hS hrnd

end NonVacuityWitness

end Papers.arxiv_2507_18553
