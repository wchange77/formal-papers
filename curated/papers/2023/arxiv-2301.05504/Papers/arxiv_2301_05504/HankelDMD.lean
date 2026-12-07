module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen A Falconer, David J. B. Lloyd,
   Naratip Santitissadeekorn, "Combining Dynamic Mode Decomposition with Ensemble Kalman
   Filtering for Tracking and Forecasting", arXiv:2301.05504 (v1),
   https://arxiv.org/abs/2301.05504, DOI: https://doi.org/10.1016/j.physd.2023.133741. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05504.DynamicModeDecomposition

/-!
# Converse Exact-DMD Eigenvalue Correspondence and Hankel-DMD (`arXiv:2301.05504v1`)

Formalization of the converse exact-DMD eigenvalue correspondence (Subsection 2.1) and Hankel
time-delay embedding DMD (Subsection 2.1.1) from Stephen A. Falconer, David J. B. Lloyd, and
Naratip Santitissadeekorn, *Combining Dynamic Mode Decomposition with Ensemble Kalman Filtering for
Tracking and Forecasting* (`arXiv:2301.05504v1`,
`dave_template.tex`, lines 220–266).

## Main declarations

- **Converse exact-DMD eigenvalue equivalence**:
  `Papers.arxiv_2301_05504.exact_dmd_eigenpair_converse`,
  `Papers.arxiv_2301_05504.exact_dmd_nonzero_eigenvalue_iff`,
  `Papers.arxiv_2301_05504.exact_dmd_eigenpair_converse_of_conj`,
  `Papers.arxiv_2301_05504.exact_dmd_nonzero_eigenvalue_conj_iff`.
- **Hankel-DMD**:
  `Papers.arxiv_2301_05504.hankelEmbed`,
  `Papers.arxiv_2301_05504.hankelHeadProj`,
  `Papers.arxiv_2301_05504.hankelHeadProjMatrix`,
  `Papers.arxiv_2301_05504.hankelHeadProjMatrix_mulVec`,
  `Papers.arxiv_2301_05504.hankelDataMatrix`,
  `Papers.arxiv_2301_05504.hankelShiftMatrix`,
  `Papers.arxiv_2301_05504.hankelDataMatrix_eq_dmdDataMatrix`,
  `Papers.arxiv_2301_05504.hankelShiftMatrix_eq_dmdShiftMatrix`,
  `Papers.arxiv_2301_05504.hankelShiftMatrix_block_succ_eq_hankelDataMatrix`,
  `Papers.arxiv_2301_05504.hankelBlockDiagOp`,
  `Papers.arxiv_2301_05504.hankelBlockDiagOp_mulVec_hankelEmbed`,
  `Papers.arxiv_2301_05504.hankelShiftMatrix_eq_hankelBlockDiagOp_mul_hankelDataMatrix`,
  `Papers.arxiv_2301_05504.hankelHeadProj_pow_hankelBlockDiagOp_mulVec`.

## Source correspondence

- `dave_template.tex`:
  - Subsection 2.1 (line 220): `Papers.arxiv_2301_05504.exact_dmd_eigenpair_converse`,
    `Papers.arxiv_2301_05504.exact_dmd_nonzero_eigenvalue_iff`,
    `Papers.arxiv_2301_05504.exact_dmd_eigenpair_converse_of_conj`,
    `Papers.arxiv_2301_05504.exact_dmd_nonzero_eigenvalue_conj_iff`.
  - Subsection 2.1.1 (`\label{eqn:h(x)=xkxk-1xk-d-1}`, lines 242–266):
    `Papers.arxiv_2301_05504.hankelEmbed`, `Papers.arxiv_2301_05504.hankelHeadProj`,
    `Papers.arxiv_2301_05504.hankelHeadProjMatrix`,
    `Papers.arxiv_2301_05504.hankelDataMatrix`, `Papers.arxiv_2301_05504.hankelShiftMatrix`,
    `Papers.arxiv_2301_05504.hankelDataMatrix_eq_dmdDataMatrix`,
    `Papers.arxiv_2301_05504.hankelShiftMatrix_eq_dmdShiftMatrix`,
    `Papers.arxiv_2301_05504.hankelShiftMatrix_block_succ_eq_hankelDataMatrix`,
    `Papers.arxiv_2301_05504.hankelBlockDiagOp`,
    `Papers.arxiv_2301_05504.hankelBlockDiagOp_mulVec_hankelEmbed`,
    `Papers.arxiv_2301_05504.hankelShiftMatrix_eq_hankelBlockDiagOp_mul_hankelDataMatrix`,
    `Papers.arxiv_2301_05504.hankelHeadProj_pow_hankelBlockDiagOp_mulVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_05504

open scoped Matrix Kronecker

/-! ### 1. Converse exact-DMD eigenvalue equivalence -/

section ConverseExactDMD

/-- **Converse exact-DMD eigenpair theorem**: if `φ ≠ 0` is an eigenvector of
`dmdTruncOpComplex X' U_r σ V_r` with nonzero eigenvalue `lam`, then `w = U_rᴴ *ᵥ φ` satisfies
`w ≠ 0`, `dmdReducedOpComplex X' U_r σ V_r *ᵥ w = lam • w`, and
`dmdExactMode X' V_r σ w = lam • φ`. -/
theorem exact_dmd_eigenpair_converse {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ)
    {φ : Fin n → ℂ} {lam : ℂ}
    (hφ : dmdTruncOpComplex X' U_r σ V_r *ᵥ φ = lam • φ)
    (hlam : lam ≠ 0) (hφ0 : φ ≠ 0) :
    let w := U_rᴴ *ᵥ φ
    w ≠ 0 ∧ dmdReducedOpComplex X' U_r σ V_r *ᵥ w = lam • w ∧
      dmdExactMode X' V_r σ w = lam • φ := by
  intro w
  have hmode : dmdExactMode X' V_r σ w = lam • φ := by
    rw [dmdExactMode_def, show w = U_rᴴ *ᵥ φ from rfl, Matrix.mulVec_mulVec,
      ← dmdTruncOpComplex_def, hφ]
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have hzero : lam • φ = 0 := by rw [← hmode, h0, dmdExactMode_def, Matrix.mulVec_zero]
    exact smul_ne_zero hlam hφ0 hzero
  have hw : dmdReducedOpComplex X' U_r σ V_r *ᵥ w = lam • w := by
    have hred : dmdReducedOpComplex X' U_r σ V_r =
        U_rᴴ * (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) := by
      rw [dmdReducedOpComplex_def]
      simp only [Matrix.mul_assoc]
    rw [hred, ← Matrix.mulVec_mulVec, ← dmdExactMode_def, hmode, Matrix.mulVec_smul]
  exact ⟨hw0, hw, hmode⟩

/-- **Exact-DMD nonzero eigenvalue equivalence**: for `lam ≠ 0`, `lam` is an eigenvalue of
`dmdTruncOpComplex X' U_r σ V_r` if and only if `lam` is an eigenvalue of
`dmdReducedOpComplex X' U_r σ V_r`. -/
theorem exact_dmd_nonzero_eigenvalue_iff {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ)
    {lam : ℂ} (hlam : lam ≠ 0) :
    (∃ φ : Fin n → ℂ, φ ≠ 0 ∧ dmdTruncOpComplex X' U_r σ V_r *ᵥ φ = lam • φ) ↔
      (∃ w : Fin r → ℂ, w ≠ 0 ∧ dmdReducedOpComplex X' U_r σ V_r *ᵥ w = lam • w) := by
  constructor
  · rintro ⟨φ, hφ0, hφ⟩
    obtain ⟨hw0, hw, _⟩ := exact_dmd_eigenpair_converse X' U_r σ V_r hφ hlam hφ0
    exact ⟨U_rᴴ *ᵥ φ, hw0, hw⟩
  · rintro ⟨w, hw0, hw⟩
    obtain ⟨_, hφ0, hφ⟩ := exact_dmd_eigenpair X' U_r σ V_r hw hlam hw0
    exact ⟨dmdExactMode X' V_r σ w, hφ0, hφ⟩

/-- **Converse exact-DMD eigenpair theorem (orthogonal-conjugation form)**: assuming
`U_rᴴ * U_r = 1`, any eigenpair `(lam, φ)` of `dmdTruncOpComplex X' U_r σ V_r` with `lam ≠ 0`
projects via `w = U_rᴴ *ᵥ φ` to an eigenpair of
`U_rᴴ * dmdTruncOpComplex X' U_r σ V_r * U_r` satisfying `dmdExactMode X' V_r σ w = lam • φ`. -/
theorem exact_dmd_eigenpair_converse_of_conj {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    {U_r : Matrix (Fin n) (Fin r) ℂ} (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ)
    {φ : Fin n → ℂ} {lam : ℂ} (hU : U_rᴴ * U_r = 1)
    (hφ : dmdTruncOpComplex X' U_r σ V_r *ᵥ φ = lam • φ)
    (hlam : lam ≠ 0) (hφ0 : φ ≠ 0) :
    let w := U_rᴴ *ᵥ φ
    w ≠ 0 ∧ (U_rᴴ * dmdTruncOpComplex X' U_r σ V_r * U_r) *ᵥ w = lam • w ∧
      dmdExactMode X' V_r σ w = lam • φ := by
  rw [← dmdReducedOpComplex_eq_conj X' σ V_r hU]
  exact exact_dmd_eigenpair_converse X' U_r σ V_r hφ hlam hφ0

/-- **Exact-DMD nonzero eigenvalue equivalence (orthogonal-conjugation form)**: assuming
`U_rᴴ * U_r = 1` and `lam ≠ 0`, `lam` is an eigenvalue of `dmdTruncOpComplex X' U_r σ V_r`
if and only if `lam` is an eigenvalue of `U_rᴴ * dmdTruncOpComplex X' U_r σ V_r * U_r`. -/
theorem exact_dmd_nonzero_eigenvalue_conj_iff {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    {U_r : Matrix (Fin n) (Fin r) ℂ} (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ)
    {lam : ℂ} (hU : U_rᴴ * U_r = 1) (hlam : lam ≠ 0) :
    (∃ φ : Fin n → ℂ, φ ≠ 0 ∧ dmdTruncOpComplex X' U_r σ V_r *ᵥ φ = lam • φ) ↔
      (∃ w : Fin r → ℂ, w ≠ 0 ∧
        (U_rᴴ * dmdTruncOpComplex X' U_r σ V_r * U_r) *ᵥ w = lam • w) := by
  rw [← dmdReducedOpComplex_eq_conj X' σ V_r hU]
  exact exact_dmd_nonzero_eigenvalue_iff X' U_r σ V_r hlam

end ConverseExactDMD

/-! ### 2. Hankel-DMD time-delay embeddings and lifted dynamics -/

section HankelDMD

/-- Delay-embedded Hankel state vector `h(x_k) ∈ R^{d * n}` packing blocks
`x k, x (k - 1), ..., x (k - (d - 1))` via `finProdFinEquiv : Fin d × Fin n ≃ Fin (d * n)`. -/
def hankelEmbed {d n : ℕ} {R : Type*} (x : ℕ → Fin n → R) (k : ℕ) : Fin (d * n) → R :=
  fun idx ↦ x (k - (finProdFinEquiv.symm idx).1.1) (finProdFinEquiv.symm idx).2

/-- Definitional expansion of `Papers.arxiv_2301_05504.hankelEmbed`. -/
theorem hankelEmbed_def {d n : ℕ} {R : Type*} (x : ℕ → Fin n → R) (k : ℕ) :
    hankelEmbed (d := d) x k =
      fun idx ↦ x (k - (finProdFinEquiv.symm idx).1.1) (finProdFinEquiv.symm idx).2 := rfl

/-- Evaluation of `Papers.arxiv_2301_05504.hankelEmbed` on a `(block, coordinate)` index via
`finProdFinEquiv`. -/
@[simp, grind =]
theorem hankelEmbed_apply {d n : ℕ} {R : Type*} (x : ℕ → Fin n → R) (k : ℕ)
    (b : Fin d) (i : Fin n) :
    hankelEmbed x k (finProdFinEquiv (b, i)) = x (k - b.1) i := by simp [hankelEmbed_def]

/-- Head projection extracting the leading `n`-dimensional state block `b = 0` from a
delay-embedded vector `z : Fin (d * n) → R` when `0 < d`. -/
def hankelHeadProj {d n : ℕ} {R : Type*} (hd : 0 < d) (z : Fin (d * n) → R) : Fin n → R :=
  fun i ↦ z (finProdFinEquiv (⟨0, hd⟩, i))

/-- Definitional expansion of `Papers.arxiv_2301_05504.hankelHeadProj`. -/
theorem hankelHeadProj_def {d n : ℕ} {R : Type*} (hd : 0 < d) (z : Fin (d * n) → R) :
    hankelHeadProj hd z = fun i ↦ z (finProdFinEquiv (⟨0, hd⟩, i)) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2301_05504.hankelHeadProj`. -/
@[simp, grind =]
theorem hankelHeadProj_apply {d n : ℕ} {R : Type*} (hd : 0 < d) (z : Fin (d * n) → R)
    (i : Fin n) : hankelHeadProj hd z i = z (finProdFinEquiv (⟨0, hd⟩, i)) := rfl

/-- Extracting the head block from `hankelEmbed x k` recovers `x k`. -/
@[simp, grind =]
theorem hankelHeadProj_hankelEmbed {d n : ℕ} {R : Type*} (hd : 0 < d) (x : ℕ → Fin n → R)
    (k : ℕ) : hankelHeadProj hd (hankelEmbed x k) = x k := by
  ext i; simp [hankelHeadProj_apply]

/-- Matrix representation of `Papers.arxiv_2301_05504.hankelHeadProj`, restricting a
delay-embedded vector to its first `n` coordinates (`b = 0`). -/
def hankelHeadProjMatrix {d n : ℕ} {R : Type*} [Zero R] [One R] (hd : 0 < d) :
    Matrix (Fin n) (Fin (d * n)) R :=
  Matrix.of fun i idx ↦ if idx = finProdFinEquiv (⟨0, hd⟩, i) then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2301_05504.hankelHeadProjMatrix`. -/
theorem hankelHeadProjMatrix_def {d n : ℕ} {R : Type*} [Zero R] [One R] (hd : 0 < d) :
    hankelHeadProjMatrix (n := n) (R := R) hd =
      Matrix.of fun i idx ↦ if idx = finProdFinEquiv (⟨0, hd⟩, i) then (1 : R) else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2301_05504.hankelHeadProjMatrix`. -/
@[simp, grind =]
theorem hankelHeadProjMatrix_apply {d n : ℕ} {R : Type*} [Zero R] [One R] (hd : 0 < d)
    (i : Fin n) (idx : Fin (d * n)) :
    hankelHeadProjMatrix (R := R) hd i idx =
      if idx = finProdFinEquiv (⟨0, hd⟩, i) then (1 : R) else 0 := rfl

/-- Block `0` coordinates under `finProdFinEquiv` coincide with the first `n` row indices. -/
theorem hankelHeadProj_eq_castLE {d n : ℕ} {R : Type*} (hd : 0 < d) (z : Fin (d * n) → R)
    (i : Fin n) : hankelHeadProj hd z i = z (Fin.castLE (Nat.le_mul_of_pos_left n hd) i) := by
  rw [hankelHeadProj_apply]; congr 1

/-- Action of `hankelHeadProjMatrix hd` agrees with `hankelHeadProj hd`. -/
@[simp, grind =]
theorem hankelHeadProjMatrix_mulVec {d n : ℕ} {R : Type*} [Semiring R] (hd : 0 < d)
    (z : Fin (d * n) → R) : hankelHeadProjMatrix (R := R) hd *ᵥ z = hankelHeadProj hd z := by
  ext i
  rw [Matrix.mulVec, dotProduct, hankelHeadProj_apply]
  simp only [hankelHeadProjMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Hankel delay-embedded snapshot data matrix `H_X : Matrix (Fin (d * n)) (Fin (m - d)) R`,
whose `j`-th column is `hankelEmbed x (d - 1 + j)` (top block `x (d - 1 + j)` down to `x j`). -/
def hankelDataMatrix {d n : ℕ} (m : ℕ) {R : Type*} (_hd : 1 ≤ d) (x : ℕ → Fin n → R) :
    Matrix (Fin (d * n)) (Fin (m - d)) R :=
  Matrix.of fun idx j ↦ hankelEmbed x (d - 1 + j.1) idx

/-- Definitional expansion of `Papers.arxiv_2301_05504.hankelDataMatrix`. -/
theorem hankelDataMatrix_def {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d) (x : ℕ → Fin n → R) :
    hankelDataMatrix m hd x = Matrix.of fun idx j ↦ hankelEmbed x (d - 1 + j.1) idx := rfl

/-- Entrywise evaluation of `Papers.arxiv_2301_05504.hankelDataMatrix`. -/
@[simp, grind =]
theorem hankelDataMatrix_apply {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d) (x : ℕ → Fin n → R)
    (idx : Fin (d * n)) (j : Fin (m - d)) :
    hankelDataMatrix m hd x idx j = hankelEmbed x (d - 1 + j.1) idx := rfl

/-- Block-coordinate evaluation of `Papers.arxiv_2301_05504.hankelDataMatrix`. -/
theorem hankelDataMatrix_apply_finProdFinEquiv {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d)
    (x : ℕ → Fin n → R) (b : Fin d) (i : Fin n) (j : Fin (m - d)) :
    hankelDataMatrix m hd x (finProdFinEquiv (b, i)) j = x (d - 1 + j.1 - b.1) i := by
  rw [hankelDataMatrix_apply, hankelEmbed_apply]

/-- Hankel delay-embedded shifted snapshot matrix `H_{X'} : Matrix (Fin (d * n)) (Fin (m - d)) R`,
whose `j`-th column is `hankelEmbed x (d + j)` (top block `x (d + j)` down to `x (j + 1)`). -/
def hankelShiftMatrix {d n : ℕ} (m : ℕ) {R : Type*} (_hd : 1 ≤ d) (x : ℕ → Fin n → R) :
    Matrix (Fin (d * n)) (Fin (m - d)) R :=
  Matrix.of fun idx j ↦ hankelEmbed x (d + j.1) idx

/-- Definitional expansion of `Papers.arxiv_2301_05504.hankelShiftMatrix`. -/
theorem hankelShiftMatrix_def {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d) (x : ℕ → Fin n → R) :
    hankelShiftMatrix m hd x = Matrix.of fun idx j ↦ hankelEmbed x (d + j.1) idx := rfl

/-- Entrywise evaluation of `Papers.arxiv_2301_05504.hankelShiftMatrix`. -/
@[simp, grind =]
theorem hankelShiftMatrix_apply {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d) (x : ℕ → Fin n → R)
    (idx : Fin (d * n)) (j : Fin (m - d)) :
    hankelShiftMatrix m hd x idx j = hankelEmbed x (d + j.1) idx := rfl

/-- Block-coordinate evaluation of `Papers.arxiv_2301_05504.hankelShiftMatrix`. -/
theorem hankelShiftMatrix_apply_finProdFinEquiv {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d)
    (x : ℕ → Fin n → R) (b : Fin d) (i : Fin n) (j : Fin (m - d)) :
    hankelShiftMatrix m hd x (finProdFinEquiv (b, i)) j = x (d + j.1 - b.1) i := by
  rw [hankelShiftMatrix_apply, hankelEmbed_apply]

/-- **Bridge identity for Hankel data matrix**: for `1 ≤ d`, `hankelDataMatrix m hd x` coincides
(up to column index `Fin.cast`) with `dmdDataMatrix` applied to the delay-embedded sequence
`t ↦ hankelEmbed x (d - 1 + t)`. -/
theorem hankelDataMatrix_eq_dmdDataMatrix {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d)
    (x : ℕ → Fin n → R) (idx : Fin (d * n)) (j : Fin (m - d)) :
    hankelDataMatrix m hd x idx j =
      dmdDataMatrix (fun t : Fin (m - (d - 1)) ↦ hankelEmbed x (d - 1 + t.1)) idx
        (Fin.cast (by omega) j) := by
  rw [hankelDataMatrix_apply, dmdDataMatrix_apply]
  rfl

/-- **Bridge identity for Hankel shifted matrix**: for `1 ≤ d`, `hankelShiftMatrix m hd x`
coincides (up to column index `Fin.cast`) with `dmdShiftMatrix` applied to the delay-embedded
sequence `t ↦ hankelEmbed x (d - 1 + t)`. -/
theorem hankelShiftMatrix_eq_dmdShiftMatrix {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d)
    (x : ℕ → Fin n → R) (idx : Fin (d * n)) (j : Fin (m - d)) :
    hankelShiftMatrix m hd x idx j =
      dmdShiftMatrix (fun t : Fin (m - (d - 1)) ↦ hankelEmbed x (d - 1 + t.1)) idx
        (Fin.cast (by omega) j) := by
  rw [hankelShiftMatrix_apply, dmdShiftMatrix_apply]
  simp only [Fin.val_cast]
  congr 1
  omega

/-- Reindexed matrix form of `hankelDataMatrix_eq_dmdDataMatrix` for `1 ≤ d`. -/
theorem hankelDataMatrix_eq_reindex_dmdDataMatrix {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d)
    (x : ℕ → Fin n → R) :
    hankelDataMatrix m hd x =
      Matrix.reindex (Equiv.refl (Fin (d * n)))
        (finCongr (show (m - (d - 1)) - 1 = m - d by omega))
        (dmdDataMatrix (fun t : Fin (m - (d - 1)) ↦ hankelEmbed x (d - 1 + t.1))) := by
  ext idx j
  rw [hankelDataMatrix_eq_dmdDataMatrix m hd x idx j, Matrix.reindex_apply, Equiv.refl_symm,
    Equiv.coe_refl]
  rfl

/-- Reindexed matrix form of `hankelShiftMatrix_eq_dmdShiftMatrix` for `1 ≤ d`. -/
theorem hankelShiftMatrix_eq_reindex_dmdShiftMatrix {d n : ℕ} (m : ℕ) {R : Type*} (hd : 1 ≤ d)
    (x : ℕ → Fin n → R) :
    hankelShiftMatrix m hd x =
      Matrix.reindex (Equiv.refl (Fin (d * n)))
        (finCongr (show (m - (d - 1)) - 1 = m - d by omega))
        (dmdShiftMatrix (fun t : Fin (m - (d - 1)) ↦ hankelEmbed x (d - 1 + t.1))) := by
  ext idx j
  rw [hankelShiftMatrix_eq_dmdShiftMatrix m hd x idx j, Matrix.reindex_apply, Equiv.refl_symm,
    Equiv.coe_refl]
  rfl

/-- **Hankel block-shift identity**: for `b + 1 < d`, row block `b + 1` of
`hankelShiftMatrix m hd x` equals row block `b` of `hankelDataMatrix m hd x`. -/
theorem hankelShiftMatrix_block_succ_eq_hankelDataMatrix {d n : ℕ} (m : ℕ) {R : Type*}
    (hd : 1 ≤ d) (x : ℕ → Fin n → R) {b : ℕ} (hb : b + 1 < d) (i : Fin n)
    (j : Fin (m - d)) :
    hankelShiftMatrix m hd x (finProdFinEquiv (⟨b + 1, hb⟩, i)) j =
      hankelDataMatrix m hd x (finProdFinEquiv (⟨b, Nat.lt_of_succ_lt hb⟩, i)) j := by
  rw [hankelShiftMatrix_apply_finProdFinEquiv, hankelDataMatrix_apply_finProdFinEquiv]
  dsimp only
  congr 1
  omega

/-- Block-diagonal Kronecker lift `1_d ⊗ₖ A` on `Fin (d * n)` reindexed via
`finProdFinEquiv`. -/
def hankelBlockDiagOp (d : ℕ) {n : ℕ} {R : Type*} [Mul R] [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (d * n)) (Fin (d * n)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin d) (Fin d) R) ⊗ₖ A)

/-- Definitional expansion of `Papers.arxiv_2301_05504.hankelBlockDiagOp`. -/
theorem hankelBlockDiagOp_def (d : ℕ) {n : ℕ} {R : Type*} [Mul R] [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) :
    hankelBlockDiagOp d A =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin d) (Fin d) R) ⊗ₖ A) := rfl

/-- Block-coordinate evaluation of `Papers.arxiv_2301_05504.hankelBlockDiagOp`. -/
@[simp, grind =]
theorem hankelBlockDiagOp_apply (d : ℕ) {n : ℕ} {R : Type*} [MulZeroOneClass R]
    (A : Matrix (Fin n) (Fin n) R) (b₁ b₂ : Fin d) (i₁ i₂ : Fin n) :
    hankelBlockDiagOp d A (finProdFinEquiv (b₁, i₁)) (finProdFinEquiv (b₂, i₂)) =
      if b₁ = b₂ then A i₁ i₂ else 0 := by
  rw [hankelBlockDiagOp_def, Matrix.reindex_apply]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- Block-wise matrix-vector action of `Papers.arxiv_2301_05504.hankelBlockDiagOp`. -/
theorem hankelBlockDiagOp_mulVec_apply {d n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (z : Fin (d * n) → R) (b : Fin d) (i : Fin n) :
    (hankelBlockDiagOp d A *ᵥ z) (finProdFinEquiv (b, i)) =
      (A *ᵥ fun j ↦ z (finProdFinEquiv (b, j))) i := by
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [hankelBlockDiagOp_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

/-- Multiplicativity of `Papers.arxiv_2301_05504.hankelBlockDiagOp` over any semiring `R`. -/
theorem hankelBlockDiagOp_mul (d : ℕ) {n : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) :
    hankelBlockDiagOp d A * hankelBlockDiagOp d B = hankelBlockDiagOp d (A * B) := by
  ext idx₁ idx₂
  rcases finProdFinEquiv.surjective idx₁ with ⟨⟨b₁, i₁⟩, rfl⟩
  rcases finProdFinEquiv.surjective idx₂ with ⟨⟨b₂, i₂⟩, rfl⟩
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [hankelBlockDiagOp_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hb : b₁ = b₂
  · subst hb
    simp [Matrix.mul_apply]
  · simp [hb]

/-- Identity preservation for `Papers.arxiv_2301_05504.hankelBlockDiagOp`. -/
@[simp, grind =]
theorem hankelBlockDiagOp_one (d n : ℕ) {R : Type*} [Semiring R] :
    hankelBlockDiagOp d (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext idx₁ idx₂
  rcases finProdFinEquiv.surjective idx₁ with ⟨⟨b₁, i₁⟩, rfl⟩
  rcases finProdFinEquiv.surjective idx₂ with ⟨⟨b₂, i₂⟩, rfl⟩
  simp only [hankelBlockDiagOp_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
    Prod.ext_iff]
  by_cases hb : b₁ = b₂ <;> by_cases hi : i₁ = i₂ <;> simp [hb, hi]

/-- Power compatibility for `Papers.arxiv_2301_05504.hankelBlockDiagOp`:
`(hankelBlockDiagOp d A) ^ p` equals `hankelBlockDiagOp d (A ^ p)`. -/
@[simp, grind =]
theorem hankelBlockDiagOp_pow (d : ℕ) {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (p : ℕ) :
    (hankelBlockDiagOp d A) ^ p = hankelBlockDiagOp d (A ^ p) := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ih, hankelBlockDiagOp_mul, ← pow_succ]

/-- **Hankel linear step evolution**: if `d - 1 ≤ k` and `x (t + 1) = A *ᵥ x t` for all
`k - (d - 1) ≤ t ≤ k`, then `hankelEmbed x (k + 1) = hankelBlockDiagOp d A *ᵥ hankelEmbed x k`. -/
theorem hankelBlockDiagOp_mulVec_hankelEmbed {d n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : ℕ → Fin n → R) {k : ℕ} (hk : d - 1 ≤ k)
    (hx : ∀ t, k - (d - 1) ≤ t → t ≤ k → x (t + 1) = A *ᵥ x t) :
    hankelEmbed x (k + 1) = hankelBlockDiagOp d A *ᵥ hankelEmbed x k := by
  ext idx
  rcases finProdFinEquiv.surjective idx with ⟨⟨b, i⟩, rfl⟩
  rw [hankelEmbed_apply, hankelBlockDiagOp_mulVec_apply]
  have hb_le : b.1 ≤ k := by have := b.isLt; omega
  have hstep : k + 1 - b.1 = (k - b.1) + 1 := by omega
  have ht1 : k - (d - 1) ≤ k - b.1 := by have := b.isLt; omega
  have ht2 : k - b.1 ≤ k := Nat.sub_le k b.1
  rw [hstep, hx (k - b.1) ht1 ht2]
  congr 1
  ext j
  rw [hankelEmbed_apply]

/-- **Hankel matrix factorization on linear trajectories**: for `x = dmdStateIter A x₀`,
`hankelShiftMatrix m hd x = hankelBlockDiagOp d A * hankelDataMatrix m hd x`. -/
theorem hankelShiftMatrix_eq_hankelBlockDiagOp_mul_hankelDataMatrix {d n : ℕ} (m : ℕ)
    {R : Type*} [Semiring R] (hd : 1 ≤ d) (A : Matrix (Fin n) (Fin n) R) (x₀ : Fin n → R) :
    hankelShiftMatrix m hd (dmdStateIter A x₀) =
      hankelBlockDiagOp d A * hankelDataMatrix m hd (dmdStateIter A x₀) := by
  ext idx j
  rcases finProdFinEquiv.surjective idx with ⟨⟨b, i⟩, rfl⟩
  rw [hankelShiftMatrix_apply, Matrix.mul_apply]
  have hk : d - 1 ≤ d - 1 + j.1 := Nat.le_add_right _ _
  have hcol : hankelEmbed (dmdStateIter A x₀) (d + j.1) =
      hankelBlockDiagOp d A *ᵥ hankelEmbed (dmdStateIter A x₀) (d - 1 + j.1) := by
    have hstep : d + j.1 = (d - 1 + j.1) + 1 := by omega
    rw [hstep]
    exact hankelBlockDiagOp_mulVec_hankelEmbed A (dmdStateIter A x₀) hk
      (fun t _ _ ↦ dmdStateIter_succ A x₀ t)
  have hentry := congrFun hcol (finProdFinEquiv (b, i))
  simpa only [Matrix.mulVec, dotProduct, hankelDataMatrix_apply] using hentry

/-- Head projection intertwines `hankelBlockDiagOp d A` with `A`. -/
theorem hankelHeadProj_hankelBlockDiagOp_mulVec {d n : ℕ} {R : Type*} [Semiring R]
    (hd : 0 < d) (A : Matrix (Fin n) (Fin n) R) (z : Fin (d * n) → R) :
    hankelHeadProj hd (hankelBlockDiagOp d A *ᵥ z) = A *ᵥ hankelHeadProj hd z := by
  ext i
  rw [hankelHeadProj_apply, hankelBlockDiagOp_mulVec_apply]
  rfl

/-- **Hankel multi-step forecast head projection**: projecting `(hankelBlockDiagOp d A) ^ p`
applied to `hankelEmbed x k` onto the first `n` rows recovers `A ^ p *ᵥ x k`. -/
theorem hankelHeadProj_pow_hankelBlockDiagOp_mulVec {d n : ℕ} {R : Type*} [Semiring R]
    (hd : 0 < d) (A : Matrix (Fin n) (Fin n) R) (x : ℕ → Fin n → R) (k p : ℕ) :
    hankelHeadProj hd ((hankelBlockDiagOp d A) ^ p *ᵥ hankelEmbed x k) = (A ^ p) *ᵥ x k := by
  rw [hankelBlockDiagOp_pow, hankelHeadProj_hankelBlockDiagOp_mulVec, hankelHeadProj_hankelEmbed]

end HankelDMD

end Papers.arxiv_2301_05504
