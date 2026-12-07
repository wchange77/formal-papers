module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurbek Tastan, Stefanos Laskaridis, Martin
   Takac, Karthik Nandakumar, Samuel Horvath, "LoFT: Low-Rank Adaptation That Behaves Like Full
   Fine-Tuning", arXiv:2505.21289 (v1), https://arxiv.org/abs/2505.21289. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2505_21289.KhatriRao
public import Papers.arxiv_2505_21289.ProjectionAndGradient

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# LoFT-AdamW Moment Calibration and Full-Rank Fine-Tuning Recovery (Sections 2.2–2.4, Algorithm 1)

Formalizes Sections 2.2, 2.3, 2.4, and Algorithm 1 of *"LoFT: Low-Rank Adaptation That Behaves
Like Full Fine-Tuning"* (`arXiv:2505.21289v1`, `iclr2026_conference.tex:218-309, 736-771`) under
standard Lean axioms:

1. **Calibration matrices and sequential orthogonal projections**: defines `calibMat Vprev Vcurr`
   via the Moore–Penrose pseudoinverse, proves `calibMat Vprev Vcurr * Vcurrᵀ = Vprevᵀ * projCol
   Vcurr` and its full-column-rank inverse form, defines `seqProj V i k`, and proves unit collapse
   under full row rank and idempotent collapse for constant factors.
2. **First-moment calibration (Section 2.2)**: defines `loftFirstMomStep`, 0-indexed
   `loftFirstMomZero`, and 1-indexed `loftFirstMom`, proves exact sequential projection
   reconstruction, and proves global Frobenius subspace optimality (with uniqueness under full
   column rank) via reduction to `scaledGradU`.
3. **Second-moment alignment (Section 2.3)**: defines `loftSecondMomStep`, `loftSecondMomZero`,
   and `loftSecondMom` via `faceSplit` and Kronecker calibration `C ⊗ₖ C`, proves exact Hadamard
   reconstruction against `Vᵀ.khatriRao Vᵀ` using the Slyusar mixed-product identities from
   `KhatriRao.lean`, and proves entrywise nonnegativity for `β₂ ∈ [0, 1]`.
4. **Weight decay, gradient clipping, and full-rank AdamW recovery (Section 2.4 & Algorithm 1)**:
   proves decoupled weight-decay linearity and Frobenius gradient-clipping contraction, models
   full-finetuning AdamW (`FullAdamWState`) and alternating LoFT-AdamW (`LoFTAdamWState`) on
   `Optimization.AdamParams`, proves exact rollout equivalence for any entrywise step direction
   (specializing to both Algorithm 1 / `eq:u_v_update` `√(v̂ + ε)` and `eq:adam_ideal_lora`
   `√v̂ + ε`) unconditionally against adapter-delta weight decay (`fullAdamWDeltaRolloutWith`) and
   against standard full-weight AdamW (`fullAdamWRolloutWith`) whenever `W₀ = 0 ∨ λ = 0` and the
   LoRA factors maintain full row rank, and exhibits a concrete `Fin 2 × Fin 2` full-rank witness
   across both alternating branches.

## Main declarations

- `Papers.«arxiv-2505.21289».calibMat`, `Papers.«arxiv-2505.21289».calibMat_mul_transpose`,
  `Papers.«arxiv-2505.21289».seqProj`,
  `Papers.«arxiv-2505.21289».seqProj_eq_one_of_vecMul_injective`,
  `Papers.«arxiv-2505.21289».seqProj_const`.
- `Papers.«arxiv-2505.21289».loftFirstMomStep`, `Papers.«arxiv-2505.21289».loftFirstMomZero`,
  `Papers.«arxiv-2505.21289».loftFirstMom`,
  `Papers.«arxiv-2505.21289».loftFirstMomZero_mul_transpose`,
  `Papers.«arxiv-2505.21289».loftFirstMom_mul_transpose`,
  `Papers.«arxiv-2505.21289».loftFirstMomStep_minimizes_frobenius`.
- `Papers.«arxiv-2505.21289».loftSecondMomStep`, `Papers.«arxiv-2505.21289».loftSecondMomZero`,
  `Papers.«arxiv-2505.21289».loftSecondMom`,
  `Papers.«arxiv-2505.21289».loftSecondMomZero_mul_khatriRao_transpose`,
  `Papers.«arxiv-2505.21289».loftSecondMom_mul_khatriRao_transpose`,
  `Papers.«arxiv-2505.21289».loftSecondMom_mul_khatriRao_transpose_nonneg`.
- `Papers.«arxiv-2505.21289».weightDecay_lora_step_U`,
  `Papers.«arxiv-2505.21289».weightDecay_lora_step_V`,
  `Papers.«arxiv-2505.21289».gradient_clipping_norm_le`,
  `Papers.«arxiv-2505.21289».FullAdamWState`, `Papers.«arxiv-2505.21289».LoFTAdamWState`,
  `Papers.«arxiv-2505.21289».fullAdamWRollout`,
  `Papers.«arxiv-2505.21289».fullAdamWDeltaRolloutWith`,
  `Papers.«arxiv-2505.21289».loftAdamWRollout`,
  `Papers.«arxiv-2505.21289».loftAdamWRolloutWith_recovers_fullAdamWDeltaRolloutWith`,
  `Papers.«arxiv-2505.21289».loftAdamWRolloutWith_recovers_fullAdamWRolloutWith`,
  `Papers.«arxiv-2505.21289».loftAdamWRollout_recovers_fullAdamWRollout`,
  `Papers.«arxiv-2505.21289».loftAdamW_fullRank_fin_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21289

open scoped Matrix Kronecker

/-! ### 1. Calibration matrix and sequential orthogonal projections -/

section CalibrationAndSequentialProjection

/-- Transition calibration matrix `C_k^V = (Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr).pinv` mapping
moment coordinates from the previous factor subspace `Vprev` to the current subspace `Vcurr`. -/
noncomputable def calibMat {n r : Type*} [Fintype n] [Fintype r]
    (Vprev Vcurr : Matrix n r ℝ) : Matrix r r ℝ :=
  (Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr).pinv

/-- Definitional expansion of `calibMat`. -/
theorem calibMat_def {n r : Type*} [Fintype n] [Fintype r] (Vprev Vcurr : Matrix n r ℝ) :
    calibMat Vprev Vcurr = (Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr).pinv := rfl

/-- When `Vcurr` has full column rank (`Function.Injective Vcurr.mulVec`), `calibMat` equals
`(Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr)⁻¹`. -/
theorem calibMat_eq_inv_of_mulVec_injective {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Vprev : Matrix n r ℝ) {Vcurr : Matrix n r ℝ} (hV : Function.Injective Vcurr.mulVec) :
    calibMat Vprev Vcurr = (Vprevᵀ * Vcurr) * (Vcurrᵀ * Vcurr)⁻¹ := by
  rw [calibMat_def, Matrix.IsUnit.pinv_eq_inv (isUnit_transpose_mul_self_of_mulVec_injective hV)]

/-- Fundamental subspace calibration identity: `calibMat Vprev Vcurr * Vcurrᵀ = Vprevᵀ * projCol
Vcurr`. -/
theorem calibMat_mul_transpose {n r : Type*} [Fintype n] [Fintype r]
    (Vprev Vcurr : Matrix n r ℝ) :
    calibMat Vprev Vcurr * Vcurrᵀ = Vprevᵀ * projCol Vcurr := by
  rw [calibMat_def, projCol_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Sequential orthogonal projection product `∏_{j=i}^k P_{V_j}` (recursively defined in `k`,
evaluating to `1` when `k < i`). -/
noncomputable def seqProj {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V : ℕ → Matrix n r ℝ) (i : ℕ) : ℕ → Matrix n n ℝ
  | 0 => if i = 0 then projCol (V 0) else 1
  | k + 1 =>
    if k + 1 < i then 1
    else if k + 1 = i then projCol (V (k + 1))
    else seqProj V i k * projCol (V (k + 1))

/-- Definitional recurrence for `seqProj`. -/
theorem seqProj_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V : ℕ → Matrix n r ℝ) (i k : ℕ) :
    seqProj V i k = match k with
      | 0 => if i = 0 then projCol (V 0) else 1
      | k + 1 =>
        if k + 1 < i then 1
        else if k + 1 = i then projCol (V (k + 1))
        else seqProj V i k * projCol (V (k + 1)) := by
  cases k <;> rfl

/-- Single-factor specialization `seqProj V k k = projCol (V k)`. -/
theorem seqProj_self {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V : ℕ → Matrix n r ℝ) (k : ℕ) :
    seqProj V k k = projCol (V k) := by
  cases k with
  | zero => simp [seqProj_def]
  | succ k => simp [seqProj_def]

/-- Inductive right-multiplication step `seqProj V i (k + 1) = seqProj V i k * projCol (V (k + 1))`
for `i ≤ k`. -/
theorem seqProj_succ {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V : ℕ → Matrix n r ℝ) {i k : ℕ} (hi : i ≤ k) :
    seqProj V i (k + 1) = seqProj V i k * projCol (V (k + 1)) := by
  have h1 : ¬ k + 1 < i := by omega
  have h2 : k + 1 ≠ i := by omega
  change (if k + 1 < i then 1 else if k + 1 = i then projCol (V (k + 1))
    else seqProj V i k * projCol (V (k + 1))) = _
  simp [h1, h2]

/-- If every factor `V j` for `i ≤ j ≤ k` has full row rank (`Function.Injective (V j).vecMul`),
then `seqProj V i k = 1`. -/
theorem seqProj_eq_one_of_vecMul_injective {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V : ℕ → Matrix n r ℝ) {i k : ℕ} (hi : i ≤ k)
    (hV : ∀ j, i ≤ j → j ≤ k → Function.Injective (V j).vecMul) :
    seqProj V i k = 1 := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [seqProj_self, projCol_eq_one_of_vecMul_injective (hV 0 le_rfl le_rfl)]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [seqProj_self, projCol_eq_one_of_vecMul_injective (hV _ le_rfl le_rfl)]
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      rw [seqProj_succ V hik, ih hik (fun j hj1 hj2 ↦ hV j hj1 (Nat.le_succ_of_le hj2)),
        projCol_eq_one_of_vecMul_injective (hV (k + 1) hi le_rfl), Matrix.mul_one]

/-- Along a constant factor sequence `fun _ ↦ V₀`, `seqProj (fun _ ↦ V₀) i k = projCol V₀` for
all `i ≤ k`. -/
theorem seqProj_const {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V₀ : Matrix n r ℝ) {i k : ℕ} (hi : i ≤ k) :
    seqProj (fun _ ↦ V₀) i k = projCol V₀ := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [seqProj_self]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [seqProj_self]
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      rw [seqProj_succ _ hik, ih hik, projCol_mul_self]

end CalibrationAndSequentialProjection

/-! ### 2. First-moment calibration (Section 2.2) -/

section FirstMoment

/-- Single LoFT first-moment calibration update:
`β₁ • (mPrev * calibMat Vprev Vcurr) + (1 - β₁) • scaledGradU gCurr Vcurr`. -/
noncomputable def loftFirstMomStep {m n r : Type*} [Fintype n] [Fintype r]
    (β₁ : ℝ) (mPrev : Matrix m r ℝ) (Vprev Vcurr : Matrix n r ℝ) (gCurr : Matrix m n ℝ) :
    Matrix m r ℝ :=
  β₁ • (mPrev * calibMat Vprev Vcurr) + (1 - β₁) • scaledGradU gCurr Vcurr

/-- Definitional expansion of `loftFirstMomStep`. -/
theorem loftFirstMomStep_def {m n r : Type*} [Fintype n] [Fintype r]
    (β₁ : ℝ) (mPrev : Matrix m r ℝ) (Vprev Vcurr : Matrix n r ℝ) (gCurr : Matrix m n ℝ) :
    loftFirstMomStep β₁ mPrev Vprev Vcurr gCurr =
      β₁ • (mPrev * calibMat Vprev Vcurr) + (1 - β₁) • scaledGradU gCurr Vcurr := rfl

/-- Unconditional scaled-gradient identity: `loftFirstMomStep` equals the `scaledGradU`
projection of the target full-space momentum `β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr`. -/
theorem loftFirstMomStep_eq_scaledGradU {m n r : Type*} [Fintype n] [Fintype r]
    (β₁ : ℝ) (mPrev : Matrix m r ℝ) (Vprev Vcurr : Matrix n r ℝ) (gCurr : Matrix m n ℝ) :
    loftFirstMomStep β₁ mPrev Vprev Vcurr gCurr =
      scaledGradU (β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr) Vcurr := by
  simp only [loftFirstMomStep_def, scaledGradU_def, calibMat_def, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_assoc]

/-- Reconstructing `loftFirstMomStep` back to full matrix space yields the right-projected
target momentum `(β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr) * projCol Vcurr`. -/
theorem loftFirstMomStep_mul_transpose {m n r : Type*} [Fintype n] [Fintype r]
    (β₁ : ℝ) (mPrev : Matrix m r ℝ) (Vprev Vcurr : Matrix n r ℝ) (gCurr : Matrix m n ℝ) :
    loftFirstMomStep β₁ mPrev Vprev Vcurr gCurr * Vcurrᵀ =
      (β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr) * projCol Vcurr := by
  rw [loftFirstMomStep_eq_scaledGradU, scaledGradU_mul_transpose]

/-- 0-indexed calibrated first-moment recurrence starting with `(1 - β₁) • scaledGradU (g 0) (V 0)`
at index `0`. -/
noncomputable def loftFirstMomZero {m n r : Type*} [Fintype n] [Fintype r]
    (β₁ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) : ℕ → Matrix m r ℝ
  | 0 => (1 - β₁) • scaledGradU (g 0) (V 0)
  | k + 1 => loftFirstMomStep β₁ (loftFirstMomZero β₁ V g k) (V k) (V (k + 1)) (g (k + 1))

/-- 1-indexed calibrated first-moment recurrence starting at `0` at step `0` (matching Algorithm 1
initialization `m^U_0 = 0`). -/
noncomputable def loftFirstMom {m n r : Type*} [Fintype n] [Fintype r]
    (β₁ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) : ℕ → Matrix m r ℝ
  | 0 => 0
  | k + 1 => loftFirstMomStep β₁ (loftFirstMom β₁ V g k) (V k) (V (k + 1)) (g (k + 1))

/-- Exact reconstruction of the 0-indexed calibrated first moment:
`loftFirstMomZero β₁ V g k * (V k)ᵀ = (1 - β₁) • ∑ i ∈ range (k + 1), β₁ ^ (k - i) • (g i *
seqProj V i k)`. -/
theorem loftFirstMomZero_mul_transpose {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (β₁ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftFirstMomZero β₁ V g k * (V k)ᵀ =
      (1 - β₁) • ∑ i ∈ Finset.range (k + 1), β₁ ^ (k - i) • (g i * seqProj V i k) := by
  induction k with
  | zero =>
    simp [loftFirstMomZero, Matrix.smul_mul, scaledGradU_mul_transpose, seqProj_self]
  | succ k ih =>
    change loftFirstMomStep β₁ (loftFirstMomZero β₁ V g k) (V k) (V (k + 1)) (g (k + 1)) *
        (V (k + 1))ᵀ = _
    rw [loftFirstMomStep_mul_transpose, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ih]
    have hhead :
        β₁ • (((1 - β₁) • ∑ i ∈ Finset.range (k + 1),
            β₁ ^ (k - i) • (g i * seqProj V i k)) * projCol (V (k + 1))) =
          (1 - β₁) • ∑ i ∈ Finset.range (k + 1),
            β₁ ^ (k + 1 - i) • (g i * seqProj V i (k + 1)) := by
      rw [Matrix.smul_mul, Matrix.sum_mul, smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Matrix.smul_mul, Matrix.mul_assoc, seqProj_succ V hik, smul_smul,
        show k + 1 - i = (k - i) + 1 by omega, pow_succ']
    rw [hhead]
    conv_rhs => rw [Finset.sum_range_succ, smul_add]
    congr 2
    simp [seqProj_self]

/-- Exact reconstruction of the 1-indexed calibrated first moment (matching Algorithm 1):
`loftFirstMom β₁ V g k * (V k)ᵀ = (1 - β₁) • ∑ i ∈ Icc 1 k, β₁ ^ (k - i) • (g i * seqProj V i
k)`. -/
theorem loftFirstMom_mul_transpose {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (β₁ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftFirstMom β₁ V g k * (V k)ᵀ =
      (1 - β₁) • ∑ i ∈ Finset.Icc 1 k, β₁ ^ (k - i) • (g i * seqProj V i k) := by
  induction k with
  | zero => simp [loftFirstMom]
  | succ k ih =>
    change loftFirstMomStep β₁ (loftFirstMom β₁ V g k) (V k) (V (k + 1)) (g (k + 1)) *
        (V (k + 1))ᵀ = _
    rw [loftFirstMomStep_mul_transpose, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ih]
    have hhead :
        β₁ • (((1 - β₁) • ∑ i ∈ Finset.Icc 1 k,
            β₁ ^ (k - i) • (g i * seqProj V i k)) * projCol (V (k + 1))) =
          (1 - β₁) • ∑ i ∈ Finset.Icc 1 k,
            β₁ ^ (k + 1 - i) • (g i * seqProj V i (k + 1)) := by
      rw [Matrix.smul_mul, Matrix.sum_mul, smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      rw [Matrix.smul_mul, Matrix.mul_assoc, seqProj_succ V hik, smul_smul,
        show k + 1 - i = (k - i) + 1 by omega, pow_succ']
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hhead]
    conv_rhs => rw [hIcc, Finset.sum_insert hmem, add_comm, smul_add]
    congr 2
    simp [seqProj_self]

/-- **Stepwise Frobenius optimality** of `loftFirstMomStep`: among all `M : Matrix m r ℝ`,
`loftFirstMomStep β₁ mPrev Vprev Vcurr gCurr` minimizes the Frobenius distance from `M * Vcurrᵀ`
to the target unprojected momentum `β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr`. -/
theorem loftFirstMomStep_minimizes_frobenius {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (β₁ : ℝ) (mPrev : Matrix m r ℝ) (Vprev Vcurr : Matrix n r ℝ) (gCurr : Matrix m n ℝ)
    (M : Matrix m r ℝ) :
    Matrix.matrixFrobNorm ((β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr) -
        loftFirstMomStep β₁ mPrev Vprev Vcurr gCurr * Vcurrᵀ) ≤
      Matrix.matrixFrobNorm ((β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr) - M * Vcurrᵀ) := by
  rw [loftFirstMomStep_eq_scaledGradU]
  exact scaledGradU_minimizes_frobenius _ Vcurr M

/-- **Uniqueness of the stepwise Frobenius minimizer** under full column rank of `Vcurr`. -/
theorem loftFirstMomStep_isMin_iff_of_mulVec_injective {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (β₁ : ℝ) (mPrev : Matrix m r ℝ) (Vprev : Matrix n r ℝ)
    {Vcurr : Matrix n r ℝ} (hV : Function.Injective Vcurr.mulVec) (gCurr : Matrix m n ℝ)
    (M₁ : Matrix m r ℝ) :
    (∀ M : Matrix m r ℝ,
      Matrix.matrixFrobNorm ((β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr) - M₁ * Vcurrᵀ) ≤
        Matrix.matrixFrobNorm ((β₁ • (mPrev * Vprevᵀ) + (1 - β₁) • gCurr) - M * Vcurrᵀ)) ↔
      M₁ = loftFirstMomStep β₁ mPrev Vprev Vcurr gCurr := by
  rw [loftFirstMomStep_eq_scaledGradU]
  exact scaledGradU_isMin_iff_of_mulVec_injective _ hV M₁

end FirstMoment

/-! ### 3. Second-moment alignment (Section 2.3) -/

section SecondMoment

/-- Single LoFT second-moment calibration update in `Matrix m (r × r) ℝ`:
`β₂ • (pPrev * (calibMat Vprev Vcurr ⊗ₖ calibMat Vprev Vcurr)) + (1 - β₂) • faceSplit (scaledGradU
gCurr Vcurr) (scaledGradU gCurr Vcurr)`. -/
noncomputable def loftSecondMomStep {m n r : Type*} [Fintype n] [Fintype r]
    (β₂ : ℝ) (pPrev : Matrix m (r × r) ℝ) (Vprev Vcurr : Matrix n r ℝ) (gCurr : Matrix m n ℝ) :
    Matrix m (r × r) ℝ :=
  β₂ • (pPrev * (calibMat Vprev Vcurr ⊗ₖ calibMat Vprev Vcurr)) +
    (1 - β₂) • faceSplit (scaledGradU gCurr Vcurr) (scaledGradU gCurr Vcurr)

/-- Definitional expansion of `loftSecondMomStep`. -/
theorem loftSecondMomStep_def {m n r : Type*} [Fintype n] [Fintype r]
    (β₂ : ℝ) (pPrev : Matrix m (r × r) ℝ) (Vprev Vcurr : Matrix n r ℝ) (gCurr : Matrix m n ℝ) :
    loftSecondMomStep β₂ pPrev Vprev Vcurr gCurr =
      β₂ • (pPrev * (calibMat Vprev Vcurr ⊗ₖ calibMat Vprev Vcurr)) +
        (1 - β₂) • faceSplit (scaledGradU gCurr Vcurr) (scaledGradU gCurr Vcurr) := rfl

/-- 0-indexed calibrated second-moment accumulator starting from `(1 - β₂) • faceSplit
(scaledGradU (g 0) (V 0)) (scaledGradU (g 0) (V 0))` at index `0`. -/
noncomputable def loftSecondMomZero {m n r : Type*} [Fintype n] [Fintype r]
    (β₂ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) : ℕ → Matrix m (r × r) ℝ
  | 0 => (1 - β₂) • faceSplit (scaledGradU (g 0) (V 0)) (scaledGradU (g 0) (V 0))
  | k + 1 => loftSecondMomStep β₂ (loftSecondMomZero β₂ V g k) (V k) (V (k + 1)) (g (k + 1))

/-- 1-indexed calibrated second-moment accumulator starting at `0` at step `0` (matching Algorithm 1
initialization `p^U_0 = 0`). -/
noncomputable def loftSecondMom {m n r : Type*} [Fintype n] [Fintype r]
    (β₂ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) : ℕ → Matrix m (r × r) ℝ
  | 0 => 0
  | k + 1 => loftSecondMomStep β₂ (loftSecondMom β₂ V g k) (V k) (V (k + 1)) (g (k + 1))

private noncomputable def calibGrad {m n r : Type*} [Fintype n] [Fintype r]
    (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (i : ℕ) : ℕ → Matrix m r ℝ
  | 0 => scaledGradU (g 0) (V 0)
  | k + 1 =>
    if k + 1 ≤ i then scaledGradU (g (k + 1)) (V (k + 1))
    else calibGrad V g i k * calibMat (V k) (V (k + 1))

private lemma calibGrad_self {m n r : Type*} [Fintype n] [Fintype r]
    (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    calibGrad V g k k = scaledGradU (g k) (V k) := by
  cases k with
  | zero => rfl
  | succ k => simp [calibGrad]

private lemma calibGrad_succ {m n r : Type*} [Fintype n] [Fintype r]
    (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) {i k : ℕ} (hi : i ≤ k) :
    calibGrad V g i (k + 1) = calibGrad V g i k * calibMat (V k) (V (k + 1)) := by
  have h : ¬ k + 1 ≤ i := by omega
  simp [calibGrad, h]

private lemma calibGrad_mul_transpose {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) {i k : ℕ} (hi : i ≤ k) :
    calibGrad V g i k * (V k)ᵀ = g i * seqProj V i k := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [calibGrad_self, scaledGradU_mul_transpose, seqProj_self]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [calibGrad_self, scaledGradU_mul_transpose, seqProj_self]
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      rw [calibGrad_succ V g hik, Matrix.mul_assoc, calibMat_mul_transpose, ← Matrix.mul_assoc,
        ih hik, Matrix.mul_assoc, seqProj_succ V hik]

private lemma loftSecondMomZero_eq_sum_faceSplit {m n r : Type*} [Fintype n] [Fintype r]
    (β₂ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftSecondMomZero β₂ V g k =
      (1 - β₂) • ∑ i ∈ Finset.range (k + 1),
        β₂ ^ (k - i) • faceSplit (calibGrad V g i k) (calibGrad V g i k) := by
  induction k with
  | zero =>
    simp [loftSecondMomZero, calibGrad_self]
  | succ k ih =>
    change loftSecondMomStep β₂ (loftSecondMomZero β₂ V g k) (V k) (V (k + 1)) (g (k + 1)) = _
    rw [loftSecondMomStep_def, ih, Matrix.smul_mul, sum_smul_faceSplit_mul_kronecker,
      smul_comm β₂ (1 - β₂), Finset.smul_sum]
    have hsum :
        (∑ i ∈ Finset.range (k + 1),
            β₂ • (β₂ ^ (k - i) •
              faceSplit (calibGrad V g i k * calibMat (V k) (V (k + 1)))
                (calibGrad V g i k * calibMat (V k) (V (k + 1))))) =
          ∑ i ∈ Finset.range (k + 1),
            β₂ ^ (k + 1 - i) •
              faceSplit (calibGrad V g i (k + 1)) (calibGrad V g i (k + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [calibGrad_succ V g hik, smul_smul, show k + 1 - i = (k - i) + 1 by omega, pow_succ']
    rw [hsum]
    conv_rhs => rw [Finset.sum_range_succ, smul_add]
    congr 2
    simp [calibGrad_self]

private lemma loftSecondMom_eq_sum_faceSplit {m n r : Type*} [Fintype n] [Fintype r]
    (β₂ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftSecondMom β₂ V g k =
      (1 - β₂) • ∑ i ∈ Finset.Icc 1 k,
        β₂ ^ (k - i) • faceSplit (calibGrad V g i k) (calibGrad V g i k) := by
  induction k with
  | zero => simp [loftSecondMom]
  | succ k ih =>
    change loftSecondMomStep β₂ (loftSecondMom β₂ V g k) (V k) (V (k + 1)) (g (k + 1)) = _
    rw [loftSecondMomStep_def, ih, Matrix.smul_mul, sum_smul_faceSplit_mul_kronecker,
      smul_comm β₂ (1 - β₂), Finset.smul_sum]
    have hsum :
        (∑ i ∈ Finset.Icc 1 k,
            β₂ • (β₂ ^ (k - i) •
              faceSplit (calibGrad V g i k * calibMat (V k) (V (k + 1)))
                (calibGrad V g i k * calibMat (V k) (V (k + 1))))) =
          ∑ i ∈ Finset.Icc 1 k,
            β₂ ^ (k + 1 - i) •
              faceSplit (calibGrad V g i (k + 1)) (calibGrad V g i (k + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      rw [calibGrad_succ V g hik, smul_smul, show k + 1 - i = (k - i) + 1 by omega, pow_succ']
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsum]
    conv_rhs => rw [hIcc, Finset.sum_insert hmem, add_comm, smul_add]
    congr 2
    simp [calibGrad_self]

/-- **Exact 0-indexed second-moment reconstruction** via Slyusar's mixed-product identities:
`loftSecondMomZero β₂ V g k * (V k)ᵀ.khatriRao (V k)ᵀ = (1 - β₂) • ∑ i ∈ range (k + 1),
β₂ ^ (k - i) • ((g i * seqProj V i k) ⊙ (g i * seqProj V i k))`. -/
theorem loftSecondMomZero_mul_khatriRao_transpose {m n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] (β₂ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftSecondMomZero β₂ V g k * (V k)ᵀ.khatriRao (V k)ᵀ =
      (1 - β₂) • ∑ i ∈ Finset.range (k + 1),
        β₂ ^ (k - i) • ((g i * seqProj V i k) ⊙ (g i * seqProj V i k)) := by
  rw [loftSecondMomZero_eq_sum_faceSplit, Matrix.smul_mul, sum_smul_faceSplit_mul_khatriRao]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [calibGrad_mul_transpose V g hik]

/-- **Exact 1-indexed second-moment reconstruction** (matching Algorithm 1):
`loftSecondMom β₂ V g k * (V k)ᵀ.khatriRao (V k)ᵀ = (1 - β₂) • ∑ i ∈ Icc 1 k,
β₂ ^ (k - i) • ((g i * seqProj V i k) ⊙ (g i * seqProj V i k))`. -/
theorem loftSecondMom_mul_khatriRao_transpose {m n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] (β₂ : ℝ) (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) :
    loftSecondMom β₂ V g k * (V k)ᵀ.khatriRao (V k)ᵀ =
      (1 - β₂) • ∑ i ∈ Finset.Icc 1 k,
        β₂ ^ (k - i) • ((g i * seqProj V i k) ⊙ (g i * seqProj V i k)) := by
  rw [loftSecondMom_eq_sum_faceSplit, Matrix.smul_mul, sum_smul_faceSplit_mul_khatriRao]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  rw [calibGrad_mul_transpose V g hik]

/-- Entrywise nonnegativity of the reconstructed second moment `loftSecondMom β₂ V g k *
(V k)ᵀ.khatriRao (V k)ᵀ` whenever `0 ≤ β₂ ≤ 1`. -/
theorem loftSecondMom_mul_khatriRao_transpose_nonneg {m n r : Type*} [Fintype n] [Fintype r]
    (β₂ : ℝ) (hβ₂_0 : 0 ≤ β₂) (hβ₂_1 : β₂ ≤ 1)
    (V : ℕ → Matrix n r ℝ) (g : ℕ → Matrix m n ℝ) (k : ℕ) (a : m) (b : n) :
    0 ≤ (loftSecondMom β₂ V g k * (V k)ᵀ.khatriRao (V k)ᵀ) a b := by
  rw [loftSecondMom_eq_sum_faceSplit, Matrix.smul_mul, sum_smul_faceSplit_mul_khatriRao,
    Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (sub_nonneg.mpr hβ₂_1) ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.hadamard_apply]
  exact mul_nonneg (pow_nonneg hβ₂_0 _) (mul_self_nonneg _)

end SecondMoment

/-! ### 4. Weight decay, gradient clipping, and Full-Rank LoFT-AdamW Recovery -/

section LoFTAdamW

/-- **Weight-decay linearity under `U`-update**: decaying only `U` scales the LoRA adapter
`U * Vᵀ` by `1 - lam * η` while leaving the pretrained base `W₀` invariant. -/
theorem weightDecay_lora_step_U {m n r : Type*} [Fintype r]
    (W₀ : Matrix m n ℝ) (U ΔU : Matrix m r ℝ) (V : Matrix n r ℝ) (lam η : ℝ) :
    W₀ + ((1 - lam * η) • U - ΔU) * Vᵀ =
      W₀ + (1 - lam * η) • (U * Vᵀ) - ΔU * Vᵀ := by
  rw [Matrix.sub_mul, Matrix.smul_mul]
  abel

/-- **Weight-decay linearity under `V`-update**: decaying only `V` scales `U * Vᵀ` by
`1 - lam * η` while leaving `W₀` invariant. -/
theorem weightDecay_lora_step_V {m n r : Type*} [Fintype r]
    (W₀ : Matrix m n ℝ) (U : Matrix m r ℝ) (V ΔV : Matrix n r ℝ) (lam η : ℝ) :
    W₀ + U * ((1 - lam * η) • V - ΔV)ᵀ =
      W₀ + (1 - lam * η) • (U * Vᵀ) - U * ΔVᵀ := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.mul_sub, Matrix.mul_smul]
  abel

/-- **Gradient clipping contraction (Remark 6, `U`-side)**: the effective layer gradient
`scaledGradU G V * Vᵀ` has Frobenius norm at most `‖G‖_F`. -/
theorem gradient_clipping_norm_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (V : Matrix n r ℝ) :
    Matrix.matrixFrobNorm (scaledGradU G V * Vᵀ) ≤ Matrix.matrixFrobNorm G :=
  matrixFrobNorm_scaledGradU_mul_transpose_le G V

private lemma matrixFrobNorm_sq_transpose {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b ℝ) :
    Matrix.matrixFrobNorm X ^ 2 = Matrix.matrixFrobNorm Xᵀ ^ 2 := by
  rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  have htr : (Xᵀᴴ * Xᵀ).trace = (Xᴴ * X).trace := by
    change (X * Xᵀ).trace = (Xᵀ * X).trace
    exact Matrix.trace_mul_comm X Xᵀ
  rw [htr]

/-- **Gradient clipping contraction (Remark 6, `V`-side)**: the effective layer gradient
`U * (scaledGradV G U)ᵀ` has Frobenius norm at most `‖G‖_F`. -/
theorem gradient_clipping_norm_le_right {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (U : Matrix m r ℝ) :
    Matrix.matrixFrobNorm (U * (scaledGradV G U)ᵀ) ≤ Matrix.matrixFrobNorm G := by
  have hnorm : Matrix.matrixFrobNorm (U * (scaledGradV G U)ᵀ) =
      Matrix.matrixFrobNorm (scaledGradU Gᵀ U * Uᵀ) := by
    refine le_antisymm ?_ ?_ <;>
    · refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
      rw [matrixFrobNorm_sq_transpose (U * (scaledGradV G U)ᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose]
      rfl
  rw [hnorm]
  refine le_trans (matrixFrobNorm_scaledGradU_mul_transpose_le Gᵀ U) ?_
  refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq_transpose Gᵀ, Matrix.transpose_transpose]

/-- Canonical Algorithm 1 / `eq:u_v_update` (`iclr2026_conference.tex:293`) entrywise Adam update
direction `(m̂, v̂) ↦ m̂ / √(v̂ + ε)`. -/
noncomputable def adamStepDir {m n : Type*} (eps : ℝ) (mHat vHat : Matrix m n ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ mHat i j / Real.sqrt (vHat i j + eps)

/-- `eq:adam_ideal_lora` (`iclr2026_conference.tex:263`) / Kingma–Ba entrywise Adam update direction
`(m̂, v̂) ↦ m̂ / (√v̂ + ε)`. -/
noncomputable def adamStepDirSqrtAdd {m n : Type*} (eps : ℝ) (mHat vHat : Matrix m n ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ mHat i j / (Real.sqrt (vHat i j) + eps)

/-- State of full-finetuning matrix AdamW over `Matrix m₀ n₀ ℝ`. -/
@[ext]
structure FullAdamWState (m₀ n₀ : Type*) where
  /-- Number of completed update steps `k ≥ 0`. -/
  step : ℕ
  /-- Full parameter matrix `W_k`. -/
  W : Matrix m₀ n₀ ℝ
  /-- First-moment EMA `m_k`. -/
  m : Matrix m₀ n₀ ℝ
  /-- Second-moment EMA `v_k`. -/
  v : Matrix m₀ n₀ ℝ

/-- Initial full-finetuning AdamW state with parameter `W₀` and zero moment accumulators. -/
def FullAdamWState.init {m n : Type*} (W₀ : Matrix m n ℝ) : FullAdamWState m n :=
  ⟨0, W₀, 0, 0⟩

/-- Definitional expansion of `FullAdamWState.init`. -/
theorem FullAdamWState.init_def {m n : Type*} (W₀ : Matrix m n ℝ) :
    FullAdamWState.init W₀ = { step := 0, W := W₀, m := 0, v := 0 } := rfl

/-- Single full-finetuning AdamW step parameterized by an arbitrary entrywise step direction
`dirFn : ℝ → ℝ → ℝ`, `Optimization.AdamParams`, weight decay `lam`, and step size `lr_t`. -/
noncomputable def fullAdamWStepWith {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam lr_t : ℝ)
    (st : FullAdamWState m n) (g : Matrix m n ℝ) : FullAdamWState m n :=
  let t := st.step + 1
  let m' : Matrix m n ℝ := cfg.beta1 • st.m + (1 - cfg.beta1) • g
  let v' : Matrix m n ℝ := cfg.beta2 • st.v + (1 - cfg.beta2) • (g ⊙ g)
  let mHat : Matrix m n ℝ := (1 - cfg.beta1 ^ t)⁻¹ • m'
  let vHat : Matrix m n ℝ := (1 - cfg.beta2 ^ t)⁻¹ • v'
  let dir : Matrix m n ℝ := Matrix.of fun i j ↦ dirFn (mHat i j) (vHat i j)
  { step := t
    W := (1 - lam * lr_t) • st.W - lr_t • dir
    m := m'
    v := v' }

/-- Definitional expansion of `fullAdamWStepWith`. -/
theorem fullAdamWStepWith_def {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam lr_t : ℝ)
    (st : FullAdamWState m n) (g : Matrix m n ℝ) :
    fullAdamWStepWith dirFn cfg lam lr_t st g =
      let t := st.step + 1
      let m' : Matrix m n ℝ := cfg.beta1 • st.m + (1 - cfg.beta1) • g
      let v' : Matrix m n ℝ := cfg.beta2 • st.v + (1 - cfg.beta2) • (g ⊙ g)
      let mHat : Matrix m n ℝ := (1 - cfg.beta1 ^ t)⁻¹ • m'
      let vHat : Matrix m n ℝ := (1 - cfg.beta2 ^ t)⁻¹ • v'
      let dir : Matrix m n ℝ := Matrix.of fun i j ↦ dirFn (mHat i j) (vHat i j)
      { step := t, W := (1 - lam * lr_t) • st.W - lr_t • dir, m := m', v := v' } := rfl

/-- Single full-finetuning AdamW step applying decoupled weight decay `lam` only to the trainable
adaptation offset `st.W - W₀` while keeping `W₀` invariant (matching Algorithm 1's `U_k V_kᵀ`
weight decay for all `W₀` and `lam`, and coinciding with `fullAdamWStepWith` when `W₀ = 0 ∨
lam = 0`). -/
noncomputable def fullAdamWDeltaStepWith {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam lr_t : ℝ) (W₀ : Matrix m n ℝ)
    (st : FullAdamWState m n) (g : Matrix m n ℝ) : FullAdamWState m n :=
  let t := st.step + 1
  let m' : Matrix m n ℝ := cfg.beta1 • st.m + (1 - cfg.beta1) • g
  let v' : Matrix m n ℝ := cfg.beta2 • st.v + (1 - cfg.beta2) • (g ⊙ g)
  let mHat : Matrix m n ℝ := (1 - cfg.beta1 ^ t)⁻¹ • m'
  let vHat : Matrix m n ℝ := (1 - cfg.beta2 ^ t)⁻¹ • v'
  let dir : Matrix m n ℝ := Matrix.of fun i j ↦ dirFn (mHat i j) (vHat i j)
  { step := t
    W := W₀ + (1 - lam * lr_t) • (st.W - W₀) - lr_t • dir
    m := m'
    v := v' }

/-- When `W₀ = 0 ∨ lam = 0`, `fullAdamWDeltaStepWith` coincides identically with
`fullAdamWStepWith`. -/
theorem fullAdamWDeltaStepWith_eq_fullAdamWStepWith {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam lr_t : ℝ) (W₀ : Matrix m n ℝ)
    (st : FullAdamWState m n) (g : Matrix m n ℝ) (hW₀_lam : W₀ = 0 ∨ lam = 0) :
    fullAdamWDeltaStepWith dirFn cfg lam lr_t W₀ st g =
      fullAdamWStepWith dirFn cfg lam lr_t st g := by
  rcases hW₀_lam with rfl | rfl <;> simp [fullAdamWDeltaStepWith, fullAdamWStepWith]

/-- Single full-finetuning AdamW step using Algorithm 1's denominator `√(v̂ + ε)`. -/
noncomputable def fullAdamWStep {m n : Type*} (cfg : Optimization.AdamParams) (lam lr_t : ℝ)
    (st : FullAdamWState m n) (g : Matrix m n ℝ) : FullAdamWState m n :=
  fullAdamWStepWith (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam lr_t st g

/-- `k`-step full-finetuning AdamW rollout with learning-rate schedule `η : ℕ → ℝ` (evaluated at
`t = s.step + 1`) and entrywise step direction `dirFn`. -/
noncomputable def fullAdamWRolloutWith {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) :
    ℕ → FullAdamWState m n → FullAdamWState m n
  | 0, st => st
  | k + 1, st =>
    let s := fullAdamWRolloutWith dirFn cfg lam η grad k st
    fullAdamWStepWith dirFn cfg lam (η (s.step + 1)) s (grad s.step s.W)

/-- `k`-step full-finetuning AdamW rollout with offset-decayed weight decay relative to `W₀`. -/
noncomputable def fullAdamWDeltaRolloutWith {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (W₀ : Matrix m n ℝ) :
    ℕ → FullAdamWState m n → FullAdamWState m n
  | 0, st => st
  | k + 1, st =>
    let s := fullAdamWDeltaRolloutWith dirFn cfg lam η grad W₀ k st
    fullAdamWDeltaStepWith dirFn cfg lam (η (s.step + 1)) W₀ s (grad s.step s.W)

/-- `k`-step full-finetuning AdamW rollout using Algorithm 1's denominator `√(v̂ + ε)`. -/
noncomputable def fullAdamWRollout {m n : Type*} (cfg : Optimization.AdamParams) (lam : ℝ)
    (η : ℕ → ℝ) (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (k : ℕ)
    (st : FullAdamWState m n) : FullAdamWState m n :=
  fullAdamWRolloutWith (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam η grad k st

@[simp] theorem fullAdamWRolloutWith_zero {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (st : FullAdamWState m n) :
    fullAdamWRolloutWith dirFn cfg lam η grad 0 st = st := rfl

@[simp] theorem fullAdamWRolloutWith_succ {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (k : ℕ) (st : FullAdamWState m n) :
    fullAdamWRolloutWith dirFn cfg lam η grad (k + 1) st =
      let s := fullAdamWRolloutWith dirFn cfg lam η grad k st
      fullAdamWStepWith dirFn cfg lam (η (s.step + 1)) s (grad s.step s.W) := rfl

@[simp] theorem fullAdamWDeltaRolloutWith_zero {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (W₀ : Matrix m n ℝ)
    (st : FullAdamWState m n) :
    fullAdamWDeltaRolloutWith dirFn cfg lam η grad W₀ 0 st = st := rfl

@[simp] theorem fullAdamWDeltaRolloutWith_succ {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (W₀ : Matrix m n ℝ) (k : ℕ)
    (st : FullAdamWState m n) :
    fullAdamWDeltaRolloutWith dirFn cfg lam η grad W₀ (k + 1) st =
      let s := fullAdamWDeltaRolloutWith dirFn cfg lam η grad W₀ k st
      fullAdamWDeltaStepWith dirFn cfg lam (η (s.step + 1)) W₀ s (grad s.step s.W) := rfl

/-- When `W₀ = 0 ∨ lam = 0`, `fullAdamWDeltaRolloutWith` coincides identically with
`fullAdamWRolloutWith`. -/
theorem fullAdamWDeltaRolloutWith_eq_fullAdamWRolloutWith {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (W₀ : Matrix m n ℝ)
    (hW₀_lam : W₀ = 0 ∨ lam = 0) (k : ℕ) (st : FullAdamWState m n) :
    fullAdamWDeltaRolloutWith dirFn cfg lam η grad W₀ k st =
      fullAdamWRolloutWith dirFn cfg lam η grad k st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fullAdamWDeltaRolloutWith_succ, fullAdamWRolloutWith_succ, ih]
    exact fullAdamWDeltaStepWith_eq_fullAdamWStepWith dirFn cfg lam _ W₀ _ _ hW₀_lam

/-- When `lam = 0`, `lr_t = cfg.lr`, and `dirFn` uses `√v̂ + ε`, `fullAdamWStepWith` agrees
entrywise with `Optimization.adamStep`. -/
theorem fullAdamWStepWith_sqrtAdd_eq_adamStep {m n : Type*} (cfg : Optimization.AdamParams)
    (st : FullAdamWState m n) (g : Matrix m n ℝ) (i : m) (j : n) :
    (fullAdamWStepWith (fun a b ↦ a / (Real.sqrt b + cfg.eps)) cfg 0 cfg.lr st g).W i j =
      (Optimization.adamStep cfg
        { step := st.step
          params := fun p : m × n ↦ st.W p.1 p.2
          firstMoment := fun p : m × n ↦ st.m p.1 p.2
          secondMoment := fun p : m × n ↦ st.v p.1 p.2 }
        (fun p : m × n ↦ g p.1 p.2)).params (i, j) := by
  simp [fullAdamWStepWith, Optimization.adamStep_params, div_eq_inv_mul, sq]

/-- State of alternating LoFT-AdamW (Algorithm 1) over rank-`r` factors `U : Matrix m₀ r ℝ` and
`V : Matrix n₀ r ℝ`. -/
@[ext]
structure LoFTAdamWState (m₀ n₀ r : Type*) where
  /-- Number of completed update steps `k ≥ 0`. -/
  step : ℕ
  /-- Frozen pretrained weight matrix `W₀`. -/
  W₀ : Matrix m₀ n₀ ℝ
  /-- Current left low-rank factor `U_k`. -/
  U : Matrix m₀ r ℝ
  /-- Current right low-rank factor `V_k`. -/
  V : Matrix n₀ r ℝ
  /-- Previous left low-rank factor `U_{k-1}` to which `mV` and `pV` are calibrated. -/
  Uprev : Matrix m₀ r ℝ
  /-- Previous right low-rank factor `V_{k-1}` to which `mU` and `pU` are calibrated. -/
  Vprev : Matrix n₀ r ℝ
  /-- Calibrated first moment `m^U` for `U`-updates. -/
  mU : Matrix m₀ r ℝ
  /-- Calibrated first moment `m^V` for `V`-updates. -/
  mV : Matrix n₀ r ℝ
  /-- Calibrated second-moment cross-term matrix `p^U` for `U`-updates. -/
  pU : Matrix m₀ (r × r) ℝ
  /-- Calibrated second-moment cross-term matrix `p^V` for `V`-updates. -/
  pV : Matrix n₀ (r × r) ℝ
  /-- Alternating update flag (`true` updates `U`, `false` updates `V`). -/
  updateU : Bool

/-- Initial LoFT-AdamW state (Algorithm 1): zero moment accumulators, `Uprev = U₀`, `Vprev = V₀`,
and `updateU = false` by default. -/
def LoFTAdamWState.init {m n r : Type*} (W₀ : Matrix m n ℝ) (U₀ : Matrix m r ℝ)
    (V₀ : Matrix n r ℝ) (updateU : Bool := false) : LoFTAdamWState m n r :=
  { step := 0, W₀ := W₀, U := U₀, V := V₀, Uprev := U₀, Vprev := V₀,
    mU := 0, mV := 0, pU := 0, pV := 0, updateU := updateU }

/-- Definitional expansion of `LoFTAdamWState.init`. -/
theorem LoFTAdamWState.init_def {m n r : Type*} (W₀ : Matrix m n ℝ) (U₀ : Matrix m r ℝ)
    (V₀ : Matrix n r ℝ) (updateU : Bool) :
    LoFTAdamWState.init W₀ U₀ V₀ updateU =
      { step := 0, W₀ := W₀, U := U₀, V := V₀, Uprev := U₀, Vprev := V₀,
        mU := 0, mV := 0, pU := 0, pV := 0, updateU := updateU } := rfl

/-- Single alternating LoFT-AdamW step (Algorithm 1) parameterized by an arbitrary entrywise step
direction `dirFn : ℝ → ℝ → ℝ`, `Optimization.AdamParams`, weight decay `lam`, and step size
`lr_t`. -/
noncomputable def loftAdamWStepWith {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams) (lam lr_t : ℝ)
    (st : LoFTAdamWState m n r) (g : Matrix m n ℝ) : LoFTAdamWState m n r :=
  let t := st.step + 1
  let mU' := loftFirstMomStep cfg.beta1 st.mU st.Vprev st.V g
  let mV' := loftFirstMomStep cfg.beta1 st.mV st.Uprev st.U gᵀ
  let pU' := loftSecondMomStep cfg.beta2 st.pU st.Vprev st.V g
  let pV' := loftSecondMomStep cfg.beta2 st.pV st.Uprev st.U gᵀ
  if st.updateU then
    let vU := pU' * st.Vᵀ.khatriRao st.Vᵀ
    let mHatU := (1 - cfg.beta1 ^ t)⁻¹ • (mU' * st.Vᵀ)
    let vHatU := (1 - cfg.beta2 ^ t)⁻¹ • vU
    let dirU := Matrix.of fun i j ↦ dirFn (mHatU i j) (vHatU i j)
    let dU := lr_t • scaledGradU dirU st.V
    { step := t, W₀ := st.W₀, U := (1 - lam * lr_t) • st.U - dU, V := st.V,
      Uprev := st.U, Vprev := st.V, mU := mU', mV := mV', pU := pU', pV := pV',
      updateU := !st.updateU }
  else
    let vV := pV' * st.Uᵀ.khatriRao st.Uᵀ
    let mHatV := (1 - cfg.beta1 ^ t)⁻¹ • (mV' * st.Uᵀ)
    let vHatV := (1 - cfg.beta2 ^ t)⁻¹ • vV
    let dirV := Matrix.of fun j i ↦ dirFn (mHatV j i) (vHatV j i)
    let dV := lr_t • scaledGradU dirV st.U
    { step := t, W₀ := st.W₀, U := st.U, V := (1 - lam * lr_t) • st.V - dV,
      Uprev := st.U, Vprev := st.V, mU := mU', mV := mV', pU := pU', pV := pV',
      updateU := !st.updateU }

/-- Definitional expansion of `loftAdamWStepWith`. -/
theorem loftAdamWStepWith_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams) (lam lr_t : ℝ)
    (st : LoFTAdamWState m n r) (g : Matrix m n ℝ) :
    loftAdamWStepWith dirFn cfg lam lr_t st g =
      let t := st.step + 1
      let mU' := loftFirstMomStep cfg.beta1 st.mU st.Vprev st.V g
      let mV' := loftFirstMomStep cfg.beta1 st.mV st.Uprev st.U gᵀ
      let pU' := loftSecondMomStep cfg.beta2 st.pU st.Vprev st.V g
      let pV' := loftSecondMomStep cfg.beta2 st.pV st.Uprev st.U gᵀ
      if st.updateU then
        let vU := pU' * st.Vᵀ.khatriRao st.Vᵀ
        let mHatU := (1 - cfg.beta1 ^ t)⁻¹ • (mU' * st.Vᵀ)
        let vHatU := (1 - cfg.beta2 ^ t)⁻¹ • vU
        let dirU := Matrix.of fun i j ↦ dirFn (mHatU i j) (vHatU i j)
        let dU := lr_t • scaledGradU dirU st.V
        { step := t, W₀ := st.W₀, U := (1 - lam * lr_t) • st.U - dU, V := st.V,
          Uprev := st.U, Vprev := st.V, mU := mU', mV := mV', pU := pU', pV := pV',
          updateU := !st.updateU }
      else
        let vV := pV' * st.Uᵀ.khatriRao st.Uᵀ
        let mHatV := (1 - cfg.beta1 ^ t)⁻¹ • (mV' * st.Uᵀ)
        let vHatV := (1 - cfg.beta2 ^ t)⁻¹ • vV
        let dirV := Matrix.of fun j i ↦ dirFn (mHatV j i) (vHatV j i)
        let dV := lr_t • scaledGradU dirV st.U
        { step := t, W₀ := st.W₀, U := st.U, V := (1 - lam * lr_t) • st.V - dV,
          Uprev := st.U, Vprev := st.V, mU := mU', mV := mV', pU := pU', pV := pV',
          updateU := !st.updateU } := rfl

/-- Single alternating LoFT-AdamW step using Algorithm 1's denominator `√(v̂ + ε)`. -/
noncomputable def loftAdamWStep {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (cfg : Optimization.AdamParams) (lam lr_t : ℝ)
    (st : LoFTAdamWState m n r) (g : Matrix m n ℝ) : LoFTAdamWState m n r :=
  loftAdamWStepWith (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam lr_t st g

/-- `k`-step alternating LoFT-AdamW rollout evaluating the full-space gradient `grad s.step
(s.W₀ + s.U * s.Vᵀ)` with learning-rate schedule `η : ℕ → ℝ` and entrywise direction `dirFn`. -/
noncomputable def loftAdamWRolloutWith {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) :
    ℕ → LoFTAdamWState m n r → LoFTAdamWState m n r
  | 0, st => st
  | k + 1, st =>
    let s := loftAdamWRolloutWith dirFn cfg lam η grad k st
    loftAdamWStepWith dirFn cfg lam (η (s.step + 1)) s (grad s.step (s.W₀ + s.U * s.Vᵀ))

/-- `k`-step alternating LoFT-AdamW rollout using Algorithm 1's denominator `√(v̂ + ε)`. -/
noncomputable def loftAdamWRollout {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (k : ℕ)
    (st : LoFTAdamWState m n r) : LoFTAdamWState m n r :=
  loftAdamWRolloutWith (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam η grad k st

@[simp] theorem loftAdamWRolloutWith_zero {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (st : LoFTAdamWState m n r) :
    loftAdamWRolloutWith dirFn cfg lam η grad 0 st = st := rfl

@[simp] theorem loftAdamWRolloutWith_succ {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (k : ℕ) (st : LoFTAdamWState m n r) :
    loftAdamWRolloutWith dirFn cfg lam η grad (k + 1) st =
      let s := loftAdamWRolloutWith dirFn cfg lam η grad k st
      loftAdamWStepWith dirFn cfg lam (η (s.step + 1)) s (grad s.step (s.W₀ + s.U * s.Vᵀ)) :=
  rfl

private lemma hadamard_transpose {m n R : Type*} [Mul R] (A B : Matrix m n R) :
    (A ⊙ B)ᵀ = Aᵀ ⊙ Bᵀ := rfl

/-- Single-step invariant preservation against offset-decayed full AdamW (`fullAdamWDeltaStepWith`)
for arbitrary `W₀` and `lam` whenever `stL.U` and `stL.V` have full row rank. -/
theorem loftAdamWStepWith_recovers_fullAdamWDeltaStepWith {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams)
    (lam lr_t : ℝ) (W₀ : Matrix m n ℝ) (stL : LoFTAdamWState m n r) (stF : FullAdamWState m n)
    (g : Matrix m n ℝ) (hstep : stL.step = stF.step) (hW₀ : stL.W₀ = W₀)
    (hW : stL.W₀ + stL.U * stL.Vᵀ = stF.W)
    (hmU : stL.mU * stL.Vprevᵀ = stF.m) (hmV : stL.mV * stL.Uprevᵀ = stF.mᵀ)
    (hpU : stL.pU * stL.Vprevᵀ.khatriRao stL.Vprevᵀ = stF.v)
    (hpV : stL.pV * stL.Uprevᵀ.khatriRao stL.Uprevᵀ = stF.vᵀ)
    (hU : Function.Injective stL.U.vecMul) (hV : Function.Injective stL.V.vecMul) :
    let stL' := loftAdamWStepWith dirFn cfg lam lr_t stL g
    let stF' := fullAdamWDeltaStepWith dirFn cfg lam lr_t W₀ stF g
    stL'.step = stF'.step ∧ stL'.W₀ = W₀ ∧ stL'.W₀ + stL'.U * stL'.Vᵀ = stF'.W ∧
      stL'.mU * stL'.Vprevᵀ = stF'.m ∧ stL'.mV * stL'.Uprevᵀ = stF'.mᵀ ∧
      stL'.pU * stL'.Vprevᵀ.khatriRao stL'.Vprevᵀ = stF'.v ∧
      stL'.pV * stL'.Uprevᵀ.khatriRao stL'.Uprevᵀ = stF'.vᵀ := by
  classical
  have hprojV : projCol stL.V = 1 := projCol_eq_one_of_vecMul_injective hV
  have hprojU : projCol stL.U = 1 := projCol_eq_one_of_vecMul_injective hU
  have hCV : calibMat stL.Vprev stL.V * stL.Vᵀ = stL.Vprevᵀ := by
    rw [calibMat_mul_transpose, hprojV, Matrix.mul_one]
  have hCU : calibMat stL.Uprev stL.U * stL.Uᵀ = stL.Uprevᵀ := by
    rw [calibMat_mul_transpose, hprojU, Matrix.mul_one]
  have hmU' : loftFirstMomStep cfg.beta1 stL.mU stL.Vprev stL.V g * stL.Vᵀ =
      (fullAdamWDeltaStepWith dirFn cfg lam lr_t W₀ stF g).m := by
    rw [loftFirstMomStep_mul_transpose, hprojV, Matrix.mul_one, hmU]; rfl
  have hmV' : loftFirstMomStep cfg.beta1 stL.mV stL.Uprev stL.U gᵀ * stL.Uᵀ =
      (fullAdamWDeltaStepWith dirFn cfg lam lr_t W₀ stF g).mᵀ := by
    rw [loftFirstMomStep_mul_transpose, hprojU, Matrix.mul_one, hmV]
    simp [fullAdamWDeltaStepWith, Matrix.transpose_add, Matrix.transpose_smul]
  have hpU' : loftSecondMomStep cfg.beta2 stL.pU stL.Vprev stL.V g * stL.Vᵀ.khatriRao stL.Vᵀ =
      (fullAdamWDeltaStepWith dirFn cfg lam lr_t W₀ stF g).v := by
    rw [loftSecondMomStep_def, ← Matrix.smul_mul,
      weighted_kronecker_self_add_faceSplit_self_mul_khatriRao_transpose, hCV,
      scaledGradU_mul_transpose, hprojV, Matrix.mul_one, hpU]
    rfl
  have hpV' : loftSecondMomStep cfg.beta2 stL.pV stL.Uprev stL.U gᵀ * stL.Uᵀ.khatriRao stL.Uᵀ =
      (fullAdamWDeltaStepWith dirFn cfg lam lr_t W₀ stF g).vᵀ := by
    rw [loftSecondMomStep_def, ← Matrix.smul_mul,
      weighted_kronecker_self_add_faceSplit_self_mul_khatriRao_transpose, hCU,
      scaledGradU_mul_transpose, hprojU, Matrix.mul_one, hpV, ← hadamard_transpose]
    simp [fullAdamWDeltaStepWith, Matrix.transpose_add, Matrix.transpose_smul]
  have hdecay : ∀ (M : Matrix m n ℝ),
      stL.W₀ + (1 - lam * lr_t) • (stL.U * stL.Vᵀ) - M =
        W₀ + (1 - lam * lr_t) • (stF.W - W₀) - M := fun M ↦ by
    rw [← hW, hW₀, add_sub_cancel_left]
  cases hb : stL.updateU
  · dsimp only [loftAdamWStepWith]
    simp only [hb, Bool.false_eq_true, ite_false]
    refine ⟨by simp [fullAdamWDeltaStepWith, hstep], hW₀, ?_, hmU', hmV', hpU', hpV'⟩
    dsimp only [fullAdamWDeltaStepWith]
    rw [weightDecay_lora_step_V, hdecay]
    have hdirV :
        (Matrix.of fun j i ↦ dirFn
          (((1 - cfg.beta1 ^ (stL.step + 1))⁻¹ •
            (loftFirstMomStep cfg.beta1 stL.mV stL.Uprev stL.U gᵀ * stL.Uᵀ)) j i)
          (((1 - cfg.beta2 ^ (stL.step + 1))⁻¹ •
            (loftSecondMomStep cfg.beta2 stL.pV stL.Uprev stL.U gᵀ *
              stL.Uᵀ.khatriRao stL.Uᵀ)) j i)) =
          (Matrix.of fun i j ↦ dirFn
            (((1 - cfg.beta1 ^ (stF.step + 1))⁻¹ •
              (cfg.beta1 • stF.m + (1 - cfg.beta1) • g)) i j)
            (((1 - cfg.beta2 ^ (stF.step + 1))⁻¹ •
              (cfg.beta2 • stF.v + (1 - cfg.beta2) • (g ⊙ g))) i j))ᵀ := by
      ext j i
      have hmji := congrArg (fun M : Matrix n m ℝ ↦ M j i) hmV'
      have hvji := congrArg (fun M : Matrix n m ℝ ↦ M j i) hpV'
      simp only [fullAdamWDeltaStepWith, Matrix.transpose_apply] at hmji hvji
      simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        hstep, hmji, hvji]
    change W₀ + (1 - lam * lr_t) • (stF.W - W₀) - stL.U * (lr_t • scaledGradU _ stL.U)ᵀ = _
    rw [hdirV, Matrix.transpose_smul, Matrix.mul_smul]
    change W₀ + (1 - lam * lr_t) • (stF.W - W₀) - lr_t • (stL.U * (scaledGradV _ stL.U)ᵀ) = _
    rw [mul_scaledGradV_transpose, hprojU, Matrix.one_mul]
  · dsimp only [loftAdamWStepWith]
    simp only [hb, ite_true]
    refine ⟨by simp [fullAdamWDeltaStepWith, hstep], hW₀, ?_, hmU', hmV', hpU', hpV'⟩
    dsimp only [fullAdamWDeltaStepWith]
    rw [weightDecay_lora_step_U, hdecay]
    have hdirU :
        (Matrix.of fun i j ↦ dirFn
          (((1 - cfg.beta1 ^ (stL.step + 1))⁻¹ •
            (loftFirstMomStep cfg.beta1 stL.mU stL.Vprev stL.V g * stL.Vᵀ)) i j)
          (((1 - cfg.beta2 ^ (stL.step + 1))⁻¹ •
            (loftSecondMomStep cfg.beta2 stL.pU stL.Vprev stL.V g *
              stL.Vᵀ.khatriRao stL.Vᵀ)) i j)) =
          Matrix.of fun i j ↦ dirFn
            (((1 - cfg.beta1 ^ (stF.step + 1))⁻¹ •
              (cfg.beta1 • stF.m + (1 - cfg.beta1) • g)) i j)
            (((1 - cfg.beta2 ^ (stF.step + 1))⁻¹ •
              (cfg.beta2 • stF.v + (1 - cfg.beta2) • (g ⊙ g))) i j) := by
      ext i j
      have hmij := congrArg (fun M : Matrix m n ℝ ↦ M i j) hmU'
      have hvij := congrArg (fun M : Matrix m n ℝ ↦ M i j) hpU'
      simp only [fullAdamWDeltaStepWith] at hmij hvij
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hstep, hmij, hvij]
    rw [hdirU, Matrix.smul_mul, scaledGradU_mul_transpose, hprojV, Matrix.mul_one]

/-- Single-step invariant preservation against standard full-weight AdamW (`fullAdamWStepWith`):
holds whenever `W₀ = 0 ∨ lam = 0` and both `stL.U` and `stL.V` have full row rank (when
`W₀ ≠ 0 ∧ lam ≠ 0`, `fullAdamWStepWith` decays `W₀`, unlike Algorithm 1). -/
theorem loftAdamWStepWith_recovers_fullAdamWStepWith {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams)
    (lam lr_t : ℝ) (W₀ : Matrix m n ℝ) (stL : LoFTAdamWState m n r) (stF : FullAdamWState m n)
    (g : Matrix m n ℝ) (hW₀_lam : W₀ = 0 ∨ lam = 0)
    (hstep : stL.step = stF.step) (hW₀ : stL.W₀ = W₀)
    (hW : stL.W₀ + stL.U * stL.Vᵀ = stF.W)
    (hmU : stL.mU * stL.Vprevᵀ = stF.m) (hmV : stL.mV * stL.Uprevᵀ = stF.mᵀ)
    (hpU : stL.pU * stL.Vprevᵀ.khatriRao stL.Vprevᵀ = stF.v)
    (hpV : stL.pV * stL.Uprevᵀ.khatriRao stL.Uprevᵀ = stF.vᵀ)
    (hU : Function.Injective stL.U.vecMul) (hV : Function.Injective stL.V.vecMul) :
    let stL' := loftAdamWStepWith dirFn cfg lam lr_t stL g
    let stF' := fullAdamWStepWith dirFn cfg lam lr_t stF g
    stL'.step = stF'.step ∧ stL'.W₀ = W₀ ∧ stL'.W₀ + stL'.U * stL'.Vᵀ = stF'.W ∧
      stL'.mU * stL'.Vprevᵀ = stF'.m ∧ stL'.mV * stL'.Uprevᵀ = stF'.mᵀ ∧
      stL'.pU * stL'.Vprevᵀ.khatriRao stL'.Vprevᵀ = stF'.v ∧
      stL'.pV * stL'.Uprevᵀ.khatriRao stL'.Uprevᵀ = stF'.vᵀ := by
  have h := loftAdamWStepWith_recovers_fullAdamWDeltaStepWith dirFn cfg lam lr_t W₀ stL stF g
    hstep hW₀ hW hmU hmV hpU hpV hU hV
  rwa [fullAdamWDeltaStepWith_eq_fullAdamWStepWith dirFn cfg lam lr_t W₀ stF g hW₀_lam] at h

/-- **Unconditional Full-Rank LoFT-AdamW Recovery vs. Offset-Decayed AdamW (Section 2.4 &
Algorithm 1)**: for arbitrary `W₀`, weight decay `lam`, entrywise step direction `dirFn`,
learning-rate schedule `η`, gradient oracle `grad`, and step `k : ℕ`, if every LoFT factor pair
along `0 ≤ j < k` maintains full row rank (`Function.Injective U_j.vecMul ∧ Function.Injective
V_j.vecMul`), then `k` steps of alternating LoFT-AdamW recover `fullAdamWDeltaRolloutWith`
identically (agreeing with `fullAdamWRolloutWith` whenever `W₀ = 0 ∨ lam = 0`). -/
theorem loftAdamWRolloutWith_recovers_fullAdamWDeltaRolloutWith {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams)
    (lam : ℝ) (η : ℕ → ℝ) (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ)
    (W₀ : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (updateU : Bool) (k : ℕ)
    (hFullRank : ∀ j < k,
      let sj := loftAdamWRolloutWith dirFn cfg lam η grad j (LoFTAdamWState.init W₀ U₀ V₀ updateU)
      Function.Injective sj.U.vecMul ∧ Function.Injective sj.V.vecMul) :
    let stL := loftAdamWRolloutWith dirFn cfg lam η grad k (LoFTAdamWState.init W₀ U₀ V₀ updateU)
    let stF :=
      fullAdamWDeltaRolloutWith dirFn cfg lam η grad W₀ k (FullAdamWState.init (W₀ + U₀ * V₀ᵀ))
    stL.step = stF.step ∧ stL.W₀ = W₀ ∧ stL.W₀ + stL.U * stL.Vᵀ = stF.W ∧
      stL.mU * stL.Vprevᵀ = stF.m ∧ stL.mV * stL.Uprevᵀ = stF.mᵀ ∧
      stL.pU * stL.Vprevᵀ.khatriRao stL.Vprevᵀ = stF.v ∧
      stL.pV * stL.Uprevᵀ.khatriRao stL.Uprevᵀ = stF.vᵀ := by
  induction k with
  | zero =>
    simp [LoFTAdamWState.init, FullAdamWState.init]
  | succ k ih =>
    have hprev := ih fun j hj ↦ hFullRank j (Nat.lt_succ_of_lt hj)
    have hrank := hFullRank k (Nat.lt_succ_self k)
    obtain ⟨hstep, hW₀, hW, hmU, hmV, hpU, hpV⟩ := hprev
    rw [loftAdamWRolloutWith_succ, fullAdamWDeltaRolloutWith_succ]
    dsimp only
    rw [hstep, hW]
    exact loftAdamWStepWith_recovers_fullAdamWDeltaStepWith dirFn cfg lam _ W₀ _ _ _
      hstep hW₀ hW hmU hmV hpU hpV hrank.1 hrank.2

/-- **General parametric Full-Rank LoFT-AdamW Recovery Theorem (Section 2.4 & Algorithm 1)**:
for any entrywise step direction `dirFn`, learning-rate schedule `η`, gradient oracle `grad`,
and step `k : ℕ`, if `W₀ = 0 ∨ lam = 0` (necessary because Algorithm 1 leaves `W₀` undecayed
while standard decoupled AdamW decays `W = W₀ + U Vᵀ`; see `erratum_alg1_weightDecay_pretrained`
and the unconditional offset-decay theorem
`loftAdamWRolloutWith_recovers_fullAdamWDeltaRolloutWith`) and every LoFT factor pair along
`0 ≤ j < k` maintains full row rank, then `k` steps of alternating LoFT-AdamW recover
full-finetuning AdamW exactly. -/
theorem loftAdamWRolloutWith_recovers_fullAdamWRolloutWith {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (dirFn : ℝ → ℝ → ℝ) (cfg : Optimization.AdamParams)
    (lam : ℝ) (η : ℕ → ℝ) (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ)
    (W₀ : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (updateU : Bool)
    (hW₀_lam : W₀ = 0 ∨ lam = 0) (k : ℕ)
    (hFullRank : ∀ j < k,
      let sj := loftAdamWRolloutWith dirFn cfg lam η grad j (LoFTAdamWState.init W₀ U₀ V₀ updateU)
      Function.Injective sj.U.vecMul ∧ Function.Injective sj.V.vecMul) :
    let stL := loftAdamWRolloutWith dirFn cfg lam η grad k (LoFTAdamWState.init W₀ U₀ V₀ updateU)
    let stF := fullAdamWRolloutWith dirFn cfg lam η grad k (FullAdamWState.init (W₀ + U₀ * V₀ᵀ))
    stL.step = stF.step ∧ stL.W₀ = W₀ ∧ stL.W₀ + stL.U * stL.Vᵀ = stF.W ∧
      stL.mU * stL.Vprevᵀ = stF.m ∧ stL.mV * stL.Uprevᵀ = stF.mᵀ ∧
      stL.pU * stL.Vprevᵀ.khatriRao stL.Vprevᵀ = stF.v ∧
      stL.pV * stL.Uprevᵀ.khatriRao stL.Uprevᵀ = stF.vᵀ := by
  have h := loftAdamWRolloutWith_recovers_fullAdamWDeltaRolloutWith
    dirFn cfg lam η grad W₀ U₀ V₀ updateU k hFullRank
  rwa [fullAdamWDeltaRolloutWith_eq_fullAdamWRolloutWith dirFn cfg lam η grad W₀ hW₀_lam k
    (FullAdamWState.init (W₀ + U₀ * V₀ᵀ))] at h

/-- **Full-Rank Recovery Theorem for Algorithm 1 (`√(v̂ + ε)` denominator)**: alternating
`loftAdamWRollout` recovers `fullAdamWRollout` whenever `W₀ = 0 ∨ lam = 0` and all intermediate
factors `U_j, V_j` (`j < k`) have full row rank. -/
theorem loftAdamWRollout_recovers_fullAdamWRollout {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (cfg : Optimization.AdamParams)
    (lam : ℝ) (η : ℕ → ℝ) (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ)
    (W₀ : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (updateU : Bool)
    (hW₀_lam : W₀ = 0 ∨ lam = 0) (k : ℕ)
    (hFullRank : ∀ j < k,
      let sj := loftAdamWRollout cfg lam η grad j (LoFTAdamWState.init W₀ U₀ V₀ updateU)
      Function.Injective sj.U.vecMul ∧ Function.Injective sj.V.vecMul) :
    let stL := loftAdamWRollout cfg lam η grad k (LoFTAdamWState.init W₀ U₀ V₀ updateU)
    let stF := fullAdamWRollout cfg lam η grad k (FullAdamWState.init (W₀ + U₀ * V₀ᵀ))
    stL.step = stF.step ∧ stL.W₀ = W₀ ∧ stL.W₀ + stL.U * stL.Vᵀ = stF.W ∧
      stL.mU * stL.Vprevᵀ = stF.m ∧ stL.mV * stL.Uprevᵀ = stF.mᵀ ∧
      stL.pU * stL.Vprevᵀ.khatriRao stL.Vprevᵀ = stF.v ∧
      stL.pV * stL.Uprevᵀ.khatriRao stL.Uprevᵀ = stF.vᵀ :=
  loftAdamWRolloutWith_recovers_fullAdamWRolloutWith
    (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam η grad W₀ U₀ V₀ updateU hW₀_lam k hFullRank

/-- **Full-Rank Recovery Theorem for `eq:adam_ideal_lora` (`iclr2026_conference.tex:263`,
`√v̂ + ε` denominator)**: alternating `loftAdamWRolloutWith` with `√v̂ + ε` recovers
`fullAdamWRolloutWith` whenever `W₀ = 0 ∨ lam = 0` and all intermediate factors `U_j, V_j`
(`j < k`) have full row rank. -/
theorem loftAdamWRolloutSqrtAdd_recovers_fullAdamWRolloutSqrtAdd {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (cfg : Optimization.AdamParams)
    (lam : ℝ) (η : ℕ → ℝ) (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ)
    (W₀ : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (updateU : Bool)
    (hW₀_lam : W₀ = 0 ∨ lam = 0) (k : ℕ)
    (hFullRank : ∀ j < k,
      let sj := loftAdamWRolloutWith (fun a b ↦ a / (Real.sqrt b + cfg.eps))
        cfg lam η grad j (LoFTAdamWState.init W₀ U₀ V₀ updateU)
      Function.Injective sj.U.vecMul ∧ Function.Injective sj.V.vecMul) :
    let stL := loftAdamWRolloutWith (fun a b ↦ a / (Real.sqrt b + cfg.eps))
      cfg lam η grad k (LoFTAdamWState.init W₀ U₀ V₀ updateU)
    let stF := fullAdamWRolloutWith (fun a b ↦ a / (Real.sqrt b + cfg.eps))
      cfg lam η grad k (FullAdamWState.init (W₀ + U₀ * V₀ᵀ))
    stL.step = stF.step ∧ stL.W₀ = W₀ ∧ stL.W₀ + stL.U * stL.Vᵀ = stF.W ∧
      stL.mU * stL.Vprevᵀ = stF.m ∧ stL.mV * stL.Uprevᵀ = stF.mᵀ ∧
      stL.pU * stL.Vprevᵀ.khatriRao stL.Vprevᵀ = stF.v ∧
      stL.pV * stL.Uprevᵀ.khatriRao stL.Uprevᵀ = stF.vᵀ :=
  loftAdamWRolloutWith_recovers_fullAdamWRolloutWith
    (fun a b ↦ a / (Real.sqrt b + cfg.eps)) cfg lam η grad W₀ U₀ V₀ updateU hW₀_lam k hFullRank

/-- Entrywise nonnegativity of the second moment `v` along `fullAdamWRolloutWith` whenever
`0 ≤ cfg.beta2 ≤ 1`. -/
theorem fullAdamWRolloutWith_v_nonneg {m n : Type*} (dirFn : ℝ → ℝ → ℝ)
    (cfg : Optimization.AdamParams) (lam : ℝ) (η : ℕ → ℝ)
    (grad : ℕ → Matrix m n ℝ → Matrix m n ℝ) (W₀ : Matrix m n ℝ)
    (hβ₂_0 : 0 ≤ cfg.beta2) (hβ₂_1 : cfg.beta2 ≤ 1) (k : ℕ) (i : m) (j : n) :
    0 ≤ (fullAdamWRolloutWith dirFn cfg lam η grad k (FullAdamWState.init W₀)).v i j := by
  induction k with
  | zero => simp [FullAdamWState.init]
  | succ k ih =>
    rw [fullAdamWRolloutWith_succ]
    dsimp only [fullAdamWStepWith]
    exact add_nonneg (mul_nonneg hβ₂_0 ih) (mul_nonneg (sub_nonneg.mpr hβ₂_1) (mul_self_nonneg _))

/-- Whenever `Fintype.card m ≤ Fintype.card r` (in particular when `r = max m n`), there exists a
matrix `A : Matrix m r ℝ` with full row rank (`Function.Injective A.vecMul`). -/
theorem exists_vecMul_injective_of_card_le {m r : Type*} [Fintype m] [Fintype r]
    (hcard : Fintype.card m ≤ Fintype.card r) :
    ∃ A : Matrix m r ℝ, Function.Injective A.vecMul := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let A : Matrix m r ℝ := Matrix.of fun i j ↦ if f i = j then 1 else 0
  refine ⟨A, fun x y hxy ↦ funext fun i ↦ ?_⟩
  have hi := congrFun hxy (f i)
  simpa [A, Matrix.vecMul, dotProduct, f.injective.eq_iff] using hi

end LoFTAdamW

/-! ### 5. Concrete `Fin 2 × Fin 2` full-rank non-vacuity witness -/

section Witness

private lemma diag_vecMul_injective_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h00 : M 0 0 ≠ 0) (h11 : M 1 1 ≠ 0) :
    Function.Injective M.vecMul := by
  intro x y hxy
  have e0 := congrFun hxy 0
  have e1 := congrFun hxy 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01, h10, mul_zero, add_zero,
    zero_add] at e0 e1
  ext i
  fin_cases i
  · exact mul_right_cancel₀ h00 e0
  · exact mul_right_cancel₀ h11 e1

/-- **Concrete `Fin 2 × Fin 2` full-rank non-vacuity witness**: starting from
`LoFTAdamWState.init 0 1 1` with `Optimization.adamDefaultParams`, nontrivial weight decay
`lam = 1 / 100`, and gradient `![![1, 0], ![0, 2]]`, both `U_j` and `V_j` maintain full row rank
for `j < 2`, both the step-1 (`V`-update) and step-2 (`U`-update with nontrivial calibration)
iterates recover `fullAdamWRollout` identically, and the reconstructed matrix moves strictly away
from `1`. -/
theorem loftAdamW_fullRank_fin_two_witness :
    let cfg := Optimization.adamDefaultParams
    let lam : ℝ := 1 / 100
    let η : ℕ → ℝ := fun _ ↦ cfg.lr
    let grad : ℕ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ ↦ Matrix.of ![![1, 0], ![0, 2]]
    let stL₀ := LoFTAdamWState.init (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    let stF₀ := FullAdamWState.init (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∀ j < 2,
      Function.Injective (loftAdamWRollout cfg lam η grad j stL₀).U.vecMul ∧
      Function.Injective (loftAdamWRollout cfg lam η grad j stL₀).V.vecMul) ∧
      (loftAdamWRollout cfg lam η grad 1 stL₀).U *
        (loftAdamWRollout cfg lam η grad 1 stL₀).Vᵀ =
          (fullAdamWRollout cfg lam η grad 1 stF₀).W ∧
      (loftAdamWRollout cfg lam η grad 2 stL₀).U *
        (loftAdamWRollout cfg lam η grad 2 stL₀).Vᵀ =
          (fullAdamWRollout cfg lam η grad 2 stF₀).W ∧
      (loftAdamWRollout cfg lam η grad 2 stL₀).mU *
        (loftAdamWRollout cfg lam η grad 2 stL₀).Vprevᵀ =
          (fullAdamWRollout cfg lam η grad 2 stF₀).m ∧
      (loftAdamWRollout cfg lam η grad 2 stL₀).pU *
        (loftAdamWRollout cfg lam η grad 2 stL₀).Vprevᵀ.khatriRao
          (loftAdamWRollout cfg lam η grad 2 stL₀).Vprevᵀ =
          (fullAdamWRollout cfg lam η grad 2 stF₀).v ∧
      (loftAdamWRollout cfg lam η grad 2 stL₀).U *
        (loftAdamWRollout cfg lam η grad 2 stL₀).Vᵀ ≠ 1 := by
  intro cfg lam η grad stL₀ stF₀
  have h1_inj : Function.Injective (1 : Matrix (Fin 2) (Fin 2) ℝ).vecMul := by
    intro x y hxy
    simpa using hxy
  have h0_inj : ∀ j < 1,
      Function.Injective (loftAdamWRollout cfg lam η grad j stL₀).U.vecMul ∧
      Function.Injective (loftAdamWRollout cfg lam η grad j stL₀).V.vecMul := by
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact ⟨h1_inj, h1_inj⟩
  have hrec1 := loftAdamWRollout_recovers_fullAdamWRollout cfg lam η grad 0 1 1 false
    (Or.inl rfl) 1 h0_inj
  have hstF₀_eq : FullAdamWState.init ((0 : Matrix (Fin 2) (Fin 2) ℝ) + 1 * 1ᵀ) = stF₀ := by
    simp [stF₀]
  rw [hstF₀_eq] at hrec1
  obtain ⟨_, hW₀1, hW1, _, _, _, _⟩ := hrec1
  have hU1 : (loftAdamWRollout cfg lam η grad 1 stL₀).U = 1 := rfl
  have hV1_eq : (loftAdamWRollout cfg lam η grad 1 stL₀).V =
      (fullAdamWRollout cfg lam η grad 1 stF₀).Wᵀ := by
    have h := congrArg Matrix.transpose hW1
    simpa [stL₀, hW₀1, hU1] using h
  have hs0 : Real.sqrt ((1 : ℝ) + 1 / 100000000) ≥ 1 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs1 : Real.sqrt ((4 : ℝ) + 1 / 100000000) ≥ 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs0_pos : 0 < Real.sqrt ((1 : ℝ) + 1 / 100000000) := lt_of_lt_of_le zero_lt_one hs0
  have hs1_pos : 0 < Real.sqrt ((4 : ℝ) + 1 / 100000000) := lt_of_lt_of_le (by norm_num) hs1
  have hF1_01 : (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 1 = 0 := by
    dsimp only [fullAdamWRollout, fullAdamWRolloutWith, fullAdamWStepWith, FullAdamWState.init,
      stF₀, cfg, lam, η, grad]
    simp
  have hF1_10 : (fullAdamWRollout cfg lam η grad 1 stF₀).W 1 0 = 0 := by
    dsimp only [fullAdamWRollout, fullAdamWRolloutWith, fullAdamWStepWith, FullAdamWState.init,
      stF₀, cfg, lam, η, grad]
    simp
  have hF1_00_val : (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 0 =
      (1 - (1 / 100 : ℝ) * (1 / 1000)) -
        (1 / 1000) * (1 / Real.sqrt ((1 : ℝ) + 1 / 100000000)) := by
    dsimp only [fullAdamWRollout, fullAdamWRolloutWith, fullAdamWStepWith, FullAdamWState.init,
      stF₀, cfg, lam, η, grad]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.add_apply, Matrix.hadamard_apply, Matrix.one_apply_eq, Matrix.zero_apply,
      Optimization.adamDefaultParams_beta1, Optimization.adamDefaultParams_beta2,
      Optimization.adamDefaultParams_lr, Optimization.adamDefaultParams_eps]
    congr 1
    · norm_num
    · congr 1
      congr 1
      · norm_num
      · congr 1
        norm_num
  have hF1_11_val : (fullAdamWRollout cfg lam η grad 1 stF₀).W 1 1 =
      (1 - (1 / 100 : ℝ) * (1 / 1000)) -
        (1 / 1000) * (2 / Real.sqrt ((4 : ℝ) + 1 / 100000000)) := by
    dsimp only [fullAdamWRollout, fullAdamWRolloutWith, fullAdamWStepWith, FullAdamWState.init,
      stF₀, cfg, lam, η, grad]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.add_apply, Matrix.hadamard_apply, Matrix.one_apply_eq, Matrix.zero_apply,
      Optimization.adamDefaultParams_beta1, Optimization.adamDefaultParams_beta2,
      Optimization.adamDefaultParams_lr, Optimization.adamDefaultParams_eps]
    congr 1
    · norm_num
    · congr 1
      congr 1
      · norm_num
      · congr 1
        norm_num
  have hinv0_le : (1 : ℝ) / Real.sqrt ((1 : ℝ) + 1 / 100000000) ≤ 1 :=
    (div_le_one hs0_pos).mpr hs0
  have hinv1_le : (2 : ℝ) / Real.sqrt ((4 : ℝ) + 1 / 100000000) ≤ 1 :=
    (div_le_one hs1_pos).mpr hs1
  have hF1_00_pos : 0 < (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 0 := by linarith
  have hF1_11_pos : 0 < (fullAdamWRollout cfg lam η grad 1 stF₀).W 1 1 := by linarith
  have hF1_00_lt : (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 0 < 1 := by
    have hpos_term : 0 < (1 / 1000 : ℝ) * (1 / Real.sqrt ((1 : ℝ) + 1 / 100000000)) :=
      mul_pos (by norm_num) (div_pos zero_lt_one hs0_pos)
    linarith
  have hV1_inj : Function.Injective (loftAdamWRollout cfg lam η grad 1 stL₀).V.vecMul := by
    rw [hV1_eq]
    exact diag_vecMul_injective_fin_two (by simpa using hF1_10) (by simpa using hF1_01)
      (by simpa using hF1_00_pos.ne') (by simpa using hF1_11_pos.ne')
  have h2_inj : ∀ j < 2,
      Function.Injective (loftAdamWRollout cfg lam η grad j stL₀).U.vecMul ∧
      Function.Injective (loftAdamWRollout cfg lam η grad j stL₀).V.vecMul := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj1 | rfl
    · exact h0_inj j hj1
    · rw [hU1]; exact ⟨h1_inj, hV1_inj⟩
  have hrec2 := loftAdamWRollout_recovers_fullAdamWRollout cfg lam η grad 0 1 1 false
    (Or.inl rfl) 2 h2_inj
  rw [hstF₀_eq] at hrec2
  obtain ⟨_, hW₀2, hW2, hm2, _, hp2, _⟩ := hrec2
  have hW1' : (loftAdamWRollout cfg lam η grad 1 stL₀).U *
      (loftAdamWRollout cfg lam η grad 1 stL₀).Vᵀ =
      (fullAdamWRollout cfg lam η grad 1 stF₀).W := by
    simpa [hW₀1] using hW1
  have hW2' : (loftAdamWRollout cfg lam η grad 2 stL₀).U *
      (loftAdamWRollout cfg lam η grad 2 stL₀).Vᵀ =
      (fullAdamWRollout cfg lam η grad 2 stF₀).W := by
    simpa [hW₀2] using hW2
  have hF2_ne : (fullAdamWRollout cfg lam η grad 2 stF₀).W ≠ 1 := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    have hm1_00 : (fullAdamWRollout cfg lam η grad 1 stF₀).m 0 0 = 1 / 10 := by
      dsimp only [fullAdamWRollout, fullAdamWRolloutWith, fullAdamWStepWith, FullAdamWState.init,
        stF₀, cfg, grad]
      norm_num [Optimization.adamDefaultParams_beta1]
    have hm2_00 :
        ((1 - cfg.beta1 ^ 2)⁻¹ *
          (cfg.beta1 * (fullAdamWRollout cfg lam η grad 1 stF₀).m 0 0 +
            (1 - cfg.beta1) * 1)) = 1 := by
      rw [hm1_00, Optimization.adamDefaultParams_beta1]
      norm_num
    have hF2_00_lt : (fullAdamWRollout cfg lam η grad 2 stF₀).W 0 0 < 1 := by
      have hv2_nonneg : 0 ≤ (fullAdamWRollout cfg lam η grad 2 stF₀).v 0 0 :=
        fullAdamWRolloutWith_v_nonneg _ cfg lam η grad 1 (by norm_num [cfg])
          (by norm_num [cfg]) 2 0 0
      have hstep2_00 :
          (fullAdamWRollout cfg lam η grad 2 stF₀).W 0 0 =
            (1 - lam * cfg.lr) * (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 0 -
              cfg.lr * (1 / Real.sqrt
                ((1 - cfg.beta2 ^ 2)⁻¹ * (fullAdamWRollout cfg lam η grad 2 stF₀).v 0 0 +
                  cfg.eps)) := by
        rw [fullAdamWRollout, fullAdamWRolloutWith_succ]
        dsimp only [fullAdamWStepWith]
        have hstep1 : (fullAdamWRolloutWith (fun a b ↦ a / Real.sqrt (b + cfg.eps))
            cfg lam η grad 1 stF₀).step = 1 := rfl
        rw [hstep1]
        have hnum : (1 - cfg.beta1 ^ (1 + 1))⁻¹ *
            (cfg.beta1 * (fullAdamWRolloutWith (fun a b ↦ a / Real.sqrt (b + cfg.eps))
              cfg lam η grad 1 stF₀).m 0 0 +
              (1 - cfg.beta1) * (grad 1 (fullAdamWRolloutWith
                (fun a b ↦ a / Real.sqrt (b + cfg.eps)) cfg lam η grad 1 stF₀).W) 0 0) = 1 := by
          simpa [fullAdamWRollout, grad] using hm2_00
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, η]
        rw [hnum]
        rfl
      have hden2_pos : 0 < Real.sqrt ((1 - cfg.beta2 ^ 2)⁻¹ *
          (fullAdamWRollout cfg lam η grad 2 stF₀).v 0 0 + cfg.eps) := by
        refine Real.sqrt_pos.mpr ?_
        have h2 : 0 < (1 - cfg.beta2 ^ 2)⁻¹ := by norm_num [cfg]
        have heps : 0 < cfg.eps := by norm_num [cfg]
        nlinarith
      have hterm2_pos : 0 < cfg.lr * (1 / Real.sqrt ((1 - cfg.beta2 ^ 2)⁻¹ *
          (fullAdamWRollout cfg lam η grad 2 stF₀).v 0 0 + cfg.eps)) :=
        mul_pos (by norm_num [cfg]) (div_pos zero_lt_one hden2_pos)
      have hdecay_le : (1 - lam * cfg.lr) * (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 0 ≤
          (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 0 :=
        mul_le_of_le_one_left hF1_00_pos.le (by norm_num [lam, cfg])
      rw [hstep2_00]
      calc (1 - lam * cfg.lr) * (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 0 -
            cfg.lr * (1 / Real.sqrt ((1 - cfg.beta2 ^ 2)⁻¹ *
              (fullAdamWRollout cfg lam η grad 2 stF₀).v 0 0 + cfg.eps))
          ≤ (fullAdamWRollout cfg lam η grad 1 stF₀).W 0 0 - 0 :=
            sub_le_sub hdecay_le hterm2_pos.le
        _ < 1 := by simpa using hF1_00_lt
    simp only [Matrix.one_apply_eq] at h00
    linarith
  refine ⟨h2_inj, hW1', hW2', hm2, hp2, ?_⟩
  rw [hW2']
  exact hF2_ne

end Witness

end Papers.arxiv_2505_21289
