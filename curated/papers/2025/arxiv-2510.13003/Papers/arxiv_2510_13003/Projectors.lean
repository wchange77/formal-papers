module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Xiaohui Xie, "OPLoRA:
   Orthogonal Projection LoRA Prevents Catastrophic Forgetting during Parameter-Efficient
   Fine-Tuning", arXiv:2510.13003 (v2), https://arxiv.org/abs/2510.13003. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Orthogonal Subspace Projectors and Subspace Alignment Metric for LoRA

Formalizes the orthogonal column projectors $Q_k = U_k U_k^\top$ and $P = I - U_k U_k^\top$,
the orthogonal decomposition $\Delta W = Q_k \Delta W + (I - Q_k) \Delta W$, the Frobenius
Pythagorean identity $\|\Delta W\|_F^2 = \|Q_k \Delta W\|_F^2 + \|(I - Q_k) \Delta W\|_F^2$,
and the subspace alignment metric $\rho_k = \|Q_k \Delta W\|_F^2 / \|\Delta W\|_F^2 \in [0, 1]$
from Section 3.2 (*Understanding and Quantifying Forgetting in LoRA*) of
Yifeng Xiong and Xiaohui Xie, *OPLoRA: Orthogonal Projection LoRA Prevents Catastrophic
Forgetting during Parameter-Efficient Fine-Tuning* (`arXiv:2510.13003v2`).

## Main declarations

- `Papers.«arxiv-2510.13003».colProjector`: orthogonal projector $Q_k = U_k U_k^\top$.
- `Papers.«arxiv-2510.13003».orthComplementProjector`: complementary projector
  $P = I - U_k U_k^\top$.
- `Papers.«arxiv-2510.13003».colProjector_idempotent`,
  `Papers.«arxiv-2510.13003».orthComplementProjector_idempotent`: symmetry and idempotence
  of $Q_k$ and $P$.
- `Papers.«arxiv-2510.13003».update_orth_decomp`,
  `Papers.«arxiv-2510.13003».frobenius_inner_colProjector_orthComplement`,
  `Papers.«arxiv-2510.13003».frobenius_norm_sq_decomp`: orthogonal decomposition and Frobenius
  Pythagorean identity.
- `Papers.«arxiv-2510.13003».subspaceAlignment`,
  `Papers.«arxiv-2510.13003».subspaceAlignment_nonneg`,
  `Papers.«arxiv-2510.13003».subspaceAlignment_le_one`,
  `Papers.«arxiv-2510.13003».subspaceAlignment_eq_zero_iff`,
  `Papers.«arxiv-2510.13003».subspaceAlignment_eq_one_iff`: subspace interference metric
  $\rho_k \in [0, 1]$ and its extremal characterizations.

## Source correspondence

- `arXiv:2510.13003v2`, Section 3.2 (*Understanding and Quantifying Forgetting in LoRA*,
  Eqs. (3)–(5)) and Section 3.3 (*Preserving Pre-trained Knowledge via Orthogonal Projection*,
  Eqs. (6)–(7)):
  - Eqs. (3)–(4): `colProjector`, `orthComplementProjector`, `update_orth_decomp`,
    `frobenius_norm_sq_decomp`.
  - Eq. (5): `subspaceAlignment`, `subspaceAlignment_nonneg`, `subspaceAlignment_le_one`,
    `subspaceAlignment_eq_zero_iff`, `subspaceAlignment_eq_one_iff`.
  - Eqs. (6)–(7): `orthComplementProjector_idempotent`, `orthComplementProjector_mul_self`.
-/

@[expose] public section

namespace Papers.arxiv_2510_13003

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Orthogonal Column Projectors -/

section ProjectorsBasic

variable {m κ : Type*} [Fintype κ]

/-- Orthogonal projector $Q_k = U_k U_k^\top \in \mathbb{R}^{m \times m}$ onto the column space
of $U_k \in \mathbb{R}^{m \times \kappa}$. -/
def colProjector (U : Matrix m κ ℝ) : Matrix m m ℝ :=
  U * Uᵀ

/-- Definitional expansion of `colProjector`. -/
theorem colProjector_def (U : Matrix m κ ℝ) :
    colProjector U = U * Uᵀ := rfl

@[simp]
theorem colProjector_transpose (U : Matrix m κ ℝ) :
    (colProjector U)ᵀ = colProjector U := by
  simp [colProjector_def, Matrix.transpose_mul]

/-- Orthogonal projector $P = I - U_k U_k^\top \in \mathbb{R}^{m \times m}$ onto the orthogonal
complement of the column space of $U_k \in \mathbb{R}^{m \times \kappa}$. -/
def orthComplementProjector [DecidableEq m] (U : Matrix m κ ℝ) : Matrix m m ℝ :=
  1 - colProjector U

/-- Definitional expansion of `orthComplementProjector`. -/
theorem orthComplementProjector_def [DecidableEq m] (U : Matrix m κ ℝ) :
    orthComplementProjector U = 1 - U * Uᵀ := rfl

@[simp]
theorem colProjector_add_orthComplementProjector [DecidableEq m] (U : Matrix m κ ℝ) :
    colProjector U + orthComplementProjector U = 1 :=
  add_sub_cancel _ _

@[simp]
theorem orthComplementProjector_add_colProjector [DecidableEq m] (U : Matrix m κ ℝ) :
    orthComplementProjector U + colProjector U = 1 :=
  sub_add_cancel _ _

@[simp]
theorem orthComplementProjector_transpose [DecidableEq m] (U : Matrix m κ ℝ) :
    (orthComplementProjector U)ᵀ = orthComplementProjector U := by
  simp [orthComplementProjector_def, Matrix.transpose_mul]

end ProjectorsBasic

section ProjectorsOrthonormal

variable {m κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]

/-- When $U$ has orthonormal columns ($U^\top U = I$), $Q_k = U U^\top$ is idempotent. -/
theorem colProjector_idempotent {U : Matrix m κ ℝ} (hU : U.IsOrthonormalCols) :
    colProjector U * colProjector U = colProjector U := by
  have hgram : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  calc
    colProjector U * colProjector U = (U * Uᵀ) * (U * Uᵀ) := rfl
    _ = U * ((Uᵀ * U) * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hgram, Matrix.one_mul]
    _ = colProjector U := rfl

/-- Left action of $Q_k$ fixes $U$: $Q_k U = U$. -/
theorem colProjector_mul_self {U : Matrix m κ ℝ} (hU : U.IsOrthonormalCols) :
    colProjector U * U = U := by
  have hgram : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  calc
    colProjector U * U = U * (Uᵀ * U) := by simp only [colProjector_def, Matrix.mul_assoc]
    _ = U := by rw [hgram, Matrix.mul_one]

/-- Right action of $Q_k$ fixes $U^\top$: $U^\top Q_k = U^\top$. -/
theorem transpose_mul_colProjector {U : Matrix m κ ℝ} (hU : U.IsOrthonormalCols) :
    Uᵀ * colProjector U = Uᵀ := by
  have hgram : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  calc
    Uᵀ * colProjector U = (Uᵀ * U) * Uᵀ := by simp only [colProjector_def, Matrix.mul_assoc]
    _ = Uᵀ := by rw [hgram, Matrix.one_mul]

/-- When $U$ has orthonormal columns ($U^\top U = I$), $P = I - U U^\top$ is idempotent. -/
theorem orthComplementProjector_idempotent [DecidableEq m] {U : Matrix m κ ℝ}
    (hU : U.IsOrthonormalCols) :
    orthComplementProjector U * orthComplementProjector U = orthComplementProjector U := by
  have hQ : colProjector U * colProjector U = colProjector U := colProjector_idempotent hU
  calc
    orthComplementProjector U * orthComplementProjector U
        = (1 - colProjector U) * (1 - colProjector U) := rfl
    _ = 1 - colProjector U - colProjector U + colProjector U * colProjector U := by
          noncomm_ring
    _ = 1 - colProjector U := by rw [hQ, sub_add_cancel]
    _ = orthComplementProjector U := rfl

/-- Mutual annihilation $Q_k P = 0$ for orthonormal columns $U$. -/
theorem colProjector_mul_orthComplementProjector [DecidableEq m] {U : Matrix m κ ℝ}
    (hU : U.IsOrthonormalCols) :
    colProjector U * orthComplementProjector U = 0 := by
  rw [orthComplementProjector_def, ← colProjector_def, Matrix.mul_sub, Matrix.mul_one,
    colProjector_idempotent hU, sub_self]

/-- Mutual annihilation $P Q_k = 0$ for orthonormal columns $U$. -/
theorem orthComplementProjector_mul_colProjector [DecidableEq m] {U : Matrix m κ ℝ}
    (hU : U.IsOrthonormalCols) :
    orthComplementProjector U * colProjector U = 0 := by
  rw [orthComplementProjector_def, ← colProjector_def, Matrix.sub_mul, Matrix.one_mul,
    colProjector_idempotent hU, sub_self]

/-- Left annihilation $P U = 0$ for orthonormal columns $U$. -/
theorem orthComplementProjector_mul_self [DecidableEq m] {U : Matrix m κ ℝ}
    (hU : U.IsOrthonormalCols) :
    orthComplementProjector U * U = 0 := by
  rw [orthComplementProjector_def, ← colProjector_def, Matrix.sub_mul, Matrix.one_mul,
    colProjector_mul_self hU, sub_self]

/-- Right annihilation $U^\top P = 0$ for orthonormal columns $U$. -/
theorem transpose_mul_orthComplementProjector [DecidableEq m] {U : Matrix m κ ℝ}
    (hU : U.IsOrthonormalCols) :
    Uᵀ * orthComplementProjector U = 0 := by
  rw [orthComplementProjector_def, ← colProjector_def, Matrix.mul_sub, Matrix.mul_one,
    transpose_mul_colProjector hU, sub_self]

end ProjectorsOrthonormal

/-! ### 2. Orthogonal Decomposition, Frobenius Pythagorean Identity, and Subspace Alignment -/

section SubspaceAlignment

/-- Orthogonal decomposition $\Delta W = Q_k \Delta W + (I - Q_k) \Delta W$ of a weight update
into its component in the column space of $U_k$ and its orthogonal complement. -/
theorem update_orth_decomp {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
    (U : Matrix m κ ℝ) (ΔW : Matrix m n ℝ) :
    ΔW = colProjector U * ΔW + orthComplementProjector U * ΔW := by
  rw [← Matrix.add_mul, colProjector_add_orthComplementProjector, Matrix.one_mul]

/-- The two components $Q_k \Delta W$ and $(I - Q_k) \Delta W$ are orthogonal in the Frobenius
inner product whenever $U$ has orthonormal columns. -/
theorem frobenius_inner_colProjector_orthComplement {m n κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype κ] [DecidableEq κ] {U : Matrix m κ ℝ}
    (hU : U.IsOrthonormalCols) (ΔW : Matrix m n ℝ) :
    ⟪colProjector U * ΔW, orthComplementProjector U * ΔW⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, colProjector_transpose]
  have hmul : ΔWᵀ * colProjector U * (orthComplementProjector U * ΔW) = 0 := by
    calc
      ΔWᵀ * colProjector U * (orthComplementProjector U * ΔW)
          = ΔWᵀ * ((colProjector U * orthComplementProjector U) * ΔW) := by
              simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [colProjector_mul_orthComplementProjector hU, Matrix.zero_mul, Matrix.mul_zero]
  rw [hmul, Matrix.trace_zero]

/-- Pythagorean identity for the Frobenius norm of a weight update:
$\|\Delta W\|_F^2 = \|Q_k \Delta W\|_F^2 + \|(I - Q_k) \Delta W\|_F^2$. -/
theorem frobenius_norm_sq_decomp {m n κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype κ] [DecidableEq κ] {U : Matrix m κ ℝ} (hU : U.IsOrthonormalCols)
    (ΔW : Matrix m n ℝ) :
    ‖ΔW‖ ^ 2 = ‖colProjector U * ΔW‖ ^ 2 + ‖orthComplementProjector U * ΔW‖ ^ 2 := by
  have horth := frobenius_inner_colProjector_orthComplement hU ΔW
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (colProjector U * ΔW) (orthComplementProjector U * ΔW) horth
  rw [← update_orth_decomp U ΔW] at hpyth
  simpa only [sq] using hpyth

/-- Subspace alignment metric $\rho_k(U_k, \Delta W) = \|Q_k \Delta W\|_F^2 / \|\Delta W\|_F^2$
quantifying the fraction of update Frobenius energy aligned with the column space of $U_k$. -/
noncomputable def subspaceAlignment {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (U : Matrix m κ ℝ) (ΔW : Matrix m n ℝ) : ℝ :=
  ‖colProjector U * ΔW‖ ^ 2 / ‖ΔW‖ ^ 2

/-- Definitional expansion of `subspaceAlignment`. -/
theorem subspaceAlignment_def {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (U : Matrix m κ ℝ) (ΔW : Matrix m n ℝ) :
    subspaceAlignment U ΔW = ‖colProjector U * ΔW‖ ^ 2 / ‖ΔW‖ ^ 2 := rfl

/-- Non-negativity $\rho_k(U_k, \Delta W) \ge 0$. -/
theorem subspaceAlignment_nonneg {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    (U : Matrix m κ ℝ) (ΔW : Matrix m n ℝ) :
    0 ≤ subspaceAlignment U ΔW := by
  rw [subspaceAlignment_def]
  positivity

/-- Upper bound $\rho_k(U_k, \Delta W) \le 1$ whenever $U_k$ has orthonormal columns. -/
theorem subspaceAlignment_le_one {m n κ : Type*} [Fintype m] [Fintype n]
    [Fintype κ] [DecidableEq κ] {U : Matrix m κ ℝ} (hU : U.IsOrthonormalCols)
    (ΔW : Matrix m n ℝ) :
    subspaceAlignment U ΔW ≤ 1 := by
  classical
  rw [subspaceAlignment_def]
  by_cases h0 : ΔW = 0
  · subst h0
    simp
  · have hnorm_pos : 0 < ‖ΔW‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    rw [div_le_one hnorm_pos, frobenius_norm_sq_decomp hU ΔW]
    linarith [sq_nonneg ‖orthComplementProjector U * ΔW‖]

/-- Characterization of zero subspace alignment ($\rho_k = 0$) for a nonzero update $\Delta W$:
$\rho_k(U_k, \Delta W) = 0 \iff Q_k \Delta W = 0$. -/
theorem subspaceAlignment_eq_zero_iff {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ]
    {U : Matrix m κ ℝ} {ΔW : Matrix m n ℝ} (hΔW : ΔW ≠ 0) :
    subspaceAlignment U ΔW = 0 ↔ colProjector U * ΔW = 0 := by
  have hnorm_ne : ‖ΔW‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hΔW)
  rw [subspaceAlignment_def, div_eq_zero_iff, or_iff_left hnorm_ne, sq_eq_zero_iff, norm_eq_zero]

/-- Characterization of maximal subspace alignment ($\rho_k = 1$) for a nonzero update $\Delta W$
when $U_k$ has orthonormal columns: $\rho_k(U_k, \Delta W) = 1 \iff (I - Q_k) \Delta W = 0$. -/
theorem subspaceAlignment_eq_one_iff {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype κ] [DecidableEq κ] {U : Matrix m κ ℝ} (hU : U.IsOrthonormalCols)
    {ΔW : Matrix m n ℝ} (hΔW : ΔW ≠ 0) :
    subspaceAlignment U ΔW = 1 ↔ orthComplementProjector U * ΔW = 0 := by
  have hnorm_ne : ‖ΔW‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hΔW)
  rw [subspaceAlignment_def, div_eq_one_iff_eq hnorm_ne, frobenius_norm_sq_decomp hU ΔW]
  constructor
  · intro h
    have hsq : ‖orthComplementProjector U * ΔW‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    simp [h]

end SubspaceAlignment

end Papers.arxiv_2510_13003
