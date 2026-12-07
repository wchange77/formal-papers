module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2607_29270.RealRep

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Moore--Penrose Pseudoinverse and Singular Value Decomposition of Split-Quaternion Matrices

This module formalizes Section 3 and Appendix A.4 of Ahmadi-Asl, Leplat, and Alkousa,
*"Iterative Methods for Computing the Moore--Penrose Inverse of Split-Quaternion Matrices with
Applications"* (`arXiv:2607.29270`):

1. **Scalar Moore--Penrose inverse (`Section 3.1`)**: `IsScalarMoorePenrose` and the three-branch
   explicit formula `scalarPinv`, compatibility with `SplitQuaternion.toRealMatrixEquiv` and
   `Matrix.pinv`, zero-divisor equivalence `normForm_eq_zero_iff_exists_mul_eq_zero`, determinant
   and `star` representation (`det_toRealMatrixEquiv_eq`, `toRealMatrixEquiv_star`), existence and
   uniqueness, and the zero-divisor example `q = 1 + j`.
2. **Matrix Moore--Penrose inverse (`Section 3.2`)**: canonical `Matrix.IsSplitQuatMoorePenrose`
   and `Matrix.splitQuatPinv` with respect to `Matrix.conjITranspose` (`H`-adjoint),
   identification `splitQuatPinv_eq_realRepInv_pinv` (`A† = σ⁻¹((A^σ)†)`), direct
   real-representation computation `direct_realRep_pinv_formula` (Algorithm 1), uniqueness
   `existsUnique_isSplitQuatMoorePenrose`, and algebraic identities (nonzero real scaling,
   `H`-unitary equivalence, and idempotency of `A * Matrix.splitQuatPinv A` and
   `Matrix.splitQuatPinv A * A`).
3. **Split-quaternion singular value decomposition**: existence of `H`-unitary matrices `U`, `V`
   and a diagonal split-quaternion matrix `S` with entries `a_i + b_i j` (`a_i ≥ 0`) such that
   `A = U * S * Matrix.conjITranspose V`, together with
   `Matrix.splitQuatPinv A = V * Matrix.splitQuatPinv S * Matrix.conjITranspose U`.
4. **Transfer of convergent real sequences**: exact Frobenius error identity
   `Matrix.splitQuatFrobNorm (realRepInv X - Matrix.splitQuatPinv A) =`
   `(√2)⁻¹ * Matrix.matrixFrobNorm (X - (realRep A).pinv)` and convergence transfer under
   `Filter.Tendsto`.

## Main declarations

* `Papers.arxiv_2607_29270.IsScalarMoorePenrose`, `Papers.arxiv_2607_29270.scalarPinv`,
  `Papers.arxiv_2607_29270.scalarPinv_of_normForm_ne_zero`,
  `Papers.arxiv_2607_29270.scalarPinv_of_normForm_eq_zero`,
  `Papers.arxiv_2607_29270.scalarPinv_zero`,
  `Papers.arxiv_2607_29270.normForm_eq_zero_iff_exists_mul_eq_zero`,
  `Papers.arxiv_2607_29270.det_toRealMatrixEquiv_eq`,
  `Papers.arxiv_2607_29270.toRealMatrixEquiv_star`,
  `Papers.arxiv_2607_29270.toRealMatrixEquiv_scalarPinv`,
  `Papers.arxiv_2607_29270.isScalarMoorePenrose_scalarPinv`,
  `Papers.arxiv_2607_29270.existsUnique_isScalarMoorePenrose`,
  `Papers.arxiv_2607_29270.eq_scalarPinv_iff`.
* `Papers.arxiv_2607_29270.one_add_j_normForm`,
  `Papers.arxiv_2607_29270.toRealMatrixEquiv_one_add_j`,
  `Papers.arxiv_2607_29270.scalarPinv_one_add_j`.
* `Papers.arxiv_2607_29270.splitQuatPinv_eq_realRepInv_pinv`,
  `Papers.arxiv_2607_29270.realRep_splitQuatPinv`,
  `Papers.arxiv_2607_29270.direct_realRep_pinv_formula`,
  `Papers.arxiv_2607_29270.existsUnique_isSplitQuatMoorePenrose`,
  `Papers.arxiv_2607_29270.splitQuatPinv_smul`,
  `Papers.arxiv_2607_29270.splitQuatPinv_unitary_mul_mul_unitary`,
  `Papers.arxiv_2607_29270.mul_splitQuatPinv_idempotent`,
  `Papers.arxiv_2607_29270.splitQuatPinv_mul_idempotent`.
* `Papers.arxiv_2607_29270.exists_splitQuaternion_svd`,
  `Papers.arxiv_2607_29270.splitQuatPinv_eq_of_svd`.
* `Papers.arxiv_2607_29270.splitQuatFrobNorm_realRepInv_sub_splitQuatPinv`,
  `Papers.arxiv_2607_29270.tendsto_realRepInv_splitQuatPinv`.

## Source correspondence

* `main_split_Q_for_proofreading.tex`:
  - `\label{eq:scalar_P1}`--`\label{eq:scalar_P4}`,
    `\label{eq:det_sigma_q}`: `IsScalarMoorePenrose`, `scalarPinv`,
    `scalarPinv_of_normForm_ne_zero`, `scalarPinv_of_normForm_eq_zero`, `scalarPinv_zero`,
    `normForm_eq_zero_iff_exists_mul_eq_zero`, `det_toRealMatrixEquiv_eq`,
    `toRealMatrixEquiv_star`, `toRealMatrixEquiv_scalarPinv`, `isScalarMoorePenrose_scalarPinv`,
    `existsUnique_isScalarMoorePenrose`, `eq_scalarPinv_iff`.
  - Example (zero divisor `q = 1 + j`): `one_add_j_normForm`, `toRealMatrixEquiv_one_add_j`,
    `scalarPinv_one_add_j`.
  - `\label{def:matrix_mp}`,
    `\label{eq:matrix_P1}`--`\label{eq:mp_commutes_sigma}`: `Matrix.IsSplitQuatMoorePenrose`,
    `Matrix.splitQuatPinv`, `splitQuatPinv_eq_realRepInv_pinv`, `realRep_splitQuatPinv`,
    `Matrix.isSplitQuatMoorePenrose_splitQuatPinv`, `existsUnique_isSplitQuatMoorePenrose`,
    `Matrix.eq_splitQuatPinv_iff`, `Matrix.mul_splitQuatPinv_mul_self`,
    `Matrix.splitQuatPinv_mul_self_mul_splitQuatPinv`, `Matrix.conjITranspose_mul_splitQuatPinv`,
    `Matrix.conjITranspose_splitQuatPinv_mul`.
  - `\label{prop:mp_basic_properties}`: `Matrix.splitQuatPinv_splitQuatPinv`,
    `Matrix.splitQuatPinv_conjITranspose`, `splitQuatPinv_smul`,
    `splitQuatPinv_unitary_mul_mul_unitary`, `mul_splitQuatPinv_idempotent`,
    `splitQuatPinv_mul_idempotent`, `Matrix.splitQuatPinv_zero`, `Matrix.splitQuatPinv_one`.
  - Split quaternion SVD (Wang et al., 2024) and remark: `exists_splitQuaternion_svd`,
    `splitQuatPinv_eq_of_svd`.
  - `\label{cor_2}`, `\label{eq:transfer_norm}`:
    `splitQuatFrobNorm_realRepInv_sub_splitQuatPinv`, `tendsto_realRepInv_splitQuatPinv`.
  - Algorithm 1: `direct_realRep_pinv_formula`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2607_29270

/-! ### 1. The Scalar Moore--Penrose Inverse -/

section ScalarMP

/-- Predicate stating that `g` is a scalar Moore--Penrose inverse of `q` in `SplitQuaternion ℝ`
with respect to the `i`-conjugation `SplitQuaternion.conjI`. -/
def IsScalarMoorePenrose (q g : SplitQuaternion ℝ) : Prop :=
  q * g * q = q ∧ g * q * g = g ∧
    SplitQuaternion.conjI (q * g) = q * g ∧ SplitQuaternion.conjI (g * q) = g * q

/-- Explicit three-branch formula for the scalar Moore--Penrose inverse `q†` in
`SplitQuaternion ℝ`:
- `(normForm (-1) 0 1 q)⁻¹ • star q` when `normForm (-1) 0 1 q ≠ 0`;
- `(2 * euclidNormSq q)⁻¹ • conjI q` when `normForm (-1) 0 1 q = 0` and `q ≠ 0`;
- `0` when `q = 0`. -/
noncomputable def scalarPinv (q : SplitQuaternion ℝ) : SplitQuaternion ℝ := by
  classical
  exact if QuaternionAlgebra.normForm (-1) 0 1 q ≠ 0 then
    (QuaternionAlgebra.normForm (-1) 0 1 q)⁻¹ • star q
  else if q ≠ 0 then
    (2 * SplitQuaternion.euclidNormSq q)⁻¹ • SplitQuaternion.conjI q
  else
    0

/-- First branch of `scalarPinv`: when `normForm (-1) 0 1 q ≠ 0`,
`scalarPinv q = (normForm (-1) 0 1 q)⁻¹ • star q`. -/
theorem scalarPinv_of_normForm_ne_zero {q : SplitQuaternion ℝ}
    (hN : QuaternionAlgebra.normForm (-1) 0 1 q ≠ 0) :
    scalarPinv q = (QuaternionAlgebra.normForm (-1) 0 1 q)⁻¹ • star q := by
  unfold scalarPinv
  split_ifs
  rfl

/-- Second branch of `scalarPinv`: when `normForm (-1) 0 1 q = 0` and `q ≠ 0`,
`scalarPinv q = (2 * euclidNormSq q)⁻¹ • conjI q`. -/
theorem scalarPinv_of_normForm_eq_zero {q : SplitQuaternion ℝ}
    (hN : QuaternionAlgebra.normForm (-1) 0 1 q = 0) (hq : q ≠ 0) :
    scalarPinv q = (2 * SplitQuaternion.euclidNormSq q)⁻¹ • SplitQuaternion.conjI q := by
  unfold scalarPinv
  simp [hN, hq]

/-- Third branch of `scalarPinv`: `scalarPinv 0 = 0`. -/
@[simp] theorem scalarPinv_zero : scalarPinv (0 : SplitQuaternion ℝ) = 0 := by
  unfold scalarPinv
  simp

private lemma isScalarMoorePenrose_iff_toRealMatrixEquiv (q g : SplitQuaternion ℝ) :
    IsScalarMoorePenrose q g ↔
      Matrix.IsMoorePenroseInverse
        (SplitQuaternion.toRealMatrixEquiv q) (SplitQuaternion.toRealMatrixEquiv g) := by
  have hinj := (SplitQuaternion.toRealMatrixEquiv (R := ℝ)).injective
  have hH (x : SplitQuaternion ℝ) :
      (SplitQuaternion.toRealMatrixEquiv x).IsHermitian ↔ SplitQuaternion.conjI x = x := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← toRealMatrixEquiv_conjI, hinj.eq_iff]
  rw [IsScalarMoorePenrose, Matrix.isMoorePenroseInverse_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [← hinj.eq_iff, map_mul, map_mul]
  · rw [← hinj.eq_iff, map_mul, map_mul]
  · rw [← map_mul, hH]
  · rw [← map_mul, hH]

private lemma mul_conjI_mul_of_normForm_eq_zero {q : SplitQuaternion ℝ}
    (hN : QuaternionAlgebra.normForm (-1) 0 1 q = 0) :
    q * SplitQuaternion.conjI q * q = (2 * SplitQuaternion.euclidNormSq q) • q := by
  rw [SplitQuaternion.normForm_apply_eq] at hN
  rw [SplitQuaternion.euclidNormSq_def]
  ext
  · simp only [SplitQuaternion.re_mul, SplitQuaternion.imI_mul, SplitQuaternion.imJ_mul,
      SplitQuaternion.imK_mul, SplitQuaternion.re_conjI, SplitQuaternion.imI_conjI,
      SplitQuaternion.imJ_conjI, SplitQuaternion.imK_conjI, QuaternionAlgebra.re_smul, smul_eq_mul]
    linear_combination -q.re * hN
  · simp only [SplitQuaternion.re_mul, SplitQuaternion.imI_mul, SplitQuaternion.imJ_mul,
      SplitQuaternion.imK_mul, SplitQuaternion.re_conjI, SplitQuaternion.imI_conjI,
      SplitQuaternion.imJ_conjI, SplitQuaternion.imK_conjI, QuaternionAlgebra.imI_smul,
      smul_eq_mul]
    linear_combination -q.imI * hN
  · simp only [SplitQuaternion.re_mul, SplitQuaternion.imI_mul, SplitQuaternion.imJ_mul,
      SplitQuaternion.imK_mul, SplitQuaternion.re_conjI, SplitQuaternion.imI_conjI,
      SplitQuaternion.imJ_conjI, SplitQuaternion.imK_conjI, QuaternionAlgebra.imJ_smul,
      smul_eq_mul]
    linear_combination q.imJ * hN
  · simp only [SplitQuaternion.re_mul, SplitQuaternion.imI_mul, SplitQuaternion.imJ_mul,
      SplitQuaternion.imK_mul, SplitQuaternion.re_conjI, SplitQuaternion.imI_conjI,
      SplitQuaternion.imJ_conjI, SplitQuaternion.imK_conjI, QuaternionAlgebra.imK_smul,
      smul_eq_mul]
    linear_combination q.imK * hN

/-- `scalarPinv q` satisfies the four scalar Penrose equations with respect to `conjI`. -/
theorem isScalarMoorePenrose_scalarPinv (q : SplitQuaternion ℝ) :
    IsScalarMoorePenrose q (scalarPinv q) := by
  unfold scalarPinv
  split_ifs with hN hq
  · have hqinv : q * ((QuaternionAlgebra.normForm (-1) 0 1 q)⁻¹ • star q) = 1 := by
      simpa only [SplitQuaternion.inv_def] using SplitQuaternion.mul_inv_self hN
    have hinvq : ((QuaternionAlgebra.normForm (-1) 0 1 q)⁻¹ • star q) * q = 1 := by
      simpa only [SplitQuaternion.inv_def] using SplitQuaternion.inv_mul_self hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hqinv, one_mul]
    · rw [hinvq, one_mul]
    · rw [hqinv, SplitQuaternion.conjI_one]
    · rw [hinvq, SplitQuaternion.conjI_one]
  · push Not at hN
    have hE : (2 * SplitQuaternion.euclidNormSq q) ≠ 0 :=
      mul_ne_zero two_ne_zero (mt SplitQuaternion.euclidNormSq_eq_zero_iff.mp hq)
    have h1 : q * SplitQuaternion.conjI q * q = (2 * SplitQuaternion.euclidNormSq q) • q :=
      mul_conjI_mul_of_normForm_eq_zero hN
    have h2 : SplitQuaternion.conjI q * q * SplitQuaternion.conjI q =
        (2 * SplitQuaternion.euclidNormSq q) • SplitQuaternion.conjI q := by
      have hconj := congrArg SplitQuaternion.conjI h1
      simpa only [SplitQuaternion.conjI_mul, SplitQuaternion.conjI_conjI,
        SplitQuaternion.conjI_smul, mul_assoc] using hconj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h1, smul_smul, inv_mul_cancel₀ hE,
        one_smul]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h2, smul_smul,
        smul_smul, mul_assoc, inv_mul_cancel₀ hE, mul_one]
    · rw [Algebra.mul_smul_comm, SplitQuaternion.conjI_smul, SplitQuaternion.conjI_mul,
        SplitQuaternion.conjI_conjI]
    · rw [Algebra.smul_mul_assoc, SplitQuaternion.conjI_smul, SplitQuaternion.conjI_mul,
        SplitQuaternion.conjI_conjI]
  · push Not at hq
    subst hq
    simp [IsScalarMoorePenrose]

/-- The real `2 × 2` representation of `scalarPinv q` equals `(toRealMatrixEquiv q).pinv`. -/
theorem toRealMatrixEquiv_scalarPinv (q : SplitQuaternion ℝ) :
    SplitQuaternion.toRealMatrixEquiv (scalarPinv q) =
      (SplitQuaternion.toRealMatrixEquiv q).pinv :=
  Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr
    ((isScalarMoorePenrose_iff_toRealMatrixEquiv q (scalarPinv q)).mp
      (isScalarMoorePenrose_scalarPinv q))

/-- Characterization of `scalarPinv q` as the unique scalar Moore--Penrose inverse of `q`. -/
theorem eq_scalarPinv_iff {q g : SplitQuaternion ℝ} :
    g = scalarPinv q ↔ IsScalarMoorePenrose q g := by
  rw [isScalarMoorePenrose_iff_toRealMatrixEquiv, ← Matrix.eq_pinv_iff_isMoorePenroseInverse,
    ← toRealMatrixEquiv_scalarPinv, (SplitQuaternion.toRealMatrixEquiv (R := ℝ)).injective.eq_iff]

/-- Every split quaternion `q` admits a unique scalar Moore--Penrose inverse with respect to
`conjI`. -/
theorem existsUnique_isScalarMoorePenrose (q : SplitQuaternion ℝ) :
    ∃! g : SplitQuaternion ℝ, IsScalarMoorePenrose q g :=
  ⟨scalarPinv q, isScalarMoorePenrose_scalarPinv q, fun _ hg ↦ eq_scalarPinv_iff.mpr hg⟩

/-- The zero divisor `1 + j` has vanishing reduced norm form. -/
theorem one_add_j_normForm :
    QuaternionAlgebra.normForm (-1) 0 1 (1 + SplitQuaternion.j : SplitQuaternion ℝ) = 0 := by
  rw [SplitQuaternion.normForm_apply_eq]
  simp

/-- The real `2 × 2` representative of `1 + j` is `Matrix.of ![![2, 0], ![0, 0]]`. -/
theorem toRealMatrixEquiv_one_add_j :
    SplitQuaternion.toRealMatrixEquiv (1 + SplitQuaternion.j : SplitQuaternion ℝ) =
      Matrix.of ![![(2 : ℝ), 0], ![0, 0]] := by
  rw [SplitQuaternion.toRealMatrixEquiv_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp; norm_num

/-- The scalar Moore--Penrose inverse of the zero divisor `1 + j` is `(1 / 4) • (1 + j)`. -/
theorem scalarPinv_one_add_j :
    scalarPinv (1 + SplitQuaternion.j : SplitQuaternion ℝ) =
      (1 / 4 : ℝ) • (1 + SplitQuaternion.j) := by
  have hne : (1 + SplitQuaternion.j : SplitQuaternion ℝ) ≠ 0 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre
  have hE : SplitQuaternion.euclidNormSq (1 + SplitQuaternion.j : SplitQuaternion ℝ) = 2 := by
    rw [SplitQuaternion.euclidNormSq_def]
    simp
    norm_num
  have hconj : SplitQuaternion.conjI (1 + SplitQuaternion.j : SplitQuaternion ℝ) =
      1 + SplitQuaternion.j := by
    ext <;> simp
  rw [scalarPinv_of_normForm_eq_zero one_add_j_normForm hne, hE, hconj]
  norm_num

/-- A nonzero split quaternion `q` has vanishing norm form if and only if it is a right
zero divisor (`∃ r ≠ 0, q * r = 0`). -/
theorem normForm_eq_zero_iff_exists_mul_eq_zero {q : SplitQuaternion ℝ} (hq : q ≠ 0) :
    QuaternionAlgebra.normForm (-1) 0 1 q = 0 ↔
      ∃ r : SplitQuaternion ℝ, r ≠ 0 ∧ q * r = 0 := by
  constructor
  · intro hN
    exact (SplitQuaternion.isParabolic_iff.mpr ⟨hq, hN⟩).exists_mul_eq_zero
  · rintro ⟨r, hr, hqr⟩
    by_contra hN
    have hinv : SplitQuaternion.inv q * (q * r) = r := by
      rw [← mul_assoc, SplitQuaternion.inv_mul_self hN, one_mul]
    rw [hqr, mul_zero] at hinv
    exact hr hinv.symm

/-- Determinant of the real `2 × 2` representation (`eq:det_sigma_q`):
`(SplitQuaternion.toRealMatrixEquiv q).det = normForm (-1) 0 1 q`. -/
theorem det_toRealMatrixEquiv_eq (q : SplitQuaternion ℝ) :
    (SplitQuaternion.toRealMatrixEquiv q).det = QuaternionAlgebra.normForm (-1) 0 1 q :=
  SplitQuaternion.det_toRealMatrixEquiv q

/-- Real `2 × 2` representation of the quaternion conjugate `star q`:
`!![q.re - q.imJ, q.imI - q.imK; -q.imI - q.imK, q.re + q.imJ]`. -/
theorem toRealMatrixEquiv_star (q : SplitQuaternion ℝ) :
    SplitQuaternion.toRealMatrixEquiv (star q) =
      !![q.re - q.imJ, q.imI - q.imK; -q.imI - q.imK, q.re + q.imJ] := by
  rw [SplitQuaternion.toRealMatrixEquiv_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> ring

end ScalarMP

/-! ### 2. The Matrix Moore--Penrose Inverse -/

section MatrixMP

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma isHermitian_realRep_iff {k : Type*} (M : Matrix k k (SplitQuaternion ℝ)) :
    (realRep M).IsHermitian ↔ Matrix.conjITranspose M = M := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← realRep_conjITranspose, realRep_injective.eq_iff]

private lemma isSplitQuatMoorePenrose_iff_realRep (A : Matrix m n (SplitQuaternion ℝ))
    (X : Matrix n m (SplitQuaternion ℝ)) :
    Matrix.IsSplitQuatMoorePenrose A X ↔
      Matrix.IsMoorePenroseInverse (realRep A) (realRep X) := by
  rw [Matrix.isSplitQuatMoorePenrose_iff, Matrix.isMoorePenroseInverse_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [← realRep_injective.eq_iff, realRep_mul, realRep_mul]
  · rw [← realRep_injective.eq_iff, realRep_mul, realRep_mul]
  · rw [← realRep_mul, isHermitian_realRep_iff]
  · rw [← realRep_mul, isHermitian_realRep_iff]

/-- Identification of the canonical split-quaternion Moore--Penrose inverse
`Matrix.splitQuatPinv A` with `realRepInv (realRep A).pinv` (`A† = σ⁻¹((A^σ)†)`). -/
theorem splitQuatPinv_eq_realRepInv_pinv (A : Matrix m n (SplitQuaternion ℝ)) :
    Matrix.splitQuatPinv A = realRepInv (realRep A).pinv := by
  refine Matrix.splitQuatPinv_eq_iff.mpr ((isSplitQuatMoorePenrose_iff_realRep A _).mpr ?_)
  rw [realRep_realRepInv]
  exact Matrix.isMoorePenroseInverse_pinv (realRep A)

/-- The real representation commutes with taking the Moore--Penrose inverse:
`(A†)^σ = (A^σ)†`. -/
@[simp] theorem realRep_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ)) :
    realRep (Matrix.splitQuatPinv A) = (realRep A).pinv := by
  rw [splitQuatPinv_eq_realRepInv_pinv, realRep_realRepInv]

/-- Algorithm 1: forming `M = A^σ`, computing `Y = M†`, and applying `σ⁻¹`
yields `Matrix.splitQuatPinv A` and satisfies the four Penrose equations for `A`. -/
theorem direct_realRep_pinv_formula (A : Matrix m n (SplitQuaternion ℝ)) :
    realRepInv (realRep A).pinv = Matrix.splitQuatPinv A ∧
      Matrix.IsSplitQuatMoorePenrose A (realRepInv (realRep A).pinv) := by
  refine ⟨(splitQuatPinv_eq_realRepInv_pinv A).symm, ?_⟩
  rw [← splitQuatPinv_eq_realRepInv_pinv]
  exact Matrix.isSplitQuatMoorePenrose_splitQuatPinv A

/-- Every split-quaternion matrix admits a unique Moore--Penrose inverse with respect to
`Matrix.conjITranspose`. -/
theorem existsUnique_isSplitQuatMoorePenrose (A : Matrix m n (SplitQuaternion ℝ)) :
    ∃! X : Matrix n m (SplitQuaternion ℝ), Matrix.IsSplitQuatMoorePenrose A X :=
  ⟨Matrix.splitQuatPinv A, Matrix.isSplitQuatMoorePenrose_splitQuatPinv A,
    fun _ hX ↦ Matrix.eq_splitQuatPinv_iff.mpr hX⟩

/-- Nonzero real scalar homogeneity: `(λ • A)† = λ⁻¹ • A†` for `λ ≠ 0`. -/
theorem splitQuatPinv_smul (A : Matrix m n (SplitQuaternion ℝ)) {lam : ℝ} (hlam : lam ≠ 0) :
    Matrix.splitQuatPinv (lam • A) = lam⁻¹ • Matrix.splitQuatPinv A := by
  symm
  rw [Matrix.eq_splitQuatPinv_iff, Matrix.isSplitQuatMoorePenrose_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_splitQuatPinv_mul_self]
    congr 1
    field_simp [hlam]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.splitQuatPinv_mul_self_mul_splitQuatPinv]
    congr 1
    field_simp [hlam]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul,
      Matrix.conjITranspose_mul_splitQuatPinv]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
      Matrix.conjITranspose_splitQuatPinv_mul]

/-- `H`-unitary equivalence: `(U * A * V)† = V^H * A† * U^H` whenever `U` and `V` are
`H`-unitary. -/
theorem splitQuatPinv_unitary_mul_mul_unitary [DecidableEq m] [DecidableEq n]
    (A : Matrix m n (SplitQuaternion ℝ))
    {U : Matrix m m (SplitQuaternion ℝ)}
    (hU : Matrix.conjITranspose U * U = 1 ∧ U * Matrix.conjITranspose U = 1)
    {V : Matrix n n (SplitQuaternion ℝ)}
    (hV : Matrix.conjITranspose V * V = 1 ∧ V * Matrix.conjITranspose V = 1) :
    Matrix.splitQuatPinv (U * A * V) =
      Matrix.conjITranspose V * Matrix.splitQuatPinv A * Matrix.conjITranspose U := by
  symm
  rw [Matrix.eq_splitQuatPinv_iff, Matrix.isSplitQuatMoorePenrose_iff]
  have h1 : (U * A * V) * (Matrix.conjITranspose V * Matrix.splitQuatPinv A *
      Matrix.conjITranspose U) =
      U * (A * Matrix.splitQuatPinv A) * Matrix.conjITranspose U := by
    calc (U * A * V) * (Matrix.conjITranspose V * Matrix.splitQuatPinv A *
          Matrix.conjITranspose U)
        = U * A * (V * Matrix.conjITranspose V) * Matrix.splitQuatPinv A *
          Matrix.conjITranspose U := by simp only [Matrix.mul_assoc]
      _ = U * (A * Matrix.splitQuatPinv A) * Matrix.conjITranspose U := by
            rw [hV.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (Matrix.conjITranspose V * Matrix.splitQuatPinv A * Matrix.conjITranspose U) *
      (U * A * V) =
      Matrix.conjITranspose V * (Matrix.splitQuatPinv A * A) * V := by
    calc (Matrix.conjITranspose V * Matrix.splitQuatPinv A * Matrix.conjITranspose U) *
          (U * A * V)
        = Matrix.conjITranspose V * Matrix.splitQuatPinv A *
          (Matrix.conjITranspose U * U) * A * V := by simp only [Matrix.mul_assoc]
      _ = Matrix.conjITranspose V * (Matrix.splitQuatPinv A * A) * V := by
            rw [hU.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    calc U * (A * Matrix.splitQuatPinv A) * Matrix.conjITranspose U * (U * A * V)
        = U * (A * Matrix.splitQuatPinv A) * (Matrix.conjITranspose U * U) * A * V := by
            simp only [Matrix.mul_assoc]
      _ = U * (A * Matrix.splitQuatPinv A * A) * V := by
            rw [hU.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * A * V := by rw [Matrix.mul_splitQuatPinv_mul_self]
  · rw [h2]
    calc Matrix.conjITranspose V * (Matrix.splitQuatPinv A * A) * V *
          (Matrix.conjITranspose V * Matrix.splitQuatPinv A * Matrix.conjITranspose U)
        = Matrix.conjITranspose V * (Matrix.splitQuatPinv A * A) *
          (V * Matrix.conjITranspose V) * Matrix.splitQuatPinv A *
          Matrix.conjITranspose U := by simp only [Matrix.mul_assoc]
      _ = Matrix.conjITranspose V * (Matrix.splitQuatPinv A * A * Matrix.splitQuatPinv A) *
          Matrix.conjITranspose U := by
            rw [hV.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.conjITranspose V * Matrix.splitQuatPinv A * Matrix.conjITranspose U := by
            rw [Matrix.splitQuatPinv_mul_self_mul_splitQuatPinv]
  · rw [h1, Matrix.conjITranspose_mul, Matrix.conjITranspose_mul,
      Matrix.conjITranspose_conjITranspose, Matrix.conjITranspose_mul_splitQuatPinv]
    simp only [Matrix.mul_assoc]
  · rw [h2, Matrix.conjITranspose_mul, Matrix.conjITranspose_mul,
      Matrix.conjITranspose_conjITranspose, Matrix.conjITranspose_splitQuatPinv_mul]
    simp only [Matrix.mul_assoc]

/-- The range projector `A * Matrix.splitQuatPinv A` is idempotent. -/
theorem mul_splitQuatPinv_idempotent (A : Matrix m n (SplitQuaternion ℝ)) :
    (A * Matrix.splitQuatPinv A) * (A * Matrix.splitQuatPinv A) = A * Matrix.splitQuatPinv A := by
  rw [← Matrix.mul_assoc, Matrix.mul_splitQuatPinv_mul_self]

/-- The row-space projector `Matrix.splitQuatPinv A * A` is idempotent. -/
theorem splitQuatPinv_mul_idempotent (A : Matrix m n (SplitQuaternion ℝ)) :
    (Matrix.splitQuatPinv A * A) * (Matrix.splitQuatPinv A * A) =
      Matrix.splitQuatPinv A * A := by
  rw [Matrix.mul_assoc (Matrix.splitQuatPinv A) A (Matrix.splitQuatPinv A * A),
    ← Matrix.mul_assoc A (Matrix.splitQuatPinv A) A, Matrix.mul_splitQuatPinv_mul_self]

end MatrixMP

/-! ### 3. Split-Quaternion Singular Value Decomposition -/

section SplitQuaternionSVD

private def finSumEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun j :=
    if h : j.val % 2 = 0 then
      Sum.inl ⟨j.val / 2, by omega⟩
    else
      Sum.inr ⟨j.val / 2, by omega⟩
  left_inv
    | Sum.inl i => by simp
    | Sum.inr i => by
        have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
        simp [hdiv]
  right_inv j := by
    by_cases h : j.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

private lemma realRepInv_of_real_svd_diag {m n : ℕ} (s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k)
    (D : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) ℝ)
    (hD : ∀ x y, D x y = if (finSumEquiv m x).val = (finSumEquiv n y).val then
      s (finSumEquiv n y).val else 0) :
    (∀ (i : Fin m) (j : Fin n), i.val ≠ j.val → realRepInv D i j = 0) ∧
    (∀ (i : Fin m) (j : Fin n), i.val = j.val →
      ∃ a b : ℝ, 0 ≤ a ∧ realRepInv D i j = (a : SplitQuaternion ℝ) + b • SplitQuaternion.j) := by
  have hoff {x y} (h : (finSumEquiv m x).val ≠ (finSumEquiv n y).val) : D x y = 0 := by
    rw [hD]; exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')
  constructor
  · intro i j hij
    have h11 : D (Sum.inl i) (Sum.inl j) = 0 := hoff (by simp [finSumEquiv]; omega)
    have h12 : D (Sum.inl i) (Sum.inr j) = 0 := hoff (by simp [finSumEquiv]; omega)
    have h21 : D (Sum.inr i) (Sum.inl j) = 0 := hoff (by simp [finSumEquiv]; omega)
    have h22 : D (Sum.inr i) (Sum.inr j) = 0 := hoff (by simp [finSumEquiv]; omega)
    ext <;> simp [h11, h12, h21, h22]
  · intro i j hij
    have h11 : D (Sum.inl i) (Sum.inl j) = s (2 * j.val) := by rw [hD]; simp [finSumEquiv, hij]
    have h12 : D (Sum.inl i) (Sum.inr j) = 0 := hoff (by simp [finSumEquiv]; omega)
    have h21 : D (Sum.inr i) (Sum.inl j) = 0 := hoff (by simp [finSumEquiv]; omega)
    have h22 : D (Sum.inr i) (Sum.inr j) = s (2 * j.val + 1) := by
      rw [hD]; simp [finSumEquiv, hij]
    refine ⟨(s (2 * j.val) + s (2 * j.val + 1)) / 2,
      (s (2 * j.val) - s (2 * j.val + 1)) / 2, by linarith [hs (2 * j.val), hs (2 * j.val + 1)], ?_⟩
    ext <;> simp [h11, h12, h21, h22]

private lemma toMatrix_linearIsometryEquiv_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (W : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    let M : Matrix ι ι ℝ := LinearMap.toMatrix e.toBasis e.toBasis W.toLinearEquiv.toLinearMap
    Mᵀ * M = 1 ∧ M * Mᵀ = 1 := by
  intro M
  have hmem : M ∈ Matrix.unitaryGroup ι ℝ := W.toMatrix_mem_unitaryGroup e e
  have h1 : Mᴴ * M = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hmem
  have h2 : M * Mᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using And.intro h1 h2

/-- **Split-quaternion singular value decomposition** (Wang et al., 2024): every `m × n`
split-quaternion matrix `A` admits `H`-unitary matrices `U ∈ ℚ_s^{m × m}` and `V ∈ ℚ_s^{n × n}`
and a diagonal matrix `S ∈ ℚ_s^{m × n}` with diagonal entries `a_i + b_i j` (`a_i ≥ 0`) such
that `A = U * S * V^H`. -/
theorem exists_splitQuaternion_svd {m n : ℕ} (A : Matrix (Fin m) (Fin n) (SplitQuaternion ℝ)) :
    ∃ (U : Matrix (Fin m) (Fin m) (SplitQuaternion ℝ))
      (V : Matrix (Fin n) (Fin n) (SplitQuaternion ℝ))
      (S : Matrix (Fin m) (Fin n) (SplitQuaternion ℝ)),
      Matrix.conjITranspose U * U = 1 ∧ U * Matrix.conjITranspose U = 1 ∧
      Matrix.conjITranspose V * V = 1 ∧ V * Matrix.conjITranspose V = 1 ∧
      (∀ i j, i.val ≠ j.val → S i j = 0) ∧
      (∀ i j, i.val = j.val →
        ∃ a b : ℝ, 0 ≤ a ∧ S i j = (a : SplitQuaternion ℝ) + b • SplitQuaternion.j) ∧
      A = U * S * Matrix.conjITranspose V := by
  let em := finSumEquiv m
  let en := finSumEquiv n
  let M : Matrix (Fin (2 * m)) (Fin (2 * n)) ℝ := (realRep A).submatrix em.symm en.symm
  let eSrc := EuclideanSpace.basisFun (Fin (2 * n)) ℝ
  let eTgt := EuclideanSpace.basisFun (Fin (2 * m)) ℝ
  let T : EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    Matrix.toLin eSrc.toBasis eTgt.toBasis M
  obtain ⟨Uop, Vop, hT⟩ := T.exists_linearIsometryEquiv_eq_comp_toLin_comp eSrc eTgt
  have hcU : (Uop : EuclideanSpace ℝ (Fin (2 * m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * m))) =
      Uop.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (Vop : EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) =
      Vop.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcU, hcV] at hT
  let U₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    LinearMap.toMatrix eTgt.toBasis eTgt.toBasis Uop.toLinearEquiv.toLinearMap
  let V₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    LinearMap.toMatrix eSrc.toBasis eSrc.toBasis Vop.toLinearEquiv.toLinearMap
  let D₀ : Matrix (Fin (2 * m)) (Fin (2 * n)) ℝ :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then RCLike.ofReal (K := ℝ) (T.singularValues i) else 0
  have hM : M = U₀ * D₀ * V₀ := by
    have hmat := congrArg (LinearMap.toMatrix eSrc.toBasis eTgt.toBasis) hT
    simpa only [T, U₀, V₀, D₀, LinearMap.toMatrix_comp eSrc.toBasis eSrc.toBasis eTgt.toBasis,
      LinearMap.toMatrix_comp eSrc.toBasis eTgt.toBasis eTgt.toBasis, LinearMap.toMatrix_toLin,
      Matrix.mul_assoc] using hmat
  have hU₀ := toMatrix_linearIsometryEquiv_transpose_mul eTgt Uop
  have hV₀ := toMatrix_linearIsometryEquiv_transpose_mul eSrc Vop
  let Uᵣ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := U₀.submatrix em em
  let Vᵣ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (V₀.submatrix en en)ᵀ
  let Dᵣ : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) ℝ := D₀.submatrix em en
  have hUᵣ_orth : Uᵣᵀ * Uᵣ = 1 ∧ Uᵣ * Uᵣᵀ = 1 := by
    constructor
    · change (U₀.submatrix em em)ᵀ * U₀.submatrix em em = 1
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ em, hU₀.1,
        Matrix.submatrix_one_equiv]
    · change U₀.submatrix em em * (U₀.submatrix em em)ᵀ = 1
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ em, hU₀.2,
        Matrix.submatrix_one_equiv]
  have hVᵣ_orth : Vᵣᵀ * Vᵣ = 1 ∧ Vᵣ * Vᵣᵀ = 1 := by
    constructor
    · change ((V₀.submatrix en en)ᵀ)ᵀ * (V₀.submatrix en en)ᵀ = 1
      rw [Matrix.transpose_transpose, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv _ _ _ en, hV₀.2, Matrix.submatrix_one_equiv]
    · change (V₀.submatrix en en)ᵀ * ((V₀.submatrix en en)ᵀ)ᵀ = 1
      rw [Matrix.transpose_transpose, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv _ _ _ en, hV₀.1, Matrix.submatrix_one_equiv]
  have hAᵣ : realRep A = Uᵣ * Dᵣ * Vᵣᵀ := by
    have hsub : M.submatrix em en = realRep A := by
      simp [M]
    rw [← hsub, hM]
    change (U₀ * D₀ * V₀).submatrix em en =
      U₀.submatrix em em * D₀.submatrix em en * ((V₀.submatrix en en)ᵀ)ᵀ
    rw [Matrix.transpose_transpose, Matrix.submatrix_mul_equiv U₀ D₀ em em en,
      Matrix.submatrix_mul_equiv (U₀ * D₀) V₀ em en en]
  have hDᵣ_spec := realRepInv_of_real_svd_diag (fun k ↦ T.singularValues k)
    (fun k ↦ T.singularValues_nonneg k) Dᵣ (fun x y ↦ by simp [Dᵣ, D₀, em, en])
  refine ⟨realRepInv Uᵣ, realRepInv Vᵣ, realRepInv Dᵣ, ?_, ?_, ?_, ?_,
    hDᵣ_spec.1, hDᵣ_spec.2, ?_⟩
  · apply realRep_injective; simp [hUᵣ_orth.1]
  · apply realRep_injective; simp [hUᵣ_orth.2]
  · apply realRep_injective; simp [hVᵣ_orth.1]
  · apply realRep_injective; simp [hVᵣ_orth.2]
  · apply realRep_injective; simp [hAᵣ]

/-- Remark: if `A = U * S * V^H` with `U, V` `H`-unitary, then `A† = V * S† * U^H`. -/
theorem splitQuatPinv_eq_of_svd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A S : Matrix m n (SplitQuaternion ℝ)}
    {U : Matrix m m (SplitQuaternion ℝ)}
    (hU : Matrix.conjITranspose U * U = 1 ∧ U * Matrix.conjITranspose U = 1)
    {V : Matrix n n (SplitQuaternion ℝ)}
    (hV : Matrix.conjITranspose V * V = 1 ∧ V * Matrix.conjITranspose V = 1)
    (hA : A = U * S * Matrix.conjITranspose V) :
    Matrix.splitQuatPinv A = V * Matrix.splitQuatPinv S * Matrix.conjITranspose U := by
  have hVH : Matrix.conjITranspose (Matrix.conjITranspose V) * Matrix.conjITranspose V = 1 ∧
      Matrix.conjITranspose V * Matrix.conjITranspose (Matrix.conjITranspose V) = 1 := by
    simpa only [Matrix.conjITranspose_conjITranspose] using And.intro hV.2 hV.1
  rw [hA, splitQuatPinv_unitary_mul_mul_unitary S hU hVH, Matrix.conjITranspose_conjITranspose]

end SplitQuaternionSVD

/-! ### 4. Transfer of Convergent Real Sequences -/

section ConvergenceTransfer

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Exact Frobenius error transfer identity:
`Matrix.splitQuatFrobNorm (realRepInv X - Matrix.splitQuatPinv A) =`
`(√2)⁻¹ * Matrix.matrixFrobNorm (X - (realRep A).pinv)`. -/
theorem splitQuatFrobNorm_realRepInv_sub_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ))
    (X : Matrix (n ⊕ n) (m ⊕ m) ℝ) :
    Matrix.splitQuatFrobNorm (realRepInv X - Matrix.splitQuatPinv A) =
      (Real.sqrt 2)⁻¹ * Matrix.matrixFrobNorm (X - (realRep A).pinv) := by
  rw [splitQuatPinv_eq_realRepInv_pinv, ← realRepInv_sub, splitQuatFrobNorm_realRepInv]

/-- Corollary (transfer of convergent real sequences): if `X k → (realRep A).pinv` in the real
Frobenius norm, then `realRepInv (X k) → Matrix.splitQuatPinv A` in the split-quaternion
Frobenius norm. -/
theorem tendsto_realRepInv_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ))
    (X : ℕ → Matrix (n ⊕ n) (m ⊕ m) ℝ)
    (hX : Filter.Tendsto (fun k ↦ Matrix.matrixFrobNorm (X k - (realRep A).pinv))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto
        (fun k ↦ Matrix.splitQuatFrobNorm (realRepInv (X k) - Matrix.splitQuatPinv A))
      Filter.atTop (𝓝 0) := by
  have hmul : Filter.Tendsto
      (fun k ↦ (Real.sqrt 2)⁻¹ * Matrix.matrixFrobNorm (X k - (realRep A).pinv))
      Filter.atTop (𝓝 ((Real.sqrt 2)⁻¹ * 0)) := hX.const_mul (Real.sqrt 2)⁻¹
  rw [mul_zero] at hmul
  simpa only [splitQuatFrobNorm_realRepInv_sub_splitQuatPinv] using hmul

end ConvergenceTransfer

end Papers.arxiv_2607_29270
