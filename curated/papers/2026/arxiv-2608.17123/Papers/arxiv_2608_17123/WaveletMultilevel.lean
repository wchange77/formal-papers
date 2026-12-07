module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danyh Tolah, Malena I. Español, Misha E.
   Kilmer, "Wavelet-based multilevel framework for $\ell_1$-regularized image deblurring",
   arXiv:2608.17123, https://arxiv.org/abs/2608.17123. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Wavelet-Based Multilevel Operators and V-Cycle Framework

This module formalizes the wavelet-based multilevel transfer operators, discrete gradient
regularization, blockwise auxiliary transfer, Galerkin operator inheritance, and recursive
V-cycle multigrid (`MGM`) architecture for $\ell_1$-regularized image deblurring in Lean with
standard axioms.

## Main declarations

* **Orthogonal wavelet filters**: `WaveletFamily`, `OrthogonalWaveletFilter`, `haarCoeffs`,
  `db4Coeffs`, `familyLength`, `familyCoeffs`, `haarFilter`, `db4Filter`, `familyFilter`,
  `qmfHighPass`, and `db4_vanishing_moments`.
* **1D and 2D stride-2 low-pass transfer operators**: `waveletAnalysis1D`, `waveletProlong1D`,
  `waveletAnalysis1D_mul_prolong1D`, `waveletProlong2D`, `waveletRestrict2D`,
  `waveletRestrict2D_eq_kronecker`, `waveletRestrict2D_mul_prolong2D`, and
  `approachX_vec_eq_prolong2D_mulVec`.
* **Haar Toeplitz preservation**: `haar_coarsen_isToeplitz` and `haar_coarsen_kronecker`.
* **2D discrete gradient and blockwise auxiliary transfer**: `discreteGrad2D`,
  `discreteGrad2D_mulVec_vec`, `discreteGrad2D_mulVec_eq_zero_iff_const`,
  `rectWaveletProlong1D`, `auxTransferOp`, `auxTransferOp_matrix_form`, `auxTransferOp_sb_sub`,
  `auxTransferOp_haar_nonneg`, `auxTransferOp_haar_pos`, and
  `auxTransferOp_haar_boundary_eq_zero`.
* **Multilevel operator hierarchy and recursive V-cycle**: `TransferStrategy`,
  `MultilevelStrategy`, `MultilevelVariant`, `coarseOperator`, `coarseRhs`, `levelOperator`,
  `levelRhs`, `coarseOperator_isSymm`, `coarseOperator_posSemidef`, `coarseOperator_posDef`,
  `coarseOperator_variational_eq`, `mgmVCycle`, `mgmVCycle_base`, `mgmVCycle_step_strategyX`,
  and `mgmVCycle_step_strategyD`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{sec:multilevel}`:
* Filter definitions and vanishing moments: `WaveletFamily`, `OrthogonalWaveletFilter`,
  `haarCoeffs`, `db4Coeffs`, `haarFilter`, `db4Filter`, `qmfHighPass`, `db4_vanishing_moments`.
* Stride-2 low-pass analysis/prolongation (`W₁ᵀ`, `W₁`, `W = W₁ ⊗ W₁`): `waveletAnalysis1D`,
  `waveletProlong1D`, `waveletAnalysis1D_mul_prolong1D`, `waveletProlong2D`,
  `waveletRestrict2D`, `waveletRestrict2D_eq_kronecker`, `waveletRestrict2D_mul_prolong2D`.
* Subsection `\label{sec:init}`, and `\label{alg:MGM}`:
  `TransferStrategy`, `MultilevelStrategy`, `MultilevelVariant`,
  `approachX_vec_eq_prolong2D_mulVec`, `mgmVCycle`, `mgmVCycle_base`,
  `mgmVCycle_step_strategyX`, `mgmVCycle_step_strategyD`.
* Subsection `\label{sec:computational}`: `haar_coarsen_isToeplitz`, `haar_coarsen_kronecker`,
  `discreteGrad2D`, `discreteGrad2D_mulVec_vec`, `discreteGrad2D_mulVec_eq_zero_iff_const`,
  `rectWaveletProlong1D`, `auxTransferOp`, `auxTransferOp_matrix_form`, `auxTransferOp_sb_sub`,
  `auxTransferOp_haar_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_17123

open scoped Kronecker Matrix

/-! ### 1. Orthogonal Wavelet Filters (Haar and Daubechies Db4) -/

section WaveletFilters

/-- Wavelet filter families considered in the multilevel framework: Haar (`haar`) and Daubechies
four-tap (`db4`). -/
inductive WaveletFamily | haar | db4 deriving DecidableEq, Repr

/-- An orthogonal low-pass wavelet scaling filter of length `κ`, normalized so that
`∑ t, h_t = √2`, `∑ t, h_t² = 1`, and even integer shifts are orthogonal (`∑ t, h_t h_{t + 2d} = 0`
for all `d > 0`). -/
@[ext]
structure OrthogonalWaveletFilter (κ : ℕ) where
  /-- Low-pass scaling filter coefficients `h_0, ..., h_{κ-1}`. -/
  coeff : Fin κ → ℝ
  sum_eq_sqrt_two : ∑ t, coeff t = Real.sqrt 2
  sum_sq_eq_one : ∑ t, (coeff t) ^ 2 = 1
  even_shift_orth : ∀ d : ℕ, 0 < d →
    ∑ t : Fin κ, (if h : t.1 + 2 * d < κ then coeff t * coeff ⟨t.1 + 2 * d, h⟩ else 0) = 0

/-- Low-pass filter coefficients `(√2 / 2, √2 / 2)` of the 2-tap Haar scaling filter. -/
def haarCoeffs : Fin 2 → ℝ := ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]

/-- Definitional expansion of `haarCoeffs`. -/
theorem haarCoeffs_def : haarCoeffs = ![Real.sqrt 2 / 2, Real.sqrt 2 / 2] := rfl

@[simp, grind =] theorem haarCoeffs_apply (t : Fin 2) : haarCoeffs t = Real.sqrt 2 / 2 := by
  fin_cases t <;> rfl

/-- Low-pass filter coefficients of the 4-tap Daubechies (`Db4`) scaling filter:
`(1 + √3, 3 + √3, 3 - √3, 1 - √3) / (4√2)`. -/
def db4Coeffs : Fin 4 → ℝ :=
  ![(1 + Real.sqrt 3) / (4 * Real.sqrt 2), (3 + Real.sqrt 3) / (4 * Real.sqrt 2),
    (3 - Real.sqrt 3) / (4 * Real.sqrt 2), (1 - Real.sqrt 3) / (4 * Real.sqrt 2)]

/-- Definitional expansion of `db4Coeffs`. -/
theorem db4Coeffs_def :
    db4Coeffs = ![(1 + Real.sqrt 3) / (4 * Real.sqrt 2), (3 + Real.sqrt 3) / (4 * Real.sqrt 2),
      (3 - Real.sqrt 3) / (4 * Real.sqrt 2), (1 - Real.sqrt 3) / (4 * Real.sqrt 2)] := rfl

@[simp, grind =] theorem db4Coeffs_zero : db4Coeffs 0 = (1 + Real.sqrt 3) / (4 * Real.sqrt 2) := rfl
@[simp, grind =] theorem db4Coeffs_one : db4Coeffs 1 = (3 + Real.sqrt 3) / (4 * Real.sqrt 2) := rfl
@[simp, grind =] theorem db4Coeffs_two : db4Coeffs 2 = (3 - Real.sqrt 3) / (4 * Real.sqrt 2) := rfl
@[simp, grind =] theorem db4Coeffs_three :
    db4Coeffs 3 = (1 - Real.sqrt 3) / (4 * Real.sqrt 2) := rfl

/-- Filter support length `κ` associated with each `WaveletFamily`. -/
def familyLength : WaveletFamily → ℕ | .haar => 2 | .db4 => 4

/-- Definitional expansion of `familyLength`. -/
theorem familyLength_def (w : WaveletFamily) :
    familyLength w = match w with | .haar => 2 | .db4 => 4 := rfl

@[simp, grind =] theorem familyLength_haar : familyLength .haar = 2 := rfl
@[simp, grind =] theorem familyLength_db4 : familyLength .db4 = 4 := rfl

/-- Low-pass scaling filter coefficients associated with each `WaveletFamily`. -/
def familyCoeffs : (w : WaveletFamily) → Fin (familyLength w) → ℝ
  | .haar => haarCoeffs | .db4 => db4Coeffs

/-- Definitional expansion of `familyCoeffs`. -/
theorem familyCoeffs_def :
    familyCoeffs = fun w ↦ match w with | .haar => haarCoeffs | .db4 => db4Coeffs := rfl

@[simp, grind =] theorem familyCoeffs_haar : familyCoeffs .haar = haarCoeffs := rfl
@[simp, grind =] theorem familyCoeffs_db4 : familyCoeffs .db4 = db4Coeffs := rfl

/-- Bundled `OrthogonalWaveletFilter 2` witness for the Haar scaling filter. -/
def haarFilter : OrthogonalWaveletFilter 2 where
  coeff := haarCoeffs
  sum_eq_sqrt_two := by simp only [Fin.sum_univ_two, haarCoeffs_apply]; ring
  sum_sq_eq_one := by
    simp only [Fin.sum_univ_two, haarCoeffs_apply]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 2 := by ring
      _ = 1 := by rw [h2]; norm_num
  even_shift_orth := by
    intro d hd; simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    split_ifs <;> first | omega | ring

@[simp, grind =] theorem haarFilter_coeff : haarFilter.coeff = haarCoeffs := rfl

/-- Bundled `OrthogonalWaveletFilter 4` witness for the Daubechies four-tap (`Db4`) scaling filter.
-/
def db4Filter : OrthogonalWaveletFilter 4 where
  coeff := db4Coeffs
  sum_eq_sqrt_two := by
    rw [Fin.sum_univ_four, db4Coeffs_zero, db4Coeffs_one, db4Coeffs_two, db4Coeffs_three]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; rw [h2]; ring
  sum_sq_eq_one := by
    rw [Fin.sum_univ_four, db4Coeffs_zero, db4Coeffs_one, db4Coeffs_two, db4Coeffs_three]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    have hlhs : (1 + Real.sqrt 3) ^ 2 + (3 + Real.sqrt 3) ^ 2 +
        (3 - Real.sqrt 3) ^ 2 + (1 - Real.sqrt 3) ^ 2 = 20 + 4 * Real.sqrt 3 ^ 2 := by ring
    rw [hlhs, h2, h3]; ring
  even_shift_orth := by
    intro d hd; rw [Fin.sum_univ_four]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
    obtain rfl | hd2 : d = 1 ∨ 2 ≤ d := by omega
    · simp only [mul_one, zero_add, Nat.reduceAdd, Nat.lt_add_one, ↓reduceDIte,
        lt_self_iff_false, Nat.reduceLT, add_zero]
      have h2 : db4Coeffs ⟨2, by omega⟩ = db4Coeffs 2 := rfl
      have h3 : db4Coeffs ⟨3, by omega⟩ = db4Coeffs 3 := rfl
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      rw [h2, h3, db4Coeffs_zero, db4Coeffs_one, db4Coeffs_two, db4Coeffs_three]; field_simp
      have hnum : (1 + Real.sqrt 3) * (3 - Real.sqrt 3) +
          (3 + Real.sqrt 3) * (1 - Real.sqrt 3) = 6 - 2 * Real.sqrt 3 ^ 2 := by ring
      rw [hnum, hsq3]; ring
    · split_ifs <;> first | omega | ring

@[simp, grind =] theorem db4Filter_coeff : db4Filter.coeff = db4Coeffs := rfl

/-- Bundled `OrthogonalWaveletFilter` associated with each `WaveletFamily`. -/
def familyFilter : (w : WaveletFamily) → OrthogonalWaveletFilter (familyLength w)
  | .haar => haarFilter | .db4 => db4Filter

@[simp, grind =] theorem familyFilter_haar : familyFilter .haar = haarFilter := rfl
@[simp, grind =] theorem familyFilter_db4 : familyFilter .db4 = db4Filter := rfl

/-- Coefficient vector of `familyFilter w` equals `familyCoeffs w`. -/
theorem familyFilter_coeff (w : WaveletFamily) :
    (familyFilter w).coeff = familyCoeffs w := by cases w <;> rfl

/-- Quadrature Mirror Filter (QMF) high-pass wavelet filter `g_t = (-1)^t h_{κ - 1 - t}`
associated with a low-pass scaling filter `h : Fin κ → ℝ`. -/
def qmfHighPass {κ : ℕ} (h : Fin κ → ℝ) : Fin κ → ℝ :=
  fun t ↦ (-1 : ℝ) ^ t.1 * h ⟨κ - 1 - t.1, by omega⟩

/-- Definitional expansion of `qmfHighPass`. -/
theorem qmfHighPass_def {κ : ℕ} (h : Fin κ → ℝ) :
    qmfHighPass h = fun t ↦ (-1 : ℝ) ^ t.1 * h ⟨κ - 1 - t.1, by omega⟩ := rfl

@[simp, grind =] theorem qmfHighPass_apply {κ : ℕ} (h : Fin κ → ℝ) (t : Fin κ) :
    qmfHighPass h t = (-1 : ℝ) ^ t.1 * h ⟨κ - 1 - t.1, by omega⟩ := rfl

/-- **Two vanishing moments of Db4**: the high-pass QMF filter `g = qmfHighPass db4Coeffs` has
vanishing zeroth and first discrete moments (`∑ t, g_t = 0` and `∑ t, t g_t = 0`), so Db4
annihilates constant and linear polynomials. -/
theorem db4_vanishing_moments :
    (∑ t : Fin 4, qmfHighPass db4Coeffs t = 0) ∧
    (∑ t : Fin 4, (t : ℝ) * qmfHighPass db4Coeffs t = 0) := by
  have h0 : db4Coeffs ⟨3, by omega⟩ = db4Coeffs 3 := rfl
  have h1 : db4Coeffs ⟨2, by omega⟩ = db4Coeffs 2 := rfl
  have h2 : db4Coeffs ⟨1, by omega⟩ = db4Coeffs 1 := rfl
  have h3 : db4Coeffs ⟨0, by omega⟩ = db4Coeffs 0 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  constructor
  · rw [Fin.sum_univ_four]
    simp only [qmfHighPass_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]
    rw [h0, h1, h2, h3, db4Coeffs_zero, db4Coeffs_one, db4Coeffs_two, db4Coeffs_three]; ring
  · rw [Fin.sum_univ_four]
    simp only [qmfHighPass_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
      CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [h0, h1, h2, h3, db4Coeffs_zero, db4Coeffs_one, db4Coeffs_two, db4Coeffs_three]; ring

end WaveletFilters

/-! ### 2. 1D and 2D Stride-2 Low-Pass Transfer Operators and Haar Toeplitz Preservation -/

section TransferOperators

/-- 1D stride-2 periodized low-pass wavelet analysis matrix `W₁ᵀ : Matrix (Fin k) (Fin (2 * k)) ℝ`
with entries `(W₁ᵀ)_{r, c} = ∑ t, [2r + t ≡ c (mod 2k)] h_t`. -/
def waveletAnalysis1D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) : Matrix (Fin k) (Fin (2 * k)) ℝ :=
  Matrix.of fun r c ↦ ∑ t : Fin κ, if (2 * r.1 + t.1) % (2 * k) = c.1 then h t else 0

/-- Definitional expansion of `waveletAnalysis1D`. -/
theorem waveletAnalysis1D_def {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    waveletAnalysis1D h k =
      Matrix.of fun r c ↦ ∑ t : Fin κ, if (2 * r.1 + t.1) % (2 * k) = c.1 then h t else 0 := rfl

@[simp, grind =] theorem waveletAnalysis1D_apply {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (r : Fin k) (c : Fin (2 * k)) :
    waveletAnalysis1D h k r c =
      ∑ t : Fin κ, if (2 * r.1 + t.1) % (2 * k) = c.1 then h t else 0 := rfl

/-- 1D stride-2 low-pass wavelet prolongation matrix `W₁ = (W₁ᵀ)ᵀ : Matrix (Fin (2 * k)) (Fin k) ℝ`.
-/
def waveletProlong1D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) : Matrix (Fin (2 * k)) (Fin k) ℝ :=
  (waveletAnalysis1D h k)ᵀ

/-- Definitional expansion of `waveletProlong1D`. -/
theorem waveletProlong1D_def {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    waveletProlong1D h k = (waveletAnalysis1D h k)ᵀ := rfl

@[simp, grind =] theorem waveletProlong1D_apply {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (r : Fin (2 * k)) (c : Fin k) :
    waveletProlong1D h k r c = waveletAnalysis1D h k c r := rfl

@[simp, grind =] theorem transpose_waveletAnalysis1D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    (waveletAnalysis1D h k)ᵀ = waveletProlong1D h k := rfl

@[simp, grind =] theorem transpose_waveletProlong1D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    (waveletProlong1D h k)ᵀ = waveletAnalysis1D h k := rfl

private lemma mod_two_mul_eq_iff {κ k : ℕ} (r₁ r₂ : Fin k) (t₁ t₂ : Fin κ) :
    (2 * r₁.1 + t₁.1) % (2 * k) = (2 * r₂.1 + t₂.1) % (2 * k) ↔
      ∃ δ ∈ Finset.Icc (-(κ : ℤ)) κ,
        (k : ℤ) ∣ ((r₁.1 : ℤ) - r₂.1 - δ) ∧ (t₂.1 : ℤ) - t₁.1 = 2 * δ := by
  have ht₁ : (t₁.1 : ℤ) < κ := Int.ofNat_lt.mpr t₁.isLt
  have ht₂ : (t₂.1 : ℤ) < κ := Int.ofNat_lt.mpr t₂.isLt
  constructor
  · intro hmod
    have hz : ((2 * r₁.1 + t₁.1 : ℕ) : ℤ) % (2 * k : ℕ) =
        ((2 * r₂.1 + t₂.1 : ℕ) : ℤ) % (2 * k : ℕ) := by exact_mod_cast hmod
    obtain ⟨q, hq⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz)
    push_cast at hq
    have hdiff : (t₂.1 : ℤ) - t₁.1 = 2 * ((r₁.1 : ℤ) - r₂.1 - k * q) := by
      linear_combination -hq
    refine ⟨(r₁.1 : ℤ) - r₂.1 - k * q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨q, by ring⟩, hdiff⟩
  · rintro ⟨δ, _, ⟨q, hq⟩, hdiff⟩
    have hsub : (((2 * r₁.1 + t₁.1 : ℕ) : ℤ) - ((2 * r₂.1 + t₂.1 : ℕ) : ℤ)) %
        ((2 * k : ℕ) : ℤ) = 0 := by
      refine Int.dvd_iff_emod_eq_zero.mp ⟨q, ?_⟩; push_cast; linear_combination 2 * hq - hdiff
    exact Int.ofNat.inj (by simpa [Int.natCast_emod] using
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub)

private lemma shiftPairSum_zero {κ : ℕ} (f : OrthogonalWaveletFilter κ) :
    (∑ t₁ : Fin κ, ∑ t₂ : Fin κ,
      if (t₂.1 : ℤ) - t₁.1 = 2 * (0 : ℤ) then f.coeff t₁ * f.coeff t₂ else 0) = 1 := by
  have hrow : ∀ t₁ : Fin κ,
      (∑ t₂ : Fin κ, if (t₂.1 : ℤ) - t₁.1 = 2 * (0 : ℤ) then f.coeff t₁ * f.coeff t₂ else 0) =
        (f.coeff t₁) ^ 2 := fun t₁ ↦ by
    have heq : ∀ t₂ : Fin κ,
        (if (t₂.1 : ℤ) - t₁.1 = 2 * (0 : ℤ) then f.coeff t₁ * f.coeff t₂ else 0) =
          if t₂ = t₁ then f.coeff t₁ * f.coeff t₂ else 0 := fun t₂ ↦ by
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 (Fin.ext (by omega)))
      · exact False.elim (h1 (by subst h2; ring))
      · rfl
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
  simp_rw [hrow, f.sum_sq_eq_one]

private lemma shiftPairSum_nat_pos {κ : ℕ} (f : OrthogonalWaveletFilter κ) {d : ℕ} (hd : 0 < d) :
    (∑ t₁ : Fin κ, ∑ t₂ : Fin κ,
      if (t₂.1 : ℤ) - t₁.1 = 2 * (d : ℤ) then f.coeff t₁ * f.coeff t₂ else 0) = 0 := by
  have hrow : ∀ t₁ : Fin κ,
      (∑ t₂ : Fin κ,
        if (t₂.1 : ℤ) - t₁.1 = 2 * (d : ℤ) then f.coeff t₁ * f.coeff t₂ else 0) =
        if h : t₁.1 + 2 * d < κ then f.coeff t₁ * f.coeff ⟨t₁.1 + 2 * d, h⟩ else 0 := fun t₁ ↦ by
    split_ifs with hlt
    · have heq : ∀ t₂ : Fin κ,
          (if (t₂.1 : ℤ) - t₁.1 = 2 * (d : ℤ) then f.coeff t₁ * f.coeff t₂ else 0) =
            if t₂ = ⟨t₁.1 + 2 * d, hlt⟩ then f.coeff t₁ * f.coeff t₂ else 0 := fun t₂ ↦ by
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 (Fin.ext (by dsimp only; omega)))
        · subst h2; dsimp only at h1; exfalso; omega
        · rfl
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · refine Finset.sum_eq_zero fun t₂ _ ↦ ?_
      split_ifs with h1
      · have ht₂ : t₂.1 < κ := t₂.isLt; exfalso; omega
      · rfl
  simp_rw [hrow]; exact f.even_shift_orth d hd

private lemma shiftPairSum_ne_zero {κ : ℕ} (f : OrthogonalWaveletFilter κ)
    {δ : ℤ} (hδ : δ ≠ 0) :
    (∑ t₁ : Fin κ, ∑ t₂ : Fin κ,
      if (t₂.1 : ℤ) - t₁.1 = 2 * δ then f.coeff t₁ * f.coeff t₂ else 0) = 0 := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, -δ = d := ⟨(-δ).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [Finset.sum_comm]
    have hcomm : (∑ t₂ : Fin κ, ∑ t₁ : Fin κ,
        if (t₂.1 : ℤ) - t₁.1 = 2 * δ then f.coeff t₁ * f.coeff t₂ else 0) =
        ∑ t₂ : Fin κ, ∑ t₁ : Fin κ,
          if (t₁.1 : ℤ) - t₂.1 = 2 * (d : ℤ) then f.coeff t₂ * f.coeff t₁ else 0 := by
      refine Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦ ?_
      exact ite_congr (propext (by omega : ((t₂.1 : ℤ) - t₁.1 = 2 * δ) ↔
        ((t₁.1 : ℤ) - t₂.1 = 2 * (d : ℤ)))) (fun _ ↦ mul_comm _ _) (fun _ ↦ rfl)
    rw [hcomm]; exact shiftPairSum_nat_pos f (by omega)
  · exact False.elim (hδ rfl)
  · obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, δ = d := ⟨δ.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hcast : (2 * δ) = 2 * (d : ℤ) := by omega
    simp_rw [hcast]; exact shiftPairSum_nat_pos f (by omega)

private lemma sum_mul_ite_mod_eq {κ k : ℕ} (hk : 0 < k) (g : Fin κ → ℝ) (r₁ r₂ : Fin k) :
    (∑ c : Fin (2 * k),
      (∑ t₁ : Fin κ, if (2 * r₁.1 + t₁.1) % (2 * k) = c.1 then g t₁ else 0) *
      (∑ t₂ : Fin κ, if (2 * r₂.1 + t₂.1) % (2 * k) = c.1 then g t₂ else 0)) =
      ∑ t₁ : Fin κ, ∑ t₂ : Fin κ,
        if (2 * r₁.1 + t₁.1) % (2 * k) = (2 * r₂.1 + t₂.1) % (2 * k)
        then g t₁ * g t₂ else 0 := by
  simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  let c₁ : Fin (2 * k) := ⟨(2 * r₁.1 + t₁.1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hterm : ∀ c : Fin (2 * k),
      (if (2 * r₁.1 + t₁.1) % (2 * k) = c.1 then g t₁ else 0) *
      (if (2 * r₂.1 + t₂.1) % (2 * k) = c.1 then g t₂ else 0) =
      if c = c₁ then
        (if (2 * r₁.1 + t₁.1) % (2 * k) = (2 * r₂.1 + t₂.1) % (2 * k) then g t₁ * g t₂ else 0)
      else 0 := fun c ↦ by
    by_cases hc : c = c₁
    · subst hc; have hc1 : (2 * r₁.1 + t₁.1) % (2 * k) = c₁.1 := rfl
      simp only [hc1, ↓reduceIte]
      by_cases h2 : (2 * r₂.1 + t₂.1) % (2 * k) = c₁.1 <;> simp [h2, eq_comm]
    · have hc1 : (2 * r₁.1 + t₁.1) % (2 * k) ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
      simp [hc, hc1]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_swap_finset {α β : Type*} [Fintype α] (F : Finset β) (g : α → α → β → ℝ) :
    (∑ a₁ : α, ∑ a₂ : α, ∑ b ∈ F, g a₁ a₂ b) = ∑ b ∈ F, ∑ a₁ : α, ∑ a₂ : α, g a₁ a₂ b := by
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := F)]

/-- **1D wavelet column-orthonormality (`W₁ᵀ * W₁ = 1`)**: for every orthogonal wavelet filter
`f : OrthogonalWaveletFilter κ` and every coarse size `k : ℕ`, the stride-2 periodized analysis
and prolongation matrices satisfy `waveletAnalysis1D f.coeff k * waveletProlong1D f.coeff k = 1`.
-/
theorem waveletAnalysis1D_mul_prolong1D {κ : ℕ} (f : OrthogonalWaveletFilter κ) (k : ℕ) :
    waveletAnalysis1D f.coeff k * waveletProlong1D f.coeff k = 1 := by
  cases k with
  | zero => ext r; exact r.elim0
  | succ k' =>
    set k := k' + 1; ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [waveletProlong1D_apply, waveletAnalysis1D_apply]
    rw [sum_mul_ite_mod_eq (Nat.succ_pos k')]
    let F : Finset ℤ :=
      (Finset.Icc (-(κ : ℤ)) κ).filter (fun δ ↦ (k : ℤ) ∣ ((r₁.1 : ℤ) - r₂.1 - δ))
    have hsplit : ∀ t₁ t₂ : Fin κ,
        (if (2 * r₁.1 + t₁.1) % (2 * k) = (2 * r₂.1 + t₂.1) % (2 * k)
         then f.coeff t₁ * f.coeff t₂ else 0) =
        ∑ δ ∈ F, if (t₂.1 : ℤ) - t₁.1 = 2 * δ then f.coeff t₁ * f.coeff t₂ else 0 := by
      intro t₁ t₂; split_ifs with hmod
      · obtain ⟨δ₀, hδ₀_mem, hδ₀_dvd, hδ₀_diff⟩ := (mod_two_mul_eq_iff r₁ r₂ t₁ t₂).mp hmod
        have hF : δ₀ ∈ F := Finset.mem_filter.mpr ⟨hδ₀_mem, hδ₀_dvd⟩
        symm; rw [Finset.sum_eq_single δ₀]
        · exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hδ₀_diff)
        · intro δ _ hne; exact ite_eq_right_iff.mpr fun hdiff ↦ False.elim (hne (by omega))
        · intro hnot; exact False.elim (hnot hF)
      · symm; refine Finset.sum_eq_zero fun δ hδ ↦ ?_
        rcases Finset.mem_filter.mp hδ with ⟨hmem, hdvd⟩
        exact ite_eq_right_iff.mpr fun hdiff ↦
          False.elim (hmod ((mod_two_mul_eq_iff r₁ r₂ t₁ t₂).mpr ⟨δ, hmem, hdvd, hdiff⟩))
    rw [Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ hsplit t₁ t₂]
    rw [sum_swap_finset]; split_ifs with hr
    · subst hr
      have h0 : (0 : ℤ) ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      rw [Finset.sum_eq_single (0 : ℤ)
        (fun δ _ hne ↦ shiftPairSum_ne_zero f hne) (fun hnot ↦ False.elim (hnot h0))]
      exact shiftPairSum_zero f
    · refine Finset.sum_eq_zero fun δ hδ ↦ shiftPairSum_ne_zero f ?_
      rintro rfl; rcases Finset.mem_filter.mp hδ with ⟨_, hdvd⟩; rw [sub_zero] at hdvd
      have habs_dvd : k ∣ Int.natAbs ((r₁.1 : ℤ) - r₂.1) := by
        simpa using Int.natAbs_dvd_natAbs.mpr hdvd
      have hpos_abs : 0 < Int.natAbs ((r₁.1 : ℤ) - r₂.1) :=
        Int.natAbs_pos.mpr (sub_ne_zero.mpr (by intro heq; exact hr (Fin.ext (by omega))))
      have hle : k ≤ Int.natAbs ((r₁.1 : ℤ) - r₂.1) := Nat.le_of_dvd hpos_abs habs_dvd
      omega

/-- 1D Haar analysis-prolongation orthogonality: `W₁ᵀ * W₁ = 1`. -/
theorem haar_waveletAnalysis1D_mul_prolong1D (k : ℕ) :
    waveletAnalysis1D haarCoeffs k * waveletProlong1D haarCoeffs k = 1 :=
  waveletAnalysis1D_mul_prolong1D haarFilter k

/-- 1D Db4 analysis-prolongation orthogonality: `W₁ᵀ * W₁ = 1`. -/
theorem db4_waveletAnalysis1D_mul_prolong1D (k : ℕ) :
    waveletAnalysis1D db4Coeffs k * waveletProlong1D db4Coeffs k = 1 :=
  waveletAnalysis1D_mul_prolong1D db4Filter k

/-- 2D separable low-pass wavelet prolongation operator `W = W₁ ⊗ₖ W₁`. -/
def waveletProlong2D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    Matrix (Fin (2 * k) × Fin (2 * k)) (Fin k × Fin k) ℝ :=
  waveletProlong1D h k ⊗ₖ waveletProlong1D h k

/-- Definitional expansion of `waveletProlong2D`. -/
theorem waveletProlong2D_def {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    waveletProlong2D h k = waveletProlong1D h k ⊗ₖ waveletProlong1D h k := rfl

@[simp, grind =] theorem waveletProlong2D_apply {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (r : Fin (2 * k) × Fin (2 * k)) (c : Fin k × Fin k) :
    waveletProlong2D h k r c = waveletProlong1D h k r.1 c.1 * waveletProlong1D h k r.2 c.2 := rfl

/-- 2D separable low-pass wavelet restriction operator `Wᵀ = (W₁ ⊗ₖ W₁)ᵀ`. -/
def waveletRestrict2D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    Matrix (Fin k × Fin k) (Fin (2 * k) × Fin (2 * k)) ℝ :=
  (waveletProlong2D h k)ᵀ

/-- Definitional expansion of `waveletRestrict2D`. -/
theorem waveletRestrict2D_def {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    waveletRestrict2D h k = (waveletProlong2D h k)ᵀ := rfl

@[simp, grind =] theorem waveletRestrict2D_apply {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (r : Fin k × Fin k) (c : Fin (2 * k) × Fin (2 * k)) :
    waveletRestrict2D h k r c = waveletProlong2D h k c r := rfl

@[simp, grind =] theorem transpose_waveletProlong2D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    (waveletProlong2D h k)ᵀ = waveletRestrict2D h k := rfl

@[simp, grind =] theorem transpose_waveletRestrict2D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    (waveletRestrict2D h k)ᵀ = waveletProlong2D h k := rfl

/-- Kronecker product factorization `Wᵀ = W₁ᵀ ⊗ₖ W₁ᵀ` of the 2D wavelet restriction operator. -/
theorem waveletRestrict2D_eq_kronecker {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    waveletRestrict2D h k = waveletAnalysis1D h k ⊗ₖ waveletAnalysis1D h k := by
  rw [waveletRestrict2D_def, waveletProlong2D_def, Matrix.transpose_kronecker,
    transpose_waveletProlong1D]

/-- **2D wavelet column-orthonormality (`Wᵀ * W = 1`)**: for every orthogonal wavelet filter
`f : OrthogonalWaveletFilter κ` and every coarse grid dimension `k : ℕ`,
`waveletRestrict2D f.coeff k * waveletProlong2D f.coeff k = 1`. -/
theorem waveletRestrict2D_mul_prolong2D {κ : ℕ} (f : OrthogonalWaveletFilter κ) (k : ℕ) :
    waveletRestrict2D f.coeff k * waveletProlong2D f.coeff k = 1 := by
  rw [waveletRestrict2D_eq_kronecker, waveletProlong2D_def, ← Matrix.mul_kronecker_mul,
    waveletAnalysis1D_mul_prolong1D f k, Matrix.one_kronecker_one]

/-- **Approach X matrix-vectorization identity**: column-stacking vectorization of the 2D
separable prolongation `W₁ * X * W₁ᵀ` equals matrix-vector multiplication `(W₁ ⊗ₖ W₁) *ᵥ X.vec`. -/
theorem approachX_vec_eq_prolong2D_mulVec {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (X : Matrix (Fin k) (Fin k) ℝ) :
    (waveletProlong1D h k * X * (waveletProlong1D h k)ᵀ).vec =
      waveletProlong2D h k *ᵥ X.vec :=
  (Matrix.kronecker_mulVec_vec (waveletProlong1D h k) X (waveletProlong1D h k)).symm

private lemma haar_waveletAnalysis1D_apply (k : ℕ) (r : Fin k) (c : Fin (2 * k)) :
    waveletAnalysis1D haarCoeffs k r c =
      (if 2 * r.1 = c.1 then Real.sqrt 2 / 2 else 0) +
      (if 2 * r.1 + 1 = c.1 then Real.sqrt 2 / 2 else 0) := by
  rw [waveletAnalysis1D_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, add_zero, haarCoeffs_apply,
    Nat.mod_eq_of_lt (by omega : 2 * r.1 < 2 * k),
    Nat.mod_eq_of_lt (by omega : 2 * r.1 + 1 < 2 * k)]

private lemma haar_waveletAnalysis1D_mulVec (k : ℕ) (v : Fin (2 * k) → ℝ) (r : Fin k) :
    (waveletAnalysis1D haarCoeffs k *ᵥ v) r =
      (Real.sqrt 2 / 2) * (v ⟨2 * r.1, by omega⟩ + v ⟨2 * r.1 + 1, by omega⟩) := by
  simp only [Matrix.mulVec, dotProduct, haar_waveletAnalysis1D_apply]
  have hpt : ∀ c : Fin (2 * k),
      ((if 2 * r.1 = c.1 then Real.sqrt 2 / 2 else 0) +
       (if 2 * r.1 + 1 = c.1 then Real.sqrt 2 / 2 else 0)) * v c =
      (if c = ⟨2 * r.1, by omega⟩ then (Real.sqrt 2 / 2) * v c else 0) +
      (if c = ⟨2 * r.1 + 1, by omega⟩ then (Real.sqrt 2 / 2) * v c else 0) := fun c ↦ by
    split_ifs <;> try (exfalso; simp only [Fin.ext_iff] at *; omega)
    all_goals ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

private lemma mul_haar_prolong1D_apply (k : ℕ) (M : Matrix (Fin k) (Fin (2 * k)) ℝ) (r s : Fin k) :
    (M * waveletProlong1D haarCoeffs k) r s = (waveletAnalysis1D haarCoeffs k *ᵥ M r) s := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma haar_coarsen_1D_apply (k : ℕ) (T : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (r s : Fin k) :
    (waveletAnalysis1D haarCoeffs k * T * waveletProlong1D haarCoeffs k) r s =
      (1 / 2 : ℝ) *
        (T ⟨2 * r.1, by omega⟩ ⟨2 * s.1, by omega⟩ +
         T ⟨2 * r.1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ +
         T ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1, by omega⟩ +
         T ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩) := by
  have h1 : ∀ c : Fin (2 * k), (waveletAnalysis1D haarCoeffs k * T) r c =
      (Real.sqrt 2 / 2) * (T ⟨2 * r.1, by omega⟩ c + T ⟨2 * r.1 + 1, by omega⟩ c) := fun c ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      haar_waveletAnalysis1D_mulVec k (fun a ↦ T a c) r
  rw [mul_haar_prolong1D_apply, haar_waveletAnalysis1D_mulVec, h1, h1]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have halg : (Real.sqrt 2 / 2) *
      ((Real.sqrt 2 / 2) * (T ⟨2 * r.1, by omega⟩ ⟨2 * s.1, by omega⟩ +
        T ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1, by omega⟩) +
       (Real.sqrt 2 / 2) * (T ⟨2 * r.1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ +
        T ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩)) =
      (Real.sqrt 2 ^ 2 / 4) *
        (T ⟨2 * r.1, by omega⟩ ⟨2 * s.1, by omega⟩ +
         T ⟨2 * r.1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ +
         T ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1, by omega⟩ +
         T ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩) := by ring
  rw [halg, hsq]; norm_num

/-- **1D Haar Toeplitz preservation**: Galerkin coarsening `W₁ᵀ * T * W₁` of any 1D Toeplitz matrix
`T` under the Haar wavelet transform is again Toeplitz. -/
theorem haar_coarsen_isToeplitz {k : ℕ} {T : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hT : T.IsToeplitz) :
    (waveletAnalysis1D haarCoeffs k * T * waveletProlong1D haarCoeffs k).IsToeplitz := by
  rw [Matrix.isToeplitz_iff] at hT ⊢
  intro r s r' s' hrs; simp only [haar_coarsen_1D_apply]
  rw [hT ⟨2 * r.1, by omega⟩ ⟨2 * s.1, by omega⟩ ⟨2 * r'.1, by omega⟩ ⟨2 * s'.1, by omega⟩
      (by simp; omega),
    hT ⟨2 * r.1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ ⟨2 * r'.1, by omega⟩ ⟨2 * s'.1 + 1, by omega⟩
      (by simp; omega),
    hT ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1, by omega⟩ ⟨2 * r'.1 + 1, by omega⟩ ⟨2 * s'.1, by omega⟩
      (by simp; omega),
    hT ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩
      ⟨2 * r'.1 + 1, by omega⟩ ⟨2 * s'.1 + 1, by omega⟩ (by simp; omega)]

/-- **2D Haar Kronecker-product coarsening identity**: coarsening `T₁ ⊗ₖ T₂` by `waveletRestrict2D`
and `waveletProlong2D` factors as the Kronecker product of the 1D Haar-coarsened matrices. -/
theorem haar_coarsen_kronecker (k : ℕ) (T₁ T₂ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :
    waveletRestrict2D haarCoeffs k * (T₁ ⊗ₖ T₂) * waveletProlong2D haarCoeffs k =
      (waveletAnalysis1D haarCoeffs k * T₁ * waveletProlong1D haarCoeffs k) ⊗ₖ
        (waveletAnalysis1D haarCoeffs k * T₂ * waveletProlong1D haarCoeffs k) := by
  rw [waveletRestrict2D_eq_kronecker, waveletProlong2D_def, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

/-- **2D Haar block-Toeplitz preservation**: if `T₁` and `T₂` are 1D Toeplitz matrices, then
`waveletRestrict2D haarCoeffs k * (T₁ ⊗ₖ T₂) * waveletProlong2D haarCoeffs k` is the Kronecker
product of two 1D Toeplitz matrices. -/
theorem haar_coarsen_kronecker_isToeplitz {k : ℕ}
    {T₁ T₂ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hT₁ : T₁.IsToeplitz) (hT₂ : T₂.IsToeplitz) :
    ∃ C₁ C₂ : Matrix (Fin k) (Fin k) ℝ,
      C₁.IsToeplitz ∧ C₂.IsToeplitz ∧
      waveletRestrict2D haarCoeffs k * (T₁ ⊗ₖ T₂) * waveletProlong2D haarCoeffs k = C₁ ⊗ₖ C₂ :=
  ⟨_, _, haar_coarsen_isToeplitz hT₁, haar_coarsen_isToeplitz hT₂,
    haar_coarsen_kronecker k T₁ T₂⟩

end TransferOperators

/-! ### 3. 2D Discrete Gradient and Approach D Blockwise Auxiliary Transfer -/

section DiscreteGradientAndAuxTransfer

/-- 2D discrete gradient regularization operator `L = [I ⊗ₖ D; D ⊗ₖ I]` of size
`(m(m - 1) + (m - 1)m) × m²` acting on column-vectorized `m × m` images, built from the 1D
first-order forward-difference matrix `D = Matrix.neumannDiffMatrix m`. -/
def discreteGrad2D (m : ℕ) :
    Matrix ((Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m)) (Fin m × Fin m) ℝ :=
  Matrix.of (Sum.elim
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.neumannDiffMatrix m)
    (Matrix.neumannDiffMatrix m ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))

/-- Definitional expansion of `discreteGrad2D`. -/
theorem discreteGrad2D_def (m : ℕ) :
    discreteGrad2D m = Matrix.of (Sum.elim
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.neumannDiffMatrix m)
      (Matrix.neumannDiffMatrix m ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) := rfl

@[simp, grind =] theorem discreteGrad2D_apply_inl (m : ℕ)
    (p : Fin m × Fin (m - 1)) (q : Fin m × Fin m) :
    discreteGrad2D m (Sum.inl p) q =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.neumannDiffMatrix m) p q := rfl

@[simp, grind =] theorem discreteGrad2D_apply_inr (m : ℕ)
    (p : Fin (m - 1) × Fin m) (q : Fin m × Fin m) :
    discreteGrad2D m (Sum.inr p) q =
      (Matrix.neumannDiffMatrix m ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) p q := rfl

/-- Action of `discreteGrad2D m` on a vectorized 2D image `x : Fin m × Fin m → ℝ`. -/
theorem discreteGrad2D_mulVec (m : ℕ) (x : Fin m × Fin m → ℝ) :
    discreteGrad2D m *ᵥ x = Sum.elim
      (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.neumannDiffMatrix m) *ᵥ x)
      ((Matrix.neumannDiffMatrix m ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ x) := by
  ext r; rcases r with p | p <;> rfl

/-- Action of `discreteGrad2D m` on `X.vec` for a matrix `X : Matrix (Fin m) (Fin m) ℝ`:
the two blocks are `(D * X).vec` and `(X * Dᵀ).vec`. -/
theorem discreteGrad2D_mulVec_vec (m : ℕ) (X : Matrix (Fin m) (Fin m) ℝ) :
    discreteGrad2D m *ᵥ X.vec =
      Sum.elim (Matrix.neumannDiffMatrix m * X).vec (X * (Matrix.neumannDiffMatrix m)ᵀ).vec := by
  rw [discreteGrad2D_mulVec, Matrix.kronecker_mulVec_vec, Matrix.transpose_one,
    Matrix.mul_one, Matrix.kronecker_mulVec_vec, Matrix.one_mul]

private lemma const_of_neumannDiff_mulVec_eq_zero (m : ℕ) {v : Fin m → ℝ}
    (hv : Matrix.neumannDiffMatrix m *ᵥ v = 0) (i₁ i₂ : Fin m) : v i₁ = v i₂ := by
  have hL : Matrix.neumannLaplacian1D m *ᵥ v = 0 := by
    rw [Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]
  obtain ⟨c, hc⟩ := (Matrix.neumannLaplacian1D_mulVec_eq_zero_iff_const m v).mp hL
  exact (congr_fun hc i₁).trans (congr_fun hc i₂).symm

/-- **Kernel characterization of the 2D discrete gradient**: for `0 < m`,
`discreteGrad2D m *ᵥ x = 0` if and only if `x` is a constant image (`∃ c : ℝ, ∀ p, x p = c`). -/
theorem discreteGrad2D_mulVec_eq_zero_iff_const {m : ℕ} (hm : 0 < m) (x : Fin m × Fin m → ℝ) :
    discreteGrad2D m *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ p, x p = c := by
  let X : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ x (j, i)
  have hXvec : X.vec = x := rfl
  constructor
  · intro hx; rw [← hXvec, discreteGrad2D_mulVec_vec] at hx
    have hDx : (Matrix.neumannDiffMatrix m * X).vec = 0 :=
      funext fun p ↦ congr_fun hx (Sum.inl p)
    have hxDT : (X * (Matrix.neumannDiffMatrix m)ᵀ).vec = 0 :=
      funext fun p ↦ congr_fun hx (Sum.inr p)
    rw [Matrix.vec_eq_zero_iff] at hDx hxDT
    have hcol : ∀ (i₁ i₂ j : Fin m), X i₁ j = X i₂ j := fun i₁ i₂ j ↦
      const_of_neumannDiff_mulVec_eq_zero m (by
        ext r; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
          congr_fun (congr_fun hDx r) j) i₁ i₂
    have hrow : ∀ (i j₁ j₂ : Fin m), X i j₁ = X i j₂ := fun i j₁ j₂ ↦
      const_of_neumannDiff_mulVec_eq_zero m (by
        ext r; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
          congr_fun (congr_fun hxDT i) r) j₁ j₂
    let z : Fin m := ⟨0, hm⟩
    refine ⟨X z z, fun ⟨j, i⟩ ↦ ?_⟩
    change X i j = X z z
    exact (hcol i z j).trans (hrow z j z)
  · rintro ⟨c, hc⟩
    have hX : X = Matrix.of fun _ _ ↦ c := Matrix.ext fun i j ↦ hc (j, i)
    rw [← hXvec, discreteGrad2D_mulVec_vec, hX]
    have hconst : Matrix.neumannDiffMatrix m *ᵥ Function.const (Fin m) c = 0 := by
      ext r'; rw [Matrix.neumannDiffMatrix_mulVec]; simp
    have h1 : Matrix.neumannDiffMatrix m * (Matrix.of (fun _ _ ↦ c) : Matrix (Fin m) (Fin m) ℝ) =
        0 := by
      ext r j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun hconst r
    have h2 : (Matrix.of (fun _ _ ↦ c) : Matrix (Fin m) (Fin m) ℝ) *
        (Matrix.neumannDiffMatrix m)ᵀ = 0 := by
      ext i r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hconst r
    rw [h1, h2, Matrix.vec_zero]; ext p; rcases p with p | p <;> rfl

/-- Rectangular 1D wavelet prolongation restriction `W̃₁ : Matrix (Fin (2 * k - 1)) (Fin (k - 1)) ℝ`
consisting of the first `2 * k - 1` rows and `k - 1` columns of `waveletProlong1D h k`. -/
def rectWaveletProlong1D {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    Matrix (Fin (2 * k - 1)) (Fin (k - 1)) ℝ :=
  (waveletProlong1D h k).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))

/-- Definitional expansion of `rectWaveletProlong1D`. -/
theorem rectWaveletProlong1D_def {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    rectWaveletProlong1D h k =
      (waveletProlong1D h k).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) := rfl

@[simp, grind =] theorem rectWaveletProlong1D_apply {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (r : Fin (2 * k - 1)) (c : Fin (k - 1)) :
    rectWaveletProlong1D h k r c = waveletProlong1D h k ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := rfl

/-- Approach D blockwise linear auxiliary transfer operator `T` mapping coarse gradient-indexed
auxiliary vectors `[q_x; q_y]` at resolution `k` to fine gradient-indexed auxiliary vectors at
resolution `2 * k` via `(W₁ ⊗ₖ W̃₁)` on the first block and `(W̃₁ ⊗ₖ W₁)` on the second block. -/
def auxTransferOp {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ) :
    ((Fin k × Fin (k - 1)) ⊕ (Fin (k - 1) × Fin k) → ℝ) →ₗ[ℝ]
      ((Fin (2 * k) × Fin (2 * k - 1)) ⊕ (Fin (2 * k - 1) × Fin (2 * k)) → ℝ) where
  toFun q := Sum.elim
    ((waveletProlong1D h k ⊗ₖ rectWaveletProlong1D h k) *ᵥ (q ∘ Sum.inl))
    ((rectWaveletProlong1D h k ⊗ₖ waveletProlong1D h k) *ᵥ (q ∘ Sum.inr))
  map_add' q₁ q₂ := by
    ext r; rcases r with p | p
    · exact congr_fun (Matrix.mulVec_add _ (q₁ ∘ Sum.inl) (q₂ ∘ Sum.inl)) p
    · exact congr_fun (Matrix.mulVec_add _ (q₁ ∘ Sum.inr) (q₂ ∘ Sum.inr)) p
  map_smul' c q := by
    ext r; rcases r with p | p
    · exact congr_fun (Matrix.mulVec_smul _ c (q ∘ Sum.inl)) p
    · exact congr_fun (Matrix.mulVec_smul _ c (q ∘ Sum.inr)) p

/-- Definitional expansion of `auxTransferOp`. -/
theorem auxTransferOp_def {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (q : (Fin k × Fin (k - 1)) ⊕ (Fin (k - 1) × Fin k) → ℝ) :
    auxTransferOp h k q = Sum.elim
      ((waveletProlong1D h k ⊗ₖ rectWaveletProlong1D h k) *ᵥ (q ∘ Sum.inl))
      ((rectWaveletProlong1D h k ⊗ₖ waveletProlong1D h k) *ᵥ (q ∘ Sum.inr)) := rfl

@[simp, grind =] theorem auxTransferOp_apply {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (q : (Fin k × Fin (k - 1)) ⊕ (Fin (k - 1) × Fin k) → ℝ) :
    auxTransferOp h k q = Sum.elim
      ((waveletProlong1D h k ⊗ₖ rectWaveletProlong1D h k) *ᵥ (q ∘ Sum.inl))
      ((rectWaveletProlong1D h k ⊗ₖ waveletProlong1D h k) *ᵥ (q ∘ Sum.inr)) := rfl

/-- Blockwise evaluation of `auxTransferOp` on `Sum.elim qx qy`. -/
theorem auxTransferOp_sum_elim {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (qx : Fin k × Fin (k - 1) → ℝ) (qy : Fin (k - 1) × Fin k → ℝ) :
    auxTransferOp h k (Sum.elim qx qy) = Sum.elim
      ((waveletProlong1D h k ⊗ₖ rectWaveletProlong1D h k) *ᵥ qx)
      ((rectWaveletProlong1D h k ⊗ₖ waveletProlong1D h k) *ᵥ qy) := rfl

/-- **Approach D matrix-block transfer identity**: reshaping the coarse auxiliary blocks as matrices
`Q_x^{(i+1)} : Matrix (Fin (k - 1)) (Fin k) ℝ` and `Q_y^{(i+1)} : Matrix (Fin k) (Fin (k - 1)) ℝ`,
`auxTransferOp` computes `Q_x^{(i)} = W̃₁ Q_x^{(i+1)} W₁ᵀ` and `Q_y^{(i)} = W₁ Q_y^{(i+1)} W̃₁ᵀ`. -/
theorem auxTransferOp_matrix_form {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (Qx : Matrix (Fin (k - 1)) (Fin k) ℝ) (Qy : Matrix (Fin k) (Fin (k - 1)) ℝ) :
    auxTransferOp h k (Sum.elim Qx.vec Qy.vec) =
      Sum.elim
        (rectWaveletProlong1D h k * Qx * (waveletProlong1D h k)ᵀ).vec
        (waveletProlong1D h k * Qy * (rectWaveletProlong1D h k)ᵀ).vec := by
  rw [auxTransferOp_sum_elim, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec]

/-- **Split Bregman auxiliary difference linearity**: transferring `d` and `g` separately and
subtracting equals transferring `d - g` directly via `auxTransferOp`. -/
theorem auxTransferOp_sb_sub {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (d g : (Fin k × Fin (k - 1)) ⊕ (Fin (k - 1) × Fin k) → ℝ) :
    auxTransferOp h k (d - g) = auxTransferOp h k d - auxTransferOp h k g :=
  map_sub (auxTransferOp h k) d g

private lemma haar_waveletProlong1D_nonneg (k : ℕ) (a : Fin (2 * k)) (b : Fin k) :
    0 ≤ waveletProlong1D haarCoeffs k a b := by
  rw [waveletProlong1D_apply, haar_waveletAnalysis1D_apply]; positivity

private lemma haar_waveletProlong1D_half_pos (k : ℕ) (a : Fin (2 * k)) :
    0 < waveletProlong1D haarCoeffs k a ⟨a.1 / 2, by omega⟩ := by
  rw [waveletProlong1D_apply, haar_waveletAnalysis1D_apply]
  rcases Nat.even_or_odd' a.1 with ⟨q, hq | hq⟩
  · have hq1 : 2 * (a.1 / 2) = a.1 := by omega
    simp [hq1]
  · have hq1 : 2 * (a.1 / 2) ≠ a.1 := by omega
    have hq2 : 2 * (a.1 / 2) + 1 = a.1 := by omega
    simp [hq1, hq2]

private lemma haar_rectWaveletProlong1D_nonneg (k : ℕ) (a : Fin (2 * k - 1)) (b : Fin (k - 1)) :
    0 ≤ rectWaveletProlong1D haarCoeffs k a b :=
  haar_waveletProlong1D_nonneg k ⟨a.1, by omega⟩ ⟨b.1, by omega⟩

private lemma haar_rectWaveletProlong1D_half_pos {k : ℕ} (a : Fin (2 * k - 1))
    (ha : a.1 < 2 * k - 2) :
    0 < rectWaveletProlong1D haarCoeffs k a ⟨a.1 / 2, by omega⟩ :=
  haar_waveletProlong1D_half_pos k ⟨a.1, by omega⟩

/-- Entrywise nonnegativity is preserved by the Haar blockwise auxiliary transfer operator `T` for
every coarse dimension `k : ℕ`. -/
theorem auxTransferOp_haar_nonneg {k : ℕ}
    {q : (Fin k × Fin (k - 1)) ⊕ (Fin (k - 1) × Fin k) → ℝ} (hq : ∀ r, 0 ≤ q r) :
    ∀ r, 0 ≤ auxTransferOp haarCoeffs k q r := by
  intro r; rcases r with ⟨j, i⟩ | ⟨j, i⟩
  · simp only [auxTransferOp_apply, Sum.elim_inl, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Function.comp_apply]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg
      (mul_nonneg (haar_waveletProlong1D_nonneg k j p.1)
        (haar_rectWaveletProlong1D_nonneg k i p.2)) (hq (Sum.inl p))
  · simp only [auxTransferOp_apply, Sum.elim_inr, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Function.comp_apply]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg
      (mul_nonneg (haar_rectWaveletProlong1D_nonneg k j p.1)
        (haar_waveletProlong1D_nonneg k i p.2)) (hq (Sum.inr p))

/-- **Haar auxiliary positivity preservation**: for `2 ≤ k`, if every entry of `q` is strictly
positive, then `auxTransferOp haarCoeffs k q` is everywhere nonnegative and strictly positive on
every interior gradient entry (`i.1 < 2 * k - 2` for horizontal differences and `j.1 < 2 * k - 2`
for vertical differences). -/
theorem auxTransferOp_haar_pos {k : ℕ} (hk : 2 ≤ k)
    {q : (Fin k × Fin (k - 1)) ⊕ (Fin (k - 1) × Fin k) → ℝ} (hq : ∀ r, 0 < q r) :
    (∀ r, 0 ≤ auxTransferOp haarCoeffs k q r) ∧
      (∀ (j : Fin (2 * k)) (i : Fin (2 * k - 1)), i.1 < 2 * k - 2 →
        0 < auxTransferOp haarCoeffs k q (Sum.inl (j, i))) ∧
      (∀ (j : Fin (2 * k - 1)) (i : Fin (2 * k)), j.1 < 2 * k - 2 →
        0 < auxTransferOp haarCoeffs k q (Sum.inr (j, i))) := by
  refine ⟨auxTransferOp_haar_nonneg (fun r ↦ (hq r).le), ?_, ?_⟩
  · intro j i hi
    simp only [auxTransferOp_apply, Sum.elim_inl, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Function.comp_apply]
    let p₀ : Fin k × Fin (k - 1) := (⟨j.1 / 2, by omega⟩, ⟨i.1 / 2, by omega⟩)
    exact Finset.sum_pos' (fun p _ ↦ mul_nonneg
      (mul_nonneg (haar_waveletProlong1D_nonneg k j p.1)
        (haar_rectWaveletProlong1D_nonneg k i p.2)) (hq (Sum.inl p)).le)
      ⟨p₀, Finset.mem_univ p₀, mul_pos (mul_pos (haar_waveletProlong1D_half_pos k j)
        (haar_rectWaveletProlong1D_half_pos i hi)) (hq (Sum.inl p₀))⟩
  · intro j i hj
    simp only [auxTransferOp_apply, Sum.elim_inr, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Function.comp_apply]
    let p₀ : Fin (k - 1) × Fin k := (⟨j.1 / 2, by omega⟩, ⟨i.1 / 2, by omega⟩)
    exact Finset.sum_pos' (fun p _ ↦ mul_nonneg
      (mul_nonneg (haar_rectWaveletProlong1D_nonneg k j p.1)
        (haar_waveletProlong1D_nonneg k i p.2)) (hq (Sum.inr p)).le)
      ⟨p₀, Finset.mem_univ p₀, mul_pos (mul_pos (haar_rectWaveletProlong1D_half_pos j hj)
        (haar_waveletProlong1D_half_pos k i)) (hq (Sum.inr p₀))⟩

/-- At the truncated boundary index `2 * k - 2` (`1 ≤ k`), the rectangular Haar restriction
vanishes, so `auxTransferOp haarCoeffs k q` vanishes on that single boundary row/column slice. -/
theorem auxTransferOp_haar_boundary_eq_zero {k : ℕ} (hk : 1 ≤ k)
    (q : (Fin k × Fin (k - 1)) ⊕ (Fin (k - 1) × Fin k) → ℝ) :
    (∀ j : Fin (2 * k),
      auxTransferOp haarCoeffs k q (Sum.inl (j, ⟨2 * k - 2, by omega⟩)) = 0) ∧
    (∀ i : Fin (2 * k),
      auxTransferOp haarCoeffs k q (Sum.inr (⟨2 * k - 2, by omega⟩, i)) = 0) := by
  have hzero : ∀ b : Fin (k - 1),
      rectWaveletProlong1D haarCoeffs k ⟨2 * k - 2, by omega⟩ b = 0 := by
    intro b; rw [rectWaveletProlong1D_apply, waveletProlong1D_apply, haar_waveletAnalysis1D_apply]
    have h1 : 2 * b.1 ≠ 2 * k - 2 := by omega
    have h2 : 2 * b.1 + 1 ≠ 2 * k - 2 := by omega
    simp [h1, h2]
  constructor
  · intro j; simp only [auxTransferOp_apply, Sum.elim_inl, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, hzero, mul_zero, zero_mul, Finset.sum_const_zero]
  · intro i; simp only [auxTransferOp_apply, Sum.elim_inr, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, hzero, zero_mul, Finset.sum_const_zero]

end DiscreteGradientAndAuxTransfer

/-! ### 4. Multilevel Operator Hierarchy, Galerkin Inheritance, and Recursive V-Cycle -/

section MultilevelHierarchyAndVCycle

/-- Information transfer strategies in the multilevel framework: single-level baseline
(`approachI`), coarse-solution prolongation (`approachX`), and auxiliary-iterate transfer
(`approachD`). -/
inductive TransferStrategy | approachI | approachX | approachD deriving DecidableEq, Repr

/-- Multilevel interlevel transfer strategies used inside the recursive V-cycle: coarse-solution
transfer (`strategyX`) or solver-specific auxiliary transfer (`strategyD`). -/
inductive MultilevelStrategy | strategyX | strategyD deriving DecidableEq, Repr

namespace MultilevelStrategy

/-- Embedding of `MultilevelStrategy` into `TransferStrategy`. -/
def toTransferStrategy : MultilevelStrategy → TransferStrategy
  | .strategyX => .approachX | .strategyD => .approachD

/-- Definitional expansion of `MultilevelStrategy.toTransferStrategy`. -/
theorem toTransferStrategy_def (s : MultilevelStrategy) :
    s.toTransferStrategy =
      match s with | .strategyX => .approachX | .strategyD => .approachD := rfl

@[simp, grind =] theorem toTransferStrategy_strategyX :
    strategyX.toTransferStrategy = .approachX := rfl
@[simp, grind =] theorem toTransferStrategy_strategyD :
    strategyD.toTransferStrategy = .approachD := rfl

end MultilevelStrategy

/-- Five method combinations tested in the study: single-level baseline (`variantI`) and the four
multilevel combinations `HWT-D`, `HWT-X`, `DWT-D`, and `DWT-X`. -/
inductive MultilevelVariant
  | variantI | variantHWT_D | variantHWT_X | variantDWT_D | variantDWT_X
  deriving DecidableEq, Repr

namespace MultilevelVariant

/-- Information transfer strategy associated with each `MultilevelVariant`. -/
def transferStrategy : MultilevelVariant → TransferStrategy
  | .variantI => .approachI | .variantHWT_D => .approachD
  | .variantHWT_X => .approachX | .variantDWT_D => .approachD
  | .variantDWT_X => .approachX

/-- Definitional expansion of `MultilevelVariant.transferStrategy`. -/
theorem transferStrategy_def (v : MultilevelVariant) :
    v.transferStrategy = match v with
      | .variantI => .approachI | .variantHWT_D => .approachD
      | .variantHWT_X => .approachX | .variantDWT_D => .approachD
      | .variantDWT_X => .approachX := rfl

@[simp, grind =] theorem transferStrategy_variantI :
    variantI.transferStrategy = .approachI := rfl
@[simp, grind =] theorem transferStrategy_variantHWT_D :
    variantHWT_D.transferStrategy = .approachD := rfl
@[simp, grind =] theorem transferStrategy_variantHWT_X :
    variantHWT_X.transferStrategy = .approachX := rfl
@[simp, grind =] theorem transferStrategy_variantDWT_D :
    variantDWT_D.transferStrategy = .approachD := rfl
@[simp, grind =] theorem transferStrategy_variantDWT_X :
    variantDWT_X.transferStrategy = .approachX := rfl

/-- Wavelet family associated with each `MultilevelVariant` (`none` for `variantI`). -/
def waveletFamily : MultilevelVariant → Option WaveletFamily
  | .variantI => none | .variantHWT_D => some .haar
  | .variantHWT_X => some .haar | .variantDWT_D => some .db4
  | .variantDWT_X => some .db4

/-- Definitional expansion of `MultilevelVariant.waveletFamily`. -/
theorem waveletFamily_def (v : MultilevelVariant) :
    v.waveletFamily = match v with
      | .variantI => none | .variantHWT_D => some .haar
      | .variantHWT_X => some .haar | .variantDWT_D => some .db4
      | .variantDWT_X => some .db4 := rfl

@[simp, grind =] theorem waveletFamily_variantI : variantI.waveletFamily = none := rfl
@[simp, grind =] theorem waveletFamily_variantHWT_D :
    variantHWT_D.waveletFamily = some .haar := rfl
@[simp, grind =] theorem waveletFamily_variantHWT_X :
    variantHWT_X.waveletFamily = some .haar := rfl
@[simp, grind =] theorem waveletFamily_variantDWT_D :
    variantDWT_D.waveletFamily = some .db4 := rfl
@[simp, grind =] theorem waveletFamily_variantDWT_X :
    variantDWT_X.waveletFamily = some .db4 := rfl

end MultilevelVariant

/-- Single-step Galerkin coarse operator `A^{(i+1)} = Wᵀ A^{(i)} W` mapping a `(2k)² × (2k)²`
system matrix to a `k² × k²` coarse system matrix. -/
def coarseOperator {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (A : Matrix (Fin (2 * k) × Fin (2 * k)) (Fin (2 * k) × Fin (2 * k)) ℝ) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ :=
  waveletRestrict2D h k * A * waveletProlong2D h k

/-- Definitional expansion of `coarseOperator`. -/
theorem coarseOperator_def {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (A : Matrix (Fin (2 * k) × Fin (2 * k)) (Fin (2 * k) × Fin (2 * k)) ℝ) :
    coarseOperator h k A = waveletRestrict2D h k * A * waveletProlong2D h k := rfl

/-- Single-step restricted right-hand side `b^{(i+1)} = Wᵀ *ᵥ b^{(i)}`. -/
def coarseRhs {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (b : Fin (2 * k) × Fin (2 * k) → ℝ) : Fin k × Fin k → ℝ :=
  waveletRestrict2D h k *ᵥ b

/-- Definitional expansion of `coarseRhs`. -/
theorem coarseRhs_def {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (b : Fin (2 * k) × Fin (2 * k) → ℝ) :
    coarseRhs h k b = waveletRestrict2D h k *ᵥ b := rfl

/-- **Galerkin symmetry inheritance**: if `A` is symmetric, then `coarseOperator h k A = Wᵀ A W` is
also symmetric. -/
theorem coarseOperator_isSymm {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    {A : Matrix (Fin (2 * k) × Fin (2 * k)) (Fin (2 * k) × Fin (2 * k)) ℝ} (hA : A.IsSymm) :
    (coarseOperator h k A).IsSymm := by
  rw [coarseOperator_def, waveletRestrict2D_def, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- **Galerkin positive-semidefiniteness inheritance**: if `A` is positive semidefinite, then
`coarseOperator h k A = Wᵀ A W` is positive semidefinite. -/
theorem coarseOperator_posSemidef {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    {A : Matrix (Fin (2 * k) × Fin (2 * k)) (Fin (2 * k) × Fin (2 * k)) ℝ}
    (hA : A.PosSemidef) :
    (coarseOperator h k A).PosSemidef := by
  rw [coarseOperator_def, waveletRestrict2D_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same (waveletProlong2D h k)

/-- **Galerkin positive-definiteness inheritance**: for any orthogonal wavelet filter
`f : OrthogonalWaveletFilter κ`, if `A` is positive definite, then `coarseOperator f.coeff k A` is
positive definite. -/
theorem coarseOperator_posDef {κ : ℕ} (f : OrthogonalWaveletFilter κ) (k : ℕ)
    {A : Matrix (Fin (2 * k) × Fin (2 * k)) (Fin (2 * k) × Fin (2 * k)) ℝ} (hA : A.PosDef) :
    (coarseOperator f.coeff k A).PosDef := by
  rw [coarseOperator_def, waveletRestrict2D_def]
  have hinj : Function.Injective (waveletProlong2D f.coeff k).mulVec := by
    intro x y hxy
    have hmul : waveletRestrict2D f.coeff k *ᵥ (waveletProlong2D f.coeff k *ᵥ x) =
        waveletRestrict2D f.coeff k *ᵥ (waveletProlong2D f.coeff k *ᵥ y) :=
      congrArg (waveletRestrict2D f.coeff k *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, waveletRestrict2D_mul_prolong2D f k] using hmul
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same hinj

private lemma dotProduct_coarseOperator_mulVec {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (A : Matrix (Fin (2 * k) × Fin (2 * k)) (Fin (2 * k) × Fin (2 * k)) ℝ)
    (x : Fin k × Fin k → ℝ) :
    dotProduct x (coarseOperator h k A *ᵥ x) =
      dotProduct (waveletProlong2D h k *ᵥ x) (A *ᵥ (waveletProlong2D h k *ᵥ x)) := by
  rw [coarseOperator_def, waveletRestrict2D_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_coarseRhs {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (b : Fin (2 * k) × Fin (2 * k) → ℝ) (x : Fin k × Fin k → ℝ) :
    dotProduct x (coarseRhs h k b) = dotProduct (waveletProlong2D h k *ᵥ x) b := by
  rw [coarseRhs_def, waveletRestrict2D_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **Galerkin variational identity**: for any coarse vector `x : Fin k × Fin k → ℝ`, the coarse
quadratic energy `x ⬝ᵥ (A_c *ᵥ x) - 2 (x ⬝ᵥ b_c)` equals the fine quadratic energy evaluated at the
prolongated iterate `W *ᵥ x`. -/
theorem coarseOperator_variational_eq {κ : ℕ} (h : Fin κ → ℝ) (k : ℕ)
    (A : Matrix (Fin (2 * k) × Fin (2 * k)) (Fin (2 * k) × Fin (2 * k)) ℝ)
    (b : Fin (2 * k) × Fin (2 * k) → ℝ) (x : Fin k × Fin k → ℝ) :
    dotProduct x (coarseOperator h k A *ᵥ x) - 2 * dotProduct x (coarseRhs h k b) =
      dotProduct (waveletProlong2D h k *ᵥ x) (A *ᵥ (waveletProlong2D h k *ᵥ x)) -
        2 * dotProduct (waveletProlong2D h k *ᵥ x) b := by
  rw [dotProduct_coarseOperator_mulVec, dotProduct_coarseRhs]

/-- Index equivalence identifying `Fin (2 ^ (p - i)) × Fin (2 ^ (p - i))` with
`Fin (2 * 2 ^ (p - (i + 1))) × Fin (2 * 2 ^ (p - (i + 1)))` when `i < p`. -/
def levelStepEquiv (p i : ℕ) (hi : i < p) :
    Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)) ≃
      Fin (2 * 2 ^ (p - (i + 1))) × Fin (2 * 2 ^ (p - (i + 1))) :=
  have hdim : 2 * 2 ^ (p - (i + 1)) = 2 ^ (p - i) := by
    rw [← pow_succ', show p - (i + 1) + 1 = p - i by omega]
  (finCongr hdim.symm).prodCongr (finCongr hdim.symm)

/-- Index equivalence identifying the gradient-indexed auxiliary spaces between level `i + 1`
(dimension `2 ^ (p - (i + 1))`) and level `i` (dimension `2 ^ (p - i)`) when `i < p`. -/
def auxStepEquiv (p i : ℕ) (hi : i < p) :
    (Fin (2 * 2 ^ (p - (i + 1))) × Fin (2 * 2 ^ (p - (i + 1)) - 1)) ⊕
      (Fin (2 * 2 ^ (p - (i + 1)) - 1) × Fin (2 * 2 ^ (p - (i + 1)))) ≃
    (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i) - 1)) ⊕
      (Fin (2 ^ (p - i) - 1) × Fin (2 ^ (p - i))) :=
  have hdim : 2 * 2 ^ (p - (i + 1)) = 2 ^ (p - i) := by
    rw [← pow_succ', show p - (i + 1) + 1 = p - i by omega]
  let e1 := finCongr hdim; let e2 := finCongr (congrArg (· - 1) hdim)
  (e1.prodCongr e2).sumCongr (e2.prodCongr e1)

/-- Recursive multilevel operator hierarchy `A^{(i)}` of dimension `2 ^ (p - i)` for `0 ≤ i ≤ p`.
-/
def levelOperator {κ : ℕ} (h : Fin κ → ℝ) (p : ℕ) :
    (i : ℕ) →
    Matrix (Fin (2 ^ p) × Fin (2 ^ p)) (Fin (2 ^ p) × Fin (2 ^ p)) ℝ →
    Matrix (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i))) (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i))) ℝ
  | 0, A => A
  | i + 1, A =>
    if hi : i < p then
      coarseOperator h (2 ^ (p - (i + 1)))
        ((levelOperator h p i A).reindex (levelStepEquiv p i hi) (levelStepEquiv p i hi))
    else 0

@[simp, grind =] theorem levelOperator_zero {κ : ℕ} (h : Fin κ → ℝ) (p : ℕ)
    (A : Matrix (Fin (2 ^ p) × Fin (2 ^ p)) (Fin (2 ^ p) × Fin (2 ^ p)) ℝ) :
    levelOperator h p 0 A = A := rfl

/-- Coarsening step for `levelOperator` when `i < p`. -/
theorem levelOperator_succ {κ : ℕ} (h : Fin κ → ℝ) (p i : ℕ) (hi : i < p)
    (A : Matrix (Fin (2 ^ p) × Fin (2 ^ p)) (Fin (2 ^ p) × Fin (2 ^ p)) ℝ) :
    levelOperator h p (i + 1) A =
      coarseOperator h (2 ^ (p - (i + 1)))
        ((levelOperator h p i A).reindex (levelStepEquiv p i hi) (levelStepEquiv p i hi)) := by
  rw [levelOperator, dite_eq_left hi]

/-- Recursive multilevel right-hand side hierarchy `b^{(i)}` of dimension `2 ^ (p - i)` for
`0 ≤ i ≤ p`. -/
def levelRhs {κ : ℕ} (h : Fin κ → ℝ) (p : ℕ) :
    (i : ℕ) → (Fin (2 ^ p) × Fin (2 ^ p) → ℝ) → (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)) → ℝ)
  | 0, b => b
  | i + 1, b =>
    if hi : i < p then
      coarseRhs h (2 ^ (p - (i + 1))) (levelRhs h p i b ∘ (levelStepEquiv p i hi).symm)
    else 0

@[simp, grind =] theorem levelRhs_zero {κ : ℕ} (h : Fin κ → ℝ) (p : ℕ)
    (b : Fin (2 ^ p) × Fin (2 ^ p) → ℝ) :
    levelRhs h p 0 b = b := rfl

/-- Coarsening step for `levelRhs` when `i < p`. -/
theorem levelRhs_succ {κ : ℕ} (h : Fin κ → ℝ) (p i : ℕ) (hi : i < p)
    (b : Fin (2 ^ p) × Fin (2 ^ p) → ℝ) :
    levelRhs h p (i + 1) b =
      coarseRhs h (2 ^ (p - (i + 1))) (levelRhs h p i b ∘ (levelStepEquiv p i hi).symm) := by
  rw [levelRhs, dite_eq_left hi]

/-- Symmetry is inherited across all levels `i ≤ p` of `levelOperator`. -/
theorem levelOperator_isSymm {κ : ℕ} (h : Fin κ → ℝ) (p : ℕ) :
    ∀ (i : ℕ), i ≤ p →
      ∀ {A : Matrix (Fin (2 ^ p) × Fin (2 ^ p)) (Fin (2 ^ p) × Fin (2 ^ p)) ℝ},
        A.IsSymm → (levelOperator h p i A).IsSymm
  | 0, _, _, hA => hA
  | i + 1, hip, A, hA => by
    have hi : i < p := Nat.lt_of_succ_le hip; rw [levelOperator_succ h p i hi A]
    exact coarseOperator_isSymm h (2 ^ (p - (i + 1)))
      ((levelOperator_isSymm h p i (Nat.le_of_lt hi) hA).submatrix _)

/-- Positive semidefiniteness is inherited across all levels `i ≤ p` of `levelOperator`. -/
theorem levelOperator_posSemidef {κ : ℕ} (h : Fin κ → ℝ) (p : ℕ) :
    ∀ (i : ℕ), i ≤ p →
      ∀ {A : Matrix (Fin (2 ^ p) × Fin (2 ^ p)) (Fin (2 ^ p) × Fin (2 ^ p)) ℝ},
        A.PosSemidef → (levelOperator h p i A).PosSemidef
  | 0, _, _, hA => hA
  | i + 1, hip, A, hA => by
    have hi : i < p := Nat.lt_of_succ_le hip; rw [levelOperator_succ h p i hi A]
    exact coarseOperator_posSemidef h (2 ^ (p - (i + 1)))
      ((levelOperator_posSemidef h p i (Nat.le_of_lt hi) hA).submatrix _)

/-- Positive definiteness is inherited across all levels `i ≤ p` of `levelOperator` for any
orthogonal wavelet filter `f : OrthogonalWaveletFilter κ`. -/
theorem levelOperator_posDef {κ : ℕ} (f : OrthogonalWaveletFilter κ) (p : ℕ) :
    ∀ (i : ℕ), i ≤ p →
      ∀ {A : Matrix (Fin (2 ^ p) × Fin (2 ^ p)) (Fin (2 ^ p) × Fin (2 ^ p)) ℝ},
        A.PosDef → (levelOperator f.coeff p i A).PosDef
  | 0, _, _, hA => hA
  | i + 1, hip, A, hA => by
    have hi : i < p := Nat.lt_of_succ_le hip; rw [levelOperator_succ f.coeff p i hi A]
    exact coarseOperator_posDef f (2 ^ (p - (i + 1)))
      ((levelOperator_posDef f p i (Nat.le_of_lt hi) hA).submatrix
        (levelStepEquiv p i hi).symm.injective)

/-- Type of a resolution-`m` inner solver taking `(A, b, x₀, q₀)` (system operator, right-hand
side, initial image iterate, and initial auxiliary vector) and returning `(x, q)`. -/
abbrev LevelSolver (m : ℕ) : Type :=
  Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ →
    (Fin m × Fin m → ℝ) → (Fin m × Fin m → ℝ) →
    ((Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m) → ℝ) →
    (Fin m × Fin m → ℝ) × ((Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m) → ℝ)

/-- Structural recursion helper for `mgmVCycle` indexed by remaining levels `d = n - i`. -/
def mgmVCycleAux {κ : ℕ} (h : Fin κ → ℝ) (s : MultilevelStrategy)
    (solve : ∀ m : ℕ, LevelSolver m) (p n : ℕ) (hnp : n ≤ p) :
    (d i : ℕ) → i + d = n →
    Matrix (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)))
      (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i))) ℝ →
    (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)) → ℝ) →
    (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)) → ℝ) ×
      ((Fin (2 ^ (p - i)) × Fin (2 ^ (p - i) - 1)) ⊕
        (Fin (2 ^ (p - i) - 1) × Fin (2 ^ (p - i))) → ℝ)
  | 0, i, _, A, b => solve (2 ^ (p - i)) A b 0 0
  | d + 1, i, h_eq, A, b =>
    have hi_lt_p : i < p := by omega
    let k := 2 ^ (p - (i + 1)); let e := levelStepEquiv p i hi_lt_p
    let A_coarse := coarseOperator h k (A.reindex e e)
    let b_coarse := coarseRhs h k (b ∘ e.symm)
    let coarseRes := mgmVCycleAux h s solve p n hnp d (i + 1) (by omega) A_coarse b_coarse
    match s with
    | .strategyX => solve (2 ^ (p - i)) A b ((waveletProlong2D h k *ᵥ coarseRes.1) ∘ e) 0
    | .strategyD =>
      solve (2 ^ (p - i)) A b 0 ((auxTransferOp h k coarseRes.2) ∘ (auxStepEquiv p i hi_lt_p).symm)

/-- **Recursive Multilevel V-Cycle (`MGM`)**: recurses from current level `i` down to the coarsest
level `n ≤ p`, solving directly at `i = n` and otherwise coarsening `(A, b)` via
`coarseOperator`/`coarseRhs`, recursing to `i + 1`, and prolongating either the coarse solution
(`strategyX`) or the coarse auxiliary vector (`strategyD`) to initialize the level-`i` solve. -/
def mgmVCycle {κ : ℕ} (h : Fin κ → ℝ) (s : MultilevelStrategy)
    (solve : ∀ m : ℕ, LevelSolver m)
    (p n i : ℕ) (hin : i ≤ n) (hnp : n ≤ p)
    (A : Matrix (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)))
      (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i))) ℝ)
    (b : Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)) → ℝ) :
    (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)) → ℝ) ×
      ((Fin (2 ^ (p - i)) × Fin (2 ^ (p - i) - 1)) ⊕
        (Fin (2 ^ (p - i) - 1) × Fin (2 ^ (p - i))) → ℝ) :=
  mgmVCycleAux h s solve p n hnp (n - i) i (Nat.add_sub_of_le hin) A b

/-- **Coarsest-level base equation (`i = n`) for `mgmVCycle`**. -/
theorem mgmVCycle_base {κ : ℕ} (h : Fin κ → ℝ) (s : MultilevelStrategy)
    (solve : ∀ m : ℕ, LevelSolver m) (p n : ℕ) (hnn : n ≤ n) (hnp : n ≤ p)
    (A : Matrix (Fin (2 ^ (p - n)) × Fin (2 ^ (p - n)))
      (Fin (2 ^ (p - n)) × Fin (2 ^ (p - n))) ℝ)
    (b : Fin (2 ^ (p - n)) × Fin (2 ^ (p - n)) → ℝ) :
    mgmVCycle h s solve p n n hnn hnp A b = solve (2 ^ (p - n)) A b 0 0 := by
  simp [mgmVCycle, mgmVCycleAux]

/-- **Recursive V-cycle step under Approach X (`strategyX`)**: for `i < n`, `mgmVCycle` solves the
coarsened system at level `i + 1`, prolongates the coarse solution via `waveletProlong2D`, and
initializes the level-`i` solver with the prolongated image iterate. -/
theorem mgmVCycle_step_strategyX {κ : ℕ} (h : Fin κ → ℝ) (solve : ∀ m : ℕ, LevelSolver m)
    (p n i : ℕ) (hin_le : i ≤ n) (hin : i < n) (hnp : n ≤ p)
    (A : Matrix (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)))
      (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i))) ℝ)
    (b : Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)) → ℝ) :
    let hi := lt_of_lt_of_le hin hnp; let k := 2 ^ (p - (i + 1)); let e := levelStepEquiv p i hi
    let coarseRes := mgmVCycle h .strategyX solve p n (i + 1) hin hnp
      (coarseOperator h k (A.reindex e e)) (coarseRhs h k (b ∘ e.symm))
    mgmVCycle h .strategyX solve p n i hin_le hnp A b =
      solve (2 ^ (p - i)) A b ((waveletProlong2D h k *ᵥ coarseRes.1) ∘ e) 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
  have h1 : i + (d + 1) - i = d + 1 := by omega
  have h2 : i + (d + 1) - (i + 1) = d := by omega
  simp [mgmVCycle, h1, h2, mgmVCycleAux]

/-- **Recursive V-cycle step under Approach D (`strategyD`)**: for `i < n`, `mgmVCycle` solves the
coarsened system at level `i + 1`, transfers the coarse auxiliary vector via `auxTransferOp`, and
initializes the level-`i` solver with the transferred auxiliary iterate. -/
theorem mgmVCycle_step_strategyD {κ : ℕ} (h : Fin κ → ℝ) (solve : ∀ m : ℕ, LevelSolver m)
    (p n i : ℕ) (hin_le : i ≤ n) (hin : i < n) (hnp : n ≤ p)
    (A : Matrix (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)))
      (Fin (2 ^ (p - i)) × Fin (2 ^ (p - i))) ℝ)
    (b : Fin (2 ^ (p - i)) × Fin (2 ^ (p - i)) → ℝ) :
    let hi := lt_of_lt_of_le hin hnp; let k := 2 ^ (p - (i + 1)); let e := levelStepEquiv p i hi
    let coarseRes := mgmVCycle h .strategyD solve p n (i + 1) hin hnp
      (coarseOperator h k (A.reindex e e)) (coarseRhs h k (b ∘ e.symm))
    mgmVCycle h .strategyD solve p n i hin_le hnp A b =
      solve (2 ^ (p - i)) A b 0
        ((auxTransferOp h k coarseRes.2) ∘ (auxStepEquiv p i hi).symm) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
  have h1 : i + (d + 1) - i = d + 1 := by omega
  have h2 : i + (d + 1) - (i + 1) = d := by omega
  simp [mgmVCycle, h1, h2, mgmVCycleAux]

/-- **Two-level `4 × 4` intended-domain witness**: for a positive-definite `4 × 4` (`p = 2`)
blurring operator `A` and a one-level V-cycle (`n = 1`, coarsening `4 × 4` to `2 × 2`), both Haar
and Db4 filters yield a positive-definite coarse operator `levelOperator (familyCoeffs w) 2 1 A`
and match the explicit two-level Approach X prolongation recursion. -/
theorem two_level_four_by_four_witness (w : WaveletFamily)
    {A : Matrix (Fin (2 ^ 2) × Fin (2 ^ 2)) (Fin (2 ^ 2) × Fin (2 ^ 2)) ℝ}
    (hA : A.PosDef) (b : Fin (2 ^ 2) × Fin (2 ^ 2) → ℝ)
    (solve : ∀ m : ℕ, LevelSolver m) :
    (levelOperator (familyCoeffs w) 2 1 A).PosDef ∧
    (mgmVCycle (familyCoeffs w) .strategyX solve 2 1 0 (by decide) (by decide) A b).1 =
      (solve (2 ^ (2 - 0)) A b
        ((waveletProlong2D (familyCoeffs w) (2 ^ (2 - (0 + 1))) *ᵥ
          (solve (2 ^ (2 - 1)) (levelOperator (familyCoeffs w) 2 1 A)
            (levelRhs (familyCoeffs w) 2 1 b) 0 0).1) ∘
          levelStepEquiv 2 0 (by decide)) 0).1 := by
  have hpos : (levelOperator (familyCoeffs w) 2 1 A).PosDef := by
    have h := levelOperator_posDef (familyFilter w) 2 1 (by decide) hA
    rwa [familyFilter_coeff] at h
  refine ⟨hpos, ?_⟩
  rw [mgmVCycle, mgmVCycleAux, mgmVCycleAux]
  refine congrArg Prod.fst (congrArg (fun x ↦ solve (2 ^ (2 - 0)) A b x 0) ?_)
  have heq : ∀ h : 0 < 2, levelStepEquiv 2 0 h = levelStepEquiv 2 0 (by decide) := fun _ ↦ rfl
  rw [heq]
  refine congrArg (· ∘ levelStepEquiv 2 0 (by decide))
    (congrArg (waveletProlong2D (familyCoeffs w) (2 ^ (2 - (0 + 1))) *ᵥ ·)
      (congrArg Prod.fst ?_))
  rw [levelOperator_succ (familyCoeffs w) 2 0 (by decide) A,
    levelRhs_succ (familyCoeffs w) 2 0 (by decide) b, levelOperator_zero, levelRhs_zero]

end MultilevelHierarchyAndVCycle

end Papers.arxiv_2608_17123
