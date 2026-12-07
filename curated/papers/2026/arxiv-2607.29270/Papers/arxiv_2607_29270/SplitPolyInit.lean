module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2607_29270.ChebyshevFallback
public import Papers.arxiv_2607_29270.PolyInit
public import Papers.arxiv_2607_29270.SplitNewtonSchulz

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Split-Quaternion Polynomial Initialization, Safe Fallback, and Prescribed-Spectrum Witnesses

Formalizes Section 4.5 split-quaternion polynomial initialization compatibility, Algorithm 4 and
Remark 4.7, and the Example 6.4 prescribed-spectrum construction from
Ahmadi-Asl, Leplat, and Alkousa (*"Iterative Methods for Computing the Moore--Penrose Inverse of
Split-Quaternion Matrices with Applications"*, `arXiv:2607.29270`).

## Main declarations

* `Papers.arxiv_2607_29270.realRep_conjITranspose_mul_self`,
  `Papers.arxiv_2607_29270.realRep_mul_conjITranspose_self`,
  `Papers.arxiv_2607_29270.splitPolyInitCol`, `Papers.arxiv_2607_29270.splitPolyInitRow`,
  `Papers.arxiv_2607_29270.realRep_splitPolyInitCol`,
  `Papers.arxiv_2607_29270.realRep_splitPolyInitRow`,
  `Papers.arxiv_2607_29270.nativeSplitNsIter`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_eq_nativeSplitNsIter`,
  `Papers.arxiv_2607_29270.tendsto_frobNorm_nativeSplitNsIter_polyInitCol`,
  `Papers.arxiv_2607_29270.tendsto_frobNorm_nativeSplitNsIter_polyInitRow`: split-quaternion
  Gram/polynomial intertwining under `realRep` and native polynomial Newton--Schulz convergence.
* `Papers.arxiv_2607_29270.safePolyOrFallbackInit`,
  `Papers.arxiv_2607_29270.safePolyOrFallbackInit_zero_matrix`,
  `Papers.arxiv_2607_29270.nativeSplitNsIter_safePolyOrFallbackInit_zero`,
  `Papers.arxiv_2607_29270.tendsto_frobNorm_safePolyOrFallbackInit`: guarded polynomial
  initialization with scaled-transpose fallback (Algorithm 4 and Remark 4.7).
* `Papers.arxiv_2607_29270.conjI_mul_self_cos_add_sin_i`,
  `Papers.arxiv_2607_29270.conjI_mul_self_cos_j_add_sin_k`,
  `Papers.arxiv_2607_29270.prescribedSpectrumSplitMatrix`,
  `Papers.arxiv_2607_29270.prescribedSpectrumSplitMatrix_conjITranspose_mul_self`,
  `Papers.arxiv_2607_29270.prescribedSpectrumSplitMatrix_realRep_transpose_mul_self`,
  `Papers.arxiv_2607_29270.exampleSplitMatrix`,
  `Papers.arxiv_2607_29270.exampleSplitMatrix_convergence_witness`: prescribed-spectrum
  split-quaternion construction and concrete four-component witness (Example 6.4).

## Source correspondence

* Section 4.5 (`\label{eq:column-structure-poly}`, `main_split_Q_for_proofreading.tex`):
  `realRep_conjITranspose_mul_self`, `realRep_mul_conjITranspose_self`, `splitPolyInitCol`,
  `splitPolyInitRow`, `realRep_splitPolyInitCol`, `realRep_splitPolyInitRow`, `nativeSplitNsIter`,
  `splitQuatBenIsraelIter_eq_nativeSplitNsIter`, `realRep_nativeSplitNsIter`,
  `one_sub_mul_nativeSplitNsIter`, `one_sub_nativeSplitNsIter_mul`,
  `tendsto_frobNorm_nativeSplitNsIter_polyInitCol`,
  `tendsto_frobNorm_nativeSplitNsIter_polyInitRow`.
* Algorithm 4 and Remark 4.7:
  `safePolyOrFallbackInit`, `nativeSplitNsIter_zero_matrix`,
  `safePolyOrFallbackInit_zero_matrix`, `nativeSplitNsIter_safePolyOrFallbackInit_zero`,
  `tendsto_frobNorm_safePolyOrFallbackInit`.
* Example 6.4: `conjI_mul_self_cos_add_sin_i`, `conjI_mul_self_cos_j_add_sin_k`,
  `prescribedSpectrumSplitMatrix`, `prescribedSpectrumSplitMatrix_conjITranspose_mul_self`,
  `prescribedSpectrumSplitMatrix_realRep_transpose_mul_self`, `exampleSplitMatrix`,
  `exampleSplitMatrix_components_ne_zero`, `exampleSplitMatrix_conjITranspose_mul_self`,
  `exampleSplitMatrix_full_col_rank`, `exampleSplitMatrix_sigmaNorm2`,
  `exampleSplitMatrix_convergence_witness`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2607_29270

/-! ### 1. Split-quaternion polynomial initialization compatibility (Section 4.5) -/

section SplitPolyCompatibility

variable {m n : Type*}

/-- Real representation of the column Gram matrix `A^H * A`: `(A^H * A)^σ = (A^σ)^T * A^σ`. -/
theorem realRep_conjITranspose_mul_self [Fintype m] (A : Matrix m n (SplitQuaternion ℝ)) :
    realRep (Matrix.conjITranspose A * A) = (realRep A)ᵀ * realRep A := by
  rw [realRep_mul, realRep_conjITranspose]

/-- Real representation of the row Gram matrix `A * A^H`: `(A * A^H)^σ = A^σ * (A^σ)^T`. -/
theorem realRep_mul_conjITranspose_self [Fintype n] (A : Matrix m n (SplitQuaternion ℝ)) :
    realRep (A * Matrix.conjITranspose A) = realRep A * (realRep A)ᵀ := by
  rw [realRep_mul, realRep_conjITranspose]

variable [Fintype m] [Fintype n]

/-- Native split-quaternion full-column-rank polynomial initializer:
`ρ⁻¹ • (Polynomial.aeval (ρ⁻¹ • (A^H * A)) poly * A^H)`. -/
noncomputable def splitPolyInitCol [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ)) (ρ : ℝ)
    (poly : Polynomial ℝ) : Matrix n m (SplitQuaternion ℝ) :=
  ρ⁻¹ • (Polynomial.aeval (ρ⁻¹ • (Matrix.conjITranspose A * A)) poly * Matrix.conjITranspose A)

/-- Definitional expansion of `splitPolyInitCol`. -/
theorem splitPolyInitCol_def [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ)) (ρ : ℝ)
    (poly : Polynomial ℝ) :
    splitPolyInitCol A ρ poly = ρ⁻¹ •
      (Polynomial.aeval (ρ⁻¹ • (Matrix.conjITranspose A * A)) poly * Matrix.conjITranspose A) := by
  rfl

/-- Native split-quaternion full-row-rank polynomial initializer:
`ρ⁻¹ • (A^H * Polynomial.aeval (ρ⁻¹ • (A * A^H)) poly)`. -/
noncomputable def splitPolyInitRow [DecidableEq m] (A : Matrix m n (SplitQuaternion ℝ)) (ρ : ℝ)
    (poly : Polynomial ℝ) : Matrix n m (SplitQuaternion ℝ) :=
  ρ⁻¹ • (Matrix.conjITranspose A * Polynomial.aeval (ρ⁻¹ • (A * Matrix.conjITranspose A)) poly)

/-- Definitional expansion of `splitPolyInitRow`. -/
theorem splitPolyInitRow_def [DecidableEq m] (A : Matrix m n (SplitQuaternion ℝ)) (ρ : ℝ)
    (poly : Polynomial ℝ) :
    splitPolyInitRow A ρ poly = ρ⁻¹ •
      (Matrix.conjITranspose A * Polynomial.aeval (ρ⁻¹ • (A * Matrix.conjITranspose A)) poly) := by
  rfl

/-- Compatibility of `splitPolyInitCol` with `realRep`:
`(splitPolyInitCol A ρ poly)^σ = ρ⁻¹ • (p(ρ⁻¹ • (A^σ)^T A^σ) * (A^σ)^T)`. -/
@[simp] theorem realRep_splitPolyInitCol [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ))
    (ρ : ℝ) (poly : Polynomial ℝ) :
    realRep (splitPolyInitCol A ρ poly) =
      ρ⁻¹ • (Polynomial.aeval (ρ⁻¹ • ((realRep A)ᵀ * realRep A)) poly * (realRep A)ᵀ) := by
  rw [splitPolyInitCol_def, realRep_smul, realRep_mul, realRep_aeval, realRep_smul,
    realRep_conjITranspose_mul_self, realRep_conjITranspose]

/-- Compatibility of `splitPolyInitRow` with `realRep`:
`(splitPolyInitRow A ρ poly)^σ = ρ⁻¹ • ((A^σ)^T * p(ρ⁻¹ • A^σ (A^σ)^T))`. -/
@[simp] theorem realRep_splitPolyInitRow [DecidableEq m] (A : Matrix m n (SplitQuaternion ℝ))
    (ρ : ℝ) (poly : Polynomial ℝ) :
    realRep (splitPolyInitRow A ρ poly) =
      ρ⁻¹ • ((realRep A)ᵀ * Polynomial.aeval (ρ⁻¹ • (realRep A * (realRep A)ᵀ)) poly) := by
  rw [splitPolyInitRow_def, realRep_smul, realRep_mul, realRep_conjITranspose, realRep_aeval,
    realRep_smul, realRep_mul_conjITranspose_self]

variable [DecidableEq m]

/-- General-initialization native split-quaternion Newton--Schulz iteration
`Z_{k+1} = Matrix.benIsraelStep A Z_k` starting from `Z₀ : Matrix n m (SplitQuaternion ℝ)`. -/
def nativeSplitNsIter (A : Matrix m n (SplitQuaternion ℝ)) (Z₀ : Matrix n m (SplitQuaternion ℝ)) :
    ℕ → Matrix n m (SplitQuaternion ℝ)
  | 0 => Z₀
  | k + 1 => Matrix.benIsraelStep A (nativeSplitNsIter A Z₀ k)

/-- Initial iterate `nativeSplitNsIter A Z₀ 0 = Z₀`. -/
@[simp, grind =] theorem nativeSplitNsIter_zero
    (A : Matrix m n (SplitQuaternion ℝ)) (Z₀ : Matrix n m (SplitQuaternion ℝ)) :
    nativeSplitNsIter A Z₀ 0 = Z₀ := by rfl

/-- Recursive step
`nativeSplitNsIter A Z₀ (k + 1) = Matrix.benIsraelStep A (nativeSplitNsIter A Z₀ k)`. -/
@[simp, grind =] theorem nativeSplitNsIter_succ
    (A : Matrix m n (SplitQuaternion ℝ)) (Z₀ : Matrix n m (SplitQuaternion ℝ)) (k : ℕ) :
    nativeSplitNsIter A Z₀ (k + 1) = Matrix.benIsraelStep A (nativeSplitNsIter A Z₀ k) := by rfl

/-- Compatibility with `Matrix.splitQuatBenIsraelIter`: for `Z₀ = α • A^H`,
`Matrix.splitQuatBenIsraelIter A α k = nativeSplitNsIter A (α • A^H) k`. -/
theorem splitQuatBenIsraelIter_eq_nativeSplitNsIter (A : Matrix m n (SplitQuaternion ℝ))
    (α : ℝ) (k : ℕ) :
    Matrix.splitQuatBenIsraelIter A α k =
      nativeSplitNsIter A (α • Matrix.conjITranspose A) k := by
  induction k with
  | zero => rw [Matrix.splitQuatBenIsraelIter_zero, nativeSplitNsIter_zero]
  | succ k ih => rw [Matrix.splitQuatBenIsraelIter_succ, nativeSplitNsIter_succ, ih]

/-- Intertwining of `nativeSplitNsIter` with real `nsIter` under `realRep`. -/
@[simp] theorem realRep_nativeSplitNsIter
    (A : Matrix m n (SplitQuaternion ℝ)) (Z₀ : Matrix n m (SplitQuaternion ℝ)) (k : ℕ) :
    realRep (nativeSplitNsIter A Z₀ k) = nsIter (realRep A) (realRep Z₀) k := by
  induction k with | zero => rw [nativeSplitNsIter_zero, nsIter_zero] | succ k ih =>
    rw [nativeSplitNsIter_succ, realRep_benIsraelStep, ih, nsIter_succ]

/-- Exact left-residual power law `1 - A * Z_k = (1 - A * Z₀) ^ (2 ^ k)`. -/
theorem one_sub_mul_nativeSplitNsIter
    (A : Matrix m n (SplitQuaternion ℝ)) (Z₀ : Matrix n m (SplitQuaternion ℝ)) (k : ℕ) :
    1 - A * nativeSplitNsIter A Z₀ k = (1 - A * Z₀) ^ (2 ^ k) := by
  apply realRep_injective
  simp only [realRep_sub, realRep_one, realRep_mul, realRep_nativeSplitNsIter, realRep_pow]
  exact one_sub_mul_nsIter (realRep A) (realRep Z₀) k

/-- Exact right-residual power law `1 - Z_k * A = (1 - Z₀ * A) ^ (2 ^ k)`. -/
theorem one_sub_nativeSplitNsIter_mul [DecidableEq n]
    (A : Matrix m n (SplitQuaternion ℝ)) (Z₀ : Matrix n m (SplitQuaternion ℝ)) (k : ℕ) :
    1 - nativeSplitNsIter A Z₀ k * A = (1 - Z₀ * A) ^ (2 ^ k) := by
  apply realRep_injective
  simp only [realRep_sub, realRep_one, realRep_mul, realRep_nativeSplitNsIter, realRep_pow]
  exact one_sub_nsIter_mul (realRep A) (realRep Z₀) k

/-- Convergence of native split-quaternion Newton--Schulz initialized with `splitPolyInitCol`
(Section 4.5, `\label{thm:polynomial-NS}` & `\label{eq:column-structure-poly}`). -/
theorem tendsto_frobNorm_nativeSplitNsIter_polyInitCol [DecidableEq n]
    (A : Matrix m n (SplitQuaternion ℝ)) (ρ : ℝ) (poly : Polynomial ℝ) :
    let B : Matrix (n ⊕ n) (n ⊕ n) ℝ := ρ⁻¹ • ((realRep A)ᵀ * realRep A)
    let Z₀ : Matrix n m (SplitQuaternion ℝ) := splitPolyInitCol A ρ poly
    let η : ℝ := Matrix.l2OpNorm (1 - B * Polynomial.aeval B poly)
    (∀ k : ℕ, 1 - nativeSplitNsIter A Z₀ k * A = (1 - Z₀ * A) ^ (2 ^ k) ∧
        sigmaNorm2 (1 - nativeSplitNsIter A Z₀ k * A) = η ^ (2 ^ k)) ∧
      (η < 1 → Tendsto
        (fun k ↦ Matrix.splitQuatFrobNorm (nativeSplitNsIter A Z₀ k - Matrix.splitQuatPinv A))
        atTop (𝓝 0)) := by
  dsimp only; have hcol := polyInit_column_convergence (realRep A) ρ poly
  refine ⟨fun k ↦ ⟨one_sub_nativeSplitNsIter_mul A _ k, ?_⟩, fun hη ↦ ?_⟩
  · rw [sigmaNorm2_def, realRep_sub, realRep_one, realRep_mul, realRep_nativeSplitNsIter,
      realRep_splitPolyInitCol]; exact (hcol.1 k).2
  · simpa only [splitQuatFrobNorm_sub_splitQuatPinv, realRep_nativeSplitNsIter,
      realRep_splitPolyInitCol, mul_zero] using ((hcol.2 hη).2).const_mul (Real.sqrt 2)⁻¹

/-- Convergence of native split-quaternion Newton--Schulz initialized with `splitPolyInitRow`
(Section 4.5, `\label{thm:polynomial-NS}` & `\label{eq:column-structure-poly}`). -/
theorem tendsto_frobNorm_nativeSplitNsIter_polyInitRow
    (A : Matrix m n (SplitQuaternion ℝ)) (ρ : ℝ) (poly : Polynomial ℝ) :
    let C : Matrix (m ⊕ m) (m ⊕ m) ℝ := ρ⁻¹ • (realRep A * (realRep A)ᵀ)
    let Z₀ : Matrix n m (SplitQuaternion ℝ) := splitPolyInitRow A ρ poly
    let η : ℝ := Matrix.l2OpNorm (1 - C * Polynomial.aeval C poly)
    (∀ k : ℕ, 1 - A * nativeSplitNsIter A Z₀ k = (1 - A * Z₀) ^ (2 ^ k) ∧
        sigmaNorm2 (1 - A * nativeSplitNsIter A Z₀ k) = η ^ (2 ^ k)) ∧
      (η < 1 → Tendsto
        (fun k ↦ Matrix.splitQuatFrobNorm (nativeSplitNsIter A Z₀ k - Matrix.splitQuatPinv A))
        atTop (𝓝 0)) := by
  dsimp only; have hrow := polyInit_row_convergence (realRep A) ρ poly
  refine ⟨fun k ↦ ⟨one_sub_mul_nativeSplitNsIter A _ k, ?_⟩, fun hη ↦ ?_⟩
  · rw [sigmaNorm2_def, realRep_sub, realRep_one, realRep_mul, realRep_nativeSplitNsIter,
      realRep_splitPolyInitRow]; exact (hrow.1 k).2
  · simpa only [splitQuatFrobNorm_sub_splitQuatPinv, realRep_nativeSplitNsIter,
      realRep_splitPolyInitRow, mul_zero] using ((hrow.2 hη).2).const_mul (Real.sqrt 2)⁻¹

end SplitPolyCompatibility

/-! ### 2. Guarded polynomial initialization with safe fallback (Algorithm 4 & Remark 4.7) -/

section SafeFallback

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- Guarded polynomial initialization with scaled-transpose fallback
(Algorithm 4 `\label{alg:souriau-poly-ns}` and Remark 4.7 `\label{eq:LS-Gram-safe-fallback}`):
selects `splitPolyInitCol` (if `colCertified` and `sigmaNorm2 (1 - Zcol * A) < 1 - δ`),
`splitPolyInitRow` (if `rowCertified` and `sigmaNorm2 (1 - A * Zrow) < 1 - δ`), or the safe
scaled-transpose fallback `(β / ρ) • A^H`. -/
noncomputable def safePolyOrFallbackInit [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ))
    (ρ β δ : ℝ) (colCertified rowCertified : Bool) (polyCol polyRow : Polynomial ℝ) :
    Matrix n m (SplitQuaternion ℝ) := by
  classical
  exact if colCertified then
    let Zcol := splitPolyInitCol A ρ polyCol
    if sigmaNorm2 (1 - Zcol * A) < 1 - δ then Zcol else (β / ρ) • Matrix.conjITranspose A
  else if rowCertified then
    let Zrow := splitPolyInitRow A ρ polyRow
    if sigmaNorm2 (1 - A * Zrow) < 1 - δ then Zrow else (β / ρ) • Matrix.conjITranspose A
  else (β / ρ) • Matrix.conjITranspose A

/-- Definitional expansion of `safePolyOrFallbackInit`. -/
theorem safePolyOrFallbackInit_def [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ))
    (ρ β δ : ℝ) (colCertified rowCertified : Bool) (polyCol polyRow : Polynomial ℝ) :
    safePolyOrFallbackInit A ρ β δ colCertified rowCertified polyCol polyRow =
      if colCertified then
        let Zcol := splitPolyInitCol A ρ polyCol
        if sigmaNorm2 (1 - Zcol * A) < 1 - δ then Zcol else (β / ρ) • Matrix.conjITranspose A
      else if rowCertified then
        let Zrow := splitPolyInitRow A ρ polyRow
        if sigmaNorm2 (1 - A * Zrow) < 1 - δ then Zrow else (β / ρ) • Matrix.conjITranspose A
      else (β / ρ) • Matrix.conjITranspose A := by
  rw [safePolyOrFallbackInit]

/-- Every iterate of `nativeSplitNsIter 0 0` vanishes. -/
@[simp] theorem nativeSplitNsIter_zero_matrix (k : ℕ) :
    nativeSplitNsIter (0 : Matrix m n (SplitQuaternion ℝ)) 0 k = 0 := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- On the zero matrix, `safePolyOrFallbackInit` returns `0` in every branch. -/
@[simp] theorem safePolyOrFallbackInit_zero_matrix [DecidableEq n] (ρ β δ : ℝ)
    (colCertified rowCertified : Bool) (polyCol polyRow : Polynomial ℝ) :
    safePolyOrFallbackInit (0 : Matrix m n (SplitQuaternion ℝ)) ρ β δ
      colCertified rowCertified polyCol polyRow = 0 := by
  rw [safePolyOrFallbackInit_def]
  simp only [splitPolyInitCol_def, splitPolyInitRow_def, Matrix.conjITranspose_zero,
    Matrix.mul_zero, Matrix.zero_mul, smul_zero]; split_ifs <;> rfl

/-- Zero-matrix branch of Algorithm 4: starting from
`safePolyOrFallbackInit 0 ...`, every iterate equals `0`. -/
theorem nativeSplitNsIter_safePolyOrFallbackInit_zero [DecidableEq n] (ρ β δ : ℝ)
    (colCertified rowCertified : Bool) (polyCol polyRow : Polynomial ℝ) (k : ℕ) :
    nativeSplitNsIter (0 : Matrix m n (SplitQuaternion ℝ))
      (safePolyOrFallbackInit (0 : Matrix m n (SplitQuaternion ℝ)) ρ β δ
        colCertified rowCertified polyCol polyRow) k = 0 := by
  rw [safePolyOrFallbackInit_zero_matrix, nativeSplitNsIter_zero_matrix]

/-- **Convergence of Algorithm 4 and Remark 4.7:** for any nonzero `A : Matrix m n
(SplitQuaternion ℝ)` of
arbitrary rank, `ρ ≥ sigmaNorm2 A ^ 2`, `0 < β < 2`, and `0 < δ`, the native Newton--Schulz
sequence initialized by `safePolyOrFallbackInit` converges in Frobenius norm to
`Matrix.splitQuatPinv A`. -/
theorem tendsto_frobNorm_safePolyOrFallbackInit [DecidableEq n]
    {A : Matrix m n (SplitQuaternion ℝ)} (hA : A ≠ 0) {ρ β δ : ℝ}
    (hρ : sigmaNorm2 A ^ 2 ≤ ρ) (hβ0 : 0 < β) (hβ2 : β < 2) (hδ0 : 0 < δ)
    (colCertified rowCertified : Bool) (polyCol polyRow : Polynomial ℝ) :
    let Z₀ := safePolyOrFallbackInit A ρ β δ colCertified rowCertified polyCol polyRow
    Tendsto
      (fun k ↦ Matrix.splitQuatFrobNorm (nativeSplitNsIter A Z₀ k - Matrix.splitQuatPinv A))
      atTop (𝓝 0) := by
  dsimp only
  have hfallback : Tendsto
      (fun k ↦ Matrix.splitQuatFrobNorm
        (nativeSplitNsIter A ((β / ρ) • Matrix.conjITranspose A) k -
          Matrix.splitQuatPinv A))
      atTop (𝓝 0) := by
    simp_rw [← splitQuatBenIsraelIter_eq_nativeSplitNsIter]
    rw [sigmaNorm2_def] at hρ
    obtain ⟨hα0, hα2⟩ := scaling_admissible_of_ge_opNorm_sq (realRep_ne_zero_iff.mpr hA) hρ hβ0 hβ2
    exact tendsto_frobNorm_splitQuatBenIsraelIter hA hα0 (by rwa [sigmaNorm2_def])
  rw [safePolyOrFallbackInit_def]
  by_cases hcol : colCertified
  · simp only [hcol, ↓reduceIte]
    by_cases htest : sigmaNorm2 (1 - splitPolyInitCol A ρ polyCol * A) < 1 - δ
    · simp only [htest, ↓reduceIte]
      have hcomm : Commute (ρ⁻¹ • ((realRep A)ᵀ * realRep A))
          (Polynomial.aeval (ρ⁻¹ • ((realRep A)ᵀ * realRep A)) polyCol) := by
        simpa [Polynomial.aeval_X] using (Commute.all (Polynomial.X : Polynomial ℝ) polyCol).map
          (Polynomial.aeval (ρ⁻¹ • ((realRep A)ᵀ * realRep A)))
      have heq : sigmaNorm2 (1 - splitPolyInitCol A ρ polyCol * A) =
          Matrix.l2OpNorm (1 - (ρ⁻¹ • ((realRep A)ᵀ * realRep A)) *
            Polynomial.aeval (ρ⁻¹ • ((realRep A)ᵀ * realRep A)) polyCol) := by
        rw [sigmaNorm2_def, realRep_sub, realRep_one, realRep_mul, realRep_splitPolyInitCol]
        simp only [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_smul, hcomm.eq]
      exact (tendsto_frobNorm_nativeSplitNsIter_polyInitCol A ρ polyCol).2 (by linarith)
    · simp only [htest, ↓reduceIte]; exact hfallback
  · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
    by_cases hrow : rowCertified
    · simp only [hrow, ↓reduceIte]
      by_cases htest : sigmaNorm2 (1 - A * splitPolyInitRow A ρ polyRow) < 1 - δ
      · simp only [htest, ↓reduceIte]
        have heq : sigmaNorm2 (1 - A * splitPolyInitRow A ρ polyRow) =
            Matrix.l2OpNorm (1 - (ρ⁻¹ • (realRep A * (realRep A)ᵀ)) *
              Polynomial.aeval (ρ⁻¹ • (realRep A * (realRep A)ᵀ)) polyRow) := by
          rw [sigmaNorm2_def, realRep_sub, realRep_one, realRep_mul, realRep_splitPolyInitRow]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        exact (tendsto_frobNorm_nativeSplitNsIter_polyInitRow A ρ polyRow).2 (by linarith)
      · simp only [htest, ↓reduceIte]; exact hfallback
    · simp only [hrow, Bool.false_eq_true, ↓reduceIte]; exact hfallback

end SafeFallback

/-! ### 3. Prescribed-spectrum split-quaternion construction (Example 6.4) -/

section PrescribedSpectrum

/-- Unit-modulus identity `conjI q * q = 1` for `q = cos θ + sin θ • i` (Example 6.4). -/
theorem conjI_mul_self_cos_add_sin_i (θ : ℝ) :
    let q : SplitQuaternion ℝ := (Real.cos θ : SplitQuaternion ℝ) + Real.sin θ • SplitQuaternion.i
    SplitQuaternion.conjI q * q = 1 := by
  dsimp only; ext <;> simp
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring

/-- Unit-modulus identity `conjI q * q = 1` for `q = cos θ • j + sin θ • k` (Example 6.4). -/
theorem conjI_mul_self_cos_j_add_sin_k (θ : ℝ) :
    let q : SplitQuaternion ℝ := Real.cos θ • SplitQuaternion.j + Real.sin θ • SplitQuaternion.k
    SplitQuaternion.conjI q * q = 1 := by
  dsimp only; ext <;> simp
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring

/-- Prescribed-spectrum split-quaternion matrix `A = ∑ l : n, (σ l * (U i l * V j l)) • q l`
from Example 6.4 (`main_split_Q_for_proofreading.tex`). -/
def prescribedSpectrumSplitMatrix {m n : Type*} [Fintype n]
    (U : Matrix m n ℝ) (V : Matrix n n ℝ) (σ : n → ℝ) (q : n → SplitQuaternion ℝ) :
    Matrix m n (SplitQuaternion ℝ) :=
  Matrix.of fun i j ↦ ∑ l : n, (σ l * (U i l * V j l)) • q l

/-- Definitional expansion of `prescribedSpectrumSplitMatrix`. -/
theorem prescribedSpectrumSplitMatrix_def {m n : Type*} [Fintype n]
    (U : Matrix m n ℝ) (V : Matrix n n ℝ) (σ : n → ℝ) (q : n → SplitQuaternion ℝ) :
    prescribedSpectrumSplitMatrix U V σ q =
      Matrix.of fun i j ↦ ∑ l : n, (σ l * (U i l * V j l)) • q l := by rfl

/-- Exact Gram identity
`A^H * A = (V * diagonal (σ ^ 2) * Vᵀ).map (algebraMap ℝ (SplitQuaternion ℝ))` for
`A = prescribedSpectrumSplitMatrix U V σ q` when `Uᵀ * U = 1` and `conjI (q l) * q l = 1`. -/
theorem prescribedSpectrumSplitMatrix_conjITranspose_mul_self {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ}
    {q : n → SplitQuaternion ℝ} (hU : Uᵀ * U = 1)
    (hq : ∀ l : n, SplitQuaternion.conjI (q l) * q l = 1) :
    let A := prescribedSpectrumSplitMatrix U V σ q
    Matrix.conjITranspose A * A =
      (V * Matrix.diagonal (fun l ↦ σ l ^ 2) * Vᵀ).map (algebraMap ℝ (SplitQuaternion ℝ)) := by
  dsimp only
  have hentry (a b : n) :
      (Matrix.conjITranspose (prescribedSpectrumSplitMatrix U V σ q) *
        prescribedSpectrumSplitMatrix U V σ q) a b =
      ((V * Matrix.diagonal (fun l ↦ σ l ^ 2) * Vᵀ).map
        (algebraMap ℝ (SplitQuaternion ℝ))) a b := by
    simp only [Matrix.mul_apply, Matrix.conjITranspose_apply, prescribedSpectrumSplitMatrix_def,
      Matrix.of_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]
    have hconj : ∀ i : m,
        SplitQuaternion.conjI (∑ l : n, (σ l * (U i l * V a l)) • q l) =
          ∑ l : n, (σ l * (U i l * V a l)) • SplitQuaternion.conjI (q l) := fun i ↦ by
      simpa only [SplitQuaternion.conjILinearEquiv_apply, map_smul] using
        map_sum (SplitQuaternion.conjILinearEquiv (R := ℝ))
          (fun l : n ↦ (σ l * (U i l * V a l)) • q l) Finset.univ
    simp_rw [hconj, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n)),
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n)),
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [← Finset.sum_smul]
    have hsumU : ∑ i : m, (σ l * (U i l * V a l)) * (σ l' * (U i l' * V b l')) =
        (Uᵀ * U) l l' * (σ l * V a l * (σ l' * V b l')) := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Matrix.transpose_apply]; ring
    rw [hsumU, hU]
    by_cases hll' : l' = l
    · subst hll'
      simp only [Matrix.one_apply_eq, one_mul, hq l', Matrix.diagonal_apply_eq,
        Matrix.transpose_apply]; congr 1; ring
    · simp [Matrix.one_apply_ne (Ne.symm hll'), Matrix.diagonal_apply_ne _ hll']
  ext a b <;> exact congrArg _ (hentry a b)

/-- When `V = 1`, `prescribedSpectrumSplitMatrix U 1 σ q` satisfies
`A^H * A = diagonal (fun l ↦ ((σ l ^ 2 : ℝ) : SplitQuaternion ℝ))`, and `(A^σ)^T * A^σ` is
diagonal with entries `σ l ^ 2` each repeated twice (Example 6.4). -/
theorem prescribedSpectrumSplitMatrix_realRep_transpose_mul_self {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {U : Matrix m n ℝ} {σ : n → ℝ}
    {q : n → SplitQuaternion ℝ} (hU : Uᵀ * U = 1)
    (hq : ∀ l : n, SplitQuaternion.conjI (q l) * q l = 1) :
    let A := prescribedSpectrumSplitMatrix U (1 : Matrix n n ℝ) σ q
    Matrix.conjITranspose A * A =
        Matrix.diagonal (fun l ↦ ((σ l ^ 2 : ℝ) : SplitQuaternion ℝ)) ∧
      (realRep A)ᵀ * realRep A =
        Matrix.diagonal (Sum.elim (fun l ↦ σ l ^ 2) (fun l ↦ σ l ^ 2)) := by
  dsimp only
  have hgram := prescribedSpectrumSplitMatrix_conjITranspose_mul_self
    (V := (1 : Matrix n n ℝ)) (σ := σ) hU hq
  dsimp only at hgram; rw [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at hgram
  have hdiag_eq : (Matrix.diagonal (fun l ↦ σ l ^ 2)).map (algebraMap ℝ (SplitQuaternion ℝ)) =
      Matrix.diagonal (fun l ↦ ((σ l ^ 2 : ℝ) : SplitQuaternion ℝ)) := by
    ext a b <;> by_cases hab : a = b <;> simp [hab]
  rw [hdiag_eq] at hgram
  refine ⟨hgram, ?_⟩
  rw [← realRep_conjITranspose_mul_self, hgram]
  ext (a | a) (b | b) <;> by_cases hab : a = b <;> simp [-QuaternionAlgebra.coe_pow, hab]

/-- Concrete `3 × 2` prescribed-spectrum split-quaternion witness from Example 6.4 with
singular values `σ = ![1, 1 / 2]` (`κ = 2`) and unit factors `q₀ = 3/5 + (4/5) i`,
`q₁ = (3/5) j + (4/5) k`. -/
noncomputable def exampleSplitMatrix : Matrix (Fin 3) (Fin 2) (SplitQuaternion ℝ) :=
  prescribedSpectrumSplitMatrix
    (Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ![1, 1 / 2] ![⟨3 / 5, 4 / 5, 0, 0⟩, ⟨0, 0, 3 / 5, 4 / 5⟩]

/-- All four split-quaternion component matrices of `exampleSplitMatrix` are nonzero. -/
theorem exampleSplitMatrix_components_ne_zero :
    rePart exampleSplitMatrix ≠ 0 ∧ imIPart exampleSplitMatrix ≠ 0 ∧
      imJPart exampleSplitMatrix ≠ 0 ∧ imKPart exampleSplitMatrix ≠ 0 := by
  refine ⟨fun h0 ↦ absurd (congrFun (congrFun h0 0) 0) ?_,
    fun h0 ↦ absurd (congrFun (congrFun h0 0) 0) ?_,
    fun h0 ↦ absurd (congrFun (congrFun h0 1) 1) ?_,
    fun h0 ↦ absurd (congrFun (congrFun h0 1) 1) ?_⟩ <;>
    simp [exampleSplitMatrix, prescribedSpectrumSplitMatrix_def, Fin.sum_univ_two]

/-- Exact Gram spectra of `exampleSplitMatrix` in split-quaternion and real representations:
`A^H * A = diagonal ![1, 1 / 4]` and `(A^σ)^T * A^σ = diagonal ![1, 1 / 4, 1, 1 / 4]`. -/
theorem exampleSplitMatrix_conjITranspose_mul_self :
    Matrix.conjITranspose exampleSplitMatrix * exampleSplitMatrix =
        Matrix.diagonal (fun l : Fin 2 ↦ ((![(1 : ℝ), 1 / 2] l ^ 2 : ℝ) : SplitQuaternion ℝ)) ∧
      (realRep exampleSplitMatrix)ᵀ * realRep exampleSplitMatrix =
        Matrix.diagonal (Sum.elim (fun l : Fin 2 ↦ ![(1 : ℝ), 1 / 2] l ^ 2)
          (fun l : Fin 2 ↦ ![(1 : ℝ), 1 / 2] l ^ 2)) := by
  have hU : (Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]])ᵀ *
      Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]] = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hq : ∀ l : Fin 2,
      SplitQuaternion.conjI
          (![(⟨3 / 5, 4 / 5, 0, 0⟩ : SplitQuaternion ℝ), ⟨0, 0, 3 / 5, 4 / 5⟩] l) *
        ![(⟨3 / 5, 4 / 5, 0, 0⟩ : SplitQuaternion ℝ), ⟨0, 0, 3 / 5, 4 / 5⟩] l = 1 := by
    intro l; fin_cases l <;> ext <;> simp <;> norm_num
  exact prescribedSpectrumSplitMatrix_realRep_transpose_mul_self hU hq

/-- `exampleSplitMatrix` has full column `σ`-rank (`sigmaRank exampleSplitMatrix = 4`). -/
theorem exampleSplitMatrix_full_col_rank : sigmaRank exampleSplitMatrix = 4 := by
  rw [sigmaRank_def, ← Matrix.rank_transpose_mul_self, exampleSplitMatrix_conjITranspose_mul_self.2]
  have hdet : IsUnit (Matrix.diagonal (Sum.elim (fun l : Fin 2 ↦ ![(1 : ℝ), 1 / 2] l ^ 2)
      (fun l : Fin 2 ↦ ![(1 : ℝ), 1 / 2] l ^ 2))).det := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]; norm_num
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet), Fintype.card_sum,
    Fintype.card_fin]

/-- The spectral norm of `exampleSplitMatrix` equals `1` (`sigmaNorm2 exampleSplitMatrix = 1`). -/
theorem exampleSplitMatrix_sigmaNorm2 : sigmaNorm2 exampleSplitMatrix = 1 := by
  have hsq : sigmaNorm2 exampleSplitMatrix ^ 2 = 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [sigmaNorm2_def, l2OpNorm_eq_l2_opNorm, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← l2OpNorm_eq_l2_opNorm,
      exampleSplitMatrix_conjITranspose_mul_self.2, l2OpNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · rcases i with i | i <;> fin_cases i <;> norm_num
    · have h0 := norm_le_pi_norm (Sum.elim (fun l : Fin 2 ↦ ![(1 : ℝ), 1 / 2] l ^ 2)
        (fun l : Fin 2 ↦ ![(1 : ℝ), 1 / 2] l ^ 2)) (Sum.inl 0)
      simp only [Sum.elim_inl, Matrix.cons_val_zero, Real.norm_eq_abs] at h0; linarith
  have hnn : 0 ≤ sigmaNorm2 exampleSplitMatrix := by
    rw [sigmaNorm2_def]; exact Matrix.l2OpNorm_nonneg _
  nlinarith

/-- End-to-end convergence witness for Algorithm 4 (`safePolyOrFallbackInit` with the degree-4
Neumann polynomial `neumannInvPoly 4` and exact normalization `ρ = 1`) on `exampleSplitMatrix`. -/
theorem exampleSplitMatrix_convergence_witness :
    let A := exampleSplitMatrix
    let Z₀ := safePolyOrFallbackInit A 1 1 (1 / 10) true false (neumannInvPoly 4) 0
    Tendsto
      (fun k ↦ Matrix.splitQuatFrobNorm (nativeSplitNsIter A Z₀ k - Matrix.splitQuatPinv A))
      atTop (𝓝 0) := by
  have hA : exampleSplitMatrix ≠ 0 :=
    fun h0 ↦ exampleSplitMatrix_components_ne_zero.1 (by rw [h0, rePart_zero])
  have hρ : sigmaNorm2 exampleSplitMatrix ^ 2 ≤ 1 := by rw [exampleSplitMatrix_sigmaNorm2]; norm_num
  exact tendsto_frobNorm_safePolyOrFallbackInit hA hρ zero_lt_one (by norm_num) (by norm_num)
    true false (neumannInvPoly 4) 0

end PrescribedSpectrum

end Papers.arxiv_2607_29270
