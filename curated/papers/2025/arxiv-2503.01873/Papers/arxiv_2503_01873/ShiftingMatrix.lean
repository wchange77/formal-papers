module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Cheng, Qichen Liao, Fan Wu, Junlin Mu,
   Tengfei Han, Zhe Qiu, Lianqiang Li, Tianyi Liu, Fangzheng Miao, Keming Gao, Liang Wang, Zhen
   Zhang, Qiande Yin, "Online Pseudo-average Shifting Attention(PASA) for Robust Low-precision
   LLM Inference: Algorithms and Numerical Analysis", arXiv:2503.01873 (v1),
   https://arxiv.org/abs/2503.01873. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# PASA Shifting Matrices, Invertibility, and Overflow Attenuation (`arXiv:2503.01873v1`)

Formalization of the shifting matrix algebra and overflow-attenuation results from Section 3.2 and
Section 3.3.2 of Cheng et al., *"Online Pseudo-average Shifting Attention(PASA) for Robust
Low-precision LLM Inference: Algorithms and Numerical Analysis"* (`arXiv:2503.01873v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `allOnesMatrix`, `allOnesMatrix_mul_allOnesMatrix`: the $s \times s$ all-ones matrix $\mathbf{J}$
  and $\mathbf{J}^2 = s \mathbf{J}$.
- `unscaledShiftingMatrix`, `unscaledShiftingInv`, `unscaledShiftingMatrix_mul_inv`,
  `inv_mul_unscaledShiftingMatrix`, `isUnit_unscaledShiftingMatrix_iff`: Theorem 2.1
  (`\label{thm: Inverse}`), giving
  $\mathbf{M}^{-1} = \mathbf{I} + \frac{\lambda}{1 - \lambda s}\mathbf{J}$ and invertibility iff
  $\lambda s \neq 1$ for $s > 0$.
- `pasaShiftingMatrix`, `pasaShiftingInv`, `pasaShiftingMatrix_mul_inv`,
  `inv_mul_pasaShiftingMatrix`, `isUnit_pasaShiftingMatrix`: scaled shifting matrix
  $\mathbf{M} = \frac{1}{\alpha}\mathbf{I} - \frac{\beta}{\alpha s_2}\mathbf{J}$
  (`\label{eq: revised shifting matrix}`) and inverse
  $\alpha(\mathbf{I} + \frac{\beta}{(1 - \beta)s_2}\mathbf{J})$ (`\label{eq: inverse of matrix S}`).
- `rowMean`, `colMeanRowMat`, `transpose_mul_pasaShiftingMatrix`,
  `mul_transpose_mul_pasaShiftingMatrix`, `score_mul_pasaShiftingMatrix_apply`,
  `rowMean_score_mul_pasaShiftingMatrix`, `rowMean_eq_of_score_mul_pasaShiftingMatrix`:
  key preprocessing (`\label{eq: K^T=K^TM}`), score shifting (`\label{eq: S=QK^T M}`), and
  row-mean recovery (`\label{eq: average relationship of matrix S}`).
- `constRowMatrix`, `key_bias_fluctuation_pasa_apply`, `score_bias_fluctuation_pasa_apply`,
  `abs_score_mul_pasaShiftingMatrix_sub_mean_le`, `abs_score_mul_pasaShiftingMatrix_le`:
  sequence-bias contraction by $(1 - \beta)/\alpha$ and amplitude contraction by $1/\alpha$
  (`\label{fig:PASA_Average_Amplitude}`).
- `sinusoidal_phaseLag_dot_product`, `sinusoidal_resonance_inPhase_dot_product`,
  `sinusoidal_resonance_antiPhase_dot_product`, `pasa_sinusoidal_resonance_attenuation`:
  head-dimension sinusoidal resonance identities for Category 1 ($\Delta\phi = \pi$) and
  Category 2 ($\Delta\phi = 0$) and their $(1 - \beta)/\alpha$ attenuation under PASA
  (`\label{fig:definition of resonance}`, Section 3.3.2).
-/

@[expose] public section

namespace Papers.arxiv_2503_01873

open scoped Matrix

/-! ### All-Ones Matrix and Unscaled Shifting Matrix (Theorem 2.1) -/

/-- The `s × s` real all-ones matrix $\mathbf{J}$ with every entry equal to `1`. -/
def allOnesMatrix (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of (fun _ _ => 1)

/-- Definitional expansion of `allOnesMatrix`. -/
lemma allOnesMatrix_def (s : ℕ) :
    allOnesMatrix s = Matrix.of (fun _ _ => 1) := rfl

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp, grind =]
lemma allOnesMatrix_apply (s : ℕ) (i j : Fin s) :
    allOnesMatrix s i j = 1 := rfl

/-- Symmetry of the all-ones matrix under transposition. -/
@[simp]
lemma transpose_allOnesMatrix (s : ℕ) :
    (allOnesMatrix s)ᵀ = allOnesMatrix s := by
  ext i j; rfl

/-- Multiplication law $\mathbf{J}^2 = s \mathbf{J}$ for the `s × s` all-ones matrix. -/
theorem allOnesMatrix_mul_allOnesMatrix (s : ℕ) :
    allOnesMatrix s * allOnesMatrix s = (s : ℝ) • allOnesMatrix s := by
  ext i j
  simp [Matrix.mul_apply]

/-- Unscaled shifting matrix $\mathbf{M} = \mathbf{I} - \lambda \mathbf{J}$ from Theorem 2.1. -/
def unscaledShiftingMatrix (s : ℕ) (lam : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  1 - lam • allOnesMatrix s

/-- Definitional expansion of `unscaledShiftingMatrix`. -/
lemma unscaledShiftingMatrix_def (s : ℕ) (lam : ℝ) :
    unscaledShiftingMatrix s lam = 1 - lam • allOnesMatrix s := rfl

/-- Entrywise evaluation of `unscaledShiftingMatrix`. -/
@[simp, grind =]
lemma unscaledShiftingMatrix_apply (s : ℕ) (lam : ℝ) (i j : Fin s) :
    unscaledShiftingMatrix s lam i j = (if i = j then 1 else 0) - lam := by
  simp [unscaledShiftingMatrix, Matrix.one_apply]

/-- At $\lambda = 0$, the unscaled shifting matrix reduces to the identity matrix. -/
@[simp]
lemma unscaledShiftingMatrix_zero (s : ℕ) :
    unscaledShiftingMatrix s 0 = 1 := by
  simp [unscaledShiftingMatrix]

/-- Closed-form inverse candidate $\mathbf{I} + \frac{\lambda}{1 - \lambda s} \mathbf{J}$
for `unscaledShiftingMatrix s lam` from Theorem 2.1. -/
noncomputable def unscaledShiftingInv (s : ℕ) (lam : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  1 + (lam / (1 - lam * (s : ℝ))) • allOnesMatrix s

/-- Definitional expansion of `unscaledShiftingInv`. -/
lemma unscaledShiftingInv_def (s : ℕ) (lam : ℝ) :
    unscaledShiftingInv s lam = 1 + (lam / (1 - lam * (s : ℝ))) • allOnesMatrix s := rfl

/-- Entrywise evaluation of `unscaledShiftingInv`. -/
@[simp, grind =]
lemma unscaledShiftingInv_apply (s : ℕ) (lam : ℝ) (i j : Fin s) :
    unscaledShiftingInv s lam i j =
      (if i = j then 1 else 0) + lam / (1 - lam * (s : ℝ)) := by
  simp [unscaledShiftingInv, Matrix.one_apply]

/-- Right inverse identity $(\mathbf{I} - \lambda \mathbf{J})
(\mathbf{I} + \frac{\lambda}{1 - \lambda s} \mathbf{J}) = \mathbf{I}$ when $\lambda s \neq 1$. -/
theorem unscaledShiftingMatrix_mul_inv (s : ℕ) (lam : ℝ) (h : lam * (s : ℝ) ≠ 1) :
    unscaledShiftingMatrix s lam * unscaledShiftingInv s lam = 1 := by
  have hden : 1 - lam * (s : ℝ) ≠ 0 := sub_ne_zero.mpr h.symm
  rw [unscaledShiftingMatrix_def, unscaledShiftingInv_def, sub_mul, mul_add, mul_add,
    Matrix.mul_one, Matrix.one_mul, smul_mul_assoc, Matrix.mul_one,
    mul_smul_comm, smul_mul_assoc, allOnesMatrix_mul_allOnesMatrix, smul_smul, smul_smul,
    sub_add_eq_sub_sub, add_sub_assoc, ← sub_smul, add_sub_assoc, ← sub_smul]
  have hcoeff :
      lam / (1 - lam * (s : ℝ)) - lam - lam / (1 - lam * (s : ℝ)) * lam * (s : ℝ) = 0 := by
    field_simp [hden]; ring
  rw [hcoeff, zero_smul, add_zero]

/-- Left inverse identity $(\mathbf{I} + \frac{\lambda}{1 - \lambda s} \mathbf{J})
(\mathbf{I} - \lambda \mathbf{J}) = \mathbf{I}$ when $\lambda s \neq 1$. -/
theorem inv_mul_unscaledShiftingMatrix (s : ℕ) (lam : ℝ) (h : lam * (s : ℝ) ≠ 1) :
    unscaledShiftingInv s lam * unscaledShiftingMatrix s lam = 1 := by
  have hden : 1 - lam * (s : ℝ) ≠ 0 := sub_ne_zero.mpr h.symm
  rw [unscaledShiftingInv_def, unscaledShiftingMatrix_def, add_mul, mul_sub, mul_sub,
    Matrix.mul_one, Matrix.one_mul, smul_mul_assoc, Matrix.mul_one,
    mul_smul_comm, smul_mul_assoc, allOnesMatrix_mul_allOnesMatrix, smul_smul, smul_smul,
    sub_eq_add_neg, add_assoc, ← neg_smul, ← add_sub_assoc, ← add_smul, ← sub_smul]
  have hcoeff :
      -lam + lam / (1 - lam * (s : ℝ)) - lam * (lam / (1 - lam * (s : ℝ))) * (s : ℝ) = 0 := by
    field_simp [hden]; ring
  rw [hcoeff, zero_smul, add_zero]

/-- Sufficiency direction of Theorem 2.1: if $\lambda s \neq 1$, then `unscaledShiftingMatrix s lam`
is a unit in the matrix ring. -/
theorem isUnit_unscaledShiftingMatrix_of_mul_ne_one (s : ℕ) (lam : ℝ)
    (h : lam * (s : ℝ) ≠ 1) :
    IsUnit (unscaledShiftingMatrix s lam) :=
  (⟨unscaledShiftingMatrix s lam, unscaledShiftingInv s lam,
    unscaledShiftingMatrix_mul_inv s lam h,
    inv_mul_unscaledShiftingMatrix s lam h⟩ : Units (Matrix (Fin s) (Fin s) ℝ)).isUnit

/-- Right multiplication of `unscaledShiftingMatrix s lam` by `allOnesMatrix s` scales
`allOnesMatrix s` by `1 - lam * s`. -/
theorem unscaledShiftingMatrix_mul_allOnesMatrix (s : ℕ) (lam : ℝ) :
    unscaledShiftingMatrix s lam * allOnesMatrix s = (1 - lam * (s : ℝ)) • allOnesMatrix s := by
  rw [unscaledShiftingMatrix_def, sub_mul, Matrix.one_mul, smul_mul_assoc,
    allOnesMatrix_mul_allOnesMatrix, smul_smul, sub_smul, one_smul]

/-- Theorem 2.1 (`\label{thm: Inverse}`): for $s > 0$, the shifting matrix
$\mathbf{I} - \lambda \mathbf{J}$ is invertible if and only if $\lambda s \neq 1$. -/
theorem isUnit_unscaledShiftingMatrix_iff {s : ℕ} (hs : 0 < s) (lam : ℝ) :
    IsUnit (unscaledShiftingMatrix s lam) ↔ lam * (s : ℝ) ≠ 1 := by
  refine ⟨fun hu h1 => ?_, isUnit_unscaledShiftingMatrix_of_mul_ne_one s lam⟩
  obtain ⟨u, hu_eq⟩ := hu
  have hzero : unscaledShiftingMatrix s lam * allOnesMatrix s = 0 := by
    rw [unscaledShiftingMatrix_mul_allOnesMatrix, h1, sub_self, zero_smul]
  have hJ : allOnesMatrix s = 0 := by
    calc
      allOnesMatrix s = (u⁻¹ * u).val * allOnesMatrix s := by simp
      _ = u⁻¹.val * (unscaledShiftingMatrix s lam * allOnesMatrix s) := by
        rw [Units.val_mul, hu_eq, Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mul_zero]
  have hentry := congr_fun (congr_fun hJ ⟨0, hs⟩) ⟨0, hs⟩
  simp at hentry

/-- For $s > 0$, $\mathbf{I} - \frac{1}{s}\mathbf{J}$ is non-invertible. -/
theorem not_isUnit_unscaledShiftingMatrix_inv_nat {s : ℕ} (hs : 0 < s) :
    ¬ IsUnit (unscaledShiftingMatrix s (1 / (s : ℝ))) := by
  rw [isUnit_unscaledShiftingMatrix_iff hs]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  simp [hs_ne]

/-! ### Scaled PASA Shifting Matrix and Inverse -/

/-- The PASA shifting matrix
$\mathbf{M} = \frac{1}{\alpha}\mathbf{I} - \frac{\beta}{\alpha s}\mathbf{J}$
(`\label{eq: revised shifting matrix}`). -/
noncomputable def pasaShiftingMatrix (s : ℕ) (alpha beta : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  (1 / alpha) • 1 - (beta / (alpha * (s : ℝ))) • allOnesMatrix s

/-- Definitional expansion of `pasaShiftingMatrix`. -/
lemma pasaShiftingMatrix_def (s : ℕ) (alpha beta : ℝ) :
    pasaShiftingMatrix s alpha beta =
      (1 / alpha) • 1 - (beta / (alpha * (s : ℝ))) • allOnesMatrix s := rfl

/-- Entrywise evaluation of `pasaShiftingMatrix`. -/
@[simp, grind =]
lemma pasaShiftingMatrix_apply (s : ℕ) (alpha beta : ℝ) (i j : Fin s) :
    pasaShiftingMatrix s alpha beta i j =
      (if i = j then 1 / alpha else 0) - beta / (alpha * (s : ℝ)) := by
  simp [pasaShiftingMatrix, Matrix.one_apply]

/-- Factorization of `pasaShiftingMatrix` into `(1 / alpha)` times `unscaledShiftingMatrix`. -/
theorem pasaShiftingMatrix_eq_smul_unscaled (s : ℕ) (alpha beta : ℝ) :
    pasaShiftingMatrix s alpha beta =
      (1 / alpha) • unscaledShiftingMatrix s (beta / (s : ℝ)) := by
  rw [pasaShiftingMatrix_def, unscaledShiftingMatrix_def, smul_sub, smul_smul,
    div_mul_div_comm, one_mul]

/-- When $\beta = 0$, `pasaShiftingMatrix s alpha 0` reduces to static scaling `(1 / alpha) • 1`. -/
@[simp]
theorem pasaShiftingMatrix_beta_zero (s : ℕ) (alpha : ℝ) :
    pasaShiftingMatrix s alpha 0 = (1 / alpha) • 1 := by
  simp [pasaShiftingMatrix]

/-- Closed-form inverse
$\alpha \left(\mathbf{I} + \frac{\beta}{(1 - \beta) s}\mathbf{J}\right)$
of `pasaShiftingMatrix s alpha beta` (`\label{eq: inverse of matrix S}`). -/
noncomputable def pasaShiftingInv (s : ℕ) (alpha beta : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  alpha • (1 + (beta / ((1 - beta) * (s : ℝ))) • allOnesMatrix s)

/-- Definitional expansion of `pasaShiftingInv`. -/
lemma pasaShiftingInv_def (s : ℕ) (alpha beta : ℝ) :
    pasaShiftingInv s alpha beta =
      alpha • (1 + (beta / ((1 - beta) * (s : ℝ))) • allOnesMatrix s) := rfl

/-- Entrywise evaluation of `pasaShiftingInv`. -/
@[simp, grind =]
lemma pasaShiftingInv_apply (s : ℕ) (alpha beta : ℝ) (i j : Fin s) :
    pasaShiftingInv s alpha beta i j =
      alpha * ((if i = j then 1 else 0) + beta / ((1 - beta) * (s : ℝ))) := by
  simp [pasaShiftingInv, Matrix.one_apply]

/-- Factorization of `pasaShiftingInv` into `alpha` times `unscaledShiftingInv` for $s > 0$. -/
theorem pasaShiftingInv_eq_smul_unscaled {s : ℕ} (hs : 0 < s) (alpha beta : ℝ) :
    pasaShiftingInv s alpha beta = alpha • unscaledShiftingInv s (beta / (s : ℝ)) := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [pasaShiftingInv_def, unscaledShiftingInv_def]
  congr 2
  field_simp [hs_ne]

/-- Right inverse identity for `pasaShiftingMatrix` (`\label{eq: inverse of matrix S}`)
under $s > 0$, $\alpha \neq 0$, and $\beta \neq 1$. -/
theorem pasaShiftingMatrix_mul_inv {s : ℕ} (hs : 0 < s) {alpha beta : ℝ}
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 1) :
    pasaShiftingMatrix s alpha beta * pasaShiftingInv s alpha beta = 1 := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hlam : (beta / (s : ℝ)) * (s : ℝ) ≠ 1 := by rwa [div_mul_cancel₀ _ hs_ne]
  rw [pasaShiftingMatrix_eq_smul_unscaled, pasaShiftingInv_eq_smul_unscaled hs,
    smul_mul_assoc, mul_smul_comm, smul_smul, one_div_mul_cancel halpha, one_smul,
    unscaledShiftingMatrix_mul_inv s (beta / (s : ℝ)) hlam]

/-- Left inverse identity for `pasaShiftingMatrix`
under $s > 0$, $\alpha \neq 0$, and $\beta \neq 1$. -/
theorem inv_mul_pasaShiftingMatrix {s : ℕ} (hs : 0 < s) {alpha beta : ℝ}
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 1) :
    pasaShiftingInv s alpha beta * pasaShiftingMatrix s alpha beta = 1 := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hlam : (beta / (s : ℝ)) * (s : ℝ) ≠ 1 := by rwa [div_mul_cancel₀ _ hs_ne]
  rw [pasaShiftingInv_eq_smul_unscaled hs, pasaShiftingMatrix_eq_smul_unscaled,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_one_div_cancel halpha, one_smul,
    inv_mul_unscaledShiftingMatrix s (beta / (s : ℝ)) hlam]

/-- Invertibility of `pasaShiftingMatrix s alpha beta` under $s > 0$, $\alpha \neq 0$,
and $\beta \neq 1$. -/
theorem isUnit_pasaShiftingMatrix {s : ℕ} (hs : 0 < s) {alpha beta : ℝ}
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 1) :
    IsUnit (pasaShiftingMatrix s alpha beta) :=
  (⟨pasaShiftingMatrix s alpha beta, pasaShiftingInv s alpha beta,
    pasaShiftingMatrix_mul_inv hs halpha hbeta,
    inv_mul_pasaShiftingMatrix hs halpha hbeta⟩ : Units (Matrix (Fin s) (Fin s) ℝ)).isUnit

/-! ### Row Mean, Key Preprocessing, Score Shifting, and Row-Mean Recovery -/

/-- Row-wise arithmetic mean $\mathrm{rowsum}(A)_r / s_2$ of row `r` of a matrix `A`. -/
noncomputable def rowMean {s₁ s₂ : ℕ} (A : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) : ℝ :=
  (∑ c : Fin s₂, A r c) / (s₂ : ℝ)

/-- Definitional expansion of `rowMean`. -/
lemma rowMean_def {s₁ s₂ : ℕ} (A : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) :
    rowMean A r = (∑ c : Fin s₂, A r c) / (s₂ : ℝ) := rfl

/-- Evaluation lemma for `rowMean`. -/
@[simp, grind =]
lemma rowMean_apply {s₁ s₂ : ℕ} (A : Matrix (Fin s₁) (Fin s₂) ℝ) (r : Fin s₁) :
    rowMean A r = (∑ c : Fin s₂, A r c) / (s₂ : ℝ) := rfl

/-- Column-wise sequence-mean matrix $\bar{\mathbf{K}}_j \in \mathbb{R}^{s_2 \times d}$
repeating the sequence-dimension average $\frac{1}{s_2}\sum_{t} K_{t, k}$ across every row. -/
noncomputable def colMeanRowMat {s₂ d : ℕ}
    (K : Matrix (Fin s₂) (Fin d) ℝ) : Matrix (Fin s₂) (Fin d) ℝ :=
  Matrix.of (fun _ k => (∑ t : Fin s₂, K t k) / (s₂ : ℝ))

/-- Definitional expansion of `colMeanRowMat`. -/
lemma colMeanRowMat_def {s₂ d : ℕ} (K : Matrix (Fin s₂) (Fin d) ℝ) :
    colMeanRowMat K = Matrix.of (fun _ k => (∑ t : Fin s₂, K t k) / (s₂ : ℝ)) := rfl

/-- Entrywise evaluation of `colMeanRowMat`. -/
@[simp, grind =]
lemma colMeanRowMat_apply {s₂ d : ℕ}
    (K : Matrix (Fin s₂) (Fin d) ℝ) (i : Fin s₂) (k : Fin d) :
    colMeanRowMat K i k = (∑ t : Fin s₂, K t k) / (s₂ : ℝ) := rfl

/-- Key preprocessing identity (`\label{eq: K^T=K^TM}` with static scaling factor $\alpha$):
multiplying $\mathbf{K}^T$ on the right by `pasaShiftingMatrix s₂ alpha beta` subtracts
$\beta \bar{\mathbf{K}}^T$ and divides by $\alpha$. -/
theorem transpose_mul_pasaShiftingMatrix {s₂ d : ℕ}
    (K : Matrix (Fin s₂) (Fin d) ℝ) (alpha beta : ℝ) :
    Kᵀ * pasaShiftingMatrix s₂ alpha beta =
      (1 / alpha) • (Kᵀ - beta • (colMeanRowMat K)ᵀ) := by
  ext k j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pasaShiftingMatrix_apply,
    Matrix.smul_apply, Matrix.sub_apply, colMeanRowMat_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, div_eq_mul_inv, mul_inv]
  ring

/-- Associativity identity `\label{eq: S=QK^T M}`:
$\mathbf{Q}(\mathbf{K}^T \mathbf{M}) = (\mathbf{Q}\mathbf{K}^T)\mathbf{M}$. -/
theorem mul_transpose_mul_pasaShiftingMatrix {s₁ s₂ d : ℕ}
    (Q : Matrix (Fin s₁) (Fin d) ℝ) (K : Matrix (Fin s₂) (Fin d) ℝ)
    (alpha beta : ℝ) :
    Q * (Kᵀ * pasaShiftingMatrix s₂ alpha beta) =
      (Q * Kᵀ) * pasaShiftingMatrix s₂ alpha beta :=
  (Matrix.mul_assoc Q Kᵀ (pasaShiftingMatrix s₂ alpha beta)).symm

/-- Entrywise action of right-multiplying an attention score matrix $\mathbf{S}$ by
`pasaShiftingMatrix s₂ alpha beta`:
$(S M)_{r, c} = (S_{r, c} - \beta\,\mathrm{rowMean}(S)_r)/\alpha$. -/
theorem score_mul_pasaShiftingMatrix_apply {s₁ s₂ : ℕ}
    (S : Matrix (Fin s₁) (Fin s₂) ℝ) (alpha beta : ℝ) (r : Fin s₁) (c : Fin s₂) :
    (S * pasaShiftingMatrix s₂ alpha beta) r c =
      (S r c - beta * rowMean S r) / alpha := by
  simp only [Matrix.mul_apply, pasaShiftingMatrix_apply, rowMean_apply,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, div_eq_mul_inv, mul_inv]
  ring

/-- Row-mean scaling identity (`\label{eq: average relationship of matrix S}`):
$\mathrm{rowMean}(\mathbf{S} \mathbf{M})_r =
\frac{1 - \beta}{\alpha}\,\mathrm{rowMean}(\mathbf{S})_r$. -/
theorem rowMean_score_mul_pasaShiftingMatrix {s₁ s₂ : ℕ}
    (S : Matrix (Fin s₁) (Fin s₂) ℝ) (alpha beta : ℝ) (r : Fin s₁) :
    rowMean (S * pasaShiftingMatrix s₂ alpha beta) r =
      ((1 - beta) / alpha) * rowMean S r := by
  by_cases hs : s₂ = 0
  · subst hs; simp [rowMean]
  · have hs_ne : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    simp only [rowMean_apply, score_mul_pasaShiftingMatrix_apply, div_eq_mul_inv,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hs_ne]

/-- Exact recovery of the original row mean from the shifted row mean
(`\label{eq: average relationship of matrix S}`) when $\alpha \neq 0$ and $\beta \neq 1$. -/
theorem rowMean_eq_of_score_mul_pasaShiftingMatrix {s₁ s₂ : ℕ}
    (S : Matrix (Fin s₁) (Fin s₂) ℝ) {alpha beta : ℝ}
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 1) (r : Fin s₁) :
    rowMean S r = (alpha / (1 - beta)) * rowMean (S * pasaShiftingMatrix s₂ alpha beta) r := by
  have h1b : 1 - beta ≠ 0 := sub_ne_zero.mpr hbeta.symm
  rw [rowMean_score_mul_pasaShiftingMatrix]
  field_simp [halpha, h1b]

/-! ### Sequence-Bias Reduction and Head-Dimension Resonance Mechanism -/

/-- Matrix with `s₂` identical rows given by a sequence-shared bias vector `b : Fin d → ℝ`. -/
def constRowMatrix (s₂ : ℕ) {d : ℕ} (b : Fin d → ℝ) : Matrix (Fin s₂) (Fin d) ℝ :=
  Matrix.of (fun _ k => b k)

/-- Definitional expansion of `constRowMatrix`. -/
lemma constRowMatrix_def (s₂ : ℕ) {d : ℕ} (b : Fin d → ℝ) :
    constRowMatrix s₂ b = Matrix.of (fun _ k => b k) := rfl

/-- Entrywise evaluation of `constRowMatrix`. -/
@[simp, grind =]
lemma constRowMatrix_apply (s₂ : ℕ) {d : ℕ} (b : Fin d → ℝ) (i : Fin s₂) (k : Fin d) :
    constRowMatrix s₂ b i k = b k := rfl

/-- A matrix with identical rows `b` is fixed by `colMeanRowMat` whenever $s_2 > 0$. -/
theorem colMeanRowMat_constRowMatrix {s₂ d : ℕ} (hs : 0 < s₂) (b : Fin d → ℝ) :
    colMeanRowMat (constRowMatrix s₂ b) = constRowMatrix s₂ b := by
  have hs_ne : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  ext i k
  simp [mul_div_cancel_left₀ _ hs_ne]

/-- Constant sequence bias attenuation: right-multiplying `(constRowMatrix s₂ b)ᵀ` by
`pasaShiftingMatrix s₂ alpha beta` scales the bias by `(1 - beta) / alpha`. -/
theorem transpose_constRowMatrix_mul_pasaShiftingMatrix {s₂ d : ℕ} (hs : 0 < s₂)
    (b : Fin d → ℝ) (alpha beta : ℝ) :
    (constRowMatrix s₂ b)ᵀ * pasaShiftingMatrix s₂ alpha beta =
      ((1 - beta) / alpha) • (constRowMatrix s₂ b)ᵀ := by
  rw [transpose_mul_pasaShiftingMatrix, colMeanRowMat_constRowMatrix hs]
  ext k j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    constRowMatrix_apply, smul_eq_mul]
  ring

/-- Decomposition of PASA-preprocessed keys into sequence bias scaled by `(1 - beta) / alpha`
and zero-mean fluctuation scaled by `1 / alpha`. -/
theorem key_bias_fluctuation_pasa_apply {s₂ d : ℕ} (hs : 0 < s₂)
    (b : Fin d → ℝ) (K₀ : Matrix (Fin s₂) (Fin d) ℝ)
    (hzero : ∀ k : Fin d, ∑ t : Fin s₂, K₀ t k = 0)
    (alpha beta : ℝ) (k : Fin d) (j : Fin s₂) :
    ((constRowMatrix s₂ b + K₀)ᵀ * pasaShiftingMatrix s₂ alpha beta) k j =
      ((1 - beta) / alpha) * b k + (1 / alpha) * K₀ j k := by
  rw [Matrix.transpose_add, Matrix.add_mul,
    transpose_constRowMatrix_mul_pasaShiftingMatrix hs, transpose_mul_pasaShiftingMatrix]
  have hmean0 : colMeanRowMat K₀ = 0 := by
    ext i k'; simp [colMeanRowMat_apply, hzero k']
  rw [hmean0]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    constRowMatrix_apply, Matrix.transpose_zero, smul_zero, sub_zero, smul_eq_mul]

/-- Decomposition of PASA-shifted attention scores `Q * (Kᵀ * M)` under
`K = constRowMatrix s₂ b + K₀`: the sequence-bias score is scaled by `(1 - beta) / alpha`
while the zero-mean fluctuation score is scaled by `1 / alpha`. -/
theorem score_bias_fluctuation_pasa_apply {s₁ s₂ d : ℕ} (hs : 0 < s₂)
    (Q : Matrix (Fin s₁) (Fin d) ℝ) (b : Fin d → ℝ) (K₀ : Matrix (Fin s₂) (Fin d) ℝ)
    (hzero : ∀ k : Fin d, ∑ t : Fin s₂, K₀ t k = 0)
    (alpha beta : ℝ) (r : Fin s₁) (c : Fin s₂) :
    (Q * ((constRowMatrix s₂ b + K₀)ᵀ * pasaShiftingMatrix s₂ alpha beta)) r c =
      ((1 - beta) / alpha) * (∑ k : Fin d, Q r k * b k) +
        (1 / alpha) * (∑ k : Fin d, Q r k * K₀ c k) := by
  simp only [Matrix.mul_apply, key_bias_fluctuation_pasa_apply hs b K₀ hzero,
    mul_add, Finset.sum_add_distrib]
  simp_rw [mul_left_comm (Q r _), ← Finset.mul_sum]

/-- Deviation of a PASA-shifted score entry from its shifted row mean is bounded by `A / |alpha|`
whenever the original score fluctuates around its row mean by at most `A`
(`\label{fig:PASA_Average_Amplitude}`). -/
theorem abs_score_mul_pasaShiftingMatrix_sub_mean_le {s₁ s₂ : ℕ}
    (S : Matrix (Fin s₁) (Fin s₂) ℝ) (alpha beta : ℝ) (r : Fin s₁) (c : Fin s₂)
    {A : ℝ} (hA : |S r c - rowMean S r| ≤ A) :
    |(S * pasaShiftingMatrix s₂ alpha beta) r c - ((1 - beta) / alpha) * rowMean S r| ≤
      A / |alpha| := by
  have hdiff :
      (S * pasaShiftingMatrix s₂ alpha beta) r c - ((1 - beta) / alpha) * rowMean S r =
        (S r c - rowMean S r) / alpha := by
    rw [score_mul_pasaShiftingMatrix_apply]; ring
  rw [hdiff, abs_div]
  exact div_le_div_of_nonneg_right hA (abs_nonneg alpha)

/-- Amplitude bound for PASA-shifted attention scores (`\label{fig:PASA_Average_Amplitude}`):
for $\alpha > 0$, $\beta \le 1$, and $|S_{r, c} - \mathrm{rowMean}(S)_r| \le A$,
the shifted score magnitude is bounded by $((1 - \beta)|\mathrm{rowMean}(S)_r| + A)/\alpha$. -/
theorem abs_score_mul_pasaShiftingMatrix_le {s₁ s₂ : ℕ}
    (S : Matrix (Fin s₁) (Fin s₂) ℝ) {alpha beta : ℝ}
    (halpha : 0 < alpha) (hbeta₁ : beta ≤ 1)
    (r : Fin s₁) (c : Fin s₂) {A : ℝ} (hA : |S r c - rowMean S r| ≤ A) :
    |(S * pasaShiftingMatrix s₂ alpha beta) r c| ≤
      ((1 - beta) * |rowMean S r| + A) / alpha := by
  have hdecomp :
      (S * pasaShiftingMatrix s₂ alpha beta) r c =
        ((1 - beta) / alpha) * rowMean S r + (S r c - rowMean S r) / alpha := by
    rw [score_mul_pasaShiftingMatrix_apply]; ring
  rw [hdecomp]
  have h1 := abs_add_le (((1 - beta) / alpha) * rowMean S r) ((S r c - rowMean S r) / alpha)
  have h2 : |((1 - beta) / alpha) * rowMean S r| = ((1 - beta) * |rowMean S r|) / alpha := by
    rw [abs_mul, abs_div, abs_of_nonneg (sub_nonneg.mpr hbeta₁), abs_of_pos halpha,
      div_mul_eq_mul_div]
  have h3 : |(S r c - rowMean S r) / alpha| ≤ A / alpha := by
    rw [abs_div, abs_of_pos halpha]
    exact div_le_div_of_nonneg_right hA halpha.le
  linarith [add_div ((1 - beta) * |rowMean S r|) A alpha]

/-- Head-dimension sinusoidal inner-product identity (Section 3.3.2,
`\label{fig:definition of resonance}`): for query wave $q_k = A_Q \sin(\theta_k + \Delta\phi)$ and
key wave $k_k = A_K \sin(\theta_k)$, the dot product splits into in-phase $\cos(\Delta\phi)$ and
quadrature $\sin(\Delta\phi)$ components. -/
theorem sinusoidal_phaseLag_dot_product {d : ℕ}
    (A_Q A_K : ℝ) (θ : Fin d → ℝ) (Δφ : ℝ) :
    ∑ k : Fin d, (A_Q * Real.sin (θ k + Δφ)) * (A_K * Real.sin (θ k)) =
      A_Q * A_K *
        (Real.cos Δφ * (∑ k : Fin d, Real.sin (θ k) ^ 2) +
          Real.sin Δφ * (∑ k : Fin d, Real.sin (θ k) * Real.cos (θ k))) := by
  have hterm : ∀ k : Fin d,
      (A_Q * Real.sin (θ k + Δφ)) * (A_K * Real.sin (θ k)) =
        A_Q * A_K *
          (Real.cos Δφ * Real.sin (θ k) ^ 2 +
            Real.sin Δφ * (Real.sin (θ k) * Real.cos (θ k))) := by
    intro k; rw [Real.sin_add]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Category 2 resonance (`\label{fig:definition of resonance}`, phase lag $\Delta\phi = 0$):
phase-coincident query and key waves yield $A_Q A_K \sum_k \sin^2(\theta_k)$. -/
theorem sinusoidal_resonance_inPhase_dot_product {d : ℕ}
    (A_Q A_K : ℝ) (θ : Fin d → ℝ) :
    ∑ k : Fin d, (A_Q * Real.sin (θ k + 0)) * (A_K * Real.sin (θ k)) =
      A_Q * A_K * ∑ k : Fin d, Real.sin (θ k) ^ 2 := by
  rw [sinusoidal_phaseLag_dot_product, Real.cos_zero, Real.sin_zero]; ring

/-- Category 2 resonance nonnegativity: for $A_Q, A_K \ge 0$, phase-coincident sinusoidal query
and key waves produce a nonnegative attention inner product. -/
theorem sinusoidal_resonance_inPhase_nonneg {d : ℕ}
    {A_Q A_K : ℝ} (hQ : 0 ≤ A_Q) (hK : 0 ≤ A_K) (θ : Fin d → ℝ) :
    0 ≤ ∑ k : Fin d, (A_Q * Real.sin (θ k + 0)) * (A_K * Real.sin (θ k)) := by
  rw [sinusoidal_resonance_inPhase_dot_product]
  exact mul_nonneg (mul_nonneg hQ hK) (Finset.sum_nonneg fun k _ => sq_nonneg _)

/-- Category 1 resonance (`\label{fig:definition of resonance}`, phase lag $\Delta\phi = \pi$):
$180^\circ$ phase-shifted query and key waves yield $-A_Q A_K \sum_k \sin^2(\theta_k)$. -/
theorem sinusoidal_resonance_antiPhase_dot_product {d : ℕ}
    (A_Q A_K : ℝ) (θ : Fin d → ℝ) :
    ∑ k : Fin d, (A_Q * Real.sin (θ k + Real.pi)) * (A_K * Real.sin (θ k)) =
      -(A_Q * A_K * ∑ k : Fin d, Real.sin (θ k) ^ 2) := by
  rw [sinusoidal_phaseLag_dot_product, Real.cos_pi, Real.sin_pi]; ring

/-- Category 1 resonance nonpositivity: for $A_Q, A_K \ge 0$, $180^\circ$ out-of-phase sinusoidal
query and key waves produce a nonpositive (large negative) attention inner product. -/
theorem sinusoidal_resonance_antiPhase_nonpos {d : ℕ}
    {A_Q A_K : ℝ} (hQ : 0 ≤ A_Q) (hK : 0 ≤ A_K) (θ : Fin d → ℝ) :
    ∑ k : Fin d, (A_Q * Real.sin (θ k + Real.pi)) * (A_K * Real.sin (θ k)) ≤ 0 := by
  rw [sinusoidal_resonance_antiPhase_dot_product]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hQ hK) (Finset.sum_nonneg fun k _ => sq_nonneg _))

/-- Attenuation of sequence-shared head-dimension resonance under PASA (Section 3.3.2):
preprocessing a sequence-constant sinusoidal key profile with `pasaShiftingMatrix s₂ alpha beta`
attenuates the resonant inner product by `(1 - beta) / alpha`. -/
theorem pasa_sinusoidal_resonance_attenuation {s₂ d : ℕ} (hs : 0 < s₂)
    (A_Q A_K : ℝ) (θ : Fin d → ℝ) (Δφ alpha beta : ℝ) (c : Fin s₂) :
    ∑ k : Fin d,
        (A_Q * Real.sin (θ k + Δφ)) *
          ((constRowMatrix s₂ (fun i => A_K * Real.sin (θ i)))ᵀ *
            pasaShiftingMatrix s₂ alpha beta) k c =
      ((1 - beta) / alpha) *
        (A_Q * A_K *
          (Real.cos Δφ * (∑ k : Fin d, Real.sin (θ k) ^ 2) +
            Real.sin Δφ * (∑ k : Fin d, Real.sin (θ k) * Real.cos (θ k)))) := by
  rw [transpose_constRowMatrix_mul_pasaShiftingMatrix hs]
  have hterm : ∀ k : Fin d,
      (A_Q * Real.sin (θ k + Δφ)) *
          (((1 - beta) / alpha) • (constRowMatrix s₂ (fun i => A_K * Real.sin (θ i)))ᵀ) k c =
        ((1 - beta) / alpha) * ((A_Q * Real.sin (θ k + Δφ)) * (A_K * Real.sin (θ k))) := by
    intro k
    simp only [Matrix.smul_apply, Matrix.transpose_apply, constRowMatrix_apply, smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sinusoidal_phaseLag_dot_product]

end Papers.arxiv_2503_01873
