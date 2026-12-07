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

public import Papers.arxiv_2608_17123.IterativeSolvers
public import Papers.arxiv_2608_17123.GCVAndLSQR
public import Papers.arxiv_2608_17123.WaveletMultilevel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Augmented Least-Squares Specializations, Gaussian Blur, Quality Metrics, and Multilevel Witnesses

Formalization under standard Lean axioms of the unweighted augmented least-squares
specializations for IRLS, MM, and Split Bregman, the 2D Kronecker Gaussian banded Toeplitz
blurring operator, Relative Reconstruction Error (RRE) and Structural Similarity Index (SSIM)
quality metrics, and end-to-end multilevel witnesses on an `8 × 8` edge-jump image problem.

## Main declarations

* **Augmented least-squares specializations**: `irlsAugmentedMatrix`, `irlsAugmentedRhs`,
  `irlsAugmented_eq`, `mmAugmentedMatrix`, `mmAugmentedRhs`, `mmAugmented_eq`,
  `sbAugmentedMatrix`, `sbAugmentedRhs`, and `sbAugmented_eq`.
* **Gaussian banded Toeplitz blurring operator**: `gaussianKernel1D`, `gaussianToeplitz1D`,
  `gaussianBlur2D`, `gaussianToeplitz1D_isToeplitz`, `gaussianToeplitz1D_isSymm`,
  `gaussianToeplitz1D_isBanded`, `gaussianToeplitz1D_nonneg`, `gaussianToeplitz1D_diag_pos`,
  `gaussianBlur2D_isSymm`, `disjoint_ker_gaussianBlur2D_discreteGrad2D`,
  `posDef_regGramMatrix_gaussianBlur2D`, `gcvDenom_pos_gaussianBlur2D`, and
  `haar_coarsen_gaussianBlur2D`.
* **Reconstruction quality metrics (RRE and SSIM)**: `relativeReconstructionError`
  (`relativeReconstructionError_nonneg`, `relativeReconstructionError_self`,
  `relativeReconstructionError_eq_zero_iff`, `relativeReconstructionError_triangle`,
  `relativeReconstructionError_smul`), `windowSSIM`, `weightedMean`, `weightedVar`,
  `weightedCov`, `imageSSIM`, `windowSSIM_symm`, `imageSSIM_symm`, `windowSSIM_self`,
  `imageSSIM_self`, `weightedVar_nonneg`, `weightedCov_sq_le`, `abs_windowSSIM_le_one`,
  and `abs_imageSSIM_le_one`.
* **Intended-domain multilevel witnesses**: `edgeTestImage8`, `gaussianWindow8`,
  `tikhonovLevelSolver`, and `exists_intendedDomain_multilevel_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.17123`), Section 3
(augmented least-squares specializations for IRLS, MM, and SB) and Section 5 (Gaussian banded
Toeplitz blurring operator, RRE and SSIM reconstruction quality metrics, and two- and three-level
experiments).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_17123

open Finset Matrix
open scoped Kronecker

/-! ### 1. Augmented Least-Squares Specializations (IRLS, MM, Split Bregman) -/

section AugmentedSpecializations

/-- Unweighted augmented least-squares system matrix
`[A; √μ · diag(irlsWeight ε (L *ᵥ xCurr)) * L]` for IRLS. -/
def irlsAugmentedMatrix {M N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) : Matrix (M ⊕ K) N ℝ :=
  augmentedMatrix A μ (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L)

/-- Definitional expansion of `irlsAugmentedMatrix`. -/
theorem irlsAugmentedMatrix_def {M N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) :
    irlsAugmentedMatrix A L μ ε xCurr =
      augmentedMatrix A μ (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) := rfl

/-- Top-block entry of `irlsAugmentedMatrix`. -/
@[simp, grind =]
theorem irlsAugmentedMatrix_apply_inl {M N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) (m : M) (n : N) :
    irlsAugmentedMatrix A L μ ε xCurr (Sum.inl m) n = A m n := rfl

/-- Bottom-block entry of `irlsAugmentedMatrix`. -/
@[simp, grind =]
theorem irlsAugmentedMatrix_apply_inr {M N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) (k : K) (n : N) :
    irlsAugmentedMatrix A L μ ε xCurr (Sum.inr k) n =
      Real.sqrt μ * (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) k n := rfl

/-- Entrywise formula for `irlsAugmentedMatrix`. -/
theorem irlsAugmentedMatrix_apply {M N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) (r : M ⊕ K) (n : N) :
    irlsAugmentedMatrix A L μ ε xCurr r n =
      augmentedMatrix A μ (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) r n := rfl

/-- Unweighted augmented least-squares right-hand side `[b; 0]` for IRLS. -/
def irlsAugmentedRhs {M N K : Type*}
    (b : M → ℝ) (_L : Matrix K N ℝ) (_ε : ℝ) (_xCurr : N → ℝ) : M ⊕ K → ℝ := Sum.elim b 0

/-- Definitional expansion of `irlsAugmentedRhs`. -/
theorem irlsAugmentedRhs_def {M N K : Type*} (b : M → ℝ) (L : Matrix K N ℝ) (ε : ℝ)
    (xCurr : N → ℝ) : irlsAugmentedRhs b L ε xCurr = Sum.elim b (0 : K → ℝ) := rfl

/-- Top-block entry of `irlsAugmentedRhs`. -/
@[simp, grind =]
theorem irlsAugmentedRhs_apply_inl {M N K : Type*} (b : M → ℝ) (L : Matrix K N ℝ) (ε : ℝ)
    (xCurr : N → ℝ) (m : M) : irlsAugmentedRhs b L ε xCurr (Sum.inl m) = b m := rfl

/-- Bottom-block entry of `irlsAugmentedRhs`. -/
@[simp, grind =]
theorem irlsAugmentedRhs_apply_inr {M N K : Type*} (b : M → ℝ) (L : Matrix K N ℝ) (ε : ℝ)
    (xCurr : N → ℝ) (k : K) : irlsAugmentedRhs b L ε xCurr (Sum.inr k) = 0 := rfl

/-- Entrywise formula for `irlsAugmentedRhs`. -/
theorem irlsAugmentedRhs_apply {M N K : Type*} (b : M → ℝ) (L : Matrix K N ℝ) (ε : ℝ)
    (xCurr : N → ℝ) (r : M ⊕ K) :
    irlsAugmentedRhs b L ε xCurr r = Sum.elim b (0 : K → ℝ) r := rfl

/-- Equivalence between the IRLS augmented least-squares residual norm squared and
`irlsObjective A b L μ ε xCurr x` for `0 ≤ μ` and `0 < ε`. -/
theorem irlsAugmented_eq {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε)
    (xCurr x : N → ℝ) :
    l2NormSq (irlsAugmentedMatrix A L μ ε xCurr *ᵥ x - irlsAugmentedRhs b L ε xCurr) =
      irlsObjective A b L μ ε xCurr x := by
  have hpos : 0 < ε := hε
  have hrhs : irlsAugmentedRhs b L ε xCurr = augmentedRhs b μ (0 : K → ℝ) := by
    rw [irlsAugmentedRhs_def, augmentedRhs_def, smul_zero]
  rw [irlsAugmentedMatrix_def, hrhs, l2NormSq_def,
    augmentedLeastSquares_eq A b hμ (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) 0 x,
    ← l2NormSq_def, ← l2NormSq_def, sub_zero, irlsObjective_apply]

/-- Unweighted augmented least-squares system matrix `[A; √μ · L]` for MM. -/
def mmAugmentedMatrix {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ : ℝ) :
    Matrix (M ⊕ K) N ℝ := augmentedMatrix A μ L

/-- Definitional expansion of `mmAugmentedMatrix`. -/
theorem mmAugmentedMatrix_def {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ : ℝ) :
    mmAugmentedMatrix A L μ = augmentedMatrix A μ L := rfl

/-- Top-block entry of `mmAugmentedMatrix`. -/
@[simp, grind =]
theorem mmAugmentedMatrix_apply_inl {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ : ℝ)
    (m : M) (n : N) : mmAugmentedMatrix A L μ (Sum.inl m) n = A m n := rfl

/-- Bottom-block entry of `mmAugmentedMatrix`. -/
@[simp, grind =]
theorem mmAugmentedMatrix_apply_inr {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ : ℝ)
    (k : K) (n : N) : mmAugmentedMatrix A L μ (Sum.inr k) n = Real.sqrt μ * L k n := rfl

/-- Entrywise formula for `mmAugmentedMatrix`. -/
theorem mmAugmentedMatrix_apply {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ) (μ : ℝ)
    (r : M ⊕ K) (n : N) : mmAugmentedMatrix A L μ r n = augmentedMatrix A μ L r n := rfl

/-- Unweighted augmented least-squares right-hand side `[b; √μ · mmShift ε (L *ᵥ xCurr)]`
for MM. -/
def mmAugmentedRhs {M N K : Type*} [Fintype N]
    (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) : M ⊕ K → ℝ :=
  augmentedRhs b μ (mmShift ε (L *ᵥ xCurr))

/-- Definitional expansion of `mmAugmentedRhs`. -/
theorem mmAugmentedRhs_def {M N K : Type*} [Fintype N]
    (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) :
    mmAugmentedRhs b L μ ε xCurr = augmentedRhs b μ (mmShift ε (L *ᵥ xCurr)) := rfl

/-- Top-block entry of `mmAugmentedRhs`. -/
@[simp, grind =]
theorem mmAugmentedRhs_apply_inl {M N K : Type*} [Fintype N]
    (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) (m : M) :
    mmAugmentedRhs b L μ ε xCurr (Sum.inl m) = b m := rfl

/-- Bottom-block entry of `mmAugmentedRhs`. -/
@[simp, grind =]
theorem mmAugmentedRhs_apply_inr {M N K : Type*} [Fintype N]
    (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) (k : K) :
    mmAugmentedRhs b L μ ε xCurr (Sum.inr k) = Real.sqrt μ * mmShift ε (L *ᵥ xCurr) k := rfl

/-- Entrywise formula for `mmAugmentedRhs`. -/
theorem mmAugmentedRhs_apply {M N K : Type*} [Fintype N]
    (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) (r : M ⊕ K) :
    mmAugmentedRhs b L μ ε xCurr r = augmentedRhs b μ (mmShift ε (L *ᵥ xCurr)) r := rfl

/-- Equivalence between the MM augmented least-squares residual norm squared and
`mmObjective A b L μ ε xCurr x` for `0 ≤ μ`. -/
theorem mmAugmented_eq {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (ε : ℝ)
    (xCurr x : N → ℝ) :
    l2NormSq (mmAugmentedMatrix A L μ *ᵥ x - mmAugmentedRhs b L μ ε xCurr) =
      mmObjective A b L μ ε xCurr x := by
  rw [mmAugmentedMatrix_def, mmAugmentedRhs_def, l2NormSq_def,
    augmentedLeastSquares_eq A b hμ L (mmShift ε (L *ᵥ xCurr)) x,
    ← l2NormSq_def, ← l2NormSq_def, mmObjective_apply]

/-- Unweighted augmented least-squares system matrix `[A; √lam · L]` for Split Bregman. -/
def sbAugmentedMatrix {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ) (lam : ℝ) :
    Matrix (M ⊕ K) N ℝ := augmentedMatrix A lam L

/-- Definitional expansion of `sbAugmentedMatrix`. -/
theorem sbAugmentedMatrix_def {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ) (lam : ℝ) :
    sbAugmentedMatrix A L lam = augmentedMatrix A lam L := rfl

/-- Top-block entry of `sbAugmentedMatrix`. -/
@[simp, grind =]
theorem sbAugmentedMatrix_apply_inl {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ)
    (lam : ℝ) (m : M) (n : N) : sbAugmentedMatrix A L lam (Sum.inl m) n = A m n := rfl

/-- Bottom-block entry of `sbAugmentedMatrix`. -/
@[simp, grind =]
theorem sbAugmentedMatrix_apply_inr {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ)
    (lam : ℝ) (k : K) (n : N) :
    sbAugmentedMatrix A L lam (Sum.inr k) n = Real.sqrt lam * L k n := rfl

/-- Entrywise formula for `sbAugmentedMatrix`. -/
theorem sbAugmentedMatrix_apply {M N K : Type*} (A : Matrix M N ℝ) (L : Matrix K N ℝ) (lam : ℝ)
    (r : M ⊕ K) (n : N) : sbAugmentedMatrix A L lam r n = augmentedMatrix A lam L r n := rfl

/-- Unweighted augmented least-squares right-hand side `[b; √lam · (d - g)]`
for Split Bregman. -/
def sbAugmentedRhs {M K : Type*} (b : M → ℝ) (lam : ℝ) (d g : K → ℝ) : M ⊕ K → ℝ :=
  augmentedRhs b lam (d - g)

/-- Definitional expansion of `sbAugmentedRhs`. -/
theorem sbAugmentedRhs_def {M K : Type*} (b : M → ℝ) (lam : ℝ) (d g : K → ℝ) :
    sbAugmentedRhs b lam d g = augmentedRhs b lam (d - g) := rfl

/-- Top-block entry of `sbAugmentedRhs`. -/
@[simp, grind =]
theorem sbAugmentedRhs_apply_inl {M K : Type*} (b : M → ℝ) (lam : ℝ) (d g : K → ℝ) (m : M) :
    sbAugmentedRhs b lam d g (Sum.inl m) = b m := rfl

/-- Bottom-block entry of `sbAugmentedRhs`. -/
@[simp, grind =]
theorem sbAugmentedRhs_apply_inr {M K : Type*} (b : M → ℝ) (lam : ℝ) (d g : K → ℝ) (k : K) :
    sbAugmentedRhs b lam d g (Sum.inr k) = Real.sqrt lam * (d k - g k) := rfl

/-- Entrywise formula for `sbAugmentedRhs`. -/
theorem sbAugmentedRhs_apply {M K : Type*} (b : M → ℝ) (lam : ℝ) (d g : K → ℝ) (r : M ⊕ K) :
    sbAugmentedRhs b lam d g r = augmentedRhs b lam (d - g) r := rfl

/-- Equivalence between the Split Bregman augmented least-squares residual norm squared and
`sbXObjective A b L lam d g x` for `0 ≤ lam`. -/
theorem sbAugmented_eq {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (d g : K → ℝ) (x : N → ℝ) :
    l2NormSq (sbAugmentedMatrix A L lam *ᵥ x - sbAugmentedRhs b lam d g) =
      sbXObjective A b L lam d g x := by
  rw [sbAugmentedMatrix_def, sbAugmentedRhs_def, l2NormSq_def,
    augmentedLeastSquares_eq A b hlam L (d - g) x, ← l2NormSq_def, ← l2NormSq_def,
    sbXObjective_apply]

end AugmentedSpecializations

/-! ### 2. Gaussian Banded Toeplitz Blurring Operator -/

section GaussianBlurOperator

/-- One-dimensional banded Gaussian blur kernel `exp(-k^2 / (2 σ^2))` for `k < band` and `0`
otherwise. -/
def gaussianKernel1D (band : ℕ) (σ : ℝ) (k : ℕ) : ℝ :=
  if k < band then Real.exp (-((k : ℝ) ^ 2) / (2 * σ ^ 2)) else 0

/-- Definitional expansion of `gaussianKernel1D`. -/
theorem gaussianKernel1D_def (band : ℕ) (σ : ℝ) (k : ℕ) :
    gaussianKernel1D band σ k =
      if k < band then Real.exp (-((k : ℝ) ^ 2) / (2 * σ ^ 2)) else 0 := rfl

/-- Evaluation formula for `gaussianKernel1D`. -/
@[simp, grind =]
theorem gaussianKernel1D_apply (band : ℕ) (σ : ℝ) (k : ℕ) :
    gaussianKernel1D band σ k =
      if k < band then Real.exp (-((k : ℝ) ^ 2) / (2 * σ ^ 2)) else 0 := rfl

/-- One-dimensional `m × m` symmetric banded Toeplitz Gaussian blur matrix. -/
def gaussianToeplitz1D (m band : ℕ) (σ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ gaussianKernel1D band σ (Int.natAbs ((i : ℤ) - (j : ℤ)))

/-- Definitional expansion of `gaussianToeplitz1D`. -/
theorem gaussianToeplitz1D_def (m band : ℕ) (σ : ℝ) :
    gaussianToeplitz1D m band σ =
      Matrix.of fun (i j : Fin m) ↦ gaussianKernel1D band σ (Int.natAbs ((i : ℤ) - (j : ℤ))) :=
  rfl

/-- Entrywise formula for `gaussianToeplitz1D`. -/
@[simp, grind =]
theorem gaussianToeplitz1D_apply (m band : ℕ) (σ : ℝ) (i j : Fin m) :
    gaussianToeplitz1D m band σ i j =
      gaussianKernel1D band σ (Int.natAbs ((i : ℤ) - (j : ℤ))) := rfl

/-- Two-dimensional separable Gaussian blurring operator
`gaussianToeplitz1D m band σ ⊗ₖ gaussianToeplitz1D m band σ` on `m × m` images. -/
def gaussianBlur2D (m band : ℕ) (σ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  gaussianToeplitz1D m band σ ⊗ₖ gaussianToeplitz1D m band σ

/-- Definitional expansion of `gaussianBlur2D`. -/
theorem gaussianBlur2D_def (m band : ℕ) (σ : ℝ) :
    gaussianBlur2D m band σ = gaussianToeplitz1D m band σ ⊗ₖ gaussianToeplitz1D m band σ := rfl

/-- Entrywise formula for `gaussianBlur2D`. -/
@[simp, grind =]
theorem gaussianBlur2D_apply (m band : ℕ) (σ : ℝ) (p q : Fin m × Fin m) :
    gaussianBlur2D m band σ p q =
      gaussianToeplitz1D m band σ p.1 q.1 * gaussianToeplitz1D m band σ p.2 q.2 := rfl

/-- `gaussianToeplitz1D m band σ` is Toeplitz. -/
theorem gaussianToeplitz1D_isToeplitz (m band : ℕ) (σ : ℝ) :
    (gaussianToeplitz1D m band σ).IsToeplitz := by
  rw [Matrix.isToeplitz_iff]
  intro i j i' j' hij
  simp only [gaussianToeplitz1D_apply, hij]

/-- `gaussianToeplitz1D m band σ` is symmetric. -/
theorem gaussianToeplitz1D_isSymm (m band : ℕ) (σ : ℝ) :
    (gaussianToeplitz1D m band σ).IsSymm := by
  rw [Matrix.IsSymm]; ext i j
  rw [Matrix.transpose_apply, gaussianToeplitz1D_apply, gaussianToeplitz1D_apply,
    ← Int.natAbs_neg, neg_sub]

/-- For `0 < band`, `gaussianToeplitz1D m band σ` is `(2 * (band - 1) + 1)`-banded. -/
theorem gaussianToeplitz1D_isBanded (m : ℕ) {band : ℕ} (hband : 0 < band) (σ : ℝ) :
    (gaussianToeplitz1D m band σ).IsBanded (band - 1) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hband.ne'
  rw [Matrix.isBanded_iff]; intro i j hij
  rw [gaussianToeplitz1D_apply, gaussianKernel1D_apply]
  have hij' : (i : ℤ) + b' < (j : ℤ) ∨ (j : ℤ) + b' < (i : ℤ) := by exact_mod_cast hij
  have hnot : ¬ (Int.natAbs ((i : ℤ) - (j : ℤ)) < b' + 1) := by omega
  exact ite_eq_right hnot

/-- All entries of `gaussianToeplitz1D m band σ` are nonnegative. -/
theorem gaussianToeplitz1D_nonneg (m band : ℕ) (σ : ℝ) (i j : Fin m) :
    0 ≤ gaussianToeplitz1D m band σ i j := by
  rw [gaussianToeplitz1D_apply, gaussianKernel1D_apply]; split_ifs <;> positivity

/-- For `0 < band`, every diagonal entry of `gaussianToeplitz1D m band σ` is strictly positive. -/
theorem gaussianToeplitz1D_diag_pos (m : ℕ) {band : ℕ} (hband : 0 < band) (σ : ℝ) (i : Fin m) :
    0 < gaussianToeplitz1D m band σ i i := by
  rw [gaussianToeplitz1D_apply, gaussianKernel1D_apply, sub_self, Int.natAbs_zero,
    ite_eq_left hband]
  positivity

/-- All entries of `gaussianBlur2D m band σ` are nonnegative. -/
theorem gaussianBlur2D_nonneg (m band : ℕ) (σ : ℝ) (p q : Fin m × Fin m) :
    0 ≤ gaussianBlur2D m band σ p q := by
  rw [gaussianBlur2D_apply]
  exact mul_nonneg (gaussianToeplitz1D_nonneg m band σ p.1 q.1)
    (gaussianToeplitz1D_nonneg m band σ p.2 q.2)

/-- For `0 < band`, every diagonal entry of `gaussianBlur2D m band σ` is strictly positive. -/
theorem gaussianBlur2D_diag_pos (m : ℕ) {band : ℕ} (hband : 0 < band) (σ : ℝ) (p : Fin m × Fin m) :
    0 < gaussianBlur2D m band σ p p := by
  rw [gaussianBlur2D_apply]
  exact mul_pos (gaussianToeplitz1D_diag_pos m hband σ p.1)
    (gaussianToeplitz1D_diag_pos m hband σ p.2)

/-- `gaussianBlur2D m band σ` is symmetric. -/
theorem gaussianBlur2D_isSymm (m band : ℕ) (σ : ℝ) : (gaussianBlur2D m band σ).IsSymm := by
  rw [gaussianBlur2D_def, Matrix.IsSymm, Matrix.transpose_kronecker,
    (gaussianToeplitz1D_isSymm m band σ).eq]

/-- Disjointness of kernels: for `0 < m`, `0 < band`, and any `σ : ℝ`,
`ker (gaussianBlur2D m band σ) ∩ ker (discreteGrad2D m) = {0}`. -/
theorem disjoint_ker_gaussianBlur2D_discreteGrad2D {m band : ℕ} (hm : 0 < m)
    (hband : 0 < band) (σ : ℝ) (x : Fin m × Fin m → ℝ)
    (hA : gaussianBlur2D m band σ *ᵥ x = 0) (hL : discreteGrad2D m *ᵥ x = 0) : x = 0 := by
  obtain ⟨c, hc⟩ := (discreteGrad2D_mulVec_eq_zero_iff_const hm x).mp hL
  let p₀ : Fin m × Fin m := (⟨0, hm⟩, ⟨0, hm⟩)
  have hrow : (gaussianBlur2D m band σ *ᵥ x) p₀ =
      c * ∑ q : Fin m × Fin m, gaussianBlur2D m band σ p₀ q := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hc q, mul_comm]
  have hsum_pos : 0 < ∑ q : Fin m × Fin m, gaussianBlur2D m band σ p₀ q :=
    Finset.sum_pos' (fun q _ ↦ gaussianBlur2D_nonneg m band σ p₀ q)
      ⟨p₀, Finset.mem_univ p₀, gaussianBlur2D_diag_pos m hband σ p₀⟩
  have hzero : c * ∑ q : Fin m × Fin m, gaussianBlur2D m band σ p₀ q = 0 := by
    rw [← hrow, hA, Pi.zero_apply]
  have hc0 : c = 0 := (mul_eq_zero.mp hzero).resolve_right hsum_pos.ne'
  ext p; rw [hc p, hc0, Pi.zero_apply]

/-- For `0 < m`, `0 < band`, `0 < γ`, and any `σ : ℝ`, the regularized normal-equation matrix
`regGramMatrix (gaussianBlur2D m band σ) γ (discreteGrad2D m)` is positive definite. -/
theorem posDef_regGramMatrix_gaussianBlur2D {m band : ℕ} (hm : 0 < m) (hband : 0 < band)
    {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) :
    (regGramMatrix (gaussianBlur2D m band σ) γ (discreteGrad2D m)).PosDef :=
  regGramMatrix_posDef hγ (disjoint_ker_gaussianBlur2D_discreteGrad2D hm hband σ)

/-- For `2 ≤ m`, the 2D discrete gradient matrix `discreteGrad2D m` is nonzero. -/
theorem discreteGrad2D_ne_zero {m : ℕ} (hm : 2 ≤ m) : discreteGrad2D m ≠ 0 := by
  intro hzero
  let p : (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m) := Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)
  let q : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hpq := congrFun (congrFun hzero p) q
  rw [discreteGrad2D_apply_inl, Matrix.zero_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply_eq, one_mul, Matrix.neumannDiffMatrix_apply] at hpq
  norm_num at hpq

/-- For `2 ≤ m`, `0 < band`, `0 < γ`, and any `σ : ℝ`, the GCV resolution trace is strictly
below `m^2` and `0 < gcvDenom (gaussianBlur2D m band σ) γ (discreteGrad2D m)`. -/
theorem gcvDenom_pos_gaussianBlur2D {m band : ℕ} (hm : 2 ≤ m) (hband : 0 < band)
    {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) :
    Matrix.trace (gcvResolutionMatrix (gaussianBlur2D m band σ) γ (discreteGrad2D m)) <
        (Fintype.card (Fin m × Fin m) : ℝ) ∧
      0 < gcvDenom (gaussianBlur2D m band σ) γ (discreteGrad2D m) := by
  have hG := posDef_regGramMatrix_gaussianBlur2D (by omega : 0 < m) hband hγ σ
  have hL := discreteGrad2D_ne_zero hm
  exact ⟨trace_gcvResolutionMatrix_lt_card hγ hG rfl hL, gcvDenom_pos hγ hG rfl hL⟩

/-- Haar coarsening of `gaussianBlur2D (2 * k) band σ` equals a Kronecker product of two
symmetric Toeplitz matrices of size `k × k`. -/
theorem haar_coarsen_gaussianBlur2D (k band : ℕ) (σ : ℝ) :
    ∃ C₁ C₂ : Matrix (Fin k) (Fin k) ℝ,
      C₁.IsSymm ∧ C₁.IsToeplitz ∧ C₂.IsSymm ∧ C₂.IsToeplitz ∧
      coarseOperator haarCoeffs k (gaussianBlur2D (2 * k) band σ) = C₁ ⊗ₖ C₂ := by
  let T := gaussianToeplitz1D (2 * k) band σ
  let C := waveletAnalysis1D haarCoeffs k * T * waveletProlong1D haarCoeffs k
  have hSymm : C.IsSymm := by
    dsimp only [C]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      transpose_waveletProlong1D, transpose_waveletAnalysis1D,
      (gaussianToeplitz1D_isSymm (2 * k) band σ).eq, Matrix.mul_assoc]
  have hToep : C.IsToeplitz :=
    haar_coarsen_isToeplitz (gaussianToeplitz1D_isToeplitz (2 * k) band σ)
  have hEq : coarseOperator haarCoeffs k (gaussianBlur2D (2 * k) band σ) = C ⊗ₖ C := by
    rw [coarseOperator_def, gaussianBlur2D_def, haar_coarsen_kronecker]
  exact ⟨C, C, hSymm, hToep, hSymm, hToep, hEq⟩

end GaussianBlurOperator

/-! ### 3. Reconstruction Quality Metrics: RRE and SSIM -/

section QualityMetrics

/-- Absolute homogeneity `l2Norm (c • v) = |c| * l2Norm v`. -/
theorem l2Norm_smul {N : Type*} [Fintype N] (c : ℝ) (v : N → ℝ) :
    l2Norm (c • v) = |c| * l2Norm v := by
  rw [l2Norm_def, l2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm_def]

/-- Relative reconstruction error `RRE(x, xTrue) = ‖x - xTrue‖₂ / ‖xTrue‖₂`. -/
def relativeReconstructionError {N : Type*} [Fintype N] (x xTrue : N → ℝ) : ℝ :=
  l2Norm (x - xTrue) / l2Norm xTrue

/-- Definitional expansion of `relativeReconstructionError`. -/
theorem relativeReconstructionError_def {N : Type*} [Fintype N] (x xTrue : N → ℝ) :
    relativeReconstructionError x xTrue = l2Norm (x - xTrue) / l2Norm xTrue := rfl

/-- Evaluation formula for `relativeReconstructionError`. -/
@[grind =]
theorem relativeReconstructionError_apply {N : Type*} [Fintype N] (x xTrue : N → ℝ) :
    relativeReconstructionError x xTrue = l2Norm (x - xTrue) / l2Norm xTrue := rfl

/-- Nonnegativity of `relativeReconstructionError`. -/
theorem relativeReconstructionError_nonneg {N : Type*} [Fintype N] (x xTrue : N → ℝ) :
    0 ≤ relativeReconstructionError x xTrue :=
  div_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)

/-- Relative reconstruction error of `xTrue` against itself is zero. -/
@[simp, grind =]
theorem relativeReconstructionError_self {N : Type*} [Fintype N] (xTrue : N → ℝ) :
    relativeReconstructionError xTrue xTrue = 0 := by
  rw [relativeReconstructionError_apply, sub_self, (l2Norm_eq_zero_iff (0 : N → ℝ)).mpr rfl,
    zero_div]

/-- Definiteness `relativeReconstructionError x xTrue = 0 ↔ x = xTrue` when `xTrue ≠ 0`. -/
theorem relativeReconstructionError_eq_zero_iff {N : Type*} [Fintype N]
    {x xTrue : N → ℝ} (hx : xTrue ≠ 0) :
    relativeReconstructionError x xTrue = 0 ↔ x = xTrue := by
  rw [relativeReconstructionError_apply, div_eq_zero_iff, l2Norm_eq_zero_iff, sub_eq_zero,
    or_iff_left (l2Norm_pos_of_ne_zero hx).ne']

/-- Triangle inequality for `relativeReconstructionError` with respect to a reference image. -/
theorem relativeReconstructionError_triangle {N : Type*} [Fintype N] (x y xTrue : N → ℝ) :
    relativeReconstructionError x xTrue ≤
      l2Norm (x - y) / l2Norm xTrue + relativeReconstructionError y xTrue := by
  have hsub : x - xTrue = (x - y) + (y - xTrue) := by ext i; simp
  have htri : l2Norm (x - xTrue) ≤ l2Norm (x - y) + l2Norm (y - xTrue) :=
    hsub ▸ l2Norm_add_le (x - y) (y - xTrue)
  rw [relativeReconstructionError_apply, relativeReconstructionError_apply, ← add_div]
  exact div_le_div_of_nonneg_right htri (l2Norm_nonneg xTrue)

/-- Scale invariance `RRE(c • x, c • xTrue) = RRE(x, xTrue)` for `c ≠ 0`. -/
theorem relativeReconstructionError_smul {N : Type*} [Fintype N]
    {c : ℝ} (hc : c ≠ 0) (x xTrue : N → ℝ) :
    relativeReconstructionError (c • x) (c • xTrue) = relativeReconstructionError x xTrue := by
  rw [relativeReconstructionError_apply, relativeReconstructionError_apply, ← smul_sub,
    l2Norm_smul, l2Norm_smul, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Local window Structural Similarity Index (SSIM) formula
`((2 μ_x μ_y + c₁)(2 σ_xy + c₂)) / ((μ_x² + μ_y² + c₁)(σ_x² + σ_y² + c₂))`. -/
def windowSSIM (μx μy σxSq σySq σxy c1 c2 : ℝ) : ℝ :=
  ((2 * μx * μy + c1) * (2 * σxy + c2)) / ((μx ^ 2 + μy ^ 2 + c1) * (σxSq + σySq + c2))

/-- Definitional expansion of `windowSSIM`. -/
theorem windowSSIM_def (μx μy σxSq σySq σxy c1 c2 : ℝ) :
    windowSSIM μx μy σxSq σySq σxy c1 c2 =
      ((2 * μx * μy + c1) * (2 * σxy + c2)) /
        ((μx ^ 2 + μy ^ 2 + c1) * (σxSq + σySq + c2)) := rfl

/-- Evaluation formula for `windowSSIM`. -/
@[simp, grind =]
theorem windowSSIM_apply (μx μy σxSq σySq σxy c1 c2 : ℝ) :
    windowSSIM μx μy σxSq σySq σxy c1 c2 =
      ((2 * μx * μy + c1) * (2 * σxy + c2)) /
        ((μx ^ 2 + μy ^ 2 + c1) * (σxSq + σySq + c2)) := rfl

/-- Weighted local mean `∑ p, w p * x p` over a finite domain `Ω`. -/
def weightedMean {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ) : ℝ := ∑ p, w p * x p

/-- Definitional expansion of `weightedMean`. -/
theorem weightedMean_def {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ) :
    weightedMean w x = ∑ p, w p * x p := rfl

/-- Evaluation formula for `weightedMean`. -/
@[simp, grind =]
theorem weightedMean_apply {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ) :
    weightedMean w x = ∑ p, w p * x p := rfl

/-- Weighted local variance `∑ p, w p * (x p - weightedMean w x)^2` over `Ω`. -/
def weightedVar {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ) : ℝ :=
  ∑ p, w p * (x p - weightedMean w x) ^ 2

/-- Definitional expansion of `weightedVar`. -/
theorem weightedVar_def {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ) :
    weightedVar w x = ∑ p, w p * (x p - weightedMean w x) ^ 2 := rfl

/-- Evaluation formula for `weightedVar`. -/
@[simp, grind =]
theorem weightedVar_apply {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ) :
    weightedVar w x = ∑ p, w p * (x p - weightedMean w x) ^ 2 := rfl

/-- Weighted local covariance `∑ p, w p * (x p - weightedMean w x) * (y p - weightedMean w y)`
over `Ω`. -/
def weightedCov {Ω : Type*} [Fintype Ω] (w x y : Ω → ℝ) : ℝ :=
  ∑ p, w p * (x p - weightedMean w x) * (y p - weightedMean w y)

/-- Definitional expansion of `weightedCov`. -/
theorem weightedCov_def {Ω : Type*} [Fintype Ω] (w x y : Ω → ℝ) :
    weightedCov w x y = ∑ p, w p * (x p - weightedMean w x) * (y p - weightedMean w y) := rfl

/-- Evaluation formula for `weightedCov`. -/
@[simp, grind =]
theorem weightedCov_apply {Ω : Type*} [Fintype Ω] (w x y : Ω → ℝ) :
    weightedCov w x y = ∑ p, w p * (x p - weightedMean w x) * (y p - weightedMean w y) := rfl

/-- Symmetry `weightedCov w x y = weightedCov w y x`. -/
theorem weightedCov_comm {Ω : Type*} [Fintype Ω] (w x y : Ω → ℝ) :
    weightedCov w x y = weightedCov w y x := by
  simp only [weightedCov_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Self-covariance equals variance: `weightedCov w x x = weightedVar w x`. -/
theorem weightedCov_self {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ) :
    weightedCov w x x = weightedVar w x := by
  simp only [weightedCov_apply, weightedVar_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Nonnegativity of `weightedVar` for nonnegative window weights. -/
theorem weightedVar_nonneg {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ p, 0 ≤ w p) (x : Ω → ℝ) :
    0 ≤ weightedVar w x :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _)

/-- Weighted Cauchy–Schwarz inequality `(weightedCov w x y)^2 ≤ weightedVar w x * weightedVar w y`
for nonnegative window weights. -/
theorem weightedCov_sq_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ p, 0 ≤ w p) (x y : Ω → ℝ) :
    (weightedCov w x y) ^ 2 ≤ weightedVar w x * weightedVar w y := by
  let a : Ω → ℝ := fun p ↦ x p - weightedMean w x
  let b : Ω → ℝ := fun p ↦ y p - weightedMean w y
  have hnonneg : 0 ≤ ∑ p : Ω, ∑ q : Ω, w p * w q * (a p * b q - a q * b p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (hw p) (hw q)) (sq_nonneg _)
  have hid : (∑ p : Ω, ∑ q : Ω, w p * w q * (a p * b q - a q * b p) ^ 2) =
      2 * (weightedVar w x * weightedVar w y - (weightedCov w x y) ^ 2) := by
    have hterm : ∀ p q : Ω,
        w p * w q * (a p * b q - a q * b p) ^ 2 =
          (w p * a p ^ 2) * (w q * b q ^ 2) - 2 * ((w p * a p * b p) * (w q * a q * b q)) +
            (w q * a q ^ 2) * (w p * b p ^ 2) := fun p q ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    rw [weightedVar_apply, weightedVar_apply, weightedCov_apply]
    dsimp [a, b]
    ring
  linarith

/-- Mean Structural Similarity Index (SSIM) averaged over windows `k : W` with dynamic range
`L` (`c₁ = (0.01 * L)^2`, `c₂ = (0.03 * L)^2`). -/
def imageSSIM {Ω W : Type*} [Fintype Ω] [Fintype W]
    (winWeight : W → Ω → ℝ) (L : ℝ) (xTrue x : Ω → ℝ) : ℝ :=
  let c1 : ℝ := (0.01 * L) ^ 2
  let c2 : ℝ := (0.03 * L) ^ 2
  (∑ k : W, windowSSIM (weightedMean (winWeight k) xTrue) (weightedMean (winWeight k) x)
    (weightedVar (winWeight k) xTrue) (weightedVar (winWeight k) x)
    (weightedCov (winWeight k) xTrue x) c1 c2) / (Fintype.card W : ℝ)

/-- Definitional expansion of `imageSSIM`. -/
theorem imageSSIM_def {Ω W : Type*} [Fintype Ω] [Fintype W]
    (winWeight : W → Ω → ℝ) (L : ℝ) (xTrue x : Ω → ℝ) :
    imageSSIM winWeight L xTrue x =
      let c1 : ℝ := (0.01 * L) ^ 2
      let c2 : ℝ := (0.03 * L) ^ 2
      (∑ k : W, windowSSIM (weightedMean (winWeight k) xTrue) (weightedMean (winWeight k) x)
        (weightedVar (winWeight k) xTrue) (weightedVar (winWeight k) x)
        (weightedCov (winWeight k) xTrue x) c1 c2) / (Fintype.card W : ℝ) := rfl

/-- Evaluation formula for `imageSSIM`. -/
@[simp, grind =]
theorem imageSSIM_apply {Ω W : Type*} [Fintype Ω] [Fintype W]
    (winWeight : W → Ω → ℝ) (L : ℝ) (xTrue x : Ω → ℝ) :
    imageSSIM winWeight L xTrue x =
      (∑ k : W, windowSSIM (weightedMean (winWeight k) xTrue) (weightedMean (winWeight k) x)
        (weightedVar (winWeight k) xTrue) (weightedVar (winWeight k) x)
        (weightedCov (winWeight k) xTrue x) ((0.01 * L) ^ 2) ((0.03 * L) ^ 2)) /
        (Fintype.card W : ℝ) := rfl

/-- Symmetry of `windowSSIM` in its two arguments. -/
theorem windowSSIM_symm (μx μy σxSq σySq σxy c1 c2 : ℝ) :
    windowSSIM μx μy σxSq σySq σxy c1 c2 = windowSSIM μy μx σySq σxSq σxy c1 c2 := by
  simp only [windowSSIM_apply]; ring

/-- Symmetry `imageSSIM winWeight L xTrue x = imageSSIM winWeight L x xTrue`. -/
theorem imageSSIM_symm {Ω W : Type*} [Fintype Ω] [Fintype W]
    (winWeight : W → Ω → ℝ) (L : ℝ) (xTrue x : Ω → ℝ) :
    imageSSIM winWeight L xTrue x = imageSSIM winWeight L x xTrue := by
  simp only [imageSSIM_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [windowSSIM_symm, weightedCov_comm]

/-- Self-similarity `windowSSIM μx μx σxSq σxSq σxSq c1 c2 = 1` when `0 < c1`, `0 < c2`, and
`0 ≤ σxSq`. -/
theorem windowSSIM_self (μx σxSq c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hσ : 0 ≤ σxSq) :
    windowSSIM μx μx σxSq σxSq σxSq c1 c2 = 1 := by
  rw [windowSSIM_apply]
  have hnum : (2 * μx * μx + c1) * (2 * σxSq + c2) =
      (μx ^ 2 + μx ^ 2 + c1) * (σxSq + σxSq + c2) := by ring
  have hden : (μx ^ 2 + μx ^ 2 + c1) * (σxSq + σxSq + c2) ≠ 0 := by positivity
  rw [hnum, div_self hden]

/-- Self-similarity `imageSSIM winWeight L xTrue xTrue = 1` for nonempty window index type `W`,
nonnegative weights, and positive dynamic range `0 < L`. -/
theorem imageSSIM_self {Ω W : Type*} [Fintype Ω] [Fintype W] [Nonempty W]
    (winWeight : W → Ω → ℝ) (hw : ∀ k p, 0 ≤ winWeight k p) {L : ℝ} (hL : 0 < L)
    (xTrue : Ω → ℝ) :
    imageSSIM winWeight L xTrue xTrue = 1 := by
  rw [imageSSIM_apply]
  have hc1 : (0 : ℝ) < (0.01 * L) ^ 2 := by positivity
  have hc2 : (0 : ℝ) < (0.03 * L) ^ 2 := by positivity
  have hsum : (∑ k : W, windowSSIM (weightedMean (winWeight k) xTrue)
      (weightedMean (winWeight k) xTrue) (weightedVar (winWeight k) xTrue)
      (weightedVar (winWeight k) xTrue) (weightedCov (winWeight k) xTrue xTrue)
      ((0.01 * L) ^ 2) ((0.03 * L) ^ 2)) = (Fintype.card W : ℝ) := by
    have hterm : ∀ k : W, windowSSIM (weightedMean (winWeight k) xTrue)
        (weightedMean (winWeight k) xTrue) (weightedVar (winWeight k) xTrue)
        (weightedVar (winWeight k) xTrue) (weightedCov (winWeight k) xTrue xTrue)
        ((0.01 * L) ^ 2) ((0.03 * L) ^ 2) = 1 := fun k ↦ by
      rw [weightedCov_self]
      exact windowSSIM_self _ _ _ _ hc1 hc2 (weightedVar_nonneg (hw k) xTrue)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Unit bound `|windowSSIM μx μy σxSq σySq σxy c1 c2| ≤ 1` under nonnegative variances,
Cauchy–Schwarz `σxy^2 ≤ σxSq * σySq`, and `0 ≤ c1`, `0 ≤ c2`. -/
theorem abs_windowSSIM_le_one {μx μy σxSq σySq σxy c1 c2 : ℝ}
    (hx : 0 ≤ σxSq) (hy : 0 ≤ σySq) (hcs : σxy ^ 2 ≤ σxSq * σySq) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    |windowSSIM μx μy σxSq σySq σxy c1 c2| ≤ 1 := by
  rw [windowSSIM_apply, ← div_mul_div_comm, abs_mul]
  have hden1 : 0 ≤ μx ^ 2 + μy ^ 2 + c1 :=
    add_nonneg (add_nonneg (sq_nonneg μx) (sq_nonneg μy)) hc1
  have hlum : |(2 * μx * μy + c1) / (μx ^ 2 + μy ^ 2 + c1)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hden1]
    refine div_le_one_of_le₀ (abs_le.mpr ⟨?_, ?_⟩) hden1
    · nlinarith [sq_nonneg (μx + μy)]
    · nlinarith [sq_nonneg (μx - μy)]
  have hcs_abs : |2 * σxy| ≤ σxSq + σySq := by
    have hsq : (2 * σxy) ^ 2 ≤ (σxSq + σySq) ^ 2 := by
      calc (2 * σxy) ^ 2 = 4 * σxy ^ 2 := by ring
        _ ≤ 4 * (σxSq * σySq) := by linarith
        _ ≤ (σxSq + σySq) ^ 2 := by nlinarith [sq_nonneg (σxSq - σySq)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by linarith))
  have hden2 : 0 ≤ σxSq + σySq + c2 := add_nonneg (add_nonneg hx hy) hc2
  have hstruct : |(2 * σxy + c2) / (σxSq + σySq + c2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hden2]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hcs_abs
    exact div_le_one_of_le₀ (abs_le.mpr ⟨by linarith, by linarith⟩) hden2
  calc |(2 * μx * μy + c1) / (μx ^ 2 + μy ^ 2 + c1)| *
        |(2 * σxy + c2) / (σxSq + σySq + c2)|
      ≤ 1 * |(2 * σxy + c2) / (σxSq + σySq + c2)| :=
          mul_le_mul_of_nonneg_right hlum (abs_nonneg _)
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hstruct zero_le_one
    _ = 1 := one_mul 1

/-- Unit bound `|imageSSIM winWeight L xTrue x| ≤ 1` for nonnegative window weights. -/
theorem abs_imageSSIM_le_one {Ω W : Type*} [Fintype Ω] [Fintype W]
    (winWeight : W → Ω → ℝ) (hw : ∀ k p, 0 ≤ winWeight k p) (L : ℝ) (xTrue x : Ω → ℝ) :
    |imageSSIM winWeight L xTrue x| ≤ 1 := by
  rw [imageSSIM_apply, abs_div, abs_of_nonneg (a := (Fintype.card W : ℝ)) (Nat.cast_nonneg _)]
  have hsum : |∑ k : W, windowSSIM (weightedMean (winWeight k) xTrue)
      (weightedMean (winWeight k) x) (weightedVar (winWeight k) xTrue)
      (weightedVar (winWeight k) x) (weightedCov (winWeight k) xTrue x)
      ((0.01 * L) ^ 2) ((0.03 * L) ^ 2)| ≤ (Fintype.card W : ℝ) := by
    calc |∑ k : W, windowSSIM (weightedMean (winWeight k) xTrue)
            (weightedMean (winWeight k) x) (weightedVar (winWeight k) xTrue)
            (weightedVar (winWeight k) x) (weightedCov (winWeight k) xTrue x)
            ((0.01 * L) ^ 2) ((0.03 * L) ^ 2)|
        ≤ ∑ k : W, |windowSSIM (weightedMean (winWeight k) xTrue)
            (weightedMean (winWeight k) x) (weightedVar (winWeight k) xTrue)
            (weightedVar (winWeight k) x) (weightedCov (winWeight k) xTrue x)
            ((0.01 * L) ^ 2) ((0.03 * L) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : W, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ abs_windowSSIM_le_one
            (weightedVar_nonneg (hw k) xTrue) (weightedVar_nonneg (hw k) x)
            (weightedCov_sq_le (hw k) xTrue x) (sq_nonneg _) (sq_nonneg _)
      _ = (Fintype.card W : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  exact div_le_one_of_le₀ hsum (Nat.cast_nonneg _)

end QualityMetrics

/-! ### 4. Intended-Domain Multi-Level Witnesses (`8 × 8` Edge-Jump Image) -/

section MultilevelWitnesses

/-- Explicit `8 × 8` (`p = 3`) benchmark test image with a sharp horizontal step edge jump. -/
def edgeTestImage8 : Fin 8 × Fin 8 → ℝ := fun p ↦ if p.1.1 < 4 then 1 else 0

/-- Definitional expansion of `edgeTestImage8`. -/
theorem edgeTestImage8_def :
    edgeTestImage8 = fun p : Fin 8 × Fin 8 ↦ if p.1.1 < 4 then 1 else 0 := rfl

/-- Entrywise formula for `edgeTestImage8`. -/
@[simp, grind =]
theorem edgeTestImage8_apply (p : Fin 8 × Fin 8) :
    edgeTestImage8 p = if p.1.1 < 4 then 1 else 0 := rfl

/-- Normalized 2D Gaussian local window weights on `8 × 8` images for SSIM evaluation. -/
def gaussianWindow8 (w p : Fin 8 × Fin 8) : ℝ :=
  let raw : (Fin 8 × Fin 8) → ℝ := fun q ↦
    Real.exp (-(((w.1.1 : ℝ) - q.1.1) ^ 2 + ((w.2.1 : ℝ) - q.2.1) ^ 2) / (2 * (3 / 2 : ℝ) ^ 2))
  raw p / ∑ q, raw q

/-- Definitional expansion of `gaussianWindow8`. -/
theorem gaussianWindow8_def (w p : Fin 8 × Fin 8) :
    gaussianWindow8 w p =
      (let raw : (Fin 8 × Fin 8) → ℝ := fun q ↦
        Real.exp (-(((w.1.1 : ℝ) - q.1.1) ^ 2 + ((w.2.1 : ℝ) - q.2.1) ^ 2) /
          (2 * (3 / 2 : ℝ) ^ 2))
      raw p / ∑ q, raw q) := rfl

/-- Entrywise formula for `gaussianWindow8`. -/
@[simp, grind =]
theorem gaussianWindow8_apply (w p : Fin 8 × Fin 8) :
    gaussianWindow8 w p =
      Real.exp (-(((w.1.1 : ℝ) - p.1.1) ^ 2 + ((w.2.1 : ℝ) - p.2.1) ^ 2) /
        (2 * (3 / 2 : ℝ) ^ 2)) /
      ∑ q : Fin 8 × Fin 8,
        Real.exp (-(((w.1.1 : ℝ) - q.1.1) ^ 2 + ((w.2.1 : ℝ) - q.2.1) ^ 2) /
          (2 * (3 / 2 : ℝ) ^ 2)) := rfl

/-- Nonnegativity of `gaussianWindow8`. -/
theorem gaussianWindow8_nonneg (w p : Fin 8 × Fin 8) : 0 ≤ gaussianWindow8 w p := by
  rw [gaussianWindow8_apply]; positivity

/-- Exact Tikhonov-backed resolution-`m` inner solver returning the normal-equation iterate `x`
and Split Bregman auxiliary difference `d - g`. -/
def tikhonovLevelSolver (γ τ : ℝ) (m : ℕ) : LevelSolver m :=
  fun A b x₀ q₀ ↦
    let rhs := b + (1 / 1000 : ℝ) • (A *ᵥ x₀)
    let x := regSubproblemSol A rhs γ (discreteGrad2D m) q₀
    let d := sbDUpdate (discreteGrad2D m) τ x q₀
    let g := sbGUpdate (discreteGrad2D m) x d q₀
    (x, d - g)

/-- Definitional expansion of `tikhonovLevelSolver`. -/
theorem tikhonovLevelSolver_def (γ τ : ℝ) (m : ℕ) :
    tikhonovLevelSolver γ τ m = fun A b x₀ q₀ ↦
      let rhs := b + (1 / 1000 : ℝ) • (A *ᵥ x₀)
      let x := regSubproblemSol A rhs γ (discreteGrad2D m) q₀
      let d := sbDUpdate (discreteGrad2D m) τ x q₀
      let g := sbGUpdate (discreteGrad2D m) x d q₀
      (x, d - g) := rfl

/-- Evaluation formula for `tikhonovLevelSolver`. -/
@[simp, grind =]
theorem tikhonovLevelSolver_apply (γ τ : ℝ) (m : ℕ)
    (A : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) (b x₀ : Fin m × Fin m → ℝ)
    (q₀ : (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m) → ℝ) :
    tikhonovLevelSolver γ τ m A b x₀ q₀ =
      let rhs := b + (1 / 1000 : ℝ) • (A *ᵥ x₀)
      let x := regSubproblemSol A rhs γ (discreteGrad2D m) q₀
      let d := sbDUpdate (discreteGrad2D m) τ x q₀
      let g := sbGUpdate (discreteGrad2D m) x d q₀
      (x, d - g) := rfl

private lemma posDef_gaussianBlur2D_add_shift {m band : ℕ} (hband : 0 < band) (σ : ℝ)
    {c : ℝ} (hc : ((2 * (band - 1) + 1 : ℕ) : ℝ) ^ 2 < c) :
    (gaussianBlur2D m band σ + c • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)).PosDef := by
  let B := gaussianBlur2D m band σ
  have hSymm : (B + c • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)).IsSymm :=
    (gaussianBlur2D_isSymm m band σ).add ((Matrix.isSymm_one).smul c)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have hB_symm : ∀ p q, B p q = B q p := fun p q ↦ by
    rw [← Matrix.transpose_apply B q p, (gaussianBlur2D_isSymm m band σ).eq]
  have hrow_1d : ∀ i : Fin m,
      ∑ j : Fin m, gaussianToeplitz1D m band σ i j ≤ ((2 * (band - 1) + 1 : ℕ) : ℝ) := by
    intro i
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) < band
    have hsplit : ∑ j : Fin m, gaussianToeplitz1D m band σ i j =
        ∑ j ∈ S, gaussianToeplitz1D m band σ i j := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gaussianToeplitz1D_apply, gaussianKernel1D_apply]; split_ifs <;> rfl
    have hle_one : ∀ j : Fin m, gaussianToeplitz1D m band σ i j ≤ 1 := fun j ↦ by
      rw [gaussianToeplitz1D_apply, gaussianKernel1D_apply]
      split_ifs
      · exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      · exact zero_le_one
    have hcard : S.card ≤ 2 * (band - 1) + 1 := by
      have hsub : S ⊆ (Finset.Icc (-((band - 1 : ℕ) : ℤ)) ((band - 1 : ℕ) : ℤ)).image
          (fun d ↦ ⟨Int.natAbs ((i : ℤ) + d) % m, Nat.mod_lt _ (Fin.pos i)⟩) := by
        intro j hj
        rw [Finset.mem_filter] at hj; rw [Finset.mem_image]
        refine ⟨(j : ℤ) - (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        ext; simp only [add_sub_cancel]; rw [Int.natAbs_natCast, Nat.mod_eq_of_lt j.isLt]
      calc S.card
          ≤ ((Finset.Icc (-((band - 1 : ℕ) : ℤ)) ((band - 1 : ℕ) : ℤ)).image
              (fun d ↦ (⟨Int.natAbs ((i : ℤ) + d) % m, Nat.mod_lt _ (Fin.pos i)⟩ :
                Fin m))).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc (-((band - 1 : ℕ) : ℤ)) ((band - 1 : ℕ) : ℤ)).card :=
            Finset.card_image_le
        _ ≤ 2 * (band - 1) + 1 := by rw [Int.card_Icc]; omega
    calc ∑ j : Fin m, gaussianToeplitz1D m band σ i j
        = ∑ j ∈ S, gaussianToeplitz1D m band σ i j := hsplit
      _ ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hle_one j
      _ = (S.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (band - 1) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
  have hrow_2d : ∀ p : Fin m × Fin m, ∑ q : Fin m × Fin m, B p q < c := by
    intro p
    have hprod : ∑ q : Fin m × Fin m, B p q =
        (∑ j₁ : Fin m, gaussianToeplitz1D m band σ p.1 j₁) *
          (∑ j₂ : Fin m, gaussianToeplitz1D m band σ p.2 j₂) := by
      simp_rw [B, gaussianBlur2D_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    have h2 : 0 ≤ ∑ j₂ : Fin m, gaussianToeplitz1D m band σ p.2 j₂ :=
      Finset.sum_nonneg fun j₂ _ ↦ gaussianToeplitz1D_nonneg m band σ p.2 j₂
    have hle : (∑ j₁ : Fin m, gaussianToeplitz1D m band σ p.1 j₁) *
        (∑ j₂ : Fin m, gaussianToeplitz1D m band σ p.2 j₂) ≤
        ((2 * (band - 1) + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (hrow_1d p.1) (hrow_1d p.2) h2 (by positivity)
    linarith
  have hquad_nonneg : 0 ≤ ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, B p q * (x p + x q) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (gaussianBlur2D_nonneg m band σ p q) (sq_nonneg _)
  have hquad_exp : (∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, B p q * (x p + x q) ^ 2) =
      2 * (∑ p : Fin m × Fin m, (∑ q : Fin m × Fin m, B p q) * x p ^ 2) +
        2 * dotProduct x (B *ᵥ x) := by
    have hpt : ∀ p q : Fin m × Fin m,
        B p q * (x p + x q) ^ 2 =
          B p q * x p ^ 2 + 2 * (x p * (B p q * x q)) + B q p * x q ^ 2 := fun p q ↦ by
      rw [hB_symm p q]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 : (∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, B p q * x p ^ 2) =
        ∑ p : Fin m × Fin m, (∑ q : Fin m × Fin m, B p q) * x p ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 : (∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, B q p * x q ^ 2) =
        ∑ p : Fin m × Fin m, (∑ q : Fin m × Fin m, B p q) * x p ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_mul _ _ _).symm
    have h3 : (∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, 2 * (x p * (B p q * x q))) =
        2 * dotProduct x (B *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  have hlower : ∑ p : Fin m × Fin m, (c - ∑ q : Fin m × Fin m, B p q) * x p ^ 2 ≤
      dotProduct x ((B + c • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)) *ᵥ x) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct x x = ∑ p : Fin m × Fin m, x p ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ (sq (x p)).symm
    rw [hdot, Finset.mul_sum]
    have hsub : ∀ p : Fin m × Fin m, (c - ∑ q : Fin m × Fin m, B p q) * x p ^ 2 =
        c * x p ^ 2 - (∑ q : Fin m × Fin m, B p q) * x p ^ 2 := fun p ↦ by ring
    simp_rw [hsub, Finset.sum_sub_distrib]; linarith
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin m × Fin m, x p₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have hpos_sum : 0 < ∑ p : Fin m × Fin m, (c - ∑ q : Fin m × Fin m, B p q) * x p ^ 2 :=
    Finset.sum_pos'
      (fun p _ ↦ mul_nonneg (sub_nonneg.mpr (hrow_2d p).le) (sq_nonneg _))
      ⟨p₀, Finset.mem_univ p₀, mul_pos (sub_pos.mpr (hrow_2d p₀)) (sq_pos_of_ne_zero hp₀)⟩
  simpa using lt_of_lt_of_le hpos_sum hlower

private lemma haar_coarsen_two_step_gaussianBlur2D (k band : ℕ) (σ : ℝ) :
    ∃ C₁ : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ, ∃ C₂ : Matrix (Fin k) (Fin k) ℝ,
      C₁.IsSymm ∧ C₁.IsToeplitz ∧ C₂.IsSymm ∧ C₂.IsToeplitz ∧
      coarseOperator haarCoeffs (2 * k) (gaussianBlur2D (2 * (2 * k)) band σ) = C₁ ⊗ₖ C₁ ∧
      coarseOperator haarCoeffs k (C₁ ⊗ₖ C₁) = C₂ ⊗ₖ C₂ := by
  let T := gaussianToeplitz1D (2 * (2 * k)) band σ
  let C₁ := waveletAnalysis1D haarCoeffs (2 * k) * T * waveletProlong1D haarCoeffs (2 * k)
  let C₂ := waveletAnalysis1D haarCoeffs k * C₁ * waveletProlong1D haarCoeffs k
  have hC₁_symm : C₁.IsSymm := by
    dsimp only [C₁]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_waveletProlong1D,
      transpose_waveletAnalysis1D, (gaussianToeplitz1D_isSymm (2 * (2 * k)) band σ).eq,
      ← Matrix.mul_assoc]
  have hC₁_toep : C₁.IsToeplitz :=
    haar_coarsen_isToeplitz (gaussianToeplitz1D_isToeplitz (2 * (2 * k)) band σ)
  have hC₂_symm : C₂.IsSymm := by
    dsimp only [C₂]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_waveletProlong1D,
      transpose_waveletAnalysis1D, hC₁_symm.eq, ← Matrix.mul_assoc]
  have hC₂_toep : C₂.IsToeplitz := haar_coarsen_isToeplitz hC₁_toep
  exact ⟨C₁, C₂, hC₁_symm, hC₁_toep, hC₂_symm, hC₂_toep,
    by rw [coarseOperator_def]; exact haar_coarsen_kronecker (2 * k) T T,
    by rw [coarseOperator_def]; exact haar_coarsen_kronecker k C₁ C₁⟩

/-- Joint intended-domain witness on the `8 × 8` (`p = 3`) step-edge test image blurred by
`gaussianBlur2D 8 3 (7 / 2)` (`σ = 3.5`) with 2D discrete gradient `discreteGrad2D 8`,
verifying non-degenerate edge gradients, positive definiteness of the regularized normal operator
and GCV denominator, three-level (`8 × 8 → 4 × 4 → 2 × 2`) operator hierarchy inheritance under
both Haar and Db4 wavelets, exact Tikhonov-backed inner solver realization across IRLS, MM
(monotone smoothed-objective descent), Split Bregman, Approach X, and Approach D, and RRE/SSIM
reconstruction metrics. -/
theorem exists_intendedDomain_multilevel_witness :
    let A8 : Matrix (Fin (2 ^ 3) × Fin (2 ^ 3)) (Fin (2 ^ 3) × Fin (2 ^ 3)) ℝ :=
      gaussianBlur2D 8 3 (7 / 2)
    let L8 := discreteGrad2D 8
    let b8 : Fin 8 × Fin 8 → ℝ := A8 *ᵥ edgeTestImage8
    let G8 := regGramMatrix A8 (1 / 10) L8
    let B8 : Matrix (Fin (2 ^ 3) × Fin (2 ^ 3)) (Fin (2 ^ 3) × Fin (2 ^ 3)) ℝ := A8 + (26 : ℝ) • 1
    let solve := tikhonovLevelSolver (1 / 10) (1 / 200)
    (L8 *ᵥ edgeTestImage8 ≠ 0) ∧ (G8.PosDef ∧ 0 < gcvDenom A8 (1 / 10) L8) ∧
    ((∀ w : WaveletFamily, ∀ i ≤ 3, (levelOperator (familyCoeffs w) 3 i A8).IsSymm) ∧
      (∀ w : WaveletFamily, (levelOperator (familyCoeffs w) 3 1 G8).PosDef ∧
        (levelOperator (familyCoeffs w) 3 2 G8).PosDef ∧
        (levelOperator (familyCoeffs w) 3 2 B8).PosDef) ∧
      (∃ C₁ : Matrix (Fin 4) (Fin 4) ℝ, ∃ C₂ : Matrix (Fin 2) (Fin 2) ℝ,
        C₁.IsSymm ∧ C₁.IsToeplitz ∧ C₂.IsSymm ∧ C₂.IsToeplitz ∧
        coarseOperator haarCoeffs 4 A8 = C₁ ⊗ₖ C₁ ∧
        coarseOperator haarCoeffs 2 (C₁ ⊗ₖ C₁) = C₂ ⊗ₖ C₂)) ∧
    ((∀ xCurr y, irlsObjective A8 b8 L8 (1 / 10) (3 / 100) xCurr
          (irlsStep L8 (3 / 100) (1 / 10) (regSubproblemSol A8 b8) xCurr) ≤
        irlsObjective A8 b8 L8 (1 / 10) (3 / 100) xCurr y) ∧
      (l2NormSq (irlsAugmentedMatrix A8 L8 (1 / 10) (3 / 100) edgeTestImage8 *ᵥ edgeTestImage8 -
        irlsAugmentedRhs b8 L8 (3 / 100) edgeTestImage8) =
          irlsObjective A8 b8 L8 (1 / 10) (3 / 100) edgeTestImage8 edgeTestImage8) ∧
      (∀ xCurr, mmSmoothedObjective A8 b8 L8 (1 / 10) (3 / 100)
          (mmStep L8 (3 / 100) (1 / 10) (regSubproblemSol A8 b8) xCurr) ≤
        mmSmoothedObjective A8 b8 L8 (1 / 10) (3 / 100) xCurr) ∧
      (mmSmoothedObjective A8 b8 L8 (1 / 10) (3 / 100)
          (mmRun L8 (3 / 100) (1 / 1000) (fun _ ↦ 1 / 10) (regSubproblemSol A8 b8)
            edgeTestImage8 0) ≤
        mmSmoothedObjective A8 b8 L8 (1 / 10) (3 / 100) edgeTestImage8) ∧
      (l2NormSq (mmAugmentedMatrix A8 L8 (1 / 10) *ᵥ edgeTestImage8 -
        mmAugmentedRhs b8 L8 (1 / 10) (3 / 100) edgeTestImage8) =
          mmObjective A8 b8 L8 (1 / 10) (3 / 100) edgeTestImage8 edgeTestImage8) ∧
      (∀ dCurr gCurr y, sbXObjective A8 b8 L8 (1 / 10) dCurr gCurr
          (sbStep L8 (1 / 200) (1 / 10) (regSubproblemSol A8 b8) dCurr gCurr).1 ≤
        sbXObjective A8 b8 L8 (1 / 10) dCurr gCurr y) ∧
      (l2NormSq (sbAugmentedMatrix A8 L8 (1 / 10) *ᵥ edgeTestImage8 -
        sbAugmentedRhs b8 (1 / 10) 0 0) = sbXObjective A8 b8 L8 (1 / 10) 0 0 edgeTestImage8) ∧
      (∀ w : WaveletFamily,
        mgmVCycle (familyCoeffs w) .strategyX solve 3 2 0 (by decide) (by decide) A8 b8 =
          solve (2 ^ (3 - 0)) A8 b8
            ((waveletProlong2D (familyCoeffs w) (2 ^ (3 - (0 + 1))) *ᵥ
              (mgmVCycle (familyCoeffs w) .strategyX solve 3 2 1 (by decide) (by decide)
                (coarseOperator (familyCoeffs w) (2 ^ (3 - (0 + 1)))
                  (A8.reindex (levelStepEquiv 3 0 (by decide)) (levelStepEquiv 3 0 (by decide))))
                (coarseRhs (familyCoeffs w) (2 ^ (3 - (0 + 1)))
                  (b8 ∘ (levelStepEquiv 3 0 (by decide)).symm))).1) ∘
              levelStepEquiv 3 0 (by decide)) 0) ∧
      (∀ w : WaveletFamily,
        mgmVCycle (familyCoeffs w) .strategyD solve 3 2 0 (by decide) (by decide) A8 b8 =
          solve (2 ^ (3 - 0)) A8 b8 0
            ((auxTransferOp (familyCoeffs w) (2 ^ (3 - (0 + 1)))
              (mgmVCycle (familyCoeffs w) .strategyD solve 3 2 1 (by decide) (by decide)
                (coarseOperator (familyCoeffs w) (2 ^ (3 - (0 + 1)))
                  (A8.reindex (levelStepEquiv 3 0 (by decide)) (levelStepEquiv 3 0 (by decide))))
                (coarseRhs (familyCoeffs w) (2 ^ (3 - (0 + 1)))
                  (b8 ∘ (levelStepEquiv 3 0 (by decide)).symm))).2) ∘
              (auxStepEquiv 3 0 (by decide)).symm)) ∧
      (∀ w : WaveletFamily, ∀ d4 g4, auxTransferOp (familyCoeffs w) 4 (d4 - g4) =
        auxTransferOp (familyCoeffs w) 4 d4 - auxTransferOp (familyCoeffs w) 4 g4) ∧
      (∀ u4 : (Fin 4 × Fin 3) ⊕ (Fin 3 × Fin 4) → ℝ,
        let w4 := irlsWeight (3 / 100) u4
        (∀ r, 0 ≤ auxTransferOp haarCoeffs 4 w4 r) ∧
        (∀ (j : Fin 8) (i : Fin 7), i.1 < 6 →
          0 < auxTransferOp haarCoeffs 4 w4 (Sum.inl (j, i))) ∧
        (∀ (j : Fin 7) (i : Fin 8), j.1 < 6 →
          0 < auxTransferOp haarCoeffs 4 w4 (Sum.inr (j, i))))) ∧
    (relativeReconstructionError edgeTestImage8 edgeTestImage8 = 0 ∧
      0 < relativeReconstructionError b8 edgeTestImage8 ∧
      imageSSIM gaussianWindow8 1 edgeTestImage8 edgeTestImage8 = 1 ∧
      |imageSSIM gaussianWindow8 1 edgeTestImage8 b8| ≤ 1) := by
  intro A8 L8 b8 G8 B8 solve
  have hgrad : L8 *ᵥ edgeTestImage8 ≠ 0 := by
    intro h; dsimp only [L8] at h
    rw [discreteGrad2D_mulVec_eq_zero_iff_const (by decide : 0 < 8)] at h
    obtain ⟨c, hc⟩ := h
    have h0 := hc (0, 0); have h4 := hc (4, 0)
    simp [edgeTestImage8_apply] at h0 h4; linarith
  have hG8 : G8.PosDef := posDef_regGramMatrix_gaussianBlur2D
    (by decide : 0 < 8) (by decide : 0 < 3) (by norm_num : (0 : ℝ) < 1 / 10) (7 / 2)
  have hgcv : 0 < gcvDenom A8 (1 / 10) L8 := (gcvDenom_pos_gaussianBlur2D
    (by decide : 2 ≤ 8) (by decide : 0 < 3) (by norm_num : (0 : ℝ) < 1 / 10) (7 / 2)).2
  have hB8_pd : B8.PosDef :=
    posDef_gaussianBlur2D_add_shift (by decide : 0 < 3) (7 / 2) (by norm_num)
  have hsymm_hier : ∀ w : WaveletFamily, ∀ i ≤ 3, (levelOperator (familyCoeffs w) 3 i A8).IsSymm :=
    fun w i hi ↦ levelOperator_isSymm (familyCoeffs w) 3 i hi (gaussianBlur2D_isSymm 8 3 (7 / 2))
  have hpd_hier : ∀ w : WaveletFamily, (levelOperator (familyCoeffs w) 3 1 G8).PosDef ∧
      (levelOperator (familyCoeffs w) 3 2 G8).PosDef ∧
      (levelOperator (familyCoeffs w) 3 2 B8).PosDef := by
    intro w
    have h1 := levelOperator_posDef (familyFilter w) 3 1 (by decide) hG8
    have h2 := levelOperator_posDef (familyFilter w) 3 2 (by decide) hG8
    have h3 := levelOperator_posDef (familyFilter w) 3 2 (by decide) hB8_pd
    rw [familyFilter_coeff] at h1 h2 h3; exact ⟨h1, h2, h3⟩
  have hirls_min : ∀ xCurr y, irlsObjective A8 b8 L8 (1 / 10) (3 / 100) xCurr
        (irlsStep L8 (3 / 100) (1 / 10) (regSubproblemSol A8 b8) xCurr) ≤
      irlsObjective A8 b8 L8 (1 / 10) (3 / 100) xCurr y := by
    intro xCurr y
    let D := Matrix.diagonal (irlsWeight (3 / 100) (L8 *ᵥ xCurr)) * L8
    have hker : ∀ z : Fin 8 × Fin 8 → ℝ, A8 *ᵥ z = 0 → D *ᵥ z = 0 → z = 0 := by
      intro z hAz hDz
      have hLz : L8 *ᵥ z = 0 := by
        ext i; have hi := congrFun hDz i
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hi
        exact (mul_eq_zero.mp hi).resolve_left
          (irlsWeight_pos (by norm_num : (0 : ℝ) < 3 / 100) (L8 *ᵥ xCurr) i).ne'
      exact disjoint_ker_gaussianBlur2D_discreteGrad2D
        (by decide : 0 < 8) (by decide : 0 < 3) (7 / 2) z hAz hLz
    rw [irlsObjective_eq_genericSubObjective, irlsObjective_eq_genericSubObjective, irlsStep_apply]
    exact regSubproblemSol_isMin (regGramMatrix_posDef (by norm_num : (0 : ℝ) < 1 / 10) hker)
      (by norm_num) y
  have hmm_step : ∀ xCurr, mmSmoothedObjective A8 b8 L8 (1 / 10) (3 / 100)
        (mmStep L8 (3 / 100) (1 / 10) (regSubproblemSol A8 b8) xCurr) ≤
      mmSmoothedObjective A8 b8 L8 (1 / 10) (3 / 100) xCurr := by
    intro xCurr
    refine mmStep_descent A8 b8 L8 (by norm_num) (by norm_num) xCurr _ fun y ↦ ?_
    rw [mmObjective_eq_genericSubObjective, mmObjective_eq_genericSubObjective, mmStep_apply]
    exact regSubproblemSol_isMin hG8 (by norm_num) y
  have hmm_run : mmSmoothedObjective A8 b8 L8 (1 / 10) (3 / 100)
      (mmRun L8 (3 / 100) (1 / 1000) (fun _ ↦ 1 / 10) (regSubproblemSol A8 b8)
        edgeTestImage8 0) ≤
      mmSmoothedObjective A8 b8 L8 (1 / 10) (3 / 100) edgeTestImage8 := by
    rw [mmRun_zero, mmParamAt_of_le _ (by decide : 0 ≤ 3)]; exact hmm_step edgeTestImage8
  have hsb_min : ∀ dCurr gCurr y, sbXObjective A8 b8 L8 (1 / 10) dCurr gCurr
        (sbStep L8 (1 / 200) (1 / 10) (regSubproblemSol A8 b8) dCurr gCurr).1 ≤
      sbXObjective A8 b8 L8 (1 / 10) dCurr gCurr y := by
    intro dCurr gCurr y
    rw [sbXObjective_eq_genericSubObjective, sbXObjective_eq_genericSubObjective, sbStep_def]
    exact regSubproblemSol_isMin hG8 (by norm_num) y
  have hrre_blur : 0 < relativeReconstructionError b8 edgeTestImage8 := by
    rw [relativeReconstructionError_apply]
    have hx_ne : edgeTestImage8 ≠ 0 := fun h ↦ by
      have h00 := congrFun h (0, 0); simp [edgeTestImage8_apply] at h00
    have hdiff_ne : b8 - edgeTestImage8 ≠ 0 := by
      intro h; have h40 := congrFun h (4, 0)
      rw [Pi.sub_apply, Pi.zero_apply, edgeTestImage8_apply] at h40
      have hval4 : ((4 : Fin 8) : ℕ) = 4 := rfl
      rw [hval4] at h40; norm_num at h40
      have hb_pos : 0 < b8 (4, 0) := by
        dsimp only [b8]; rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_pos'
          (fun q _ ↦ mul_nonneg (gaussianBlur2D_nonneg 8 3 (7 / 2) (4, 0) q) (by
            rw [edgeTestImage8_apply]; split_ifs <;> norm_num))
          ⟨(3, 0), Finset.mem_univ (3, 0), mul_pos ?_ (by simp [edgeTestImage8_apply])⟩
        dsimp only [A8]
        have h43 : Int.natAbs (((4 : Fin 8) : ℤ) - ((3 : Fin 8) : ℤ)) < 3 := by decide
        have h00 : Int.natAbs (((0 : Fin 8) : ℤ) - ((0 : Fin 8) : ℤ)) < 3 := by decide
        simp only [gaussianBlur2D_apply, gaussianToeplitz1D_apply, gaussianKernel1D_apply,
          h43, h00, ↓reduceIte]; positivity
      linarith
    exact div_pos (l2Norm_pos_of_ne_zero hdiff_ne) (l2Norm_pos_of_ne_zero hx_ne)
  exact ⟨hgrad, ⟨hG8, hgcv⟩,
    ⟨hsymm_hier, hpd_hier, haar_coarsen_two_step_gaussianBlur2D 2 3 (7 / 2)⟩,
    ⟨hirls_min,
      irlsAugmented_eq A8 b8 L8 (by norm_num) (by norm_num) edgeTestImage8 edgeTestImage8,
      hmm_step, hmm_run,
      mmAugmented_eq A8 b8 L8 (by norm_num) (3 / 100) edgeTestImage8 edgeTestImage8,
      hsb_min, sbAugmented_eq A8 b8 L8 (by norm_num) 0 0 edgeTestImage8,
      fun w ↦ mgmVCycle_step_strategyX (familyCoeffs w) solve 3 2 0 (by decide) (by decide)
        (by decide) A8 b8,
      fun w ↦ mgmVCycle_step_strategyD (familyCoeffs w) solve 3 2 0 (by decide) (by decide)
        (by decide) A8 b8,
      fun w d4 g4 ↦ auxTransferOp_sb_sub (familyCoeffs w) 4 d4 g4,
      fun u4 ↦ auxTransferOp_haar_pos (by decide : 2 ≤ 4)
        (irlsWeight_pos (by norm_num : (0 : ℝ) < 3 / 100) u4)⟩,
    ⟨relativeReconstructionError_self edgeTestImage8, hrre_blur,
      imageSSIM_self gaussianWindow8 gaussianWindow8_nonneg one_pos edgeTestImage8,
      abs_imageSSIM_le_one gaussianWindow8 gaussianWindow8_nonneg 1 edgeTestImage8 b8⟩⟩

end MultilevelWitnesses

end Papers.arxiv_2608_17123
