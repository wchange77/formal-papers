module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Sebastian Miron, David
   Brie, "A general framework for constrained convex quaternion optimization", arXiv:2102.02763
   (v1), https://arxiv.org/abs/2102.02763, DOI: https://doi.org/10.1109/TSP.2021.3137746.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02763.WidelyAffineGHR
public import PaperLib.Optimization.ADMM.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Constrained Widely Linear Least Squares and Appendix A Gradients

Formalizes Section VI-A and Appendix A of Flamant, Miron, and Brie (`arXiv:2102.02763v1`) under
standard Lean axioms:

- **Appendix A (`\label{app:WLgradient}`)**: Repaired conjugated quaternion gradient
  `quatConjGrad_half_norm_sq_widelyAffine` of
  `f(q) = (1 / 2) * ‖A₁ q + A₂ q^i + A₃ q^j + A₄ q^k - b‖₂²`, restoring `A₃ᴴ` and `A₄ᴴ` in
  place of the repeated `A₂ᴴ` typo.
- **Section VI-A (`\label{sub:constrainedWLLS}`, eqs. (88)–(101))**: Constrained widely linear least
  squares via Q-ADMM (`ADMM.IsAdmmXMin`, `ADMM.IsAdmmZMin`, `ADMM.admmDualUpdate`), real- and
  quaternion-augmented normal equations (`wlls_realAug_optimality_iff`,
  `wlls_quatAug_normalEq_iff_realAug`), normal-matrix invertibility and closed-form solutions for
  `0 < ρ` (`isUnit_wlls_realAug_normalMat`, `wlls_realAug_unique_solution_eq_inv`,
  `exists_wlls_quatAug_normalMat_inv`, `wlls_quatAug_unique_solution_eq`), strictly linear
  specialization `P₂ = P₃ = P₄ = 0` (`wlls_linear_normalEq_iff`,
  `exists_wlls_linear_normalMat_inv`, `wlls_linear_unique_solution_eq`), explicit quaternion
  gradient descent updates (`wllsGradDescentStep_eq_explicit`), and a non-vacuous domain witness
  (`nonvacuous_constrained_wlls_witness`).

## Main declarations

- `Papers.«arxiv-2102.02763».widelyLsObj`,
  `Papers.«arxiv-2102.02763».quatConjGrad_half_norm_sq_widelyAffine`,
  `Papers.«arxiv-2102.02763».quatConjGrad_half_norm_sq_sub`,
  `Papers.«arxiv-2102.02763».quatConjGrad_add`,
  `Papers.«arxiv-2102.02763».quatConjGrad_smul`
- `Papers.«arxiv-2102.02763».wllsObj`, `Papers.«arxiv-2102.02763».wllsSubproblemObj`,
  `Papers.«arxiv-2102.02763».wlls_realAug_optimality_iff`,
  `Papers.«arxiv-2102.02763».isUnit_wlls_realAug_normalMat`,
  `Papers.«arxiv-2102.02763».wlls_realAug_unique_solution_eq_inv`,
  `Papers.«arxiv-2102.02763».wlls_quatAug_normalEq_iff_realAug`,
  `Papers.«arxiv-2102.02763».exists_quat_gram_normalMat_inv`,
  `Papers.«arxiv-2102.02763».exists_wlls_quatAug_normalMat_inv`,
  `Papers.«arxiv-2102.02763».wlls_quatAug_unique_solution_eq`,
  `Papers.«arxiv-2102.02763».wlls_linear_normalEq_iff`,
  `Papers.«arxiv-2102.02763».exists_wlls_linear_normalMat_inv`,
  `Papers.«arxiv-2102.02763».wlls_linear_unique_solution_eq`,
  `Papers.«arxiv-2102.02763».wllsGradDescentStep`,
  `Papers.«arxiv-2102.02763».wllsGradDescentStep_eq_explicit`
- `Papers.«arxiv-2102.02763».nonvacuous_constrained_wlls_witness`

## Source correspondence

Anchored to `quaternionConvexOptimization.tex`:

- Appendix A (`\label{app:WLgradient}`, lines 1481–1491): `widelyLsObj`,
  `quatConjGrad_half_norm_sq_widelyAffine`, `quatConjGrad_half_norm_sq_sub`.
- Section VI-A (`\label{sub:constrainedWLLS}`, `prob:constrainedWLLS`–
  `eq:gradienDescentSubproblem`, lines 1254–1351): `wllsObj`, `wllsSubproblemObj`,
  `wlls_admm_xMin_iff`, `wlls_admm_zMin_charIndicator_iff_proj`, `wlls_realAug_optimality_iff`,
  `isUnit_wlls_realAug_normalMat`, `wlls_realAug_unique_solution_eq_inv`,
  `wlls_quatAug_normalEq_iff_realAug`, `exists_wlls_quatAug_normalMat_inv`,
  `wlls_quatAug_unique_solution_eq`, `wlls_linear_normalEq_iff`,
  `exists_wlls_linear_normalMat_inv`, `wlls_linear_unique_solution_eq`, `wllsGradDescentStep`,
  `wllsGradDescentStep_eq_explicit`.
-/

namespace Papers.arxiv_2102_02763

open Quaternion Matrix
open scoped RealInnerProductSpace ENNReal NNReal

public section

/-! ### Appendix A: Widely Linear Least Squares Gradient -/

/-- Widely linear least-squares objective
`f(q) = (1 / 2) * ‖A₁ q + A₂ q^i + A₃ q^j + A₄ q^k - b‖₂²` (`\label{app:WLgradient}`). -/
noncomputable def widelyLsObj {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (b : Fin p → ℍ) (q : QVec n) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b)‖ ^ 2

/-- Definitional unfolding of `widelyLsObj`. -/
theorem widelyLsObj_def {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (b : Fin p → ℍ) (q : QVec n) :
    widelyLsObj A₁ A₂ A₃ A₄ b q =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b)‖ ^ 2 := by
  unfold widelyLsObj; rfl

theorem widelyLsObj_nonneg {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (b : Fin p → ℍ) (q : QVec n) : 0 ≤ widelyLsObj A₁ A₂ A₃ A₄ b q := by
  rw [widelyLsObj_def]; positivity

/-- Representation of `widelyLsObj` in augmented real coordinates `RVec n`. -/
theorem widelyLsObj_eq_realAug {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (b : Fin p → ℍ) (q : QVec n) :
    widelyLsObj A₁ A₂ A₃ A₄ b q =
      (1 / 2 : ℝ) *
        ‖realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n q) -
          augRealEquiv p (WithLp.toLp 2 b)‖ ^ 2 := by
  rw [widelyLsObj_def, (conservation_norm_sq _).1]
  congr 2
  have hlin :
      augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b)) =
        augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)) -
          augRealEquiv p (WithLp.toLp 2 b) := by
    rw [← map_sub]; rfl
  rw [hlin, realAugLinOfWidely_augRealEquiv]

private lemma quatConjGrad_eq_quarter_augJ_mulVec_zero {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    quatConjGrad f q =
      WithLp.toLp 2 fun i : Fin n ↦
        let gR := gradient (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) (augRealEquiv n q)
        (((1 / 4 : ℝ) : ℍ) • (augJ n *ᵥ fun idx : Fin 4 × Fin n ↦ (gR idx : ℍ))) (0, i) := by
  ext i : 1
  have h0 : quatConjGrad f q i = augQuatConjGrad f q (0, i) := by
    rw [augQuatConjGrad_eq_augQuat, augQuat_apply, canonInvol_zero]
  have hfun : augRealFun f = fun x : RVec n ↦ f ((augRealEquiv n).symm x) :=
    funext (augRealFun_apply f)
  rw [h0, augQuatConjGrad_eq_quarter_augJ_mulVec, augRealGrad_def, hfun]

private lemma hasFDerivAt_half_norm_sq_clm_sub {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (b : F) (x : E) :
    HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖L y - b‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (L x - b)).comp L)) x :=
  ((L.hasFDerivAt (x := x)).sub_const b).norm_sq.const_mul (1 / 2 : ℝ)

private lemma finset_sum_hom {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (f : α → β) (hf0 : f 0 = 0) (hfadd : ∀ x y, f (x + y) = f x + f y)
    (s : Finset ι) (g : ι → α) : f (∑ x ∈ s, g x) = ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | @insert a s ha ih => rw [Finset.sum_insert ha, hfadd, ih, Finset.sum_insert ha]

private lemma quat_quarter_mul_four : ((1 / 4 : ℝ) : ℍ) * ((4 : ℝ) : ℍ) = 1 := by
  rw [← Quaternion.coe_mul]; norm_num

private lemma quat_mat_smul_right {a b c : Type} [Fintype b] (s : ℝ)
    (M : Matrix a b ℍ) (N : Matrix b c ℍ) : M * ((s : ℍ) • N) = (s : ℍ) • (M * N) := by
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, ← Quaternion.coe_commutes s, mul_assoc]

private lemma quat_mulVec_smul_right {a b : Type} [Fintype b] (s : ℝ)
    (M : Matrix a b ℍ) (v : b → ℍ) : M *ᵥ ((s : ℍ) • v) = (s : ℍ) • (M *ᵥ v) := by
  ext i : 1
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← Quaternion.coe_commutes s, mul_assoc]

private lemma augJ_mulVec_conjTranspose_cancel {n : ℕ} (w : Fin 4 × Fin n → ℍ) :
    augJ n *ᵥ (((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ *ᵥ w)) = w := by
  have h4coe : (4 : ℍ) = ((4 : ℝ) : ℍ) := rfl
  rw [quat_mulVec_smul_right, Matrix.mulVec_mulVec, augJ_mul_augJ_conjTranspose n, h4coe,
    smul_mulVec, one_mulVec, smul_smul, quat_quarter_mul_four, one_smul]

private lemma realAugMat_mulVec_coe {α β : Type} [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℝ) :
    (fun i : α ↦ ((M *ᵥ v) i : ℍ)) = M.map (algebraMap ℝ ℍ) *ᵥ fun j : β ↦ (v j : ℍ) := by
  ext i : 1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  change (algebraMap ℝ ℍ) (∑ j, M i j * v j) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_mul]; rfl

private lemma realAugMat_transpose_map_coe {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) :
    ((realAugMatOfWidely A₁ A₂ A₃ A₄)ᵀ).map (algebraMap ℝ ℍ) =
      ((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ * (quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ * augJ p) := by
  have hcoe := realAugMatOfWidely_map_coe A₁ A₂ A₃ A₄
  ext a b : 1
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  have hstar :
      star (((realAugMatOfWidely A₁ A₂ A₃ A₄).map (algebraMap ℝ ℍ)) b a) =
        (algebraMap ℝ ℍ) (realAugMatOfWidely A₁ A₂ A₃ A₄ b a) := by
    simp [Matrix.map_apply]
  rw [← hstar, hcoe]
  have hsmulL :
      (((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n)) b a =
        ((1 / 4 : ℝ) : ℍ) * ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n) b a := rfl
  have hsmulR :
      (((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ * (quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ * augJ p)) a b =
        ((1 / 4 : ℝ) : ℍ) * ((augJ n)ᴴ * (quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ * augJ p) a b := rfl
  rw [hsmulL, hsmulR, star_mul, Quaternion.star_coe, ← Quaternion.coe_commutes (1 / 4 : ℝ)]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul, star_star,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm

private def widelyCoeff {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (c : Fin 4) : Matrix (Fin p) (Fin n) ℍ :=
  match c with | 0 => A₁ | 1 => A₂ | 2 => A₃ | 3 => A₄

private lemma canonInvol_basis_recovery (a b : Fin 4 → ℍ)
    (h : ∀ s : Fin 4, ∑ k : Fin 4, a k * canonInvol k (canonUnit s) =
      ∑ k : Fin 4, b k * canonInvol k (canonUnit s)) : a = b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h0 h1 h2 h3
  have hc00 : canonInvol 0 (canonUnit 0) = 1 := by simp
  have hc10 : canonInvol 1 (canonUnit 0) = 1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hc20 : canonInvol 2 (canonUnit 0) = 1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hc30 : canonInvol 3 (canonUnit 0) = 1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hc01 : canonInvol 0 (canonUnit 1) = qi := by simp
  have hc11 : canonInvol 1 (canonUnit 1) = qi := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def]
  have hc21 : canonInvol 2 (canonUnit 1) = -qi := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def]
  have hc31 : canonInvol 3 (canonUnit 1) = -qi := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def]
  have hc02 : canonInvol 0 (canonUnit 2) = qj := by simp
  have hc12 : canonInvol 1 (canonUnit 2) = -qj := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qj_def]
  have hc22 : canonInvol 2 (canonUnit 2) = qj := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qj_def]
  have hc32 : canonInvol 3 (canonUnit 2) = -qj := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qj_def]
  have hc03 : canonInvol 0 (canonUnit 3) = qk := by simp
  have hc13 : canonInvol 1 (canonUnit 3) = -qk := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qk_def]
  have hc23 : canonInvol 2 (canonUnit 3) = -qk := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qk_def]
  have hc33 : canonInvol 3 (canonUnit 3) = qk := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qk_def]
  rw [hc00, hc10, hc20, hc30, mul_one, mul_one, mul_one, mul_one,
    mul_one, mul_one, mul_one, mul_one] at h0
  have h1' : a 0 + a 1 - a 2 - a 3 = b 0 + b 1 - b 2 - b 3 := by
    rw [hc01, hc11, hc21, hc31, mul_neg, mul_neg] at h1
    have hm := congrArg (fun z : ℍ ↦ z * (-qi)) h1
    simp only [add_mul] at hm
    simp only [neg_mul, mul_assoc, mul_neg, qi_sq, neg_neg, mul_one] at hm
    simpa only [← sub_eq_add_neg] using hm
  have h2' : a 0 - a 1 + a 2 - a 3 = b 0 - b 1 + b 2 - b 3 := by
    rw [hc02, hc12, hc22, hc32, mul_neg, mul_neg] at h2
    have hm := congrArg (fun z : ℍ ↦ z * (-qj)) h2
    simp only [add_mul] at hm
    simp only [neg_mul, mul_assoc, mul_neg, qj_sq, neg_neg, mul_one] at hm
    simpa only [← sub_eq_add_neg] using hm
  have h3' : a 0 - a 1 - a 2 + a 3 = b 0 - b 1 - b 2 + b 3 := by
    rw [hc03, hc13, hc23, hc33, mul_neg, mul_neg] at h3
    have hm := congrArg (fun z : ℍ ↦ z * (-qk)) h3
    simp only [add_mul] at hm
    simp only [neg_mul, mul_assoc, mul_neg, qk_sq, neg_neg, mul_one] at hm
    simpa only [← sub_eq_add_neg] using hm
  have h4ne : (4 : ℝ) ≠ 0 := by norm_num
  have hcomb : ∀ s₁ s₂ s₃ : ℝ,
      s₁ • (a 0 + a 1 - a 2 - a 3) + s₂ • (a 0 - a 1 + a 2 - a 3) +
        s₃ • (a 0 - a 1 - a 2 + a 3) =
      s₁ • (b 0 + b 1 - b 2 - b 3) + s₂ • (b 0 - b 1 + b 2 - b 3) +
        s₃ • (b 0 - b 1 - b 2 + b 3) := fun s₁ s₂ s₃ ↦ by rw [h1', h2', h3']
  funext c; fin_cases c
  · exact smul_right_injective ℍ h4ne (by
      have hc := hcomb 1 1 1
      calc (4 : ℝ) • a 0 = (a 0 + a 1 + a 2 + a 3) + ((1 : ℝ) • (a 0 + a 1 - a 2 - a 3) +
            (1 : ℝ) • (a 0 - a 1 + a 2 - a 3) + (1 : ℝ) • (a 0 - a 1 - a 2 + a 3)) := by module
        _ = (b 0 + b 1 + b 2 + b 3) + ((1 : ℝ) • (b 0 + b 1 - b 2 - b 3) +
            (1 : ℝ) • (b 0 - b 1 + b 2 - b 3) +
            (1 : ℝ) • (b 0 - b 1 - b 2 + b 3)) := by rw [h0, hc]
        _ = (4 : ℝ) • b 0 := by module)
  · exact smul_right_injective ℍ h4ne (by
      have hc := hcomb 1 (-1) (-1)
      calc (4 : ℝ) • a 1 = (a 0 + a 1 + a 2 + a 3) + ((1 : ℝ) • (a 0 + a 1 - a 2 - a 3) +
            (-1 : ℝ) • (a 0 - a 1 + a 2 - a 3) +
            (-1 : ℝ) • (a 0 - a 1 - a 2 + a 3)) := by module
        _ = (b 0 + b 1 + b 2 + b 3) + ((1 : ℝ) • (b 0 + b 1 - b 2 - b 3) +
            (-1 : ℝ) • (b 0 - b 1 + b 2 - b 3) +
            (-1 : ℝ) • (b 0 - b 1 - b 2 + b 3)) := by rw [h0, hc]
        _ = (4 : ℝ) • b 1 := by module)
  · exact smul_right_injective ℍ h4ne (by
      have hc := hcomb (-1) 1 (-1)
      calc (4 : ℝ) • a 2 = (a 0 + a 1 + a 2 + a 3) + ((-1 : ℝ) • (a 0 + a 1 - a 2 - a 3) +
            (1 : ℝ) • (a 0 - a 1 + a 2 - a 3) +
            (-1 : ℝ) • (a 0 - a 1 - a 2 + a 3)) := by module
        _ = (b 0 + b 1 + b 2 + b 3) + ((-1 : ℝ) • (b 0 + b 1 - b 2 - b 3) +
            (1 : ℝ) • (b 0 - b 1 + b 2 - b 3) +
            (-1 : ℝ) • (b 0 - b 1 - b 2 + b 3)) := by rw [h0, hc]
        _ = (4 : ℝ) • b 2 := by module)
  · exact smul_right_injective ℍ h4ne (by
      have hc := hcomb (-1) (-1) 1
      calc (4 : ℝ) • a 3 = (a 0 + a 1 + a 2 + a 3) + ((-1 : ℝ) • (a 0 + a 1 - a 2 - a 3) +
            (-1 : ℝ) • (a 0 - a 1 + a 2 - a 3) +
            (1 : ℝ) • (a 0 - a 1 - a 2 + a 3)) := by module
        _ = (b 0 + b 1 + b 2 + b 3) + ((-1 : ℝ) • (b 0 + b 1 - b 2 - b 3) +
            (-1 : ℝ) • (b 0 - b 1 + b 2 - b 3) +
            (1 : ℝ) • (b 0 - b 1 - b 2 + b 3)) := by rw [h0, hc]
        _ = (4 : ℝ) • b 3 := by module)

private lemma quatAugMat_single_sum {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (r k : Fin 4) (i : Fin p) (j : Fin n) (s : Fin 4) :
    (∑ j' : Fin n, quatAugMatOfWidely A₁ A₂ A₃ A₄ (r, i) (k, j') *
      canonInvol k ((Pi.single j (canonUnit s) : Fin n → ℍ) j')) =
    quatAugMatOfWidely A₁ A₂ A₃ A₄ (r, i) (k, j) * canonInvol k (canonUnit s) := by
  classical
  have hcz : canonInvol k 0 = 0 := canonInvol_apply_zero k
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have hb0 : (Pi.single j (canonUnit s) : Fin n → ℍ) b = 0 :=
      Pi.single_eq_of_ne (M := fun _ ↦ ℍ) hb (canonUnit s)
    rw [hb0, hcz, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma quatAugMatOfWidely_col_zero_entry {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (r : Fin 4) (i : Fin p) (j : Fin n) :
    quatAugMatOfWidely A₁ A₂ A₃ A₄ (r, i) (0, j) =
      canonInvol r (widelyCoeff A₁ A₂ A₃ A₄ r i j) := by
  classical
  have hmatch : ∀ c : Fin 4,
      quatAugMatOfWidely A₁ A₂ A₃ A₄ (r, i) (c, j) =
      canonInvol r (widelyCoeff A₁ A₂ A₃ A₄ (match r, c with
        | 0, c => c | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
        | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
        | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0) i j) := by
    intro c
    refine congrFun (canonInvol_basis_recovery
      (fun k ↦ quatAugMatOfWidely A₁ A₂ A₃ A₄ (r, i) (k, j))
      (fun k ↦ canonInvol r (widelyCoeff A₁ A₂ A₃ A₄ (match r, k with
        | 0, k => k | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
        | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
        | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0) i j)) fun s ↦ ?_) c
    have hmul := congrFun (quatAugMatOfWidely_mulVec_augQuat A₁ A₂ A₃ A₄
      (WithLp.toLp 2 (Pi.single j (canonUnit s) : Fin n → ℍ))) (r, i)
    have hmul' :
        (∑ k : Fin 4, ∑ j' : Fin n,
          quatAugMatOfWidely A₁ A₂ A₃ A₄ (r, i) (k, j') *
            canonInvol k ((Pi.single j (canonUnit s) : Fin n → ℍ) j')) =
        canonInvol r (∑ j' : Fin n,
          (A₁ i j' * (Pi.single j (canonUnit s) : Fin n → ℍ) j' +
            A₂ i j' * quatInvolI ((Pi.single j (canonUnit s) : Fin n → ℍ) j') +
            A₃ i j' * quatInvolJ ((Pi.single j (canonUnit s) : Fin n → ℍ) j') +
            A₄ i j' * quatInvolK ((Pi.single j (canonUnit s) : Fin n → ℍ) j'))) := by
      simpa only [Matrix.mulVec, dotProduct, augQuat_apply, Fintype.sum_prod_type,
        widelyAffineMap_apply] using hmul
    simp_rw [quatAugMat_single_sum] at hmul'
    rw [hmul']
    have hi0 : quatInvolI 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
    have hj0 : quatInvolJ 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
    have hk0 : quatInvolK 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
      have h12 : quatInvolI (quatInvolJ (canonUnit s)) = quatInvolK (canonUnit s) := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
      have h13 : quatInvolI (quatInvolK (canonUnit s)) = quatInvolJ (canonUnit s) := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
      have h21 : quatInvolJ (quatInvolI (canonUnit s)) = quatInvolK (canonUnit s) := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
      have h23 : quatInvolJ (quatInvolK (canonUnit s)) = quatInvolI (canonUnit s) := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
      have h31 : quatInvolK (quatInvolI (canonUnit s)) = quatInvolJ (canonUnit s) := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
      have h32 : quatInvolK (quatInvolJ (canonUnit s)) = quatInvolI (canonUnit s) := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
      rw [Fin.sum_univ_four]
      have hfin : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hfin with rfl | rfl | rfl | rfl
      · simp only [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three, widelyCoeff]
      · simp only [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
          quatInvolI_add, quatInvolI_mul, quatInvolI_invol, h12, h13, widelyCoeff]
        abel
      · simp only [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
          quatInvolJ_add, quatInvolJ_mul, quatInvolJ_invol, h21, h23, widelyCoeff]
        abel
      · simp only [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
          quatInvolK_add, quatInvolK_mul, quatInvolK_invol, h31, h32, widelyCoeff]
        abel
    · intro b _ hb
      have hb0 : (Pi.single j (canonUnit s) : Fin n → ℍ) b = 0 :=
        Pi.single_eq_of_ne (M := fun _ ↦ ℍ) hb (canonUnit s)
      rw [hb0, hi0, hj0, hk0]
      simp
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h0 := hmatch 0
  fin_cases r <;> exact h0

private lemma realAugLinOfWidely_adjoint_apply {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (z : RVec p) :
    (realAugLinOfWidely A₁ A₂ A₃ A₄).adjoint z =
      WithLp.toLp 2 ((realAugMatOfWidely A₁ A₂ A₃ A₄)ᵀ *ᵥ z.ofLp) := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  simp only [realAugLinOfWidely_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply]; ring

private lemma gradient_widelyLsObj_realAug {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) (q : QVec n) :
    gradient (fun x : RVec n ↦ widelyLsObj A₁ A₂ A₃ A₄ b ((augRealEquiv n).symm x))
        (augRealEquiv n q) =
      WithLp.toLp 2
        ((realAugMatOfWidely A₁ A₂ A₃ A₄)ᵀ *ᵥ
          (augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b))).ofLp) := by
  have hfun : (fun x : RVec n ↦ widelyLsObj A₁ A₂ A₃ A₄ b ((augRealEquiv n).symm x)) =
      fun x ↦ (1 / 2 : ℝ) *
        ‖realAugLinOfWidely A₁ A₂ A₃ A₄ x - augRealEquiv p (WithLp.toLp 2 b)‖ ^ 2 :=
    funext fun x ↦ by rw [widelyLsObj_eq_realAug, LinearIsometryEquiv.apply_symm_apply]
  rw [hfun]
  let L := realAugLinOfWidely A₁ A₂ A₃ A₄
  let bR := augRealEquiv p (WithLp.toLp 2 b)
  let x := augRealEquiv n q
  have hgrad : HasGradientAt (fun y : RVec n ↦ (1 / 2 : ℝ) * ‖L y - bR‖ ^ 2)
      (L.adjoint (L x - bR)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_half_norm_sq_clm_sub L bR x using 1
    ext y
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
      smul_eq_mul, ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [hgrad.gradient]
  have hres : L x - bR = augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b)) := by
    dsimp only [L, bR, x]; rw [realAugLinOfWidely_augRealEquiv, ← map_sub]; rfl
  rw [hres, realAugLinOfWidely_adjoint_apply]

private lemma quarter_augJ_mulVec_realAugMat_transpose {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (r : QVec p) :
    ((1 / 4 : ℝ) : ℍ) •
        (augJ n *ᵥ fun idx ↦
          (((realAugMatOfWidely A₁ A₂ A₃ A₄)ᵀ *ᵥ (augRealEquiv p r).ofLp) idx : ℍ)) =
      ((1 / 4 : ℝ) : ℍ) • ((quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ *ᵥ augQuat p r) := by
  have h4coe : (4 : ℍ) = ((4 : ℝ) : ℍ) := rfl
  have hmat :
      augJ n * ((augJ n)ᴴ * (quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ * augJ p) * (augJ p)ᴴ =
        ((16 : ℝ) : ℍ) • (quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [augJ_mul_augJ_conjTranspose p, h4coe, quat_mat_smul_right (4 : ℝ),
      quat_mat_smul_right (4 : ℝ), quat_mat_smul_right (4 : ℝ), Matrix.mul_one,
      ← Matrix.mul_assoc (augJ n) (augJ n)ᴴ, augJ_mul_augJ_conjTranspose n, h4coe,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Quaternion.coe_mul]
    norm_num
  rw [realAugMat_mulVec_coe, realAugMat_transpose_map_coe, augReal_eq_augJ_conjTranspose_mul r,
    smul_mulVec, quat_mulVec_smul_right, quat_mulVec_smul_right, quat_mulVec_smul_right,
    smul_smul, smul_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat,
    Matrix.smul_mulVec, smul_smul]
  congr 1
  rw [← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Quaternion.coe_mul]
  norm_num

private lemma quatAugMat_conjTranspose_mulVec_zero_row {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (r : QVec p) (i : Fin n) :
    ((quatAugMatOfWidely A₁ A₂ A₃ A₄)ᴴ *ᵥ augQuat p r) (0, i) =
      (A₁ᴴ *ᵥ r.ofLp) i + quatInvolI ((A₂ᴴ *ᵥ r.ofLp) i) +
        quatInvolJ ((A₃ᴴ *ᵥ r.ofLp) i) + quatInvolK ((A₄ᴴ *ᵥ r.ofLp) i) := by
  have hi0 : quatInvolI 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hj0 : quatInvolJ 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hk0 : quatInvolK 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, augQuat_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [quatAugMatOfWidely_col_zero_entry, widelyCoeff, canonInvol_zero, canonInvol_one,
    canonInvol_two, canonInvol_three]
  rw [finset_sum_hom quatInvolI hi0 quatInvolI_add,
    finset_sum_hom quatInvolJ hj0 quatInvolJ_add,
    finset_sum_hom quatInvolK hk0 quatInvolK_add]
  simp only [quatInvolI_mul, quatInvolJ_mul, quatInvolK_mul, quatInvolI_star, quatInvolJ_star,
    quatInvolK_star]

/-- **Repaired Appendix A gradient (`\label{app:WLgradient}`)**: for
`f(q) = (1 / 2) * ‖A₁ q + A₂ q^i + A₃ q^j + A₄ q^k - b‖₂²` and residual
`r = A₁ q + A₂ q^i + A₃ q^j + A₄ q^k - b`, the conjugated quaternion gradient is
`∇_{q*} f(q) = (1 / 4) * (A₁ᴴ r + (A₂ᴴ r)^i + (A₃ᴴ r)^j + (A₄ᴴ r)^k)`. -/
theorem quatConjGrad_half_norm_sq_widelyAffine {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) (q : QVec n) :
    let r : QVec p := WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b)
    quatConjGrad (widelyLsObj A₁ A₂ A₃ A₄ b) q =
      ((1 / 4 : ℝ) : ℍ) •
        WithLp.toLp 2 (fun i : Fin n ↦
          (A₁ᴴ *ᵥ r.ofLp) i + quatInvolI ((A₂ᴴ *ᵥ r.ofLp) i) +
            quatInvolJ ((A₃ᴴ *ᵥ r.ofLp) i) + quatInvolK ((A₄ᴴ *ᵥ r.ofLp) i)) := by
  intro r
  ext i : 1
  rw [quatConjGrad_eq_quarter_augJ_mulVec_zero]
  dsimp only [WithLp.ofLp_toLp]
  rw [gradient_widelyLsObj_realAug]
  have hrew :
      (fun idx : Fin 4 × Fin n ↦
        ((WithLp.toLp 2 ((realAugMatOfWidely A₁ A₂ A₃ A₄)ᵀ *ᵥ
          (augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q - b))).ofLp) idx : ℍ))) =
      fun idx : Fin 4 × Fin n ↦
        (((realAugMatOfWidely A₁ A₂ A₃ A₄)ᵀ *ᵥ (augRealEquiv p r).ofLp) idx : ℍ) := rfl
  rw [hrew, quarter_augJ_mulVec_realAugMat_transpose]
  simp only [Pi.smul_apply, quatAugMat_conjTranspose_mulVec_zero_row]; rfl

/-- Specialization of `quatConjGrad_half_norm_sq_widelyAffine` to `(1 / 2) * ‖q - v‖₂²`. -/
theorem quatConjGrad_half_norm_sq_sub {n : ℕ} (v q : QVec n) :
    quatConjGrad (fun u : QVec n ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) q =
      ((1 / 4 : ℝ) : ℍ) • (q - v) := by
  have hi0 : quatInvolI 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hj0 : quatInvolJ 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hk0 : quatInvolK 0 = 0 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have heq : (fun u : QVec n ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) =
      widelyLsObj (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 v.ofLp := by
    funext u; rw [widelyLsObj_def]
    have hvec : u - v = WithLp.toLp 2 (widelyAffineMap (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 u -
        v.ofLp) := by
      ext i : 1
      simp [widelyAffineMap_apply, Matrix.one_apply]
    rw [hvec]
  rw [heq, quatConjGrad_half_norm_sq_widelyAffine]
  ext i : 1
  simp only [Matrix.conjTranspose_one, Matrix.one_mulVec, Matrix.conjTranspose_zero,
    Matrix.zero_mulVec, Pi.zero_apply, hi0, hj0, hk0, add_zero]
  simp [widelyAffineMap_apply, Matrix.one_apply]

/-- Additivity of `quatConjGrad` for real-differentiable functions on `QVec n`. -/
theorem quatConjGrad_add {n : ℕ} {f g : QVec n → ℝ} {q : QVec n}
    (hf : DifferentiableAt ℝ (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) (augRealEquiv n q))
    (hg : DifferentiableAt ℝ (fun x : RVec n ↦ g ((augRealEquiv n).symm x)) (augRealEquiv n q)) :
    quatConjGrad (fun u ↦ f u + g u) q = quatConjGrad f q + quatConjGrad g q := by
  ext i : 1
  have hgrad :
      gradient (fun x : RVec n ↦ f ((augRealEquiv n).symm x) + g ((augRealEquiv n).symm x))
        (augRealEquiv n q) =
      gradient (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) (augRealEquiv n q) +
        gradient (fun x : RVec n ↦ g ((augRealEquiv n).symm x)) (augRealEquiv n q) := by
    rw [gradient, gradient, gradient, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, map_add]
  rw [quatConjGrad_eq_quarter_augJ_mulVec_zero, quatConjGrad_eq_quarter_augJ_mulVec_zero,
    quatConjGrad_eq_quarter_augJ_mulVec_zero]
  simp only [PiLp.add_apply, hgrad, Quaternion.coe_add, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; noncomm_ring

/-- Real scalar homogeneity of `quatConjGrad`. -/
theorem quatConjGrad_smul {n : ℕ} (c : ℝ) (f : QVec n → ℝ) (q : QVec n) :
    quatConjGrad (fun u ↦ c * f u) q = (c : ℍ) • quatConjGrad f q := by
  ext i : 1
  have hgrad :
      gradient (fun x : RVec n ↦ c * f ((augRealEquiv n).symm x)) (augRealEquiv n q) =
        c • gradient (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) (augRealEquiv n q) := by
    by_cases hf : DifferentiableAt ℝ (fun x : RVec n ↦ f ((augRealEquiv n).symm x))
        (augRealEquiv n q)
    · rw [gradient, gradient, (hf.hasFDerivAt.const_mul c).fderiv, map_smul]
    · by_cases hc : c = 0
      · subst hc; simp [gradient]
      · have hnot : ¬DifferentiableAt ℝ (fun x : RVec n ↦ c * f ((augRealEquiv n).symm x))
            (augRealEquiv n q) := by
          intro hcf
          have hinv : (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) =
              fun x : RVec n ↦ c⁻¹ * (c * f ((augRealEquiv n).symm x)) :=
            funext fun x ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
          rw [hinv] at hf
          exact hf (hcf.const_mul c⁻¹)
        rw [gradient_eq_zero_of_not_differentiableAt hnot,
          gradient_eq_zero_of_not_differentiableAt hf, smul_zero]
  rw [quatConjGrad_eq_quarter_augJ_mulVec_zero, quatConjGrad_eq_quarter_augJ_mulVec_zero]
  simp only [PiLp.smul_apply, smul_eq_mul, hgrad, Pi.smul_apply,
    Quaternion.coe_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  calc ((1 / 4 : ℝ) : ℍ) * (augJ n (0, i) idx *
          ((c : ℍ) *
            ((gradient (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) (augRealEquiv n q)).ofLp
              idx : ℍ)))
      = ((1 / 4 : ℝ) : ℍ) * (((c : ℍ) * augJ n (0, i) idx) *
          ((gradient (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) (augRealEquiv n q)).ofLp
            idx : ℍ)) := by
        rw [← mul_assoc (augJ n (0, i) idx), ← Quaternion.coe_commutes c (augJ n (0, i) idx)]
    _ = ((1 / 4 : ℝ) : ℍ) * (c : ℍ) * (augJ n (0, i) idx *
          ((gradient (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) (augRealEquiv n q)).ofLp
            idx : ℍ)) := by
        simp only [mul_assoc]
    _ = (c : ℍ) * (((1 / 4 : ℝ) : ℍ) * (augJ n (0, i) idx *
          ((gradient (fun x : RVec n ↦ f ((augRealEquiv n).symm x)) (augRealEquiv n q)).ofLp
            idx : ℍ))) := by
        rw [← Quaternion.coe_commutes c (1 / 4 : ℝ), mul_assoc]

/-! ### Section VI-A: Constrained Widely Linear Least Squares -/

/-- Objective `(1 / 2) * ‖y - P₁ q - P₂ q^i - P₃ q^j - P₄ q^k‖₂²` of constrained widely linear
least squares (`prob:constrainedWLLS`, eq. (88)). -/
noncomputable def wllsObj {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (q : QVec n) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - y)‖ ^ 2

/-- Definitional unfolding of `wllsObj`. -/
theorem wllsObj_def {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (q : QVec n) :
    wllsObj P₁ P₂ P₃ P₄ y q =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - y)‖ ^ 2 := by
  unfold wllsObj; rfl

/-- Q-ADMM `q`-subproblem objective
`h(q) = ‖P₁ q + P₂ q^i + P₃ q^j + P₄ q^k - y‖₂² + ρ * ‖q - v‖₂²` (`eq:subproblemQWLLS`,
Section VI-A). -/
noncomputable def wllsSubproblemObj {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (q : QVec n) : ℝ :=
  ‖WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - y)‖ ^ 2 + ρ * ‖q - v‖ ^ 2

/-- Definitional unfolding of `wllsSubproblemObj`. -/
theorem wllsSubproblemObj_def {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (q : QVec n) :
    wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ q =
      ‖WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - y)‖ ^ 2 + ρ * ‖q - v‖ ^ 2 := by
  unfold wllsSubproblemObj; rfl

/-- Real-augmented representation of `wllsSubproblemObj` (`eq:subproblemQWLLS` in `ℝ^{4n}`,
Section VI-A). -/
theorem wllsSubproblemObj_eq_realAug {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (q : QVec n) :
    wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ q =
      ‖WithLp.toLp 2 (realAugMatOfWidely P₁ P₂ P₃ P₄ *ᵥ (augRealEquiv n q).ofLp) -
          augRealEquiv m (WithLp.toLp 2 y)‖ ^ 2 +
        ρ * ‖augRealEquiv n q - augRealEquiv n v‖ ^ 2 := by
  rw [wllsSubproblemObj_def, (conservation_norm_sq _).1, (conservation_norm_sq (q - v)).1]
  have h1 :
      augRealEquiv m (WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - y)) =
        WithLp.toLp 2 (realAugMatOfWidely P₁ P₂ P₃ P₄ *ᵥ (augRealEquiv n q).ofLp) -
          augRealEquiv m (WithLp.toLp 2 y) := by
    have hsub :
        augRealEquiv m (WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - y)) =
          augRealEquiv m (WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q)) -
            augRealEquiv m (WithLp.toLp 2 y) := by rw [← map_sub]; rfl
    rw [hsub, ← realAugLinOfWidely_augRealEquiv]
    ext idx : 1; simp [realAugLinOfWidely_apply]
  rw [h1, map_sub]

/-- Q-ADMM `q`-update (`eq:subproblemQWLLS`, Section VI-A) expressed as `ADMM.IsAdmmXMin` in
augmented
real space `RVec n` for splitting constraint `q_R - p_R = 0`. -/
theorem wlls_admm_xMin_iff {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (p u : QVec n) (ρ : ℝ) (qStar : QVec n) :
    IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y (p - u) ρ) Set.univ qStar ↔
      ADMM.IsAdmmXMin (fun x : RVec n ↦ wllsObj P₁ P₂ P₃ P₄ y ((augRealEquiv n).symm x))
        (ContinuousLinearMap.id ℝ (RVec n)) (-ContinuousLinearMap.id ℝ (RVec n))
        (0 : RVec n) ρ (augRealEquiv n p) (ρ • augRealEquiv n u) (augRealEquiv n qStar) := by
  have hobj : ∀ q : QVec n,
      (1 / 2 : ℝ) * wllsSubproblemObj P₁ P₂ P₃ P₄ y (p - u) ρ q =
        wllsObj P₁ P₂ P₃ P₄ y q +
          ⟪ρ • augRealEquiv n u, augRealEquiv n q⟫ +
          (ρ / 2) * ‖augRealEquiv n q - augRealEquiv n p‖ ^ 2 +
          ((ρ / 2) * ‖augRealEquiv n (p - u)‖ ^ 2 - (ρ / 2) * ‖augRealEquiv n p‖ ^ 2) := by
    intro q
    rw [wllsSubproblemObj_def, wllsObj_def, (conservation_norm_sq (q - (p - u))).1,
      map_sub, map_sub, norm_sub_sq_real (augRealEquiv n q) (augRealEquiv n p),
      norm_sub_sq_real (augRealEquiv n q) (augRealEquiv n p - augRealEquiv n u),
      real_inner_smul_left, inner_sub_right, real_inner_comm (augRealEquiv n u) (augRealEquiv n q)]
    ring
  rw [isMinOn_univ_iff, ADMM.isAdmmXMin_iff]
  constructor
  · intro hmin z
    let q := (augRealEquiv n).symm z
    have hq : augRealEquiv n q = z := LinearIsometryEquiv.apply_symm_apply _ z
    have hle := hmin q; have h1 := hobj qStar; have h2 := hobj q
    simp only [ContinuousLinearMap.coe_id', neg_apply, id_eq, sub_zero,
      ← sub_eq_add_neg, LinearIsometryEquiv.symm_apply_apply, hq] at h1 h2 ⊢
    linarith
  · intro hadmm q
    have hle := hadmm (augRealEquiv n q); have h1 := hobj qStar; have h2 := hobj q
    simp only [ContinuousLinearMap.coe_id', neg_apply, id_eq, sub_zero,
      ← sub_eq_add_neg, LinearIsometryEquiv.symm_apply_apply] at hle
    linarith

/-- Q-ADMM `p`-update (Section VI-A) as nearest-point projection onto the augmented convex set
`C_R = augRealEquiv n '' C` via `ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj`. -/
theorem wlls_admm_zMin_charIndicator_iff_proj {n : ℕ} {C : Set (QVec n)}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {ρ : ℝ} (hρ : 0 < ρ) (qNext u pNext : QVec n) :
    let CR : Set (RVec n) := augRealEquiv n '' C
    ADMM.IsAdmmZMin (VariationalAnalysis.charIndicator CR)
        (ContinuousLinearMap.id ℝ (RVec n)) (-ContinuousLinearMap.id ℝ (RVec n))
        (0 : RVec n) ρ (augRealEquiv n qNext) (ρ • augRealEquiv n u) (augRealEquiv n pNext) ↔
      augRealEquiv n pNext = Metric.nearestPointProj CR (augRealEquiv n (qNext + u)) := by
  intro CR
  have hCR_conv : Convex ℝ CR := hC_conv.linear_image (augRealEquiv n).toLinearMap
  have hCR_closed : IsClosed CR := (augRealEquiv n).toHomeomorph.isClosed_image.mpr hC_closed
  have hCR_ne : CR.Nonempty := hC_ne.image _
  rw [ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj hCR_ne hCR_closed hCR_conv hρ
    (ContinuousLinearMap.id ℝ (RVec n)) (augRealEquiv n qNext) (ρ • augRealEquiv n u)
    (augRealEquiv n pNext)]
  refine iff_of_eq (congrArg (fun z ↦ augRealEquiv n pNext = Metric.nearestPointProj CR z) ?_)
  rw [ContinuousLinearMap.coe_id', id_eq, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, map_add]

/-- Scaled Q-ADMM dual update (`ADMM.admmDualUpdate`, Section VI-A). -/
theorem wlls_admm_dualUpdate_def {n : ℕ} (ρ : ℝ) (qNext pNext u : QVec n) :
    ADMM.admmDualUpdate (ContinuousLinearMap.id ℝ (RVec n)) (-ContinuousLinearMap.id ℝ (RVec n))
        (0 : RVec n) ρ (augRealEquiv n qNext) (augRealEquiv n pNext) (ρ • augRealEquiv n u) =
      ρ • augRealEquiv n (u + qNext - pNext) := by
  simp only [ADMM.admmDualUpdate_def, ContinuousLinearMap.coe_id', neg_apply,
    id_eq, sub_zero, ← sub_eq_add_neg, map_add, map_sub, smul_add, smul_sub]
  abel

private lemma wllsSubproblemObj_realAug_expand {m n : ℕ}
    (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ) (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ)
    (qStar : QVec n) (d : RVec n) :
    let PR := realAugMatOfWidely P₁ P₂ P₃ P₄
    let xStar := augRealEquiv n qStar
    let yR := augRealEquiv m (WithLp.toLp 2 y)
    let vR := augRealEquiv n v
    let g : RVec n :=
      WithLp.toLp 2 (PRᵀ *ᵥ (PR *ᵥ xStar.ofLp - yR.ofLp) + ρ • (xStar.ofLp - vR.ofLp))
    wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ ((augRealEquiv n).symm (xStar + d)) -
      wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ qStar =
    2 * ⟪g, d⟫ + (‖WithLp.toLp 2 (PR *ᵥ d.ofLp)‖ ^ 2 + ρ * ‖d‖ ^ 2) := by
  intro PR xStar yR vR g
  rw [wllsSubproblemObj_eq_realAug, wllsSubproblemObj_eq_realAug,
    LinearIsometryEquiv.apply_symm_apply]
  have h1 :
      WithLp.toLp 2 (PR *ᵥ (xStar + d).ofLp) - yR =
        (WithLp.toLp 2 (PR *ᵥ xStar.ofLp) - yR) + WithLp.toLp 2 (PR *ᵥ d.ofLp) := by
    ext idx : 1; simp [Matrix.mulVec_add]; ring
  have h2 : (xStar + d) - vR = (xStar - vR) + d := by abel
  rw [h1, h2, norm_add_sq_real, norm_add_sq_real]
  have hinner :
      ⟪WithLp.toLp 2 (PR *ᵥ xStar.ofLp) - yR, WithLp.toLp 2 (PR *ᵥ d.ofLp)⟫ +
        ρ * ⟪xStar - vR, d⟫ = ⟪g, d⟫ := by
    simp only [g, PiLp.inner_apply, PiLp.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum]
    have hcomp :
        (∑ idx : Fin 4 × Fin n,
          (d.ofLp idx * ((PRᵀ *ᵥ (PR *ᵥ xStar.ofLp - yR.ofLp)) idx +
            ρ * (xStar.ofLp idx - vR.ofLp idx)))) =
        (∑ i : Fin 4 × Fin m,
          (PR *ᵥ d.ofLp) i * ((PR *ᵥ xStar.ofLp) i - yR.ofLp i)) +
          ∑ idx : Fin 4 × Fin n, ρ * (d.ofLp idx * (xStar.ofLp idx - vR.ofLp idx)) := by
      simp only [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun idx _ ↦ by ring)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
        Pi.sub_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_sub]; ring
    exact hcomp.symm
  linarith

private lemma wlls_grad_eq_zero_iff {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (qStar : QVec n) :
    let PR := realAugMatOfWidely P₁ P₂ P₃ P₄
    let xStar := augRealEquiv n qStar
    let yR := augRealEquiv m (WithLp.toLp 2 y)
    let vR := augRealEquiv n v
    (WithLp.toLp 2 (PRᵀ *ᵥ (PR *ᵥ xStar.ofLp - yR.ofLp) + ρ • (xStar.ofLp - vR.ofLp)) : RVec n) =
      0 ↔
    (PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)) *ᵥ xStar.ofLp =
      PRᵀ *ᵥ yR.ofLp + ρ • vR.ofLp := by
  intro PR xStar yR vR
  have hrew :
      PRᵀ *ᵥ (PR *ᵥ xStar.ofLp - yR.ofLp) + ρ • (xStar.ofLp - vR.ofLp) =
        (PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)) *ᵥ xStar.ofLp -
          (PRᵀ *ᵥ yR.ofLp + ρ • vR.ofLp) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, smul_sub, Matrix.add_mulVec, smul_mulVec,
      Matrix.one_mulVec]; abel
  constructor
  · intro hg0
    have h0 := congrArg WithLp.ofLp hg0
    rw [WithLp.ofLp_toLp, WithLp.ofLp_zero, hrew, sub_eq_zero] at h0; exact h0
  · intro heq; ext idx : 1
    have h0 := congrFun hrew idx; rw [heq, sub_self] at h0; exact h0

/-- **Real-augmented normal equations (Section VI-A)**: for `ρ > 0`, `qStar` globally minimizes
`wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ` iff `(P_Rᵀ * P_R + ρ • 1) qStar_R = P_Rᵀ y_R + ρ • v_R`. -/
theorem wlls_realAug_optimality_iff {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) {ρ : ℝ} (hρ : 0 < ρ) (qStar : QVec n) :
    let PR := realAugMatOfWidely P₁ P₂ P₃ P₄
    IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ) Set.univ qStar ↔
      (PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)) *ᵥ
        (augRealEquiv n qStar).ofLp =
          PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp + ρ • (augRealEquiv n v).ofLp := by
  intro PR
  let xStar := augRealEquiv n qStar
  let g : RVec n := WithLp.toLp 2
    (PRᵀ *ᵥ (PR *ᵥ xStar.ofLp - (augRealEquiv m (WithLp.toLp 2 y)).ofLp) +
      ρ • (xStar.ofLp - (augRealEquiv n v).ofLp))
  have hiff := wlls_grad_eq_zero_iff P₁ P₂ P₃ P₄ y v ρ qStar
  dsimp only at hiff
  rw [isMinOn_univ_iff, ← hiff]
  constructor
  · intro hmin; by_contra hgne
    have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hgne
    let c : ℝ := ‖WithLp.toLp 2 (PR *ᵥ g.ofLp)‖ ^ 2 + ρ * ‖g‖ ^ 2
    have hc : 0 < c := by positivity
    let t : ℝ := -(‖g‖ ^ 2 / c)
    have hle := hmin ((augRealEquiv n).symm (xStar + t • g))
    have hex := wllsSubproblemObj_realAug_expand P₁ P₂ P₃ P₄ y v ρ qStar (t • g)
    dsimp only at hex
    have hquad : ‖WithLp.toLp 2 (PR *ᵥ (t • g).ofLp)‖ ^ 2 + ρ * ‖t • g‖ ^ 2 = t ^ 2 * c := by
      have hpr : WithLp.toLp 2 (PR *ᵥ (t • g).ofLp) = t • WithLp.toLp 2 (PR *ᵥ g.ofLp) := by
        ext idx : 1; simp [Matrix.mulVec_smul]
      rw [hpr, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      dsimp only [c]; ring
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hquad] at hex
    have htc : t * c = -‖g‖ ^ 2 := by dsimp only [t]; rw [neg_mul, div_mul_cancel₀ _ hc.ne']
    have hneg : 2 * (t * ‖g‖ ^ 2) + t ^ 2 * c < 0 := by
      calc 2 * (t * ‖g‖ ^ 2) + t ^ 2 * c = t * (2 * ‖g‖ ^ 2 + t * c) := by ring
        _ = -(‖g‖ ^ 2 / c) * ‖g‖ ^ 2 := by rw [htc]; dsimp only [t]; ring
        _ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (sq_pos_of_pos hgnorm) hc))
          (sq_pos_of_pos hgnorm)
    linarith
  · intro hg0 q
    let d := augRealEquiv n q - xStar
    have hq : (augRealEquiv n).symm (xStar + d) = q := by
      dsimp only [d, xStar]; rw [add_sub_cancel, LinearIsometryEquiv.symm_apply_apply]
    have hex := wllsSubproblemObj_realAug_expand P₁ P₂ P₃ P₄ y v ρ qStar d
    dsimp only at hex
    rw [hq, hg0, inner_zero_left, mul_zero, zero_add] at hex
    have hnonneg : 0 ≤ ‖WithLp.toLp 2 (PR *ᵥ d.ofLp)‖ ^ 2 + ρ * ‖d‖ ^ 2 := by positivity
    linarith

/-- Uniqueness of the global minimizer of `wllsSubproblemObj` for `ρ > 0`. -/
theorem wlls_realAug_unique_min_of_normalEq {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) {ρ : ℝ} (hρ : 0 < ρ) {qStar q : QVec n}
    (hmin : IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ) Set.univ qStar)
    (hq : wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ q ≤ wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ qStar) :
    q = qStar := by
  by_contra hne
  have hg0 := (wlls_grad_eq_zero_iff P₁ P₂ P₃ P₄ y v ρ qStar).mpr
    ((wlls_realAug_optimality_iff P₁ P₂ P₃ P₄ y v hρ qStar).mp hmin)
  let d := augRealEquiv n q - augRealEquiv n qStar
  have hd : d ≠ 0 := sub_ne_zero.mpr ((augRealEquiv n).injective.ne hne)
  have hq_eq : (augRealEquiv n).symm (augRealEquiv n qStar + d) = q := by
    dsimp only [d]; rw [add_sub_cancel, LinearIsometryEquiv.symm_apply_apply]
  have hex := wllsSubproblemObj_realAug_expand P₁ P₂ P₃ P₄ y v ρ qStar d
  dsimp only at hex
  rw [hq_eq, hg0, inner_zero_left, mul_zero, zero_add] at hex
  have hpos : 0 < ‖WithLp.toLp 2 ((realAugMatOfWidely P₁ P₂ P₃ P₄) *ᵥ d.ofLp)‖ ^ 2 +
      ρ * ‖d‖ ^ 2 := by
    have := norm_pos_iff.mpr hd; positivity
  linarith

/-- **Quaternion-augmented normal equations (Section VI-A)**: equivalence between the real-augmented
normal equation `(P_Rᵀ * P_R + ρ • 1) qStar_R = P_Rᵀ y_R + ρ • v_R` and the quaternion-augmented
normal equation `(P_Hᴴ * P_H + ρ • 1) qStar_H = P_Hᴴ y_H + ρ • v_H`. -/
theorem wlls_quatAug_normalEq_iff_realAug {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (qStar : QVec n) :
    let PR := realAugMatOfWidely P₁ P₂ P₃ P₄
    let PH := quatAugMatOfWidely P₁ P₂ P₃ P₄
    (PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)) *ᵥ
      (augRealEquiv n qStar).ofLp =
        PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp + ρ • (augRealEquiv n v).ofLp ↔
    (PHᴴ * PH + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)) *ᵥ
      augQuat n qStar =
        PHᴴ *ᵥ augQuat m (WithLp.toLp 2 y) + ((ρ : ℝ) : ℍ) • augQuat n v := by
  intro PR PH
  have h4coe : (4 : ℍ) = ((4 : ℝ) : ℍ) := rfl
  have hPR_prod :
      (PRᵀ * PR).map (algebraMap ℝ ℍ) =
        ((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ * (PHᴴ * PH) * augJ n) := by
    have hmap : (PRᵀ * PR).map (algebraMap ℝ ℍ) =
        (PRᵀ).map (algebraMap ℝ ℍ) * PR.map (algebraMap ℝ ℍ) := by
      ext a b : 1; simp only [Matrix.map_apply, Matrix.mul_apply]
      change (algebraMap ℝ ℍ) (∑ k, PRᵀ a k * PR k b) = _
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_mul]
    rw [hmap, realAugMat_transpose_map_coe, realAugMatOfWidely_map_coe, Matrix.smul_mul,
      quat_mat_smul_right (1 / 4 : ℝ), smul_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (augJ m), augJ_mul_augJ_conjTranspose m, h4coe]
    simp only [Matrix.smul_mul, quat_mat_smul_right, Matrix.one_mul, smul_smul]
    have h16 : ((1 / 4 : ℝ) : ℍ) * ((1 / 4 : ℝ) : ℍ) * ((4 : ℝ) : ℍ) = ((1 / 4 : ℝ) : ℍ) := by
      rw [← Quaternion.coe_mul, ← Quaternion.coe_mul]; norm_num
    rw [h16]
  have hcomm_smul : ∀ (w : Fin 4 × Fin n → ℍ),
      ((ρ : ℝ) : ℍ) • (((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ *ᵥ w)) =
        ((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ *ᵥ (((ρ : ℝ) : ℍ) • w)) := by
    intro w
    rw [quat_mulVec_smul_right, smul_smul, smul_smul, ← Quaternion.coe_mul,
      ← Quaternion.coe_mul, mul_comm ρ (1 / 4 : ℝ)]
  have hlhs_coe :
      (fun idx : Fin 4 × Fin n ↦
        (((PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)) *ᵥ
          (augRealEquiv n qStar).ofLp) idx : ℍ)) =
      ((1 / 4 : ℝ) : ℍ) •
        ((augJ n)ᴴ *ᵥ
          ((PHᴴ * PH + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)) *ᵥ
            augQuat n qStar)) := by
    have hmap_add :
        (PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)).map (algebraMap ℝ ℍ) =
        (PRᵀ * PR).map (algebraMap ℝ ℍ) +
          ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ) := by
      ext i j : 1
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      rw [map_add, map_mul]; split_ifs <;> simp
    have hq_coe : (fun j : Fin 4 × Fin n ↦ ((augRealEquiv n qStar).ofLp j : ℍ)) =
        fun j : Fin 4 × Fin n ↦ (augRealEquiv n qStar j : ℍ) := rfl
    rw [realAugMat_mulVec_coe, hmap_add, Matrix.add_mulVec, hPR_prod, smul_mulVec,
      ← Matrix.mulVec_mulVec, hq_coe, ← augQuat_eq_augJ_mul_augReal qStar,
      ← Matrix.mulVec_mulVec, smul_mulVec, Matrix.one_mulVec,
      augReal_eq_augJ_conjTranspose_mul qStar, hcomm_smul,
      ← smul_add, ← Matrix.mulVec_add, Matrix.add_mulVec, smul_mulVec, Matrix.one_mulVec]
  have hrhs_coe :
      (fun idx : Fin 4 × Fin n ↦
        (((PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp +
          ρ • (augRealEquiv n v).ofLp)) idx : ℍ)) =
      ((1 / 4 : ℝ) : ℍ) •
        ((augJ n)ᴴ *ᵥ
          (PHᴴ *ᵥ augQuat m (WithLp.toLp 2 y) + ((ρ : ℝ) : ℍ) • augQuat n v)) := by
    have hmap_rhs :
        (fun idx : Fin 4 × Fin n ↦
          (((PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp +
            ρ • (augRealEquiv n v).ofLp)) idx : ℍ)) =
        (fun idx : Fin 4 × Fin n ↦
          ((PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp) idx : ℍ)) +
        ((ρ : ℝ) : ℍ) • fun j ↦ (augRealEquiv n v j : ℍ) := by
      ext idx : 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (algebraMap ℝ ℍ)
        ((PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp) idx + ρ * augRealEquiv n v idx) = _
      rw [map_add, map_mul]; rfl
    have hy_coe :
        (fun j : Fin 4 × Fin m ↦ ((augRealEquiv m (WithLp.toLp 2 y)).ofLp j : ℍ)) =
          fun j : Fin 4 × Fin m ↦ (augRealEquiv m (WithLp.toLp 2 y) j : ℍ) := rfl
    rw [hmap_rhs, realAugMat_mulVec_coe, realAugMat_transpose_map_coe, smul_mulVec,
      ← Matrix.mulVec_mulVec, hy_coe, ← augQuat_eq_augJ_mul_augReal (WithLp.toLp 2 y),
      ← Matrix.mulVec_mulVec, augReal_eq_augJ_conjTranspose_mul v,
      hcomm_smul, ← smul_add, ← Matrix.mulVec_add]
  constructor
  · intro hreal
    have hcoe_eq :
        (fun idx : Fin 4 × Fin n ↦
          (((PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)) *ᵥ
            (augRealEquiv n qStar).ofLp) idx : ℍ)) =
        fun idx : Fin 4 × Fin n ↦
          (((PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp +
            ρ • (augRealEquiv n v).ofLp)) idx : ℍ) := by rw [hreal]
    rw [hlhs_coe, hrhs_coe] at hcoe_eq
    have hmulJ := congrArg (fun w ↦ augJ n *ᵥ w) hcoe_eq
    rwa [augJ_mulVec_conjTranspose_cancel, augJ_mulVec_conjTranspose_cancel] at hmulJ
  · intro hquat
    have hcoe_eq :
        (fun idx : Fin 4 × Fin n ↦
          (((PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)) *ᵥ
            (augRealEquiv n qStar).ofLp) idx : ℍ)) =
        fun idx : Fin 4 × Fin n ↦
          (((PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp +
            ρ • (augRealEquiv n v).ofLp)) idx : ℍ) := by rw [hlhs_coe, hrhs_coe, hquat]
    ext idx : 1; exact congrArg QuaternionAlgebra.re (congrFun hcoe_eq idx)

/-- Recovering `qStar` from the first `n`-block `(0, i)` of `augQuat n qStar` (Section VI-A). -/
theorem wlls_quatAug_select_first_block {n : ℕ} (qStar : QVec n) :
    WithLp.toLp 2 (fun i : Fin n ↦ augQuat n qStar (0, i)) = qStar := by
  ext i : 1; simp

private lemma quatAugMatOfWidely_strictAffine_entry {m n : ℕ} (P₁ : Matrix (Fin m) (Fin n) ℍ)
    (r c : Fin 4) (i : Fin m) (j : Fin n) :
    quatAugMatOfWidely P₁ 0 0 0 (r, i) (c, j) = if r = c then canonInvol r (P₁ i j) else 0 := by
  refine congrFun (canonInvol_basis_recovery
    (fun k ↦ quatAugMatOfWidely P₁ 0 0 0 (r, i) (k, j))
    (fun k ↦ if r = k then canonInvol r (P₁ i j) else 0) fun s ↦ ?_) c
  classical
  let q : QVec n := WithLp.toLp 2 (Pi.single j (canonUnit s) : Fin n → ℍ)
  have hmul := congrFun (quatAugMatOfWidely_mulVec_augQuat P₁ 0 0 0 q) (r, i)
  simp only [Matrix.mulVec, dotProduct, augQuat_apply, widelyAffineMap_apply] at hmul
  rw [Fintype.sum_prod_type] at hmul
  have hsingle : ∀ k : Fin 4,
      (∑ j' : Fin n, quatAugMatOfWidely P₁ 0 0 0 (r, i) (k, j') * canonInvol k (q.ofLp j')) =
      quatAugMatOfWidely P₁ 0 0 0 (r, i) (k, j) * canonInvol k (canonUnit s) := by
    intro k
    rw [Finset.sum_eq_single j]
    · simp [q]
    · intro b _ hb
      have hqb : q.ofLp b = 0 := Pi.single_eq_of_ne hb _
      have hck : canonInvol k (q.ofLp b) = 0 := by rw [hqb, canonInvol_apply_zero]
      rw [hck, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hr :
      canonInvol r
        (∑ j' : Fin n,
          (P₁ i j' * q.ofLp j' +
            (0 : Matrix (Fin m) (Fin n) ℍ) i j' * quatInvolI (q.ofLp j') +
            (0 : Matrix (Fin m) (Fin n) ℍ) i j' * quatInvolJ (q.ofLp j') +
            (0 : Matrix (Fin m) (Fin n) ℍ) i j' * quatInvolK (q.ofLp j'))) =
      ∑ k : Fin 4,
        (if r = k then canonInvol r (P₁ i j) else 0) * canonInvol k (canonUnit s) := by
    rw [Finset.sum_eq_single j]
    · simp [q, canonInvol_mul]
    · intro b _ hb; simp [q, Pi.single_eq_of_ne hb]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hsingle] at hmul; rwa [hr] at hmul

/-- **Strictly linear specialization (`P₂ = P₃ = P₄ = 0`, Section VI-A)**: the `4n × 4n` quaternion-
augmented normal equation reduces equivalently to the `n × n` quaternion normal equation
`(P₁ᴴ * P₁ + ρ • 1) qStar = P₁ᴴ y + ρ • v`. -/
theorem wlls_linear_normalEq_iff {m n : ℕ} (P₁ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ : ℝ) (qStar : QVec n) :
    let PH := quatAugMatOfWidely P₁ 0 0 0
    (PHᴴ * PH + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)) *ᵥ
      augQuat n qStar =
        PHᴴ *ᵥ augQuat m (WithLp.toLp 2 y) + ((ρ : ℝ) : ℍ) • augQuat n v ↔
    (P₁ᴴ * P₁ + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ qStar.ofLp =
      P₁ᴴ *ᵥ y + ((ρ : ℝ) : ℍ) • v.ofLp := by
  intro PH
  have hblock := quatAugMatOfWidely_strictAffine_entry P₁
  have hrow : ∀ (r : Fin 4) (i : Fin n),
      ((PHᴴ * PH + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)) *ᵥ
        augQuat n qStar) (r, i) =
      canonInvol r (((P₁ᴴ * P₁ + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ
        qStar.ofLp) i) ∧
      (PHᴴ *ᵥ augQuat m (WithLp.toLp 2 y) + ((ρ : ℝ) : ℍ) • augQuat n v) (r, i) =
      canonInvol r ((P₁ᴴ *ᵥ y + ((ρ : ℝ) : ℍ) • v.ofLp) i) := by
    intro r i
    have hcanon_zero : canonInvol r 0 = 0 := canonInvol_apply_zero r
    have hcanon_coe : ∀ s : ℝ, canonInvol r (s : ℍ) = (s : ℍ) := fun s ↦ canonInvol_coe r s
    refine ⟨?_, ?_⟩
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, augQuat_apply]
      rw [canonInvol_add r, finset_sum_hom (canonInvol r) hcanon_zero (canonInvol_add r),
        canonInvol_mul r, hcanon_coe, Fintype.sum_prod_type]
      have hPH_mul : ∀ (c : Fin 4) (j : Fin n),
          (PHᴴ * PH) (r, i) (c, j) =
            ∑ k : Fin 4 × Fin m, star (PH (k.1, k.2) (r, i)) * PH (k.1, k.2) (c, j) :=
        fun c j ↦ by simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hinner_sum : ∀ c : Fin 4,
          (∑ j : Fin n,
            (∑ k : Fin 4 × Fin m, star (PH (k.1, k.2) (r, i)) * PH (k.1, k.2) (c, j)) *
              canonInvol c (qStar j)) =
          if r = c then ∑ j : Fin n, canonInvol r ((P₁ᴴ * P₁) i j * qStar j) else 0 := by
        intro c; dsimp only [PH]; simp only [hblock]; by_cases hrc : r = c
        · subst hrc
          simp only [↓reduceIte, canonInvol_mul r]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
          · simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply,
              finset_sum_hom (canonInvol r) hcanon_zero (canonInvol_add r),
              canonInvol_mul r, canonInvol_star, Finset.sum_mul]
          · intro b _ hb; simp [hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [hrc, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hz : (∑ k : Fin 4 × Fin m,
              star (if k.1 = r then canonInvol k.1 (P₁ k.2 i) else 0) *
                if k.1 = c then canonInvol k.1 (P₁ k.2 j) else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            by_cases hkr : k.1 = r
            · subst hkr; simp [hrc]
            · simp [hkr]
          rw [hz, zero_mul]
      simp_rw [hPH_mul, hinner_sum]; rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        augQuat_apply]
      rw [canonInvol_add r, finset_sum_hom (canonInvol r) hcanon_zero (canonInvol_add r),
        canonInvol_mul r, hcanon_coe, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · dsimp only [PH]
        simp only [hblock, ↓reduceIte, Matrix.conjTranspose_apply, canonInvol_mul r,
          canonInvol_star]
      · intro b _ hb; dsimp only [PH]; simp [Matrix.conjTranspose_apply, hblock, hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  constructor
  · intro hquat; ext i : 1
    have h0 := congrFun hquat (0, i); obtain ⟨hl, hr⟩ := hrow 0 i
    rw [hl, hr, canonInvol_zero, canonInvol_zero] at h0; exact h0
  · intro hlin; ext ⟨r, i⟩ : 1; obtain ⟨hl, hr⟩ := hrow r i; rw [hl, hr, congrFun hlin i]

/-- **Invertibility of the real-augmented normal matrix (Section VI-A)**: for `ρ > 0`,
`P_Rᵀ * P_R + ρ • 1` is a unit in `Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ`. -/
theorem isUnit_wlls_realAug_normalMat {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let PR := realAugMatOfWidely P₁ P₂ P₃ P₄
    IsUnit (PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)) := by
  intro PR
  let M : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ :=
    PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let z : Fin 4 × Fin n → ℝ := x - y
  have hz0 : M *ᵥ z = 0 := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdot0 : z ⬝ᵥ (M *ᵥ z) = 0 := by rw [hz0, dotProduct_zero]
  have hquad :
      z ⬝ᵥ (M *ᵥ z) =
        (∑ i : Fin 4 × Fin m, ((PR *ᵥ z) i) ^ 2) + ρ * (∑ idx : Fin 4 × Fin n, (z idx) ^ 2) := by
    dsimp only [M]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · congr 1
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun idx _ ↦ (sq (z idx)).symm
  have hsum_nn : 0 ≤ ∑ i : Fin 4 × Fin m, ((PR *ᵥ z) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz_sum0 : ∑ idx : Fin 4 × Fin n, (z idx) ^ 2 = 0 := by
    have hz_le : ρ * (∑ idx : Fin 4 × Fin n, (z idx) ^ 2) ≤ 0 := by linarith
    have hz_sum_nn : 0 ≤ ∑ idx : Fin 4 × Fin n, (z idx) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul_nn : 0 ≤ ρ * (∑ idx : Fin 4 × Fin n, (z idx) ^ 2) :=
      mul_nonneg hρ.le hz_sum_nn
    have hprod0 : ρ * (∑ idx : Fin 4 × Fin n, (z idx) ^ 2) = 0 := le_antisymm hz_le hmul_nn
    exact (mul_eq_zero.mp hprod0).resolve_left hρ.ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hz_sum0
  ext idx : 1
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hz_sum0 idx (Finset.mem_univ _)))

/-- **Unique closed-form real-augmented WLLS minimizer (Section VI-A)**: for `ρ > 0`, `qStar`
minimizes
`wllsSubproblemObj` iff `(augRealEquiv n qStar).ofLp = (P_Rᵀ P_R + ρ I)⁻¹ (P_Rᵀ y_R + ρ v_R)`. -/
theorem wlls_realAug_unique_solution_eq_inv {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) {ρ : ℝ} (hρ : 0 < ρ) (qStar : QVec n) :
    let PR := realAugMatOfWidely P₁ P₂ P₃ P₄
    let M := PRᵀ * PR + ρ • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)
    IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ) Set.univ qStar ↔
      (augRealEquiv n qStar).ofLp =
        M⁻¹ *ᵥ (PRᵀ *ᵥ (augRealEquiv m (WithLp.toLp 2 y)).ofLp + ρ • (augRealEquiv n v).ofLp) := by
  intro PR M
  have hopt := wlls_realAug_optimality_iff P₁ P₂ P₃ P₄ y v hρ qStar
  dsimp only at hopt
  rw [hopt]
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_wlls_realAug_normalMat P₁ P₂ P₃ P₄ hρ)
  constructor
  · intro heq
    have hmul := congrArg (fun u ↦ M⁻¹ *ᵥ u) heq
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at hmul
  · intro heq
    rw [heq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

/-- For any quaternion matrix `A : Matrix α β ℍ` and `ρ > 0`, the shifted normal matrix
`Aᴴ * A + ρ • 1` admits a two-sided inverse over `ℍ`. -/
theorem exists_quat_gram_normalMat_inv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℍ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Ainv : Matrix β β ℍ,
      (Aᴴ * A + ((ρ : ℝ) : ℍ) • (1 : Matrix β β ℍ)) * Ainv = 1 ∧
        Ainv * (Aᴴ * A + ((ρ : ℝ) : ℍ) • (1 : Matrix β β ℍ)) = 1 := by
  classical
  let M : Matrix β β ℍ := Aᴴ * A + ((ρ : ℝ) : ℍ) • (1 : Matrix β β ℍ)
  let L : (β → ℍ) →ₗ[ℝ] (β → ℍ) :=
    { toFun := fun x ↦ M *ᵥ x
      map_add' := fun x y ↦ Matrix.mulVec_add M x y
      map_smul' := fun r x ↦ by
        ext i : 1
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change M i j * ((r : ℍ) * x j) = (r : ℍ) * (M i j * x j)
        rw [← mul_assoc, ← Quaternion.coe_commutes r (M i j), mul_assoc] }
  have hnormSq : ∀ w : ℍ, (star w * w).re = ‖w‖ ^ 2 := fun w ↦ by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    ring
  have hinj : Function.Injective L := by
    intro x y hxy
    let z : β → ℍ := x - y
    have hz0 : M *ᵥ z = 0 := by
      dsimp only [z]
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    have hre0 : (∑ j : β, star (z j) * (M *ᵥ z) j).re = 0 := by simp [hz0]
    have hMz : M *ᵥ z = Aᴴ *ᵥ (A *ᵥ z) + ((ρ : ℝ) : ℍ) • z := by
      dsimp only [M]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hreA :
        (∑ j : β, star (z j) * (Aᴴ *ᵥ (A *ᵥ z)) j).re = ∑ i : α, ‖(A *ᵥ z) i‖ ^ 2 := by
      have hsum_eq :
          (∑ j : β, star (z j) * (Aᴴ *ᵥ (A *ᵥ z)) j) =
            ∑ i : α, star ((A *ᵥ z) i) * (A *ᵥ z) i := by
        have h1 :
            (∑ j : β, star (z j) * (Aᴴ *ᵥ (A *ᵥ z)) j) =
              ∑ j : β, ∑ i : α, star (z j) * (star (A i j) * (A *ᵥ z) i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hstar_Az : star ((A *ᵥ z) i) = ∑ j : β, star (z j) * star (A i j) := by
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
        rw [hstar_Az, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
      rw [hsum_eq, finset_sum_hom QuaternionAlgebra.re rfl QuaternionAlgebra.re_add]
      exact Finset.sum_congr rfl fun i _ ↦ hnormSq ((A *ᵥ z) i)
    have hre_rho :
        (∑ j : β, star (z j) * (((ρ : ℝ) : ℍ) • z) j).re = ρ * ∑ j : β, ‖z j‖ ^ 2 := by
      rw [finset_sum_hom QuaternionAlgebra.re rfl QuaternionAlgebra.re_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (star (z j) * ((ρ : ℍ) * z j)).re = ρ * ‖z j‖ ^ 2
      rw [← mul_assoc, ← Quaternion.coe_commutes ρ (star (z j)), mul_assoc]
      have hre_mul : ((ρ : ℍ) * (star (z j) * z j)).re = ρ * (star (z j) * z j).re := by simp
      rw [hre_mul, hnormSq]
    have hsplit :
        (∑ j : β, star (z j) * (M *ᵥ z) j).re =
          (∑ i : α, ‖(A *ᵥ z) i‖ ^ 2) + ρ * ∑ j : β, ‖z j‖ ^ 2 := by
      rw [hMz]
      simp_rw [Pi.add_apply, mul_add]
      rw [Finset.sum_add_distrib, QuaternionAlgebra.re_add, hreA, hre_rho]
    rw [hsplit] at hre0
    have hsumA : 0 ≤ ∑ i : α, ‖(A *ᵥ z) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hz_sum_nn : 0 ≤ ∑ j : β, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul_le : ρ * ∑ j : β, ‖z j‖ ^ 2 ≤ 0 := by linarith
    have hmul_nn : 0 ≤ ρ * ∑ j : β, ‖z j‖ ^ 2 := mul_nonneg hρ.le hz_sum_nn
    have hz_sum0 : ∑ j : β, ‖z j‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (le_antisymm hmul_le hmul_nn)).resolve_left hρ.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hz_sum0
    ext j : 1
    have hj0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hz_sum0 j (Finset.mem_univ _)))
    exact sub_eq_zero.mp hj0
  have hbij : Function.Bijective (fun x : β → ℍ ↦ M *ᵥ x) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (β → ℍ) ≃ (β → ℍ) := Equiv.ofBijective (fun x ↦ M *ᵥ x) hbij
  have he_symm_add : ∀ u v : β → ℍ, e.symm (u + v) = e.symm u + e.symm v := fun u v ↦ by
    apply e.injective
    have he_add : ∀ a b : β → ℍ, e (a + b) = e a + e b := fun a b ↦ Matrix.mulVec_add M a b
    rw [he_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  have he_symm_sum : ∀ (s : Finset β) (f : β → β → ℍ),
      e.symm (∑ j ∈ s, f j) = ∑ j ∈ s, e.symm (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      apply e.injective
      change M *ᵥ (e.symm 0) = M *ᵥ 0
      rw [Matrix.mulVec_zero]
      exact e.apply_symm_apply 0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, he_symm_add, ih, Finset.sum_insert ha]
  have he_symm_mul_right : ∀ (u : β → ℍ) (c : ℍ),
      e.symm (fun i ↦ u i * c) = fun j ↦ e.symm u j * c := fun u c ↦ by
    apply e.injective
    have hmul_r : M *ᵥ (fun j ↦ e.symm u j * c) = fun i ↦ (M *ᵥ e.symm u) i * c := by
      ext i : 1
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    have happ : M *ᵥ e.symm u = u := e.apply_symm_apply u
    have h1 : M *ᵥ (fun j ↦ e.symm u j * c) = fun i ↦ u i * c := by rw [hmul_r, happ]
    exact (e.apply_symm_apply _).trans h1.symm
  let Ainv : Matrix β β ℍ := Matrix.of fun i j ↦ e.symm (Pi.single j (1 : ℍ)) i
  have hAinv_mulVec : ∀ y : β → ℍ, Ainv *ᵥ y = e.symm y := by
    intro y
    have hy_decomp : y = ∑ j : β, fun i : β ↦ (Pi.single j (1 : ℍ) : β → ℍ) i * y j := by
      ext i : 1
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    conv_rhs => rw [hy_decomp]
    rw [he_symm_sum]
    ext i : 1
    rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Ainv, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [he_symm_mul_right]
  refine ⟨Ainv, ?_, ?_⟩
  · ext i j : 1
    have hcol : (M * Ainv) *ᵥ Pi.single j (1 : ℍ) = Pi.single j (1 : ℍ) := by
      rw [← Matrix.mulVec_mulVec, hAinv_mulVec]
      exact e.apply_symm_apply _
    have hi := congrFun hcol i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at hi
    · simp only [Pi.single_eq_same, mul_one, Pi.single_apply] at hi
      rw [Matrix.one_apply]
      exact hi
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · ext i j : 1
    have hcol : (Ainv * M) *ᵥ Pi.single j (1 : ℍ) = Pi.single j (1 : ℍ) := by
      rw [← Matrix.mulVec_mulVec, hAinv_mulVec]
      exact e.symm_apply_apply _
    have hi := congrFun hcol i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at hi
    · simp only [Pi.single_eq_same, mul_one, Pi.single_apply] at hi
      rw [Matrix.one_apply]
      exact hi
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Invertibility of the quaternion-augmented normal matrix (Section VI-A)**: for `ρ > 0`,
`P_Hᴴ * P_H + ρ • 1` has a two-sided inverse over `ℍ`. -/
theorem exists_wlls_quatAug_normalMat_inv {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let PH := quatAugMatOfWidely P₁ P₂ P₃ P₄
    ∃ Ainv : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ,
      (PHᴴ * PH + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)) * Ainv = 1 ∧
        Ainv * (PHᴴ * PH + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)) = 1 :=
  exists_quat_gram_normalMat_inv (quatAugMatOfWidely P₁ P₂ P₃ P₄) hρ

/-- **Explicit quaternion-augmented closed-form WLLS solution (Section VI-A)**: for `ρ > 0` and any
two-sided inverse `Ainv` of `P_Hᴴ P_H + ρ I`, `qStar` minimizes `wllsSubproblemObj` iff
`augQuat n qStar = Ainv *ᵥ (P_Hᴴ y_H + ρ v_H)`, and selecting the first `n` block `(0, i)` gives
the unique global minimizer. -/
theorem wlls_quatAug_unique_solution_eq {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) {ρ : ℝ} (hρ : 0 < ρ)
    (Ainv : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)
    (hR : ((quatAugMatOfWidely P₁ P₂ P₃ P₄)ᴴ * quatAugMatOfWidely P₁ P₂ P₃ P₄ +
      ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)) * Ainv = 1)
    (hL : Ainv * ((quatAugMatOfWidely P₁ P₂ P₃ P₄)ᴴ * quatAugMatOfWidely P₁ P₂ P₃ P₄ +
      ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ)) = 1)
    (qStar : QVec n) :
    let PH := quatAugMatOfWidely P₁ P₂ P₃ P₄
    let rhs := PHᴴ *ᵥ augQuat m (WithLp.toLp 2 y) + ((ρ : ℝ) : ℍ) • augQuat n v
    (IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ) Set.univ qStar ↔
      augQuat n qStar = Ainv *ᵥ rhs) ∧
    (IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ) Set.univ qStar →
      qStar = WithLp.toLp 2 (fun i : Fin n ↦ (Ainv *ᵥ rhs) (0, i))) := by
  intro PH rhs
  have hiff1 : IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ) Set.univ qStar ↔
      augQuat n qStar = Ainv *ᵥ rhs := by
    have hopt := wlls_realAug_optimality_iff P₁ P₂ P₃ P₄ y v hρ qStar
    have haug := wlls_quatAug_normalEq_iff_realAug P₁ P₂ P₃ P₄ y v ρ qStar
    dsimp only at hopt haug
    rw [hopt, haug]
    constructor
    · intro heq
      have hmul := congrArg (fun u ↦ Ainv *ᵥ u) heq
      rwa [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] at hmul
    · intro heq
      rw [heq, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  refine ⟨hiff1, fun hmin ↦ ?_⟩
  have haug := hiff1.mp hmin
  rw [← wlls_quatAug_select_first_block qStar, haug]

/-- **Invertibility of the strictly linear normal matrix (Section VI-A)**: for `ρ > 0`,
`P₁ᴴ * P₁ + ρ • 1` has a two-sided inverse over `ℍ`. -/
theorem exists_wlls_linear_normalMat_inv {m n : ℕ} (P₁ : Matrix (Fin m) (Fin n) ℍ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Ainv : Matrix (Fin n) (Fin n) ℍ,
      (P₁ᴴ * P₁ + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) * Ainv = 1 ∧
        Ainv * (P₁ᴴ * P₁ + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) = 1 :=
  exists_quat_gram_normalMat_inv P₁ hρ

/-- **Explicit strictly linear closed-form WLLS solution (Section VI-A)**: for `ρ > 0` and any
two-sided
inverse `Ainv` of `P₁ᴴ P₁ + ρ I`, `qStar` minimizes `wllsSubproblemObj P₁ 0 0 0 y v ρ` iff
`qStar = Ainv *ᵥ (P₁ᴴ y + ρ v)`. -/
theorem wlls_linear_unique_solution_eq {m n : ℕ} (P₁ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) {ρ : ℝ} (hρ : 0 < ρ)
    (Ainv : Matrix (Fin n) (Fin n) ℍ)
    (hR : (P₁ᴴ * P₁ + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) * Ainv = 1)
    (hL : Ainv * (P₁ᴴ * P₁ + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) = 1)
    (qStar : QVec n) :
    IsMinOn (wllsSubproblemObj P₁ 0 0 0 y v ρ) Set.univ qStar ↔
      qStar = WithLp.toLp 2 (Ainv *ᵥ (P₁ᴴ *ᵥ y + ((ρ : ℝ) : ℍ) • v.ofLp)) := by
  have hopt := wlls_realAug_optimality_iff P₁ 0 0 0 y v hρ qStar
  have haug := wlls_quatAug_normalEq_iff_realAug P₁ 0 0 0 y v ρ qStar
  have hlin := wlls_linear_normalEq_iff P₁ y v ρ qStar
  dsimp only at hopt haug hlin
  rw [hopt, haug, hlin]
  constructor
  · intro heq
    have hmul := congrArg (fun u ↦ Ainv *ᵥ u) heq
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] at hmul
    ext i : 1
    exact congrFun hmul i
  · intro heq
    subst heq
    change (P₁ᴴ * P₁ + ((ρ : ℝ) : ℍ) • (1 : Matrix (Fin n) (Fin n) ℍ)) *ᵥ
      (Ainv *ᵥ (P₁ᴴ *ᵥ y + ((ρ : ℝ) : ℍ) • v.ofLp)) = _
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- One step of quaternion gradient descent on `wllsSubproblemObj` (`eq:gradienDescentSubproblem`,
Section VI-A): `q - η • ∇_{q*} h(q)`. -/
noncomputable def wllsGradDescentStep {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ η : ℝ) (q : QVec n) : QVec n :=
  q - (η : ℍ) • quatConjGrad (wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ) q

/-- Definitional unfolding of `wllsGradDescentStep`. -/
theorem wllsGradDescentStep_def {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ η : ℝ) (q : QVec n) :
    wllsGradDescentStep P₁ P₂ P₃ P₄ y v ρ η q =
      q - (η : ℍ) • quatConjGrad (wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ) q := by
  unfold wllsGradDescentStep; rfl

/-- **Explicit quaternion gradient descent iteration (eq. (101))**:
`q - (η / 2) • (P₁ᴴ r + (P₂ᴴ r)^i + (P₃ᴴ r)^j + (P₄ᴴ r)^k) - ((ρ * η) / 2) • (q - v)`. -/
theorem wllsGradDescentStep_eq_explicit {m n : ℕ} (P₁ P₂ P₃ P₄ : Matrix (Fin m) (Fin n) ℍ)
    (y : Fin m → ℍ) (v : QVec n) (ρ η : ℝ) (q : QVec n) :
    let r : QVec m := WithLp.toLp 2 (widelyAffineMap P₁ P₂ P₃ P₄ q - y)
    wllsGradDescentStep P₁ P₂ P₃ P₄ y v ρ η q =
      q - ((η / 2 : ℝ) : ℍ) •
            WithLp.toLp 2 (fun i : Fin n ↦
              (P₁ᴴ *ᵥ r.ofLp) i + quatInvolI ((P₂ᴴ *ᵥ r.ofLp) i) +
                quatInvolJ ((P₃ᴴ *ᵥ r.ofLp) i) + quatInvolK ((P₄ᴴ *ᵥ r.ofLp) i)) -
          ((ρ * η / 2 : ℝ) : ℍ) • (q - v) := by
  intro r
  have hsub_eq : wllsSubproblemObj P₁ P₂ P₃ P₄ y v ρ =
      fun u : QVec n ↦
        (2 : ℝ) * widelyLsObj P₁ P₂ P₃ P₄ y u + (2 * ρ) * ((1 / 2 : ℝ) * ‖u - v‖ ^ 2) := by
    ext u; rw [wllsSubproblemObj_def, widelyLsObj_def]; ring
  have hdiff1 : DifferentiableAt ℝ
      (fun x : RVec n ↦ (2 : ℝ) * widelyLsObj P₁ P₂ P₃ P₄ y ((augRealEquiv n).symm x))
      (augRealEquiv n q) := by
    have hf : (fun x : RVec n ↦ (2 : ℝ) * widelyLsObj P₁ P₂ P₃ P₄ y ((augRealEquiv n).symm x)) =
        fun x ↦ (2 : ℝ) * ((1 / 2 : ℝ) *
          ‖realAugLinOfWidely P₁ P₂ P₃ P₄ x - augRealEquiv m (WithLp.toLp 2 y)‖ ^ 2) :=
      funext fun x ↦ by rw [widelyLsObj_eq_realAug, LinearIsometryEquiv.apply_symm_apply]
    rw [hf]
    exact (hasFDerivAt_half_norm_sq_clm_sub (realAugLinOfWidely P₁ P₂ P₃ P₄)
      (augRealEquiv m (WithLp.toLp 2 y)) (augRealEquiv n q)).differentiableAt.const_mul (2 : ℝ)
  have hdiff2 : DifferentiableAt ℝ
      (fun x : RVec n ↦ (2 * ρ) * ((1 / 2 : ℝ) * ‖(augRealEquiv n).symm x - v‖ ^ 2))
      (augRealEquiv n q) := by
    have hf : (fun x : RVec n ↦ (2 * ρ) * ((1 / 2 : ℝ) * ‖(augRealEquiv n).symm x - v‖ ^ 2)) =
        fun x ↦ (2 * ρ) * ((1 / 2 : ℝ) * ‖x - augRealEquiv n v‖ ^ 2) :=
      funext fun x ↦ by
        rw [(conservation_norm_sq _).1, map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [hf]
    exact (hasFDerivAt_half_norm_sq_clm_sub (ContinuousLinearMap.id ℝ (RVec n))
      (augRealEquiv n v) (augRealEquiv n q)).differentiableAt.const_mul (2 * ρ)
  rw [wllsGradDescentStep_def, hsub_eq, quatConjGrad_add hdiff1 hdiff2, quatConjGrad_smul,
    quatConjGrad_smul, quatConjGrad_half_norm_sq_widelyAffine, quatConjGrad_half_norm_sq_sub]
  dsimp only
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← Quaternion.coe_mul,
    ← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Quaternion.coe_mul]
  have hc1 : η * 2 * (1 / 4 : ℝ) = η / 2 := by ring
  have hc2 : η * (2 * ρ) * (1 / 4 : ℝ) = ρ * η / 2 := by ring
  rw [hc1, hc2, ← sub_sub]

/-- **Non-vacuous constrained WLLS domain witness**: for `m = 1, n = 1`, nontrivial widely
affine operator `(P₁, P₂, P₃, P₄)` with scalar entries `(1, qi, qj, qk)`, `y = ![1]`, `ρ = 1`,
`v = 0`, the point `qStar = WithLp.toLp 2 ![⟨1 / 5, -1 / 5, -1 / 5, -1 / 5⟩]` has nonzero real
and all three imaginary components, globally minimizes `wllsSubproblemObj`, and satisfies both the
real-augmented and quaternion-augmented normal equations. -/
theorem nonvacuous_constrained_wlls_witness :
    let P₁ : Matrix (Fin 1) (Fin 1) ℍ := Matrix.of fun _ _ ↦ 1
    let P₂ : Matrix (Fin 1) (Fin 1) ℍ := Matrix.of fun _ _ ↦ qi
    let P₃ : Matrix (Fin 1) (Fin 1) ℍ := Matrix.of fun _ _ ↦ qj
    let P₄ : Matrix (Fin 1) (Fin 1) ℍ := Matrix.of fun _ _ ↦ qk
    let y : Fin 1 → ℍ := ![1]
    let qStar : QVec 1 := WithLp.toLp 2 ![⟨1 / 5, -1 / 5, -1 / 5, -1 / 5⟩]
    let PR := realAugMatOfWidely P₁ P₂ P₃ P₄
    let PH := quatAugMatOfWidely P₁ P₂ P₃ P₄
    (qStar 0).re ≠ 0 ∧ (qStar 0).imI ≠ 0 ∧ (qStar 0).imJ ≠ 0 ∧ (qStar 0).imK ≠ 0 ∧
      IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y 0 1) Set.univ qStar ∧
      (PRᵀ * PR + (1 : ℝ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ)) *ᵥ
        (augRealEquiv 1 qStar).ofLp =
          PRᵀ *ᵥ (augRealEquiv 1 (WithLp.toLp 2 y)).ofLp + (1 : ℝ) • (augRealEquiv 1 0).ofLp ∧
      (PHᴴ * PH + ((1 : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℍ)) *ᵥ
        augQuat 1 qStar =
          PHᴴ *ᵥ augQuat 1 (WithLp.toLp 2 y) + ((1 : ℝ) : ℍ) • augQuat 1 0 := by
  intro P₁ P₂ P₃ P₄ y qStar PR PH
  have hmin : IsMinOn (wllsSubproblemObj P₁ P₂ P₃ P₄ y 0 1) Set.univ qStar := by
    rw [isMinOn_univ_iff]
    have hval : ∀ q : QVec 1,
        wllsSubproblemObj P₁ P₂ P₃ P₄ y 0 1 q =
          5 * (((q 0).re - 1 / 5) ^ 2 + ((q 0).imI + 1 / 5) ^ 2 +
            ((q 0).imJ + 1 / 5) ^ 2 + ((q 0).imK + 1 / 5) ^ 2) + 1 / 5 := by
      intro q
      have hres : widelyAffineMap P₁ P₂ P₃ P₄ q 0 - y 0 =
          ⟨(q 0).re - (q 0).imI - (q 0).imJ - (q 0).imK - 1,
           (q 0).imI + (q 0).re - (q 0).imK + (q 0).imJ,
           (q 0).imJ + (q 0).imK + (q 0).re - (q 0).imI,
           (q 0).imK - (q 0).imJ + (q 0).imI + (q 0).re⟩ := by
        simp only [widelyAffineMap_apply, Fin.sum_univ_one, Matrix.of_apply, P₁, P₂, P₃, P₄, y]
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          (simp [qi_def, qj_def, qk_def, quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply];
           ring)
      rw [wllsSubproblemObj_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_one, Fin.sum_univ_one, sq, sq, ← normSq_eq_norm_mul_self,
        ← normSq_eq_norm_mul_self]
      simp only [Pi.sub_apply, sub_zero, one_mul, hres, normSq_def']; ring
    intro q
    have hstar : wllsSubproblemObj P₁ P₂ P₃ P₄ y 0 1 qStar = 1 / 5 := by
      rw [hval]; dsimp only [qStar]; simp only [Matrix.cons_val_zero]; norm_num
    rw [hval q, hstar]
    nlinarith [sq_nonneg ((q 0).re - 1 / 5), sq_nonneg ((q 0).imI + 1 / 5),
      sq_nonneg ((q 0).imJ + 1 / 5), sq_nonneg ((q 0).imK + 1 / 5)]
  have hreal := (wlls_realAug_optimality_iff P₁ P₂ P₃ P₄ y 0 zero_lt_one qStar).mp hmin
  have hquat := (wlls_quatAug_normalEq_iff_realAug P₁ P₂ P₃ P₄ y 0 1 qStar).mp hreal
  refine ⟨?_, ?_, ?_, ?_, hmin, hreal, hquat⟩ <;> (dsimp only [qStar]; simp)

end

end Papers.arxiv_2102_02763
