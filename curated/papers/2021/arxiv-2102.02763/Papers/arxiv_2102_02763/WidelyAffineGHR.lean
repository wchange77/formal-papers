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

public import Papers.arxiv_2102_02763.QuaternionAugmentation
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Widely Affine Constraints and Generalized HR-Calculus

Formalizes Section II-C and Section III of Flamant, Miron, and Brie (`arXiv:2102.02763v1`):

- Widely affine quaternion operators `widelyAffineMap A₁ A₂ A₃ A₄ q`, their structured
  quaternion-augmented matrix `quatAugMatOfWidely` (`eq:structuredBandMatrixA`), their
  real-augmented matrix `realAugMatOfWidely`, equivalence of `(A)`, `(A_H)`, and `(A_R)`, and
  the strictly affine specialization `A₂ = A₃ = A₄ = 0`.
- Generalized `ℍℝ` (GHR) derivatives `ghrDeriv` and `ghrConjDeriv` (`Definition 1`), the
  conjugate and canonical rotation rules, `μ`-gradients, augmented gradients `augQuatGrad` and
  `augQuatConjGrad`, and the stationary-point equivalence (`Proposition 2`).

## Main declarations

- `Papers.«arxiv-2102.02763».widelyAffineMap`, `Papers.«arxiv-2102.02763».widelyOfRealAugMat`
- `Papers.«arxiv-2102.02763».quatAugMatOfWidely`, `Papers.«arxiv-2102.02763».realAugMatOfWidely`,
  `Papers.«arxiv-2102.02763».realAugLinOfWidely`
- `Papers.«arxiv-2102.02763».widelyAffine_constraint_tfae`,
  `Papers.«arxiv-2102.02763».realAugMat_mulVec_iff_widelyAffine`
- `Papers.«arxiv-2102.02763».ghrDeriv`, `Papers.«arxiv-2102.02763».ghrConjDeriv`
- `Papers.«arxiv-2102.02763».quatGrad`, `Papers.«arxiv-2102.02763».quatConjGrad`,
  `Papers.«arxiv-2102.02763».augQuatGrad`, `Papers.«arxiv-2102.02763».augQuatConjGrad`,
  `Papers.«arxiv-2102.02763».augRealGrad`
- `Papers.«arxiv-2102.02763».stationary_point_tfae`,
  `Papers.«arxiv-2102.02763».stationary_point_mu_tfae`

## Source correspondence

Anchored to `quaternionConvexOptimization.tex`:

- Section II-C (`\label{sub:affine}`,
  `eq:affineConstraintRealAugmented`–`eq:affineConstraintQuaternion`):
  `widelyAffineMap`, `quatAugMatOfWidely`, `realAugMatOfWidely`, `widelyOfRealAugMat`,
  `realAugMatOfWidely_widelyOfRealAugMat`, `widelyOfRealAugMat_realAugMatOfWidely`,
  `widelyAffine_constraint_tfae`, `realAugMat_mulVec_iff_widelyAffine`,
  `realAugMatOfWidely_strictAffine`.
- Section III-A (`Definition 1`, `eq:GHRderivativeUnivariate`–`eq:conjugateRule`):
  `ghrDeriv`, `ghrConjDeriv`, `star_ghrDeriv`, `star_ghrConjDeriv`, `ghrDeriv_canonUnit`,
  `ghrConjDeriv_canonUnit`.
- Section III-B (`\label{sub:quaternionGradients}`, Proposition 2 `\label{prop:stationaryPoints}`):
  `quatMuGrad`, `quatMuConjGrad`, `quatGrad`, `quatConjGrad`, `augQuatGrad`, `augQuatConjGrad`,
  `augRealGrad`, `augQuatGrad_eq_quarter_augJ_conj_mulVec`,
  `augQuatConjGrad_eq_quarter_augJ_mulVec`, `stationary_point_tfae`, `stationary_point_mu_tfae`.
-/

namespace Papers.arxiv_2102_02763

open Quaternion Matrix
open scoped RealInnerProductSpace

public section

/-! ### Section II-C: Widely affine constraints -/

/-- Apply a canonical involution `k : Fin 4` entry-wise to a quaternion vector `v : Fin n → ℍ`. -/
def vecCanonInvol {n : ℕ} (k : Fin 4) (v : Fin n → ℍ) : Fin n → ℍ :=
  fun i ↦ canonInvol k (v i)

@[simp]
theorem vecCanonInvol_apply {n : ℕ} (k : Fin 4) (v : Fin n → ℍ) (i : Fin n) :
    vecCanonInvol k v i = canonInvol k (v i) := by
  unfold vecCanonInvol; rfl

@[simp]
theorem vecCanonInvol_zero {n : ℕ} (v : Fin n → ℍ) : vecCanonInvol 0 v = v := by
  ext i : 1; simp

/-- Widely linear quaternion map `q ↦ A₁ q + A₂ q^i + A₃ q^j + A₄ q^k`
(`eq:affineConstraintQuaternion`). -/
def widelyAffineMap {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (q : QVec n) : Fin p → ℍ :=
  A₁ *ᵥ (fun i ↦ q i) +
    A₂ *ᵥ vecCanonInvol 1 (fun i ↦ q i) +
    A₃ *ᵥ vecCanonInvol 2 (fun i ↦ q i) +
    A₄ *ᵥ vecCanonInvol 3 (fun i ↦ q i)

/-- Definitional unfolding of `widelyAffineMap`. -/
theorem widelyAffineMap_def {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (q : QVec n) :
    widelyAffineMap A₁ A₂ A₃ A₄ q =
      A₁ *ᵥ (fun i ↦ q i) +
        A₂ *ᵥ vecCanonInvol 1 (fun i ↦ q i) +
        A₃ *ᵥ vecCanonInvol 2 (fun i ↦ q i) +
        A₄ *ᵥ vecCanonInvol 3 (fun i ↦ q i) := by
  unfold widelyAffineMap; rfl

theorem widelyAffineMap_apply {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (q : QVec n) (r : Fin p) :
    widelyAffineMap A₁ A₂ A₃ A₄ q r =
      ∑ j : Fin n,
        (A₁ r j * q j + A₂ r j * quatInvolI (q j) +
          A₃ r j * quatInvolJ (q j) + A₄ r j * quatInvolK (q j)) := by
  rw [widelyAffineMap_def]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, vecCanonInvol_apply,
    canonInvol_one, canonInvol_two, canonInvol_three]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- Block permutation `(r, c) : Fin 4 × Fin 4` selecting `A₁, A₂, A₃, A₄` in the structured
matrix `A_H` (`eq:structuredBandMatrixA`). -/
def widelyBlock {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (r c : Fin 4) : Matrix (Fin p) (Fin n) ℍ :=
  match r, c with
  | 0, 0 => A₁ | 0, 1 => A₂ | 0, 2 => A₃ | 0, 3 => A₄
  | 1, 0 => A₂ | 1, 1 => A₁ | 1, 2 => A₄ | 1, 3 => A₃
  | 2, 0 => A₃ | 2, 1 => A₄ | 2, 2 => A₁ | 2, 3 => A₂
  | 3, 0 => A₄ | 3, 1 => A₃ | 3, 2 => A₂ | 3, 3 => A₁

private lemma canonInvol_canonInvol_widely (r c : Fin 4) (q : ℍ) :
    canonInvol r (canonInvol
      (match r, c with
       | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
       | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
       | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
       | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0) q) = canonInvol c q := by
  fin_cases r <;> fin_cases c <;>
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
      quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]

/-- Structured `4p × 4n` quaternion-augmented matrix `A_H` (`eq:structuredBandMatrixA`). -/
def quatAugMatOfWidely {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) :
    Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℍ :=
  Matrix.of fun r c ↦ canonInvol r.1 (widelyBlock A₁ A₂ A₃ A₄ r.1 c.1 r.2 c.2)

theorem quatAugMatOfWidely_apply {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (r : Fin 4 × Fin p) (c : Fin 4 × Fin n) :
    quatAugMatOfWidely A₁ A₂ A₃ A₄ r c =
      canonInvol r.1 (widelyBlock A₁ A₂ A₃ A₄ r.1 c.1 r.2 c.2) := by
  unfold quatAugMatOfWidely; rfl

private lemma canonInvol_sum {ι : Type*} (k : Fin 4) (s : Finset ι) (f : ι → ℍ) :
    canonInvol k (∑ i ∈ s, f i) = ∑ i ∈ s, canonInvol k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact canonInvol_apply_zero k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, canonInvol_add, ih, Finset.sum_insert ha]

/-- Action of `quatAugMatOfWidely` on `augQuat n q` equals `augQuat p` applied to the widely
linear image `widelyAffineMap A₁ A₂ A₃ A₄ q`. -/
theorem quatAugMatOfWidely_mulVec_augQuat {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (q : QVec n) :
    quatAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ augQuat n q =
      augQuat p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)) := by
  ext ⟨r, i⟩ : 1
  simp only [Matrix.mulVec, dotProduct, quatAugMatOfWidely_apply, augQuat_apply,
    widelyAffineMap_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have h0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have h3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  fin_cases r <;> dsimp only
  · simp only [h0, canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
      Finset.sum_add_distrib, widelyBlock]
  · simp only [h1]
    rw [canonInvol_sum]
    simp_rw [canonInvol_add]
    simp only [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
      widelyBlock, quatInvolI_mul, quatInvolI_invol, Finset.sum_add_distrib]
    have h01 : ∀ z : ℍ, quatInvolI (quatInvolJ z) = quatInvolK z := fun z ↦ by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
    have h02 : ∀ z : ℍ, quatInvolI (quatInvolK z) = quatInvolJ z := fun z ↦ by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
    simp only [h01, h02]
    abel
  · simp only [h2]
    rw [canonInvol_sum]
    simp_rw [canonInvol_add]
    simp only [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
      widelyBlock, quatInvolJ_mul, quatInvolJ_invol, Finset.sum_add_distrib]
    have h12 : ∀ z : ℍ, quatInvolJ (quatInvolI z) = quatInvolK z := fun z ↦ by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
    have h13 : ∀ z : ℍ, quatInvolJ (quatInvolK z) = quatInvolI z := fun z ↦ by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
    simp only [h12, h13]
    abel
  · simp only [h3]
    rw [canonInvol_sum]
    simp_rw [canonInvol_add]
    simp only [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
      widelyBlock, quatInvolK_mul, quatInvolK_invol, Finset.sum_add_distrib]
    have h21 : ∀ z : ℍ, quatInvolK (quatInvolI z) = quatInvolJ z := fun z ↦ by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
    have h22 : ∀ z : ℍ, quatInvolK (quatInvolJ z) = quatInvolI z := fun z ↦ by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
    simp only [h21, h22]
    abel

/-- Real-augmented `4p × 4n` matrix `A_R` corresponding to the widely linear quaternion map
`(A₁, A₂, A₃, A₄)`, defined via `A_R = (1/4) Re(J_pᴴ A_H J_n)` (`eq:affineEquationUnsimplified`). -/
noncomputable def realAugMatOfWidely {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) :
    Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ :=
  Matrix.of fun r c ↦
    (((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n) r c).re

theorem realAugMatOfWidely_apply {p n : ℕ} (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (r : Fin 4 × Fin p) (c : Fin 4 × Fin n) :
    realAugMatOfWidely A₁ A₂ A₃ A₄ r c =
      (((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n) r c).re := by
  unfold realAugMatOfWidely; rfl

private lemma quat_eq_coe_re_of_canonInvol_fix {x : ℍ}
    (h1 : quatInvolI x = x) (h2 : quatInvolJ x = x) (h3 : quatInvolK x = x) :
    (x.re : ℍ) = x := by
  have hi : x.imI = 0 := by
    have := congrArg QuaternionAlgebra.imI h1
    simp only [quatInvolI_apply] at this
    have hj := congrArg QuaternionAlgebra.imI h2
    simp only [quatInvolJ_apply] at hj
    linarith
  have hj : x.imJ = 0 := by
    have := congrArg QuaternionAlgebra.imJ h2
    simp only [quatInvolJ_apply] at this
    have hi' := congrArg QuaternionAlgebra.imJ h1
    simp only [quatInvolI_apply] at hi'
    linarith
  have hk : x.imK = 0 := by
    have := congrArg QuaternionAlgebra.imK h3
    simp only [quatInvolK_apply] at this
    have hi' := congrArg QuaternionAlgebra.imK h1
    simp only [quatInvolI_apply] at hi'
    linarith
  refine QuaternionAlgebra.ext rfl ?_ ?_ ?_ <;> simp [hi, hj, hk]

private lemma canonInvol_augJ_entry (m : ℕ) (k : Fin 4) (r c : Fin 4 × Fin m) :
    canonInvol k (augJ m r c) =
      augJ m ((match k, r.1 with
               | 0, x => x
               | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
               | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
               | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0), r.2) c := by
  simp only [augJ_apply]
  split_ifs with h
  · obtain ⟨r₁, r₂⟩ := r
    obtain ⟨c₁, c₂⟩ := c
    fin_cases k <;> fin_cases r₁ <;> fin_cases c₁ <;>
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [augJScalar_def, canonInvol_zero, canonInvol_one,
        canonInvol_two, canonInvol_three, quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]
  · exact canonInvol_apply_zero k

private lemma canonInvol_quatAugMat_entry {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (k : Fin 4)
    (r : Fin 4 × Fin p) (c : Fin 4 × Fin n) :
    canonInvol k (quatAugMatOfWidely A₁ A₂ A₃ A₄ r c) =
      quatAugMatOfWidely A₁ A₂ A₃ A₄
        ((match k, r.1 with
          | 0, x => x
          | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
          | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
          | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0), r.2)
        ((match k, c.1 with
          | 0, x => x
          | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
          | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
          | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0), c.2) := by
  obtain ⟨r₁, r₂⟩ := r
  obtain ⟨c₁, c₂⟩ := c
  simp only [quatAugMatOfWidely_apply]
  fin_cases k <;> fin_cases r₁ <;> fin_cases c₁ <;>
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [widelyBlock, canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
      quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply]

/-- Quaternion-embedded real-augmented matrix equals `(1/4) J_pᴴ A_H J_n`. -/
theorem realAugMatOfWidely_map_coe {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) :
    (realAugMatOfWidely A₁ A₂ A₃ A₄).map (algebraMap ℝ ℍ) =
      ((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n) := by
  ext r c : 1
  simp only [Matrix.map_apply, realAugMatOfWidely_apply]
  change
    (((((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n) r c).re : ℍ)) =
    ((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n) r c
  have hfix : ∀ k : Fin 4,
      canonInvol k (((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n) r c) =
        ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n) r c := by
    intro k
    let σp : Fin 4 × Fin p ≃ Fin 4 × Fin p :=
      { toFun := fun u ↦ ((match k, u.1 with
          | 0, x => x
          | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
          | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
          | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0), u.2)
        invFun := fun u ↦ ((match k, u.1 with
          | 0, x => x
          | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
          | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
          | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0), u.2)
        left_inv := fun ⟨a, b⟩ ↦ by fin_cases k <;> fin_cases a <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ by fin_cases k <;> fin_cases a <;> rfl }
    let σn : Fin 4 × Fin n ≃ Fin 4 × Fin n :=
      { toFun := fun u ↦ ((match k, u.1 with
          | 0, x => x
          | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
          | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
          | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0), u.2)
        invFun := fun u ↦ ((match k, u.1 with
          | 0, x => x
          | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
          | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
          | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0), u.2)
        left_inv := fun ⟨a, b⟩ ↦ by fin_cases k <;> fin_cases a <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ by fin_cases k <;> fin_cases a <;> rfl }
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, canonInvol_sum, canonInvol_mul,
      canonInvol_star, canonInvol_augJ_entry, canonInvol_quatAugMat_entry]
    refine (Equiv.sum_comp σn (fun x ↦
      (∑ x₁ : Fin 4 × Fin p,
        star (augJ p (σp x₁) r) * quatAugMatOfWidely A₁ A₂ A₃ A₄ (σp x₁) x) * augJ n x c)).trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    exact Equiv.sum_comp σp (fun x₁ ↦
      star (augJ p x₁ r) * quatAugMatOfWidely A₁ A₂ A₃ A₄ x₁ x)
  have hsmul : ∀ (k : Fin 4) (z : ℍ),
      canonInvol k (((1 / 4 : ℝ) : ℍ) • z) = ((1 / 4 : ℝ) : ℍ) • canonInvol k z := by
    intro k z
    have hcoe : canonInvol k ((1 / 4 : ℝ) : ℍ) = ((1 / 4 : ℝ) : ℍ) := by
      set c : ℍ := ((1 / 4 : ℝ) : ℍ)
      have hci : c.imI = 0 := rfl
      have hcj : c.imJ = 0 := rfl
      have hck : c.imK = 0 := rfl
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        fin_cases k <;>
        simp [canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
          quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply, hci, hcj, hck]
    rw [smul_eq_mul, smul_eq_mul, canonInvol_mul, hcoe]
  apply quat_eq_coe_re_of_canonInvol_fix
  · change quatInvolI
        ((((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n)) r c) = _
    rw [Matrix.smul_apply, ← canonInvol_one, hsmul 1, hfix 1]
  · change quatInvolJ
        ((((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n)) r c) = _
    rw [Matrix.smul_apply, ← canonInvol_two, hsmul 2, hfix 2]
  · change quatInvolK
        ((((1 / 4 : ℝ) : ℍ) • ((augJ p)ᴴ * quatAugMatOfWidely A₁ A₂ A₃ A₄ * augJ n)) r c) = _
    rw [Matrix.smul_apply, ← canonInvol_three, hsmul 3, hfix 3]

/-- Relation `A_H = (1/4) J_p A_R J_nᴴ` (`eq:affineEquationUnsimplified`). -/
theorem quatAugMatOfWidely_eq_augJ_mul_realAugMat_mul_augJ_conjTranspose {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) :
    quatAugMatOfWidely A₁ A₂ A₃ A₄ =
      ((1 / 4 : ℝ) : ℍ) •
        (augJ p * (realAugMatOfWidely A₁ A₂ A₃ A₄).map (algebraMap ℝ ℍ) * (augJ n)ᴴ) := by
  rw [realAugMatOfWidely_map_coe]
  have hmul_central : ∀ {a b c : Type} [Fintype b] (s : ℝ)
      (M : Matrix a b ℍ) (N : Matrix b c ℍ),
      M * ((s : ℍ) • N) = (s : ℍ) • (M * N) := by
    intro a b c _ s M N
    ext i j : 1
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Quaternion.coe_commutes s, mul_assoc]
  have hL : augJ p * (augJ p)ᴴ = ((4 : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin p) (Fin 4 × Fin p) ℍ) :=
    augJ_mul_augJ_conjTranspose p
  have hR : augJ n * (augJ n)ᴴ = ((4 : ℝ) : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ) :=
    augJ_mul_augJ_conjTranspose n
  rw [Matrix.mul_assoc (augJ p), Matrix.smul_mul, hmul_central (1 / 4 : ℝ) (augJ p), smul_smul]
  simp only [Matrix.mul_assoc]
  rw [hR, hmul_central (4 : ℝ), ← Matrix.mul_assoc (augJ p), hL, Matrix.smul_mul,
    hmul_central (4 : ℝ), Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
  have h4 : ((1 / 4 : ℝ) : ℍ) * ((1 / 4 : ℝ) : ℍ) * ((4 : ℝ) : ℍ) * ((4 : ℝ) : ℍ) = 1 := by
    rw [← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Quaternion.coe_mul]
    norm_num
  rw [h4, one_smul]

/-- Action of `realAugMatOfWidely` on `augRealEquiv n q` equals `augRealEquiv p` applied to
`widelyAffineMap A₁ A₂ A₃ A₄ q`. -/
theorem realAugMatOfWidely_mulVec_augReal {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (q : QVec n) :
    realAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ (fun idx ↦ augRealEquiv n q idx) =
      fun idx ↦ augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)) idx := by
  have hcoe :
      (fun idx : Fin 4 × Fin p ↦
        ((realAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ fun j ↦ augRealEquiv n q j) idx : ℍ)) =
      fun idx : Fin 4 × Fin p ↦
        (augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)) idx : ℍ) := by
    have hmul :
        (fun idx : Fin 4 × Fin p ↦
          ((realAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ fun j ↦ augRealEquiv n q j) idx : ℍ)) =
        (realAugMatOfWidely A₁ A₂ A₃ A₄).map (algebraMap ℝ ℍ) *ᵥ
          fun j ↦ (augRealEquiv n q j : ℍ) := by
      ext idx : 1
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      change (algebraMap ℝ ℍ) (∑ j, realAugMatOfWidely A₁ A₂ A₃ A₄ idx j * augRealEquiv n q j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      rfl
    rw [hmul, realAugMatOfWidely_map_coe,
      augReal_eq_augJ_conjTranspose_mul (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)),
      smul_mulVec, ← quatAugMatOfWidely_mulVec_augQuat, augQuat_eq_augJ_mul_augReal q]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext idx : 1
  exact congrArg QuaternionAlgebra.re (congrFun hcoe idx)

/-- Continuous real-linear operator `RVec n →L[ℝ] RVec p` induced by `realAugMatOfWidely`. -/
noncomputable def realAugLinOfWidely {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) : RVec n →L[ℝ] RVec p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (realAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ x.ofLp)
      map_add' := fun x y ↦ by
        ext idx : 1
        simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by
        ext idx : 1
        simp [Matrix.mulVec_smul] }

@[simp]
theorem realAugLinOfWidely_apply {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (x : RVec n) (idx : Fin 4 × Fin p) :
    realAugLinOfWidely A₁ A₂ A₃ A₄ x idx = (realAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ x.ofLp) idx := by
  unfold realAugLinOfWidely; rfl

theorem realAugLinOfWidely_augRealEquiv {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (q : QVec n) :
    realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n q) =
      augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)) := by
  ext idx : 1
  rw [realAugLinOfWidely_apply]
  exact congrFun (realAugMatOfWidely_mulVec_augReal A₁ A₂ A₃ A₄ q) idx

/-- **Equivalence of `(A)`, `(A_H)`, and `(A_R)` (Section II-C)**: a widely affine quaternion
constraint holds in `ℍ^p` iff the structured augmented quaternion system holds in `ℍ^{4p}` iff
the augmented real linear system holds in `ℝ^{4p}`. -/
theorem widelyAffine_constraint_tfae {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) (b : Fin p → ℍ) (q : QVec n) :
    List.TFAE
      [widelyAffineMap A₁ A₂ A₃ A₄ q = b,
       quatAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ augQuat n q = augQuat p (WithLp.toLp 2 b),
       realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n q) = augRealEquiv p (WithLp.toLp 2 b)] := by
  tfae_have 1 → 2 := fun h ↦ by
    rw [quatAugMatOfWidely_mulVec_augQuat, h]
  tfae_have 2 → 3 := fun h ↦ by
    have hR : (fun idx ↦ (augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)) idx : ℍ)) =
        fun idx ↦ (augRealEquiv p (WithLp.toLp 2 b) idx : ℍ) := by
      rw [augReal_eq_augJ_conjTranspose_mul, augReal_eq_augJ_conjTranspose_mul,
        ← quatAugMatOfWidely_mulVec_augQuat, h]
    rw [realAugLinOfWidely_augRealEquiv]
    ext idx : 1
    exact congrArg QuaternionAlgebra.re (congrFun hR idx)
  tfae_have 3 → 1 := fun h ↦ by
    rw [realAugLinOfWidely_augRealEquiv] at h
    have hinj := (augRealEquiv p).injective h
    ext i : 1
    exact congrFun (congrArg WithLp.ofLp hinj) i
  tfae_finish

/-- **Strictly affine specialization (`eq:affineConstraintQuaternion` with `A₂ = A₃ = A₄ = 0`)**:
the `4 × 4` real-augmented matrix `realAugMatOfWidely A 0 0 0` has the standard real block-matrix
representation of `A = A_a + A_b i + A_c j + A_d k`. -/
theorem realAugMatOfWidely_strictAffine {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℍ)
    (r₁ c₁ : Fin 4) (i : Fin p) (j : Fin n) :
    realAugMatOfWidely A 0 0 0 (r₁, i) (c₁, j) =
      match r₁, c₁ with
      | 0, 0 => (A i j).re | 0, 1 => -(A i j).imI | 0, 2 => -(A i j).imJ | 0, 3 => -(A i j).imK
      | 1, 0 => (A i j).imI | 1, 1 => (A i j).re | 1, 2 => -(A i j).imK | 1, 3 => (A i j).imJ
      | 2, 0 => (A i j).imJ | 2, 1 => (A i j).imK | 2, 2 => (A i j).re | 2, 3 => -(A i j).imI
      | 3, 0 => (A i j).imK | 3, 1 => -(A i j).imJ | 3, 2 => (A i j).imI | 3, 3 => (A i j).re := by
  simp only [realAugMatOfWidely_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, quatAugMatOfWidely_apply, augJ_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ x : Fin 4,
      (∑ y : Fin n,
        (∑ x₁ : Fin 4 × Fin p,
          star (if x₁.2 = i then augJScalar x₁.1 r₁ else 0) *
            canonInvol x₁.1 (widelyBlock A 0 0 0 x₁.1 x x₁.2 y)) *
          if y = j then augJScalar x c₁ else 0) =
      (∑ x₁ : Fin 4,
        star (augJScalar x₁ r₁) * canonInvol x₁ (widelyBlock A 0 0 0 x₁ x i j)) *
        augJScalar x c₁ := by
    intro x
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hsum, Fin.sum_univ_four]
  have hinv4 : ((4 : ℝ) : ℍ)⁻¹.re = 1 / 4 := by
    rw [Quaternion.inv_def, normSq_def']
    simp
    norm_num
  fin_cases r₁ <;> fin_cases c₁ <;>
    simp [widelyBlock, augJScalar_def, canonInvol_zero, canonInvol_one,
      canonInvol_two, canonInvol_three, quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply,
      hinv4] <;>
    ring

/-- Column block `Ã_{· b} = M_{0 b} + i M_{1 b} + j M_{2 b} + k M_{3 b}` of a real
`4p × 4n` matrix `M` (`Section II-C`, eq. 20). -/
def realAugColBlock {p n : ℕ} (M : Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ)
    (b : Fin 4) : Matrix (Fin p) (Fin n) ℍ :=
  Matrix.of fun i j ↦ ofQuatParts (fun a ↦ M (a, i) (b, j))

@[simp]
theorem realAugColBlock_apply {p n : ℕ} (M : Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ)
    (b : Fin 4) (i : Fin p) (j : Fin n) :
    realAugColBlock M b i j = ofQuatParts (fun a ↦ M (a, i) (b, j)) := by
  unfold realAugColBlock; rfl

/-- Explicit inverse map recovering the four quaternion matrices `(A₁, A₂, A₃, A₄)` (indexed by
`Fin 4`) from an arbitrary real-augmented matrix `M ∈ ℝ^{4p × 4n}` (`Section II-C`, eqs. 21–24). -/
noncomputable def widelyOfRealAugMat {p n : ℕ} (M : Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ) :
    Fin 4 → Matrix (Fin p) (Fin n) ℍ
  | 0 => Matrix.of fun i j ↦
      (1 / 4 : ℝ) • (realAugColBlock M 0 i j - realAugColBlock M 1 i j * qi -
        realAugColBlock M 2 i j * qj - realAugColBlock M 3 i j * qk)
  | 1 => Matrix.of fun i j ↦
      (1 / 4 : ℝ) • (realAugColBlock M 0 i j - realAugColBlock M 1 i j * qi +
        realAugColBlock M 2 i j * qj + realAugColBlock M 3 i j * qk)
  | 2 => Matrix.of fun i j ↦
      (1 / 4 : ℝ) • (realAugColBlock M 0 i j + realAugColBlock M 1 i j * qi -
        realAugColBlock M 2 i j * qj + realAugColBlock M 3 i j * qk)
  | 3 => Matrix.of fun i j ↦
      (1 / 4 : ℝ) • (realAugColBlock M 0 i j + realAugColBlock M 1 i j * qi +
        realAugColBlock M 2 i j * qj - realAugColBlock M 3 i j * qk)

private lemma augJ_mul_real_mul_augJ_conjTranspose_apply {p n : ℕ}
    (M : Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ) (r c : Fin 4) (i : Fin p) (j : Fin n) :
    (augJ p * M.map (algebraMap ℝ ℍ) * (augJ n)ᴴ) (r, i) (c, j) =
      ∑ b : Fin 4,
        (∑ a : Fin 4, augJScalar r a * algebraMap ℝ ℍ (M (a, i) (b, j))) *
          star (augJScalar c b) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply, augJ_apply]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ b : Fin 4,
      (∑ j' : Fin n,
        (∑ x : Fin 4 × Fin p,
          (if i = x.2 then augJScalar r x.1 else 0) * algebraMap ℝ ℍ (M x (b, j'))) *
          star (if j = j' then augJScalar c b else 0)) =
      (∑ a : Fin 4, augJScalar r a * algebraMap ℝ ℍ (M (a, i) (b, j))) *
        star (augJScalar c b) := by
    intro b
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro b' _ hb'
        simp [Ne.symm hb']
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  exact Finset.sum_congr rfl fun b _ ↦ hsum b

/-- Explicit matrix formula linking `widelyOfRealAugMat` to `(1/4) J_p M J_nᴴ`
(`Section II-C`, eqs. 21–25). -/
theorem widelyOfRealAugMat_eq_quarter_augJ_mul {p n : ℕ}
    (M : Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ) (c : Fin 4) (i : Fin p) (j : Fin n) :
    widelyOfRealAugMat M c i j =
      (((1 / 4 : ℝ) : ℍ) • (augJ p * M.map (algebraMap ℝ ℍ) * (augJ n)ᴴ)) (0, i) (c, j) := by
  rw [Matrix.smul_apply, smul_eq_mul, augJ_mul_real_mul_augJ_conjTranspose_apply]
  have hrow0 : ∀ b : Fin 4,
      (∑ a : Fin 4, augJScalar 0 a * algebraMap ℝ ℍ (M (a, i) (b, j))) =
        realAugColBlock M b i j := by
    intro b
    rw [Fin.sum_univ_four, realAugColBlock_apply]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · rw [← quatPart_zero (ofQuatParts _), quatPart_ofQuatParts]
      simp [augJScalar_def, qi_def, qj_def, qk_def]
    · rw [← quatPart_one (ofQuatParts _), quatPart_ofQuatParts]
      simp [augJScalar_def, qi_def, qj_def, qk_def]
    · rw [← quatPart_two (ofQuatParts _), quatPart_ofQuatParts]
      simp [augJScalar_def, qi_def, qj_def, qk_def]
    · rw [← quatPart_three (ofQuatParts _), quatPart_ofQuatParts]
      simp [augJScalar_def, qi_def, qj_def, qk_def]
  have hrow0_sum :
      (∑ b : Fin 4,
        (∑ a : Fin 4, augJScalar 0 a * algebraMap ℝ ℍ (M (a, i) (b, j))) *
          star (augJScalar c b)) =
        ∑ b : Fin 4, realAugColBlock M b i j * star (augJScalar c b) :=
    Finset.sum_congr rfl fun b _ ↦ congrArg (· * star (augJScalar c b)) (hrow0 b)
  rw [hrow0_sum, Fin.sum_univ_four]
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [widelyOfRealAugMat, Matrix.of_apply, Algebra.smul_def, augJScalar_def,
      star_one, star_neg, star_qi, star_qj, star_qk, neg_neg, mul_one, mul_neg] <;>
    exact congrArg (fun z : ℍ ↦ ((1 / 4 : ℝ) : ℍ) * z) (by abel)

private def widelyIdx (r c : Fin 4) : Fin 4 :=
  match r, c with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

private lemma canonInvol_augJScalar_zero (r a : Fin 4) :
    canonInvol r (augJScalar 0 a) = augJScalar r a := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases hr with rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;>
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [augJScalar_def, canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
      quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply, qi_def, qj_def, qk_def]

private lemma canonInvol_augJScalar_widely (r c b : Fin 4) :
    canonInvol r (augJScalar (widelyIdx r c) b) = augJScalar c b := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;>
    · have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb with rfl | rfl | rfl | rfl <;>
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [widelyIdx, augJScalar_def, canonInvol_zero, canonInvol_one, canonInvol_two,
          canonInvol_three, quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply,
          qi_def, qj_def, qk_def]

/-- Forward reconstruction of `quatAugMatOfWidely` from `widelyOfRealAugMat M`
(`eq:structuredBandMatrixA`, eq. (26)). -/
theorem quatAugMatOfWidely_widelyOfRealAugMat {p n : ℕ}
    (M : Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ) :
    let A := widelyOfRealAugMat M
    quatAugMatOfWidely (A 0) (A 1) (A 2) (A 3) =
      ((1 / 4 : ℝ) : ℍ) • (augJ p * M.map (algebraMap ℝ ℍ) * (augJ n)ᴴ) := by
  intro A
  ext ⟨r, i⟩ ⟨c, j⟩ : 1
  have hwidely :
      widelyBlock (A 0) (A 1) (A 2) (A 3) r c = A (widelyIdx r c) := by
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hr with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> rfl
  rw [quatAugMatOfWidely_apply, hwidely]
  change canonInvol r (widelyOfRealAugMat M (widelyIdx r c) i j) = _
  rw [widelyOfRealAugMat_eq_quarter_augJ_mul M _ i j]
  simp only [Matrix.smul_apply, smul_eq_mul, augJ_mul_real_mul_augJ_conjTranspose_apply]
  have hcoe_fix : ∀ x : ℝ, canonInvol r (x : ℍ) = (x : ℍ) := fun x ↦ canonInvol_coe r x
  rw [canonInvol_mul, hcoe_fix (1 / 4 : ℝ)]
  congr 1
  rw [canonInvol_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [canonInvol_mul, canonInvol_sum, canonInvol_star, canonInvol_augJScalar_widely]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [canonInvol_mul, canonInvol_augJScalar_zero]
  change augJScalar r a * canonInvol r ((M (a, i) (b, j) : ℍ)) = _
  rw [hcoe_fix]
  rfl

/-- Right-inverse identity (`Section II-C`, line 695): rebuilding the real-augmented matrix from
`widelyOfRealAugMat M` recovers `M` identically. -/
theorem realAugMatOfWidely_widelyOfRealAugMat {p n : ℕ}
    (M : Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ) :
    let A := widelyOfRealAugMat M
    realAugMatOfWidely (A 0) (A 1) (A 2) (A 3) = M := by
  intro A
  have hcoe : (realAugMatOfWidely (A 0) (A 1) (A 2) (A 3)).map (algebraMap ℝ ℍ) =
      M.map (algebraMap ℝ ℍ) := by
    rw [realAugMatOfWidely_map_coe, quatAugMatOfWidely_widelyOfRealAugMat M]
    have hmul_central : ∀ {a b c : Type} [Fintype b] (s : ℝ)
        (X : Matrix a b ℍ) (Y : Matrix b c ℍ),
        X * ((s : ℍ) • Y) = (s : ℍ) • (X * Y) := by
      intro a b c _ s X Y
      ext u v : 1
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← Quaternion.coe_commutes s, mul_assoc]
    have h4coe : (4 : ℍ) = ((4 : ℝ) : ℍ) := rfl
    rw [hmul_central (1 / 4 : ℝ), Matrix.smul_mul, smul_smul]
    simp only [Matrix.mul_assoc]
    rw [augJ_conjTranspose_mul_augJ n, h4coe, hmul_central (4 : ℝ), hmul_central (4 : ℝ),
      hmul_central (4 : ℝ), Matrix.mul_one, smul_smul, ← Matrix.mul_assoc (augJ p)ᴴ (augJ p),
      augJ_conjTranspose_mul_augJ p, h4coe, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    have h4 : ((1 / 4 : ℝ) : ℍ) * ((1 / 4 : ℝ) : ℍ) * ((4 : ℝ) : ℍ) * ((4 : ℝ) : ℍ) = 1 := by
      rw [← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Quaternion.coe_mul]; norm_num
    rw [h4, one_smul]
  ext r c : 1
  exact congrArg QuaternionAlgebra.re (congrFun (congrFun hcoe r) c)

/-- Left-inverse identity (`Section II-C`, line 695): extracting `(A₁, A₂, A₃, A₄)` via
`widelyOfRealAugMat` from `realAugMatOfWidely A₁ A₂ A₃ A₄` recovers `(A₁, A₂, A₃, A₄)`. -/
theorem widelyOfRealAugMat_realAugMatOfWidely {p n : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ) :
    let A := widelyOfRealAugMat (realAugMatOfWidely A₁ A₂ A₃ A₄)
    A 0 = A₁ ∧ A 1 = A₂ ∧ A 2 = A₃ ∧ A 3 = A₄ := by
  intro A
  have hmat : ∀ c : Fin 4,
      A c = Matrix.of fun i j ↦ quatAugMatOfWidely A₁ A₂ A₃ A₄ (0, i) (c, j) := by
    intro c
    ext i j : 1
    dsimp only [A]
    rw [Matrix.of_apply, widelyOfRealAugMat_eq_quarter_augJ_mul,
      ← quatAugMatOfWidely_eq_augJ_mul_realAugMat_mul_augJ_conjTranspose A₁ A₂ A₃ A₄]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hmat]; ext i j : 1; simp [quatAugMatOfWidely_apply, widelyBlock]

/-- **Converse widely affine representation (`Section II-C`, lines 658–695)**: every general
real-augmented affine constraint `M q_R = b_R` is equivalent to the widely affine quaternion
constraint `A₁ q + A₂ q^i + A₃ q^j + A₄ q^k = b` with `(A₁, A₂, A₃, A₄) = widelyOfRealAugMat M`
and `b = (augRealEquiv p).symm b_R`. -/
theorem realAugMat_mulVec_iff_widelyAffine {p n : ℕ}
    (M : Matrix (Fin 4 × Fin p) (Fin 4 × Fin n) ℝ) (bR : RVec p) (q : QVec n) :
    let A := widelyOfRealAugMat M
    let b : Fin p → ℍ := ((augRealEquiv p).symm bR).ofLp
    M *ᵥ (augRealEquiv n q).ofLp = bR.ofLp ↔ widelyAffineMap (A 0) (A 1) (A 2) (A 3) q = b := by
  intro A b
  have hb : augRealEquiv p (WithLp.toLp 2 b) = bR := by
    have hvec : WithLp.toLp 2 b = (augRealEquiv p).symm bR := by ext i : 1; rfl
    rw [hvec, LinearIsometryEquiv.apply_symm_apply]
  have hreal :
      M *ᵥ (augRealEquiv n q).ofLp = bR.ofLp ↔
        realAugLinOfWidely (A 0) (A 1) (A 2) (A 3) (augRealEquiv n q) =
          augRealEquiv p (WithLp.toLp 2 b) := by
    rw [hb]
    constructor
    · intro h
      ext idx : 1
      rw [realAugLinOfWidely_apply, realAugMatOfWidely_widelyOfRealAugMat M]
      exact congrFun h idx
    · intro h
      ext idx : 1
      have hidx := congrArg (fun v : RVec p ↦ v idx) h
      rwa [realAugLinOfWidely_apply, realAugMatOfWidely_widelyOfRealAugMat M] at hidx
  exact hreal.trans ((widelyAffine_constraint_tfae (A 0) (A 1) (A 2) (A 3) b q).out 3 1)

/-! ### Section III: Generalized HR-calculus and stationary points -/

/-- Canonical quaternion unit indexed by `k : Fin 4` (`0 ↦ 1`, `1 ↦ i`, `2 ↦ j`, `3 ↦ k`). -/
def canonUnit (k : Fin 4) : ℍ :=
  match k with
  | 0 => 1
  | 1 => qi
  | 2 => qj
  | 3 => qk

@[simp] theorem canonUnit_zero : canonUnit 0 = 1 := by unfold canonUnit; rfl
@[simp] theorem canonUnit_one : canonUnit 1 = qi := by unfold canonUnit; rfl
@[simp] theorem canonUnit_two : canonUnit 2 = qj := by unfold canonUnit; rfl
@[simp] theorem canonUnit_three : canonUnit 3 = qk := by unfold canonUnit; rfl

theorem quatRot_canonUnit (k : Fin 4) (q : ℍ) : quatRot (canonUnit k) q = canonInvol k q := by
  fin_cases k <;> dsimp [canonUnit]
  · simp
  · exact (quatRot_eq_quatInvol isPureUnitQuat_qi q).trans
      ((quatInvolI_def q).symm.trans (canonInvol_one q).symm)
  · exact (quatRot_eq_quatInvol isPureUnitQuat_qj q).trans
      ((quatInvolJ_def q).symm.trans (canonInvol_two q).symm)
  · exact (quatRot_eq_quatInvol isPureUnitQuat_qk q).trans
      ((quatInvolK_def q).symm.trans (canonInvol_three q).symm)

/-- Coordinate-level generalized `ℍℝ` derivative `(1/4)(∂_a f - ∂_b f · i^μ - ∂_c f · j^μ -
∂_d f · k^μ)` (`eq:GHRderivativeUnivariate`). -/
noncomputable def ghrDerivCoords (μ : ℍ) (ga gb gc gd : ℝ) : ℍ :=
  (1 / 4 : ℝ) •
    ((ga : ℍ) - (gb : ℍ) * quatRot μ qi - (gc : ℍ) * quatRot μ qj - (gd : ℍ) * quatRot μ qk)

/-- Coordinate-level generalized `ℍℝ` conjugate derivative `(1/4)(∂_a f + ∂_b f · i^μ +
∂_c f · j^μ + ∂_d f · k^μ)` (`eq:GHRderivativeConjUnivariate`). -/
noncomputable def ghrConjDerivCoords (μ : ℍ) (ga gb gc gd : ℝ) : ℍ :=
  (1 / 4 : ℝ) •
    ((ga : ℍ) + (gb : ℍ) * quatRot μ qi + (gc : ℍ) * quatRot μ qj + (gd : ℍ) * quatRot μ qk)

/-- Conjugate rule (`eq:conjugateRule`): `(∂f / ∂q^μ)* = ∂f / ∂q^{μ*}`. -/
@[simp]
theorem star_ghrDerivCoords (μ : ℍ) (ga gb gc gd : ℝ) :
    star (ghrDerivCoords μ ga gb gc gd) = ghrConjDerivCoords μ ga gb gc gd := by
  unfold ghrDerivCoords ghrConjDerivCoords
  rw [Quaternion.star_smul, star_sub, star_sub, star_sub, star_mul, star_mul, star_mul,
    ← quatRot_star, ← quatRot_star, ← quatRot_star, star_qi, star_qj, star_qk,
    quatRot_neg, quatRot_neg, quatRot_neg,
    Quaternion.star_coe, Quaternion.star_coe, Quaternion.star_coe, Quaternion.star_coe,
    neg_mul, neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add]
  have hcomm : ∀ (r : ℝ) (z : ℍ), z * (r : ℍ) = (r : ℍ) * z := fun r z ↦
    (Quaternion.coe_commutes r z).symm
  rw [hcomm gb, hcomm gc, hcomm gd]

/-- Conjugate rule (`eq:conjugateRule`): `(∂f / ∂q^{μ*})* = ∂f / ∂q^μ`. -/
@[simp]
theorem star_ghrConjDerivCoords (μ : ℍ) (ga gb gc gd : ℝ) :
    star (ghrConjDerivCoords μ ga gb gc gd) = ghrDerivCoords μ ga gb gc gd := by
  rw [← star_ghrDerivCoords, star_star]

/-- Rotation rule (`eq:rotationRule`) for canonical units `ν ∈ {1, i, j, k}`:
`∂f / ∂q^ν = (∂f / ∂q)^ν`. -/
theorem ghrDerivCoords_canonUnit (k : Fin 4) (ga gb gc gd : ℝ) :
    ghrDerivCoords (canonUnit k) ga gb gc gd =
      canonInvol k (ghrDerivCoords 1 ga gb gc gd) := by
  unfold ghrDerivCoords
  simp only [quatRot_canonUnit, quatRot_one, canonInvol_smul, canonInvol_sub, canonInvol_mul]
  have hcoe : ∀ r : ℝ, canonInvol k (r : ℍ) = (r : ℍ) := fun r ↦ canonInvol_coe k r
  rw [hcoe ga, hcoe gb, hcoe gc, hcoe gd]

/-- Conjugate rotation rule (`eq:rotationRule`) for canonical units `ν ∈ {1, i, j, k}`:
`∂f / ∂q^{ν*} = (∂f / ∂q*)^{ν}`. -/
theorem ghrConjDerivCoords_canonUnit (k : Fin 4) (ga gb gc gd : ℝ) :
    ghrConjDerivCoords (canonUnit k) ga gb gc gd =
      canonInvol k (ghrConjDerivCoords 1 ga gb gc gd) := by
  rw [← star_ghrDerivCoords, ghrDerivCoords_canonUnit, ← canonInvol_star, star_ghrDerivCoords]

/-- Augmented real representation of a real-valued function `f : QVec n → ℝ`. -/
noncomputable def augRealFun {n : ℕ} (f : QVec n → ℝ) : RVec n → ℝ :=
  fun x ↦ f ((augRealEquiv n).symm x)

@[simp]
theorem augRealFun_apply {n : ℕ} (f : QVec n → ℝ) (x : RVec n) :
    augRealFun f x = f ((augRealEquiv n).symm x) := by
  unfold augRealFun; rfl

/-- Augmented real gradient `∇_R f(q_R) ∈ ℝ^{4n}` (`Section III-B`). -/
noncomputable def augRealGrad {n : ℕ} (f : QVec n → ℝ) (q : QVec n) : RVec n :=
  gradient (augRealFun f) (augRealEquiv n q)

theorem augRealGrad_def {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    augRealGrad f q = gradient (augRealFun f) (augRealEquiv n q) := by
  unfold augRealGrad; rfl

/-- Univariate generalized `ℍℝ`-derivative `∂f / ∂q^μ` (`Definition 1`,
`eq:GHRderivativeUnivariate`). -/
noncomputable def ghrDeriv (μ : ℍ) (f : ℍ → ℝ) (q : ℍ) : ℍ :=
  let gR := augRealGrad (fun v : QVec 1 ↦ f (v 0)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ q))
  ghrDerivCoords μ (gR (0, 0)) (gR (1, 0)) (gR (2, 0)) (gR (3, 0))

/-- Univariate generalized `ℍℝ` conjugate derivative `∂f / ∂q^{μ*}` (`Definition 1`,
`eq:GHRderivativeConjUnivariate`). -/
noncomputable def ghrConjDeriv (μ : ℍ) (f : ℍ → ℝ) (q : ℍ) : ℍ :=
  let gR := augRealGrad (fun v : QVec 1 ↦ f (v 0)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ q))
  ghrConjDerivCoords μ (gR (0, 0)) (gR (1, 0)) (gR (2, 0)) (gR (3, 0))

@[simp]
theorem star_ghrDeriv (μ : ℍ) (f : ℍ → ℝ) (q : ℍ) :
    star (ghrDeriv μ f q) = ghrConjDeriv μ f q :=
  star_ghrDerivCoords _ _ _ _ _

@[simp]
theorem star_ghrConjDeriv (μ : ℍ) (f : ℍ → ℝ) (q : ℍ) :
    star (ghrConjDeriv μ f q) = ghrDeriv μ f q :=
  star_ghrConjDerivCoords _ _ _ _ _

theorem ghrDeriv_canonUnit (k : Fin 4) (f : ℍ → ℝ) (q : ℍ) :
    ghrDeriv (canonUnit k) f q = canonInvol k (ghrDeriv 1 f q) :=
  ghrDerivCoords_canonUnit _ _ _ _ _

theorem ghrConjDeriv_canonUnit (k : Fin 4) (f : ℍ → ℝ) (q : ℍ) :
    ghrConjDeriv (canonUnit k) f q = canonInvol k (ghrConjDeriv 1 f q) :=
  ghrConjDerivCoords_canonUnit _ _ _ _ _

/-- Multivariate `μ`-gradient `∇_{q^μ} f(q) ∈ ℍ^n` (`Section III-B`, eq. (33)). -/
noncomputable def quatMuGrad {n : ℕ} (μ : ℍ) (f : QVec n → ℝ) (q : QVec n) : QVec n :=
  WithLp.toLp 2 fun i : Fin n ↦
    let gR := augRealGrad f q
    ghrDerivCoords μ (gR (0, i)) (gR (1, i)) (gR (2, i)) (gR (3, i))

/-- Multivariate conjugated `μ`-gradient `∇_{q^{μ*}} f(q) ∈ ℍ^n` (`Section III-B`, eq. (34)). -/
noncomputable def quatMuConjGrad {n : ℕ} (μ : ℍ) (f : QVec n → ℝ) (q : QVec n) : QVec n :=
  WithLp.toLp 2 fun i : Fin n ↦
    let gR := augRealGrad f q
    ghrConjDerivCoords μ (gR (0, i)) (gR (1, i)) (gR (2, i)) (gR (3, i))

/-- Quaternion gradient `∇_q f(q) ∈ ℍ^n` (`μ = 1`). -/
noncomputable def quatGrad {n : ℕ} (f : QVec n → ℝ) (q : QVec n) : QVec n :=
  quatMuGrad 1 f q

/-- Conjugated quaternion gradient `∇_{q*} f(q) ∈ ℍ^n` (`μ = 1`). -/
noncomputable def quatConjGrad {n : ℕ} (f : QVec n → ℝ) (q : QVec n) : QVec n :=
  quatMuConjGrad 1 f q

/-- Augmented quaternion gradient `∇_H f(q_H) ∈ ℍ^{4n}` (`eq:gradHtogradR`). -/
noncomputable def augQuatGrad {n : ℕ} (f : QVec n → ℝ) (q : QVec n) : Fin 4 × Fin n → ℍ :=
  fun p ↦ quatMuGrad (canonUnit p.1) f q p.2

/-- Conjugated augmented quaternion gradient `∇_{H*} f(q_H) ∈ ℍ^{4n}` (`eq:gradHconjtogradR`). -/
noncomputable def augQuatConjGrad {n : ℕ} (f : QVec n → ℝ) (q : QVec n) : Fin 4 × Fin n → ℍ :=
  fun p ↦ quatMuConjGrad (canonUnit p.1) f q p.2

@[simp]
theorem quatGrad_star {n : ℕ} (f : QVec n → ℝ) (q : QVec n) (i : Fin n) :
    star (quatGrad f q i) = quatConjGrad f q i :=
  star_ghrDerivCoords _ _ _ _ _

@[simp]
theorem quatConjGrad_star {n : ℕ} (f : QVec n → ℝ) (q : QVec n) (i : Fin n) :
    star (quatConjGrad f q i) = quatGrad f q i :=
  star_ghrConjDerivCoords _ _ _ _ _

/-- `∇_{H*} f` is the augmented quaternion embedding of `∇_{q*} f` (`Section III-B`). -/
theorem augQuatConjGrad_eq_augQuat {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    augQuatConjGrad f q = augQuat n (quatConjGrad f q) := by
  ext ⟨k, i⟩ : 1
  unfold augQuatConjGrad quatMuConjGrad quatConjGrad
  rw [augQuat_apply]
  exact ghrConjDerivCoords_canonUnit k _ _ _ _

/-- `∇_H f` is the augmented quaternion embedding of `∇_q f` (`Section III-B`). -/
theorem augQuatGrad_eq_augQuat {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    augQuatGrad f q = augQuat n (quatGrad f q) := by
  ext ⟨k, i⟩ : 1
  unfold augQuatGrad quatMuGrad quatGrad
  rw [augQuat_apply]
  exact ghrDerivCoords_canonUnit k _ _ _ _

/-- Linear relation `∇_{H*} f = (1/4) J_n ∇_R f` (`eq:gradHconjtogradR`). -/
theorem augQuatConjGrad_eq_quarter_augJ_mulVec {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    augQuatConjGrad f q = ((1 / 4 : ℝ) : ℍ) • (augJ n *ᵥ fun p ↦ (augRealGrad f q p : ℍ)) := by
  ext ⟨r, i⟩ : 1
  simp only [augQuatConjGrad, quatMuConjGrad, ghrConjDerivCoords, quatRot_canonUnit,
    Pi.smul_apply, Matrix.mulVec, dotProduct, augJ_apply]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ k : Fin 4,
      (∑ j : Fin n, (if i = j then augJScalar r k else 0) * (augRealGrad f q (k, j) : ℍ)) =
      augJScalar r k * (augRealGrad f q (k, i) : ℍ) := by
    intro k
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hsum, Fin.sum_univ_four]
  rw [Algebra.smul_def, ← smul_eq_mul]
  congr 1
  have hcomm : ∀ (a : ℝ) (z : ℍ), z * (a : ℍ) = (a : ℍ) * z := fun a z ↦
    (Quaternion.coe_commutes a z).symm
  fin_cases r
  · change (augRealGrad f q (0, i) : ℍ) + (augRealGrad f q (1, i) : ℍ) * canonInvol 0 qi +
      (augRealGrad f q (2, i) : ℍ) * canonInvol 0 qj +
      (augRealGrad f q (3, i) : ℍ) * canonInvol 0 qk =
      augJScalar 0 0 * (augRealGrad f q (0, i) : ℍ) +
      augJScalar 0 1 * (augRealGrad f q (1, i) : ℍ) +
      augJScalar 0 2 * (augRealGrad f q (2, i) : ℍ) +
      augJScalar 0 3 * (augRealGrad f q (3, i) : ℍ)
    simp [augJScalar_def, canonInvol_zero, qi_def, qj_def, qk_def, hcomm]
  · change (augRealGrad f q (0, i) : ℍ) + (augRealGrad f q (1, i) : ℍ) * canonInvol 1 qi +
      (augRealGrad f q (2, i) : ℍ) * canonInvol 1 qj +
      (augRealGrad f q (3, i) : ℍ) * canonInvol 1 qk =
      augJScalar 1 0 * (augRealGrad f q (0, i) : ℍ) +
      augJScalar 1 1 * (augRealGrad f q (1, i) : ℍ) +
      augJScalar 1 2 * (augRealGrad f q (2, i) : ℍ) +
      augJScalar 1 3 * (augRealGrad f q (3, i) : ℍ)
    simp [augJScalar_def, canonInvol_one, quatInvolI_apply, qi_def, qj_def, qk_def, hcomm]
  · change (augRealGrad f q (0, i) : ℍ) + (augRealGrad f q (1, i) : ℍ) * canonInvol 2 qi +
      (augRealGrad f q (2, i) : ℍ) * canonInvol 2 qj +
      (augRealGrad f q (3, i) : ℍ) * canonInvol 2 qk =
      augJScalar 2 0 * (augRealGrad f q (0, i) : ℍ) +
      augJScalar 2 1 * (augRealGrad f q (1, i) : ℍ) +
      augJScalar 2 2 * (augRealGrad f q (2, i) : ℍ) +
      augJScalar 2 3 * (augRealGrad f q (3, i) : ℍ)
    simp [augJScalar_def, canonInvol_two, quatInvolJ_apply, qi_def, qj_def, qk_def, hcomm]
  · change (augRealGrad f q (0, i) : ℍ) + (augRealGrad f q (1, i) : ℍ) * canonInvol 3 qi +
      (augRealGrad f q (2, i) : ℍ) * canonInvol 3 qj +
      (augRealGrad f q (3, i) : ℍ) * canonInvol 3 qk =
      augJScalar 3 0 * (augRealGrad f q (0, i) : ℍ) +
      augJScalar 3 1 * (augRealGrad f q (1, i) : ℍ) +
      augJScalar 3 2 * (augRealGrad f q (2, i) : ℍ) +
      augJScalar 3 3 * (augRealGrad f q (3, i) : ℍ)
    simp [augJScalar_def, canonInvol_three, quatInvolK_apply, qi_def, qj_def, qk_def, hcomm]

/-- Linear relation `∇_R f = J_nᴴ ∇_{H*} f` (`eq:gradRtogradHconj`). -/
theorem augRealGrad_eq_augJ_conjTranspose_mulVec {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    (fun p ↦ (augRealGrad f q p : ℍ)) = (augJ n)ᴴ *ᵥ augQuatConjGrad f q := by
  rw [augQuatConjGrad_eq_quarter_augJ_mulVec]
  have hmv :
      (augJ n)ᴴ *ᵥ (((1 / 4 : ℝ) : ℍ) • (augJ n *ᵥ fun p ↦ (augRealGrad f q p : ℍ))) =
        ((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ *ᵥ (augJ n *ᵥ fun p ↦ (augRealGrad f q p : ℍ))) := by
    ext idx : 1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← Quaternion.coe_commutes (1 / 4 : ℝ), mul_assoc]
  rw [hmv, Matrix.mulVec_mulVec, augJ_conjTranspose_mul_augJ, smul_mulVec, one_mulVec, smul_smul]
  have h4 : ((1 / 4 : ℝ) : ℍ) * (4 : ℍ) = 1 := by
    change ((1 / 4 : ℝ) : ℍ) * ((4 : ℝ) : ℍ) = ((1 : ℝ) : ℍ)
    rw [← Quaternion.coe_mul]
    norm_num
  rw [h4, one_smul]

/-- **Proposition 2 (`prop:stationaryPoints`, eq. (39))**: `qStar ∈ ℍ^n` is a stationary point of
`f` iff `∇_q f(qStar) = 0`, iff `∇_{q*} f(qStar) = 0`, iff `∇_R f(qStar_R) = 0`, iff
`∇_H f(qStar_H) = 0`, iff `∇_{H*} f(qStar_H) = 0`. -/
theorem stationary_point_tfae {n : ℕ} (f : QVec n → ℝ) (qStar : QVec n) :
    List.TFAE
      [quatGrad f qStar = 0,
       quatConjGrad f qStar = 0,
       augRealGrad f qStar = 0,
       augQuatGrad f qStar = 0,
       augQuatConjGrad f qStar = 0] := by
  tfae_have 1 ↔ 2 := by
    constructor
    · intro h
      ext i : 1
      have hi : quatGrad f qStar i = 0 := congrFun (congrArg WithLp.ofLp h) i
      rw [← quatGrad_star, hi, star_zero]
      rfl
    · intro h
      ext i : 1
      have hi : quatConjGrad f qStar i = 0 := congrFun (congrArg WithLp.ofLp h) i
      rw [← quatConjGrad_star, hi, star_zero]
      rfl
  tfae_have 2 → 5 := fun h ↦ by
    rw [augQuatConjGrad_eq_augQuat, h, map_zero]
  tfae_have 5 → 3 := fun h ↦ by
    have hcoe := augRealGrad_eq_augJ_conjTranspose_mulVec f qStar
    rw [h, Matrix.mulVec_zero] at hcoe
    ext idx : 1
    exact congrArg QuaternionAlgebra.re (congrFun hcoe idx)
  tfae_have 3 → 5 := fun h ↦ by
    rw [augQuatConjGrad_eq_quarter_augJ_mulVec]
    have hzero : (fun p ↦ (augRealGrad f qStar p : ℍ)) = 0 := by
      ext p : 1
      rw [h]
      rfl
    rw [hzero, Matrix.mulVec_zero, smul_zero]
  tfae_have 5 → 2 := fun h ↦ by
    ext i : 1
    exact congrFun h (0, i)
  tfae_have 1 ↔ 4 := by
    constructor
    · intro h
      rw [augQuatGrad_eq_augQuat, h, map_zero]
    · intro h
      ext i : 1
      exact congrFun h (0, i)
  tfae_finish

/-- Linear relation `∇_H f = (1/4) conj(J_n) ∇_R f` (`eq:gradHtogradR`, eq. (36)). -/
theorem augQuatGrad_eq_quarter_augJ_conj_mulVec {n : ℕ} (f : QVec n → ℝ) (q : QVec n) :
    augQuatGrad f q =
      ((1 / 4 : ℝ) : ℍ) • ((augJ n).map star *ᵥ fun p ↦ (augRealGrad f q p : ℍ)) := by
  have hstar : ∀ idx : Fin 4 × Fin n,
      star (augQuatConjGrad f q idx) = augQuatGrad f q idx := by
    rintro ⟨r, i⟩
    exact star_ghrConjDerivCoords _ _ _ _ _
  ext idx : 1
  rw [← hstar idx, augQuatConjGrad_eq_quarter_augJ_mulVec]
  have hsmul :
      star ((((1 / 4 : ℝ) : ℍ) • (augJ n *ᵥ fun p ↦ (augRealGrad f q p : ℍ))) idx) =
        ((1 / 4 : ℝ) : ℍ) *
          star ((augJ n *ᵥ fun p ↦ (augRealGrad f q p : ℍ)) idx) := by
    change star (((1 / 4 : ℝ) : ℍ) * (augJ n *ᵥ fun p ↦ (augRealGrad f q p : ℍ)) idx) = _
    rw [star_mul, Quaternion.star_coe, ← Quaternion.coe_commutes (1 / 4 : ℝ)]
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum,
    star_mul, Quaternion.star_coe]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact Quaternion.coe_commutes (augRealGrad f q p) (star (augJ n idx p))

/-- Rotation rule (`eq:rotationRule`) for multivariate `μ`-gradient with `μ = canonUnit k`. -/
theorem quatMuGrad_canonUnit {n : ℕ} (k : Fin 4) (f : QVec n → ℝ) (q : QVec n) :
    quatMuGrad (canonUnit k) f q = WithLp.toLp 2 fun i ↦ canonInvol k (quatGrad f q i) := by
  ext i : 1
  exact ghrDerivCoords_canonUnit k _ _ _ _

/-- Conjugate rotation rule (`eq:rotationRule`) for `μ = canonUnit k`. -/
theorem quatMuConjGrad_canonUnit {n : ℕ} (k : Fin 4) (f : QVec n → ℝ) (q : QVec n) :
    quatMuConjGrad (canonUnit k) f q =
      WithLp.toLp 2 fun i ↦ canonInvol k (quatConjGrad f q i) := by
  ext i : 1
  exact ghrConjDerivCoords_canonUnit k _ _ _ _

/-- **Proposition 2 (`prop:stationaryPoints`, eq. (39), arbitrary canonical `μ ∈ {1, i, j, k}`)**:
`qStar` is a stationary point of `f` iff `∇_{q^μ} f(qStar) = 0`, iff `∇_{q^{μ*}} f(qStar) = 0`,
iff `∇_R f(qStar_R) = 0`, iff `∇_H f(qStar_H) = 0`, iff `∇_{H*} f(qStar_H) = 0`. -/
theorem stationary_point_mu_tfae {n : ℕ} (f : QVec n → ℝ) (qStar : QVec n) (k : Fin 4) :
    List.TFAE
      [quatMuGrad (canonUnit k) f qStar = 0,
       quatMuConjGrad (canonUnit k) f qStar = 0,
       augRealGrad f qStar = 0,
       augQuatGrad f qStar = 0,
       augQuatConjGrad f qStar = 0] := by
  have hcanon0 : canonInvol k 0 = 0 := canonInvol_apply_zero k
  have hgrad_iff : quatMuGrad (canonUnit k) f qStar = 0 ↔ quatGrad f qStar = 0 := by
    constructor
    · intro h
      ext i : 1
      have hi : quatMuGrad (canonUnit k) f qStar i = 0 := congrFun (congrArg WithLp.ofLp h) i
      rw [quatMuGrad_canonUnit] at hi
      have hinv := congrArg (canonInvol k) hi
      rwa [canonInvol_canonInvol, hcanon0] at hinv
    · intro h
      ext i : 1
      have hi : quatGrad f qStar i = 0 := congrFun (congrArg WithLp.ofLp h) i
      rw [quatMuGrad_canonUnit]
      change canonInvol k (quatGrad f qStar i) = 0
      rw [hi, hcanon0]
  have hconj_iff : quatMuConjGrad (canonUnit k) f qStar = 0 ↔ quatConjGrad f qStar = 0 := by
    constructor
    · intro h
      ext i : 1
      have hi : quatMuConjGrad (canonUnit k) f qStar i = 0 :=
        congrFun (congrArg WithLp.ofLp h) i
      rw [quatMuConjGrad_canonUnit] at hi
      have hinv := congrArg (canonInvol k) hi
      rwa [canonInvol_canonInvol, hcanon0] at hinv
    · intro h
      ext i : 1
      have hi : quatConjGrad f qStar i = 0 := congrFun (congrArg WithLp.ofLp h) i
      rw [quatMuConjGrad_canonUnit]
      change canonInvol k (quatConjGrad f qStar i) = 0
      rw [hi, hcanon0]
  have hbase := stationary_point_tfae f qStar
  tfae_have 1 ↔ 3 := hgrad_iff.trans (hbase.out 1 3)
  tfae_have 2 ↔ 3 := hconj_iff.trans (hbase.out 2 3)
  tfae_have 3 ↔ 4 := hbase.out 3 4
  tfae_have 3 ↔ 5 := hbase.out 3 5
  tfae_finish

end

end Papers.arxiv_2102_02763
