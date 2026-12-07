module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Eigenvalues and
   Singular Values of Dual Quaternion Matrices", arXiv:2111.12211,
   https://arxiv.org/abs/2111.12211. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.DualSpectral
public import Papers.arxiv_2111_12211.Defs
public import Papers.arxiv_2111_12211.QuaternionMatrices

import Mathlib.Data.Finset.Sort

/-!
# Section 4: Unitary Decomposition of Dual Quaternion Hermitian Matrices

This module formalizes Section 4 of Liqun Qi and Ziyan Luo, *Eigenvalues and Singular Values of
Dual Quaternion Matrices* (`arXiv:2111.12211`), under standard Lean axioms.

## Main results

* `sylvesterElimMatrix`, `sylvester_block_elimination`: explicit unitary matrix `P = I + ε K`
  eliminating off-block infinitesimal entries of `diag(λ) + ε C` for Hermitian `C`.
* `dualQuat_hermitian_diagonal_unique`: uniqueness of the antitone dual-number diagonal in any
  unitary diagonalization of a dual quaternion Hermitian matrix.
* `thm_4_1`: unitary diagonalization of dual quaternion Hermitian matrices with antitone dual
  eigenvalues, eigenpair relations, and uniqueness (Theorem 4.1).
* `hermitianEigenvalues`: canonical antitone tuple of `n` dual-number eigenvalues of an `n × n`
  dual quaternion Hermitian matrix, with characterizing API `hermitianEigenvalues_antitone`,
  `exists_unitary_diagonal_hermitianEigenvalues`, and
  `eq_hermitianEigenvalues_of_unitary_diagonal`.
* `thm_4_1_block_form`: grouped contiguous block-diagonal form matching eqs. `(eee1)`–`(eee2)`.
* `thm_4_4`: complete spectral characterization of dual quaternion Hermitian matrices,
  including exactness of the `n` dual-number eigenvalues, orthonormal appreciable eigenvectors,
  and positive (semi)definiteness criteria (Theorem 4.2, ``).
-/

public section

namespace Papers.arxiv_2111_12211

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

/-! ### Private Algebraic and Matrix Helpers -/

/-- Standard part of a diagonal dual-number matrix embedded into `ℍ[ℝ[ε]]`. -/
private theorem quatDualFst_diagonal_coe {n : Type*} [DecidableEq n] (d : n → ℝ[ε]) :
    Matrix.quatDualFst (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]]))) =
      Matrix.diagonal (fun i ↦ ((d i).fst : ℍ[ℝ])) := by
  apply Matrix.ext; intro i j
  rw [Matrix.quatDualFst_apply, ← dqSt_def]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact dqSt_coe (d i)
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
    exact dqSt_zero

/-- Infinitesimal part of a diagonal dual-number matrix embedded into `ℍ[ℝ[ε]]`. -/
private theorem quatDualSnd_diagonal_coe {n : Type*} [DecidableEq n] (d : n → ℝ[ε]) :
    Matrix.quatDualSnd (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]]))) =
      Matrix.diagonal (fun i ↦ ((d i).snd : ℍ[ℝ])) := by
  apply Matrix.ext; intro i j
  rw [Matrix.quatDualSnd_apply, ← dqInf_def]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact dqInf_coe (d i)
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
    exact dqInf_zero

/-- Right scalar multiplication compatibility for matrix-vector products over `ℍ[ℝ[ε]]`. -/
private theorem mulVec_mul_right_dq {m n : Type*} [Fintype n]
    (A : Matrix m n ℍ[ℝ[ε]]) (v : n → ℍ[ℝ[ε]]) (q : ℍ[ℝ[ε]]) :
    A *ᵥ (fun j ↦ v j * q) = fun i ↦ (A *ᵥ v) i * q := by
  funext i
  simp only [Matrix.mulVec, dotProduct, ← mul_assoc, Finset.sum_mul]

/-- The real part of a finite sum of dual quaternions is the sum of the real parts. -/
private theorem dq_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuaternionAlgebra.re_add, ih]

/-- For a single dual quaternion `q`, `star q * q` is a dual number. -/
private theorem dq_star_mul_self_eq_coe_re (q : ℍ[ℝ[ε]]) :
    star q * q = ((star q * q).re : ℍ[ℝ[ε]]) := by
  have h := dq_star_dotProduct_self_eq_coe_re (fun _ : Unit ↦ q)
  simpa [dotProduct] using h

/-- For a single dual quaternion `q`, `(star q * q).re` is nonnegative in `DualNumber.leLex`. -/
private theorem dq_star_mul_self_re_nonneg (q : ℍ[ℝ[ε]]) :
    DualNumber.leLex 0 (star q * q).re := by
  have h := dq_star_dotProduct_self_nonneg (fun _ : Unit ↦ q)
  simpa [dotProduct] using h

/-- Standard part of `(star q * q).re` equals `Quaternion.normSq (dqSt q)`. -/
private theorem fst_re_dq_star_mul_self (q : ℍ[ℝ[ε]]) :
    ((star q * q).re).fst = Quaternion.normSq (dqSt q) := by
  have h := fst_re_dq_star_dotProduct_self (fun _ : Unit ↦ q)
  simpa [dotProduct] using h

/-- Antitonicity in `DualNumber.toLexProd` implies antitonicity of standard parts. -/
private theorem antitone_fst_of_antitone_toLexProd {ι : Type*} [Preorder ι] {d : ι → ℝ[ε]}
    (hd : Antitone (DualNumber.toLexProd ∘ d)) : Antitone (fun i ↦ (d i).fst) := by
  intro i j hij
  have hlex : DualNumber.leLex (d j) (d i) :=
    (DualNumber.toLexProd_le_iff (d j) (d i)).mp (hd hij)
  exact ((DualNumber.leLex_iff (d j) (d i)).mp hlex).1

/-- Antitonicity in `DualNumber.toLexProd` implies antitonicity of infinitesimal parts on any
order-preserving slice with constant standard part. -/
private theorem antitone_snd_on_const_fst {ι κ : Type*} [Preorder ι] [Preorder κ]
    {d : ι → ℝ[ε]} (hd : Antitone (DualNumber.toLexProd ∘ d))
    {f : κ → ι} (hf : Monotone f) {c : ℝ} (hconst : ∀ a, (d (f a)).fst = c) :
    Antitone (fun a ↦ (d (f a)).snd) := by
  intro a b hab
  have hlex : DualNumber.leLex (d (f b)) (d (f a)) :=
    (DualNumber.toLexProd_le_iff _ _).mp (hd (hf hab))
  exact ((DualNumber.leLex_iff _ _).mp hlex).2 ((hconst b).trans (hconst a).symm)

/-- Every real scalar commutes with every quaternion. -/
private theorem coe_real_comm (r : ℝ) (q : ℍ[ℝ]) : (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) :=
  QuaternionAlgebra.coe_commutes r q

/-- Order-reversing permutation matrix on `Fin n` over `ℍ[ℝ[ε]]`. -/
private def revMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] :=
  Matrix.of fun i j ↦ if i = j.rev then 1 else 0

private theorem revMatrix_conjTranspose (n : ℕ) : (revMatrix n)ᴴ = revMatrix n := by
  apply Matrix.ext; intro i j
  simp only [Matrix.conjTranspose_apply, revMatrix, Matrix.of_apply]
  have hiff : j = i.rev ↔ i = j.rev :=
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  by_cases h : i = j.rev
  · subst h
    simp only [Fin.rev_rev, ↓reduceIte, star_one]
  · have h' : j ≠ i.rev := fun hc ↦ h (hiff.mp hc)
    simp only [h, h', ↓reduceIte, star_zero]

private theorem revMatrix_mul_self (n : ℕ) : revMatrix n * revMatrix n = 1 := by
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, revMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp only [Fin.rev_rev, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
      simp [hij, hne]
  · intro k _ hk
    have hne : i ≠ k.rev := fun h ↦ hk (by rw [h, Fin.rev_rev])
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i.rev) hi

private theorem revMatrix_mem_unitary (n : ℕ) :
    revMatrix n ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, revMatrix_conjTranspose, revMatrix_mul_self]
  exact ⟨rfl, rfl⟩

private theorem revMatrix_conj_diagonal {n : ℕ} (f : Fin n → ℍ[ℝ[ε]]) :
    (revMatrix n)ᴴ * Matrix.diagonal f * revMatrix n = Matrix.diagonal (f ∘ Fin.rev) := by
  rw [revMatrix_conjTranspose]
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, revMatrix, Matrix.of_apply, Matrix.diagonal_apply,
    Function.comp_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i.rev]
    · simp only [Fin.rev_rev, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
        simp [hij, hne]
    · intro k _ hk
      have hne : i ≠ k.rev := fun h ↦ hk (by rw [h, Fin.rev_rev])
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i.rev) hi
  · intro k _ hk
    simp [hk]
  · intro hj; exact absurd (Finset.mem_univ j.rev) hj

/-- Quadratic form expansion under a dual-number unitary diagonalization
`Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]]))`. -/
private theorem dq_quadForm_re_of_unitary_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ[ε]]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]])) {d : n → ℝ[ε]}
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]]))) (x : n → ℍ[ℝ[ε]]) :
    (star x ⬝ᵥ (A *ᵥ x)).re = ∑ i : n, d i * (star ((Uᴴ *ᵥ x) i) * (Uᴴ *ᵥ x) i).re := by
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  let y : n → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
  have hxy : x = U *ᵥ y := by
    change x = U *ᵥ (Uᴴ *ᵥ x)
    rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
  have hquad : star x ⬝ᵥ (A *ᵥ x) =
      star y ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) *ᵥ y) := by
    calc
      star x ⬝ᵥ (A *ᵥ x) = star (U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) := by rw [hxy]
      _ = star (Uᴴᴴ *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) := by rw [Matrix.conjTranspose_conjTranspose]
      _ = star y ⬝ᵥ (Uᴴ *ᵥ (A *ᵥ (U *ᵥ y))) := (star_dotProduct_mulVec Uᴴ y _).symm
      _ = star y ⬝ᵥ ((Uᴴ * A * U) *ᵥ y) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star y ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) *ᵥ y) := by rw [hdiag]
  rw [hquad, dotProduct, dq_re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Matrix.mulVec_diagonal, ← mul_assoc,
    ← coe_dualNumber_commute (d i) (star (y i)), mul_assoc, dq_star_mul_self_eq_coe_re (y i)]
  change ((d i : ℍ[ℝ[ε]]) * ((star (y i) * y i).re : ℍ[ℝ[ε]])).re =
    d i * (star (y i) * y i).re
  simp

/-- A dual quaternion unitary matrix maps appreciable vectors to appreciable vectors. -/
private theorem isAppreciableVec_mulVec_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℍ[ℝ[ε]]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    {v : n → ℍ[ℝ[ε]]} (hv : IsAppreciableVec v) : IsAppreciableVec (U *ᵥ v) := by
  rw [isAppreciableVec_def] at hv ⊢
  intro hzero
  have hUL : (Matrix.quatDualFst U)ᴴ * Matrix.quatDualFst U = 1 :=
    (Unitary.mem_iff.mp (Matrix.mem_unitary_quatDual_iff U |>.mp hU).1).1
  have h0 : vecSt v = 0 := by
    calc
      vecSt v = (1 : Matrix n n ℍ[ℝ]) *ᵥ vecSt v := by rw [Matrix.one_mulVec]
      _ = ((Matrix.quatDualFst U)ᴴ * Matrix.quatDualFst U) *ᵥ vecSt v := by rw [hUL]
      _ = (Matrix.quatDualFst U)ᴴ *ᵥ (Matrix.quatDualFst U *ᵥ vecSt v) := by
        rw [Matrix.mulVec_mulVec]
      _ = (Matrix.quatDualFst U)ᴴ *ᵥ vecSt (U *ᵥ v) := by rw [vecSt_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact hv h0

/-! ### Explicit Sylvester Block Elimination -/

/-- Explicit unitary matrix `P = I + ε K` with off-block infinitesimal entries
`K i j = (λ i - λ j)⁻¹ • C i j` eliminating off-block entries of `diag(λ) + ε C`. -/
noncomputable def sylvesterElimMatrix {n : ℕ} (lam : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℍ[ℝ]) : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] :=
  Matrix.quatDualMk 1
    (Matrix.of fun i j ↦ if lam i = lam j then 0 else ((lam i - lam j)⁻¹ : ℝ) • C i j)

/-- Defining formula for `sylvesterElimMatrix`. -/
theorem sylvesterElimMatrix_def {n : ℕ} (lam : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    sylvesterElimMatrix lam C =
      Matrix.quatDualMk 1
        (Matrix.of fun i j ↦ if lam i = lam j then 0 else ((lam i - lam j)⁻¹ : ℝ) • C i j) := by
  rfl

/-- For any real vector `lam` and quaternion Hermitian matrix `C`, the matrix
`P = sylvesterElimMatrix lam C` is unitary and conjugates `diag(λ) + ε C` to its block-diagonal
part preserving entries with `lam i = lam j` and annihilating entries with `lam i ≠ lam j`. -/
theorem sylvester_block_elimination {n : ℕ} (lam : Fin n → ℝ)
    {C : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hC : C.IsHermitian) :
    sylvesterElimMatrix lam C ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      sylvesterElimMatrix lam C *
          Matrix.quatDualMk (Matrix.diagonal (fun i ↦ (lam i : ℍ[ℝ]))) C *
          (sylvesterElimMatrix lam C)ᴴ =
        Matrix.quatDualMk (Matrix.diagonal (fun i ↦ (lam i : ℍ[ℝ])))
          (Matrix.of fun i j ↦ if lam i = lam j then C i j else 0) := by
  let D : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal (fun i ↦ (lam i : ℍ[ℝ]))
  let K : Matrix (Fin n) (Fin n) ℍ[ℝ] :=
    Matrix.of fun i j ↦ if lam i = lam j then 0 else ((lam i - lam j)⁻¹ : ℝ) • C i j
  have hK_skew : Kᴴ = -K := by
    apply Matrix.ext; intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, K, Matrix.of_apply]
    have hCij : star (C j i) = C i j := congrFun (congrFun hC.eq i) j
    by_cases hij : lam i = lam j
    · simp [hij]
    · have hji : lam j ≠ lam i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      have hstar_smul : star (((lam j - lam i)⁻¹ : ℝ) • C j i) =
          ((lam j - lam i)⁻¹ : ℝ) • star (C j i) := by
        ext <;> simp
      rw [hstar_smul, hCij,
        show (lam j - lam i)⁻¹ = -(lam i - lam j)⁻¹ by rw [← inv_neg, neg_sub], neg_smul]
  have hP_eq : sylvesterElimMatrix lam C = Matrix.quatDualMk 1 K := by
    rw [sylvesterElimMatrix_def]
  have hP_unit : sylvesterElimMatrix lam C ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := by
    rw [hP_eq, Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.quatDualMk_conjTranspose,
      Matrix.conjTranspose_one, hK_skew, Matrix.quatDualMk_mul, Matrix.quatDualMk_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, add_neg_cancel, neg_add_cancel,
      Matrix.quatDualMk_one_zero, and_self]
  refine ⟨hP_unit, ?_⟩
  rw [hP_eq, Matrix.quatDualMk_conjTranspose, Matrix.conjTranspose_one, hK_skew,
    Matrix.quatDualMk_mul, Matrix.quatDualMk_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  congr 1
  apply Matrix.ext; intro i j
  simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.of_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [K, Matrix.of_apply]
  by_cases hij : lam i = lam j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hcomm : ∀ (r : ℝ) (q : ℍ[ℝ]), (r : ℍ[ℝ]) * q = r • q := fun r q ↦ by ext <;> simp
    have hcommR : ∀ (r : ℝ) (q : ℍ[ℝ]), q * (r : ℍ[ℝ]) = r • q := fun r q ↦ by
      rw [← coe_real_comm r q, hcomm]
    rw [hcomm, hcommR, smul_smul, smul_smul, ← neg_smul]
    have hsub : lam i - lam j ≠ 0 := sub_ne_zero.mpr hij
    have hcoeff : -(lam i * (lam i - lam j)⁻¹) + lam j * (lam i - lam j)⁻¹ = -1 := by
      field_simp [hsub]
      ring
    rw [add_comm (C i j), ← add_assoc, ← add_smul, hcoeff, neg_one_smul, neg_add_cancel]

/-! ### Uniqueness of Antitone Dual-Number Diagonalization -/

/-- Uniqueness of the antitone real-dual diagonal in any unitary diagonalization of a dual
quaternion matrix. -/
theorem dualQuat_hermitian_diagonal_unique {n : ℕ}
    {A U₁ U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    {d₁ d₂ : Fin n → ℝ[ε]}
    (hd₁ : Antitone (DualNumber.toLexProd ∘ d₁))
    (hd₂ : Antitone (DualNumber.toLexProd ∘ d₂))
    (heq₁ : U₁ᴴ * A * U₁ = Matrix.diagonal (fun i ↦ (d₁ i : ℍ[ℝ[ε]])))
    (heq₂ : U₂ᴴ * A * U₂ = Matrix.diagonal (fun i ↦ (d₂ i : ℍ[ℝ[ε]]))) :
    d₁ = d₂ := by
  let D₁ : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := Matrix.diagonal (fun i ↦ (d₁ i : ℍ[ℝ[ε]]))
  let D₂ : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := Matrix.diagonal (fun i ↦ (d₂ i : ℍ[ℝ[ε]]))
  let W : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := U₁ᴴ * U₂
  have hW_unit : W ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) :=
    Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hU₁R : U₁ * U₁ᴴ = 1 := (Unitary.mem_iff.mp hU₁).2
  have hWR : W * Wᴴ = 1 := (Unitary.mem_iff.mp hW_unit).2
  have hW_conj : Wᴴ * D₁ * W = D₂ := by
    calc
      Wᴴ * D₁ * W = (U₂ᴴ * U₁) * (U₁ᴴ * A * U₁) * (U₁ᴴ * U₂) := by
        simp only [W, D₁, heq₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = U₂ᴴ * (U₁ * U₁ᴴ) * A * (U₁ * U₁ᴴ) * U₂ := by simp only [Matrix.mul_assoc]
      _ = U₂ᴴ * A * U₂ := by
        simp only [hU₁R, Matrix.mul_one, Matrix.mul_assoc]
      _ = D₂ := heq₂
  have hD_comm : D₁ * W = W * D₂ := by
    calc
      D₁ * W = (W * Wᴴ) * D₁ * W := by rw [hWR, Matrix.one_mul]
      _ = W * (Wᴴ * D₁ * W) := by simp only [Matrix.mul_assoc]
      _ = W * D₂ := by rw [hW_conj]
  let Wst : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.quatDualFst W
  let Winf : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.quatDualSnd W
  have hWst_unit : Wst ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
    (Matrix.mem_unitary_quatDual_iff W).mp hW_unit |>.1
  have hWst_conj :
      Wstᴴ * Matrix.diagonal (fun i ↦ ((d₁ i).fst : ℍ[ℝ])) * Wst =
        Matrix.diagonal (fun i ↦ ((d₂ i).fst : ℍ[ℝ])) := by
    have h := congrArg Matrix.quatDualFst hW_conj
    simpa only [Wst, D₁, D₂, Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose,
      quatDualFst_diagonal_coe] using h
  have hfst_fun : (fun i ↦ (d₁ i).fst) = fun i ↦ (d₂ i).fst :=
    quat_hermitian_diagonal_unique (Submonoid.one_mem _) hWst_unit
      (antitone_fst_of_antitone_toLexProd hd₁) (antitone_fst_of_antitone_toLexProd hd₂)
      (by simp [Matrix.conjTranspose_one]) hWst_conj
  have hfst : ∀ i : Fin n, (d₁ i).fst = (d₂ i).fst := congrFun hfst_fun
  have hWst_off : ∀ i j : Fin n, (d₁ i).fst ≠ (d₁ j).fst → Wst i j = 0 := by
    intro i j hij
    have hcomm_st := congrArg Matrix.quatDualFst hD_comm
    simp only [D₁, D₂, Matrix.quatDualFst_mul, quatDualFst_diagonal_coe] at hcomm_st
    have hent := congrFun (congrFun hcomm_st i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
    change ((d₁ i).fst : ℍ[ℝ]) * Wst i j = Wst i j * ((d₂ j).fst : ℍ[ℝ]) at hent
    rw [← hfst j, ← coe_real_comm ((d₁ j).fst) (Wst i j)] at hent
    have hsub : (((d₁ i).fst - (d₁ j).fst : ℝ) : ℍ[ℝ]) * Wst i j = 0 := by
      rw [Quaternion.coe_sub, sub_mul, hent, sub_self]
    have hne : (((d₁ i).fst - (d₁ j).fst : ℝ) : ℍ[ℝ]) ≠ 0 := by
      intro h0
      have hr : (d₁ i).fst - (d₁ j).fst = 0 := by
        simpa using congrArg QuaternionAlgebra.re h0
      exact hij (sub_eq_zero.mp hr)
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hsnd : ∀ i : Fin n, (d₁ i).snd = (d₂ i).snd := by
    intro i₀
    let c : ℝ := (d₁ i₀).fst
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (d₁ i).fst = c
    let iso : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let f : Fin S.card → Fin n := fun a ↦ (iso a).1
    have hf_mono : Monotone f := fun a b hab ↦ iso.monotone hab
    have hf_inj : Function.Injective f := fun a b hab ↦ iso.injective (Subtype.ext hab)
    have hf_mem : ∀ a : Fin S.card, (d₁ (f a)).fst = c := fun a ↦
      (Finset.mem_filter.mp (iso a).2).2
    have hWst_L : Wstᴴ * Wst = 1 := (Unitary.mem_iff.mp hWst_unit).1
    have hWst_R : Wst * Wstᴴ = 1 := (Unitary.mem_iff.mp hWst_unit).2
    let Wc : Matrix (Fin S.card) (Fin S.card) ℍ[ℝ] := Wst.submatrix f f
    have hWc_unit : Wc ∈ unitary (Matrix (Fin S.card) (Fin S.card) ℍ[ℝ]) := by
      rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
      constructor
      · apply Matrix.ext; intro a b
        have htot := congrFun (congrFun hWst_L (f a)) (f b)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          hf_inj.eq_iff] at htot ⊢
        rw [← htot]
        have hsum_filt : ∑ t : Fin n, star (Wst t (f a)) * Wst t (f b) =
            ∑ t ∈ S, star (Wst t (f a)) * Wst t (f b) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ ?_
          have htne : (d₁ t).fst ≠ (d₁ (f a)).fst := by
            rw [hf_mem a]
            intro h
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
          rw [hWst_off t (f a) htne, star_zero, zero_mul]
        rw [hsum_filt]
        refine Finset.sum_bij (fun k _ ↦ f k) (fun k _ ↦ (iso k).2)
          (fun k₁ _ k₂ _ h ↦ hf_inj h) ?_ (fun k _ ↦ rfl)
        intro t ht
        exact ⟨iso.symm ⟨t, ht⟩, Finset.mem_univ _, by simp [f]⟩
      · apply Matrix.ext; intro a b
        have htot := congrFun (congrFun hWst_R (f a)) (f b)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          hf_inj.eq_iff] at htot ⊢
        rw [← htot]
        have hsum_filt : ∑ t : Fin n, Wst (f a) t * star (Wst (f b) t) =
            ∑ t ∈ S, Wst (f a) t * star (Wst (f b) t) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ ?_
          have htne : (d₁ (f a)).fst ≠ (d₁ t).fst := by
            rw [hf_mem a]
            intro h
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h.symm⟩)
          rw [hWst_off (f a) t htne, zero_mul]
        rw [hsum_filt]
        refine Finset.sum_bij (fun k _ ↦ f k) (fun k _ ↦ (iso k).2)
          (fun k₁ _ k₂ _ h ↦ hf_inj h) ?_ (fun k _ ↦ rfl)
        intro t ht
        exact ⟨iso.symm ⟨t, ht⟩, Finset.mem_univ _, by simp [f]⟩
    have hWc_comm :
        Matrix.diagonal (fun a ↦ ((d₁ (f a)).snd : ℍ[ℝ])) * Wc =
          Wc * Matrix.diagonal (fun b ↦ ((d₂ (f b)).snd : ℍ[ℝ])) := by
      have hcomm_inf := congrArg Matrix.quatDualSnd hD_comm
      simp only [D₁, D₂, Matrix.quatDualSnd_mul, quatDualFst_diagonal_coe,
        quatDualSnd_diagonal_coe] at hcomm_inf
      apply Matrix.ext; intro a b
      have hent := congrFun (congrFun hcomm_inf (f a)) (f b)
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
      change ((d₁ (f a)).fst : ℍ[ℝ]) * Winf (f a) (f b) +
          ((d₁ (f a)).snd : ℍ[ℝ]) * Wst (f a) (f b) =
        Wst (f a) (f b) * ((d₂ (f b)).snd : ℍ[ℝ]) +
          Winf (f a) (f b) * ((d₂ (f b)).fst : ℍ[ℝ]) at hent
      rw [hf_mem a, ← hfst (f b), hf_mem b,
        ← coe_real_comm c (Winf (f a) (f b)),
        add_comm (Wst (f a) (f b) * ((d₂ (f b)).snd : ℍ[ℝ]))] at hent
      have hcancel := add_left_cancel hent
      simpa [Wc, Matrix.diagonal_mul, Matrix.mul_diagonal] using hcancel
    have hWc_conj :
        Wcᴴ * Matrix.diagonal (fun a ↦ ((d₁ (f a)).snd : ℍ[ℝ])) * Wc =
          Matrix.diagonal (fun b ↦ ((d₂ (f b)).snd : ℍ[ℝ])) := by
      have hWcL : Wcᴴ * Wc = 1 := (Unitary.mem_iff.mp hWc_unit).1
      calc
        Wcᴴ * Matrix.diagonal (fun a ↦ ((d₁ (f a)).snd : ℍ[ℝ])) * Wc
            = Wcᴴ * (Matrix.diagonal (fun a ↦ ((d₁ (f a)).snd : ℍ[ℝ])) * Wc) := by
              rw [Matrix.mul_assoc]
        _ = Wcᴴ * (Wc * Matrix.diagonal (fun b ↦ ((d₂ (f b)).snd : ℍ[ℝ]))) := by rw [hWc_comm]
        _ = (Wcᴴ * Wc) * Matrix.diagonal (fun b ↦ ((d₂ (f b)).snd : ℍ[ℝ])) := by
              rw [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun b ↦ ((d₂ (f b)).snd : ℍ[ℝ])) := by rw [hWcL, Matrix.one_mul]
    have hd₁_snd_anti : Antitone (fun a ↦ (d₁ (f a)).snd) :=
      antitone_snd_on_const_fst hd₁ hf_mono hf_mem
    have hd₂_snd_anti : Antitone (fun a ↦ (d₂ (f a)).snd) :=
      antitone_snd_on_const_fst hd₂ hf_mono (fun a ↦ (hfst (f a)).symm.trans (hf_mem a))
    have hsnd_eq : (fun a ↦ (d₁ (f a)).snd) = fun a ↦ (d₂ (f a)).snd :=
      quat_hermitian_diagonal_unique (Submonoid.one_mem _) hWc_unit hd₁_snd_anti hd₂_snd_anti
        (by simp [Matrix.conjTranspose_one]) hWc_conj
    have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
    let a₀ : Fin S.card := iso.symm ⟨i₀, hi₀_mem⟩
    have hfa₀ : f a₀ = i₀ := by simp [f, a₀]
    simpa [hfa₀] using congrFun hsnd_eq a₀
  funext i
  exact TrivSqZeroExt.ext (hfst i) (hsnd i)

/-! ### Theorem 4.1: Unitary Diagonalization and Canonical Eigenvalues -/

/-- Unitary diagonalization of a dual quaternion Hermitian matrix: every Hermitian
`A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]` is unitarily diagonalizable to a real-dual diagonal matrix
with antitone diagonal entries `d : Fin n → ℝ[ε]`, whose columns give eigenpairs of `A` and whose
sorted diagonal `d` is unique. -/
theorem thm_4_1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) (d : Fin n → ℝ[ε]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      Antitone (DualNumber.toLexProd ∘ d) ∧
      Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) ∧
      (∀ i : Fin n, IsDualQuatEigenpair A (fun k ↦ U k i) (d i)) ∧
      (∀ (U' : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) (d' : Fin n → ℝ[ε]),
        U' ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) →
        Antitone (DualNumber.toLexProd ∘ d') →
        U'ᴴ * A * U' = Matrix.diagonal (fun i ↦ (d' i : ℍ[ℝ[ε]])) →
        d' = d) := by
  obtain ⟨V, d₀, hd₀_mono, hV_diag⟩ :=
    hA.exists_unitary_conjTranspose_mul_mul_eq_diagonal_dualQuat
  let R : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := revMatrix n
  let U : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := V.1 * R
  let d : Fin n → ℝ[ε] := d₀ ∘ Fin.rev
  have hU_unit : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) :=
    Submonoid.mul_mem _ V.2 (revMatrix_mem_unitary n)
  have hd_anti : Antitone (DualNumber.toLexProd ∘ d) := by
    intro i j hij
    exact hd₀_mono (Fin.rev_le_rev.mpr hij)
  have hU_diag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) := by
    calc
      Uᴴ * A * U = Rᴴ * (V.1ᴴ * A * V.1) * R := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Rᴴ * Matrix.diagonal (fun i ↦ (d₀ i : ℍ[ℝ[ε]])) * R := by rw [hV_diag]
      _ = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) := by
        simpa [R, d, Function.comp_def] using
          revMatrix_conj_diagonal (fun i ↦ (d₀ i : ℍ[ℝ[ε]]))
  refine ⟨U, d, hU_unit, hd_anti, hU_diag, ?_, ?_⟩
  · intro i
    rw [isDualQuatEigenpair_def]
    exact Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal hU_unit hU_diag i
  · intro U' d' hU' hd' hdiag'
    exact dualQuat_hermitian_diagonal_unique hU' hU_unit hd' hd_anti hdiag' hU_diag

/-- Canonical antitone tuple of `n` real-dual eigenvalues of an `n × n` dual quaternion Hermitian
matrix. -/
noncomputable def hermitianEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])
    (hA : A.IsHermitian) : Fin n → ℝ[ε] :=
  (thm_4_1 hA).choose_spec.choose

/-- The canonical eigenvalues `hermitianEigenvalues A hA` are antitone in the lexicographic order
`DualNumber.toLexProd`. -/
theorem hermitianEigenvalues_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])
    (hA : A.IsHermitian) :
    Antitone (DualNumber.toLexProd ∘ hermitianEigenvalues A hA) :=
  (thm_4_1 hA).choose_spec.choose_spec.2.1

/-- There exists a unitary dual quaternion matrix diagonalizing `A` to
`hermitianEigenvalues A hA`. -/
theorem exists_unitary_diagonal_hermitianEigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) (hA : A.IsHermitian) :
    ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]),
      Uᴴ * A * U = Matrix.diagonal (fun i ↦ (hermitianEigenvalues A hA i : ℍ[ℝ[ε]])) :=
  ⟨(thm_4_1 hA).choose, (thm_4_1 hA).choose_spec.choose_spec.1,
    (thm_4_1 hA).choose_spec.choose_spec.2.2.1⟩

/-- Any antitone real-dual unitary diagonalization of `A` has diagonal equal to
`hermitianEigenvalues A hA`. -/
theorem eq_hermitianEigenvalues_of_unitary_diagonal {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    {d : Fin n → ℝ[ε]} (hd : Antitone (DualNumber.toLexProd ∘ d))
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]]))) :
    d = hermitianEigenvalues A hA :=
  (thm_4_1 hA).choose_spec.choose_spec.2.2.2.2 U d hU hd hdiag

/-- Grouped contiguous block-diagonal form of the unitary decomposition of a dual quaternion
Hermitian matrix, partitioning `Fin n` into `r` blocks of strictly decreasing standard-part
eigenvalues `λ_1 > … > λ_r` with block sizes `k_i > 0` and antitone infinitesimal parts
`λ_{i,1} ≥ … ≥ λ_{i,k_i}` within each block. -/
theorem thm_4_1_block_form {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (lam : Fin r → ℝ) (lamInf : ∀ i : Fin r, Fin (k i) → ℝ)
      (e : (Σ i : Fin r, Fin (k i)) ≃ Fin n) (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])),
      (∀ i, 0 < k i) ∧
      ∑ i, k i = n ∧
      StrictAnti lam ∧
      (∀ i, Antitone (lamInf i)) ∧
      (∀ p q : Σ i : Fin r, Fin (k i),
        e p ≤ e q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) ≤ q.2)) ∧
      U.1ᴴ * A * U.1 =
        Matrix.diagonal (fun t ↦
          ((TrivSqZeroExt.inl (lam (e.symm t).1) +
            TrivSqZeroExt.inr (lamInf (e.symm t).1 (e.symm t).2) : ℝ[ε]) : ℍ[ℝ[ε]])) ∧
      (∀ i j, IsDualQuatEigenpair A (fun t ↦ U.1 t (e ⟨i, j⟩))
        (TrivSqZeroExt.inl (lam i) + TrivSqZeroExt.inr (lamInf i j))) ∧
      (∀ i, k i = (Finset.univ.filter fun t : Fin n ↦
        (hermitianEigenvalues A hA t).fst = lam i).card) := by
  let d : Fin n → ℝ[ε] := hermitianEigenvalues A hA
  have hd_anti : Antitone (DualNumber.toLexProd ∘ d) := hermitianEigenvalues_antitone A hA
  obtain ⟨U₀, hU₀_unit, hU₀_diag⟩ := exists_unitary_diagonal_hermitianEigenvalues A hA
  have hneg_mono : Monotone (fun t : Fin n ↦ -(d t).fst) := by
    intro a b hab
    exact neg_le_neg (antitone_fst_of_antitone_toLexProd hd_anti hab)
  obtain ⟨r, k, vals, hk_pos, hk_sum, hvals_mono, e, he_ord, he_val⟩ :=
    Fin.exists_monotone_blockPartition hneg_mono
  let lam : Fin r → ℝ := fun i ↦ -vals i
  let lamInf : ∀ i : Fin r, Fin (k i) → ℝ := fun i j ↦ (d (e ⟨i, j⟩)).snd
  have hlam_anti : StrictAnti lam := fun a b hab ↦ neg_lt_neg (hvals_mono hab)
  have hfst_e : ∀ p : Σ i : Fin r, Fin (k i), (d (e p)).fst = lam p.1 := by
    intro p
    have h := he_val p
    dsimp only [lam]
    linarith
  have hd_e : ∀ p : Σ i : Fin r, Fin (k i),
      d (e p) = TrivSqZeroExt.inl (lam p.1) + TrivSqZeroExt.inr (lamInf p.1 p.2) := by
    intro p
    apply TrivSqZeroExt.ext
    · simp [hfst_e p]
    · simp [lamInf]
  have hd_t : ∀ t : Fin n,
      d t = TrivSqZeroExt.inl (lam (e.symm t).1) +
        TrivSqZeroExt.inr (lamInf (e.symm t).1 (e.symm t).2) := by
    intro t
    have h := hd_e (e.symm t)
    simpa [Equiv.apply_symm_apply] using h
  have hlamInf_anti : ∀ i : Fin r, Antitone (lamInf i) := by
    intro i j₁ j₂ hj
    have he_le : e ⟨i, j₁⟩ ≤ e ⟨i, j₂⟩ :=
      (he_ord ⟨i, j₁⟩ ⟨i, j₂⟩).mpr (Or.inr ⟨rfl, hj⟩)
    have hlex : DualNumber.leLex (d (e ⟨i, j₂⟩)) (d (e ⟨i, j₁⟩)) :=
      (DualNumber.toLexProd_le_iff _ _).mp (hd_anti he_le)
    exact ((DualNumber.leLex_iff _ _).mp hlex).2
      ((hfst_e ⟨i, j₂⟩).trans (hfst_e ⟨i, j₁⟩).symm)
  have hdiag_block :
      U₀ᴴ * A * U₀ = Matrix.diagonal (fun t ↦
        ((TrivSqZeroExt.inl (lam (e.symm t).1) +
          TrivSqZeroExt.inr (lamInf (e.symm t).1 (e.symm t).2) : ℝ[ε]) : ℍ[ℝ[ε]])) := by
    rw [hU₀_diag]
    congr 1
    funext t
    rw [← hd_t t]
  have heig : ∀ (i : Fin r) (j : Fin (k i)),
      IsDualQuatEigenpair A (fun t ↦ U₀ t (e ⟨i, j⟩))
        (TrivSqZeroExt.inl (lam i) + TrivSqZeroExt.inr (lamInf i j)) := by
    intro i j
    have hpair := Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal
      hU₀_unit hU₀_diag (e ⟨i, j⟩)
    rw [isDualQuatEigenpair_def, ← hd_e ⟨i, j⟩]
    exact hpair
  have hcard : ∀ i : Fin r,
      k i = (Finset.univ.filter fun t : Fin n ↦ (d t).fst = lam i).card := by
    intro i
    have hbij : (Finset.univ : Finset (Fin (k i))).card =
        (Finset.univ.filter fun t : Fin n ↦ (d t).fst = lam i).card := by
      refine Finset.card_bij (fun j _ ↦ e ⟨i, j⟩) ?_ ?_ ?_
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst_e ⟨i, j⟩⟩
      · intro j₁ _ j₂ _ hEq
        have hp : (⟨i, j₁⟩ : Σ a : Fin r, Fin (k a)) = ⟨i, j₂⟩ := e.injective hEq
        exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
      · intro t ht
        have hfst_t : (d t).fst = lam i := (Finset.mem_filter.mp ht).2
        have hlam_eq : lam (e.symm t).1 = lam i := by
          rw [hd_t t] at hfst_t
          simpa using hfst_t
        have hi_eq : (e.symm t).1 = i := hlam_anti.injective hlam_eq
        cases hst : e.symm t with
        | mk i' j' =>
          simp only [hst] at hi_eq
          subst hi_eq
          refine ⟨j', Finset.mem_univ j', ?_⟩
          rw [← hst, Equiv.apply_symm_apply]
    simpa using hbij
  exact ⟨r, k, lam, lamInf, e, ⟨U₀, hU₀_unit⟩, hk_pos, hk_sum, hlam_anti, hlamInf_anti,
    he_ord, hdiag_block, heig, hcard⟩

/-! ### Theorem 4.2 (``): Complete Spectral & Definiteness Characterization -/

/-- Complete spectral characterization of a dual quaternion Hermitian matrix `A`:
1. Every right eigenvalue of `A` is a dual number belonging to the range of
   `hermitianEigenvalues A hA`.
2. There exist `n` orthonormal appreciable eigenvectors associated with `hermitianEigenvalues A hA`.
3. `A` is positive semidefinite iff all `n` eigenvalues are nonnegative in `DualNumber.leLex`.
4. `A` is positive definite iff all `n` eigenvalues are appreciable and strictly positive in
   `DualNumber.ltLex`. -/
theorem thm_4_4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    (∀ (x : Fin n → ℍ[ℝ[ε]]) (μ : ℍ[ℝ[ε]]),
      Matrix.IsDualQuatRightEigenpair A x μ →
        IsDualNumberDQ μ ∧ μ ∈ Set.range (fun i ↦ (hermitianEigenvalues A hA i : ℍ[ℝ[ε]]))) ∧
    (∃ u : Fin n → Fin n → ℍ[ℝ[ε]],
      (∀ i j : Fin n, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i : Fin n, IsDualQuatEigenpair A (u i) (hermitianEigenvalues A hA i))) ∧
    (IsDualQuatPosSemidef A ↔ ∀ i : Fin n, DualNumber.leLex 0 (hermitianEigenvalues A hA i)) ∧
    (IsDualQuatPosDef A ↔
      ∀ i : Fin n,
        IsAppreciableDual (hermitianEigenvalues A hA i) ∧
          DualNumber.ltLex 0 (hermitianEigenvalues A hA i)) := by
  let d : Fin n → ℝ[ε] := hermitianEigenvalues A hA
  obtain ⟨U, hU_unit, hU_diag⟩ := exists_unitary_diagonal_hermitianEigenvalues A hA
  have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU_unit).1
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU_unit).2
  have hUstar_unit : Uᴴ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := Unitary.star_mem hU_unit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x μ hpair
    obtain ⟨hx_app, hAx⟩ := (Matrix.isDualQuatRightEigenpair_def A x μ).mp hpair
    have hx_vec : IsAppreciableVec x := by
      rw [isAppreciableVec_def, vecSt_def]
      simpa only [dqSt_def] using hx_app
    let y : Fin n → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
    have hy_app : IsAppreciableVec y := isAppreciableVec_mulVec_of_unitary hUstar_unit hx_vec
    obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_iff y).mp hy_app
    have hDy : Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) *ᵥ y = fun i ↦ y i * μ := by
      calc
        Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) *ᵥ y
            = (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ x) := by rw [hU_diag]
        _ = Uᴴ *ᵥ (A *ᵥ ((U * Uᴴ) *ᵥ x)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ (A *ᵥ x) := by rw [hUR, Matrix.one_mulVec]
        _ = Uᴴ *ᵥ (fun k ↦ x k * μ) := by rw [hAx]
        _ = fun i ↦ y i * μ := mulVec_mul_right_dq Uᴴ x μ
    have hi₀_eq : (d i₀ : ℍ[ℝ[ε]]) * y i₀ = y i₀ * μ := by
      have h := congrFun hDy i₀
      simpa [Matrix.mulVec_diagonal] using h
    rw [coe_dualNumber_commute (d i₀) (y i₀)] at hi₀_eq
    have hμ_eq : (d i₀ : ℍ[ℝ[ε]]) = μ := by
      have h := congrArg (fun q ↦ dqInv (y i₀) * q) hi₀_eq
      simpa only [← mul_assoc, dqInv_mul_cancel hi₀, one_mul] using h
    exact ⟨(isDualNumberDQ_iff μ).mpr ⟨d i₀, hμ_eq.symm⟩, ⟨i₀, hμ_eq⟩⟩
  · refine ⟨fun i k ↦ U k i, ?_, ?_⟩
    · intro i j
      have hij := congrFun (congrFun hUL i) j
      simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
    · intro i
      rw [isDualQuatEigenpair_def]
      exact Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal
        hU_unit hU_diag i
  · rw [isDualQuatPosSemidef_def]
    constructor
    · rintro ⟨_, hpsd⟩ i
      let e : Fin n → ℍ[ℝ[ε]] := Pi.single i (1 : ℍ[ℝ[ε]])
      have hi := hpsd (U *ᵥ e)
      rw [dq_quadForm_re_of_unitary_diagonal hU_unit hU_diag] at hi
      have hsingle : Uᴴ *ᵥ (U *ᵥ e) = e := by
        rw [Matrix.mulVec_mulVec, hUL, Matrix.one_mulVec]
      rw [hsingle, Finset.sum_eq_single i] at hi
      · simpa [e] using hi
      · intro j _ hji
        simp [e, Pi.single_eq_of_ne hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro hd
      refine ⟨hA, fun x ↦ ?_⟩
      rw [dq_quadForm_re_of_unitary_diagonal hU_unit hU_diag]
      exact sum_nonneg_leLex Finset.univ _ fun i _ ↦
        mul_nonneg_leLex (hd i) (dq_star_mul_self_re_nonneg ((Uᴴ *ᵥ x) i))
  · rw [isDualQuatPosDef_iff]
    simp_rw [isAppreciable_and_zero_ltLex_iff]
    constructor
    · rintro ⟨_, hpd⟩ i
      let e : Fin n → ℍ[ℝ[ε]] := Pi.single i (1 : ℍ[ℝ[ε]])
      have he_app : IsAppreciableVec e := by
        rw [isAppreciableVec_iff]
        refine ⟨i, ?_⟩
        simp [e]
      have hUe_app : IsAppreciableVec (U *ᵥ e) :=
        isAppreciableVec_mulVec_of_unitary hU_unit he_app
      have hi := hpd (U *ᵥ e) hUe_app
      rw [dq_quadForm_re_of_unitary_diagonal hU_unit hU_diag] at hi
      have hsingle : Uᴴ *ᵥ (U *ᵥ e) = e := by
        rw [Matrix.mulVec_mulVec, hUL, Matrix.one_mulVec]
      rw [hsingle, Finset.sum_eq_single i] at hi
      · simpa [e] using hi
      · intro j _ hji
        simp [e, Pi.single_eq_of_ne hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro hd
      refine ⟨hA, fun x hx ↦ ?_⟩
      rw [dq_quadForm_re_of_unitary_diagonal hU_unit hU_diag]
      let y : Fin n → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
      have hy_app : IsAppreciableVec y := isAppreciableVec_mulVec_of_unitary hUstar_unit hx
      obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_iff y).mp hy_app
      rw [isAppreciableDQ_iff] at hi₀
      have hfst_sum :
          (∑ i : Fin n, d i * (star (y i) * y i).re).fst =
            ∑ i : Fin n, (d i).fst * Quaternion.normSq (dqSt (y i)) := by
        change TrivSqZeroExt.fstHom ℝ ℝ ℝ (∑ i : Fin n, d i * (star (y i) * y i).re) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (d i * (star (y i) * y i).re).fst = _
        rw [fst_mul, fst_re_dq_star_mul_self]
      change 0 < (∑ i : Fin n, d i * (star (y i) * y i).re).fst
      rw [hfst_sum]
      have hi₀_pos : 0 < Quaternion.normSq (dqSt (y i₀)) :=
        lt_of_le_of_ne Quaternion.normSq_nonneg
          (Ne.symm (mt Quaternion.normSq_eq_zero.mp hi₀))
      exact Finset.sum_pos'
        (fun i _ ↦ mul_nonneg (hd i).le Quaternion.normSq_nonneg)
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) hi₀_pos⟩

end Papers.arxiv_2111_12211
