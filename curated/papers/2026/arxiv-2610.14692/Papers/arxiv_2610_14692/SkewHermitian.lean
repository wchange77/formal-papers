module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, "Diagonalization
   of skew-Hermitian dual quaternion matrices and $\phi$-Hermitian dual quaternion matrices",
   arXiv:2610.14692, https://arxiv.org/abs/2610.14692. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14692.Preliminaries

/-!
# Unitary Diagonalization of Skew-Hermitian Dual Quaternion Matrices

This module formalizes Theorem 3.8 from Section 3 of Cailing Yao and Bingzhe Hou,
*Diagonalization of skew-Hermitian dual quaternion matrices and $\phi$-Hermitian dual quaternion
matrices* (`arXiv:2610.14692`).

## Main declarations

* `Papers.arxiv_2610_14692.exists_dualQuatUnitary_skewHermitian_diag`: every skew-Hermitian
  dual quaternion matrix $A \in \mathbb{DQ}^{n \times n}$ ($A^* = -A$) is unitarily equivalent
  ($W A W^* = \Sigma$) to a dual-purely-imaginary diagonal matrix
  $\Sigma = \mathrm{diag}(r_1 \boldsymbol{i} + R_{11}\boldsymbol{i}\varepsilon, \dots,
  r_r \boldsymbol{i} + R_{rk_r}\boldsymbol{i}\varepsilon)$ with $0 \le r_1 < \dots < r_r$,
  $R_{i1} \le \dots \le R_{ik_i}$, $\sum_{i=1}^r k_i = n$, and every diagonal entry of $\Sigma$
  is a right eigenvalue of $A$ (Theorem 3.8 ).
* `Papers.arxiv_2610_14692.skewHermitian_diag_isRightEigenpair`: explicit right-eigenpair
  witness $A (W^* e_m) = (W^* e_m) \Sigma_{mm}$ with appreciable eigenvector $W^* e_m$ for
  every diagonal entry of $\Sigma$ (Theorem 3.8 ).

## Source correspondence

* `DiagonalizationofskewHermitiandual.tex` (`arXiv:2610.14692`):
  - Theorem 3.8: `exists_dualQuatUnitary_skewHermitian_diag`,
    `skewHermitian_diag_isRightEigenpair`, proved via the six-step reduction
    $A \mapsto A_1 \mapsto A_2 \mapsto A_3 \mapsto A_4 \mapsto A_5 \mapsto \Sigma$.

## Formalization Notes

None.
-/

public section

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

namespace Papers.arxiv_2610_14692

/-! ### 1. Matrix embedding, block-diagonal, and perturbation helpers -/

section ReductionHelpers

private theorem quatDualMk_zero_mul {m k n : Type*} [Fintype k]
    (M : Matrix m k ℍ[ℝ]) (N : Matrix k n ℍ[ℝ]) :
    Matrix.quatDualMk M 0 * Matrix.quatDualMk N 0 = Matrix.quatDualMk (M * N) 0 := by
  apply Matrix.ext_quatDual <;> simp

private theorem quatDualMk_zero_conjTranspose {m n : Type*} (M : Matrix m n ℍ[ℝ]) :
    (Matrix.quatDualMk M 0)ᴴ = Matrix.quatDualMk Mᴴ 0 := by
  apply Matrix.ext_quatDual <;> simp

private theorem quatDualMk_zero_one {n : Type*} [DecidableEq n] :
    Matrix.quatDualMk (1 : Matrix n n ℍ[ℝ]) 0 = 1 := by
  apply Matrix.ext_quatDual <;> simp

private theorem quatDualMk_zero_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    Matrix.quatDualMk U 0 ∈ unitary (Matrix n n ℍ[ℝ[ε]]) := by
  rw [Unitary.mem_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, quatDualMk_zero_conjTranspose, quatDualMk_zero_mul,
    quatDualMk_zero_mul, ← Matrix.star_eq_conjTranspose, hU.1, hU.2, quatDualMk_zero_one]
  exact ⟨rfl, rfl⟩

private theorem quatDualMk_zero_conj_quatDualMk {n : Type*} [Fintype n]
    (U A₀ A₁ : Matrix n n ℍ[ℝ]) :
    Matrix.quatDualMk U 0 * Matrix.quatDualMk A₀ A₁ * (Matrix.quatDualMk U 0)ᴴ =
      Matrix.quatDualMk (U * A₀ * Uᴴ) (U * A₁ * Uᴴ) := by
  apply Matrix.ext_quatDual <;> simp

private theorem quatDualMk_one_mem_unitary_of_skew {n : Type*} [Fintype n] [DecidableEq n]
    {P₁ : Matrix n n ℍ[ℝ]} (hP₁ : P₁ᴴ = -P₁) :
    Matrix.quatDualMk 1 P₁ ∈ unitary (Matrix n n ℍ[ℝ[ε]]) := by
  rw [mem_unitary_dualQuat_iff]
  simp only [Matrix.quatDualFst_quatDualMk, Matrix.quatDualSnd_quatDualMk, one_mul, hP₁,
    Matrix.conjTranspose_neg, neg_neg]
  exact ⟨one_mem _, trivial⟩

private theorem quatDualMk_one_conj_quatDualMk {n : Type*} [Fintype n] [DecidableEq n]
    {P₁ : Matrix n n ℍ[ℝ]} (hP₁ : P₁ᴴ = -P₁) (A₀ A₁ : Matrix n n ℍ[ℝ]) :
    Matrix.quatDualMk 1 P₁ * Matrix.quatDualMk A₀ A₁ * (Matrix.quatDualMk 1 P₁)ᴴ =
      Matrix.quatDualMk A₀ (A₁ + P₁ * A₀ - A₀ * P₁) := by
  apply Matrix.ext_quatDual
  · simp
  · simp only [Matrix.quatDualSnd_mul, Matrix.quatDualFst_mul, Matrix.quatDualFst_quatDualMk,
      Matrix.quatDualSnd_quatDualMk, Matrix.quatDualFst_conjTranspose,
      Matrix.quatDualSnd_conjTranspose, Matrix.conjTranspose_one, one_mul, mul_one, hP₁,
      Matrix.mul_neg]
    abel

private theorem complexMatToQuat_mul {m k n : Type*} [Fintype k]
    (C : Matrix m k ℂ) (D : Matrix k n ℂ) :
    complexMatToQuat (C * D) = complexMatToQuat C * complexMatToQuat D := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [complexMatToQuat_apply, Matrix.mul_apply, map_sum, map_mul]

private theorem complexMatToQuat_conjTranspose {m n : Type*} (C : Matrix m n ℂ) :
    (complexMatToQuat C)ᴴ = complexMatToQuat Cᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.conjTranspose_apply, complexMatToQuat_apply, star_ofComplex]

private theorem complexMatToQuat_one {n : Type*} [DecidableEq n] :
    complexMatToQuat (1 : Matrix n n ℂ) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [complexMatToQuat_apply]
  · simp [complexMatToQuat_apply, hij]

private theorem complexMatToQuat_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    complexMatToQuat U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, complexMatToQuat_conjTranspose, ← complexMatToQuat_mul,
    ← complexMatToQuat_mul, ← Matrix.star_eq_conjTranspose, hU.1, hU.2, complexMatToQuat_one]
  exact ⟨rfl, rfl⟩

private theorem complexMatToQuat_mul_quatJ_smul {m k n : Type*} [Fintype k]
    (C : Matrix m k ℂ) (D : Matrix k n ℂ) :
    complexMatToQuat C * (quatJ • complexMatToQuat D) =
      quatJ • complexMatToQuat (C.map star * D) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, complexMatToQuat_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc Quaternion.ofComplex (C i l) * (quatJ * Quaternion.ofComplex (D l j))
      = (Quaternion.ofComplex (C i l) * quatJ) * Quaternion.ofComplex (D l j) := by
          rw [mul_assoc]
    _ = (quatJ * Quaternion.ofComplex (star (C i l))) * Quaternion.ofComplex (D l j) := by
          rw [ofComplex_mul_quatJ]
    _ = quatJ * (Quaternion.ofComplex (star (C i l)) * Quaternion.ofComplex (D l j)) := by
          rw [mul_assoc]

private theorem quatJ_smul_mul_complexMatToQuat {m k n : Type*} [Fintype k]
    (C : Matrix m k ℂ) (D : Matrix k n ℂ) :
    (quatJ • complexMatToQuat C) * complexMatToQuat D =
      quatJ • complexMatToQuat (C * D) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, complexMatToQuat_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [mul_assoc]

private theorem reindex_conjTranspose_dualQuat {m n : Type*} (e : m ≃ n)
    (A : Matrix m m ℍ[ℝ[ε]]) :
    (Matrix.reindex e e A)ᴴ = Matrix.reindex e e Aᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.conjTranspose_apply]

private theorem reindex_mul_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A B : Matrix m m ℍ[ℝ[ε]]) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e.symm]

private theorem reindex_conj_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (W A : Matrix m m ℍ[ℝ[ε]]) :
    Matrix.reindex e e W * Matrix.reindex e e A * (Matrix.reindex e e W)ᴴ =
      Matrix.reindex e e (W * A * Wᴴ) := by
  rw [reindex_conjTranspose_dualQuat, reindex_mul_reindex, reindex_mul_reindex]

private theorem reindex_mem_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {U : Matrix m m ℍ[ℝ[ε]]}
    (hU : U ∈ unitary (Matrix m m ℍ[ℝ[ε]])) :
    Matrix.reindex e e U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) := by
  have h1 : Matrix.reindex e e (1 : Matrix m m ℍ[ℝ[ε]]) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [Matrix.reindex_apply, Matrix.one_apply, hij]
  rw [Unitary.mem_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, reindex_conjTranspose_dualQuat, reindex_mul_reindex,
    reindex_mul_reindex, ← Matrix.star_eq_conjTranspose, hU.1, hU.2, h1]
  exact ⟨rfl, rfl⟩

private theorem blockDiagonal'_conjTranspose_dualQuat {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} (B : ∀ i, Matrix (α i) (α i) ℍ[ℝ[ε]]) :
    (Matrix.blockDiagonal' B)ᴴ = Matrix.blockDiagonal' (fun i ↦ (B i)ᴴ) := by
  refine Matrix.ext fun a b ↦ ?_
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hij,
      Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hij), star_zero]

private theorem blockDiagonal'_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (B : ∀ i, Matrix (α i) (α i) ℍ[ℝ[ε]])
    (hB : ∀ i, B i ∈ unitary (Matrix (α i) (α i) ℍ[ℝ[ε]])) :
    Matrix.blockDiagonal' B ∈ unitary (Matrix (Σ i, α i) (Σ i, α i) ℍ[ℝ[ε]]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, blockDiagonal'_conjTranspose_dualQuat,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  refine ⟨?_, ?_⟩
  · have h1 : (fun i ↦ (B i)ᴴ * B i) = fun _ ↦ (1 : Matrix _ _ ℍ[ℝ[ε]]) := by
      funext i
      have hi := (Unitary.mem_iff.mp (hB i)).1
      rwa [Matrix.star_eq_conjTranspose] at hi
    rw [h1]
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨i, x⟩
    rcases b with ⟨j, y⟩
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply]
    · have hne : (⟨i, x⟩ : Σ k, α k) ≠ ⟨j, y⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hij, hne]
  · have h2 : (fun i ↦ B i * (B i)ᴴ) = fun _ ↦ (1 : Matrix _ _ ℍ[ℝ[ε]]) := by
      funext i
      have hi := (Unitary.mem_iff.mp (hB i)).2
      rwa [Matrix.star_eq_conjTranspose] at hi
    rw [h2]
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨i, x⟩
    rcases b with ⟨j, y⟩
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply]
    · have hne : (⟨i, x⟩ : Σ k, α k) ≠ ⟨j, y⟩ := fun h ↦ hij (congrArg Sigma.fst h)
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hij, hne]

private theorem blockDiagonal'_conj_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (B M : ∀ i, Matrix (α i) (α i) ℍ[ℝ[ε]]) :
    Matrix.blockDiagonal' B * Matrix.blockDiagonal' M * (Matrix.blockDiagonal' B)ᴴ =
      Matrix.blockDiagonal' fun i ↦ B i * M i * (B i)ᴴ := by
  rw [blockDiagonal'_conjTranspose_dualQuat, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul]

end ReductionHelpers

/-! ### 2. Modular steps 4, 5, 6 for each primal-eigenvalue block
($A_3 \mapsto A_4 \mapsto A_5 \mapsto \Sigma$) -/

section SingleBlockReduction

/-- **Step 4(1) of Theorem 3.8**: When $r_0 \ne 0$, eliminate off-diagonal sub-blocks $E_{pq}$
($p \ne q$) of $E$ across distinct infinitesimal eigenvalues $\rho_1 < \dots < \rho_d$. -/
private theorem step4_subblock_offDiag_elim {m d : ℕ} {l : Fin d → ℕ}
    {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (ρVal : Fin d → ℝ)
    {E : Matrix (Fin m) (Fin m) ℂ} (hE : E.IsSymm)
    (e₂ : (Σ q : Fin d, Fin (l q)) ≃ Fin m) :
    ∃ (Qblk : unitary (Matrix (Σ q : Fin d, Fin (l q)) (Σ q : Fin d, Fin (l q)) ℍ[ℝ[ε]]))
      (Esub : ∀ q : Fin d, Matrix (Fin (l q)) (Fin (l q)) ℂ),
      (∀ q, (Esub q).IsSymm) ∧
      Qblk.1 * Matrix.quatDualMk
          (Matrix.diagImI (fun _ : Σ q : Fin d, Fin (l q) ↦ r₀))
          (Matrix.diagImI (fun a : Σ q : Fin d, Fin (l q) ↦ ρVal a.1) +
            quatJ • complexMatToQuat (Matrix.reindex e₂.symm e₂.symm E)) *
        Qblk.1ᴴ =
      Matrix.blockDiagonal' fun q : Fin d ↦
        Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (l q) ↦ r₀))
          (Matrix.diagImI (fun _ : Fin (l q) ↦ ρVal q) + quatJ • complexMatToQuat (Esub q)) := by
  let ι₂ := Σ q : Fin d, Fin (l q)
  let Eblk : Matrix ι₂ ι₂ ℂ := Matrix.reindex e₂.symm e₂.symm E
  have hEblk : Eblk.IsSymm := by
    refine Matrix.ext fun p q ↦ ?_
    simp only [Eblk, Matrix.transpose_apply, Matrix.reindex_apply, Equiv.symm_symm]
    exact hE.apply (e₂ p) (e₂ q)
  let Emat (p q : Fin d) : Matrix (Fin (l p)) (Fin (l q)) ℂ :=
    Matrix.of fun u v ↦ Eblk ⟨p, u⟩ ⟨q, v⟩
  have hEmat_symm : ∀ p q, (Emat p q)ᵀ = Emat q p := fun p q ↦ by
    refine Matrix.ext fun u v ↦ ?_
    simp only [Emat, Matrix.transpose_apply, Matrix.of_apply]
    exact (hEblk.apply ⟨p, v⟩ ⟨q, u⟩).symm
  let cQ : ℂ := ⟨0, (2 * r₀)⁻¹⟩
  have hcQ_star : star cQ = -cQ := by apply Complex.ext <;> simp [cQ]
  let Qsub (p q : Fin d) : Matrix (Fin (l p)) (Fin (l q)) ℍ[ℝ] :=
    if p = q then 0 else quatJ • complexMatToQuat (cQ • Emat p q)
  let Q₁ : Matrix ι₂ ι₂ ℍ[ℝ] := Matrix.of fun a b ↦ Qsub a.1 b.1 a.2 b.2
  have hQ₁_skew : Q₁ᴴ = -Q₁ := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨p, u⟩
    rcases b with ⟨q, v⟩
    simp only [Q₁, Qsub, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hqp : q ≠ p := Ne.symm hpq
      simp only [hpq, hqp, ↓reduceIte, Matrix.smul_apply, complexMatToQuat_apply, smul_eq_mul,
        map_mul, star_mul, star_quatJ, star_ofComplex, hcQ_star, map_neg]
      have hEuv : Emat q p v u = Emat p q u v := (congr_fun₂ (hEmat_symm p q) v u).symm
      rw [hEuv]
      have hcomm : Quaternion.ofComplex (Emat p q u v) * Quaternion.ofComplex cQ =
          Quaternion.ofComplex cQ * Quaternion.ofComplex (Emat p q u v) := by
        rw [← map_mul, ← map_mul, mul_comm]
      calc Quaternion.ofComplex (star (Emat p q u v)) * (-Quaternion.ofComplex cQ) * (-quatJ)
          = Quaternion.ofComplex (star (Emat p q u v)) * (Quaternion.ofComplex cQ * quatJ) := by
              simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
        _ = Quaternion.ofComplex (star (Emat p q u v)) *
              (quatJ * Quaternion.ofComplex (star cQ)) := by
              rw [ofComplex_mul_quatJ]
        _ = (Quaternion.ofComplex (star (Emat p q u v)) * quatJ) *
              (-Quaternion.ofComplex cQ) := by
              rw [hcQ_star, map_neg, mul_assoc]
        _ = (quatJ * Quaternion.ofComplex (Emat p q u v)) * (-Quaternion.ofComplex cQ) := by
              rw [ofComplex_mul_quatJ, star_star]
        _ = -(quatJ * (Quaternion.ofComplex cQ * Quaternion.ofComplex (Emat p q u v))) := by
              simp only [mul_neg, mul_assoc, hcomm]
  let A₃_fst : Matrix ι₂ ι₂ ℍ[ℝ] := Matrix.diagImI (fun _ ↦ r₀)
  let A₃_snd : Matrix ι₂ ι₂ ℍ[ℝ] :=
    Matrix.diagImI (fun a : ι₂ ↦ ρVal a.1) + (quatJ • complexMatToQuat Eblk)
  have hStep4_snd : A₃_snd + Q₁ * A₃_fst - A₃_fst * Q₁ =
      Matrix.blockDiagonal' fun q : Fin d ↦
        Matrix.diagImI (fun _ : Fin (l q) ↦ ρVal q) +
          (quatJ • complexMatToQuat (Emat q q)) := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨p, u⟩
    rcases b with ⟨q, v⟩
    have hQA : (Q₁ * A₃_fst) ⟨p, u⟩ ⟨q, v⟩ = Q₁ ⟨p, u⟩ ⟨q, v⟩ * (r₀ • quatI) := by
      simp only [A₃_fst, Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨q, v⟩]
      · ext <;> simp [Matrix.diagImI_apply] <;> ring
      · intro x _ hx; simp [Matrix.diagImI_apply, hx]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hAQ : (A₃_fst * Q₁) ⟨p, u⟩ ⟨q, v⟩ = (r₀ • quatI) * Q₁ ⟨p, u⟩ ⟨q, v⟩ := by
      simp only [A₃_fst, Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨p, u⟩]
      · ext <;> simp [Matrix.diagImI_apply]
      · intro x _ hx; simp [Matrix.diagImI_apply, Ne.symm hx]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    simp only [Matrix.add_apply, Matrix.sub_apply, hQA, hAQ]
    by_cases hpq : p = q
    · subst hpq
      simp only [Q₁, Qsub, ↓reduceIte, Matrix.of_apply, Matrix.blockDiagonal'_apply_eq, A₃_snd,
        Matrix.add_apply, Matrix.smul_apply, complexMatToQuat_apply, smul_eq_mul, Emat]
      by_cases huv : u = v
      · subst huv
        simp [Matrix.diagImI_apply]
      · have hne : (⟨p, u⟩ : ι₂) ≠ ⟨p, v⟩ := fun h ↦ huv (heq_iff_eq.mp (Sigma.mk.inj h).2)
        simp [Matrix.diagImI_apply, huv, hne]
    · have hne : (⟨p, u⟩ : ι₂) ≠ ⟨q, v⟩ := fun h ↦ hpq (congrArg Sigma.fst h)
      simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hpq, A₃_snd, Matrix.add_apply,
        Matrix.diagImI_apply, hne, ↓reduceIte, zero_add, Matrix.smul_apply,
        complexMatToQuat_apply, smul_eq_mul, Q₁, Qsub, hpq, Emat, Matrix.of_apply, map_mul]
      have hI : Quaternion.ofComplex Complex.I = quatI := ofComplex_I
      have hcQ_val : Quaternion.ofComplex cQ = (2 * r₀)⁻¹ • quatI := by
        have hcQ : cQ = ((2 * r₀)⁻¹ : ℝ) • Complex.I := by apply Complex.ext <;> simp [cQ]
        rw [hcQ, map_smul, hI]
      have hterm1 :
          (quatJ * ((2 * r₀)⁻¹ • quatI * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩))) *
            (r₀ • quatI) =
          -((1 / 2 : ℝ) • (quatJ * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩))) := by
        have hcomm_E : Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩) * quatI =
            quatI * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩) := by
          rw [← hI, ← map_mul, ← map_mul, mul_comm]
        have hsc : r₀ * (2 * r₀)⁻¹ = (1 / 2 : ℝ) := by field_simp [hr₀]
        calc (quatJ * ((2 * r₀)⁻¹ • quatI * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩))) *
              (r₀ • quatI)
            = (r₀ * (2 * r₀)⁻¹) •
                (quatJ * (quatI * (Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩) * quatI))) := by
                simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
          _ = (1 / 2 : ℝ) •
                (quatJ * ((quatI * quatI) * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩))) := by
                rw [hsc, hcomm_E, mul_assoc quatI]
          _ = -((1 / 2 : ℝ) • (quatJ * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩))) := by
                simp [quatI_mul_quatI]
      have hterm2 :
          (r₀ • quatI) *
            (quatJ * ((2 * r₀)⁻¹ • quatI * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩))) =
          (1 / 2 : ℝ) • (quatJ * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩)) := by
        have hsc : (2 * r₀)⁻¹ * r₀ = (1 / 2 : ℝ) := by field_simp [hr₀]
        calc (r₀ • quatI) *
              (quatJ * ((2 * r₀)⁻¹ • quatI * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩)))
            = ((2 * r₀)⁻¹ * r₀) •
                (quatI * (quatJ * (quatI * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩)))) := by
                simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          _ = (1 / 2 : ℝ) •
                (((quatI * quatJ) * quatI) * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩)) := by
                rw [hsc, ← mul_assoc quatI quatJ, ← mul_assoc (quatI * quatJ)]
          _ = (1 / 2 : ℝ) • (quatJ * Quaternion.ofComplex (Eblk ⟨p, u⟩ ⟨q, v⟩)) := by
                simp [quatI_mul_quatJ, quatK_mul_quatI]
      rw [hcQ_val, hterm1, hterm2]
      have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      rw [sub_eq_add_neg, add_assoc, ← neg_add, ← add_smul, hhalf, one_smul, add_neg_cancel]
  refine ⟨⟨Matrix.quatDualMk 1 Q₁, quatDualMk_one_mem_unitary_of_skew hQ₁_skew⟩,
    fun q ↦ Emat q q, fun q ↦ hEmat_symm q q, ?_⟩
  change Matrix.quatDualMk 1 Q₁ * Matrix.quatDualMk A₃_fst A₃_snd *
      (Matrix.quatDualMk 1 Q₁)ᴴ = _
  rw [quatDualMk_one_conj_quatDualMk hQ₁_skew, hStep4_snd]
  refine Matrix.ext fun a b ↦ ?_
  rcases a with ⟨p, u⟩
  rcases b with ⟨q, v⟩
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.blockDiagonal'_apply_eq]
    apply Quaternion.dualNumberEquiv.injective
    by_cases huv : u = v
    · subst huv
      ext <;> simp [A₃_fst, Matrix.diagImI_apply]
    · have hne : (⟨p, u⟩ : ι₂) ≠ ⟨p, v⟩ := fun h ↦ huv (heq_iff_eq.mp (Sigma.mk.inj h).2)
      ext <;> simp [A₃_fst, Matrix.diagImI_apply, huv, hne]
  · have hne : (⟨p, u⟩ : ι₂) ≠ ⟨q, v⟩ := fun h ↦ hpq (congrArg Sigma.fst h)
    simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hpq, Matrix.quatDualMk_apply,
      Matrix.diagImI_apply, A₃_fst, hne, ↓reduceIte]
    rfl

/-- **Step 5 of Theorem 3.8**: Complex Autonne--Takagi diagonalization of each symmetric
diagonal sub-block $E_{qq}$ via Lemma 3.3. -/
private theorem step5_subblock_autonneTakagi {d : ℕ} {l : Fin d → ℕ}
    (r₀ : ℝ) (ρVal : Fin d → ℝ)
    {Esub : ∀ q : Fin d, Matrix (Fin (l q)) (Fin (l q)) ℂ} (hEsub : ∀ q, (Esub q).IsSymm) :
    ∃ (Zblk : unitary (Matrix (Σ q : Fin d, Fin (l q)) (Σ q : Fin d, Fin (l q)) ℍ[ℝ[ε]]))
      (θ : ∀ q : Fin d, Fin (l q) → ℝ),
      Zblk.1 *
          (Matrix.blockDiagonal' fun q : Fin d ↦
            Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (l q) ↦ r₀))
              (Matrix.diagImI (fun _ : Fin (l q) ↦ ρVal q) + quatJ • complexMatToQuat (Esub q))) *
        Zblk.1ᴴ =
      Matrix.diagonal fun a : Σ q : Fin d, Fin (l q) ↦
        Quaternion.dualNumberEquiv.symm
          (r₀ • quatI, ρVal a.1 • quatI + θ a.1 a.2 • quatJ) := by
  let ι₂ := Σ q : Fin d, Fin (l q)
  choose Zc θ _ hZ_diag using fun q ↦ exists_complexUnitary_autonneTakagi (hEsub q)
  let Zblock (q : Fin d) : Matrix (Fin (l q)) (Fin (l q)) ℍ[ℝ[ε]] :=
    Matrix.quatDualMk (complexMatToQuat (Zc q : Matrix (Fin (l q)) (Fin (l q)) ℂ)ᴴ) 0
  have hZblock_unit : ∀ q, Zblock q ∈ unitary (Matrix (Fin (l q)) (Fin (l q)) ℍ[ℝ[ε]]) := by
    intro q
    refine quatDualMk_zero_mem_unitary (complexMatToQuat_mem_unitary ?_)
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (Zc q).2
  refine ⟨⟨Matrix.blockDiagonal' Zblock, blockDiagonal'_mem_unitary Zblock hZblock_unit⟩, θ, ?_⟩
  rw [blockDiagonal'_conj_blockDiagonal']
  have hblock_eq : ∀ q : Fin d,
      Zblock q *
          Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (l q) ↦ r₀))
            (Matrix.diagImI (fun _ : Fin (l q) ↦ ρVal q) + quatJ • complexMatToQuat (Esub q)) *
          (Zblock q)ᴴ =
        Matrix.diagonal fun w : Fin (l q) ↦
          Quaternion.dualNumberEquiv.symm (r₀ • quatI, ρVal q • quatI + θ q w • quatJ) := by
    intro q
    dsimp only [Zblock]
    rw [quatDualMk_zero_conj_quatDualMk]
    have hZq_unit := (Zc q).2
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hZq_unit
    have hZq_map_mul :
        complexMatToQuat (Zc q : Matrix (Fin (l q)) (Fin (l q)) ℂ)ᴴ *
          (complexMatToQuat (Zc q : Matrix (Fin (l q)) (Fin (l q)) ℂ)ᴴ)ᴴ = 1 := by
      rw [complexMatToQuat_conjTranspose, Matrix.conjTranspose_conjTranspose,
        ← complexMatToQuat_mul, hZq_unit.1, complexMatToQuat_one]
    have hconj_scalar : ∀ (c : ℝ),
        complexMatToQuat (Zc q : Matrix _ _ ℂ)ᴴ *
          Matrix.diagImI (fun _ : Fin (l q) ↦ c) *
          (complexMatToQuat (Zc q : Matrix _ _ ℂ)ᴴ)ᴴ =
        Matrix.diagImI (fun _ : Fin (l q) ↦ c) := by
      intro c
      have hdiag_eq : Matrix.diagImI (fun _ : Fin (l q) ↦ c) =
          (c • quatI) • (1 : Matrix (Fin (l q)) (Fin (l q)) ℍ[ℝ]) := by
        refine Matrix.ext fun x y ↦ ?_
        by_cases hxy : x = y
        · subst hxy; ext <;> simp [Matrix.diagImI_apply]
        · simp [Matrix.diagImI_apply, hxy]
      have hcomm_c : ∀ X : Matrix (Fin (l q)) (Fin (l q)) ℂ,
          complexMatToQuat X * ((c • quatI) • (1 : Matrix _ _ ℍ[ℝ])) =
            (c • quatI) • complexMatToQuat X := by
        intro X
        refine Matrix.ext fun x y ↦ ?_
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, complexMatToQuat_apply]
        have hcI : c • quatI = Quaternion.ofComplex ((c : ℂ) * Complex.I) := by
          ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]
        rw [hcI, mul_one, ← map_mul, ← map_mul, mul_comm]
      rw [hdiag_eq, hcomm_c, Matrix.smul_mul, hZq_map_mul]
    have hconj_E :
        complexMatToQuat (Zc q : Matrix _ _ ℂ)ᴴ *
          (quatJ • complexMatToQuat (Esub q)) *
          (complexMatToQuat (Zc q : Matrix _ _ ℂ)ᴴ)ᴴ =
        quatJ • complexMatToQuat (Matrix.diagonal (fun w ↦ (θ q w : ℂ))) := by
      rw [complexMatToQuat_conjTranspose, Matrix.conjTranspose_conjTranspose,
        complexMatToQuat_mul_quatJ_smul, quatJ_smul_mul_complexMatToQuat]
      have hstar_eq : ∀ X : Matrix (Fin (l q)) (Fin (l q)) ℂ, X.map star = Xᴴᵀ := fun X ↦ by
        refine Matrix.ext fun x y ↦ ?_
        simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hstar_eq, Matrix.conjTranspose_conjTranspose, hZ_diag q]
    rw [Matrix.mul_add, Matrix.add_mul, hconj_scalar r₀, hconj_scalar (ρVal q), hconj_E]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv
      apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [Matrix.diagImI_apply]
    · apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [Matrix.diagImI_apply, huv]
  refine Matrix.ext fun a b ↦ ?_
  rcases a with ⟨p, u⟩
  rcases b with ⟨q, v⟩
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.blockDiagonal'_apply_eq, hblock_eq p]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (⟨p, u⟩ : ι₂) ≠ ⟨p, v⟩ := fun h ↦ huv (heq_iff_eq.mp (Sigma.mk.inj h).2)
      simp [huv, hne]
  · have hne : (⟨p, u⟩ : ι₂) ≠ ⟨q, v⟩ := fun h ↦ hpq (congrArg Sigma.fst h)
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ hpq, hne]

/-- **Step 6 of Theorem 3.8**: Diagonal unitary transformation $Y$ converting each diagonal entry
$r_0 \boldsymbol{i} + (\rho_q \boldsymbol{i} + \theta_{qu} \boldsymbol{j})\varepsilon$ ($r_0 \ne 0$)
into $r_0 \boldsymbol{i} + \rho_q \boldsymbol{i}\varepsilon$ via Lemma 3.6. -/
private theorem step6_subblock_dualComplex {d : ℕ} {l : Fin d → ℕ}
    {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (ρVal : Fin d → ℝ) (θ : ∀ q : Fin d, Fin (l q) → ℝ) :
    ∃ Yblk : unitary (Matrix (Σ q : Fin d, Fin (l q)) (Σ q : Fin d, Fin (l q)) ℍ[ℝ[ε]]),
      Yblk.1 *
          (Matrix.diagonal fun a : Σ q : Fin d, Fin (l q) ↦
            Quaternion.dualNumberEquiv.symm
              (r₀ • quatI, ρVal a.1 • quatI + θ a.1 a.2 • quatJ)) *
        Yblk.1ᴴ =
      Matrix.diagonal fun a : Σ q : Fin d, Fin (l q) ↦
        Quaternion.dualNumberEquiv.symm (r₀ • quatI, ρVal a.1 • quatI) := by
  let ι₂ := Σ q : Fin d, Fin (l q)
  choose y hy_unit hy_conj using fun a : ι₂ ↦
    exists_dualQuatUnitary_conj_eq_of_fst_ne_zero hr₀ (ρVal a.1) (θ a.1 a.2)
  let Yblk : Matrix ι₂ ι₂ ℍ[ℝ[ε]] := Matrix.diagonal y
  have hYblk_unit : Yblk ∈ unitary (Matrix ι₂ ι₂ ℍ[ℝ[ε]]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    refine ⟨?_, ?_⟩
    · refine Matrix.ext fun a b ↦ ?_
      by_cases hab : a = b
      · subst hab
        have ha := (Unitary.mem_iff.mp (hy_unit a)).1
        simp [Yblk, ha]
      · simp [Yblk, hab]
    · refine Matrix.ext fun a b ↦ ?_
      by_cases hab : a = b
      · subst hab
        have ha := (Unitary.mem_iff.mp (hy_unit a)).2
        simp [Yblk, ha]
      · simp [Yblk, hab]
  refine ⟨⟨Yblk, hYblk_unit⟩, ?_⟩
  refine Matrix.ext fun a b ↦ ?_
  by_cases hab : a = b
  · subst hab; simp [Yblk, hy_conj a]
  · simp [Yblk, hab]

/-- Diagonalization of a single primal-eigenvalue block
$r_0 I_m \boldsymbol{i} +
\mathrm{diag}(\rho_1 \boldsymbol{i}, \dots, \rho_m \boldsymbol{i})\varepsilon +
\boldsymbol{j} E \varepsilon$
with $r_0 \ge 0$, $\rho_1 \le \dots \le \rho_m$, and symmetric $E \in \mathbb{C}^{m \times m}$
(Steps 4, 5, and 6 of Theorem 3.8 ). -/
private theorem exists_block_skewHermitian_diag {m : ℕ} (r₀ : ℝ)
    (ρ : Fin m → ℝ) (hρ : Monotone ρ)
    {E : Matrix (Fin m) (Fin m) ℂ} (hE : E.IsSymm) :
    ∃ (W : unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])) (R : Fin m → ℝ),
      Monotone R ∧
      W.1 * Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
              (Matrix.diagImI ρ + (quatJ • complexMatToQuat E)) * W.1ᴴ =
        Matrix.diagonal (fun j ↦ Quaternion.dualNumberEquiv.symm (r₀ • quatI, R j • quatI)) := by
  by_cases hr₀_zero : r₀ = 0
  · subst hr₀_zero
    let S : Matrix (Fin m) (Fin m) ℍ[ℝ] :=
      Matrix.diagImI ρ + (quatJ • complexMatToQuat E)
    have hS : Sᴴ = -S := by
      have hJE : (quatJ • complexMatToQuat E)ᴴ = -(quatJ • complexMatToQuat E) :=
        (isSymm_iff_quatJ_smul_skewHermitian E).mp hE
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_diagImI, hJE, neg_add]
    obtain ⟨Q₀, R, hR_mono, _, hQ₀_diag⟩ :=
      Matrix.exists_quatUnitary_mul_mul_conjTranspose_eq_diagImI_monotone hS
    refine ⟨⟨Matrix.quatDualMk Q₀.1 0, quatDualMk_zero_mem_unitary Q₀.2⟩, R, hR_mono, ?_⟩
    have hzero : Matrix.diagImI (fun _ : Fin m ↦ (0 : ℝ)) = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; ext <;> simp [Matrix.diagImI_apply]
      · simp [Matrix.diagImI_apply, hij]
    rw [hzero]
    change Matrix.quatDualMk Q₀.1 0 * Matrix.quatDualMk 0 S * (Matrix.quatDualMk Q₀.1 0)ᴴ = _
    rw [quatDualMk_zero_conj_quatDualMk, mul_zero, zero_mul, hQ₀_diag]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [Matrix.diagImI_apply]
    · apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [Matrix.diagImI_apply, hij]
  · obtain ⟨d, l, ρVal, _, _, _, e₂, _, he₂_val⟩ :=
      Fin.exists_monotone_blockPartition hρ
    obtain ⟨Qblk, Esub, hEsub_symm, hStep4⟩ :=
      step4_subblock_offDiag_elim hr₀_zero ρVal hE e₂
    obtain ⟨Zblk, θ, hStep5⟩ := step5_subblock_autonneTakagi r₀ ρVal hEsub_symm
    obtain ⟨Yblk, hStep6⟩ := step6_subblock_dualComplex hr₀_zero ρVal θ
    let ι₂ := Σ q : Fin d, Fin (l q)
    let Wι : Matrix ι₂ ι₂ ℍ[ℝ[ε]] := Yblk.1 * Zblk.1 * Qblk.1
    have hWι_unit : Wι ∈ unitary (Matrix ι₂ ι₂ ℍ[ℝ[ε]]) :=
      mul_mem (mul_mem Yblk.2 Zblk.2) Qblk.2
    let W : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := Matrix.reindex e₂ e₂ Wι
    refine ⟨⟨W, reindex_mem_unitary e₂ hWι_unit⟩, ρ, hρ, ?_⟩
    have hA₃_re :
        Matrix.reindex e₂.symm e₂.symm
          (Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
            (Matrix.diagImI ρ + quatJ • complexMatToQuat E)) =
        Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
          (Matrix.diagImI (fun a : ι₂ ↦ ρVal a.1) +
            quatJ • complexMatToQuat (Matrix.reindex e₂.symm e₂.symm E)) := by
      apply Matrix.ext_quatDual
      · refine Matrix.ext fun a b ↦ ?_
        by_cases hab : a = b <;> simp [hab]
      · refine Matrix.ext fun a b ↦ ?_
        by_cases hab : a = b <;> simp [hab, he₂_val]
    have hWι_step :
        Wι *
            Matrix.reindex e₂.symm e₂.symm
              (Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
                (Matrix.diagImI ρ + quatJ • complexMatToQuat E)) *
            Wιᴴ =
          Matrix.diagonal fun a : ι₂ ↦
            Quaternion.dualNumberEquiv.symm (r₀ • quatI, ρVal a.1 • quatI) := by
      rw [hA₃_re]
      let M₀ := Matrix.quatDualMk (Matrix.diagImI (fun _ : ι₂ ↦ r₀))
        (Matrix.diagImI (fun a : ι₂ ↦ ρVal a.1) +
          quatJ • complexMatToQuat (Matrix.reindex e₂.symm e₂.symm E))
      calc (Yblk.1 * Zblk.1 * Qblk.1) * M₀ * (Yblk.1 * Zblk.1 * Qblk.1)ᴴ
          = Yblk.1 * (Zblk.1 * (Qblk.1 * M₀ * Qblk.1ᴴ) * Zblk.1ᴴ) * Yblk.1ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Yblk.1 * (Zblk.1 *
              (Matrix.blockDiagonal' fun q : Fin d ↦
                Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (l q) ↦ r₀))
                  (Matrix.diagImI (fun _ : Fin (l q) ↦ ρVal q) +
                    quatJ • complexMatToQuat (Esub q))) * Zblk.1ᴴ) * Yblk.1ᴴ := by
              rw [hStep4]
        _ = Yblk.1 *
              (Matrix.diagonal fun a : ι₂ ↦
                Quaternion.dualNumberEquiv.symm
                  (r₀ • quatI, ρVal a.1 • quatI + θ a.1 a.2 • quatJ)) * Yblk.1ᴴ := by
              rw [hStep5]
        _ = Matrix.diagonal fun a : ι₂ ↦
              Quaternion.dualNumberEquiv.symm (r₀ • quatI, ρVal a.1 • quatI) := hStep6
    have hA_orig :
        Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
          (Matrix.diagImI ρ + quatJ • complexMatToQuat E) =
        Matrix.reindex e₂ e₂ (Matrix.reindex e₂.symm e₂.symm
          (Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
            (Matrix.diagImI ρ + quatJ • complexMatToQuat E))) := by simp
    calc W * Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
              (Matrix.diagImI ρ + quatJ • complexMatToQuat E) * Wᴴ
        = Matrix.reindex e₂ e₂ Wι *
            Matrix.reindex e₂ e₂ (Matrix.reindex e₂.symm e₂.symm
              (Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
                (Matrix.diagImI ρ + quatJ • complexMatToQuat E))) *
            (Matrix.reindex e₂ e₂ Wι)ᴴ := by conv_lhs => rw [hA_orig]
      _ = Matrix.reindex e₂ e₂ (Wι * Matrix.reindex e₂.symm e₂.symm
            (Matrix.quatDualMk (Matrix.diagImI (fun _ ↦ r₀))
              (Matrix.diagImI ρ + quatJ • complexMatToQuat E)) * Wιᴴ) :=
            reindex_conj_reindex e₂ Wι _
      _ = Matrix.reindex e₂ e₂
            (Matrix.diagonal fun a : ι₂ ↦
              Quaternion.dualNumberEquiv.symm (r₀ • quatI, ρVal a.1 • quatI)) := by
            rw [hWι_step]
      _ = Matrix.diagonal (fun j ↦ Quaternion.dualNumberEquiv.symm (r₀ • quatI, ρ j • quatI)) := by
            refine Matrix.ext fun x y ↦ ?_
            by_cases hxy : x = y
            · subst hxy
              have hx_val := he₂_val (e₂.symm x)
              simp only [Equiv.apply_symm_apply] at hx_val
              simp [hx_val]
            · have hsymm : e₂.symm x ≠ e₂.symm y := e₂.symm.injective.ne hxy
              simp [hxy, hsymm]

end SingleBlockReduction

/-! ### 3. Modular steps 1, 2, 3 and Main Theorem 3.8 -/

section SkewHermitianDiagonalization

/-- **Step 2 of Theorem 3.8**: Eliminate off-diagonal blocks $C_{st}$ ($s \ne t$) of $A_1$ using
$P = I + P_1\varepsilon$, yielding diagonal blocks $M_{ss} + \boldsymbol{j}N_{ss}$ with $M_{ss}$
complex skew-Hermitian and $N_{ss}$ complex symmetric. -/
private theorem step2_offDiag_blockElim {r : ℕ} {k : Fin r → ℕ}
    {rVal : Fin r → ℝ} (hr_nonneg : ∀ s, 0 ≤ rVal s) (hr_strict : StrictMono rVal)
    {A₁ : Matrix (Σ s : Fin r, Fin (k s)) (Σ s : Fin r, Fin (k s)) ℍ[ℝ[ε]]}
    (hA₁_skew : A₁ᴴ = -A₁)
    (hA₁_fst : Matrix.quatDualFst A₁ =
      Matrix.diagImI (fun a : Σ s : Fin r, Fin (k s) ↦ rVal a.1)) :
    ∃ (Pblk : unitary (Matrix (Σ s : Fin r, Fin (k s)) (Σ s : Fin r, Fin (k s)) ℍ[ℝ[ε]]))
      (M N : ∀ s : Fin r, Matrix (Fin (k s)) (Fin (k s)) ℂ),
      (∀ s, (M s)ᴴ = -M s) ∧ (∀ s, (N s).IsSymm) ∧
      Pblk.1 * A₁ * Pblk.1ᴴ =
        Matrix.quatDualMk (Matrix.quatDualFst A₁)
          (Matrix.blockDiagonal' fun s : Fin r ↦
            complexMatToQuat (M s) + quatJ • complexMatToQuat (N s)) := by
  let ι := Σ s : Fin r, Fin (k s)
  let C (s t : Fin r) : Matrix (Fin (k s)) (Fin (k t)) ℍ[ℝ] :=
    Matrix.of fun i j ↦ Matrix.quatDualSnd A₁ ⟨s, i⟩ ⟨t, j⟩
  have hC_skew : ∀ s t, (C t s)ᴴ = -C s t := fun s t ↦ by
    refine Matrix.ext fun i j ↦ ?_
    have h1 : (Matrix.quatDualSnd A₁)ᴴ ⟨s, i⟩ ⟨t, j⟩ = (-Matrix.quatDualSnd A₁) ⟨s, i⟩ ⟨t, j⟩ := by
      rw [← Matrix.quatDualSnd_conjTranspose, hA₁_skew, Matrix.quatDualSnd_neg]
    simpa [C, Matrix.conjTranspose_apply] using h1
  let M (s t : Fin r) : Matrix (Fin (k s)) (Fin (k t)) ℂ := quatMatComplexFst (C s t)
  let N (s t : Fin r) : Matrix (Fin (k s)) (Fin (k t)) ℂ := quatMatComplexSnd (C s t)
  have hCMN : ∀ s t, C s t = complexMatToQuat (M s t) + quatJ • complexMatToQuat (N s t) :=
    fun s t ↦ eq_complexMatToQuat_add_quatJ_smul (C s t)
  have hM_skew : ∀ s t, (M t s)ᴴ = -M s t := fun s t ↦ by
    refine Matrix.ext fun i j ↦ ?_
    have hji := congr_fun₂ (hC_skew s t) i j
    simp only [M, quatMatComplexFst_apply, Matrix.conjTranspose_apply, Matrix.neg_apply,
      Quaternion.cFst_def] at hji ⊢
    have hre := congrArg QuaternionAlgebra.re hji
    have himI := congrArg QuaternionAlgebra.imI hji
    simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imI_neg] at hre himI
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re, Complex.neg_re]; linarith
    · simp only [Complex.star_def, Complex.conj_im, Complex.neg_im]; linarith
  have hN_symm : ∀ s t, (N t s)ᵀ = N s t := fun s t ↦ by
    refine Matrix.ext fun i j ↦ ?_
    have hji := congr_fun₂ (hC_skew s t) i j
    simp only [N, quatMatComplexSnd_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Matrix.neg_apply, Quaternion.cSnd_def] at hji ⊢
    have himJ := congrArg QuaternionAlgebra.imJ hji
    have himK := congrArg QuaternionAlgebra.imK hji
    simp only [QuaternionAlgebra.imJ_star, QuaternionAlgebra.imJ_neg,
      QuaternionAlgebra.imK_star, QuaternionAlgebra.imK_neg] at himJ himK
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]; linarith
    · simp only [Complex.star_def, Complex.conj_im]; linarith
  let Psub (s t : Fin r) : Matrix (Fin (k s)) (Fin (k t)) ℍ[ℝ] :=
    if s = t then 0
    else
      complexMatToQuat ((⟨0, (rVal t - rVal s)⁻¹⟩ : ℂ) • M s t) +
        quatJ • complexMatToQuat ((⟨0, (rVal s + rVal t)⁻¹⟩ : ℂ) • N s t)
  let P₁ : Matrix ι ι ℍ[ℝ] := Matrix.of fun a b ↦ Psub a.1 b.1 a.2 b.2
  have hP₁_skew : P₁ᴴ = -P₁ := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨s, i⟩
    rcases b with ⟨t, j⟩
    simp only [P₁, Psub, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases hst : s = t
    · subst hst; simp
    · have hts : t ≠ s := Ne.symm hst
      simp only [hst, hts, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        complexMatToQuat_apply, smul_eq_mul, map_mul, star_add, star_mul, star_quatJ,
        star_ofComplex]
      have hMji : star (M t s j i) = -M s t i j := by
        simpa [Matrix.conjTranspose_apply] using congr_fun₂ (hM_skew s t) i j
      have hNji : N t s j i = N s t i j := congr_fun₂ (hN_symm s t) i j
      have hc1 : star (⟨0, (rVal s - rVal t)⁻¹⟩ : ℂ) = ⟨0, (rVal t - rVal s)⁻¹⟩ := by
        apply Complex.ext <;> simp [neg_inv, neg_sub]
      have hc2 : star (⟨0, (rVal t + rVal s)⁻¹⟩ : ℂ) = -⟨0, (rVal s + rVal t)⁻¹⟩ := by
        apply Complex.ext <;> simp [add_comm]
      have hc2' : star (⟨0, (rVal s + rVal t)⁻¹⟩ : ℂ) = -⟨0, (rVal s + rVal t)⁻¹⟩ := by
        apply Complex.ext <;> simp
      rw [hMji, hNji, hc1, hc2, map_neg, map_neg]
      have hcommM : Quaternion.ofComplex (M s t i j) *
          Quaternion.ofComplex ⟨0, (rVal t - rVal s)⁻¹⟩ =
          Quaternion.ofComplex ⟨0, (rVal t - rVal s)⁻¹⟩ *
          Quaternion.ofComplex (M s t i j) := by
        rw [← map_mul, ← map_mul, mul_comm]
      have hcomm : Quaternion.ofComplex (N s t i j) *
          Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩ =
          Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩ *
          Quaternion.ofComplex (N s t i j) := by
        rw [← map_mul, ← map_mul, mul_comm]
      have hterm2 :
          Quaternion.ofComplex (star (N s t i j)) *
              (-Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩) * (-quatJ) =
            -(quatJ * (Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩ *
              Quaternion.ofComplex (N s t i j))) := by
        calc Quaternion.ofComplex (star (N s t i j)) *
                (-Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩) * (-quatJ)
            = (Quaternion.ofComplex (star (N s t i j)) *
                Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩) * quatJ := by
                simp only [mul_neg, neg_mul, neg_neg]
          _ = Quaternion.ofComplex (star (N s t i j)) *
                (Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩ * quatJ) := by
                rw [mul_assoc]
          _ = Quaternion.ofComplex (star (N s t i j)) *
                (quatJ * Quaternion.ofComplex (star ⟨0, (rVal s + rVal t)⁻¹⟩)) := by
                rw [ofComplex_mul_quatJ]
          _ = (Quaternion.ofComplex (star (N s t i j)) * quatJ) *
                Quaternion.ofComplex (-⟨0, (rVal s + rVal t)⁻¹⟩) := by
                rw [mul_assoc, hc2']
          _ = (quatJ * Quaternion.ofComplex (N s t i j)) *
                (-Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩) := by
                rw [ofComplex_mul_quatJ, star_star, map_neg]
          _ = -(quatJ * (Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩ *
                Quaternion.ofComplex (N s t i j))) := by
                simp only [mul_neg, mul_assoc, hcomm]
      rw [neg_mul, hcommM, hterm2]
      abel
  have hStep2_snd : Matrix.quatDualSnd A₁ + P₁ * Matrix.quatDualFst A₁ -
      Matrix.quatDualFst A₁ * P₁ =
      Matrix.blockDiagonal' fun s : Fin r ↦
        complexMatToQuat (M s s) + quatJ • complexMatToQuat (N s s) := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨s, i⟩
    rcases b with ⟨t, j⟩
    have hPA : (P₁ * Matrix.quatDualFst A₁) ⟨s, i⟩ ⟨t, j⟩ =
        P₁ ⟨s, i⟩ ⟨t, j⟩ * (rVal t • quatI) := by
      rw [hA₁_fst]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨t, j⟩]
      · ext <;> simp <;> ring
      · intro x _ hx
        have hx' : x ≠ ⟨t, j⟩ := hx
        simp [hx']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have hAP : (Matrix.quatDualFst A₁ * P₁) ⟨s, i⟩ ⟨t, j⟩ =
        (rVal s • quatI) * P₁ ⟨s, i⟩ ⟨t, j⟩ := by
      rw [hA₁_fst]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨s, i⟩]
      · ext <;> simp
      · intro x _ hx
        have hx' : ⟨s, i⟩ ≠ x := Ne.symm hx
        simp [hx']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    simp only [Matrix.add_apply, Matrix.sub_apply, hPA, hAP]
    by_cases hst : s = t
    · subst hst
      have hCij : Matrix.quatDualSnd A₁ ⟨s, i⟩ ⟨s, j⟩ = C s s i j := rfl
      rw [hCij, hCMN s s]
      simp [P₁, Psub]
    · have hCij : Matrix.quatDualSnd A₁ ⟨s, i⟩ ⟨t, j⟩ = C s t i j := rfl
      rw [hCij, hCMN s t]
      have hdiff : rVal t - rVal s ≠ 0 := sub_ne_zero.mpr (hr_strict.injective.ne (Ne.symm hst))
      have hsum_pos : 0 < rVal s + rVal t := by
        rcases lt_or_gt_of_ne hst with hlt | hgt
        · linarith [hr_nonneg s, hr_strict hlt]
        · linarith [hr_nonneg t, hr_strict hgt]
      have hsum : rVal s + rVal t ≠ 0 := ne_of_gt hsum_pos
      simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hst, P₁, Psub, hst, ↓reduceIte,
        Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, complexMatToQuat_apply, smul_eq_mul,
        map_mul]
      have hI : Quaternion.ofComplex Complex.I = quatI := ofComplex_I
      have hcM : Quaternion.ofComplex ⟨0, (rVal t - rVal s)⁻¹⟩ = (rVal t - rVal s)⁻¹ • quatI := by
        ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]
      have hcN : Quaternion.ofComplex ⟨0, (rVal s + rVal t)⁻¹⟩ = (rVal s + rVal t)⁻¹ • quatI := by
        ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]
      have hcomm_M : Quaternion.ofComplex (M s t i j) * quatI =
          quatI * Quaternion.ofComplex (M s t i j) := by
        rw [← hI, ← map_mul, ← map_mul, mul_comm]
      rw [hcM, hcN]
      have hM_part :
          ((rVal t - rVal s)⁻¹ • quatI * Quaternion.ofComplex (M s t i j)) * (rVal t • quatI) -
            (rVal s • quatI) * ((rVal t - rVal s)⁻¹ • quatI * Quaternion.ofComplex (M s t i j)) =
          -Quaternion.ofComplex (M s t i j) := by
        have hsc1 : rVal t * (rVal t - rVal s)⁻¹ - (rVal t - rVal s)⁻¹ * rVal s = 1 := by
          field_simp [hdiff]
        calc ((rVal t - rVal s)⁻¹ • quatI * Quaternion.ofComplex (M s t i j)) * (rVal t • quatI) -
              (rVal s • quatI) * ((rVal t - rVal s)⁻¹ • quatI * Quaternion.ofComplex (M s t i j))
            = (rVal t * (rVal t - rVal s)⁻¹) •
                ((quatI * quatI) * Quaternion.ofComplex (M s t i j)) -
              ((rVal t - rVal s)⁻¹ * rVal s) •
                ((quatI * quatI) * Quaternion.ofComplex (M s t i j)) := by
                simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
                rw [hcomm_M]
          _ = (rVal t * (rVal t - rVal s)⁻¹ - (rVal t - rVal s)⁻¹ * rVal s) •
                (-Quaternion.ofComplex (M s t i j)) := by
                rw [← sub_smul, quatI_mul_quatI, neg_one_mul]
          _ = -Quaternion.ofComplex (M s t i j) := by rw [hsc1, one_smul]
      have hN_part :
          (quatJ * ((rVal s + rVal t)⁻¹ • quatI * Quaternion.ofComplex (N s t i j))) *
              (rVal t • quatI) -
            (rVal s • quatI) *
              (quatJ * ((rVal s + rVal t)⁻¹ • quatI * Quaternion.ofComplex (N s t i j))) =
          -(quatJ * Quaternion.ofComplex (N s t i j)) := by
        have hcomm_N : Quaternion.ofComplex (N s t i j) * quatI =
            quatI * Quaternion.ofComplex (N s t i j) := by
          rw [← hI, ← map_mul, ← map_mul, mul_comm]
        have hsc2 : -(rVal t * (rVal s + rVal t)⁻¹) - (rVal s + rVal t)⁻¹ * rVal s = -1 := by
          field_simp [hsum]
          ring
        calc (quatJ * ((rVal s + rVal t)⁻¹ • quatI * Quaternion.ofComplex (N s t i j))) *
                (rVal t • quatI) -
              (rVal s • quatI) *
                (quatJ * ((rVal s + rVal t)⁻¹ • quatI * Quaternion.ofComplex (N s t i j)))
            = (rVal t * (rVal s + rVal t)⁻¹) •
                (quatJ * ((quatI * quatI) * Quaternion.ofComplex (N s t i j))) -
              ((rVal s + rVal t)⁻¹ * rVal s) •
                (((quatI * quatJ) * quatI) * Quaternion.ofComplex (N s t i j)) := by
                simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
                rw [hcomm_N]
          _ = (-(rVal t * (rVal s + rVal t)⁻¹) - (rVal s + rVal t)⁻¹ * rVal s) •
                (quatJ * Quaternion.ofComplex (N s t i j)) := by
                simp only [quatI_mul_quatI, neg_one_mul, mul_neg, smul_neg, quatI_mul_quatJ,
                  quatK_mul_quatI, ← neg_smul, ← sub_smul]
          _ = -(quatJ * Quaternion.ofComplex (N s t i j)) := by
                rw [hsc2, neg_one_smul]
      have hrearr :
          Quaternion.ofComplex (M s t i j) + quatJ * Quaternion.ofComplex (N s t i j) +
            ((rVal t - rVal s)⁻¹ • quatI * Quaternion.ofComplex (M s t i j) +
                quatJ * ((rVal s + rVal t)⁻¹ • quatI * Quaternion.ofComplex (N s t i j))) *
              (rVal t • quatI) -
            (rVal s • quatI) *
              ((rVal t - rVal s)⁻¹ • quatI * Quaternion.ofComplex (M s t i j) +
                quatJ * ((rVal s + rVal t)⁻¹ • quatI * Quaternion.ofComplex (N s t i j))) =
          (Quaternion.ofComplex (M s t i j) +
              (((rVal t - rVal s)⁻¹ • quatI * Quaternion.ofComplex (M s t i j)) * (rVal t • quatI) -
                (rVal s • quatI) *
                  ((rVal t - rVal s)⁻¹ • quatI * Quaternion.ofComplex (M s t i j)))) +
            (quatJ * Quaternion.ofComplex (N s t i j) +
              ((quatJ * ((rVal s + rVal t)⁻¹ • quatI * Quaternion.ofComplex (N s t i j))) *
                  (rVal t • quatI) -
                (rVal s • quatI) *
                  (quatJ * ((rVal s + rVal t)⁻¹ • quatI * Quaternion.ofComplex (N s t i j))))) := by
        simp only [add_mul, mul_add]
        abel
      rw [hrearr, hM_part, hN_part, add_neg_cancel, add_neg_cancel, add_zero]
  refine ⟨⟨Matrix.quatDualMk 1 P₁, quatDualMk_one_mem_unitary_of_skew hP₁_skew⟩,
    fun s ↦ M s s, fun s ↦ N s s, fun s ↦ hM_skew s s, fun s ↦ hN_symm s s, ?_⟩
  have hA₁_eq : A₁ = Matrix.quatDualMk (Matrix.quatDualFst A₁) (Matrix.quatDualSnd A₁) :=
    (Matrix.quatDualMk_quatDualFst_quatDualSnd A₁).symm
  change Matrix.quatDualMk 1 P₁ * A₁ * (Matrix.quatDualMk 1 P₁)ᴴ = _
  conv_lhs => arg 1; arg 2; rw [hA₁_eq]
  rw [quatDualMk_one_conj_quatDualMk hP₁_skew, hStep2_snd]

/-- **Step 3 of Theorem 3.8**: Diagonalize each complex skew-Hermitian block $M_{ss}$ with
nondecreasing infinitesimal eigenvalues $\rho_{s1} \le \dots \le \rho_{sk_s}$, transforming
$N_{ss}$ into symmetric $E^{(s)} = (V_{ss}^*)^T N_{ss} V_{ss}^*$. -/
private theorem step3_complex_skewDiag {r : ℕ} {k : Fin r → ℕ} (rVal : Fin r → ℝ)
    {M N : ∀ s : Fin r, Matrix (Fin (k s)) (Fin (k s)) ℂ}
    (hM : ∀ s, (M s)ᴴ = -M s) (hN : ∀ s, (N s).IsSymm) :
    ∃ (Vblk : unitary (Matrix (Σ s : Fin r, Fin (k s)) (Σ s : Fin r, Fin (k s)) ℍ[ℝ[ε]]))
      (ρ : ∀ s : Fin r, Fin (k s) → ℝ)
      (E : ∀ s : Fin r, Matrix (Fin (k s)) (Fin (k s)) ℂ),
      (∀ s, Monotone (ρ s)) ∧ (∀ s, (E s).IsSymm) ∧
      Vblk.1 *
          Matrix.quatDualMk (Matrix.diagImI (fun a : Σ s : Fin r, Fin (k s) ↦ rVal a.1))
            (Matrix.blockDiagonal' fun s : Fin r ↦
              complexMatToQuat (M s) + quatJ • complexMatToQuat (N s)) *
        Vblk.1ᴴ =
      Matrix.blockDiagonal' fun s : Fin r ↦
        Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (k s) ↦ rVal s))
          (Matrix.diagImI (ρ s) + quatJ • complexMatToQuat (E s)) := by
  let ι := Σ s : Fin r, Fin (k s)
  choose Vc ρ hρ_mono hV_diag using fun s : Fin r ↦
    Matrix.exists_unitaryGroup_mul_mul_conjTranspose_eq_diagonal_I_monotone (hM s)
  let E (s : Fin r) : Matrix (Fin (k s)) (Fin (k s)) ℂ :=
    ((Vc s : Matrix (Fin (k s)) (Fin (k s)) ℂ)ᴴ)ᵀ * N s *
      (Vc s : Matrix (Fin (k s)) (Fin (k s)) ℂ)ᴴ
  have hE_symm : ∀ s : Fin r, (E s).IsSymm := fun s ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hN s).eq, ← Matrix.mul_assoc]
  let Vblock (s : Fin r) : Matrix (Fin (k s)) (Fin (k s)) ℍ[ℝ[ε]] :=
    Matrix.quatDualMk (complexMatToQuat (Vc s : Matrix (Fin (k s)) (Fin (k s)) ℂ)) 0
  have hVblock_unit : ∀ s, Vblock s ∈ unitary (Matrix (Fin (k s)) (Fin (k s)) ℍ[ℝ[ε]]) := fun s ↦
    quatDualMk_zero_mem_unitary (complexMatToQuat_mem_unitary (Vc s).2)
  refine ⟨⟨Matrix.blockDiagonal' Vblock, blockDiagonal'_mem_unitary Vblock hVblock_unit⟩,
    ρ, E, hρ_mono, hE_symm, ?_⟩
  have hLHS_blk :
      Matrix.quatDualMk (Matrix.diagImI (fun a : ι ↦ rVal a.1))
        (Matrix.blockDiagonal' fun s : Fin r ↦
          complexMatToQuat (M s) + quatJ • complexMatToQuat (N s)) =
      Matrix.blockDiagonal' fun s : Fin r ↦
        Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (k s) ↦ rVal s))
          (complexMatToQuat (M s) + quatJ • complexMatToQuat (N s)) := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨s, i⟩
    rcases b with ⟨t, j⟩
    by_cases hst : s = t
    · subst hst
      simp only [Matrix.blockDiagonal'_apply_eq]
      apply Quaternion.dualNumberEquiv.injective
      by_cases hij : i = j
      · subst hij
        ext <;> simp
      · have hne : (⟨s, i⟩ : ι) ≠ ⟨s, j⟩ := fun h ↦ hij (by cases h; rfl)
        ext <;> simp [hne, hij]
    · have hne : (⟨s, i⟩ : ι) ≠ ⟨t, j⟩ := fun h ↦ hst (by cases h; rfl)
      simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hst, Matrix.quatDualMk_apply,
        Matrix.diagImI_apply, hne, ↓reduceIte]
      rfl
  rw [hLHS_blk, blockDiagonal'_conj_blockDiagonal']
  have hblock_eq : ∀ s : Fin r,
      Vblock s *
          Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (k s) ↦ rVal s))
            (complexMatToQuat (M s) + quatJ • complexMatToQuat (N s)) *
          (Vblock s)ᴴ =
        Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (k s) ↦ rVal s))
          (Matrix.diagImI (ρ s) + quatJ • complexMatToQuat (E s)) := by
    intro s
    dsimp only [Vblock]
    rw [quatDualMk_zero_conj_quatDualMk]
    have hVs_unit := (Vc s).2
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hVs_unit
    have hVs_map_mul :
        complexMatToQuat (Vc s : Matrix (Fin (k s)) (Fin (k s)) ℂ) *
          (complexMatToQuat (Vc s : Matrix (Fin (k s)) (Fin (k s)) ℂ))ᴴ = 1 := by
      rw [complexMatToQuat_conjTranspose, ← complexMatToQuat_mul, hVs_unit.2,
        complexMatToQuat_one]
    have hconj_scalar :
        complexMatToQuat (Vc s : Matrix _ _ ℂ) *
          Matrix.diagImI (fun _ : Fin (k s) ↦ rVal s) *
          (complexMatToQuat (Vc s : Matrix _ _ ℂ))ᴴ =
        Matrix.diagImI (fun _ : Fin (k s) ↦ rVal s) := by
      have hdiag_eq : Matrix.diagImI (fun _ : Fin (k s) ↦ rVal s) =
          (rVal s • quatI) • (1 : Matrix (Fin (k s)) (Fin (k s)) ℍ[ℝ]) := by
        refine Matrix.ext fun x y ↦ ?_
        by_cases hxy : x = y
        · subst hxy; ext <;> simp [Matrix.diagImI_apply]
        · simp [Matrix.diagImI_apply, hxy]
      have hcomm_c : ∀ X : Matrix (Fin (k s)) (Fin (k s)) ℂ,
          complexMatToQuat X * ((rVal s • quatI) • (1 : Matrix _ _ ℍ[ℝ])) =
            (rVal s • quatI) • complexMatToQuat X := by
        intro X
        refine Matrix.ext fun x y ↦ ?_
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, complexMatToQuat_apply]
        have hcI : rVal s • quatI = Quaternion.ofComplex ((rVal s : ℂ) * Complex.I) := by
          ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]
        rw [hcI, mul_one, ← map_mul, ← map_mul, mul_comm]
      rw [hdiag_eq, hcomm_c, Matrix.smul_mul, hVs_map_mul]
    have hconj_M :
        complexMatToQuat (Vc s : Matrix _ _ ℂ) *
          complexMatToQuat (M s) *
          (complexMatToQuat (Vc s : Matrix _ _ ℂ))ᴴ =
        Matrix.diagImI (ρ s) := by
      rw [complexMatToQuat_conjTranspose, ← complexMatToQuat_mul, ← complexMatToQuat_mul,
        hV_diag s]
      refine Matrix.ext fun x y ↦ ?_
      by_cases hxy : x = y
      · subst hxy
        simp only [complexMatToQuat_apply, Matrix.diagonal_apply_eq, map_mul]
        ext <;> simp
      · simp [hxy]
    have hconj_N :
        complexMatToQuat (Vc s : Matrix _ _ ℂ) *
          (quatJ • complexMatToQuat (N s)) *
          (complexMatToQuat (Vc s : Matrix _ _ ℂ))ᴴ =
        quatJ • complexMatToQuat (E s) := by
      rw [complexMatToQuat_conjTranspose, complexMatToQuat_mul_quatJ_smul,
        quatJ_smul_mul_complexMatToQuat]
      have hstar_eq : (Vc s : Matrix (Fin (k s)) (Fin (k s)) ℂ).map star =
          ((Vc s : Matrix (Fin (k s)) (Fin (k s)) ℂ)ᴴ)ᵀ := by
        refine Matrix.ext fun x y ↦ ?_
        simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hstar_eq]
    rw [Matrix.mul_add, Matrix.add_mul, hconj_scalar, hconj_M, hconj_N]
  congr 1
  funext s
  exact hblock_eq s

/-- **Step 1 of Theorem 3.8**: Block-diagonalize the standard part $A_{st}$ of a skew-Hermitian
dual quaternion matrix via Lemma 3.2. -/
private theorem step1_fst_blockDiag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : Aᴴ = -A) :
    ∃ (U₁ : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])) (r : ℕ) (k : Fin r → ℕ)
      (rVal : Fin r → ℝ) (e : (Σ s : Fin r, Fin (k s)) ≃ Fin n),
      (∀ s, 0 < k s) ∧ (∑ s, k s = n) ∧ (∀ s, 0 ≤ rVal s) ∧ StrictMono rVal ∧
      let A₁ : Matrix (Σ s : Fin r, Fin (k s)) (Σ s : Fin r, Fin (k s)) ℍ[ℝ[ε]] :=
        Matrix.reindex e.symm e.symm (U₁.1 * A * U₁.1ᴴ)
      A₁ᴴ = -A₁ ∧
      Matrix.quatDualFst A₁ = Matrix.diagImI (fun a : Σ s : Fin r, Fin (k s) ↦ rVal a.1) := by
  have hA_fst_skew : (Matrix.quatDualFst A)ᴴ = -Matrix.quatDualFst A := by
    rw [← Matrix.quatDualFst_conjTranspose, hA, Matrix.quatDualFst_neg]
  obtain ⟨U₀, r, k, rVal, e, hk_pos, hk_sum, hr_nonneg, hr_strict, hU₀_diag⟩ :=
    exists_quatUnitary_skewHermitian_blockDiag hA_fst_skew
  let U₁ : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) :=
    ⟨Matrix.quatDualMk U₀.1 0, quatDualMk_zero_mem_unitary U₀.2⟩
  refine ⟨U₁, r, k, rVal, e, hk_pos, hk_sum, hr_nonneg, hr_strict, ?_, ?_⟩
  · have hconj : (U₁.1 * A * U₁.1ᴴ)ᴴ = -(U₁.1 * A * U₁.1ᴴ) := by
      calc (U₁.1 * A * U₁.1ᴴ)ᴴ = U₁.1 * Aᴴ * U₁.1ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
        _ = U₁.1 * (-A) * U₁.1ᴴ := by rw [hA]
        _ = -(U₁.1 * A * U₁.1ᴴ) := by simp
    rw [reindex_conjTranspose_dualQuat, hconj]
    refine Matrix.ext fun a b ↦ ?_
    simp
  · have hfst_eq : Matrix.quatDualFst (U₁.1 * A * U₁.1ᴴ) =
        U₀.1 * Matrix.quatDualFst A * U₀.1ᴴ := by
      simp [U₁]
    refine Matrix.ext fun a b ↦ ?_
    have h1 := congr_fun₂ hfst_eq (e a) (e b)
    simp only [Matrix.quatDualFst_apply] at h1
    rw [Matrix.quatDualFst_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      h1, hU₀_diag]
    by_cases hab : a = b
    · subst hab; simp
    · have heab : e a ≠ e b := e.injective.ne hab
      simp [hab, heab]

/-- **Steps 2–6 of Theorem 3.8**: Given a block-aligned skew-Hermitian dual quaternion matrix
$A_1$ whose standard part is
$\mathrm{diag}(r_1 I_{k_1}\boldsymbol{i}, \dots, r_r I_{k_r}\boldsymbol{i})$,
construct the unitary matrix $W_\iota$ diagonalizing $A_1$. -/
private theorem steps2to6_blockAligned_skewDiag {r : ℕ} {k : Fin r → ℕ}
    {rVal : Fin r → ℝ} (hr_nonneg : ∀ s, 0 ≤ rVal s) (hr_strict : StrictMono rVal)
    {A₁ : Matrix (Σ s : Fin r, Fin (k s)) (Σ s : Fin r, Fin (k s)) ℍ[ℝ[ε]]}
    (hA₁_skew : A₁ᴴ = -A₁)
    (hA₁_fst : Matrix.quatDualFst A₁ =
      Matrix.diagImI (fun a : Σ s : Fin r, Fin (k s) ↦ rVal a.1)) :
    ∃ (Wι : unitary (Matrix (Σ s : Fin r, Fin (k s)) (Σ s : Fin r, Fin (k s)) ℍ[ℝ[ε]]))
      (RVal : ∀ s : Fin r, Fin (k s) → ℝ),
      (∀ s, Monotone (RVal s)) ∧
      Wι.1 * A₁ * Wι.1ᴴ =
        Matrix.diagonal fun a : Σ s : Fin r, Fin (k s) ↦
          Quaternion.dualNumberEquiv.symm (rVal a.1 • quatI, RVal a.1 a.2 • quatI) := by
  let ι := Σ s : Fin r, Fin (k s)
  obtain ⟨Pblk, M, N, hM_skew, hN_symm, hStep2⟩ :=
    step2_offDiag_blockElim hr_nonneg hr_strict hA₁_skew hA₁_fst
  obtain ⟨Vblk, ρ, E, hρ_mono, hE_symm, hStep3⟩ :=
    step3_complex_skewDiag rVal hM_skew hN_symm
  choose Wblock RVal hRVal_mono hWblock_diag using fun s : Fin r ↦
    exists_block_skewHermitian_diag (rVal s) (ρ s) (hρ_mono s) (hE_symm s)
  let Wtail : Matrix ι ι ℍ[ℝ[ε]] := Matrix.blockDiagonal' fun s : Fin r ↦ (Wblock s).1
  have hWtail_unit : Wtail ∈ unitary (Matrix ι ι ℍ[ℝ[ε]]) :=
    blockDiagonal'_mem_unitary _ fun s ↦ (Wblock s).2
  let Wι : Matrix ι ι ℍ[ℝ[ε]] := Wtail * Vblk.1 * Pblk.1
  have hWι_unit : Wι ∈ unitary (Matrix ι ι ℍ[ℝ[ε]]) :=
    mul_mem (mul_mem hWtail_unit Vblk.2) Pblk.2
  refine ⟨⟨Wι, hWι_unit⟩, RVal, hRVal_mono, ?_⟩
  calc (Wtail * Vblk.1 * Pblk.1) * A₁ * (Wtail * Vblk.1 * Pblk.1)ᴴ
      = Wtail * (Vblk.1 * (Pblk.1 * A₁ * Pblk.1ᴴ) * Vblk.1ᴴ) * Wtailᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Wtail * (Vblk.1 * Matrix.quatDualMk (Matrix.diagImI (fun a : ι ↦ rVal a.1))
          (Matrix.blockDiagonal' fun s : Fin r ↦
            complexMatToQuat (M s) + quatJ • complexMatToQuat (N s)) * Vblk.1ᴴ) *
          Wtailᴴ := by
          rw [hStep2, hA₁_fst]
    _ = Wtail * (Matrix.blockDiagonal' fun s : Fin r ↦
          Matrix.quatDualMk (Matrix.diagImI (fun _ : Fin (k s) ↦ rVal s))
            (Matrix.diagImI (ρ s) + quatJ • complexMatToQuat (E s))) * Wtailᴴ := by
          rw [hStep3]
    _ = Matrix.diagonal fun a : ι ↦
          Quaternion.dualNumberEquiv.symm (rVal a.1 • quatI, RVal a.1 a.2 • quatI) := by
          dsimp only [Wtail]
          rw [blockDiagonal'_conj_blockDiagonal']
          refine Matrix.ext fun a b ↦ ?_
          rcases a with ⟨s, i⟩
          rcases b with ⟨t, j⟩
          by_cases hst : s = t
          · subst hst
            simp only [Matrix.blockDiagonal'_apply_eq, hWblock_diag s]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨s, i⟩ : ι) ≠ ⟨s, j⟩ := fun h ↦ hij (heq_iff_eq.mp (Sigma.mk.inj h).2)
              simp [hij, hne]
          · have hne : (⟨s, i⟩ : ι) ≠ ⟨t, j⟩ := fun h ↦ hst (congrArg Sigma.fst h)
            simp [Matrix.blockDiagonal'_apply_ne _ _ _ hst, hne]

/-- **Theorem 3.8**: Suppose that
$A = A_{st} + A_{\mathcal{I}}\varepsilon \in \mathbb{DQ}^{n \times n}$
is a skew-Hermitian matrix ($A^* = -A$). Then there exist a unitary matrix
$W \in \mathbb{DQ}^{n \times n}$ and a diagonal matrix $\Sigma \in \mathbb{DQ}^{n \times n}$
such that
$$W A W^* = \Sigma = \mathrm{diag}\bigl(
  r_1 \boldsymbol{i} + R_{11}\boldsymbol{i}\varepsilon, \dots,
  r_1 \boldsymbol{i} + R_{1k_1}\boldsymbol{i}\varepsilon,
  r_2 \boldsymbol{i} + R_{21}\boldsymbol{i}\varepsilon, \dots,
  r_r \boldsymbol{i} + R_{rk_r}\boldsymbol{i}\varepsilon
\bigr)$$
with $0 \le r_1 < \dots < r_r$, $R_{i1} \le \dots \le R_{ik_i}$, $\sum_{i=1}^r k_i = n$, and every
diagonal entry of $\Sigma$ is a right eigenvalue of $A$. -/
theorem exists_dualQuatUnitary_skewHermitian_diag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : Aᴴ = -A) :
    ∃ (W : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])) (r : ℕ) (k : Fin r → ℕ)
      (rVal : Fin r → ℝ) (RVal : ∀ s : Fin r, Fin (k s) → ℝ)
      (e : (Σ s : Fin r, Fin (k s)) ≃ Fin n),
      (∀ s, 0 < k s) ∧ (∑ s, k s = n) ∧ (∀ s, 0 ≤ rVal s) ∧ StrictMono rVal ∧
      (∀ s, Monotone (RVal s)) ∧
      W.1 * A * W.1ᴴ =
        (Matrix.diagonal fun m ↦
          Quaternion.dualNumberEquiv.symm
            (rVal (e.symm m).1 • quatI, RVal (e.symm m).1 (e.symm m).2 • quatI)) ∧
      ∀ m : Fin n,
        Matrix.IsDualQuatRightEigenpair A (fun l ↦ W.1ᴴ l m)
          (Quaternion.dualNumberEquiv.symm
            (rVal (e.symm m).1 • quatI, RVal (e.symm m).1 (e.symm m).2 • quatI)) := by
  obtain ⟨U₁, r, k, rVal, e, hk_pos, hk_sum, hr_nonneg, hr_strict, hA₁_skew, hA₁_fst⟩ :=
    step1_fst_blockDiag hA
  obtain ⟨Wι, RVal, hRVal_mono, hWι_diag⟩ :=
    steps2to6_blockAligned_skewDiag hr_nonneg hr_strict hA₁_skew hA₁_fst
  let W : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) :=
    ⟨Matrix.reindex e e Wι.1 * U₁.1, mul_mem (reindex_mem_unitary e Wι.2) U₁.2⟩
  let d : Fin n → ℍ[ℝ[ε]] := fun m ↦
    Quaternion.dualNumberEquiv.symm
      (rVal (e.symm m).1 • quatI, RVal (e.symm m).1 (e.symm m).2 • quatI)
  have hW_diag : W.1 * A * W.1ᴴ = Matrix.diagonal d := by
    have hconj1 : U₁.1 * A * U₁.1ᴴ =
        Matrix.reindex e e (Matrix.reindex e.symm e.symm (U₁.1 * A * U₁.1ᴴ)) := by simp
    calc (Matrix.reindex e e Wι.1 * U₁.1) * A * (Matrix.reindex e e Wι.1 * U₁.1)ᴴ
        = Matrix.reindex e e Wι.1 * (U₁.1 * A * U₁.1ᴴ) * (Matrix.reindex e e Wι.1)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.reindex e e Wι.1 *
            Matrix.reindex e e (Matrix.reindex e.symm e.symm (U₁.1 * A * U₁.1ᴴ)) *
            (Matrix.reindex e e Wι.1)ᴴ := by conv_lhs => arg 1; arg 2; rw [hconj1]
      _ = Matrix.reindex e e (Wι.1 * Matrix.reindex e.symm e.symm (U₁.1 * A * U₁.1ᴴ) * Wι.1ᴴ) :=
            reindex_conj_reindex e Wι.1 _
      _ = Matrix.diagonal d := by
            rw [hWι_diag]
            refine Matrix.ext fun x y ↦ ?_
            by_cases hxy : x = y
            · subst hxy; simp [d]
            · have hsymm : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
              simp [d, hxy, hsymm]
  refine ⟨W, r, k, rVal, RVal, e, hk_pos, hk_sum, hr_nonneg, hr_strict, hRVal_mono, hW_diag, ?_⟩
  intro m
  exact Matrix.IsDualQuatRightEigenpair.col_conjTranspose_of_unitary_mul_mul_eq_diagonal
    W.2 hW_diag m

/-- **Theorem 3.8 (, right-eigenvalue property)**: If $W \in \mathbb{DQ}^{n \times n}$ is
unitary and $W A W^* = \Sigma$ is diagonal, then every diagonal entry $\Sigma_{mm}$ is a right
eigenvalue of $A$ with appreciable right eigenvector $W^* e_m$. -/
theorem skewHermitian_diag_isRightEigenpair {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} {W : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])}
    {d : Fin n → ℍ[ℝ[ε]]} (hdiag : W.1 * A * W.1ᴴ = Matrix.diagonal d) (m : Fin n) :
    Matrix.IsDualQuatRightEigenpair A (fun l ↦ W.1ᴴ l m) (d m) :=
  Matrix.IsDualQuatRightEigenpair.col_conjTranspose_of_unitary_mul_mul_eq_diagonal W.2 hdiag m

end SkewHermitianDiagonalization

end Papers.arxiv_2610_14692
