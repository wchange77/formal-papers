module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, "The
   eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer
   program", arXiv:2203.02273, https://arxiv.org/abs/2203.02273. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02273.CauchyBinet

/-!
# Quaternion Eigenvector-Eigenvalue Identity, Corollaries, and Example 3.5

This module formalizes the quaternion eigenvector-eigenvalue identity (Theorem 3.2, together
with a Case-1 disproof of the literal $n - 1$ upper product bound in `main.tex`, lines 101, 120,
and 245), Corollaries 3.3 and 3.4, and Example 3.5 (including a Case-1 disproof of the inverted
intermediate fractions in `main.tex`, lines 286 and 288) from Section 3.1 of Yuchao He,
Mengda Wu, and Yonghui Xia (`arXiv:2203.02273`).

## Main declarations

- `Papers.arxiv_2203_02273.eigenvectorEigenvalueIdentity`,
  `Papers.arxiv_2203_02273.eigenvectorEigenvalueIdentity_quatHermitianEigenvalues`: Theorem 3.2.
- `Papers.arxiv_2203_02273.eei_literal_upper_bound_counterexample`: Case-1 disproof of the
  literal $n - 1$ upper product bound in `main.tex`, lines 101, 120, and 245.
- `Papers.arxiv_2203_02273.submatrix_has_eigenvalue_of_eigenvector_zero`: Corollary 3.3.
- `Papers.arxiv_2203_02273.exists_rightEigenvalue_and_eei_of_real_leftEigenpair`,
  `exists_real_leftEigenpair_of_rightEigenpair`: Corollary 3.4 and real left/right spectral
  coincidence (`main.tex`, lines 262–264).
- `Papers.arxiv_2203_02273.example35Matrix`, `Papers.arxiv_2203_02273.example35_eei_verify`,
  `example35_inverted_fraction_counterexample`: Example 3.5 and Case-1 disproof of the inverted
  intermediate fractions.

## Source correspondence

- Section 3.1 (`main.tex`, lines 240–291): Theorem 3.2,
  Corollaries 3.3–3.4, and Example 3.5.
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix

/-! ### 1. Upper-Bordered Transvection for Theorem 3.2 -/

private def upperBorder {n : ℕ} (y : Fin n → Quaternion ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
  Matrix.of fun a b ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) b)
      (fun a' ↦ Fin.lastCases (y a') (fun b' ↦ if a' = b' then 1 else 0) b) a

private lemma upperBorder_zero {n : ℕ} :
    upperBorder (fun _ : Fin n ↦ (0 : Quaternion ℝ)) = 1 := by
  refine Matrix.ext fun a b ↦ ?_
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [upperBorder, Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm]

private lemma upperBorder_insert {n : ℕ} (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s)
    (y : Fin n → Quaternion ℝ) :
    upperBorder (fun j ↦ if j ∈ insert k s then y j else 0) =
      upperBorder (fun j ↦ if j ∈ s then y j else 0) *
        transvectionCol (Fin.last n) k.castSucc (y k) := by
  refine Matrix.ext fun a b ↦ ?_
  have hT_last : ∀ b : Fin (n + 1),
      transvectionCol (Fin.last n) k.castSucc (y k) (Fin.last n) b =
        if Fin.last n = b then 1 else 0 := fun b ↦ by
    simp [transvectionCol_apply, Fin.castSucc_ne_last k]
  have hT_cast_last : ∀ x : Fin n,
      transvectionCol (Fin.last n) k.castSucc (y k) x.castSucc (Fin.last n) =
        if k = x then y k else 0 := fun x ↦ by
    simp [transvectionCol_apply, Fin.castSucc_ne_last x, Fin.castSucc_inj]
  have hT_cast_cast : ∀ x b' : Fin n,
      transvectionCol (Fin.last n) k.castSucc (y k) x.castSucc b'.castSucc =
        if x = b' then 1 else 0 := fun x b' ↦ by
    simp [transvectionCol_apply, (Fin.castSucc_ne_last b').symm, Fin.castSucc_inj]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hT_last]
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  · have hsum : (∑ x : Fin n,
        upperBorder (fun j ↦ if j ∈ s then y j else 0) (Fin.last n) x.castSucc *
          transvectionCol (Fin.last n) k.castSucc (y k) x.castSucc (Fin.last n)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [upperBorder]
    rw [hsum]
    simp [upperBorder]
  · rename_i b'
    have hsum : (∑ x : Fin n,
        upperBorder (fun j ↦ if j ∈ s then y j else 0) (Fin.last n) x.castSucc *
          transvectionCol (Fin.last n) k.castSucc (y k) x.castSucc b'.castSucc) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [upperBorder]
    rw [hsum]
    simp [upperBorder, (Fin.castSucc_ne_last b').symm]
  · rename_i a'
    simp_rw [hT_cast_last]
    have hsum : (∑ x : Fin n,
        upperBorder (fun j ↦ if j ∈ s then y j else 0) a'.castSucc x.castSucc *
          (if k = x then y k else 0)) =
        if a' = k then y k else 0 := by
      rw [Finset.sum_eq_single k]
      · simp only [upperBorder, ↓reduceIte]
        by_cases hak : a' = k <;> simp [hak]
      · intro x _ hxk; simp [hxk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    simp only [upperBorder, ↓reduceIte, mul_one, Finset.mem_insert]
    by_cases hak : a' = k
    · subst hak; simp [hk]
    · simp [hak]
  · rename_i a' b'
    simp_rw [hT_cast_cast]
    have hsum : (∑ x : Fin n,
        upperBorder (fun j ↦ if j ∈ s then y j else 0) a'.castSucc x.castSucc *
          (if x = b' then (1 : Quaternion ℝ) else 0)) =
        if a' = b' then 1 else 0 := by
      rw [Finset.sum_eq_single b']
      · simp [upperBorder]
      · intro x _ hxb; simp [hxb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    simp [upperBorder, (Fin.castSucc_ne_last b').symm]

private lemma qdet_conj_upperBorder {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hH : H.IsHermitian)
    (y : Fin n → Quaternion ℝ) :
    qdet ((upperBorder y)ᴴ * H * upperBorder y) = qdet H := by
  classical
  have hgen : ∀ s : Finset (Fin n),
      qdet ((upperBorder fun j ↦ if j ∈ s then y j else 0)ᴴ * H *
        (upperBorder fun j ↦ if j ∈ s then y j else 0)) = qdet H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun j : Fin n ↦ if j ∈ (∅ : Finset (Fin n)) then y j else 0) = fun _ ↦ 0 := rfl
      rw [h0, upperBorder_zero]
      simp
    | @insert k s hk ih =>
      rw [upperBorder_insert s k hk y]
      set R := upperBorder fun j ↦ if j ∈ s then y j else 0
      set T := transvectionCol (Fin.last n) k.castSucc (y k)
      have hH_R : (Rᴴ * H * R).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hH.eq, ← Matrix.mul_assoc]
      have hassoc : (R * T)ᴴ * H * (R * T) = Tᴴ * (Rᴴ * H * R) * T := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc, qdet_conj_transvection hH_R (Fin.castSucc_ne_last k) (y k), ih]
  have huniv : (fun j : Fin n ↦ if j ∈ (Finset.univ : Finset (Fin n)) then y j else 0) = y :=
    funext fun j ↦ by simp
  simpa [huniv] using hgen Finset.univ

/-! ### 2. Theorem 3.2: Eigenvector-Eigenvalue Identity and Erratum Disproof -/

private lemma conj_smul_one_quat {m : ℕ} {V : Matrix (Fin m) (Fin m) (Quaternion ℝ)}
    (hV : Vᴴ * V = 1) (c : ℝ) :
    Vᴴ * ((c : Quaternion ℝ) • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ))) * V =
      (c : Quaternion ℝ) • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  refine Matrix.ext fun a b ↦ ?_
  have h1 : ∀ x y : Fin m,
      (Vᴴ * ((c : Quaternion ℝ) • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)))) x y =
        (c : Quaternion ℝ) * Vᴴ x y := fun x y ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact (real_coe_mul_comm c (Vᴴ x y)).symm
    · intro r _ hry; simp [hry]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply]
  simp_rw [h1, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, hV]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- Theorem 3.2 (`\label{result}`, Eigenvector-eigenvalue identity for quaternion Hermitian
matrices): for any $A = A^* \in \mathbb{H}^{(n+1) \times (n+1)}$ unitarily diagonalized as
$U^* A U = \mathrm{diag}(\lambda_0, \dots, \lambda_n)$, unit right eigenvector $v$ for
$\lambda_i(A)$, and $n \times n$ principal minor $M_j = A_{j,j}$ with eigenvalues
$\mu_0, \dots, \mu_{n-1}$,
$$|v_j|^2 \prod_{k \ne i} (\lambda_i(A) - \lambda_k(A))
= \prod_{k=0}^{n-1} (\lambda_i(A) - \lambda_k(M_j)).$$ -/
theorem eigenvectorEigenvalueIdentity {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hA : A.IsHermitian)
    {U : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))}
    {lam : Fin (n + 1) → ℝ}
    (hdiag : U.1ᴴ * A * U.1 = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)))
    (i : Fin (n + 1)) {v : Fin (n + 1) → Quaternion ℝ}
    (hv_norm : star v ⬝ᵥ v = 1)
    (hv_eig : A.IsRightEigenpair v (lam i : Quaternion ℝ))
    (j : Fin (n + 1))
    {Uj : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))}
    {mu : Fin n → ℝ}
    (hdiag_j : Uj.1ᴴ * (A.submatrix j.succAbove j.succAbove) * Uj.1 =
      Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ))) :
    Quaternion.normSq (v j) * ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      ∏ k : Fin n, (lam i - mu k) := by
  let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
    A - (lam i : Quaternion ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
  have hA'_herm : A'.IsHermitian := by
    refine Matrix.ext fun a b ↦ ?_
    have hab := congrFun (congrFun hA.eq a) b
    by_cases heq : a = b
    · subst heq
      simpa [A', Matrix.conjTranspose_apply] using hab
    · simp only [A', Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, heq, Ne.symm heq, ↓reduceIte, smul_zero, sub_zero]
      simpa [Matrix.conjTranspose_apply] using hab
  have hUm := U.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUm
  have hdiag' : U.1ᴴ * A' * U.1 =
      Matrix.diagonal (fun k ↦ ((lam k - lam i : ℝ) : Quaternion ℝ)) := by
    calc U.1ᴴ * A' * U.1
        = U.1ᴴ * A * U.1 -
            U.1ᴴ * ((lam i : Quaternion ℝ) •
              (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))) * U.1 := by
          dsimp [A']; rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) -
            (lam i : Quaternion ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) := by
          rw [hdiag, conj_smul_one_quat hUm.1 (lam i)]
      _ = Matrix.diagonal (fun k ↦ ((lam k - lam i : ℝ) : Quaternion ℝ)) := by
          refine Matrix.ext fun a b ↦ ?_
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
  have hv_eig' : A' *ᵥ v = 0 := by
    have hv' := (Matrix.isRightEigenpair_iff A v (lam i : Quaternion ℝ)).mp hv_eig |>.2
    refine funext fun a ↦ ?_
    dsimp [A']
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, hv', smul_eq_mul, real_coe_mul_comm (lam i) (v a),
      sub_self]
  let B : Matrix (Fin (n + 1)) (Fin n) (Quaternion ℝ) :=
    Matrix.of fun a b ↦ if a = j.succAbove b then 1 else 0
  let BV : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
    Matrix.of fun a b ↦ Fin.lastCases (v a) (fun b' ↦ B a b') b
  have hcb := qdet_cauchy_binet hA'_herm hdiag' (sub_self (lam i)) hv_norm hv_eig' B
  let w : Fin n → Quaternion ℝ := fun b ↦ v (j.succAbove b)
  let BV' : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) := BV * upperBorder (-w)
  have hBV'_eq : BV' = Matrix.of fun a b ↦
      Fin.lastCases (if a = j then v j else 0) (fun b' ↦ B a b') b := by
    refine Matrix.ext fun a b ↦ ?_
    dsimp [BV']
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction b using Fin.lastCases with
    | last =>
      have hsum : (∑ k : Fin n, B a k * w k) = if a = j then 0 else v a := by
        by_cases haj : a = j
        · subst haj
          simp only [↓reduceIte]
          exact Finset.sum_eq_zero fun k _ ↦ by
            simp [B, (Fin.succAbove_ne a k).symm]
        · obtain ⟨b₀, hb₀⟩ := Fin.exists_succAbove_eq haj
          simp only [haj, ↓reduceIte]
          rw [Finset.sum_eq_single b₀]
          · simp [B, w, hb₀]
          · intro k _ hkb
            have hne : a ≠ j.succAbove k := by
              rw [← hb₀]; exact Fin.succAbove_right_injective.ne hkb.symm
            simp [B, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
      have hsum_neg : (∑ k : Fin n, B a k * (-w) k) = if a = j then 0 else -v a := by
        simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hsum]
        split_ifs <;> simp
      simp only [BV, upperBorder, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        mul_one, hsum_neg]
      by_cases haj : a = j <;> simp [haj]
    | cast b' =>
      simp [BV, upperBorder]
  have hBV'_prod : BV'ᴴ * BV' = Matrix.diagonal
      (fun k ↦ ((Fin.lastCases (Quaternion.normSq (v j))
        (fun _ : Fin n ↦ (1 : ℝ)) k : ℝ) : Quaternion ℝ)) := by
    rw [hBV'_eq]
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [Matrix.conjTranspose_apply]
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · simp only [Fin.lastCases_last, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [Quaternion.star_mul_self]
      · intro x _ hxj; simp [hxj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rename_i b'
      simp only [(Fin.castSucc_ne_last b').symm, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxj : x = j
        · subst hxj; simp [B]
        · simp [hxj]
    · rename_i a'
      simp only [Fin.castSucc_ne_last a', ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxj : x = j
        · subst hxj; simp [B]
        · simp [hxj]
    · rename_i a' b'
      simp only [Fin.castSucc_inj, Fin.lastCases_castSucc]
      rw [Finset.sum_eq_single (j.succAbove a')]
      · by_cases hab : a' = b'
        · subst hab; simp [B]
        · simp [B, hab]
      · intro x _ hxa
        simp [B, hxa]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hBV_herm : (BVᴴ * BV).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hBV_qdet : qdet (BVᴴ * BV) = ((Quaternion.normSq (v j) : ℝ) : Quaternion ℝ) := by
    have hconj : (upperBorder (-w))ᴴ * (BVᴴ * BV) * upperBorder (-w) = BV'ᴴ * BV' := by
      dsimp [BV']
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [← qdet_conj_upperBorder hBV_herm (-w), hconj, hBV'_prod, qdet_diagonal_coe,
      Fin.prod_univ_castSucc]
    simp
  have hBAB : Bᴴ * A' * B =
      A.submatrix j.succAbove j.succAbove -
        (lam i : Quaternion ℝ) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, B, Matrix.of_apply, apply_ite star, star_one, star_zero]
    have hsum1 : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1), (if y = j.succAbove a then (1 : Quaternion ℝ) else 0) * A' y x) =
        A' (j.succAbove a) x := fun x ↦ by
      rw [Finset.sum_eq_single (j.succAbove a)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hsum1]
    rw [Finset.sum_eq_single (j.succAbove b)]
    · by_cases hab : a = b
      · subst hab; simp [A']
      · simp [A', Fin.succAbove_right_injective.ne hab, hab]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hM_herm : (Bᴴ * A' * B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA'_herm.eq, ← Matrix.mul_assoc]
  have hUjm := Uj.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUjm
  have hdiag_B : Uj.1ᴴ * (Bᴴ * A' * B) * Uj.1 =
      Matrix.diagonal (fun k ↦ ((mu k - lam i : ℝ) : Quaternion ℝ)) := by
    rw [hBAB]
    calc Uj.1ᴴ * (A.submatrix j.succAbove j.succAbove -
            (lam i : Quaternion ℝ) • 1) * Uj.1
        = Uj.1ᴴ * (A.submatrix j.succAbove j.succAbove) * Uj.1 -
            Uj.1ᴴ * ((lam i : Quaternion ℝ) •
              (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))) * Uj.1 := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ)) -
            (lam i : Quaternion ℝ) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
          rw [hdiag_j, conj_smul_one_quat hUjm.1 (lam i)]
      _ = Matrix.diagonal (fun k ↦ ((mu k - lam i : ℝ) : Quaternion ℝ)) := by
          refine Matrix.ext fun a b ↦ ?_
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
  have hRHS_qdet : qdet (Bᴴ * A' * B) =
      ((∏ k : Fin n, (mu k - lam i) : ℝ) : Quaternion ℝ) :=
    qdet_eq_prod_of_unitary_diag hM_herm Uj.2 hdiag_B
  dsimp only at hcb
  rw [hBV_qdet, hRHS_qdet] at hcb
  have hreal_eq : Quaternion.normSq (v j) * ∏ k ∈ Finset.univ.erase i, (lam k - lam i) =
      ∏ k : Fin n, (mu k - lam i) := by
    have hre := congrArg QuaternionAlgebra.re hcb
    simpa [mul_comm] using hre
  have hflip1 : ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      (-1 : ℝ) ^ n * ∏ k ∈ Finset.univ.erase i, (lam k - lam i) := by
    have hsub : ∀ k : Fin (n + 1), lam i - lam k = -1 * (lam k - lam i) := fun k ↦ by ring
    simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hflip2 : ∏ k : Fin n, (lam i - mu k) =
      (-1 : ℝ) ^ n * ∏ k : Fin n, (mu k - lam i) := by
    have hsub : ∀ k : Fin n, lam i - mu k = -1 * (mu k - lam i) := fun k ↦ by ring
    simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc Quaternion.normSq (v j) * ∏ k ∈ Finset.univ.erase i, (lam i - lam k)
      = (-1 : ℝ) ^ n * (Quaternion.normSq (v j) *
          ∏ k ∈ Finset.univ.erase i, (lam k - lam i)) := by rw [hflip1]; ring
    _ = (-1 : ℝ) ^ n * ∏ k : Fin n, (mu k - lam i) := by rw [hreal_eq]
    _ = ∏ k : Fin n, (lam i - mu k) := hflip2.symm

/-- Theorem 3.2, canonical ordered-spectrum specialization using
`Matrix.quatHermitianEigenvalues`. -/
theorem eigenvectorEigenvalueIdentity_quatHermitianEigenvalues {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hA : A.IsHermitian)
    (i : Fin (n + 1)) {v : Fin (n + 1) → Quaternion ℝ}
    (hv_norm : star v ⬝ᵥ v = 1)
    (hv_eig : A.IsRightEigenpair v (Matrix.quatHermitianEigenvalues A hA i : Quaternion ℝ))
    (j : Fin (n + 1)) :
    Quaternion.normSq (v j) *
        ∏ k ∈ Finset.univ.erase i,
          (Matrix.quatHermitianEigenvalues A hA i - Matrix.quatHermitianEigenvalues A hA k) =
      ∏ k : Fin n,
        (Matrix.quatHermitianEigenvalues A hA i -
          Matrix.quatHermitianEigenvalues (A.submatrix j.succAbove j.succAbove)
            (hA.submatrix j.succAbove) k) := by
  obtain ⟨U, hU, hfac⟩ := Matrix.exists_unitary_mul_diagonal_quatHermitianEigenvalues A hA
  have hUm := hU
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUm
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ) :=
    Matrix.diagonal (fun k ↦ (Matrix.quatHermitianEigenvalues A hA k : Quaternion ℝ))
  have hdiag : Uᴴ * A * U = D := by
    calc Uᴴ * A * U = Uᴴ * (U * D * Uᴴ) * U := by rw [hfac]
      _ = (Uᴴ * U) * (D * (Uᴴ * U)) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hUm.1, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨Uj, hUj, hfac_j⟩ := Matrix.exists_unitary_mul_diagonal_quatHermitianEigenvalues
    (A.submatrix j.succAbove j.succAbove) (hA.submatrix j.succAbove)
  have hUjm := hUj
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUjm
  let Dj : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    Matrix.diagonal (fun k ↦
      (Matrix.quatHermitianEigenvalues (A.submatrix j.succAbove j.succAbove)
        (hA.submatrix j.succAbove) k : Quaternion ℝ))
  have hdiag_j : Ujᴴ * (A.submatrix j.succAbove j.succAbove) * Uj = Dj := by
    calc Ujᴴ * (A.submatrix j.succAbove j.succAbove) * Uj
        = Ujᴴ * (Uj * Dj * Ujᴴ) * Uj := by rw [hfac_j]
      _ = (Ujᴴ * Uj) * (Dj * (Ujᴴ * Uj)) := by simp only [Matrix.mul_assoc]
      _ = Dj := by rw [hUjm.1, Matrix.one_mul, Matrix.mul_one]
  exact eigenvectorEigenvalueIdentity hA (U := ⟨U, hU⟩) hdiag i hv_norm hv_eig j
    (Uj := ⟨Uj, hUj⟩) hdiag_j

/-- Case-1 erratum disproof (`main.tex`, lines 101, 120, and 245): the displayed LHS product
upper limit $n - 1$ (instead of $n$) omits the last eigenvalue index when $i \ne n - 1$. On
$A = \mathrm{diag}(1, 2)$ with $i = 0, j = 0$, the literal restricted product equals $1$ whereas
the minor product $\lambda_0(A) - \lambda_0(M_0) = 1 - 2 = -1$. -/
theorem eei_literal_upper_bound_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := Matrix.diagonal ![1, 2]
    let lam : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → Quaternion ℝ := ![1, 0]
    let mu : Fin 1 → ℝ := ![2]
    A.IsHermitian ∧
    ((1 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ))ᴴ * A * 1 =
      Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ))) ∧
    star v ⬝ᵥ v = 1 ∧
    A.IsRightEigenpair v (lam 0 : Quaternion ℝ) ∧
    ((1 : Matrix (Fin 1) (Fin 1) (Quaternion ℝ))ᴴ *
      (A.submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove) * 1 =
      Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ))) ∧
    Quaternion.normSq (v 0) *
        ∏ k ∈ (Finset.univ.erase (0 : Fin 2)).filter (fun k : Fin 2 ↦ k.1 < 1),
          (lam 0 - lam k) ≠
      ∏ k : Fin 1, (lam 0 - mu k) := by
  have h2 : (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) := by
    rw [← one_add_one_eq_two]
    ext <;> simp; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp
  · refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [h2]
  · simp [dotProduct, Fin.sum_univ_two]
  · rw [Matrix.isRightEigenpair_iff]
    refine ⟨fun h ↦ by simpa using congrFun h 0, funext fun a ↦ ?_⟩
    fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine Matrix.ext fun a b ↦ ?_
    fin_cases a; fin_cases b; simp [h2]
  · have hfilt : (Finset.univ.erase (0 : Fin 2)).filter (fun k : Fin 2 ↦ k.1 < 1) = ∅ := by
      decide
    rw [hfilt]
    norm_num

/-! ### 3. Corollaries 3.3 and 3.4 -/

/-- Corollary 3.3: if the $j$-th component $v_j$ of a unit right eigenvector
$v$ for $\lambda_i(A)$ vanishes, then the principal minor $M_j$ has a right eigenvalue equal to
$\lambda_i(A)$. -/
theorem submatrix_has_eigenvalue_of_eigenvector_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hA : A.IsHermitian)
    {U : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))}
    {lam : Fin (n + 1) → ℝ}
    (hdiag : U.1ᴴ * A * U.1 = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)))
    (i : Fin (n + 1)) {v : Fin (n + 1) → Quaternion ℝ}
    (hv_norm : star v ⬝ᵥ v = 1)
    (hv_eig : A.IsRightEigenpair v (lam i : Quaternion ℝ))
    (j : Fin (n + 1)) (hvj : v j = 0)
    {Uj : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))}
    {mu : Fin n → ℝ}
    (hdiag_j : Uj.1ᴴ * (A.submatrix j.succAbove j.succAbove) * Uj.1 =
      Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ))) :
    (∃ k : Fin n, mu k = lam i) ∧
    (∃ w : Fin n → Quaternion ℝ,
      (A.submatrix j.succAbove j.succAbove).IsRightEigenpair w (lam i : Quaternion ℝ)) := by
  have hid := eigenvectorEigenvalueIdentity hA hdiag i hv_norm hv_eig j hdiag_j
  rw [hvj, map_zero Quaternion.normSq, zero_mul] at hid
  obtain ⟨k, _, hmk⟩ := Finset.prod_eq_zero_iff.mp hid.symm
  have hk : mu k = lam i := by linarith
  refine ⟨⟨k, hk⟩, ?_⟩
  refine ⟨fun r ↦ Uj.1 r k, ?_⟩
  rw [← hk]
  exact isRightEigenpair_col_of_unitary_diag hdiag_j k

/-- Remark (`main.tex`, lines 262–264): for Hermitian $A$, any real right eigenvalue $\lambda$ is
also a left eigenvalue ($A v = v \lambda = \lambda v$). -/
theorem exists_real_leftEigenpair_of_rightEigenpair {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r : ℝ} {v : Fin n → Quaternion ℝ}
    (hv : A.IsRightEigenpair v (r : Quaternion ℝ)) :
    A.IsLeftEigenpair v (r : Quaternion ℝ) :=
  (isLeftEigenpair_coe_iff_right A v r).mpr hv

/-- Corollary 3.4: if $\hat{\lambda} \in \mathbb{R}$ is a real left
eigenvalue of quaternion Hermitian $A$ with unit eigenvector $\hat{v}$, then $\hat{\lambda}$ equals
some right eigenvalue $\lambda_i(A)$ and satisfies the eigenvector-eigenvalue identity. -/
theorem exists_rightEigenvalue_and_eei_of_real_leftEigenpair {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)} (hA : A.IsHermitian)
    {U : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))}
    {lam : Fin (n + 1) → ℝ}
    (hdiag : U.1ᴴ * A * U.1 = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)))
    {lamHat : ℝ} {v : Fin (n + 1) → Quaternion ℝ}
    (hv_norm : star v ⬝ᵥ v = 1)
    (hv_left : A.IsLeftEigenpair v (lamHat : Quaternion ℝ))
    (j : Fin (n + 1))
    {Uj : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))}
    {mu : Fin n → ℝ}
    (hdiag_j : Uj.1ᴴ * (A.submatrix j.succAbove j.succAbove) * Uj.1 =
      Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ))) :
    ∃ i : Fin (n + 1), lamHat = lam i ∧
      Quaternion.normSq (v j) * ∏ k ∈ Finset.univ.erase i, (lamHat - lam k) =
        ∏ k : Fin n, (lamHat - mu k) := by
  have hv_right : A.IsRightEigenpair v (lamHat : Quaternion ℝ) :=
    (isLeftEigenpair_coe_iff_right A v lamHat).mp hv_left
  have hUm := U.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUm
  let y : Fin (n + 1) → Quaternion ℝ := U.1ᴴ *ᵥ v
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply (Matrix.isRightEigenpair_iff _ _ _).mp hv_right |>.1
    calc v = (U.1 * U.1ᴴ) *ᵥ v := by rw [hUm.2, Matrix.one_mulVec]
      _ = U.1 *ᵥ y := by dsimp [y]; rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy_ne
  have hAy : (U.1ᴴ * A * U.1) *ᵥ y = (lamHat : Quaternion ℝ) • y := by
    have h1 : (U.1ᴴ * A * U.1) *ᵥ y = U.1ᴴ *ᵥ (A *ᵥ (U.1 *ᵥ (U.1ᴴ *ᵥ v))) := by
      dsimp [y]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hUU : U.1 *ᵥ (U.1ᴴ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, hUm.2, Matrix.one_mulVec]
    rw [h1, hUU, (Matrix.isLeftEigenpair_iff _ _ _).mp hv_left |>.2]
    refine funext fun k ↦ ?_
    simp only [y, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_assoc, ← real_coe_mul_comm lamHat (U.1ᴴ k r), mul_assoc]
  have hcomp := congrFun hAy i
  rw [hdiag, Matrix.mulVec_diagonal] at hcomp
  have hdiff : (((lam i - lamHat : ℝ) : Quaternion ℝ)) * y i = 0 := by
    calc (((lam i - lamHat : ℝ) : Quaternion ℝ)) * y i
        = (lam i : Quaternion ℝ) * y i - (lamHat : Quaternion ℝ) * y i := by
          ext <;> simp <;> ring
      _ = 0 := sub_eq_zero.mpr hcomp
  have hcoef : ((lam i - lamHat : ℝ) : Quaternion ℝ) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right hi
  have hlam : lamHat = lam i := by
    have hre := congrArg QuaternionAlgebra.re hcoef
    simp at hre
    linarith
  refine ⟨i, hlam, ?_⟩
  rw [hlam]
  exact eigenvectorEigenvalueIdentity hA hdiag i hv_norm (hlam ▸ hv_right) j hdiag_j

/-! ### 4. Example 3.5 and Case-1 Erratum Disproof -/

/-- The $2 \times 2$ quaternion Hermitian matrix of Examples 3.5 and 3.12 (`main.tex`, lines 271
and 396): $A = \begin{pmatrix} 3 & \mathbf{i}-\mathbf{j}+\mathbf{k} \\
-\mathbf{i}+\mathbf{j}-\mathbf{k} & 2 \end{pmatrix}$. -/
def example35Matrix : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  !![3, ⟨0, 1, -1, 1⟩; ⟨0, -1, 1, -1⟩, 2]

/-- Entrywise unfolding lemma for `example35Matrix`. -/
theorem example35Matrix_def :
    example35Matrix = !![3, ⟨0, 1, -1, 1⟩; ⟨0, -1, 1, -1⟩, 2] := by
  unfold example35Matrix
  rfl

theorem example35Matrix_isHermitian : example35Matrix.IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [example35Matrix]

private lemma quat_two_coe : (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) := by
  rw [← one_add_one_eq_two]; ext <;> simp; norm_num

private lemma quat_three_coe : (3 : Quaternion ℝ) = ((3 : ℝ) : Quaternion ℝ) := by
  have h3 : (3 : Quaternion ℝ) = 2 + 1 := by norm_num
  rw [h3, quat_two_coe]; ext <;> simp; norm_num

theorem qdet_example35Matrix : qdet example35Matrix = 3 := by
  rw [qdet_two]
  simp only [example35Matrix, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, quat_two_coe, quat_three_coe]
  ext <;> simp; norm_num

/-- Explicit unit right eigenvector of `example35Matrix` for $\lambda_1 = \frac{5 + \sqrt{13}}{2}$
in Example 3.5 (`main.tex`, lines 278–280). -/
noncomputable def example35Vec1 : Fin 2 → Quaternion ℝ
  | 0 => ((2 * Real.sqrt 6 / ((Real.sqrt 13 - 1) * Real.sqrt (13 + Real.sqrt 13))) : ℝ) •
      (⟨0, 1, -1, 1⟩ : Quaternion ℝ)
  | 1 => ((Real.sqrt 6 / Real.sqrt (13 + Real.sqrt 13) : ℝ) : Quaternion ℝ)

/-- Explicit right eigenvector of `example35Matrix` for $\lambda_2 = \frac{5 - \sqrt{13}}{2}$ in
Example 3.5. -/
noncomputable def example35Vec2 : Fin 2 → Quaternion ℝ
  | 0 => (-(Real.sqrt 6 / Real.sqrt (13 + Real.sqrt 13) / Real.sqrt 3) : ℝ) •
      (⟨0, 1, -1, 1⟩ : Quaternion ℝ)
  | 1 => ((Real.sqrt 3 *
      (2 * Real.sqrt 6 / ((Real.sqrt 13 - 1) * Real.sqrt (13 + Real.sqrt 13))) : ℝ) :
      Quaternion ℝ)

private lemma mul_real_coe (q : Quaternion ℝ) (r : ℝ) :
    q * (r : Quaternion ℝ) = r • q :=
  (real_coe_mul_comm r q).symm.trans (Quaternion.coe_mul_eq_smul r q)

/-- Verification of Example 3.5 (`\label{model}`, `main.tex`, lines 274–291): explicit eigenvalues
$\lambda_1 = \frac{5 + \sqrt{13}}{2}$, $\lambda_2 = \frac{5 - \sqrt{13}}{2}$, unit right
eigenvector $v$ for $\lambda_1$, squared component moduli $|v_1|^2 = \frac{\sqrt{13}+13}{26}$ and
$|v_2|^2 = \frac{13-\sqrt{13}}{26}$, and the eigenvector-eigenvalue identity. -/
theorem example35_eei_verify :
    let lam1 : ℝ := (5 + Real.sqrt 13) / 2
    let lam2 : ℝ := (5 - Real.sqrt 13) / 2
    qdet example35Matrix = 3 ∧
    example35Matrix.IsRightEigenpair example35Vec1 (lam1 : Quaternion ℝ) ∧
    example35Matrix.IsRightEigenpair example35Vec2 (lam2 : Quaternion ℝ) ∧
    star example35Vec1 ⬝ᵥ example35Vec1 = 1 ∧
    Quaternion.normSq (example35Vec1 0) = (Real.sqrt 13 + 13) / 26 ∧
    Quaternion.normSq (example35Vec1 1) = (13 - Real.sqrt 13) / 26 ∧
    (lam1 - 2) / (lam1 - lam2) = (Real.sqrt 13 + 13) / 26 ∧
    (lam1 - 3) / (lam1 - lam2) = (13 - Real.sqrt 13) / 26 := by
  intro lam1 lam2
  have hs13_sq : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs13_gt3 : 3 < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
  have hs13_pos : 0 < Real.sqrt 13 := by linarith
  have hden1 : Real.sqrt 13 - 1 ≠ 0 := by linarith
  have h13p_pos : 0 < 13 + Real.sqrt 13 := by linarith
  have hs13p_sq : (Real.sqrt (13 + Real.sqrt 13)) ^ 2 = 13 + Real.sqrt 13 :=
    Real.sq_sqrt (le_of_lt h13p_pos)
  have hs13p_ne : Real.sqrt (13 + Real.sqrt 13) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h13p_pos)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hlam_diff : lam1 - lam2 = Real.sqrt 13 := by dsimp [lam1, lam2]; ring
  set c0 : ℝ := 2 * Real.sqrt 6 / ((Real.sqrt 13 - 1) * Real.sqrt (13 + Real.sqrt 13))
  set c1 : ℝ := Real.sqrt 6 / Real.sqrt (13 + Real.sqrt 13)
  have hc_rel : (Real.sqrt 13 - 1) * c0 = 2 * c1 := by
    dsimp [c0, c1]
    field_simp [hden1, hs13p_ne]
  have hc_rel2 : (Real.sqrt 13 + 1) * c1 = 6 * c0 := by
    dsimp [c0, c1]
    field_simp [hden1, hs13p_ne]
    nlinarith [hs13_sq]
  have hn0 : Quaternion.normSq (example35Vec1 0) = (Real.sqrt 13 + 13) / 26 := by
    have hq : Quaternion.normSq (⟨0, 1, -1, 1⟩ : Quaternion ℝ) = 3 := by
      rw [Quaternion.normSq_def']; norm_num
    change Quaternion.normSq (c0 • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) = (Real.sqrt 13 + 13) / 26
    rw [Quaternion.normSq_smul, hq]
    dsimp [c0]
    field_simp [hden1, hs13p_ne]
    rw [hs6_sq, hs13p_sq]
    nlinarith [hs13_sq]
  have hn1 : Quaternion.normSq (example35Vec1 1) = (13 - Real.sqrt 13) / 26 := by
    change Quaternion.normSq (c1 : Quaternion ℝ) = (13 - Real.sqrt 13) / 26
    rw [Quaternion.normSq_coe]
    dsimp [c1]
    field_simp [hs13p_ne]
    rw [hs6_sq, hs13p_sq]
    nlinarith [hs13_sq]
  have hv1_0 : example35Vec1 0 = c0 • (⟨0, 1, -1, 1⟩ : Quaternion ℝ) := rfl
  have hv1_1 : example35Vec1 1 = (c1 : Quaternion ℝ) := rfl
  have hv2_0 : example35Vec2 0 = (-(c1 / Real.sqrt 3)) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ) := rfl
  have hv2_1 : example35Vec2 1 = ((Real.sqrt 3 * c0 : ℝ) : Quaternion ℝ) := rfl
  have hM00 : example35Matrix 0 0 = ((3 : ℝ) : Quaternion ℝ) := quat_three_coe
  have hM01 : example35Matrix 0 1 = ⟨0, 1, -1, 1⟩ := rfl
  have hM10 : example35Matrix 1 0 = ⟨0, -1, 1, -1⟩ := rfl
  have hM11 : example35Matrix 1 1 = ((2 : ℝ) : Quaternion ℝ) := quat_two_coe
  refine ⟨qdet_example35Matrix, ?_, ?_, ?_, hn0, hn1, ?_, ?_⟩
  · rw [Matrix.isRightEigenpair_iff]
    refine ⟨fun hz ↦ ?_, funext fun a ↦ ?_⟩
    · have h1 := congrArg QuaternionAlgebra.re (congrFun hz 1)
      change c1 = 0 at h1
      have hpos : 0 < c1 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr h13p_pos)
      linarith
    · rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1_0, hv1_1, hM00, hM01, mul_real_coe]
        have hcomp : c0 * 3 + c1 = c0 * lam1 := by
          dsimp [lam1]
          calc c0 * 3 + c1 = 3 * c0 + ((Real.sqrt 13 - 1) * c0) / 2 := by rw [hc_rel]; ring
            _ = c0 * ((5 + Real.sqrt 13) / 2) := by ring
        have hL : ((3 : ℝ) : Quaternion ℝ) * (c0 • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) +
              (c1 : ℝ) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ) =
            ⟨0, c0 * 3 + c1, -(c0 * 3 + c1), c0 * 3 + c1⟩ := by ext <;> simp <;> ring
        have hR : (c0 • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) * (lam1 : Quaternion ℝ) =
            ⟨0, c0 * lam1, -(c0 * lam1), c0 * lam1⟩ := by ext <;> simp
        rw [hL, hR, hcomp]
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1_0, hv1_1, hM10, hM11]
        have hcomp : c0 * 3 + c1 * 2 = c1 * lam1 := by
          dsimp [lam1]
          have h3c0 : 3 * c0 = ((Real.sqrt 13 + 1) * c1) / 2 := by linarith [hc_rel2]
          calc c0 * 3 + c1 * 2 = 3 * c0 + 2 * c1 := by ring
            _ = ((Real.sqrt 13 + 1) * c1) / 2 + 2 * c1 := by rw [h3c0]
            _ = c1 * ((5 + Real.sqrt 13) / 2) := by ring
        have hL : (⟨0, -1, 1, -1⟩ : Quaternion ℝ) * (c0 • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) +
              ((2 : ℝ) : Quaternion ℝ) * (c1 : Quaternion ℝ) =
            ⟨c0 * 3 + c1 * 2, 0, 0, 0⟩ := by ext <;> simp; ring
        have hR : (c1 : Quaternion ℝ) * (lam1 : Quaternion ℝ) = ⟨c1 * lam1, 0, 0, 0⟩ := by
          ext <;> simp
        rw [hL, hR, hcomp]
  · rw [Matrix.isRightEigenpair_iff]
    refine ⟨fun hz ↦ ?_, funext fun a ↦ ?_⟩
    · have h1 := congrArg QuaternionAlgebra.re (congrFun hz 1)
      change Real.sqrt 3 * c0 = 0 at h1
      have hpos : 0 < Real.sqrt 3 * c0 :=
        mul_pos (Real.sqrt_pos.mpr (by norm_num))
          (div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
            (mul_pos (by linarith) (Real.sqrt_pos.mpr h13p_pos)))
      linarith
    · rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv2_0, hv2_1, hM00, hM01, mul_real_coe]
        have heq0 : -(c1 / Real.sqrt 3) * 3 + Real.sqrt 3 * c0 =
            -(c1 / Real.sqrt 3) * lam2 := by
          dsimp [lam2]
          have h3c0 : 3 * c0 = ((Real.sqrt 13 + 1) * c1) / 2 := by linarith [hc_rel2]
          calc -(c1 / Real.sqrt 3) * 3 + Real.sqrt 3 * c0
              = (-3 * c1 + Real.sqrt 3 * Real.sqrt 3 * c0) / Real.sqrt 3 := by
                field_simp [hs3_ne]
            _ = (-3 * c1 + 3 * c0) / Real.sqrt 3 := by rw [Real.mul_self_sqrt (by norm_num)]
            _ = (-3 * c1 + ((Real.sqrt 13 + 1) * c1) / 2) / Real.sqrt 3 := by rw [h3c0]
            _ = -(c1 / Real.sqrt 3) * ((5 - Real.sqrt 13) / 2) := by ring
        have hL : ((3 : ℝ) : Quaternion ℝ) *
              ((-(c1 / Real.sqrt 3)) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) +
              (Real.sqrt 3 * c0 : ℝ) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ) =
            ⟨0, -(c1 / Real.sqrt 3) * 3 + Real.sqrt 3 * c0,
              -(-(c1 / Real.sqrt 3) * 3 + Real.sqrt 3 * c0),
              -(c1 / Real.sqrt 3) * 3 + Real.sqrt 3 * c0⟩ := by ext <;> simp <;> ring
        have hR : ((-(c1 / Real.sqrt 3)) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) *
              (lam2 : Quaternion ℝ) =
            ⟨0, -(c1 / Real.sqrt 3) * lam2, -(-(c1 / Real.sqrt 3) * lam2),
              -(c1 / Real.sqrt 3) * lam2⟩ := by ext <;> simp
        rw [hL, hR, heq0]
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv2_0, hv2_1, hM10, hM11]
        have heq1 : -(3 * (c1 / Real.sqrt 3)) + 2 * (Real.sqrt 3 * c0) =
            Real.sqrt 3 * c0 * lam2 := by
          dsimp [lam2]
          have hc1' : c1 = (Real.sqrt 13 - 1) * c0 / 2 := by linarith [hc_rel]
          calc -(3 * (c1 / Real.sqrt 3)) + 2 * (Real.sqrt 3 * c0)
              = (-3 * c1 + 2 * (Real.sqrt 3 * Real.sqrt 3) * c0) / Real.sqrt 3 := by
                field_simp [hs3_ne]
            _ = (-3 * c1 + 6 * c0) / Real.sqrt 3 := by
                rw [Real.mul_self_sqrt (by norm_num)]; ring
            _ = (-3 * ((Real.sqrt 13 - 1) * c0 / 2) + 6 * c0) / Real.sqrt 3 := by rw [hc1']
            _ = (3 * ((5 - Real.sqrt 13) / 2) * c0) / Real.sqrt 3 := by ring
            _ = ((Real.sqrt 3 * Real.sqrt 3) * ((5 - Real.sqrt 13) / 2) * c0) / Real.sqrt 3 := by
                rw [Real.mul_self_sqrt (by norm_num)]
            _ = Real.sqrt 3 * c0 * ((5 - Real.sqrt 13) / 2) := by
                field_simp [hs3_ne]
        have hL : (⟨0, -1, 1, -1⟩ : Quaternion ℝ) *
              ((-(c1 / Real.sqrt 3)) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) +
              ((2 : ℝ) : Quaternion ℝ) * ((Real.sqrt 3 * c0 : ℝ) : Quaternion ℝ) =
            ⟨-(3 * (c1 / Real.sqrt 3)) + 2 * (Real.sqrt 3 * c0), 0, 0, 0⟩ := by
          ext <;> simp; ring
        have hR : ((Real.sqrt 3 * c0 : ℝ) : Quaternion ℝ) * (lam2 : Quaternion ℝ) =
            ⟨Real.sqrt 3 * c0 * lam2, 0, 0, 0⟩ := by ext <;> simp
        rw [hL, hR, heq1]
  · rw [dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, Quaternion.star_mul_self]
    rw [hn0, hn1, ← Quaternion.coe_add]
    congr 1; ring
  · rw [hlam_diff]; dsimp [lam1]; field_simp [ne_of_gt hs13_pos]; nlinarith [hs13_sq]
  · rw [hlam_diff]; dsimp [lam1]; field_simp [ne_of_gt hs13_pos]; nlinarith [hs13_sq]

/-- Case-1 erratum disproof (`main.tex`, lines 286 and 288): the displayed intermediate fractions
$\frac{\lambda_1 - \lambda_2}{\lambda_1 - \lambda(M_j)}$ in Example 3.5 are the reciprocals of
the true eigenvector-eigenvalue identity ratios and do not equal $\frac{\sqrt{13}+13}{26}$ or
$\frac{13-\sqrt{13}}{26}$. -/
theorem example35_inverted_fraction_counterexample :
    let lam1 : ℝ := (5 + Real.sqrt 13) / 2
    let lam2 : ℝ := (5 - Real.sqrt 13) / 2
    (lam1 - lam2) / (lam1 - 2) ≠ (Real.sqrt 13 + 13) / 26 ∧
    (lam1 - lam2) / (lam1 - 3) ≠ (13 - Real.sqrt 13) / 26 := by
  intro lam1 lam2
  have hs13_sq : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
  have hs13_gt3 : 3 < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
  have hden1 : lam1 - 2 ≠ 0 := by dsimp [lam1]; linarith
  have hden2 : lam1 - 3 ≠ 0 := by dsimp [lam1]; linarith
  constructor
  · intro heq
    have hmul : 26 * (lam1 - lam2) = (Real.sqrt 13 + 13) * (lam1 - 2) := by
      have h := congrArg (fun x ↦ x * (26 * (lam1 - 2))) heq
      field_simp [hden1] at h; linarith
    dsimp [lam1, lam2] at hmul; nlinarith [hs13_sq]
  · intro heq
    have hmul : 26 * (lam1 - lam2) = (13 - Real.sqrt 13) * (lam1 - 3) := by
      have h := congrArg (fun x ↦ x * (26 * (lam1 - 3))) heq
      field_simp [hden2] at h; linarith
    dsimp [lam1, lam2] at hmul; nlinarith [hs13_sq]

end Papers.arxiv_2203_02273

end
