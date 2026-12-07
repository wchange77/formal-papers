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

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2203_02273.EigenvectorEigenvalue
public import Papers.arxiv_2203_02273.RowAdjugate

/-!
# Repaired Quaternionic Adjugate, Eigenvector Recovery, and Examples

This module formalizes the quaternionic adjugate theory, eigenvector calculation theorems,
complex-field specialization, component reconstruction formulas, and Section 3.2 / Section 4
verification and erratum disproofs from Yuchao He, Mengda Wu, and Yonghui Xia (`arXiv:2203.02273`).

## Main declarations

- `Papers.arxiv_2203_02273.qadj`: basis-independent spectral/characteristic-polynomial adjugate
  on quaternion Hermitian matrices, repairing Definition 3.8 for $n \ge 3$ while coinciding with
  `paperQadj` for $n = 2$ (`paperQadj_eq_qadj_two`).
- `Papers.arxiv_2203_02273.qadj_mul_self`, `Papers.arxiv_2203_02273.mul_qadj_self`:
  Lemma 3.9.
- `Papers.arxiv_2203_02273.qadj_eigenvalue_mul_one_sub`: Theorem 3.10.
- `Papers.arxiv_2203_02273.qadj_map_ofComplex`,
  `Papers.arxiv_2203_02273.complex_adjugate_eigenvalue_identity`: Corollary 3.11.
- `Papers.arxiv_2203_02273.qadj_diag_entry`, `Papers.arxiv_2203_02273.qadj_offDiag_entry`,
  `Papers.arxiv_2203_02273.eigenvector_reconstruct_of_qadj`: Equations (3.10)–(3.11).
- `Papers.arxiv_2203_02273.eq310_missing_conjugate_counterexample`,
  `Papers.arxiv_2203_02273.phiMatrix_quat_smul_not_real_smul`: Case-1 erratum disproofs for
  Eq. (3.10) and Section 4 item (i).
- `Papers.arxiv_2203_02273.example312_verify`: Example 3.12.

## Source correspondence

- Section 3.2 (`main.tex`, lines 344–402): Lemma 3.9,
  Theorem 3.10, Corollary 3.11, Equations (3.10)–(3.11), and Example 3.12.
- Section 4 (`main.tex`, lines 420–421): item (i) scalar
  domain note.

## Formalization Notes

- Definition 3.8 / Lemma 3.9 / Theorem 3.10 (`main.tex`, lines 331–356): `paperQadj` fails for
  $n \ge 3$ (`RowAdjugate.paperQadj_three_counterexample`); `qadj` provides the repaired
  quaternionic adjugate coinciding with `paperQadj` for $n = 2$ and satisfying Lemma 3.9,
  Theorem 3.10, and Corollary 3.11 for all $n$.
- Equation (3.10) (`main.tex`, line 378): omits the conjugate bar on $v_{iq}$
  (`eq310_missing_conjugate_counterexample`).
- Section 4, item (i) (`main.tex`, lines 420–421): states $\Phi(m A) = m \Phi(A)$ for
  $m \in \mathbb{Q}$ instead of $m \in \mathbb{R}$ (`phiMatrix_quat_smul_not_real_smul`).
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix Polynomial

/-! ### 1. Basis-Independent Quaternionic Adjugate `qadj` -/

private lemma sum_coe_real_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : Quaternion ℝ) = ((∑ i ∈ s, f i : ℝ) : Quaternion ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma real_coe_smul_mat {n : ℕ} (r : ℝ)
    (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (r : Quaternion ℝ) • M = r • M := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Quaternion.coe_mul_eq_smul]

private noncomputable def polyEvalMat {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (p : ℝ[X]) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  p.sum fun k c ↦ c • M ^ k

private lemma polyEvalMat_conj {n : ℕ}
    {U : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ)))
    (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (p : ℝ[X]) :
    polyEvalMat (U * M * Uᴴ) p = U * polyEvalMat M p * Uᴴ := by
  have hUm := hU
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUm
  have hpow : ∀ k : ℕ, (U * M * Uᴴ) ^ k = U * M ^ k * Uᴴ := by
    intro k
    induction k with
    | zero => simp [pow_zero, hUm.2]
    | succ k ih =>
      calc (U * M * Uᴴ) ^ (k + 1)
          = (U * M * Uᴴ) ^ k * (U * M * Uᴴ) := pow_succ _ k
        _ = (U * M ^ k * Uᴴ) * (U * M * Uᴴ) := by rw [ih]
        _ = U * M ^ k * (Uᴴ * U) * M * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (M ^ k * M) * Uᴴ := by rw [hUm.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * M ^ (k + 1) * Uᴴ := by rw [← pow_succ]
  simp only [polyEvalMat, Polynomial.sum, Matrix.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpow k, Matrix.mul_smul, Matrix.smul_mul]

private lemma polyEvalMat_diagonal {n : ℕ} (d : Fin n → ℝ) (p : ℝ[X]) :
    polyEvalMat (Matrix.diagonal fun j ↦ (d j : Quaternion ℝ)) p =
      Matrix.diagonal fun j ↦ ((p.eval (d j) : ℝ) : Quaternion ℝ) := by
  have hpow : ∀ k : ℕ,
      (Matrix.diagonal fun j : Fin n ↦ (d j : Quaternion ℝ)) ^ k =
        Matrix.diagonal fun j ↦ ((d j ^ k : ℝ) : Quaternion ℝ) := by
    intro k
    induction k with
    | zero =>
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;> simp [pow_zero, hij]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
      congr 1
      refine funext fun j ↦ ?_
      rw [← Quaternion.coe_mul, ← pow_succ]
  refine Matrix.ext fun i j ↦ ?_
  simp only [polyEvalMat, Polynomial.sum, Matrix.sum_apply, Matrix.smul_apply, hpow]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
    rw [sum_coe_real_local, Polynomial.eval_eq_sum, Polynomial.sum]
  · simp [hij]

private lemma roots_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (X - C (f i))).roots = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne : (∏ i ∈ s, (X - C (f i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (f i)
    have hmul : (X - C (f a)) * (∏ i ∈ s, (X - C (f i))) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero (f a)) hne
    rw [Finset.prod_insert ha, Polynomial.roots_mul hmul, Polynomial.roots_X_sub_C, ih,
      Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]

private lemma prod_X_sub_C_eq_of_unitary_diag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian)
    {U : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))} {lam : Fin n → ℝ}
    (hdiag : U.1ᴴ * A * U.1 = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ))) :
    (∏ k : Fin n, (X - C (lam k))) =
      ∏ k : Fin n, (X - C (Matrix.quatHermitianEigenvalues A hA k)) := by
  obtain ⟨V, hV, hfac⟩ := Matrix.exists_unitary_mul_diagonal_quatHermitianEigenvalues A hA
  have hVm := hV
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hVm
  let mu : Fin n → ℝ := Matrix.quatHermitianEigenvalues A hA
  have hdiagV : Vᴴ * A * V = Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ)) := by
    calc Vᴴ * A * V
        = Vᴴ * (V * Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ)) * Vᴴ) * V := by rw [hfac]
      _ = (Vᴴ * V) * Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ)) * (Vᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k ↦ (mu k : Quaternion ℝ)) := by
          rw [hVm.1, Matrix.one_mul, Matrix.mul_one]
  have hcp1 := charpoly_phiMatrix hdiag
  have hcp2 := charpoly_phiMatrix (V := ⟨V, hV⟩) hdiagV
  have hpow4 : (∏ k : Fin n, (X - C (lam k))) ^ 4 = (∏ k : Fin n, (X - C (mu k))) ^ 4 := by
    rw [← Finset.prod_pow, ← hcp1, hcp2, Finset.prod_pow]
  have hroots4 := congrArg Polynomial.roots hpow4
  rw [Polynomial.roots_pow, Polynomial.roots_pow] at hroots4
  have hroots : (∏ k : Fin n, (X - C (lam k))).roots =
      (∏ k : Fin n, (X - C (mu k))).roots := by
    refine Multiset.ext.mpr fun r ↦ ?_
    have hc := congrArg (Multiset.count r) hroots4
    simp only [Multiset.count_nsmul] at hc
    omega
  rw [roots_prod_X_sub_C, roots_prod_X_sub_C] at hroots
  have hprod_map : ∀ g : Fin n → ℝ,
      (∏ k : Fin n, (X - C (g k))) = ((Finset.univ.val.map g).map (fun r ↦ X - C r)).prod := by
    intro g
    rw [Multiset.map_map]
    rfl
  rw [hprod_map lam, hprod_map mu, hroots]

private lemma divX_eval_prod_X_sub_C {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    (∏ k : Fin n, (X - C (lam k))).divX.eval (lam j) =
      (-1 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.univ.erase j, lam k := by
  let p : ℝ[X] := ∏ k : Fin n, (X - C (lam k))
  let Q : ℝ[X] := ∏ k ∈ Finset.univ.erase j, (X - C (lam k))
  have hp : p = (X - C (lam j)) * Q :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ X - C (lam k)) (Finset.mem_univ j)).symm
  have hQ0 : Q.eval 0 = (-1 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.univ.erase j, lam k := by
    dsimp [Q]
    rw [Polynomial.eval_prod]
    have hneg : ∀ k : Fin n, (X - C (lam k)).eval 0 = -1 * lam k := fun k ↦ by simp
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hmain : p.divX.eval (lam j) = Q.eval 0 := by
    by_cases h0 : lam j = 0
    · have hpX : p = X * Q := by rw [hp, h0, map_zero, sub_zero]
      have hid := Polynomial.X_mul_divX_add p
      have hcoeff0 : p.coeff 0 = 0 := by rw [hpX]; simp
      rw [hcoeff0, map_zero, add_zero] at hid
      nth_rw 2 [hpX] at hid
      have hdiv : p.divX = Q := mul_left_cancel₀ Polynomial.X_ne_zero hid
      rw [hdiv, h0]
    · have hid := congrArg (Polynomial.eval (lam j)) (Polynomial.X_mul_divX_add p)
      have hp_eval : p.eval (lam j) = 0 := by rw [hp]; simp
      have hp_eval0 : p.coeff 0 = -lam j * Q.eval 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, hp, Polynomial.eval_mul]
        simp
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        hp_eval, hp_eval0] at hid
      have hmul : lam j * p.divX.eval (lam j) = lam j * Q.eval 0 := by linarith
      exact mul_left_cancel₀ h0 hmul
  exact hmain.trans hQ0

/-- Repaired basis-independent quaternionic adjugate of a quaternion Hermitian matrix
$A \in \mathbb{H}^{n \times n}$, defined from the canonical ordered spectrum
$\lambda_k(A) = \mathrm{quatHermitianEigenvalues}(A)$ by
$\mathrm{qadj}(A) = (-1)^{n-1} q_A(A)$ where $p_A(X) = \prod_{k=1}^n (X - \lambda_k(A))$ and
$X q_A(X) = p_A(X) - p_A(0)$. For every unitary diagonalization $U^* A U = \mathrm{diag}(\lambda)$,
$\mathrm{qadj}(A) = U\,\mathrm{diag}\!\left(\prod_{k \ne j} \lambda_k\right) U^*$. -/
noncomputable def qadj {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (-1 : ℝ) ^ (n - 1) •
    ((∏ k : Fin n, (X - C (Matrix.quatHermitianEigenvalues A hA k))).divX.sum fun k c ↦ c • A ^ k)

theorem qadj_def {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    qadj hA =
      (-1 : ℝ) ^ (n - 1) •
        ((∏ k : Fin n, (X - C (Matrix.quatHermitianEigenvalues A hA k))).divX.sum
          fun k c ↦ c • A ^ k) := by
  unfold qadj
  rfl

private lemma qadj_eq_polyEvalMat {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : A.IsHermitian) :
    qadj hA =
      (-1 : ℝ) ^ (n - 1) •
        polyEvalMat A (∏ k : Fin n, (X - C (Matrix.quatHermitianEigenvalues A hA k))).divX := by
  rw [qadj_def]
  rfl

private lemma qadj_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    qadj hA = qadj hB := by
  subst hAB
  rfl

private lemma eq_mul_diagonal_mul_conjTranspose {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {U : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))} {lam : Fin n → ℝ}
    (hdiag : U.1ᴴ * A * U.1 = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ))) :
    A = U.1 * Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) * U.1ᴴ := by
  have hU := U.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU
  calc A = (U.1 * U.1ᴴ) * A * (U.1 * U.1ᴴ) := by rw [hU.2, Matrix.one_mul, Matrix.mul_one]
    _ = U.1 * (U.1ᴴ * A * U.1) * U.1ᴴ := by simp only [Matrix.mul_assoc]
    _ = U.1 * Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) * U.1ᴴ := by rw [hdiag]

/-- Spectral decomposition of `qadj` under any unitary diagonalization
$U^* A U = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$:
$$\mathrm{qadj}(A) = U\,\mathrm{diag}\!\left(\prod_{k \ne j} \lambda_k\right) U^*.$$ -/
theorem qadj_eq_unitary_mul_diagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian)
    {U : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))} {lam : Fin n → ℝ}
    (hdiag : U.1ᴴ * A * U.1 = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ))) :
    qadj hA =
      U.1 * Matrix.diagonal (fun j ↦ ((∏ k ∈ Finset.univ.erase j, lam k : ℝ) : Quaternion ℝ)) *
        U.1ᴴ := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    have hA_eq := eq_mul_diagonal_mul_conjTranspose hdiag
    rw [qadj_eq_polyEvalMat, ← prod_X_sub_C_eq_of_unitary_diag hA hdiag]
    nth_rw 1 [hA_eq]
    rw [polyEvalMat_conj U.2, polyEvalMat_diagonal, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq,
        divX_eval_prod_X_sub_C, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      congr 1
      have hm : m + 1 - 1 = m := by omega
      rw [hm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    · simp [hij]

/-- `qadj hA` is Hermitian whenever $A$ is Hermitian. -/
theorem qadj_isHermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (qadj hA).IsHermitian := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
  rw [qadj_eq_unitary_mul_diagonal hA hdiag, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hD : (Matrix.diagonal (fun j : Fin n ↦
      ((∏ k ∈ Finset.univ.erase j, lam k : ℝ) : Quaternion ℝ)))ᴴ =
      Matrix.diagonal (fun j ↦ ((∏ k ∈ Finset.univ.erase j, lam k : ℝ) : Quaternion ℝ)) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [hD]

private lemma eq_coe_re_of_star_eq {q : Quaternion ℝ} (hq : star q = q) :
    q = (q.re : Quaternion ℝ) := by
  have h1 := congrArg QuaternionAlgebra.imI hq
  have h2 := congrArg QuaternionAlgebra.imJ hq
  have h3 := congrArg QuaternionAlgebra.imK hq
  simp at h1 h2 h3
  ext <;> simp <;> linarith

/-- For $2 \times 2$ quaternion Hermitian matrices, `paperQadj` (Definition 3.8) coincides with
the repaired spectral adjugate `qadj`. -/
theorem paperQadj_eq_qadj_two {A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)}
    (hA : A.IsHermitian) :
    paperQadj A = qadj hA := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
  have hU := U.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU
  have hA_eq := eq_mul_diagonal_mul_conjTranspose hdiag
  have htr : ((lam 0 + lam 1 : ℝ) : Quaternion ℝ) = A 0 0 + A 1 1 := by
    have htrU : (A 0 0).re + (A 1 1).re = lam 0 + lam 1 := by
      have hre : ∀ i : Fin 2,
          (A i i).re = lam 0 * Quaternion.normSq (U.1 i 0) +
            lam 1 * Quaternion.normSq (U.1 i 1) := by
        intro i
        have hAi := congrFun (congrFun hA_eq i) i
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply] at hAi
        have hre_eq := congrArg QuaternionAlgebra.re hAi
        have hi01 : i = 0 ∨ i = 1 := by
          rcases i with ⟨k, hk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk1 | hk1
          · left; exact Fin.ext (Nat.lt_one_iff.mp hk1)
          · right; exact Fin.ext hk1
        rcases hi01 with rfl | rfl <;>
          (simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero,
            add_zero, zero_add, Quaternion.re_add, Quaternion.re_mul, Quaternion.imI_mul,
            Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe,
            Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_star, Quaternion.imI_star,
            Quaternion.imJ_star, Quaternion.imK_star] at hre_eq;
            rw [Quaternion.normSq_def', Quaternion.normSq_def']; linarith)
      have hcol0 : Quaternion.normSq (U.1 0 0) + Quaternion.normSq (U.1 1 0) = 1 := by
        have h00 := congrArg QuaternionAlgebra.re (congrFun (congrFun hU.1 0) 0)
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply_eq, Quaternion.re_one, Quaternion.re_add, Quaternion.re_mul,
          Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star] at h00
        rw [Quaternion.normSq_def', Quaternion.normSq_def']
        linarith
      have hcol1 : Quaternion.normSq (U.1 0 1) + Quaternion.normSq (U.1 1 1) = 1 := by
        have h11 := congrArg QuaternionAlgebra.re (congrFun (congrFun hU.1 1) 1)
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply_eq, Quaternion.re_one, Quaternion.re_add, Quaternion.re_mul,
          Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star] at h11
        rw [Quaternion.normSq_def', Quaternion.normSq_def']
        linarith
      rw [hre 0, hre 1]
      calc lam 0 * Quaternion.normSq (U.1 0 0) + lam 1 * Quaternion.normSq (U.1 0 1) +
            (lam 0 * Quaternion.normSq (U.1 1 0) + lam 1 * Quaternion.normSq (U.1 1 1))
          = lam 0 * (Quaternion.normSq (U.1 0 0) + Quaternion.normSq (U.1 1 0)) +
            lam 1 * (Quaternion.normSq (U.1 0 1) + Quaternion.normSq (U.1 1 1)) := by ring
        _ = lam 0 + lam 1 := by rw [hcol0, hcol1]; ring
    have hA00 : A 0 0 = ((A 0 0).re : Quaternion ℝ) :=
      eq_coe_re_of_star_eq
        (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq 0) 0)
    have hA11 : A 1 1 = ((A 1 1).re : Quaternion ℝ) :=
      eq_coe_re_of_star_eq
        (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq 1) 1)
    rw [← htrU, Quaternion.coe_add, ← hA00, ← hA11]
  have hsum_mat : qadj hA + A = ((lam 0 + lam 1 : ℝ) : Quaternion ℝ) • 1 := by
    rw [qadj_eq_unitary_mul_diagonal hA hdiag, hA_eq]
    have h0e : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1e : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have hdiag_sum :
        Matrix.diagonal (fun j : Fin 2 ↦
            ((∏ k ∈ Finset.univ.erase j, lam k : ℝ) : Quaternion ℝ)) +
          Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) =
          ((lam 0 + lam 1 : ℝ) : Quaternion ℝ) • 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [h0e, h1e, add_comm]
    calc U.1 * Matrix.diagonal (fun j : Fin 2 ↦
            ((∏ k ∈ Finset.univ.erase j, lam k : ℝ) : Quaternion ℝ)) * U.1ᴴ +
          U.1 * Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) * U.1ᴴ
        = U.1 * (Matrix.diagonal (fun j : Fin 2 ↦
            ((∏ k ∈ Finset.univ.erase j, lam k : ℝ) : Quaternion ℝ)) +
            Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ))) * U.1ᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U.1 * ((lam 0 + lam 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ))) * U.1ᴴ := by
          rw [hdiag_sum, real_coe_smul_mat]
      _ = (lam 0 + lam 1 : ℝ) • (U.1 * U.1ᴴ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = ((lam 0 + lam 1 : ℝ) : Quaternion ℝ) • 1 := by rw [hU.2, ← real_coe_smul_mat]
  have hqadj : qadj hA = ((lam 0 + lam 1 : ℝ) : Quaternion ℝ) • 1 - A := eq_sub_of_add_eq hsum_mat
  rw [hqadj]
  refine Matrix.ext fun j i ↦ ?_
  rw [paperQadj_apply]
  fin_cases j <;> fin_cases i <;> simp [rowExpansion_one, htr]

/-! ### 2. Lemma 3.9, Theorem 3.10, and Corollary 3.11 -/

/-- Lemma 3.9 (`\label{qadj2}`, left identity): for any quaternion Hermitian
matrix $A \in \mathbb{H}^{n \times n}$, $\mathrm{qadj}(A) A = (\det A) E_n$. -/
theorem qadj_mul_self {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    qadj hA * A = qdet A • 1 := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
  have hU := U.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU
  have hA_eq := eq_mul_diagonal_mul_conjTranspose hdiag
  rw [qadj_eq_unitary_mul_diagonal hA hdiag, qdet_eq_prod_of_unitary_diag hA U.2 hdiag]
  nth_rw 1 [hA_eq]
  calc (U.1 * Matrix.diagonal (fun j ↦ ((∏ k ∈ Finset.univ.erase j, lam k : ℝ) : Quaternion ℝ)) *
          U.1ᴴ) * (U.1 * Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) * U.1ᴴ)
      = U.1 * (Matrix.diagonal (fun j ↦ ((∏ k ∈ Finset.univ.erase j, lam k : ℝ) : Quaternion ℝ)) *
          (U.1ᴴ * U.1) * Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ))) * U.1ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U.1 * (Matrix.diagonal fun _ ↦ ((∏ k : Fin n, lam k : ℝ) : Quaternion ℝ)) * U.1ᴴ := by
        rw [hU.1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        refine congrArg (fun M ↦ U.1 * M * U.1ᴴ) (congrArg Matrix.diagonal (funext fun j ↦ ?_))
        rw [← Quaternion.coe_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    _ = (∏ i : Fin n, lam i : ℝ) • (U.1 * 1 * U.1ᴴ) := by
        have hdiag_c :
            Matrix.diagonal (fun _ : Fin n ↦ ((∏ k : Fin n, lam k : ℝ) : Quaternion ℝ)) =
              (∏ k : Fin n, lam k : ℝ) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
          refine Matrix.ext fun i j ↦ ?_
          by_cases hij : i = j <;> simp [hij, ← Quaternion.coe_mul_eq_smul]
        rw [hdiag_c, Matrix.mul_smul, Matrix.smul_mul]
    _ = ((∏ i : Fin n, lam i : ℝ) : Quaternion ℝ) • 1 := by
        rw [Matrix.mul_one, hU.2, ← real_coe_smul_mat]

/-- Lemma 3.9 (`\label{qadj2}`, right identity): for any quaternion Hermitian
matrix $A \in \mathbb{H}^{n \times n}$, $A\,\mathrm{qadj}(A) = (\det A) E_n$. -/
theorem mul_qadj_self {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    A * qadj hA = qdet A • 1 := by
  have hL := congrArg Matrix.conjTranspose (qadj_mul_self hA)
  rw [Matrix.conjTranspose_mul, hA.eq, (qadj_isHermitian hA).eq] at hL
  have hqdet_real : star (qdet A) = qdet A := by
    obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
    rw [qdet_eq_prod_of_unitary_diag hA U.2 hdiag]
    simp
  have hR : (qdet A • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))ᴴ = qdet A • 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · simp [hij, Matrix.conjTranspose_apply, hqdet_real]
    · simp [hij, Ne.symm hij, Matrix.conjTranspose_apply]
  exact hL.trans hR

private lemma unitary_of_orthonormal_cols {n : ℕ} (v : Fin n → Fin n → Quaternion ℝ)
    (hv_orth : IsQuatOrthonormal v) :
    (Matrix.of fun p q ↦ v q p) ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  let V : Matrix (Fin n) (Fin n) (Quaternion ℝ) := Matrix.of fun p q ↦ v q p
  have hV1 : Vᴴ * V = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [isQuatOrthonormal_iff] at hv_orth
    simpa [dotProduct, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      hv_orth i j
  have hphiV1 : (phiMatrix V)ᵀ * phiMatrix V = 1 := by
    rw [← phiMatrix_conjTranspose, ← phiMatrix_mul, hV1, phiMatrix_one]
  have hphiV2 : phiMatrix V * (phiMatrix V)ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4 × Fin n))).mpr hphiV1
  have hV2 : V * Vᴴ = 1 := by
    apply phiMatrix_injective
    rw [phiMatrix_mul, phiMatrix_conjTranspose, hphiV2, phiMatrix_one]
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  exact ⟨hV1, hV2⟩

/-- Real scalar shift $(r E_n - A)$ remains Hermitian whenever $A$ is Hermitian. -/
theorem shift_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : A.IsHermitian) (r : ℝ) :
    ((r : Quaternion ℝ) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) - A).IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrFun (congrFun hA.eq i) j
  simp only [Matrix.conjTranspose_apply] at hij ⊢
  by_cases h : i = j
  · subst h; simp [hij]
  · simp [h, Ne.symm h, hij]

private lemma shift_unitary_diag_of_eigenpairs {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (lam : Fin n → ℝ)
    (v : Fin n → Fin n → Quaternion ℝ) (hv_orth : IsQuatOrthonormal v)
    (hv_eig : ∀ k : Fin n, A.IsRightEigenpair (v k) (lam k : Quaternion ℝ)) (r : ℝ) :
    let V : Matrix (Fin n) (Fin n) (Quaternion ℝ) := Matrix.of fun p q ↦ v q p
    Vᴴ * ((r : Quaternion ℝ) • 1 - A) * V =
      Matrix.diagonal fun k ↦ ((r - lam k : ℝ) : Quaternion ℝ) := by
  intro V
  have hV := unitary_of_orthonormal_cols v hv_orth
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hV
  have hAV : A * V = V * Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) := by
    refine Matrix.ext fun p q ↦ ?_
    have heig := (Matrix.isRightEigenpair_iff A _ _).mp (hv_eig q) |>.2
    have hpq := congrFun heig p
    simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply] using hpq
  have hVAV : Vᴴ * A * V = Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) := by
    calc Vᴴ * A * V = Vᴴ * (A * V) := by rw [Matrix.mul_assoc]
      _ = Vᴴ * (V * Matrix.diagonal _) := by rw [hAV]
      _ = (Vᴴ * V) * Matrix.diagonal _ := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal _ := by rw [hV.1, Matrix.one_mul]
  calc Vᴴ * ((r : Quaternion ℝ) • 1 - A) * V
      = Vᴴ * (r • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) - A) * V := by
        rw [real_coe_smul_mat]
    _ = r • (Vᴴ * V) - Vᴴ * A * V := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = (r : Quaternion ℝ) • 1 - Matrix.diagonal (fun k ↦ (lam k : Quaternion ℝ)) := by
        rw [hV.1, hVAV, ← real_coe_smul_mat]
    _ = Matrix.diagonal fun k ↦ ((r - lam k : ℝ) : Quaternion ℝ) := by
        refine Matrix.ext fun a b ↦ ?_
        by_cases hab : a = b <;> simp [hab]

/-- Spectral sum identity for $\mathrm{qadj}(\lambda E_n - A)$ (`main.tex`, Equation `\label{111}`,
line 365): for any real $\lambda \in \mathbb{R}$ and orthonormal right eigenbasis $(v_j, \lambda_j)$
of Hermitian $A$,
$$\mathrm{qadj}(\lambda E_n - A) =
\sum_{j=1}^n \prod_{k \ne j} (\lambda - \lambda_k) v_j v_j^*.$$ -/
theorem qadj_shift_eq_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : A.IsHermitian) {lam : Fin n → ℝ} {v : Fin n → Fin n → Quaternion ℝ}
    (hv_orth : IsQuatOrthonormal v)
    (hv_eig : ∀ k : Fin n, A.IsRightEigenpair (v k) (lam k : Quaternion ℝ))
    (r : ℝ) :
    qadj (shift_isHermitian hA r) =
      ∑ j : Fin n,
        (∏ k ∈ Finset.univ.erase j, (r - lam k) : ℝ) •
          Matrix.of fun p q ↦ v j p * star (v j q) := by
  let V : Matrix (Fin n) (Fin n) (Quaternion ℝ) := Matrix.of fun p q ↦ v q p
  have hV := unitary_of_orthonormal_cols v hv_orth
  have hdiag := shift_unitary_diag_of_eigenpairs lam v hv_orth hv_eig r
  rw [qadj_eq_unitary_mul_diagonal (shift_isHermitian hA r) (U := ⟨V, hV⟩) hdiag]
  refine Matrix.ext fun p q ↦ ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, V]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← real_coe_mul_comm, mul_assoc, Quaternion.coe_mul_eq_smul]

/-- Theorem 3.10: for any quaternion Hermitian matrix
$A \in \mathbb{H}^{n \times n}$ with real right eigenvalues $\lambda_1, \dots, \lambda_n$ and
orthonormal right eigenvectors $v_1, \dots, v_n$,
$$\mathrm{qadj}(\lambda_i(A) E_n - A) =
\prod_{k \ne i} (\lambda_i(A) - \lambda_k(A)) v_i v_i^*.$$ -/
theorem qadj_eigenvalue_mul_one_sub {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian)
    {lam : Fin n → ℝ} {v : Fin n → Fin n → Quaternion ℝ}
    (hv_orth : IsQuatOrthonormal v)
    (hv_eig : ∀ k : Fin n, A.IsRightEigenpair (v k) (lam k : Quaternion ℝ))
    (i : Fin n) :
    qadj (shift_isHermitian hA (lam i)) =
      (∏ k ∈ Finset.univ.erase i, (lam i - lam k) : ℝ) •
        Matrix.of fun p q ↦ v i p * star (v i q) := by
  rw [qadj_shift_eq_sum hA hv_orth hv_eig (lam i)]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
  have hprod0 : (∏ k ∈ Finset.univ.erase j, (lam i - lam k) : ℝ) = 0 :=
    Finset.prod_eq_zero hi_mem (sub_self _)
  rw [hprod0, zero_smul]

/-- Theorem 3.10, canonical ordered-spectrum form using
`Matrix.quatHermitianEigenvalues`. -/
theorem qadj_quatHermitianEigenvalues_mul_one_sub {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) (i : Fin n)
    {U : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))}
    (hfac : A =
      U.1 * Matrix.diagonal (fun k ↦ (Matrix.quatHermitianEigenvalues A hA k : Quaternion ℝ)) *
        U.1ᴴ) :
    qadj (shift_isHermitian hA (Matrix.quatHermitianEigenvalues A hA i)) =
      (∏ k ∈ Finset.univ.erase i,
          (Matrix.quatHermitianEigenvalues A hA i - Matrix.quatHermitianEigenvalues A hA k) : ℝ) •
        Matrix.of fun p q ↦ U.1 p i * star (U.1 q i) := by
  have hU := U.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU
  let D : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
    Matrix.diagonal fun k ↦ (Matrix.quatHermitianEigenvalues A hA k : Quaternion ℝ)
  have hdiag : U.1ᴴ * A * U.1 = D := by
    calc U.1ᴴ * A * U.1
        = U.1ᴴ * (U.1 * D * U.1ᴴ) * U.1 := by rw [hfac]
      _ = (U.1ᴴ * U.1) * D * (U.1ᴴ * U.1) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
  exact qadj_eigenvalue_mul_one_sub hA (isQuatOrthonormal_cols_of_mem_unitary U.2)
    (isRightEigenpair_col_of_unitary_diag hdiag) i

private lemma ofComplex_star (z : ℂ) :
    Quaternion.ofComplex (star z) = star (Quaternion.ofComplex z) := by
  ext <;> simp

private lemma ofComplex_injective : Function.Injective Quaternion.ofComplex := by
  intro z w h
  exact Complex.ext
    (by simpa using congrArg QuaternionAlgebra.re h)
    (by simpa using congrArg QuaternionAlgebra.imI h)

/-- Embedding a complex Hermitian matrix via `Quaternion.ofComplex` yields a quaternion Hermitian
matrix. -/
theorem isHermitian_map_ofComplex {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.IsHermitian) :
    (C.map Quaternion.ofComplex).IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrFun (congrFun hC.eq i) j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at hij ⊢
  rw [← ofComplex_star, hij]

/-- Complex-field reduction of `qadj` (`main.tex`, line 369): for any complex Hermitian matrix
$C \in \mathbb{C}^{n \times n}$, embedding $C$ into $\mathbb{H}^{n \times n}$ yields
$\mathrm{qadj}(C) = \mathrm{adj}(C)$. -/
theorem qadj_map_ofComplex {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian) :
    qadj (isHermitian_map_ofComplex hC) = C.adjugate.map Quaternion.ofComplex := by
  let Uc : Matrix (Fin n) (Fin n) ℂ := hC.eigenvectorUnitary
  let hUc : Uc ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := hC.eigenvectorUnitary.2
  have hUc_mem := hUc
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hUc_mem
  let mu : Fin n → ℝ := hC.eigenvalues
  let Dc : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k ↦ (mu k : ℂ)
  have hspec : C = Uc * Dc * Ucᴴ := by
    have hst := hC.spectral_theorem
    simpa [Uc, Dc, mu, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hst
  have hadjUc : Uc.adjugate = Uc.det • Ucᴴ := by
    have hmul := Matrix.mul_adjugate Uc
    have h := congrArg (Ucᴴ * ·) hmul
    rw [← Matrix.mul_assoc, hUc_mem.1, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
    exact h
  have hadjUcStar : (Ucᴴ).adjugate = (Ucᴴ).det • Uc := by
    have hmul := Matrix.mul_adjugate Ucᴴ
    have h := congrArg (Uc * ·) hmul
    rw [← Matrix.mul_assoc, hUc_mem.2, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
    exact h
  have hdet_prod : (Ucᴴ).det * Uc.det = 1 := by
    rw [← Matrix.det_mul, hUc_mem.1, Matrix.det_one]
  have hCadj : C.adjugate =
      Uc * Matrix.diagonal (fun j ↦ ((∏ k ∈ Finset.univ.erase j, mu k : ℝ) : ℂ)) * Ucᴴ := by
    rw [hspec, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadjUc, hadjUcStar,
      Matrix.adjugate_diagonal]
    calc ((Ucᴴ).det • Uc) *
            ((Matrix.diagonal fun j ↦ ∏ k ∈ Finset.univ.erase j, (mu k : ℂ)) * (Uc.det • Ucᴴ))
        = ((Ucᴴ).det * Uc.det) •
            (Uc * (Matrix.diagonal fun j ↦ ∏ k ∈ Finset.univ.erase j, (mu k : ℂ)) * Ucᴴ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (Ucᴴ).det,
            Matrix.mul_assoc]
      _ = Uc * (Matrix.diagonal fun j ↦ ((∏ k ∈ Finset.univ.erase j, mu k : ℝ) : ℂ)) * Ucᴴ := by
          rw [hdet_prod, one_smul]
          congr 2
          refine Matrix.ext fun i j ↦ ?_
          by_cases hij : i = j
          · subst hij; push_cast; rfl
          · simp [hij]
  let Uq : Matrix (Fin n) (Fin n) (Quaternion ℝ) := Uc.map Quaternion.ofComplex
  have hUq_star : Uqᴴ = Ucᴴ.map Quaternion.ofComplex := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Uq, Matrix.conjTranspose_apply, Matrix.map_apply]
    exact (ofComplex_star (Uc j i)).symm
  have hmap_mul : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      X.map Quaternion.ofComplex * Y.map Quaternion.ofComplex =
        (X * Y).map Quaternion.ofComplex := fun X Y ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℂ).map Quaternion.ofComplex = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hUq_mem : Uq ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hUq_star]
    exact ⟨by rw [hmap_mul, hUc_mem.1, hmap_one], by rw [hmap_mul, hUc_mem.2, hmap_one]⟩
  have hdiagQ : Uqᴴ * C.map Quaternion.ofComplex * Uq =
      Matrix.diagonal fun k ↦ (mu k : Quaternion ℝ) := by
    have hdiagC : Ucᴴ * C * Uc = Dc := by
      calc Ucᴴ * C * Uc = Ucᴴ * (Uc * Dc * Ucᴴ) * Uc := by rw [hspec]
        _ = (Ucᴴ * Uc) * Dc * (Ucᴴ * Uc) := by simp only [Matrix.mul_assoc]
        _ = Dc := by rw [hUc_mem.1, Matrix.one_mul, Matrix.mul_one]
    rw [hUq_star, hmap_mul, hmap_mul, hdiagC]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Dc]
    · simp [Dc, hij]
  have hofReal : ∀ r : ℝ, Quaternion.ofComplex (r : ℂ) = (r : Quaternion ℝ) := fun r ↦ by
    ext <;> simp
  rw [qadj_eq_unitary_mul_diagonal (isHermitian_map_ofComplex hC) (U := ⟨Uq, hUq_mem⟩) hdiagQ,
    hCadj, ← hmap_mul, ← hmap_mul, ← hUq_star]
  congr 2
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.map_apply, hofReal]
  · simp [hij]

/-- Corollary 3.11 (`\label{tao}`, Denton–Parke–Tao–Zhang adjugate identity): for a complex
Hermitian matrix $C \in \mathbb{C}^{n \times n}$ with eigenvalues $\lambda_1, \dots, \lambda_n \in
\mathbb{R}$ and orthonormal eigenvectors $v_1, \dots, v_n \in \mathbb{C}^n$,
$$\mathrm{adj}(\lambda_i E_n - C) = \prod_{k \ne i} (\lambda_i - \lambda_k) v_i v_i^*.$$ -/
theorem complex_adjugate_eigenvalue_identity {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian)
    {lam : Fin n → ℝ} {v : Fin n → Fin n → ℂ}
    (hv_orth : ∀ i j : Fin n, (∑ k : Fin n, star (v i k) * v j k) = if i = j then 1 else 0)
    (hv_eig : ∀ i : Fin n, C *ᵥ v i = (lam i : ℂ) • v i)
    (i : Fin n) :
    ((lam i : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - C).adjugate =
      (∏ k ∈ Finset.univ.erase i, (lam i - lam k) : ℝ) •
        Matrix.of fun p q ↦ v i p * star (v i q) := by
  let A : Matrix (Fin n) (Fin n) (Quaternion ℝ) := C.map Quaternion.ofComplex
  have hA : A.IsHermitian := isHermitian_map_ofComplex hC
  let vH : Fin n → Fin n → Quaternion ℝ := fun k p ↦ Quaternion.ofComplex (v k p)
  have hvH_orth : IsQuatOrthonormal vH := by
    rw [isQuatOrthonormal_iff]
    intro a b
    have h := congrArg Quaternion.ofComplex (hv_orth a b)
    simp only [map_sum, map_mul, ofComplex_star] at h
    by_cases hab : a = b
    · simpa [dotProduct, vH, hab] using h
    · simpa [dotProduct, vH, hab] using h
  have hvH_eig : ∀ k : Fin n, A.IsRightEigenpair (vH k) (lam k : Quaternion ℝ) := by
    intro k
    rw [Matrix.isRightEigenpair_iff]
    refine ⟨?_, ?_⟩
    · intro hz
      have hnorm := hv_orth k k
      have hk0 : ∀ p, v k p = 0 := fun p ↦
        ofComplex_injective (by simpa [vH] using congrFun hz p)
      simp [hk0] at hnorm
    · refine funext fun p ↦ ?_
      have hCp := congrArg Quaternion.ofComplex (congrFun (hv_eig k) p)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hCp
      have hof_coe : Quaternion.ofComplex (lam k : ℂ) = (lam k : Quaternion ℝ) := by simp
      rw [hof_coe, real_coe_mul_comm] at hCp
      simpa [A, vH, Matrix.mulVec, dotProduct] using hCp
  have hBC : (((lam i : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - C).map Quaternion.ofComplex) =
      (lam i : Quaternion ℝ) • 1 - A := by
    have hof_coe : Quaternion.ofComplex (lam i : ℂ) = (lam i : Quaternion ℝ) := by simp
    refine Matrix.ext fun p q ↦ ?_
    by_cases hpq : p = q
    · subst hpq; simp [A, map_sub, hof_coe, -Quaternion.coe_ofComplex]
    · simp [A, hpq, map_neg, -Quaternion.coe_ofComplex]
  have hB_herm : ((lam i : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hC.eq]
    simp
  have hqadj_eq := qadj_eigenvalue_mul_one_sub hA hvH_orth hvH_eig i
  have hqadj_C := qadj_map_ofComplex hB_herm
  have hcomb :
      ((lam i : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - C).adjugate.map Quaternion.ofComplex =
        (∏ k ∈ Finset.univ.erase i, (lam i - lam k) : ℝ) •
          Matrix.of fun p q ↦ vH i p * star (vH i q) := by
    rw [← hqadj_C, qadj_congr hBC _ (shift_isHermitian hA (lam i)), hqadj_eq]
  refine Matrix.ext fun p q ↦ ofComplex_injective ?_
  have hpq := congrFun (congrFun hcomb p) q
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, vH, ← ofComplex_star, ← map_mul,
    ← map_smul] at hpq
  simpa only [Matrix.smul_apply, Matrix.of_apply] using hpq

/-! ### 3. Equations (3.10)–(3.11) and Component Reconstruction -/

/-- Equation (3.10), diagonal part:
$(\mathrm{qadj}(\lambda_i E_n - A))_{pp} = \prod_{k \ne i} (\lambda_i - \lambda_k) |v_{ip}|^2$. -/
theorem qadj_diag_entry {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian)
    {lam : Fin n → ℝ} {v : Fin n → Fin n → Quaternion ℝ}
    (hv_orth : IsQuatOrthonormal v)
    (hv_eig : ∀ k : Fin n, A.IsRightEigenpair (v k) (lam k : Quaternion ℝ))
    (i p : Fin n) :
    qadj (shift_isHermitian hA (lam i)) p p =
      (((∏ k ∈ Finset.univ.erase i, (lam i - lam k)) *
          Quaternion.normSq (v i p) : ℝ) : Quaternion ℝ) := by
  rw [qadj_eigenvalue_mul_one_sub hA hv_orth hv_eig i]
  simp only [Matrix.smul_apply, Matrix.of_apply, ← Quaternion.coe_mul_eq_smul,
    Quaternion.self_mul_star, ← Quaternion.coe_mul]

/-- Equation (3.10), off-diagonal repaired part (`\label{matrix equal}`, with $\overline{v_{iq}}$):
$(\mathrm{qadj}(\lambda_i E_n - A))_{pq} =
\prod_{k \ne i} (\lambda_i - \lambda_k)\, v_{ip} \overline{v_{iq}}$. -/
theorem qadj_offDiag_entry {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian)
    {lam : Fin n → ℝ} {v : Fin n → Fin n → Quaternion ℝ}
    (hv_orth : IsQuatOrthonormal v)
    (hv_eig : ∀ k : Fin n, A.IsRightEigenpair (v k) (lam k : Quaternion ℝ))
    (i p q : Fin n) :
    qadj (shift_isHermitian hA (lam i)) p q =
      (∏ k ∈ Finset.univ.erase i, (lam i - lam k) : ℝ) • (v i p * star (v i q)) := by
  rw [qadj_eigenvalue_mul_one_sub hA hv_orth hv_eig i]
  rfl

/-- Case-1 erratum disproof (`main.tex`, line 378): without the conjugate bar on $v_{iq}$, the
off-diagonal formula $\prod_{k \ne i}(\lambda_i - \lambda_k) v_{ip} v_{iq}$ fails on genuine
quaternionic eigenvectors. On $A = \begin{pmatrix} 1 & -\mathbf{i} \\ \mathbf{i} & 1
\end{pmatrix}$ with eigenvalues $2, 0$ and orthonormal right eigenvectors
$v_0 = \frac{1}{\sqrt{2}}(1, \mathbf{i})^T$, $v_1 = \frac{1}{\sqrt{2}}(1, -\mathbf{i})^T$,
we have $\mathrm{qadj}(2 E_2 - A)_{0,1} = -\mathbf{i} \ne \mathbf{i} = 2 v_{0,0} v_{0,1}$. -/
theorem eq310_missing_conjugate_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
      Matrix.of ![![1, ⟨0, -1, 0, 0⟩], ![⟨0, 1, 0, 0⟩, 1]]
    let lam : Fin 2 → ℝ := ![2, 0]
    let v : Fin 2 → Fin 2 → Quaternion ℝ :=
      ![![(((Real.sqrt 2)⁻¹ : ℝ) : Quaternion ℝ), ((Real.sqrt 2)⁻¹ : ℝ) • ⟨0, 1, 0, 0⟩],
        ![(((Real.sqrt 2)⁻¹ : ℝ) : Quaternion ℝ), ((Real.sqrt 2)⁻¹ : ℝ) • ⟨0, -1, 0, 0⟩]]
    ∃ hA : A.IsHermitian,
      IsQuatOrthonormal v ∧
      (∀ k : Fin 2, A.IsRightEigenpair (v k) (lam k : Quaternion ℝ)) ∧
      qadj (shift_isHermitian hA (lam 0)) 0 1 ≠
        (∏ k ∈ Finset.univ.erase (0 : Fin 2), (lam 0 - lam k) : ℝ) • (v 0 0 * v 0 1) := by
  intro A lam v
  have hA : A.IsHermitian := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [A]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have horth : IsQuatOrthonormal v := by
    rw [isQuatOrthonormal_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> rw [dotProduct, Fin.sum_univ_two]
    · have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
        field_simp [hs2_ne]; linarith [hs2]
      ext <;> simp [v, h, -Quaternion.coe_inv]
    · ext <;> simp [v, -Quaternion.coe_inv]
    · ext <;> simp [v, -Quaternion.coe_inv]
    · have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
        field_simp [hs2_ne]; linarith [hs2]
      ext <;> simp [v, h, -Quaternion.coe_inv]
  have heig : ∀ k : Fin 2, A.IsRightEigenpair (v k) (lam k : Quaternion ℝ) := by
    intro k
    rw [Matrix.isRightEigenpair_iff]
    fin_cases k
    · refine ⟨fun hz ↦ ?_, funext fun a ↦ ?_⟩
      · have h0 := congrArg QuaternionAlgebra.re (congrFun hz 0)
        simp [v, -Quaternion.coe_inv] at h0
      · fin_cases a <;>
          (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two];
            simp only [A, v, lam, Matrix.of_apply];
            (ext <;> simp [-Quaternion.coe_inv]); ring)
    · refine ⟨fun hz ↦ ?_, funext fun a ↦ ?_⟩
      · have h0 := congrArg QuaternionAlgebra.re (congrFun hz 0)
        simp [v, -Quaternion.coe_inv] at h0
      · fin_cases a <;>
          (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two];
            simp only [A, v, lam, Matrix.of_apply];
            ext <;> simp [-Quaternion.coe_inv])
  refine ⟨hA, horth, heig, ?_⟩
  rw [qadj_offDiag_entry hA horth heig 0 0 1]
  intro heq
  have him := congrArg QuaternionAlgebra.imI heq
  have h0e : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h2inv : (2 : ℝ) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) = 1 := by
    field_simp [hs2_ne]; linarith [hs2]
  have him' : (-1 : ℝ) = 1 := by
    simpa [lam, v, h0e, -Quaternion.coe_inv, mul_assoc, h2inv] using him
  norm_num at him'

/-- Any right eigenvector $w$ of a quaternion Hermitian matrix with $w_m \ne 0$ can be
right-rescaled by a unit quaternion to a unit eigenvector $v$ whose $m$-th coordinate is strictly
positive and real (`main.tex`, lines 385–386). -/
theorem exists_positive_real_entry_eigenvector {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} {r : ℝ} {w : Fin n → Quaternion ℝ}
    (hw_norm : star w ⬝ᵥ w = 1)
    (hw_eig : A.IsRightEigenpair w (r : Quaternion ℝ))
    (m : Fin n) (hwm : w m ≠ 0) :
    ∃ v : Fin n → Quaternion ℝ,
      star v ⬝ᵥ v = 1 ∧
      A.IsRightEigenpair v (r : Quaternion ℝ) ∧
      0 < (v m).re ∧ v m = ((v m).re : Quaternion ℝ) := by
  let nm : ℝ := Real.sqrt (Quaternion.normSq (w m))
  have hnsq_pos : 0 < Quaternion.normSq (w m) :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (mt Quaternion.normSq_eq_zero.mp hwm))
  have hnm_pos : 0 < nm := Real.sqrt_pos.mpr hnsq_pos
  let q : Quaternion ℝ := ((nm⁻¹ : ℝ) : Quaternion ℝ) * star (w m)
  have hq_normSq : Quaternion.normSq q = 1 := by
    dsimp [q]
    rw [map_mul, Quaternion.normSq_coe, Quaternion.normSq_star]
    have hsq : nm ^ 2 = Quaternion.normSq (w m) := Real.sq_sqrt (le_of_lt hnsq_pos)
    rw [inv_pow, hsq, inv_mul_cancel₀ (ne_of_gt hnsq_pos)]
  have hq_ne : q ≠ 0 := by
    intro h0
    have h := congrArg Quaternion.normSq h0
    rw [hq_normSq, map_zero] at h
    exact one_ne_zero h
  let v : Fin n → Quaternion ℝ := fun i ↦ w i * q
  have hvm : v m = (nm : Quaternion ℝ) := by
    calc v m = w m * (((nm⁻¹ : ℝ) : Quaternion ℝ) * star (w m)) := rfl
      _ = (w m * ((nm⁻¹ : ℝ) : Quaternion ℝ)) * star (w m) := (mul_assoc _ _ _).symm
      _ = (((nm⁻¹ : ℝ) : Quaternion ℝ) * w m) * star (w m) := by rw [real_coe_mul_comm]
      _ = ((nm⁻¹ : ℝ) : Quaternion ℝ) * (w m * star (w m)) := mul_assoc _ _ _
      _ = ((nm⁻¹ * Quaternion.normSq (w m) : ℝ) : Quaternion ℝ) := by
          rw [Quaternion.self_mul_star, ← Quaternion.coe_mul]
      _ = (nm : Quaternion ℝ) := by
          congr 1
          have hsq : nm ^ 2 = Quaternion.normSq (w m) := Real.sq_sqrt (le_of_lt hnsq_pos)
          rw [← hsq]
          field_simp [ne_of_gt hnm_pos]
  have hv_eig : A.IsRightEigenpair v (r : Quaternion ℝ) := by
    have h := hw_eig.smul_right hq_ne
    have hlam : q⁻¹ * (r : Quaternion ℝ) * q = (r : Quaternion ℝ) := by
      rw [← Quaternion.coe_commutes r q⁻¹, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]
    rwa [hlam] at h
  refine ⟨v, ?_, hv_eig, ?_, ?_⟩
  · have hterm : ∀ k : Fin n, star (v k) * v k = star (w k) * w k := by
      intro k
      calc star (v k) * v k
          = (star q * star (w k)) * (w k * q) := by simp [v, star_mul]
        _ = star q * ((star (w k) * w k) * q) := by simp only [mul_assoc]
        _ = star q * (q * (star (w k) * w k)) := by
            rw [Quaternion.star_mul_self, ← real_coe_mul_comm]
        _ = ((star q * q) * (star (w k) * w k)) := by simp only [mul_assoc]
        _ = star (w k) * w k := by
            rw [Quaternion.star_mul_self, hq_normSq, Quaternion.coe_one, one_mul]
    rw [dotProduct]
    simp only [Pi.star_apply, hterm]
    exact hw_norm
  · rw [hvm]
    simpa using hnm_pos
  · rw [hvm]
    simp

/-- Equation (3.11) (`\label{matrix equal2}`, `main.tex`, lines 387–393): when $\lambda_i$ is a
simple right eigenvalue ($\prod_{k \ne i} (\lambda_i - \lambda_k) \ne 0$) and the $m$-th component
$v_{im}$ of the unit eigenvector $v_i$ is positive and real, then
$$v_{im} =
\sqrt{\frac{\mathrm{qadj}(\lambda_i E_n - A)_{mm}}{\prod_{k \ne i}(\lambda_i - \lambda_k)}},
\qquad
v_{ij} = \frac{v_{im}^{-1}\,\overline{\mathrm{qadj}(\lambda_i E_n - A)_{mj}}}
{\prod_{k \ne i}(\lambda_i - \lambda_k)}
= \frac{v_{im}^{-1}\,\mathrm{qadj}(\lambda_i E_n - A)_{jm}}
{\prod_{k \ne i}(\lambda_i - \lambda_k)}.$$ -/
theorem eigenvector_reconstruct_of_qadj {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian)
    {lam : Fin n → ℝ} {v : Fin n → Fin n → Quaternion ℝ}
    (hv_orth : IsQuatOrthonormal v)
    (hv_eig : ∀ k : Fin n, A.IsRightEigenpair (v k) (lam k : Quaternion ℝ))
    (i m : Fin n)
    (hsep : (∏ k ∈ Finset.univ.erase i, (lam i - lam k)) ≠ 0)
    (hpos : 0 < (v i m).re)
    (hreal : v i m = ((v i m).re : Quaternion ℝ)) :
    let P : ℝ := ∏ k ∈ Finset.univ.erase i, (lam i - lam k)
    let hB := shift_isHermitian hA (lam i)
    (v i m).re = Real.sqrt ((qadj hB m m).re / P) ∧
    ∀ j : Fin n,
      v i j = (((v i m).re⁻¹ / P) : ℝ) • qadj hB j m ∧
      v i j = (((v i m).re⁻¹ / P) : ℝ) • star (qadj hB m j) := by
  intro P hB
  have hdiag_m := qadj_diag_entry hA hv_orth hv_eig i m
  have hnorm_m : Quaternion.normSq (v i m) = (v i m).re ^ 2 := by
    rw [hreal, Quaternion.normSq_coe]
    simp
  have hm_re : (qadj hB m m).re = P * (v i m).re ^ 2 := by
    have h := congrArg QuaternionAlgebra.re hdiag_m
    rw [Quaternion.re_coe, hnorm_m] at h
    exact h
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [hm_re, mul_div_cancel_left₀ _ hsep, Real.sqrt_sq (le_of_lt hpos)]
  · have hoff_jm := qadj_offDiag_entry hA hv_orth hv_eig i j m
    have hstar_v : star (v i m) = ((v i m).re : Quaternion ℝ) := by
      rw [hreal]; simp
    have hqm_jm : qadj hB j m = (P * (v i m).re) • v i j := by
      rw [hoff_jm, hstar_v, ← real_coe_mul_comm, Quaternion.coe_mul_eq_smul, smul_smul]
    have hqm_mj : star (qadj hB m j) = qadj hB j m := by
      have h := congrFun (congrFun (qadj_isHermitian hB).eq j) m
      simpa [Matrix.conjTranspose_apply] using h
    have hvj_eq : (((v i m).re⁻¹ / P) : ℝ) • qadj hB j m = v i j := by
      rw [hqm_jm, smul_smul]
      have h1 : (v i m).re⁻¹ / P * (P * (v i m).re) = 1 := by
        field_simp [hsep, ne_of_gt hpos]
        exact div_self hsep
      rw [h1, one_smul]
    exact ⟨hvj_eq.symm, (hvj_eq.symm.trans (by rw [hqm_mj]))⟩

/-! ### 4. Example 3.12 and Section 4 Erratum Disproof -/

/-- Verification of Example 3.12 (`\label{calculate2}`, `main.tex`, lines 395–402):
reconstructing the unit right eigenvector $v_1 = (v_{11}, v_{12})^T$ for $\lambda_1 = \frac{5 +
\sqrt{13}}{2}$ of `example35Matrix` from $\mathrm{qadj}(\lambda_1 E_2 - A) = \mathrm{paperQadj}
(\lambda_1 E_2 - A)$ via Equation (3.11) matches $v_{12} = \sqrt{\frac{13 - \sqrt{13}}{26}}$ and
$v_{11} = \sqrt{\frac{2}{13 - \sqrt{13}}}(\mathbf{i} - \mathbf{j} + \mathbf{k})$. -/
theorem example312_verify :
    let lam1 : ℝ := (5 + Real.sqrt 13) / 2
    let lam2 : ℝ := (5 - Real.sqrt 13) / 2
    let B : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := (lam1 : Quaternion ℝ) • 1 - example35Matrix
    let hB : B.IsHermitian := shift_isHermitian example35Matrix_isHermitian lam1
    let w : Fin 2 → Quaternion ℝ :=
      ![Real.sqrt (2 / (13 - Real.sqrt 13)) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ),
        ((Real.sqrt ((13 - Real.sqrt 13) / 26) : ℝ) : Quaternion ℝ)]
    qadj hB = paperQadj B ∧
    (w 1).re = Real.sqrt ((qadj hB 1 1).re / (lam1 - lam2)) ∧
    w 0 = (((w 1).re⁻¹ / (lam1 - lam2)) : ℝ) • star (qadj hB 1 0) ∧
    example35Matrix.IsRightEigenpair w (lam1 : Quaternion ℝ) ∧
    star w ⬝ᵥ w = 1 := by
  intro lam1 lam2 B hB w
  have hs13_sq : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
  have hs13_pow : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs13_gt3 : 3 < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
  have hs13_lt4 : Real.sqrt 13 < 4 := by nlinarith [Real.sqrt_nonneg 13]
  have hs13_pos : 0 < Real.sqrt 13 := by linarith
  have h13m_pos : 0 < 13 - Real.sqrt 13 := by linarith
  have hlam_diff : lam1 - lam2 = Real.sqrt 13 := by dsimp [lam1, lam2]; ring
  have hpaper : qadj hB = paperQadj B := (paperQadj_eq_qadj_two hB).symm
  have h3 : (3 : Quaternion ℝ) = ((3 : ℝ) : Quaternion ℝ) := by
    have h : (3 : Quaternion ℝ) = 1 + 1 + 1 := by norm_num
    rw [h]; ext <;> simp; norm_num
  have h2 : (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) := by
    rw [← one_add_one_eq_two]; ext <;> simp; norm_num
  have hs10 : (1 : Fin 2).succAbove 0 = 0 := by decide
  have hs00 : (0 : Fin 2).succAbove 0 = 1 := by decide
  have hM00 : example35Matrix 0 0 = ((3 : ℝ) : Quaternion ℝ) := by
    rw [example35Matrix_def, h3]; rfl
  have hM01 : example35Matrix 0 1 = ⟨0, 1, -1, 1⟩ := by
    rw [example35Matrix_def]; rfl
  have hM10 : example35Matrix 1 0 = ⟨0, -1, 1, -1⟩ := by
    rw [example35Matrix_def]; rfl
  have hM11 : example35Matrix 1 1 = ((2 : ℝ) : Quaternion ℝ) := by
    rw [example35Matrix_def, h2]; rfl
  have hB11_eval : qadj hB 1 1 = ((lam1 - 3 : ℝ) : Quaternion ℝ) := by
    rw [hpaper, paperQadj_apply]
    simp only [Fin.isValue, ↓reduceIte, naturalSubmatrix_apply, rowExpansion_one,
      Matrix.submatrix_apply, hs10]
    change (lam1 : Quaternion ℝ) * (1 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) 0 0 -
        example35Matrix 0 0 = _
    rw [Matrix.one_apply_eq, mul_one, hM00, ← Quaternion.coe_sub]
  have hB10_eval : qadj hB 1 0 = ⟨0, -1, 1, -1⟩ := by
    rw [hpaper, paperQadj_apply]
    simp only [Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, naturalSubmatrix_apply,
      rowExpansion_one, Matrix.submatrix_apply, hs00, hs10]
    change -((lam1 : Quaternion ℝ) * (1 : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) 1 0 -
        example35Matrix 1 0) = _
    rw [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, zero_sub, hM10, neg_neg]
  have hnum_eq : ((qadj hB 1 1).re / (lam1 - lam2)) = (13 - Real.sqrt 13) / 26 := by
    rw [hB11_eval, hlam_diff]
    change (lam1 - 3) / Real.sqrt 13 = (13 - Real.sqrt 13) / 26
    dsimp [lam1]
    field_simp [ne_of_gt hs13_pos]
    nlinarith [hs13_sq]
  have hw0_eq : w 0 = (((w 1).re⁻¹ / (lam1 - lam2)) : ℝ) • star (qadj hB 1 0) := by
    rw [hB10_eval, hlam_diff]
    have hstar : star (⟨0, -1, 1, -1⟩ : Quaternion ℝ) = ⟨0, 1, -1, 1⟩ := by ext <;> simp
    rw [hstar]
    have hw1_re : (w 1).re = Real.sqrt ((13 - Real.sqrt 13) / 26) := rfl
    rw [hw1_re]
    have hcoef : Real.sqrt (2 / (13 - Real.sqrt 13)) =
        (Real.sqrt ((13 - Real.sqrt 13) / 26))⁻¹ / Real.sqrt 13 := by
      have hposL : 0 < 2 / (13 - Real.sqrt 13) := by positivity
      have hposR : 0 < (Real.sqrt ((13 - Real.sqrt 13) / 26))⁻¹ / Real.sqrt 13 := by positivity
      have hsq_eq : (Real.sqrt (2 / (13 - Real.sqrt 13))) ^ 2 =
          ((Real.sqrt ((13 - Real.sqrt 13) / 26))⁻¹ / Real.sqrt 13) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hposL), div_pow, inv_pow,
          Real.sq_sqrt (by positivity), hs13_pow]
        field_simp [ne_of_gt h13m_pos]
        nlinarith [hs13_sq]
      nlinarith [Real.sqrt_nonneg (2 / (13 - Real.sqrt 13))]
    change Real.sqrt (2 / (13 - Real.sqrt 13)) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ) =
        ((Real.sqrt ((13 - Real.sqrt 13) / 26))⁻¹ / Real.sqrt 13) • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)
    rw [hcoef]
  have hnorm_sum : star w ⬝ᵥ w = 1 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply]
    have hw0_norm : star (w 0) * w 0 = ((3 * (2 / (13 - Real.sqrt 13)) : ℝ) : Quaternion ℝ) := by
      have hs : (Real.sqrt (2 / (13 - Real.sqrt 13))) ^ 2 = 2 / (13 - Real.sqrt 13) :=
        Real.sq_sqrt (by positivity)
      have hcomm : ∀ (r : ℝ) (q : Quaternion ℝ),
          q * (r : Quaternion ℝ) = (r : Quaternion ℝ) * q := fun r q ↦ by ext <;> simp <;> ring
      have hq : star (⟨0, 1, -1, 1⟩ : Quaternion ℝ) * ⟨0, 1, -1, 1⟩ =
          ((3 : ℝ) : Quaternion ℝ) := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_def']; norm_num
      let s : ℝ := Real.sqrt (2 / (13 - Real.sqrt 13))
      let q : Quaternion ℝ := ⟨0, 1, -1, 1⟩
      change star (s • q) * (s • q) = _
      calc star (s • q) * (s • q)
          = (star q * (s : Quaternion ℝ)) * ((s : Quaternion ℝ) * q) := by
            rw [← Quaternion.coe_mul_eq_smul, star_mul, Quaternion.star_coe]
        _ = ((s : Quaternion ℝ) * star q) * ((s : Quaternion ℝ) * q) := by rw [hcomm s (star q)]
        _ = ((s : Quaternion ℝ) * (s : Quaternion ℝ)) * (star q * q) := by
            rw [mul_assoc, ← mul_assoc (star q) (s : Quaternion ℝ) q, hcomm s (star q),
              mul_assoc (s : Quaternion ℝ) (star q) q, ← mul_assoc]
        _ = ((3 * (2 / (13 - Real.sqrt 13)) : ℝ) : Quaternion ℝ) := by
            rw [hq, ← Quaternion.coe_mul, ← Quaternion.coe_mul, ← sq, hs]
            congr 1; ring
    have hw1_norm : star (w 1) * w 1 = (((13 - Real.sqrt 13) / 26 : ℝ) : Quaternion ℝ) := by
      change star ((Real.sqrt ((13 - Real.sqrt 13) / 26) : ℝ) : Quaternion ℝ) *
          ((Real.sqrt ((13 - Real.sqrt 13) / 26) : ℝ) : Quaternion ℝ) = _
      rw [Quaternion.star_mul_self, Quaternion.normSq_coe, Real.sq_sqrt (by positivity)]
    rw [hw0_norm, hw1_norm, ← Quaternion.coe_add, ← Quaternion.coe_one]
    congr 1
    field_simp [ne_of_gt h13m_pos]
    nlinarith [hs13_sq]
  have heig_w : example35Matrix.IsRightEigenpair w (lam1 : Quaternion ℝ) := by
    let c : ℝ := Real.sqrt (2 / (13 - Real.sqrt 13))
    let d : ℝ := Real.sqrt ((13 - Real.sqrt 13) / 26)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hd_pos : 0 < d := by dsimp [d]; positivity
    have hc_sq : c ^ 2 = 2 / (13 - Real.sqrt 13) := Real.sq_sqrt (by positivity)
    have hd_sq : d ^ 2 = (13 - Real.sqrt 13) / 26 := Real.sq_sqrt (by positivity)
    have hcd : d = c * (Real.sqrt 13 - 1) / 2 := by
      have hden : 0 < Real.sqrt 13 - 1 := by linarith
      have hr_pos : 0 < c * (Real.sqrt 13 - 1) / 2 := by positivity
      have hsq : d ^ 2 = (c * (Real.sqrt 13 - 1) / 2) ^ 2 := by
        rw [hd_sq, div_pow, mul_pow, hc_sq]
        field_simp [ne_of_gt h13m_pos]
        nlinarith [hs13_sq]
      nlinarith
    have hcd2 : 3 * c = d * (Real.sqrt 13 + 1) / 2 := by
      rw [hcd]
      nlinarith [hs13_sq]
    have hrow0 : 3 * c + d = c * lam1 := by dsimp [lam1]; linarith
    have hrow1 : 3 * c + 2 * d = d * lam1 := by dsimp [lam1]; linarith
    rw [Matrix.isRightEigenpair_iff]
    refine ⟨fun hz ↦ ?_, funext fun a ↦ ?_⟩
    · have h1 := congrArg QuaternionAlgebra.re (congrFun hz 1)
      change d = 0 at h1
      linarith
    · have ha : a = 0 ∨ a = 1 := by
        rcases a with ⟨k, hk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk1 | hk1
        · left; exact Fin.ext (Nat.lt_one_iff.mp hk1)
        · right; exact Fin.ext hk1
      rcases ha with rfl | rfl
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01]
        change ((3 : ℝ) : Quaternion ℝ) * (c • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) +
            ⟨0, 1, -1, 1⟩ * (d : Quaternion ℝ) =
          (c • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) * (lam1 : Quaternion ℝ)
        ext <;> simp <;> linarith [hrow0]
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM10, hM11]
        change (⟨0, -1, 1, -1⟩ : Quaternion ℝ) * (c • (⟨0, 1, -1, 1⟩ : Quaternion ℝ)) +
            ((2 : ℝ) : Quaternion ℝ) * (d : Quaternion ℝ) =
          (d : Quaternion ℝ) * (lam1 : Quaternion ℝ)
        (ext <;> simp); linarith [hrow1]
  refine ⟨hpaper, ?_, hw0_eq, heig_w, hnorm_sum⟩
  rw [hnum_eq]
  rfl

/-- Case-1 erratum disproof (`main.tex`, lines 420–421): item (i) writes $\Phi(m A) = m \Phi(A)$
for $m \in \mathbb{Q}$ (quaternions) rather than $m \in \mathbb{R}$. For non-real $m = \mathbf{i}$
and $A = E_1$, $\Phi(m A)$ is not equal to $r \cdot \Phi(A)$ for any real scalar $r \in \mathbb{R}$
(whereas `phiMatrix_smul` establishes $\Phi(r A) = r \cdot \Phi(A)$ for all $r \in \mathbb{R}$). -/
theorem phiMatrix_quat_smul_not_real_smul :
    let m : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let A : Matrix (Fin 1) (Fin 1) (Quaternion ℝ) := 1
    ∀ r : ℝ, phiMatrix (m • A) ≠ r • phiMatrix A := by
  intro m A r h
  have h01 := congrFun (congrFun h ⟨0, 0⟩) ⟨1, 0⟩
  simp only [A, m, phiMatrix_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    quatBlockPhi_def, Matrix.of_apply] at h01
  norm_num at h01

end Papers.arxiv_2203_02273

end
