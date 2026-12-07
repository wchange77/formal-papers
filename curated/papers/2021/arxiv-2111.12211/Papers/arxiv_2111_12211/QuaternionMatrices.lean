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

public import Papers.arxiv_2111_12211.Defs
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.LinearAlgebra.Quaternion.DualSpectral
import PaperLib.LinearAlgebra.Quaternion.SingularValue
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Section 2: Spectral Theory of Quaternion Matrices

This module formalizes Section 2 of Liqun Qi and Ziyan Luo, *Eigenvalues and Singular Values of
Dual Quaternion Matrices* (`arXiv:2111.12211`), covering Theorem 2.1(1)–(6) (including the
counterexample and sharp repair for part (2)), Proposition 2.2 (Rayleigh quotient for right
eigenpairs), uniqueness of sorted real eigenvalues of quaternion Hermitian matrices, and
orthogonality/Fredholm-type helpers used in Section 3. All proofs use standard Lean axioms.

## Main results

* `thm_2_1_part1`: Similarity invariance of right eigenvalues.
* `thm_2_1_part2_counterexample`, `thm_2_1_part2_repaired`: Erratum counterexample to the literal
  "same right eigenvector" claim for `star λ`, together with the sharp repair using `x * j`.
* `IsStandardRightEigenvalue`, `thm_2_1_part3`: Existence and uniqueness of the multiset of `n`
  standard right eigenvalues matching the characteristic polynomial of the complex adjoint matrix.
* `thm_2_1_part4`: Characterization of normal quaternion matrices via unitary diagonalization.
* `thm_2_1_part5`: Characterization of Hermitian quaternion matrices as normal matrices with real
  right eigenvalues.
* `quat_hermitian_diagonal_unique`, `thm_2_1_part6`: Uniqueness of sorted real eigenvalues,
  unitary diagonalization, and positive (semi)definiteness criteria for quaternion Hermitian
  matrices.
* `quat_rayleigh_comm`, `prop_2_2`: Rayleigh quotient formula for right eigenpairs.
* `quat_hermitian_eigenvector_orthogonal_of_ne`, `quat_hermitian_simple_eigenspace_range_eq_perp`:
  Orthogonality of distinct-eigenvalue eigenvectors and range characterization for simple
  eigenvalues of quaternion Hermitian matrices.
-/

public section

namespace Papers.arxiv_2111_12211

open scoped Quaternion Matrix

/-! ### Helper Lemmas -/

/-- Interleaving equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` mapping `inl i ↦ 2 i`,
`inr i ↦ 2 i + 1`. -/
private def interleaveFin (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
  invFun j :=
    if h : j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by omega⟩ else Sum.inr ⟨j.1 / 2, by omega⟩
  left_inv s := by
    rcases s with i | i
    · simp
    · simp [Fin.ext_iff]; omega
  right_inv j := by
    by_cases h : j.1 % 2 = 0 <;> simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr] <;>
      exact Fin.ext (by dsimp; omega)

/-- Right scalar multiplication compatibility for matrix-vector products over `ℍ[ℝ]`. -/
private theorem mulVec_mul_right_quat {m n : Type*} [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (v : n → ℍ[ℝ]) (q : ℍ[ℝ]) :
    A *ᵥ (fun j ↦ v j * q) = fun i ↦ (A *ᵥ v) i * q := by
  funext i; simp only [Matrix.mulVec, dotProduct, ← mul_assoc, Finset.sum_mul]

/-- For a real scalar `r`, `(r : ℍ[ℝ])` commutes with every quaternion `q`. -/
private theorem coe_real_comm (r : ℝ) (q : ℍ[ℝ]) : (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) :=
  QuaternionAlgebra.coe_commutes r q

/-- Real part distributes over finite sums of quaternions. -/
private theorem quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuaternionAlgebra.re_add, ih]

/-- Right conjugate-self product `q * star q = (Quaternion.normSq q : ℍ[ℝ])`. -/
private theorem quat_mul_star_self (q : ℍ[ℝ]) :
    q * star q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
  have h := Quaternion.star_mul_self (star q)
  rw [star_star] at h
  simpa [Quaternion.normSq_def'] using h

/-- Conjugating an embedded complex scalar `z : ℂ` by `j = ⟨0, 0, 1, 0⟩` yields `star z`. -/
private theorem inv_j_mul_coeComplex_mul_j (z : ℂ) :
    (⟨0, 0, 1, 0⟩ : ℍ[ℝ])⁻¹ * (z : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) =
      ((star z : ℂ) : ℍ[ℝ]) := by
  have hj : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ≠ 0 := by
    intro h
    have hJ : (1 : ℝ) = 0 := congrArg QuaternionAlgebra.imJ h
    norm_num at hJ
  have hmul : (z : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) =
      (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ((star z : ℂ) : ℍ[ℝ]) := by
    ext <;> simp
  rw [mul_assoc, hmul, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]

/-- Unitary congruence equivalence `Uᴴ * A * U = B ↔ A = U * B * Uᴴ`. -/
private theorem conjTranspose_mul_mul_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A B U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    Uᴴ * A * U = B ↔ A = U * B * Uᴴ := by
  have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  constructor
  · intro h
    rw [← h]
    simp only [Matrix.mul_assoc, hUR, Matrix.mul_one]
    rw [← Matrix.mul_assoc U Uᴴ A, hUR, Matrix.one_mul]
  · intro h
    rw [h]
    simp only [Matrix.mul_assoc, hUL, Matrix.mul_one]
    rw [← Matrix.mul_assoc Uᴴ U B, hUL, Matrix.one_mul]

/-- Block-diagonal lift `diag(1, M)` from `Fin k` to `Fin (k + 1)`. -/
private def liftFinSucc {k : ℕ} (M : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℍ[ℝ]) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private theorem liftFinSucc_conjTranspose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    (liftFinSucc M)ᴴ = liftFinSucc Mᴴ := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftFinSucc]

private theorem liftFinSucc_mul {k : ℕ} (M N : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSucc M * liftFinSucc N = liftFinSucc (M * N) := by
  apply Matrix.ext; intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftFinSucc, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem liftFinSucc_mem_unitary {k : ℕ} {U : Matrix (Fin k) (Fin k) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) :
    liftFinSucc U ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) := by
  have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  have h1 : liftFinSucc (1 : Matrix (Fin k) (Fin k) ℍ[ℝ]) = 1 := by
    apply Matrix.ext; intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [liftFinSucc, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, liftFinSucc_conjTranspose,
    liftFinSucc_mul, liftFinSucc_mul, hUL, hUR, h1]
  exact ⟨rfl, rfl⟩

/-- Brenner unitary upper-triangularization (quaternionic Schur form) with diagonal entries in
the closed upper half-plane. -/
private theorem exists_quatSchur :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]),
      ∃ (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (T : Matrix (Fin n) (Fin n) ℍ[ℝ]),
        T.BlockTriangular id ∧
        (∀ i : Fin n, ∃ z : ℂ, 0 ≤ z.im ∧ T i i = (z : ℍ[ℝ])) ∧
        U.1ᴴ * A * U.1 = T ∧ A = U.1 * T * U.1ᴴ
  | 0, A => by
    refine ⟨1, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · exact Matrix.ext fun i _ ↦ Fin.elim0 i
    · exact Matrix.ext fun i _ ↦ Fin.elim0 i
  | k + 1, A => by
    obtain ⟨z₀, hz₀, hz₀_eig⟩ := Matrix.exists_coeComplex_mem_rightEigenvalues A
    obtain ⟨v, hv⟩ := (Matrix.mem_rightEigenvalues_iff A _).mp hz₀_eig
    obtain ⟨hv0, hAv⟩ := (Matrix.isRightEigenpair_iff A v _).mp hv
    have hns_pos : 0 < ∑ i : Fin (k + 1), Quaternion.normSq (v i) := by
      have hpos := quat_star_dotProduct_self_pos hv0
      rw [quat_star_dotProduct_self] at hpos
      simpa using hpos
    let r : ℝ := Real.sqrt (∑ i : Fin (k + 1), Quaternion.normSq (v i))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
    let u₀ : Fin (k + 1) → ℍ[ℝ] := fun i ↦ (r⁻¹ : ℝ) • v i
    have hu₀_norm : star u₀ ⬝ᵥ u₀ = 1 := by
      rw [quat_star_dotProduct_self, show (1 : ℍ[ℝ]) = ((1 : ℝ) : ℍ[ℝ]) from rfl,
        Quaternion.coe_inj]
      have hterm : ∀ i : Fin (k + 1), Quaternion.normSq (u₀ i) =
          (r⁻¹) ^ 2 * Quaternion.normSq (v i) := fun i ↦ by
        simp only [u₀, ← Quaternion.coe_mul_eq_smul, map_mul, Quaternion.normSq_coe, sq]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← Real.sq_sqrt hns_pos.le, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
    have hu₀_eig : A *ᵥ u₀ = fun i ↦ u₀ i * (z₀ : ℍ[ℝ]) := by
      have h1 : A *ᵥ u₀ = (r⁻¹ : ℝ) • (A *ᵥ v) := by
        change A *ᵥ (r⁻¹ • v) = _; rw [Matrix.mulVec_smul]
      rw [h1, hAv]
      funext i
      simp only [u₀, Pi.smul_apply, ← Quaternion.coe_mul_eq_smul, mul_assoc]
    obtain ⟨U₀, hU₀⟩ := Matrix.exists_quatUnitary_ext_orthonormal
      (Nat.succ_le_succ (Nat.zero_le k)) (fun _ : Fin 1 ↦ u₀) (fun a b ↦ by
        fin_cases a; fin_cases b; simpa using hu₀_norm)
    have hU₀0 : U₀.1 *ᵥ Pi.single (0 : Fin (k + 1)) (1 : ℍ[ℝ]) = u₀ := by
      simpa using hU₀ 0
    let A₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := U₀.1ᴴ * A * U₀.1
    have hA₁_col0 : ∀ i : Fin (k + 1), A₁ i 0 = if i = 0 then (z₀ : ℍ[ℝ]) else 0 := by
      let e0 : Fin (k + 1) → ℍ[ℝ] := Pi.single (0 : Fin (k + 1)) (1 : ℍ[ℝ])
      have hA₁0 : A₁ *ᵥ e0 = fun i ↦ e0 i * (z₀ : ℍ[ℝ]) := by
        have hU₀L : U₀.1ᴴ * U₀.1 = 1 := (Unitary.mem_iff.mp U₀.2).1
        calc
          A₁ *ᵥ e0 = U₀.1ᴴ *ᵥ (A *ᵥ (U₀.1 *ᵥ e0)) := by
            simp only [A₁, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = U₀.1ᴴ *ᵥ (fun i ↦ u₀ i * (z₀ : ℍ[ℝ])) := by rw [hU₀0, hu₀_eig]
          _ = fun i ↦ (U₀.1ᴴ *ᵥ u₀) i * (z₀ : ℍ[ℝ]) := mulVec_mul_right_quat U₀.1ᴴ u₀ _
          _ = fun i ↦ (U₀.1ᴴ *ᵥ (U₀.1 *ᵥ e0)) i * (z₀ : ℍ[ℝ]) := by rw [hU₀0]
          _ = fun i ↦ e0 i * (z₀ : ℍ[ℝ]) := by
            rw [Matrix.mulVec_mulVec, hU₀L, Matrix.one_mulVec]
      intro i
      have hi := congrFun hA₁0 i
      have hcol : (A₁ *ᵥ e0) i = A₁ i 0 := by
        simp only [Matrix.mulVec, dotProduct, e0]
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      rw [hcol] at hi
      by_cases hi0 : i = 0
      · subst hi0; simpa [e0] using hi
      · simpa [e0, hi0] using hi
    let B : Matrix (Fin k) (Fin k) ℍ[ℝ] := A₁.submatrix Fin.succ Fin.succ
    obtain ⟨U', T', hT'_tri, hT'_diag, hU'B, _⟩ := exists_quatSchur B
    let L : unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) :=
      ⟨liftFinSucc U'.1, liftFinSucc_mem_unitary U'.2⟩
    let T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := L.1ᴴ * A₁ * L.1
    have hT_col0 : ∀ i : Fin (k + 1), T i 0 = if i = 0 then (z₀ : ℍ[ℝ]) else 0 := fun i ↦ by
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
        simp [T, L, liftFinSucc, Matrix.mul_apply, Fin.sum_univ_succ, hA₁_col0]
    have hT_succ : ∀ i' j' : Fin k, T i'.succ j'.succ = T' i' j' := fun i' j' ↦ by
      have hij := congrFun (congrFun hU'B i') j'
      simpa [T, L, B, liftFinSucc, liftFinSucc_conjTranspose, Matrix.mul_apply,
        Fin.sum_univ_succ] using hij
    have hT_tri : T.BlockTriangular id := by
      intro i j hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i hij
      · intro hij0; exact (Nat.not_lt_zero _ hij0).elim
      · intro hij_succ
        refine Fin.cases ?_ (fun j' ↦ ?_) j hij_succ
        · intro _; simpa using hT_col0 i'.succ
        · intro hij'; rw [hT_succ i' j']
          exact hT'_tri (Nat.succ_lt_succ_iff.mp hij')
    have hT_diag : ∀ i : Fin (k + 1), ∃ z : ℂ, 0 ≤ z.im ∧ T i i = (z : ℍ[ℝ]) := by
      intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact ⟨z₀, hz₀, by simpa using hT_col0 0⟩
      · rw [hT_succ i' i']; exact hT'_diag i'
    have hUconj : (U₀ * L).1ᴴ * A * (U₀ * L).1 = T := by
      simp only [T, A₁, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    exact ⟨U₀ * L, T, hT_tri, hT_diag, hUconj,
      (conjTranspose_mul_mul_eq_iff (U₀ * L).2).mp hUconj⟩

/-- Diagonal entries of a unitary diagonalization are right eigenvalues of `A`. -/
private theorem diag_mem_rightEigenvalues_of_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) {d : n → ℍ[ℝ]}
    (hdiag : Uᴴ * A * U = Matrix.diagonal d) (i : n) :
    d i ∈ A.rightEigenvalues := by
  have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  let e : n → ℍ[ℝ] := Pi.single i (1 : ℍ[ℝ])
  rw [Matrix.mem_rightEigenvalues_iff]
  refine ⟨U *ᵥ e, ?_⟩
  rw [Matrix.isRightEigenpair_iff]
  refine ⟨?_, ?_⟩
  · intro hzero
    have h1 : e = 0 := by
      calc
        e = (1 : Matrix n n ℍ[ℝ]) *ᵥ e := by rw [Matrix.one_mulVec]
        _ = (Uᴴ * U) *ᵥ e := by rw [hUL]
        _ = Uᴴ *ᵥ (U *ᵥ e) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    exact (one_ne_zero : (1 : ℍ[ℝ]) ≠ 0) (by simpa [e] using congrFun h1 i)
  · have hAU : A * U = U * Matrix.diagonal d := by
      have hA : A = U * Matrix.diagonal d * Uᴴ := (conjTranspose_mul_mul_eq_iff hU).mp hdiag
      rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hUL, Matrix.mul_one]
    have hDe : Matrix.diagonal d *ᵥ e = fun j ↦ e j * d i := by
      funext j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : j = i
      · subst hj; simp [e]
      · simp [e, Pi.single_eq_of_ne hj]
    calc
      A *ᵥ (U *ᵥ e) = (A * U) *ᵥ e := by rw [Matrix.mulVec_mulVec]
      _ = (U * Matrix.diagonal d) *ᵥ e := by rw [hAU]
      _ = U *ᵥ (Matrix.diagonal d *ᵥ e) := by rw [← Matrix.mulVec_mulVec]
      _ = U *ᵥ (fun j ↦ e j * d i) := by rw [hDe]
      _ = fun j ↦ (U *ᵥ e) j * d i := mulVec_mul_right_quat U e (d i)

/-- Every upper-triangular normal quaternion matrix is diagonal. -/
private theorem eq_zero_of_ne_of_blockTriangular_isQuatNormal {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hTri : T.BlockTriangular id) (hNorm : IsQuatNormal T) :
    ∀ i j : Fin n, i ≠ j → T i j = 0 := by
  have hrow : ∀ k : ℕ, ∀ (hk : k < n), ∀ j : Fin n, (⟨k, hk⟩ : Fin n) ≠ j → T ⟨k, hk⟩ j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin n := ⟨k, hk⟩
      have hdiag_eq : ((Tᴴ * T) i i).re = ((T * Tᴴ) i i).re := by
        rw [isQuatNormal_iff] at hNorm
        exact congrArg (fun M : Matrix (Fin n) (Fin n) ℍ[ℝ] ↦ (M i i).re) hNorm
      have hLHS : ((Tᴴ * T) i i).re = Quaternion.normSq (T i i) := by
        rw [Matrix.mul_apply, quat_re_sum]
        have hterm : ∀ m : Fin n, (Tᴴ i m * T m i).re = Quaternion.normSq (T m i) := by
          intro m
          rw [Matrix.conjTranspose_apply, Quaternion.star_mul_self]
          rfl
        simp_rw [hterm]
        rw [Finset.sum_eq_single i]
        · intro m _ hm
          have hTm : T m i = 0 := by
            rcases lt_or_gt_of_ne hm with hlt | hgt
            · exact ih m.1 hlt m.2 i hm
            · exact hTri hgt
          rw [hTm, map_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hRHS : ((T * Tᴴ) i i).re =
          Quaternion.normSq (T i i) +
            ∑ j ∈ Finset.univ.erase i, Quaternion.normSq (T i j) := by
        rw [Matrix.mul_apply, quat_re_sum]
        have hterm : ∀ j : Fin n, (T i j * Tᴴ j i).re = Quaternion.normSq (T i j) := by
          intro j
          rw [Matrix.conjTranspose_apply, quat_mul_star_self]
          rfl
        simp_rw [hterm]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hsum_zero : ∑ j ∈ Finset.univ.erase i, Quaternion.normSq (T i j) = 0 := by
        linarith
      intro j hij
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hnorm0 : Quaternion.normSq (T i j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ Quaternion.normSq_nonneg)).mp hsum_zero j hmem
      exact Quaternion.normSq_eq_zero.mp hnorm0
  intro i j hij
  exact hrow i.1 i.2 j hij

/-- Roots multiset of `∏ z ∈ S, (X - C z) * (X - C (star z))` equals `S + S.map star`. -/
private theorem roots_prod_map_quad (S : Multiset ℂ) :
    (S.map (fun z : ℂ ↦
      (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (star z)))).prod.roots =
      S + S.map star := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons]
    have hp1 : (Polynomial.X - Polynomial.C a : Polynomial ℂ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero a
    have hp2 : (Polynomial.X - Polynomial.C (star a) : Polynomial ℂ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero (star a)
    have hprod_ne : (s.map (fun z : ℂ ↦
        (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (star z)))).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro h0
      rcases Multiset.mem_map.mp h0 with ⟨z, _, hz⟩
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero z) (Polynomial.X_sub_C_ne_zero (star z)) hz
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp1 hp2) hprod_ne),
      Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, ih]
    simp only [Multiset.cons_add, Multiset.add_cons, Multiset.singleton_add]
    exact Multiset.cons_swap a (star a) (s + s.map star)

/-- Two multisets in the closed upper half-plane with identical conjugate-pair products are
equal. -/
private theorem multiset_eq_of_prod_map_quad_eq {S₁ S₂ : Multiset ℂ}
    (hS₁ : ∀ z ∈ S₁, 0 ≤ z.im) (hS₂ : ∀ z ∈ S₂, 0 ≤ z.im)
    (heq : (S₁.map (fun z : ℂ ↦
        (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (star z)))).prod =
      (S₂.map (fun z : ℂ ↦
        (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (star z)))).prod) :
    S₁ = S₂ := by
  have hroots : S₁ + S₁.map star = S₂ + S₂.map star := by
    rw [← roots_prod_map_quad S₁, ← roots_prod_map_quad S₂, heq]
  ext w
  have hcnt := congrArg (fun M : Multiset ℂ ↦ M.count w) hroots
  simp only [Multiset.count_add] at hcnt
  have hmap_cnt : ∀ M : Multiset ℂ, (M.map star).count w = M.count (star w) := by
    intro M
    rw [Multiset.count_map]
    have hfilt : M.filter (fun x : ℂ ↦ w = star x) = M.filter (fun x : ℂ ↦ star w = x) := by
      congr 1
      funext x
      exact propext ⟨fun h ↦ by rw [h, star_star], fun h ↦ by rw [← h, star_star]⟩
    rw [hfilt, Multiset.count_eq_card_filter_eq]
  rw [hmap_cnt S₁, hmap_cnt S₂] at hcnt
  rcases lt_trichotomy w.im 0 with hlt | heq0 | hgt
  · have h1 : w ∉ S₁ := fun hw ↦ not_le_of_gt hlt (hS₁ w hw)
    have h2 : w ∉ S₂ := fun hw ↦ not_le_of_gt hlt (hS₂ w hw)
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  · have hstar_eq : star w = w := by
      apply Complex.ext
      · simp
      · simp [heq0]
    rw [hstar_eq] at hcnt
    omega
  · have hstar_im : (star w).im < 0 := by
      simp only [Complex.star_def, Complex.conj_im]
      linarith
    have h1 : star w ∉ S₁ := fun hw ↦ not_le_of_gt hstar_im (hS₁ (star w) hw)
    have h2 : star w ∉ S₂ := fun hw ↦ not_le_of_gt hstar_im (hS₂ (star w) hw)
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2] at hcnt
    omega

/-- Unitary similarity preserves the characteristic polynomial of `quatToComplex`. -/
private theorem charpoly_quatToComplex_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    (Uᴴ * A * U).quatToComplex.charpoly = A.quatToComplex.charpoly := by
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  have hUcR : U.quatToComplex * U.quatToComplexᴴ = 1 := by
    rw [← Matrix.quatToComplex_conjTranspose, ← Matrix.quatToComplex_mul, hUR,
      Matrix.quatToComplex_one]
  calc
    (Uᴴ * A * U).quatToComplex.charpoly
        = (U.quatToComplexᴴ * A.quatToComplex * U.quatToComplex).charpoly := by
          rw [Matrix.quatToComplex_mul, Matrix.quatToComplex_mul,
            Matrix.quatToComplex_conjTranspose]
    _ = (U.quatToComplex * (U.quatToComplexᴴ * A.quatToComplex)).charpoly :=
          Matrix.charpoly_mul_comm _ _
    _ = ((U.quatToComplex * U.quatToComplexᴴ) * A.quatToComplex).charpoly := by
          rw [Matrix.mul_assoc]
    _ = A.quatToComplex.charpoly := by rw [hUcR, Matrix.one_mul]

/-- Characteristic polynomial of `T.quatToComplex` for an upper-triangular quaternion matrix `T`
whose diagonal entries are embedded complex numbers `z i`. -/
private theorem charpoly_quatToComplex_of_blockTriangular {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hTri : T.BlockTriangular id)
    {z : Fin n → ℂ} (hz : ∀ i : Fin n, T i i = (z i : ℍ[ℝ])) :
    T.quatToComplex.charpoly =
      ∏ i : Fin n,
        ((Polynomial.X - Polynomial.C (z i)) * (Polynomial.X - Polynomial.C (star (z i)))) := by
  let e := interleaveFin n
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := Matrix.reindex e e T.quatToComplex
  have hM_tri : M.BlockTriangular id := by
    intro u v hlt
    change T.quatToComplex (e.symm u) (e.symm v) = 0
    have hlt' : v.1 < u.1 := hlt
    have hcases : v.1 / 2 < u.1 / 2 ∨ (v.1 / 2 = u.1 / 2 ∧ v.1 % 2 = 0 ∧ u.1 % 2 ≠ 0) := by
      omega
    rcases hcases with hstrict | ⟨hdiv_eq, hv0, hu1⟩
    · have hT0 : T ⟨u.1 / 2, by omega⟩ ⟨v.1 / 2, by omega⟩ = 0 :=
        hTri (show (⟨v.1 / 2, by omega⟩ : Fin n) < ⟨u.1 / 2, by omega⟩ from hstrict)
      by_cases hu : u.1 % 2 = 0 <;> by_cases hv : v.1 % 2 = 0 <;>
        simp [e, interleaveFin, hu, hv, Matrix.quatToComplex_inl_inl,
          Matrix.quatToComplex_inl_inr, Matrix.quatToComplex_inr_inl,
          Matrix.quatToComplex_inr_inr, hT0]
    · have hfin : (⟨u.1 / 2, by omega⟩ : Fin n) = ⟨v.1 / 2, by omega⟩ := Fin.ext hdiv_eq.symm
      simp only [e, interleaveFin, Equiv.coe_fn_symm_mk, hu1, hv0, ↓reduceDIte,
        Matrix.quatToComplex_inr_inl, hfin, hz]
      change -star (Quaternion.cSnd (Quaternion.ofComplex (z ⟨v.1 / 2, by omega⟩))) = 0
      simp
  have hchar_tri : M.charmatrix.BlockTriangular id := by
    intro u v hlt
    have hne : u ≠ v := ne_of_gt hlt
    simp [Matrix.charmatrix_apply_ne M u v hne, hM_tri hlt]
  have hM_char : M.charpoly = ∏ u : Fin (2 * n), (Polynomial.X - Polynomial.C (M u u)) := by
    rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular hchar_tri]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [Matrix.charmatrix_apply_eq]
  rw [← Matrix.charpoly_reindex e T.quatToComplex]
  change M.charpoly = _
  rw [hM_char, ← Equiv.prod_comp e (fun u ↦ Polynomial.X - Polynomial.C (M u u)),
    Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : M (e (Sum.inl i)) (e (Sum.inl i)) = z i := by
    change T.quatToComplex (e.symm (e (Sum.inl i))) (e.symm (e (Sum.inl i))) = z i
    rw [Equiv.symm_apply_apply, Matrix.quatToComplex_inl_inl, hz i]
    exact Quaternion.cFst_coeComplex (z i)
  have h2 : M (e (Sum.inr i)) (e (Sum.inr i)) = star (z i) := by
    change T.quatToComplex (e.symm (e (Sum.inr i))) (e.symm (e (Sum.inr i))) = star (z i)
    rw [Equiv.symm_apply_apply, Matrix.quatToComplex_inr_inr, hz i, Quaternion.cFst_coeComplex]
  rw [h1, h2]

/-- Two antitone real tuples on `Fin n` with identical multisets are equal. -/
private theorem antitone_eq_of_multiset_eq {n : ℕ} {d₁ d₂ : Fin n → ℝ}
    (h₁ : Antitone d₁) (h₂ : Antitone d₂)
    (hm : (Finset.univ : Finset (Fin n)).val.map d₁ =
      (Finset.univ : Finset (Fin n)).val.map d₂) :
    d₁ = d₂ := by
  have hge_card : ∀ (f : Fin n → ℝ) (t : ℝ),
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ t ≤ f i).card =
        ((Finset.univ : Finset (Fin n)).val.map f).countP (fun x : ℝ ↦ decide (t ≤ x)) := by
    intro f t
    rw [Multiset.countP_map, Finset.card_def, Finset.filter_val]
    congr 1
  have hle : ∀ (f g : Fin n → ℝ), Antitone f → Antitone g →
      (Finset.univ : Finset (Fin n)).val.map f = (Finset.univ : Finset (Fin n)).val.map g →
      ∀ k : Fin n, f k ≤ g k := by
    intro f g hf hg hfg k
    by_contra hlt
    push Not at hlt
    have hcard_eq : ((Finset.univ : Finset (Fin n)).filter fun i ↦ f k ≤ f i).card =
        ((Finset.univ : Finset (Fin n)).filter fun i ↦ f k ≤ g i).card := by
      rw [hge_card, hge_card, hfg]
    have hsub1 : (Finset.univ.filter fun i : Fin n ↦ i ≤ k) ⊆
        Finset.univ.filter (fun i : Fin n ↦ f k ≤ f i) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ i, hf hi.2⟩
    have hsub2 : (Finset.univ.filter fun i : Fin n ↦ f k ≤ g i) ⊆
        Finset.univ.filter (fun i : Fin n ↦ i < k) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hge
      push Not at hge
      have := hg hge
      linarith
    have hc1 : k.1 + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ f k ≤ f i).card := by
      have hcard_le : (Finset.univ.filter fun i : Fin n ↦ i ≤ k).card = k.1 + 1 := by
        rw [show (Finset.univ.filter fun i : Fin n ↦ i ≤ k) = Finset.Iic k by
          ext i; simp, Fin.card_Iic]
      exact hcard_le ▸ Finset.card_le_card hsub1
    have hc2 : (Finset.univ.filter fun i : Fin n ↦ f k ≤ g i).card ≤ k.1 := by
      have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i < k).card = k.1 := by
        rw [show (Finset.univ.filter fun i : Fin n ↦ i < k) = Finset.Iio k by
          ext i; simp, Fin.card_Iio]
      exact hcard_lt ▸ Finset.card_le_card hsub2
    omega
  funext k
  exact le_antisymm (hle d₁ d₂ h₁ h₂ hm k) (hle d₂ d₁ h₂ h₁ hm.symm k)

/-- Quadratic form expansion under a real unitary diagonalization `Uᴴ * A * U = diagonal d`. -/
private theorem re_quadForm_of_unitary_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) {d : n → ℝ}
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))) (x : n → ℍ[ℝ]) :
    (star x ⬝ᵥ (A *ᵥ x)).re = ∑ i : n, d i * Quaternion.normSq ((Uᴴ *ᵥ x) i) := by
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  let y : n → ℍ[ℝ] := Uᴴ *ᵥ x
  have hxy : x = U *ᵥ y := by
    change x = U *ᵥ (Uᴴ *ᵥ x)
    rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
  have hquad : star x ⬝ᵥ (A *ᵥ x) =
      star y ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *ᵥ y) := by
    calc
      star x ⬝ᵥ (A *ᵥ x) = star (U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) := by rw [hxy]
      _ = star (Uᴴᴴ *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) := by rw [Matrix.conjTranspose_conjTranspose]
      _ = star y ⬝ᵥ (Uᴴ *ᵥ (A *ᵥ (U *ᵥ y))) := (star_dotProduct_mulVec Uᴴ y _).symm
      _ = star y ⬝ᵥ ((Uᴴ * A * U) *ᵥ y) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star y ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *ᵥ y) := by rw [hdiag]
  rw [hquad, dotProduct, quat_re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Matrix.mulVec_diagonal, ← mul_assoc, ← coe_real_comm (d i) (star (y i)),
    mul_assoc, Quaternion.star_mul_self]
  change ((d i : ℍ[ℝ]) * ((Quaternion.normSq (y i) : ℝ) : ℍ[ℝ])).re =
    d i * Quaternion.normSq (y i)
  simp

/-! ### Theorem 2.1(1)–(2): Similarity Invariance and Conjugate Eigenvalue Erratum -/

/-- Similarity invariance of right eigenvalues: if `μ` is a right eigenvalue of `A` and `ν` is
similar to `μ` in `ℍ[ℝ]`, then `ν` is also a right eigenvalue of `A`. -/
theorem thm_2_1_part1 {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ]} {μ ν : ℍ[ℝ]}
    (hμ : μ ∈ A.rightEigenvalues) (hsim : Quaternion.IsQuatSimilar μ ν) :
    ν ∈ A.rightEigenvalues := by
  rw [Matrix.mem_rightEigenvalues_iff] at hμ ⊢
  obtain ⟨x, hx⟩ := hμ
  obtain ⟨u, hu, rfl⟩ := (Quaternion.isQuatSimilar_iff μ ν).mp hsim
  exact ⟨fun i ↦ x i * u, hx.smul_right hu⟩

/-- Counterexample showing that if `λ ∈ ℂ` is a right eigenvalue of `A` with right eigenvector
`x`, then `star λ` need not be a right eigenvalue with the *same* right eigenvector `x` (witness:
`A = [[i]]`, `λ = i`, `x = [1]`). -/
theorem thm_2_1_part2_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) (lam : ℂ) (x : Fin 1 → ℍ[ℝ]),
      Matrix.IsRightEigenpair A x (lam : ℍ[ℝ]) ∧
        ¬ Matrix.IsRightEigenpair A x ((star lam : ℂ) : ℍ[ℝ]) := by
  refine ⟨Matrix.of ![![(Complex.I : ℍ[ℝ])]], Complex.I, ![1], ?_, ?_⟩
  · rw [Matrix.isRightEigenpair_iff]
    refine ⟨?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · funext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
  · intro h
    have heq := congrFun ((Matrix.isRightEigenpair_iff _ _ _).mp h).2 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, mul_one, one_mul, Complex.star_def, Complex.conj_I] at heq
    have hI : ((Complex.I : ℂ) : ℍ[ℝ]).imI = ((-Complex.I : ℂ) : ℍ[ℝ]).imI :=
      congrArg QuaternionAlgebra.imI heq
    have h1 : (1 : ℝ) = -1 := by
      simpa using hI
    linarith

/-- Sharp conjugate right-eigenpair repair: if `λ ∈ ℂ` is a right eigenvalue of `A` with right
eigenvector `x`, then `star λ` is a right eigenvalue of `A` with right eigenvector `x * j`
(where `j = ⟨0, 0, 1, 0⟩`), and hence `(star λ : ℍ[ℝ]) ∈ A.rightEigenvalues`. -/
theorem thm_2_1_part2_repaired {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ]} {lam : ℂ}
    {x : n → ℍ[ℝ]} (hx : Matrix.IsRightEigenpair A x (lam : ℍ[ℝ])) :
    Matrix.IsRightEigenpair A (fun i ↦ x i * ⟨0, 0, 1, 0⟩) ((star lam : ℂ) : ℍ[ℝ]) := by
  have hj : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ≠ 0 := by
    intro h
    have hJ : (1 : ℝ) = 0 := congrArg QuaternionAlgebra.imJ h
    norm_num at hJ
  have hsmul := hx.smul_right hj
  rwa [inv_j_mul_coeComplex_mul_j lam] at hsmul

/-! ### Theorem 2.1(3): Standard Right Eigenvalues -/

/-- A complex number `z : ℂ` is a *standard right eigenvalue* of `A` if `0 ≤ z.im` and
`(z : ℍ[ℝ]) ∈ A.rightEigenvalues`. -/
def IsStandardRightEigenvalue {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (z : ℂ) : Prop :=
  0 ≤ z.im ∧ (z : ℍ[ℝ]) ∈ A.rightEigenvalues

/-- Defining formula for `IsStandardRightEigenvalue`. -/
theorem isStandardRightEigenvalue_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (z : ℂ) :
    IsStandardRightEigenvalue A z = (0 ≤ z.im ∧ (z : ℍ[ℝ]) ∈ A.rightEigenvalues) := by rfl

/-- Equivalence characterization of `IsStandardRightEigenvalue`. -/
@[simp]
theorem isStandardRightEigenvalue_iff {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (z : ℂ) :
    IsStandardRightEigenvalue A z ↔ 0 ≤ z.im ∧ (z : ℍ[ℝ]) ∈ A.rightEigenvalues := by rfl

/-- Every `n × n` quaternion matrix `A` has a unique multiset `S` of `n` standard right
eigenvalues whose conjugate-pair linear factors multiply to the characteristic polynomial of the
complex adjoint matrix `A.quatToComplex`. -/
theorem thm_2_1_part3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃! S : Multiset ℂ,
      S.card = n ∧
      (∀ z ∈ S, IsStandardRightEigenvalue A z) ∧
      (Matrix.quatToComplex A).charpoly =
        (S.map (fun z : ℂ ↦
          (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (star z)))).prod := by
  obtain ⟨U, T, hTri, hdiag, hUT, _⟩ := exists_quatSchur A
  choose z hz_im hz_eq using hdiag
  let S : Multiset ℂ := (Finset.univ : Finset (Fin n)).val.map z
  have hchar_AT : A.quatToComplex.charpoly = T.quatToComplex.charpoly := by
    rw [← hUT, charpoly_quatToComplex_conj U.2]
  have hchar_S : A.quatToComplex.charpoly =
      (S.map (fun w : ℂ ↦
        (Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (star w)))).prod := by
    rw [hchar_AT, charpoly_quatToComplex_of_blockTriangular hTri hz_eq]
    simp [S, Finset.prod_eq_multiset_prod, Function.comp_def]
  have hS_im : ∀ w ∈ S, 0 ≤ w.im := by
    intro w hw
    rcases Multiset.mem_map.mp hw with ⟨i, _, rfl⟩
    exact hz_im i
  refine ⟨S, ⟨?_, ?_, hchar_S⟩, ?_⟩
  · simp [S]
  · intro w hw
    rcases Multiset.mem_map.mp hw with ⟨i, _, rfl⟩
    rw [isStandardRightEigenvalue_iff]
    refine ⟨hz_im i, ?_⟩
    rw [Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly, hchar_AT,
      charpoly_quatToComplex_of_blockTriangular hTri hz_eq, Polynomial.IsRoot.def,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · rintro S' ⟨_, hS'_std, hS'_char⟩
    exact multiset_eq_of_prod_map_quad_eq (fun w hw ↦ (hS'_std w hw).1) hS_im
      (hS'_char.symm.trans hchar_S)

/-! ### Theorem 2.1(4)–(5): Normal and Hermitian Quaternion Matrices -/

/-- Characterization of normal quaternion matrices: a square quaternion matrix `A` is normal if
and only if it is unitarily diagonalizable, with its diagonal entries being right eigenvalues of
`A`. -/
theorem thm_2_1_part4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsQuatNormal A ↔
      ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℍ[ℝ]),
        U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
        Uᴴ * A * U = Matrix.diagonal d ∧
        ∀ i, d i ∈ A.rightEigenvalues := by
  constructor
  · intro hNorm
    obtain ⟨U, T, hTri, _, hUT, _⟩ := exists_quatSchur A
    have hUR : U.1 * U.1ᴴ = 1 := (Unitary.mem_iff.mp U.2).2
    have hT_norm : IsQuatNormal T := by
      rw [isQuatNormal_iff] at hNorm ⊢
      rw [← hUT]
      calc
        (U.1ᴴ * A * U.1)ᴴ * (U.1ᴴ * A * U.1)
            = U.1ᴴ * Aᴴ * (U.1 * U.1ᴴ) * A * U.1 := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U.1ᴴ * (Aᴴ * A) * U.1 := by
              rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U.1ᴴ * (A * Aᴴ) * U.1 := by rw [hNorm]
        _ = U.1ᴴ * A * (U.1 * U.1ᴴ) * Aᴴ * U.1 := by
              rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U.1ᴴ * A * U.1) * (U.1ᴴ * A * U.1)ᴴ := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hT_diag : T = Matrix.diagonal (fun i ↦ T i i) := by
      apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact eq_zero_of_ne_of_blockTriangular_isQuatNormal hTri hT_norm i j hij
    rw [hT_diag] at hUT
    exact ⟨U.1, fun i ↦ T i i, U.2, hUT,
      diag_mem_rightEigenvalues_of_unitary_conj U.2 hUT⟩
  · rintro ⟨U, d, hU, hdiag, _⟩
    have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
    have hA : A = U * Matrix.diagonal d * Uᴴ := (conjTranspose_mul_mul_eq_iff hU).mp hdiag
    have hD_norm : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
        Matrix.diagonal d * (Matrix.diagonal d)ᴴ := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      rw [Pi.star_apply, Quaternion.star_mul_self, quat_mul_star_self]
    rw [isQuatNormal_iff, hA]
    calc
      (U * Matrix.diagonal d * Uᴴ)ᴴ * (U * Matrix.diagonal d * Uᴴ)
          = U * (Matrix.diagonal d)ᴴ * (Uᴴ * U) * Matrix.diagonal d * Uᴴ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U * ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) * Uᴴ := by
            rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) * Uᴴ := by rw [hD_norm]
      _ = U * Matrix.diagonal d * (Uᴴ * U) * (Matrix.diagonal d)ᴴ * Uᴴ := by
            rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)ᴴ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Characterization of Hermitian quaternion matrices: a square quaternion matrix `A` is
Hermitian if and only if `A` is normal and every right eigenvalue of `A` is real. -/
theorem thm_2_1_part5 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    A.IsHermitian ↔
      IsQuatNormal A ∧ ∀ μ ∈ A.rightEigenvalues, ∃ r : ℝ, μ = (r : ℍ[ℝ]) := by
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · rw [isQuatNormal_iff, hA.eq]
    · intro μ hμ
      rw [Matrix.mem_rightEigenvalues_iff] at hμ
      obtain ⟨x, hx⟩ := hμ
      obtain ⟨hx_ne, hAx⟩ := (Matrix.isRightEigenpair_iff A x μ).mp hx
      have hquad : star x ⬝ᵥ (A *ᵥ x) = (star x ⬝ᵥ x) * μ := by
        rw [hAx, dotProduct, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc]
      have hq_re := quat_hermitian_quadForm_eq_coe_re hA x
      have hx_pos := quat_star_dotProduct_self_pos hx_ne
      have hx_re : star x ⬝ᵥ x = ((star x ⬝ᵥ x).re : ℍ[ℝ]) := by
        rw [quat_star_dotProduct_self]
        rfl
      refine ⟨(star x ⬝ᵥ x).re⁻¹ * (star x ⬝ᵥ (A *ᵥ x)).re, ?_⟩
      have hs_ne : ((star x ⬝ᵥ x).re : ℍ[ℝ]) ≠ 0 := by
        intro h0
        have : (star x ⬝ᵥ x).re = 0 := by simpa using congrArg QuaternionAlgebra.re h0
        linarith
      have hmul : ((star x ⬝ᵥ x).re : ℍ[ℝ]) * μ = ((star x ⬝ᵥ (A *ᵥ x)).re : ℍ[ℝ]) := by
        rw [← hx_re, ← hquad]; exact hq_re
      calc
        μ = ((star x ⬝ᵥ x).re : ℍ[ℝ])⁻¹ * (((star x ⬝ᵥ x).re : ℍ[ℝ]) * μ) := by
          rw [inv_mul_cancel_left₀ hs_ne]
        _ = ((star x ⬝ᵥ x).re : ℍ[ℝ])⁻¹ * ((star x ⬝ᵥ (A *ᵥ x)).re : ℍ[ℝ]) := by rw [hmul]
        _ = (((star x ⬝ᵥ x).re⁻¹ * (star x ⬝ᵥ (A *ᵥ x)).re : ℝ) : ℍ[ℝ]) := by
          rw [Quaternion.coe_mul, Quaternion.coe_inv]
  · rintro ⟨hNorm, hreal⟩
    obtain ⟨U, d, hU, hdiag, hd_eig⟩ := (thm_2_1_part4 A).mp hNorm
    have hD_herm : (Matrix.diagonal d).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      obtain ⟨r, hr⟩ := hreal (d i) (hd_eig i)
      rw [Pi.star_apply, hr]
      simp
    have hA : A = U * Matrix.diagonal d * Uᴴ := (conjTranspose_mul_mul_eq_iff hU).mp hdiag
    rw [Matrix.IsHermitian, hA]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD_herm.eq]

/-! ### Theorem 2.1(6): Hermitian Spectral Decomposition, Uniqueness, and Definiteness -/

/-- Uniqueness of the sorted real diagonal in unitary diagonalizations of a quaternion Hermitian
matrix. -/
theorem quat_hermitian_diagonal_unique {n : ℕ} {H U₁ U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    {d₁ d₂ : Fin n → ℝ} (hd₁ : Antitone d₁) (hd₂ : Antitone d₂)
    (heq₁ : U₁ᴴ * H * U₁ = Matrix.diagonal (fun i ↦ (d₁ i : ℍ[ℝ])))
    (heq₂ : U₂ᴴ * H * U₂ = Matrix.diagonal (fun i ↦ (d₂ i : ℍ[ℝ]))) :
    d₁ = d₂ := by
  have hdiag_char : ∀ (d : Fin n → ℝ),
      (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))).quatToComplex.charpoly =
        (((Finset.univ : Finset (Fin n)).val.map (fun i ↦ (d i : ℂ))).map (fun w : ℂ ↦
          (Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (star w)))).prod := by
    intro d
    have hTri : (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))).BlockTriangular id := by
      intro i j hlt
      exact Matrix.diagonal_apply_ne _ (ne_of_gt hlt)
    have hz : ∀ i : Fin n,
        Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) i i = ((d i : ℂ) : ℍ[ℝ]) := by
      intro i
      rw [Matrix.diagonal_apply_eq]
      ext <;> simp
    rw [charpoly_quatToComplex_of_blockTriangular hTri hz]
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]
  have hchar_eq :
      (((Finset.univ : Finset (Fin n)).val.map (fun i ↦ (d₁ i : ℂ))).map (fun w : ℂ ↦
        (Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (star w)))).prod =
      (((Finset.univ : Finset (Fin n)).val.map (fun i ↦ (d₂ i : ℂ))).map (fun w : ℂ ↦
        (Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (star w)))).prod := by
    rw [← hdiag_char d₁, ← hdiag_char d₂, ← heq₁, ← heq₂,
      charpoly_quatToComplex_conj hU₁, charpoly_quatToComplex_conj hU₂]
  have hm_c : (Finset.univ : Finset (Fin n)).val.map (fun i ↦ (d₁ i : ℂ)) =
      (Finset.univ : Finset (Fin n)).val.map (fun i ↦ (d₂ i : ℂ)) :=
    multiset_eq_of_prod_map_quad_eq
      (fun w hw ↦ by rcases Multiset.mem_map.mp hw with ⟨i, _, rfl⟩; simp)
      (fun w hw ↦ by rcases Multiset.mem_map.mp hw with ⟨i, _, rfl⟩; simp)
      hchar_eq
  have hm_r : (Finset.univ : Finset (Fin n)).val.map d₁ =
      (Finset.univ : Finset (Fin n)).val.map d₂ := by
    have hre := congrArg (Multiset.map Complex.re) hm_c
    simpa [Multiset.map_map, Function.comp_def] using hre
  exact antitone_eq_of_multiset_eq hd₁ hd₂ hm_r

/-- Positive semidefiniteness of a unitarily diagonalized quaternion Hermitian matrix is
equivalent to nonnegativity of all diagonal entries. -/
theorem isQuatPosSemidef_iff_forall_nonneg_of_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ]} (hA : A.IsHermitian) (hU : U ∈ unitary (Matrix n n ℍ[ℝ]))
    {d : n → ℝ} (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))) :
    IsQuatPosSemidef A ↔ ∀ i, 0 ≤ d i := by
  have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  rw [isQuatPosSemidef_def]
  constructor
  · rintro ⟨_, hpsd⟩ i
    let e : n → ℍ[ℝ] := Pi.single i (1 : ℍ[ℝ])
    have hi := hpsd (U *ᵥ e)
    rw [re_quadForm_of_unitary_diagonal hU hdiag] at hi
    have hsingle : Uᴴ *ᵥ (U *ᵥ e) = e := by
      rw [Matrix.mulVec_mulVec, hUL, Matrix.one_mulVec]
    rw [hsingle, Finset.sum_eq_single i] at hi
    · simpa [e] using hi
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · intro hd
    refine ⟨hA, fun x ↦ ?_⟩
    rw [re_quadForm_of_unitary_diagonal hU hdiag]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) Quaternion.normSq_nonneg

/-- Positive definiteness of a unitarily diagonalized quaternion Hermitian matrix is equivalent
to strict positivity of all diagonal entries. -/
theorem isQuatPosDef_iff_forall_pos_of_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ]} (hA : A.IsHermitian) (hU : U ∈ unitary (Matrix n n ℍ[ℝ]))
    {d : n → ℝ} (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))) :
    IsQuatPosDef A ↔ ∀ i, 0 < d i := by
  have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  rw [isQuatPosDef_def]
  constructor
  · rintro ⟨_, hpd⟩ i
    let e : n → ℍ[ℝ] := Pi.single i (1 : ℍ[ℝ])
    have hne : U *ᵥ e ≠ 0 := by
      intro h0
      have h1 : e = 0 := by
        calc
          e = (Uᴴ * U) *ᵥ e := by rw [hUL, Matrix.one_mulVec]
          _ = Uᴴ *ᵥ (U *ᵥ e) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact (one_ne_zero : (1 : ℍ[ℝ]) ≠ 0) (by simpa [e] using congrFun h1 i)
    have hi := hpd (U *ᵥ e) hne
    rw [re_quadForm_of_unitary_diagonal hU hdiag] at hi
    have hsingle : Uᴴ *ᵥ (U *ᵥ e) = e := by
      rw [Matrix.mulVec_mulVec, hUL, Matrix.one_mulVec]
    rw [hsingle, Finset.sum_eq_single i] at hi
    · simpa [e] using hi
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · intro hd
    refine ⟨hA, fun x hx ↦ ?_⟩
    rw [re_quadForm_of_unitary_diagonal hU hdiag]
    have hy_ne : Uᴴ *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      calc
        x = (U * Uᴴ) *ᵥ x := by rw [hUR, Matrix.one_mulVec]
        _ = U *ᵥ (Uᴴ *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    obtain ⟨i, hi⟩ : ∃ i, (Uᴴ *ᵥ x) i ≠ 0 := by
      by_contra h; push Not at h; exact hy_ne (funext h)
    have hnorm_pos : 0 < Quaternion.normSq ((Uᴴ *ᵥ x) i) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg
        (Ne.symm (mt Quaternion.normSq_eq_zero.mp hi))
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hd j).le Quaternion.normSq_nonneg)
      ⟨i, Finset.mem_univ i, mul_pos (hd i) hnorm_pos⟩

/-- Spectral decomposition and definiteness criteria for quaternion Hermitian matrices: every
quaternion Hermitian matrix `A` is unitarily diagonalizable with a unique antitone tuple
`d : Fin n → ℝ` of real right eigenvalues exhausting `A.rightEigenvalues`; furthermore, `A` is
positive semidefinite (resp. positive definite) iff all `d i ≥ 0` (resp. `d i > 0`), and when
`0 < n` iff the smallest eigenvalue `d ⟨n - 1, _⟩` is `≥ 0` (resp. `> 0`). -/
theorem thm_2_1_part6 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℝ),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      Antitone d ∧
      Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) ∧
      (∀ i, (d i : ℍ[ℝ]) ∈ A.rightEigenvalues) ∧
      (∀ μ ∈ A.rightEigenvalues, ∃ i, μ = (d i : ℍ[ℝ])) ∧
      (∀ d' : Fin n → ℝ, Antitone d' →
        (∃ U' ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
          U'ᴴ * A * U' = Matrix.diagonal (fun i ↦ (d' i : ℍ[ℝ]))) → d' = d) ∧
      (IsQuatPosSemidef A ↔ ∀ i, 0 ≤ d i) ∧
      (IsQuatPosDef A ↔ ∀ i, 0 < d i) ∧
      (∀ hn : 0 < n, IsQuatPosSemidef A ↔ 0 ≤ d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
      (∀ hn : 0 < n, IsQuatPosDef A ↔ 0 < d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  obtain ⟨U₀, d₀, hd₀_mono, hdiag₀⟩ :=
    hA.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal_monotone
  let P : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun i j ↦ if i = j.rev then 1 else 0
  have hP_herm : Pᴴ = P := by
    apply Matrix.ext; intro i j
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply]
    by_cases h : j = i.rev
    · subst h; simp [Fin.rev_rev]
    · have h' : i ≠ j.rev := fun hi ↦ h (by rw [hi, Fin.rev_rev])
      simp [h, h']
  have hP_sq : P * P = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    simp only [P, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i.rev]
    · by_cases h : i = j
      · subst h; simp [Fin.rev_rev]
      · have h' : i.rev ≠ j.rev := fun hr ↦ h (Fin.rev_injective hr)
        simp [h, h']
    · intro k _ hk
      have hne : i ≠ k.rev := fun hi ↦ hk (by rw [hi, Fin.rev_rev])
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hP_unit : P ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hP_herm]
    exact ⟨hP_sq, hP_sq⟩
  let U : Matrix (Fin n) (Fin n) ℍ[ℝ] := U₀.1 * P
  let d : Fin n → ℝ := fun i ↦ d₀ i.rev
  have hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := Submonoid.mul_mem _ U₀.2 hP_unit
  have hd_anti : Antitone d := fun _ _ hle ↦ hd₀_mono (Fin.rev_le_rev.mpr hle)
  have hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) := by
    calc
      Uᴴ * A * U = Pᴴ * (U₀.1ᴴ * A * U₀.1) * P := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun i ↦ (d₀ i : ℍ[ℝ])) * P := by rw [hdiag₀, hP_herm]
      _ = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) := by
        apply Matrix.ext; intro i j
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, P, Matrix.of_apply]
        rw [Finset.sum_eq_single i.rev]
        · by_cases hij : i = j
          · subst hij; simp [d, Fin.rev_rev]
          · have h' : i.rev ≠ j.rev := fun hr ↦ hij (Fin.rev_injective hr)
            simp [hij, h']
        · intro k _ hk
          have hne : i ≠ k.rev := fun hi ↦ hk (by rw [hi, Fin.rev_rev])
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hpsd_iff := isQuatPosSemidef_iff_forall_nonneg_of_diag hA hU hdiag
  have hpd_iff := isQuatPosDef_iff_forall_pos_of_diag hA hU hdiag
  refine ⟨U, d, hU, hd_anti, hdiag,
    diag_mem_rightEigenvalues_of_unitary_conj hU hdiag, ?_, ?_, hpsd_iff, hpd_iff, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨r, rfl⟩ := ((thm_2_1_part5 A).mp hA).2 μ hμ
    have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
    have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
    have hD_mem : (r : ℍ[ℝ]) ∈ (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))).rightEigenvalues := by
      rw [← hdiag, Matrix.rightEigenvalues_conj_of_mul_eq_one A hUL hUR]
      exact hμ
    obtain ⟨y, hy⟩ := (Matrix.mem_rightEigenvalues_iff _ _).mp hD_mem
    obtain ⟨hy_ne, hDy⟩ := (Matrix.isRightEigenpair_iff _ _ _).mp hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra h; push Not at h; exact hy_ne (funext h)
    have hcomp := congrFun hDy i
    rw [Matrix.mulVec_diagonal, ← coe_real_comm r (y i)] at hcomp
    exact ⟨i, (mul_right_cancel₀ hi hcomp).symm⟩
  · rintro d' hd' ⟨U', hU', hdiag'⟩
    exact quat_hermitian_diagonal_unique hU' hU hd' hd_anti hdiag' hdiag
  · intro hn
    rw [hpsd_iff]
    constructor
    · intro h; exact h ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    · intro h i
      exact le_trans h (hd_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))
  · intro hn
    rw [hpd_iff]
    constructor
    · intro h; exact h ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    · intro h i
      exact lt_of_lt_of_le h (hd_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))

/-! ### Proposition 2.2: Rayleigh Quotient for Right Eigenpairs -/

/-- For any quaternion matrix `A` and vector `x`, `(star x ⬝ᵥ x)⁻¹` commutes with
`star x ⬝ᵥ (A *ᵥ x)`. -/
theorem quat_rayleigh_comm {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    (star x ⬝ᵥ x)⁻¹ * (star x ⬝ᵥ (A *ᵥ x)) = (star x ⬝ᵥ (A *ᵥ x)) * (star x ⬝ᵥ x)⁻¹ := by
  rw [quat_star_dotProduct_self, ← Quaternion.coe_inv]
  exact coe_real_comm _ _

/-- Rayleigh quotient formula for a right eigenpair: if `μ` is a right eigenvalue of `A` with
right eigenvector `x`, then `μ = (star x ⬝ᵥ x)⁻¹ * (star x ⬝ᵥ (A *ᵥ x))` and
`μ = (star x ⬝ᵥ (A *ᵥ x)) * (star x ⬝ᵥ x)⁻¹`. -/
theorem prop_2_2 {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ]} {x : n → ℍ[ℝ]} {μ : ℍ[ℝ]}
    (hx : Matrix.IsRightEigenpair A x μ) :
    μ = (star x ⬝ᵥ x)⁻¹ * (star x ⬝ᵥ (A *ᵥ x)) ∧
      μ = (star x ⬝ᵥ (A *ᵥ x)) * (star x ⬝ᵥ x)⁻¹ := by
  obtain ⟨hx_ne, hAx⟩ := (Matrix.isRightEigenpair_iff A x μ).mp hx
  have hnorm_ne : star x ⬝ᵥ x ≠ 0 :=
    mt (quat_star_dotProduct_self_eq_zero_iff x).mp hx_ne
  have hquad : star x ⬝ᵥ (A *ᵥ x) = (star x ⬝ᵥ x) * μ := by
    rw [hAx, dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc]
  have h1 : μ = (star x ⬝ᵥ x)⁻¹ * (star x ⬝ᵥ (A *ᵥ x)) := by
    rw [hquad, inv_mul_cancel_left₀ hnorm_ne]
  exact ⟨h1, h1.trans (quat_rayleigh_comm A x)⟩

/-! ### Orthogonality and Simple-Eigenspace Range Helpers -/

/-- Right eigenvectors of a quaternion Hermitian matrix corresponding to distinct real
eigenvalues are orthogonal. -/
theorem quat_hermitian_eigenvector_orthogonal_of_ne {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ]} (hA : A.IsHermitian) {x y : n → ℍ[ℝ]} {r₁ r₂ : ℝ}
    (hx : Matrix.IsRightEigenpair A x (r₁ : ℍ[ℝ]))
    (hy : Matrix.IsRightEigenpair A y (r₂ : ℍ[ℝ])) (hne : r₁ ≠ r₂) :
    star x ⬝ᵥ y = 0 := by
  have hAx := ((Matrix.isRightEigenpair_iff A x (r₁ : ℍ[ℝ])).mp hx).2
  have hAy := ((Matrix.isRightEigenpair_iff A y (r₂ : ℍ[ℝ])).mp hy).2
  have h1 : star x ⬝ᵥ (A *ᵥ y) = (r₂ : ℍ[ℝ]) * (star x ⬝ᵥ y) := by
    rw [hAy, coe_real_comm r₂, dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc]
  have h2 : star x ⬝ᵥ (A *ᵥ y) = (r₁ : ℍ[ℝ]) * (star x ⬝ᵥ y) := by
    rw [star_dotProduct_mulVec, hA.eq, hAx, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsr : star (r₁ : ℍ[ℝ]) = (r₁ : ℍ[ℝ]) := by ext <;> simp
    simp only [Pi.star_apply, star_mul, hsr, mul_assoc]
  have hdiff : ((r₁ - r₂ : ℝ) : ℍ[ℝ]) * (star x ⬝ᵥ y) = 0 := by
    rw [Quaternion.coe_sub, sub_mul, ← h2, ← h1, sub_self]
  have hsub_ne : ((r₁ - r₂ : ℝ) : ℍ[ℝ]) ≠ 0 := by
    intro h0
    have : r₁ - r₂ = 0 := by simpa using congrArg QuaternionAlgebra.re h0
    exact hne (sub_eq_zero.mp this)
  exact (mul_eq_zero.mp hdiff).resolve_left hsub_ne

/-- Fredholm-type range characterization for a simple real eigenvalue `r` of a unitarily
diagonalized quaternion Hermitian matrix `A`: `(r • 1 - A) *ᵥ y = b` is solvable iff `b` is
orthogonal to any right eigenvector `x` of `A` for `r`. -/
theorem quat_hermitian_simple_eigenspace_range_eq_perp {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) {d : Fin n → ℝ}
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])))
    {r : ℝ} (hsimple : (Finset.univ.filter fun i : Fin n ↦ d i = r).card = 1)
    {x : Fin n → ℍ[ℝ]} (hx : Matrix.IsRightEigenpair A x (r : ℍ[ℝ]))
    (b : Fin n → ℍ[ℝ]) :
    (∃ y : Fin n → ℍ[ℝ], (r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) *ᵥ y = b) ↔
      star x ⬝ᵥ b = 0 := by
  have hUL : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hUR : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hsimple
  have hdk : d k = r := by
    have hk_mem : k ∈ Finset.univ.filter (fun i : Fin n ↦ d i = r) := by
      rw [hk_eq]; exact Finset.mem_singleton_self k
    exact (Finset.mem_filter.mp hk_mem).2
  have hd_uniq : ∀ j : Fin n, d j = r → j = k := by
    intro j hj
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin n ↦ d i = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hk_eq] at hj_mem
    exact Finset.mem_singleton.mp hj_mem
  let x' : Fin n → ℍ[ℝ] := Uᴴ *ᵥ x
  let b' : Fin n → ℍ[ℝ] := Uᴴ *ᵥ b
  have hx_eq : x = U *ᵥ x' := by
    change x = U *ᵥ (Uᴴ *ᵥ x)
    rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
  have hb_eq : b = U *ᵥ b' := by
    change b = U *ᵥ (Uᴴ *ᵥ b)
    rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
  have hx'_zero : ∀ j : Fin n, j ≠ k → x' j = 0 := by
    intro j hjk
    have hAx := ((Matrix.isRightEigenpair_iff A x (r : ℍ[ℝ])).mp hx).2
    have hDx' : Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *ᵥ x' = fun i ↦ x' i * (r : ℍ[ℝ]) := by
      calc
        Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *ᵥ x'
            = (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ x) := by rw [hdiag]
        _ = Uᴴ *ᵥ (A *ᵥ (U *ᵥ (Uᴴ *ᵥ x))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ (A *ᵥ x) := by rw [← hx_eq]
        _ = Uᴴ *ᵥ (fun i ↦ x i * (r : ℍ[ℝ])) := by rw [hAx]
        _ = fun i ↦ x' i * (r : ℍ[ℝ]) := mulVec_mul_right_quat Uᴴ x (r : ℍ[ℝ])
    have hcomp := congrFun hDx' j
    rw [Matrix.mulVec_diagonal, ← coe_real_comm r (x' j)] at hcomp
    have hdiff : ((d j - r : ℝ) : ℍ[ℝ]) * x' j = 0 := by
      rw [Quaternion.coe_sub, sub_mul, hcomp, sub_self]
    have hne : ((d j - r : ℝ) : ℍ[ℝ]) ≠ 0 := by
      intro h0
      have hsub0 : d j - r = 0 := by simpa using congrArg QuaternionAlgebra.re h0
      exact hjk (hd_uniq j (sub_eq_zero.mp hsub0))
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hx'_k_ne : x' k ≠ 0 := by
    intro hk0
    have hx'0 : x' = 0 := by
      funext j
      by_cases hjk : j = k
      · subst hjk; exact hk0
      · exact hx'_zero j hjk
    have hx0 : x = 0 := by rw [hx_eq, hx'0, Matrix.mulVec_zero]
    exact ((Matrix.isRightEigenpair_iff A x (r : ℍ[ℝ])).mp hx).1 hx0
  have hperp_iff : star x ⬝ᵥ b = 0 ↔ b' k = 0 := by
    have hdot : star x ⬝ᵥ b = star (x' k) * b' k := by
      calc
        star x ⬝ᵥ b = star (U *ᵥ x') ⬝ᵥ (U *ᵥ b') := by rw [hx_eq, hb_eq]
        _ = star (Uᴴᴴ *ᵥ x') ⬝ᵥ (U *ᵥ b') := by rw [Matrix.conjTranspose_conjTranspose]
        _ = star x' ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ b')) := (star_dotProduct_mulVec Uᴴ x' (U *ᵥ b')).symm
        _ = star x' ⬝ᵥ ((Uᴴ * U) *ᵥ b') := by rw [Matrix.mulVec_mulVec]
        _ = star x' ⬝ᵥ b' := by rw [hUL, Matrix.one_mulVec]
        _ = star (x' k) * b' k := by
            rw [dotProduct, Finset.sum_eq_single k]
            · rfl
            · intro j _ hjk
              simp [Pi.star_apply, hx'_zero j hjk]
            · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [hdot, mul_eq_zero]
    have hstar_ne : star (x' k) ≠ 0 := by
      intro h0
      exact hx'_k_ne (by simpa using congrArg star h0)
    exact ⟨fun h ↦ h.resolve_left hstar_ne, Or.inr⟩
  have hM_conj : Uᴴ * (r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) * U =
      Matrix.diagonal (fun j ↦ ((r - d j : ℝ) : ℍ[ℝ])) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUL]
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij
      have hr1 : r • (1 : ℍ[ℝ]) = (r : ℍ[ℝ]) := by ext <;> simp
      simp [Quaternion.coe_sub, hr1]
    · simp [hij, Matrix.one_apply_ne hij]
  rw [hperp_iff]
  constructor
  · rintro ⟨y, hy⟩
    let y' : Fin n → ℍ[ℝ] := Uᴴ *ᵥ y
    have hy_eq : y = U *ᵥ y' := by
      change y = U *ᵥ (Uᴴ *ᵥ y)
      rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
    have hsys : Matrix.diagonal (fun j ↦ ((r - d j : ℝ) : ℍ[ℝ])) *ᵥ y' = b' := by
      calc
        Matrix.diagonal (fun j ↦ ((r - d j : ℝ) : ℍ[ℝ])) *ᵥ y'
            = (Uᴴ * (r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) * U) *ᵥ y' := by rw [hM_conj]
        _ = Uᴴ *ᵥ ((r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) *ᵥ (U *ᵥ y')) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᴴ *ᵥ b := by rw [← hy_eq, hy]
    have hcomp := congrFun hsys k
    rw [Matrix.mulVec_diagonal, hdk, sub_self] at hcomp
    simpa using hcomp.symm
  · intro hbk
    let y' : Fin n → ℍ[ℝ] :=
      fun j ↦ if j = k then 0 else (((r - d j)⁻¹ : ℝ) : ℍ[ℝ]) * b' j
    refine ⟨U *ᵥ y', ?_⟩
    have hsys : Matrix.diagonal (fun j ↦ ((r - d j : ℝ) : ℍ[ℝ])) *ᵥ y' = b' := by
      funext j
      rw [Matrix.mulVec_diagonal]
      by_cases hjk : j = k
      · subst hjk
        simp [y', hdk, hbk]
      · have hne : r - d j ≠ 0 := by
          intro h0
          exact hjk (hd_uniq j (sub_eq_zero.mp h0).symm)
        have h1 : ((1 : ℝ) : ℍ[ℝ]) = 1 := by ext <;> simp
        simp only [y', hjk, ↓reduceIte, ← mul_assoc, ← Quaternion.coe_mul, mul_inv_cancel₀ hne,
          h1, one_mul]
    calc
      (r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) *ᵥ (U *ᵥ y')
          = (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) *ᵥ
              ((r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) *ᵥ (U *ᵥ y')) := by
            rw [Matrix.one_mulVec]
      _ = (U * Uᴴ) *ᵥ ((r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) *ᵥ (U *ᵥ y')) := by
            rw [hUR]
      _ = U *ᵥ (Uᴴ *ᵥ ((r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) *ᵥ (U *ᵥ y'))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = U *ᵥ ((Uᴴ * (r • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) - A) * U) *ᵥ y') := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ b' := by rw [hM_conj, hsys]
      _ = b := hb_eq.symm

end Papers.arxiv_2111_12211
