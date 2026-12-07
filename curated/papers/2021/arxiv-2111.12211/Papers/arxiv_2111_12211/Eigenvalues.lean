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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2111_12211.Defs

import PaperLib.LinearAlgebra.Quaternion.DualSpectral

/-!
# Eigenvalues of Dual Quaternion Matrices (Section 3)

This module formalizes Section 3 of Liqun Qi and Ziyan Luo, *Eigenvalues and Singular Values of
Dual Quaternion Matrices* (`arXiv:2111.12211`), under standard Lean axioms.

## Main results

Note: In Section 3 of `main.tex`, `` compiles as Proposition 3.1, shifting the
subsequent compiled theorem and proposition numbers by `+1` relative to the `\label` suffixes used
in the Lean declaration names below.

* `prop_3_1`: Rayleigh-quotient formula for right eigenpairs of a dual quaternion matrix
  (Proposition 3.1, ``).
* `rightEigenpair_smul_right`, `exists_rightEigenpair_of_isDQSimilar`: similarity invariance of
  right eigenvalues under conjugation by appreciable dual quaternions.
* `thm_3_1_mp`, `thm_3_1_iff`, `thm_3_1`: standard/infinitesimal characterization of right
  eigenpairs of a dual quaternion matrix (Theorem 3.2, ``).
* `thm_3_2_isDualNumber_and_formula`, `thm_3_2_at_most_n_eigenvalues`, `thm_3_2_posSemidef`,
  `thm_3_2_posDef`: spectral properties of Hermitian, positive semidefinite, and positive definite
  dual quaternion matrices (Theorem 3.3, ``).
* `thm_3_3_simple`, `thm_3_3_all_simple`: perturbation construction of eigenvalues and eigenvectors
  of a Hermitian dual quaternion matrix from simple eigenvalues of its standard part
  (Theorem 3.4, ``).
* `prop_3_4`, `prop_3_4_same_standard_part_not_orthogonal`: orthogonality of eigenvectors for
  eigenvalues with distinct standard parts, and a `2 × 2` counterexample showing `λ ≠ μ` alone is
  insufficient (Proposition 3.5, ``).
-/

public section

namespace Papers.arxiv_2111_12211

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

/-! ### Private Algebraic Helpers -/

private theorem dqInv_coe (d : ℝ[ε]) :
    dqInv (d : ℍ[ℝ[ε]]) = (dualInv d : ℍ[ℝ[ε]]) := by
  apply dq_ext
  · rw [dqInv_def, dqSt_dqMk, dqSt_coe, dqSt_coe, fst_dualInv]
    ext <;> simp
  · rw [dqInv_def, dqInf_dqMk, dqSt_coe, dqInf_coe, dqInf_coe, snd_dualInv]
    ext <;> simp

private theorem dqInv_star_dotProduct_self_commute {n : Type*} [Fintype n]
    (x : n → ℍ[ℝ[ε]]) (q : ℍ[ℝ[ε]]) :
    dqInv (star x ⬝ᵥ x) * q = q * dqInv (star x ⬝ᵥ x) := by
  rw [dq_star_dotProduct_self_eq_coe_re x, dqInv_coe]
  exact coe_dualNumber_commute _ q

private theorem isAppreciableDQ_star_dotProduct_self {n : Type*} [Fintype n]
    {x : n → ℍ[ℝ[ε]]} (hx : IsAppreciableVec x) :
    IsAppreciableDQ (star x ⬝ᵥ x) := by
  rw [isAppreciableVec_def] at hx
  rw [isAppreciableDQ_iff, dqSt_star_dotProduct, ne_eq, quat_star_dotProduct_self_eq_zero_iff]
  exact hx

private theorem dotProduct_mul_right {n R : Type*} [Fintype n] [Semiring R]
    (u v : n → R) (c : R) :
    u ⬝ᵥ (fun i ↦ v i * c) = (u ⬝ᵥ v) * c := by
  simp [dotProduct, Finset.sum_mul, mul_assoc]

private theorem star_mul_right_dotProduct {n R : Type*} [Fintype n] [Ring R] [StarRing R]
    (u v : n → R) (c : R) :
    star (fun i ↦ u i * c) ⬝ᵥ v = star c * (star u ⬝ᵥ v) := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]

private theorem mulVec_mul_right {m n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) (x : n → R) (c : R) :
    A *ᵥ (fun j ↦ x j * c) = fun i ↦ (A *ᵥ x) i * c := by
  funext i
  exact dotProduct_mul_right (A i) x c

private theorem coe_real_quat_commute (r : ℝ) (q : ℍ[ℝ]) :
    (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) :=
  QuaternionAlgebra.coe_commutes r q

private theorem real_smul_quat (r : ℝ) (q : ℍ[ℝ]) :
    r • q = (r : ℍ[ℝ]) * q := by
  ext <;> simp

private theorem coe_real_inv_quat (r : ℝ) :
    ((r⁻¹ : ℝ) : ℍ[ℝ]) = (r : ℍ[ℝ])⁻¹ :=
  map_inv₀ (algebraMap ℝ ℍ[ℝ]) r

private theorem coe_sub_dq (a b : ℝ[ε]) :
    ((a - b : ℝ[ε]) : ℍ[ℝ[ε]]) = (a : ℍ[ℝ[ε]]) - (b : ℍ[ℝ[ε]]) := by
  ext <;> simp

private theorem coe_mul_dq (a b : ℝ[ε]) :
    ((a * b : ℝ[ε]) : ℍ[ℝ[ε]]) = (a : ℍ[ℝ[ε]]) * (b : ℍ[ℝ[ε]]) := by
  ext <;> simp

private theorem isDualNumberDQ_eq_coe_re {q : ℍ[ℝ[ε]]} (hq : IsDualNumberDQ q) :
    q = (q.re : ℍ[ℝ[ε]]) := by
  rw [isDualNumberDQ_iff] at hq
  rcases hq with ⟨d, rfl⟩
  simp

private theorem vecSt_ne_zero_of_rightEigenpair {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    {x : n → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} (h : Matrix.IsDualQuatRightEigenpair A x lam) :
    vecSt x ≠ 0 := by
  rw [Matrix.isDualQuatRightEigenpair_def] at h
  rw [vecSt_def]
  simpa [dqSt_def] using h.1

private theorem isAppreciableVec_of_rightEigenpair {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ[ε]]} {x : n → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]}
    (h : Matrix.IsDualQuatRightEigenpair A x lam) :
    IsAppreciableVec x := by
  rw [isAppreciableVec_def]
  exact vecSt_ne_zero_of_rightEigenpair h

private theorem mulVec_eq_of_rightEigenpair {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    {x : n → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} (h : Matrix.IsDualQuatRightEigenpair A x lam) :
    A *ᵥ x = fun i ↦ x i * lam := by
  rw [Matrix.isDualQuatRightEigenpair_def] at h
  exact h.2

/-! ### Proposition 3.1 (``) and Similarity Invariance -/

/-- Compiled Proposition 3.1 (``): for any right eigenpair `(x, lam)` of a dual
quaternion matrix `A`, `x* x` is an appreciable dual number, `(x* x)⁻¹` commutes with `x* A x`,
and `lam = (x* x)⁻¹ (x* A x) = (x* A x) (x* x)⁻¹`. -/
theorem prop_3_1 {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    {x : n → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} (h : Matrix.IsDualQuatRightEigenpair A x lam) :
    IsAppreciableDQ (star x ⬝ᵥ x) ∧
    IsDualNumberDQ (star x ⬝ᵥ x) ∧
    dqInv (star x ⬝ᵥ x) * (star x ⬝ᵥ (A *ᵥ x)) = (star x ⬝ᵥ (A *ᵥ x)) * dqInv (star x ⬝ᵥ x) ∧
    lam = dqInv (star x ⬝ᵥ x) * (star x ⬝ᵥ (A *ᵥ x)) ∧
    lam = (star x ⬝ᵥ (A *ᵥ x)) * dqInv (star x ⬝ᵥ x) := by
  have hx : IsAppreciableVec x := isAppreciableVec_of_rightEigenpair h
  have happ : IsAppreciableDQ (star x ⬝ᵥ x) := isAppreciableDQ_star_dotProduct_self hx
  have hdn : IsDualNumberDQ (star x ⬝ᵥ x) :=
    (isDualNumberDQ_iff _).mpr ⟨(star x ⬝ᵥ x).re, dq_star_dotProduct_self_eq_coe_re x⟩
  have hcomm : dqInv (star x ⬝ᵥ x) * (star x ⬝ᵥ (A *ᵥ x)) =
      (star x ⬝ᵥ (A *ᵥ x)) * dqInv (star x ⬝ᵥ x) :=
    dqInv_star_dotProduct_self_commute x (star x ⬝ᵥ (A *ᵥ x))
  have hmul : star x ⬝ᵥ (A *ᵥ x) = (star x ⬝ᵥ x) * lam := by
    rw [mulVec_eq_of_rightEigenpair h, dotProduct_mul_right]
  have hleft : lam = dqInv (star x ⬝ᵥ x) * (star x ⬝ᵥ (A *ᵥ x)) := by
    rw [hmul, ← mul_assoc, dqInv_mul_cancel happ, one_mul]
  exact ⟨happ, hdn, hcomm, hleft, hleft.trans hcomm⟩

/-- Right-scaling an appreciable right eigenvector by an appreciable dual quaternion `q`
conjugates the corresponding right eigenvalue by `q`. -/
theorem rightEigenpair_smul_right {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    {x : n → ℍ[ℝ[ε]]} {lam q : ℍ[ℝ[ε]]}
    (h : Matrix.IsDualQuatRightEigenpair A x lam) (hq : IsAppreciableDQ q) :
    Matrix.IsDualQuatRightEigenpair A (fun i ↦ x i * q) (dqInv q * lam * q) := by
  rw [Matrix.isDualQuatRightEigenpair_iff]
  have hx : IsAppreciableVec x := isAppreciableVec_of_rightEigenpair h
  obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_iff x).mp hx
  have hi₀' : dqSt (x i₀) ≠ 0 := (isAppreciableDQ_iff (x i₀)).mp hi₀
  have hq' : dqSt q ≠ 0 := (isAppreciableDQ_iff q).mp hq
  refine ⟨⟨i₀, ?_⟩, fun i ↦ ?_⟩
  · rw [← dqSt_def, dqSt_mul]
    exact mul_ne_zero hi₀' hq'
  · have hAi : (A *ᵥ fun j ↦ x j * q) i = (A *ᵥ x) i * q :=
      congr_fun (mulVec_mul_right A x q) i
    rw [hAi, mulVec_eq_of_rightEigenpair h]
    calc
      x i * lam * q = x i * (1 * lam) * q := by rw [one_mul]
      _ = x i * ((q * dqInv q) * lam) * q := by rw [mul_dqInv_cancel hq]
      _ = x i * q * (dqInv q * lam * q) := by simp only [mul_assoc]

/-- If `lam` is a right eigenvalue of `A` and `μ` is similar to `lam`, then `μ` is also a right
eigenvalue of `A`. -/
theorem exists_rightEigenpair_of_isDQSimilar {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    {lam μ : ℍ[ℝ[ε]]} (hlam : ∃ x, Matrix.IsDualQuatRightEigenpair A x lam)
    (hsim : IsDQSimilar lam μ) :
    ∃ y, Matrix.IsDualQuatRightEigenpair A y μ := by
  rcases hlam with ⟨x, hx⟩
  rw [isDQSimilar_def] at hsim
  rcases hsim with ⟨u, hu, rfl⟩
  exact ⟨fun i ↦ x i * u, rightEigenpair_smul_right hx hu⟩

/-! ### Theorem 3.2 (``) -/

/-- Compiled Theorem 3.2 (``), forward part: any right eigenpair `(x, lam)` of a dual
quaternion matrix `A` induces a right eigenpair `(vecSt x, dqSt lam)` of `Matrix.quatDualFst A`,
together with the quaternion Rayleigh-quotient formula for `dqSt lam`. -/
theorem thm_3_1_mp {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    {x : n → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} (h : Matrix.IsDualQuatRightEigenpair A x lam) :
    Matrix.IsRightEigenpair (Matrix.quatDualFst A) (vecSt x) (dqSt lam) ∧
    dqSt lam = (star (vecSt x) ⬝ᵥ vecSt x)⁻¹ *
      (star (vecSt x) ⬝ᵥ (Matrix.quatDualFst A *ᵥ vecSt x)) := by
  have hx : vecSt x ≠ 0 := vecSt_ne_zero_of_rightEigenpair h
  have hst_eq : Matrix.quatDualFst A *ᵥ vecSt x = fun i ↦ vecSt x i * dqSt lam := by
    rw [← vecSt_mulVec, mulVec_eq_of_rightEigenpair h]
    funext i
    simp [vecSt_apply]
  have hre : Matrix.IsRightEigenpair (Matrix.quatDualFst A) (vecSt x) (dqSt lam) :=
    (Matrix.isRightEigenpair_iff _ _ _).mpr ⟨hx, hst_eq⟩
  have hnorm_ne : star (vecSt x) ⬝ᵥ vecSt x ≠ 0 :=
    mt (quat_star_dotProduct_self_eq_zero_iff (vecSt x)).mp hx
  have hray : dqSt lam = (star (vecSt x) ⬝ᵥ vecSt x)⁻¹ *
      (star (vecSt x) ⬝ᵥ (Matrix.quatDualFst A *ᵥ vecSt x)) := by
    rw [hst_eq, dotProduct_mul_right, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]
  exact ⟨hre, hray⟩

/-- Compiled Theorem 3.2 (``), equivalence part: given a standard-part right eigenpair
`(vecSt x, dqSt lam)` of `Matrix.quatDualFst A`, `(x, lam)` is a right eigenpair of `A` iff the
infinitesimal parts satisfy the linear compatibility equation. -/
theorem thm_3_1_iff {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    {x : n → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]}
    (hst : Matrix.IsRightEigenpair (Matrix.quatDualFst A) (vecSt x) (dqSt lam)) :
    Matrix.IsDualQuatRightEigenpair A x lam ↔
      (fun i ↦ vecSt x i * dqInf lam) =
        Matrix.quatDualSnd A *ᵥ vecSt x + Matrix.quatDualFst A *ᵥ vecInf x -
          fun i ↦ vecInf x i * dqSt lam := by
  rw [Matrix.isRightEigenpair_iff] at hst
  rw [Matrix.isDualQuatRightEigenpair_def]
  have hst_fun : (fun i ↦ (Quaternion.dualNumberEquiv (x i)).fst) = vecSt x := by
    funext i
    rw [vecSt_apply, dqSt_def]
  rw [hst_fun]
  constructor
  · rintro ⟨_, hmul⟩
    have hinf := congrArg vecInf hmul
    rw [vecInf_mulVec] at hinf
    funext i
    have hi := congr_fun hinf i
    simp only [Pi.add_apply, Pi.sub_apply, vecInf_apply, dqInf_mul, vecSt_apply] at hi ⊢
    rw [eq_sub_iff_add_eq, ← hi, add_comm]
  · intro hinf_eq
    refine ⟨hst.1, funext fun i ↦ dq_ext ?_ ?_⟩
    · rw [← vecSt_apply, vecSt_mulVec, hst.2, dqSt_mul]
      simp only [vecSt_apply]
    · rw [← vecInf_apply, vecInf_mulVec, dqInf_mul]
      have hi := congr_fun hinf_eq i
      simp only [Pi.add_apply, Pi.sub_apply, vecSt_apply, vecInf_apply] at hi ⊢
      rw [hi, sub_add_cancel, add_comm]

/-- Compiled Theorem 3.2 (``): combined standard-part and infinitesimal-part
characterization of right eigenpairs of a dual quaternion matrix. -/
theorem thm_3_1 {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    {x : n → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} :
    (Matrix.IsDualQuatRightEigenpair A x lam →
      Matrix.IsRightEigenpair (Matrix.quatDualFst A) (vecSt x) (dqSt lam) ∧
      dqSt lam = (star (vecSt x) ⬝ᵥ vecSt x)⁻¹ *
        (star (vecSt x) ⬝ᵥ (Matrix.quatDualFst A *ᵥ vecSt x))) ∧
    (Matrix.IsRightEigenpair (Matrix.quatDualFst A) (vecSt x) (dqSt lam) →
      (Matrix.IsDualQuatRightEigenpair A x lam ↔
        (fun i ↦ vecSt x i * dqInf lam) =
          Matrix.quatDualSnd A *ᵥ vecSt x + Matrix.quatDualFst A *ᵥ vecInf x -
            fun i ↦ vecInf x i * dqSt lam)) :=
  ⟨thm_3_1_mp, thm_3_1_iff⟩

/-! ### Theorem 3.3 (``) -/

/-- Compiled Theorem 3.3 (``), part 1: any right eigenvalue of a Hermitian dual
quaternion matrix is a dual number, its standard part is a real right eigenvalue of
`Matrix.quatDualFst A`, and its infinitesimal part is given by the Rayleigh quotient of
`Matrix.quatDualSnd A`. -/
theorem thm_3_2_isDualNumber_and_formula {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    (hA : A.IsHermitian) {x : n → ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]}
    (h : Matrix.IsDualQuatRightEigenpair A x lam) :
    IsDualNumberDQ lam ∧
    IsDualQuatEigenpair A x lam.re ∧
    Matrix.IsRightEigenpair (Matrix.quatDualFst A) (vecSt x) ((lam.re.fst : ℝ) : ℍ[ℝ]) ∧
    ((lam.re.snd : ℝ) : ℍ[ℝ]) = (star (vecSt x) ⬝ᵥ vecSt x)⁻¹ *
      (star (vecSt x) ⬝ᵥ (Matrix.quatDualSnd A *ᵥ vecSt x)) := by
  have hp := prop_3_1 h
  have hdn : IsDualNumberDQ lam := by
    rw [isDualNumberDQ_iff]
    refine ⟨dualInv (star x ⬝ᵥ x).re * (star x ⬝ᵥ (A *ᵥ x)).re, ?_⟩
    conv_lhs =>
      rw [hp.2.2.2.1, dq_star_dotProduct_self_eq_coe_re x, dqInv_coe,
        dq_hermitian_quadForm_eq_coe_re hA x, ← coe_mul_dq]
  have hlam_eq : lam = (lam.re : ℍ[ℝ[ε]]) := isDualNumberDQ_eq_coe_re hdn
  have heig : IsDualQuatEigenpair A x lam.re := by
    rw [isDualQuatEigenpair_def, ← hlam_eq]
    exact h
  have hst_pair : Matrix.IsRightEigenpair (Matrix.quatDualFst A) (vecSt x)
      ((lam.re.fst : ℝ) : ℍ[ℝ]) := by
    have h1 := (thm_3_1_mp h).1
    rwa [hlam_eq, dqSt_coe] at h1
  have hA_st : (Matrix.quatDualFst A).IsHermitian := ((isHermitian_dualQuat_iff A).mp hA).1
  have hst_mul : Matrix.quatDualFst A *ᵥ vecSt x =
      fun i ↦ vecSt x i * ((lam.re.fst : ℝ) : ℍ[ℝ]) :=
    ((Matrix.isRightEigenpair_iff _ _ _).mp hst_pair).2
  have hquad : star x ⬝ᵥ (A *ᵥ x) = (star x ⬝ᵥ x) * lam := by
    rw [mulVec_eq_of_rightEigenpair h, dotProduct_mul_right]
  have hinf := congrArg dqInf hquad
  rw [dqInf_star_dotProduct, vecInf_mulVec, vecSt_mulVec, dqInf_mul, dqSt_star_dotProduct,
    dqInf_star_dotProduct, hlam_eq, dqSt_coe, dqInf_coe] at hinf
  have hterm1 : star (vecSt x) ⬝ᵥ (Matrix.quatDualFst A *ᵥ vecInf x) =
      (star (vecSt x) ⬝ᵥ vecInf x) * ((lam.re.fst : ℝ) : ℍ[ℝ]) := by
    calc
      star (vecSt x) ⬝ᵥ (Matrix.quatDualFst A *ᵥ vecInf x)
          = star ((Matrix.quatDualFst A)ᴴ *ᵥ vecSt x) ⬝ᵥ vecInf x :=
        star_dotProduct_mulVec _ _ _
      _ = star (Matrix.quatDualFst A *ᵥ vecSt x) ⬝ᵥ vecInf x := by rw [hA_st.eq]
      _ = star (fun i ↦ vecSt x i * ((lam.re.fst : ℝ) : ℍ[ℝ])) ⬝ᵥ vecInf x := by rw [hst_mul]
      _ = star ((lam.re.fst : ℝ) : ℍ[ℝ]) * (star (vecSt x) ⬝ᵥ vecInf x) :=
        star_mul_right_dotProduct _ _ _
      _ = ((lam.re.fst : ℝ) : ℍ[ℝ]) * (star (vecSt x) ⬝ᵥ vecInf x) := by simp
      _ = (star (vecSt x) ⬝ᵥ vecInf x) * ((lam.re.fst : ℝ) : ℍ[ℝ]) :=
        coe_real_quat_commute _ _
  have hterm2 : star (vecInf x) ⬝ᵥ (Matrix.quatDualFst A *ᵥ vecSt x) =
      (star (vecInf x) ⬝ᵥ vecSt x) * ((lam.re.fst : ℝ) : ℍ[ℝ]) := by
    rw [hst_mul, dotProduct_mul_right]
  rw [dotProduct_add, hterm1, hterm2, add_mul] at hinf
  have hcancel : star (vecSt x) ⬝ᵥ (Matrix.quatDualSnd A *ᵥ vecSt x) =
      (star (vecSt x) ⬝ᵥ vecSt x) * ((lam.re.snd : ℝ) : ℍ[ℝ]) := by
    have hrearr :
        (star (vecSt x) ⬝ᵥ vecInf x * ((lam.re.fst : ℝ) : ℍ[ℝ]) +
          star (vecInf x) ⬝ᵥ vecSt x * ((lam.re.fst : ℝ) : ℍ[ℝ])) +
          star (vecSt x) ⬝ᵥ (Matrix.quatDualSnd A *ᵥ vecSt x) =
        (star (vecSt x) ⬝ᵥ vecInf x * ((lam.re.fst : ℝ) : ℍ[ℝ]) +
          star (vecInf x) ⬝ᵥ vecSt x * ((lam.re.fst : ℝ) : ℍ[ℝ])) +
          (star (vecSt x) ⬝ᵥ vecSt x) * ((lam.re.snd : ℝ) : ℍ[ℝ]) := by
      calc
        _ = star (vecSt x) ⬝ᵥ vecInf x * ((lam.re.fst : ℝ) : ℍ[ℝ]) +
              star (vecSt x) ⬝ᵥ (Matrix.quatDualSnd A *ᵥ vecSt x) +
              star (vecInf x) ⬝ᵥ vecSt x * ((lam.re.fst : ℝ) : ℍ[ℝ]) := by abel
        _ = (star (vecSt x) ⬝ᵥ vecSt x) * ((lam.re.snd : ℝ) : ℍ[ℝ]) +
              (star (vecSt x) ⬝ᵥ vecInf x * ((lam.re.fst : ℝ) : ℍ[ℝ]) +
                star (vecInf x) ⬝ᵥ vecSt x * ((lam.re.fst : ℝ) : ℍ[ℝ])) := hinf
        _ = _ := by abel
    exact add_left_cancel hrearr
  have hnorm_ne : star (vecSt x) ⬝ᵥ vecSt x ≠ 0 :=
    mt (quat_star_dotProduct_self_eq_zero_iff (vecSt x)).mp (vecSt_ne_zero_of_rightEigenpair h)
  have hformula : ((lam.re.snd : ℝ) : ℍ[ℝ]) =
      (star (vecSt x) ⬝ᵥ vecSt x)⁻¹ *
        (star (vecSt x) ⬝ᵥ (Matrix.quatDualSnd A *ᵥ vecSt x)) := by
    rw [hcancel, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]
  exact ⟨hdn, heig, hst_pair, hformula⟩

private theorem eq_diag_of_isDualQuatRightEigenpair_diagonal {n : Type*} [Fintype n]
    [DecidableEq n] {d : n → ℝ[ε]} {y : n → ℍ[ℝ[ε]]} {μ : ℍ[ℝ[ε]]}
    (hy : Matrix.IsDualQuatRightEigenpair (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]]))) y μ) :
    ∃ k : n, vecSt y k ≠ 0 ∧ μ = (d k : ℍ[ℝ[ε]]) := by
  obtain ⟨k, hk⟩ := (isAppreciableVec_iff y).mp (isAppreciableVec_of_rightEigenpair hy)
  have hmul := congr_fun (mulVec_eq_of_rightEigenpair hy) k
  rw [Matrix.mulVec_diagonal] at hmul
  have hcomm : (d k : ℍ[ℝ[ε]]) * y k = y k * (d k : ℍ[ℝ[ε]]) := coe_dualNumber_commute (d k) (y k)
  rw [hcomm] at hmul
  have hμ : μ = (d k : ℍ[ℝ[ε]]) := by
    have hinv := congrArg (dqInv (y k) * ·) hmul
    simp only [← mul_assoc, dqInv_mul_cancel hk, one_mul] at hinv
    exact hinv.symm
  exact ⟨k, by rw [vecSt_apply]; exact (isAppreciableDQ_iff (y k)).mp hk, hμ⟩

/-- Compiled Theorem 3.3 (``), part 2: an `n × n` Hermitian dual quaternion matrix has
finitely many right eigenvalues, at most `n` in number, and every right eigenvalue is a dual
number. -/
theorem thm_3_2_at_most_n_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    (hA : A.IsHermitian) :
    {μ : ℍ[ℝ[ε]] | ∃ x, Matrix.IsDualQuatRightEigenpair A x μ}.Finite ∧
    Set.ncard {μ : ℍ[ℝ[ε]] | ∃ x, Matrix.IsDualQuatRightEigenpair A x μ} ≤ n ∧
    ∀ μ, (∃ x, Matrix.IsDualQuatRightEigenpair A x μ) → IsDualNumberDQ μ := by
  obtain ⟨V, d, _, hdiag⟩ := hA.exists_unitary_conjTranspose_mul_mul_eq_diagonal_dualQuat
  let S : Set ℍ[ℝ[ε]] := {μ | ∃ x, Matrix.IsDualQuatRightEigenpair A x μ}
  have hV_unit : V.1ᴴ * V.1 = 1 ∧ V.1 * V.1ᴴ = 1 := by
    have h := Unitary.mem_iff.mp V.2
    simp only [Matrix.star_eq_conjTranspose] at h
    exact h
  have hconj : V.1 * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) * V.1ᴴ = A := by
    rw [← hdiag]
    calc
      V.1 * (V.1ᴴ * A * V.1) * V.1ᴴ = (V.1 * V.1ᴴ) * A * (V.1 * V.1ᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = A := by rw [hV_unit.2, Matrix.one_mul, Matrix.mul_one]
  have hsub : S ⊆ Set.range (fun i : Fin n ↦ (d i : ℍ[ℝ[ε]])) := by
    rintro μ ⟨x, hx⟩
    have hy : Matrix.IsDualQuatRightEigenpair
        (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]]))) (V.1ᴴ *ᵥ x) μ :=
      hx.of_conj_unitary V.2 hconj
    obtain ⟨k, _, rfl⟩ := eq_diag_of_isDualQuatRightEigenpair_diagonal hy
    exact ⟨k, rfl⟩
  have hfin : S.Finite := (Set.finite_range _).subset hsub
  have hcard : S.ncard ≤ n := by
    calc
      S.ncard ≤ (Set.range (fun i : Fin n ↦ (d i : ℍ[ℝ[ε]]))).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range _)
      _ = ((fun i : Fin n ↦ (d i : ℍ[ℝ[ε]])) '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_image_le (Set.toFinite Set.univ)
      _ = Nat.card (Fin n) := Set.ncard_univ (Fin n)
      _ = n := Nat.card_fin n
  refine ⟨hfin, hcard, ?_⟩
  rintro μ ⟨x, hx⟩
  exact (thm_3_2_isDualNumber_and_formula hA hx).1

private theorem fst_re_quadForm_vecMk_zero {n : Type*} [Fintype n]
    (A : Matrix n n ℍ[ℝ[ε]]) (y : n → ℍ[ℝ]) :
    ((star (vecMk y 0) ⬝ᵥ (A *ᵥ vecMk y 0)).re).fst =
      (star y ⬝ᵥ (Matrix.quatDualFst A *ᵥ y)).re := by
  have h1 : dqSt (star (vecMk y 0) ⬝ᵥ (A *ᵥ vecMk y 0)) =
      star y ⬝ᵥ (Matrix.quatDualFst A *ᵥ y) := by
    rw [dqSt_star_dotProduct, vecSt_mulVec, vecSt_vecMk]
  have h2 := congrArg QuaternionAlgebra.re h1
  simpa [dqSt_def] using h2

/-- Compiled Theorem 3.3 (``), part 3: every right eigenvalue of a positive
semidefinite Hermitian dual quaternion matrix `A` is a nonnegative dual number, and
`Matrix.quatDualFst A` is quaternion positive semidefinite. -/
theorem thm_3_2_posSemidef {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    (hA : IsDualQuatPosSemidef A) :
    (∀ x lam, Matrix.IsDualQuatRightEigenpair A x lam →
      IsDualNumberDQ lam ∧ DualNumber.leLex 0 lam.re) ∧
    IsQuatPosSemidef (Matrix.quatDualFst A) := by
  rw [isDualQuatPosSemidef_def] at hA
  refine ⟨fun x lam h ↦ ?_, ?_⟩
  · have hdn : IsDualNumberDQ lam := (thm_3_2_isDualNumber_and_formula hA.1 h).1
    have hlam_eq : lam = (lam.re : ℍ[ℝ[ε]]) := isDualNumberDQ_eq_coe_re hdn
    have hquad : star x ⬝ᵥ (A *ᵥ x) = (star x ⬝ᵥ x) * lam := by
      rw [mulVec_eq_of_rightEigenpair h, dotProduct_mul_right]
    have hre : (star x ⬝ᵥ (A *ᵥ x)).re = (star x ⬝ᵥ x).re * lam.re := by
      rw [hquad, dq_star_dotProduct_self_eq_coe_re x, hlam_eq]
      simp
    have hnn : DualNumber.leLex 0 ((star x ⬝ᵥ x).re * lam.re) := by
      rw [← hre]
      exact hA.2 x
    have hpos : 0 < ((star x ⬝ᵥ x).re).fst :=
      dq_star_dotProduct_self_fst_pos (isAppreciableVec_of_rightEigenpair h)
    exact ⟨hdn, nonneg_leLex_of_mul_nonneg_of_fst_pos hpos hnn⟩
  · rw [isQuatPosSemidef_def]
    refine ⟨((isHermitian_dualQuat_iff A).mp hA.1).1, fun y ↦ ?_⟩
    have hnn := hA.2 (vecMk y 0)
    rw [DualNumber.zero_leLex_iff, fst_re_quadForm_vecMk_zero] at hnn
    rcases hnn with hpos | ⟨h0, _⟩
    · exact hpos.le
    · exact h0.symm.le

/-- Compiled Theorem 3.3 (``), part 4: every right eigenvalue of a positive definite
Hermitian dual quaternion matrix `A` is an appreciable positive dual number, and
`Matrix.quatDualFst A` is quaternion positive definite. -/
theorem thm_3_2_posDef {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    (hA : IsDualQuatPosDef A) :
    (∀ x lam, Matrix.IsDualQuatRightEigenpair A x lam →
      IsDualNumberDQ lam ∧ IsAppreciableDual lam.re ∧ DualNumber.ltLex 0 lam.re) ∧
    IsQuatPosDef (Matrix.quatDualFst A) := by
  rw [isDualQuatPosDef_iff] at hA
  refine ⟨fun x lam h ↦ ?_, ?_⟩
  · have hdn : IsDualNumberDQ lam := (thm_3_2_isDualNumber_and_formula hA.1 h).1
    have hlam_eq : lam = (lam.re : ℍ[ℝ[ε]]) := isDualNumberDQ_eq_coe_re hdn
    have hquad : star x ⬝ᵥ (A *ᵥ x) = (star x ⬝ᵥ x) * lam := by
      rw [mulVec_eq_of_rightEigenpair h, dotProduct_mul_right]
    have hre : (star x ⬝ᵥ (A *ᵥ x)).re = (star x ⬝ᵥ x).re * lam.re := by
      rw [hquad, dq_star_dotProduct_self_eq_coe_re x, hlam_eq]
      simp
    have hx_app : IsAppreciableVec x := isAppreciableVec_of_rightEigenpair h
    have hquad_pos : 0 < ((star x ⬝ᵥ (A *ᵥ x)).re).fst := hA.2 x hx_app
    rw [hre, fst_mul] at hquad_pos
    have hx_pos : 0 < ((star x ⬝ᵥ x).re).fst := dq_star_dotProduct_self_fst_pos hx_app
    have hlam_pos : 0 < lam.re.fst := by nlinarith
    exact ⟨hdn, (isAppreciable_and_zero_ltLex_iff lam.re).mpr hlam_pos⟩
  · rw [isQuatPosDef_def]
    refine ⟨((isHermitian_dualQuat_iff A).mp hA.1).1, fun y hy ↦ ?_⟩
    have hx_app : IsAppreciableVec (vecMk y 0) := by
      rw [isAppreciableVec_def, vecSt_vecMk]
      exact hy
    have hpos := hA.2 (vecMk y 0) hx_app
    rwa [fst_re_quadForm_vecMk_zero] at hpos

/-! ### Theorem 3.4 (``) -/

/-- Compiled Theorem 3.4 (``), simple-eigenvalue part: if `lamSt` is a simple real
right eigenvalue of `Matrix.quatDualFst A` (meaning its right eigenspace is one-dimensional over
`ℍ[ℝ]`), then `(lamSt, lamInf)` is a dual-number eigenvalue of the Hermitian dual quaternion matrix
`A` with eigenvector `xSt + xInf ε` for some `xInf`. -/
theorem thm_3_3_simple {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    {lamSt : ℝ} {xSt : Fin n → ℍ[ℝ]}
    (hxSt : Matrix.IsRightEigenpair (Matrix.quatDualFst A) xSt (lamSt : ℍ[ℝ]))
    (hsimple : ∀ y : Fin n → ℍ[ℝ],
      Matrix.quatDualFst A *ᵥ y = (fun i ↦ y i * (lamSt : ℍ[ℝ])) →
        ∃ c : ℍ[ℝ], y = fun i ↦ xSt i * c) :
    let lamInf : ℝ :=
      ((star xSt ⬝ᵥ xSt)⁻¹ * (star xSt ⬝ᵥ (Matrix.quatDualSnd A *ᵥ xSt))).re
    let lam : ℝ[ε] := (lamSt, lamInf)
    ∃ xInf : Fin n → ℍ[ℝ], IsDualQuatEigenpair A (vecMk xSt xInf) lam := by
  intro lamInf lam
  set A_st : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.quatDualFst A
  set A_I : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.quatDualSnd A
  have hA_st : A_st.IsHermitian := ((isHermitian_dualQuat_iff A).mp hA).1
  have hA_I : A_I.IsHermitian := ((isHermitian_dualQuat_iff A).mp hA).2
  have hxSt_ne : xSt ≠ 0 := ((Matrix.isRightEigenpair_iff _ _ _).mp hxSt).1
  have hnorm_ne : star xSt ⬝ᵥ xSt ≠ 0 :=
    mt (quat_star_dotProduct_self_eq_zero_iff xSt).mp hxSt_ne
  have hlamInf_coe : (lamInf : ℍ[ℝ]) = (star xSt ⬝ᵥ xSt)⁻¹ * (star xSt ⬝ᵥ (A_I *ᵥ xSt)) := by
    have hq1 : star xSt ⬝ᵥ xSt = ((star xSt ⬝ᵥ xSt).re : ℍ[ℝ]) := by
      rw [quat_star_dotProduct_self]; simp
    have hq2 : star xSt ⬝ᵥ (A_I *ᵥ xSt) = ((star xSt ⬝ᵥ (A_I *ᵥ xSt)).re : ℍ[ℝ]) :=
      quat_hermitian_quadForm_eq_coe_re hA_I xSt
    have hprod : (star xSt ⬝ᵥ xSt)⁻¹ * (star xSt ⬝ᵥ (A_I *ᵥ xSt)) =
        (((star xSt ⬝ᵥ xSt).re⁻¹ * (star xSt ⬝ᵥ (A_I *ᵥ xSt)).re : ℝ) : ℍ[ℝ]) := by
      conv_lhs => rw [hq1, hq2, ← coe_real_inv_quat]
      ext <;> simp
    have hlam_eq : lamInf = ((star xSt ⬝ᵥ xSt)⁻¹ * (star xSt ⬝ᵥ (A_I *ᵥ xSt))).re := rfl
    calc
      (lamInf : ℍ[ℝ])
          = (((star xSt ⬝ᵥ xSt).re⁻¹ * (star xSt ⬝ᵥ (A_I *ᵥ xSt)).re : ℝ) : ℍ[ℝ]) := by
        congr 1
        rw [hlam_eq, hprod]
        rfl
      _ = (star xSt ⬝ᵥ xSt)⁻¹ * (star xSt ⬝ᵥ (A_I *ᵥ xSt)) := hprod.symm
  set b : Fin n → ℍ[ℝ] := A_I *ᵥ xSt - fun i ↦ xSt i * (lamInf : ℍ[ℝ])
  have hxb : star xSt ⬝ᵥ b = 0 := by
    simp only [b, dotProduct_sub, dotProduct_mul_right, hlamInf_coe, ← mul_assoc,
      mul_inv_cancel₀ hnorm_ne, one_mul, sub_self]
  obtain ⟨U, d, _, hdiag⟩ := hA_st.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal_monotone
  have hU_unit : U.1ᴴ * U.1 = 1 ∧ U.1 * U.1ᴴ = 1 := by
    have h := Unitary.mem_iff.mp U.2
    simp only [Matrix.star_eq_conjTranspose] at h
    exact h
  have hAU : A_st * U.1 = U.1 * Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) := by
    calc
      A_st * U.1 = (U.1 * U.1ᴴ) * A_st * U.1 := by rw [hU_unit.2, Matrix.one_mul]
      _ = U.1 * (U.1ᴴ * A_st * U.1) := by simp only [Matrix.mul_assoc]
      _ = U.1 * Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) := by rw [hdiag]
  set w : Fin n → ℍ[ℝ] := U.1ᴴ *ᵥ b
  have hw_zero : ∀ j : Fin n, d j = lamSt → w j = 0 := by
    intro j hdj
    let u : Fin n → ℍ[ℝ] := fun k ↦ U.1 k j
    have hu_eig : A_st *ᵥ u = fun k ↦ u k * (lamSt : ℍ[ℝ]) := by
      funext k
      have hkj := congr_fun (congr_fun hAU k) j
      rw [Matrix.mul_diagonal] at hkj
      simpa [u, Matrix.mul_apply, Matrix.mulVec, dotProduct, hdj] using hkj
    obtain ⟨c, hc⟩ := hsimple u hu_eig
    have hwj : w j = star u ⬝ᵥ b := by
      simp only [w, u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply]
    rw [hwj, hc, star_mul_right_dotProduct, hxb, mul_zero]
  let z : Fin n → ℍ[ℝ] := fun j ↦ (((lamSt - d j)⁻¹ : ℝ) : ℍ[ℝ]) * w j
  let xInf : Fin n → ℍ[ℝ] := U.1 *ᵥ z
  have hdz : (fun j ↦ z j * (lamSt : ℍ[ℝ])) - Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) *ᵥ z = w := by
    funext j
    simp only [Pi.sub_apply, Matrix.mulVec_diagonal]
    by_cases hdj : d j = lamSt
    · rw [hw_zero j hdj]
      simp [z, hdj]
    · have hne : lamSt - d j ≠ 0 := sub_ne_zero.mpr (Ne.symm hdj)
      calc
        z j * (lamSt : ℍ[ℝ]) - (d j : ℍ[ℝ]) * z j
            = (lamSt : ℍ[ℝ]) * z j - (d j : ℍ[ℝ]) * z j := by
          rw [← coe_real_quat_commute lamSt (z j)]
        _ = ((lamSt - d j : ℝ) : ℍ[ℝ]) * z j := by simp [sub_mul]
        _ = (((lamSt - d j) * (lamSt - d j)⁻¹ : ℝ) : ℍ[ℝ]) * w j := by
          simp only [z, ← mul_assoc]
          congr 1
          ext <;> simp
        _ = w j := by rw [mul_inv_cancel₀ hne]; simp
  have hlin : (fun i ↦ xInf i * (lamSt : ℍ[ℝ])) - A_st *ᵥ xInf = b := by
    have h1 : A_st *ᵥ xInf = U.1 *ᵥ (Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) *ᵥ z) := by
      simp only [xInf, Matrix.mulVec_mulVec, hAU]
    have h2 : (fun i ↦ xInf i * (lamSt : ℍ[ℝ])) = U.1 *ᵥ (fun j ↦ z j * (lamSt : ℍ[ℝ])) :=
      (mulVec_mul_right U.1 z (lamSt : ℍ[ℝ])).symm
    rw [h1, h2, ← Matrix.mulVec_sub, hdz]
    simp only [w, Matrix.mulVec_mulVec, hU_unit.2, Matrix.one_mulVec]
  refine ⟨xInf, ?_⟩
  have hlam_st : dqSt (lam : ℍ[ℝ[ε]]) = (lamSt : ℍ[ℝ]) := by rw [dqSt_coe]; rfl
  have hlam_inf : dqInf (lam : ℍ[ℝ[ε]]) = (lamInf : ℍ[ℝ]) := by rw [dqInf_coe]; rfl
  rw [isDualQuatEigenpair_def]
  have hst' : Matrix.IsRightEigenpair A_st (vecSt (vecMk xSt xInf))
      (dqSt (lam : ℍ[ℝ[ε]])) := by
    rwa [vecSt_vecMk, hlam_st]
  rw [thm_3_1_iff hst', vecSt_vecMk, vecInf_vecMk, hlam_st, hlam_inf]
  funext i
  have hi := congr_fun hlin i
  simp only [b, Pi.sub_apply, Pi.add_apply] at hi ⊢
  calc
    xSt i * (lamInf : ℍ[ℝ])
        = (A_I *ᵥ xSt) i - ((A_I *ᵥ xSt) i - xSt i * (lamInf : ℍ[ℝ])) := by abel
    _ = (A_I *ᵥ xSt) i - (xInf i * (lamSt : ℍ[ℝ]) - (A_st *ᵥ xInf) i) := by rw [← hi]
    _ = (A_I *ᵥ xSt) i + (A_st *ᵥ xInf) i - xInf i * (lamSt : ℍ[ℝ]) := by abel

/-- Compiled Theorem 3.4 (``), full-spectrum part: if `Matrix.quatDualFst A` has `n`
distinct real eigenvalues `lamSt i` with unit right eigenvectors `xSt i`, then the Hermitian dual
quaternion matrix `A` has exactly `n` distinct dual-number eigenvalues `lam i` with explicit
eigenvectors `xSt i + xInf i ε`. -/
theorem thm_3_3_all_simple {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    {lamSt : Fin n → ℝ} (hlamSt : Function.Injective lamSt)
    {xSt : Fin n → Fin n → ℍ[ℝ]}
    (hunit : ∀ i, star (xSt i) ⬝ᵥ xSt i = 1)
    (heig : ∀ i, Matrix.quatDualFst A *ᵥ xSt i = fun k ↦ xSt i k * (lamSt i : ℍ[ℝ])) :
    let lamInf : Fin n → ℝ :=
      fun i ↦ (star (xSt i) ⬝ᵥ (Matrix.quatDualSnd A *ᵥ xSt i)).re
    let lam : Fin n → ℝ[ε] := fun i ↦ (lamSt i, lamInf i)
    let xInf : Fin n → Fin n → ℍ[ℝ] := fun i ↦
      ∑ j ∈ Finset.univ.erase i, (lamSt i - lamSt j)⁻¹ •
        (fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ
          (Matrix.quatDualSnd A *ᵥ xSt i - (lamInf i : ℍ[ℝ]) • xSt i)))
    (∀ i, IsDualQuatEigenpair A (vecMk (xSt i) (xInf i)) (lam i)) ∧
    Function.Injective lam ∧
    {μ : ℍ[ℝ[ε]] | ∃ x, Matrix.IsDualQuatRightEigenpair A x μ} =
      Set.range (fun i : Fin n ↦ (lam i : ℍ[ℝ[ε]])) := by
  intro lamInf lam xInf
  have hA_st : (Matrix.quatDualFst A).IsHermitian := ((isHermitian_dualQuat_iff A).mp hA).1
  have hA_I : (Matrix.quatDualSnd A).IsHermitian := ((isHermitian_dualQuat_iff A).mp hA).2
  have horth : ∀ i j : Fin n, i ≠ j → star (xSt i) ⬝ᵥ xSt j = 0 := by
    intro i j hij
    have h1 : ((lamSt i : ℍ[ℝ]) - (lamSt j : ℍ[ℝ])) * (star (xSt i) ⬝ᵥ xSt j) = 0 := by
      have hcomm_eq : (lamSt i : ℍ[ℝ]) * (star (xSt i) ⬝ᵥ xSt j) =
          (lamSt j : ℍ[ℝ]) * (star (xSt i) ⬝ᵥ xSt j) := by
        calc
          (lamSt i : ℍ[ℝ]) * (star (xSt i) ⬝ᵥ xSt j)
              = star (lamSt i : ℍ[ℝ]) * (star (xSt i) ⬝ᵥ xSt j) := by simp
          _ = star (fun k ↦ xSt i k * (lamSt i : ℍ[ℝ])) ⬝ᵥ xSt j :=
            (star_mul_right_dotProduct (xSt i) (xSt j) (lamSt i : ℍ[ℝ])).symm
          _ = star (Matrix.quatDualFst A *ᵥ xSt i) ⬝ᵥ xSt j := by rw [heig i]
          _ = star ((Matrix.quatDualFst A)ᴴ *ᵥ xSt i) ⬝ᵥ xSt j := by rw [hA_st.eq]
          _ = star (xSt i) ⬝ᵥ (Matrix.quatDualFst A *ᵥ xSt j) :=
            (star_dotProduct_mulVec (Matrix.quatDualFst A) _ _).symm
          _ = star (xSt i) ⬝ᵥ (fun k ↦ xSt j k * (lamSt j : ℍ[ℝ])) := by rw [heig j]
          _ = (star (xSt i) ⬝ᵥ xSt j) * (lamSt j : ℍ[ℝ]) := dotProduct_mul_right _ _ _
          _ = (lamSt j : ℍ[ℝ]) * (star (xSt i) ⬝ᵥ xSt j) := (coe_real_quat_commute _ _).symm
      rw [sub_mul, hcomm_eq, sub_self]
    have hne : ((lamSt i : ℍ[ℝ]) - (lamSt j : ℍ[ℝ])) ≠ 0 := by
      intro h0
      have hre := congrArg QuaternionAlgebra.re h0
      simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_zero] at hre
      exact hij (hlamSt (sub_eq_zero.mp hre))
    exact (mul_eq_zero.mp h1).resolve_left hne
  let U : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun k j ↦ xSt j k
  have hU_left : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro i j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    change star (xSt i) ⬝ᵥ xSt j = if i = j then 1 else 0
    split_ifs with h
    · subst h; exact hunit i
    · exact horth i j h
  have hU_right : U * Uᴴ = 1 := (Matrix.mul_eq_one_iff_eq_one_mul Uᴴ U).mp hU_left
  have hrecon : ∀ b : Fin n → ℍ[ℝ],
      (∑ j : Fin n, fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b)) = b := by
    intro b
    have h1 : U *ᵥ (Uᴴ *ᵥ b) = b := by rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
    funext k
    have hk := congr_fun h1 k
    simpa [U, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.sum_apply] using hk
  have hall_eig : ∀ i : Fin n, IsDualQuatEigenpair A (vecMk (xSt i) (xInf i)) (lam i) := by
    intro i
    have hx_ne : xSt i ≠ 0 := by
      intro h0
      have hu := hunit i
      rw [h0] at hu
      simp at hu
    have hst_pair : Matrix.IsRightEigenpair (Matrix.quatDualFst A) (vecSt (vecMk (xSt i) (xInf i)))
        (dqSt ((lam i : ℝ[ε]) : ℍ[ℝ[ε]])) := by
      rw [vecSt_vecMk, dqSt_coe, Matrix.isRightEigenpair_iff]
      exact ⟨hx_ne, heig i⟩
    rw [isDualQuatEigenpair_def, thm_3_1_iff hst_pair]
    simp only [vecSt_vecMk, vecInf_vecMk, dqSt_coe, dqInf_coe]
    let b : Fin n → ℍ[ℝ] := Matrix.quatDualSnd A *ᵥ xSt i - (lamInf i : ℍ[ℝ]) • xSt i
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (fun k ↦ ((lamSt i - lamSt j)⁻¹ • (fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b))) k *
            (lamSt i : ℍ[ℝ])) -
          Matrix.quatDualFst A *ᵥ
            ((lamSt i - lamSt j)⁻¹ • (fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b))) =
        fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b) := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hne : lamSt i - lamSt j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hji (hlamSt h).symm)
      set v : Fin n → ℍ[ℝ] := fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b)
      have hAv : Matrix.quatDualFst A *ᵥ v = fun k ↦ (lamSt j : ℍ[ℝ]) * v k := by
        funext k
        calc
          (Matrix.quatDualFst A *ᵥ v) k =
              (Matrix.quatDualFst A *ᵥ xSt j) k * (star (xSt j) ⬝ᵥ b) :=
            congr_fun (mulVec_mul_right (Matrix.quatDualFst A) (xSt j) _) k
          _ = (xSt j k * (lamSt j : ℍ[ℝ])) * (star (xSt j) ⬝ᵥ b) := by rw [heig j]
          _ = (lamSt j : ℍ[ℝ]) * (xSt j k * (star (xSt j) ⬝ᵥ b)) := by
            rw [← coe_real_quat_commute, mul_assoc]
      have hsmul_mul : Matrix.quatDualFst A *ᵥ ((lamSt i - lamSt j)⁻¹ • v) =
          (lamSt i - lamSt j)⁻¹ • (Matrix.quatDualFst A *ᵥ v) :=
        Matrix.mulVec_smul (Matrix.quatDualFst A) (lamSt i - lamSt j)⁻¹ v
      funext k
      simp only [Pi.sub_apply, hsmul_mul, hAv, Pi.smul_apply, real_smul_quat]
      calc
        (((lamSt i - lamSt j)⁻¹ : ℝ) : ℍ[ℝ]) * v k * (lamSt i : ℍ[ℝ]) -
            (((lamSt i - lamSt j)⁻¹ : ℝ) : ℍ[ℝ]) * ((lamSt j : ℍ[ℝ]) * v k)
            = (((lamSt i - lamSt j)⁻¹ : ℝ) : ℍ[ℝ]) * ((lamSt i : ℍ[ℝ]) * v k) -
              (((lamSt i - lamSt j)⁻¹ : ℝ) : ℍ[ℝ]) * ((lamSt j : ℍ[ℝ]) * v k) := by
          rw [mul_assoc, coe_real_quat_commute (lamSt i) (v k)]
        _ = ((((lamSt i - lamSt j)⁻¹ * (lamSt i - lamSt j) : ℝ) : ℍ[ℝ])) * v k := by
          simp only [← mul_sub, ← sub_mul, ← mul_assoc]
          congr 1
          ext <;> simp
        _ = v k := by rw [inv_mul_cancel₀ hne]; simp
    have hsum_lin :
        (fun k ↦ xInf i k * (lamSt i : ℍ[ℝ])) - Matrix.quatDualFst A *ᵥ xInf i =
          ∑ j ∈ Finset.univ.erase i, fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b) := by
      have h1 : (fun k ↦ xInf i k * (lamSt i : ℍ[ℝ])) =
          ∑ j ∈ Finset.univ.erase i, fun k ↦
            ((lamSt i - lamSt j)⁻¹ • (fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b))) k *
              (lamSt i : ℍ[ℝ]) := by
        funext k
        simp only [xInf, b, Finset.sum_apply, Finset.sum_mul]
      have h2 : Matrix.quatDualFst A *ᵥ xInf i =
          ∑ j ∈ Finset.univ.erase i,
            Matrix.quatDualFst A *ᵥ
              ((lamSt i - lamSt j)⁻¹ • (fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b))) := by
        funext k
        simp only [xInf, b, Matrix.mulVec_sum, Finset.sum_apply]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hterm
    have hbi : star (xSt i) ⬝ᵥ b = 0 := by
      have hsmul_b : (lamInf i : ℍ[ℝ]) • xSt i = fun k ↦ xSt i k * (lamInf i : ℍ[ℝ]) := by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul]
        exact coe_real_quat_commute _ _
      have hb_eq : b = Matrix.quatDualSnd A *ᵥ xSt i - fun k ↦ xSt i k * (lamInf i : ℍ[ℝ]) := by
        simp only [b, hsmul_b]
      rw [hb_eq, dotProduct_sub, dotProduct_mul_right, hunit i, one_mul,
        quat_hermitian_quadForm_eq_coe_re hA_I (xSt i)]
      simp [lamInf]
    have hsum_eq_b :
        (∑ j ∈ Finset.univ.erase i, fun k ↦ xSt j k * (star (xSt j) ⬝ᵥ b)) = b := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hrecon b]
      funext k
      simp [hbi]
    have hlin : (fun k ↦ xInf i k * (lamSt i : ℍ[ℝ])) - Matrix.quatDualFst A *ᵥ xInf i = b :=
      hsum_lin.trans hsum_eq_b
    funext k
    have hk := congr_fun hlin k
    simp only [b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    rw [coe_real_quat_commute (lamInf i) (xSt i k)] at hk
    calc
      xSt i k * (lamInf i : ℍ[ℝ])
          = (Matrix.quatDualSnd A *ᵥ xSt i) k -
              ((Matrix.quatDualSnd A *ᵥ xSt i) k - xSt i k * (lamInf i : ℍ[ℝ])) := by abel
      _ = (Matrix.quatDualSnd A *ᵥ xSt i) k -
            (xInf i k * (lamSt i : ℍ[ℝ]) - (Matrix.quatDualFst A *ᵥ xInf i) k) := by rw [← hk]
      _ = (Matrix.quatDualSnd A *ᵥ xSt i) k + (Matrix.quatDualFst A *ᵥ xInf i) k -
            xInf i k * (lamSt i : ℍ[ℝ]) := by abel
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    have hfst : lamSt i = lamSt j := congrArg TrivSqZeroExt.fst hij
    exact hlamSt hfst
  have hcoe_inj : Function.Injective (fun i : Fin n ↦ (lam i : ℍ[ℝ[ε]])) := by
    intro i j hij
    exact hlam_inj (QuaternionAlgebra.coe_injective hij)
  have hset_eq : {μ : ℍ[ℝ[ε]] | ∃ x, Matrix.IsDualQuatRightEigenpair A x μ} =
      Set.range (fun i : Fin n ↦ (lam i : ℍ[ℝ[ε]])) := by
    have hsub : Set.range (fun i : Fin n ↦ (lam i : ℍ[ℝ[ε]])) ⊆
        {μ : ℍ[ℝ[ε]] | ∃ x, Matrix.IsDualQuatRightEigenpair A x μ} := by
      rintro μ ⟨i, rfl⟩
      exact ⟨vecMk (xSt i) (xInf i), (isDualQuatEigenpair_def _ _ _).mp (hall_eig i)⟩
    have hbound := thm_3_2_at_most_n_eigenvalues hA
    have hcard_range : (Set.range (fun i : Fin n ↦ (lam i : ℍ[ℝ[ε]]))).ncard = n := by
      rw [Set.ncard_range_of_injective hcoe_inj, Nat.card_fin]
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hbound.1).symm
  exact ⟨hall_eig, hlam_inj, hset_eq⟩

/-! ### Proposition 3.5 (``) -/

/-- Compiled Proposition 3.5 (``): eigenvectors of a Hermitian dual quaternion matrix
associated with eigenvalues having distinct standard parts are orthogonal. -/
theorem prop_3_4 {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    {x y : n → ℍ[ℝ[ε]]} {lam μ : ℝ[ε]}
    (hx : IsDualQuatEigenpair A x lam) (hy : IsDualQuatEigenpair A y μ)
    (hne : lam.fst ≠ μ.fst) :
    IsOrthogonalVec x y := by
  rw [isDualQuatEigenpair_def] at hx hy
  rw [isOrthogonalVec_iff]
  have hmul : ((lam - μ : ℝ[ε]) : ℍ[ℝ[ε]]) * (star x ⬝ᵥ y) = 0 := by
    have heq : (lam : ℍ[ℝ[ε]]) * (star x ⬝ᵥ y) = (μ : ℍ[ℝ[ε]]) * (star x ⬝ᵥ y) := by
      calc
        (lam : ℍ[ℝ[ε]]) * (star x ⬝ᵥ y)
            = star (lam : ℍ[ℝ[ε]]) * (star x ⬝ᵥ y) := by simp
        _ = star (fun i ↦ x i * (lam : ℍ[ℝ[ε]])) ⬝ᵥ y :=
          (star_mul_right_dotProduct x y (lam : ℍ[ℝ[ε]])).symm
        _ = star (A *ᵥ x) ⬝ᵥ y := by rw [mulVec_eq_of_rightEigenpair hx]
        _ = star (Aᴴ *ᵥ x) ⬝ᵥ y := by rw [hA.eq]
        _ = star x ⬝ᵥ (A *ᵥ y) := (star_dotProduct_mulVec A x y).symm
        _ = star x ⬝ᵥ (fun i ↦ y i * (μ : ℍ[ℝ[ε]])) := by rw [mulVec_eq_of_rightEigenpair hy]
        _ = (star x ⬝ᵥ y) * (μ : ℍ[ℝ[ε]]) := dotProduct_mul_right _ _ _
        _ = (μ : ℍ[ℝ[ε]]) * (star x ⬝ᵥ y) := (coe_dualNumber_commute μ _).symm
    rw [coe_sub_dq, sub_mul, heq, sub_self]
  have happ : IsAppreciableDual (lam - μ) := by
    rw [isAppreciableDual_iff, fst_sub]
    exact sub_ne_zero.mpr hne
  have h1 := congrArg ((dualInv (lam - μ) : ℍ[ℝ[ε]]) * ·) hmul
  rw [← mul_assoc, ← coe_mul_dq, dualInv_mul_cancel happ] at h1
  simpa using h1

/-- Counterexample to the converse remark after compiled Proposition 3.5 (``): distinct
dual-number eigenvalues `lam ≠ μ` with the same standard part need not have orthogonal
eigenvectors. -/
theorem prop_3_4_same_standard_part_not_orthogonal :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]]) (x y : Fin 2 → ℍ[ℝ[ε]]) (lam μ : ℝ[ε]),
      A.IsHermitian ∧ IsDualQuatEigenpair A x lam ∧ IsDualQuatEigenpair A y μ ∧
      lam ≠ μ ∧ ¬ IsOrthogonalVec x y := by
  let lam : ℝ[ε] := inl 1 + inr 1
  let μ : ℝ[ε] := inl 1
  let εd : ℝ[ε] := inr 1
  let εq : ℍ[ℝ[ε]] := (εd : ℍ[ℝ[ε]])
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] := Matrix.diagonal ![(lam : ℍ[ℝ[ε]]), (μ : ℍ[ℝ[ε]])]
  let x : Fin 2 → ℍ[ℝ[ε]] := ![(1 : ℍ[ℝ[ε]]), εq]
  let y : Fin 2 → ℍ[ℝ[ε]] := ![(0 : ℍ[ℝ[ε]]), (1 : ℍ[ℝ[ε]])]
  refine ⟨A, x, y, lam, μ, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · rw [isDualQuatEigenpair_def, Matrix.isDualQuatRightEigenpair_iff]
    refine ⟨⟨0, by simp [x]⟩, fun i ↦ ?_⟩
    fin_cases i
    · simp [A, x, Matrix.mulVec_diagonal]
    · simp only [A, x, εq, Matrix.mulVec_diagonal]
      change (μ : ℍ[ℝ[ε]]) * (εd : ℍ[ℝ[ε]]) = (εd : ℍ[ℝ[ε]]) * (lam : ℍ[ℝ[ε]])
      rw [← coe_mul_dq, ← coe_mul_dq]
      congr 1
      apply TrivSqZeroExt.ext <;> simp [lam, μ, εd]
  · rw [isDualQuatEigenpair_def, Matrix.isDualQuatRightEigenpair_iff]
    refine ⟨⟨1, by simp [y]⟩, fun i ↦ ?_⟩
    fin_cases i <;> simp [A, y, Matrix.mulVec_diagonal]
  · intro h
    have hsnd := congrArg TrivSqZeroExt.snd h
    simp [lam, μ] at hsnd
  · rw [isOrthogonalVec_iff]
    intro h0
    have hdot : star x ⬝ᵥ y = εq := by
      simp [x, y, εq, dotProduct, Fin.sum_univ_two]
    rw [hdot] at h0
    have hsnd := congrArg (fun q : ℍ[ℝ[ε]] ↦ (dqInf q).re) h0
    simp only [εq, dqInf_coe, dqInf_zero, QuaternionAlgebra.re_zero] at hsnd
    simp [εd] at hsnd

end Papers.arxiv_2111_12211
