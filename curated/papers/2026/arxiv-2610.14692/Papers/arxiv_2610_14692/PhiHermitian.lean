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

public import Papers.arxiv_2610_14692.PhiConjugation
public import Papers.arxiv_2610_14692.SkewHermitian

/-!
# Generalized Autonne--Takagi Factorization of $\phi$-Hermitian Dual Quaternion Matrices

This module formalizes the remaining results of Section 4 of Cailing Yao and Bingzhe Hou,
*Diagonalization of skew-Hermitian dual quaternion matrices and $\phi$-Hermitian dual quaternion
matrices* (`arXiv:2610.14692`), culminating in the generalized Autonne--Takagi factorization of
$\phi$-Hermitian dual quaternion matrices for every $\phi \in \mathbb{S}^3$ (Theorem 4.15).

## Main declarations

* `Papers.arxiv_2610_14692.exists_dualQuatUnitary_hermitian_blockDiag`: unitary diagonalization of
  a Hermitian dual quaternion matrix $A^* = A$ into ordered real-dual diagonal form
  $\Sigma = \mathrm{diag}(\lambda_1 + \lambda_{11}\varepsilon, \dots,
  \lambda_r + \lambda_{rk_r}\varepsilon)$ with $\lambda_1 < \dots < \lambda_r$ and
  $\lambda_{i1} \le \dots \le \lambda_{ik_i}$ (Lemma 4.6 ).
* `Papers.arxiv_2610_14692.exists_dualQuatUnitary_phiCongruence_one_or_neg_one`: diagonalization
  of $\phi$-Hermitian dual quaternion matrices under unitary $\phi$-congruence when
  $\phi = \pm 1$ (Proposition 4.7 ).
* `Papers.arxiv_2610_14692.exists_dualQuatUnitary_phiCongruence_unitPureImag`: diagonalization of
  $\phi$-Hermitian dual quaternion matrices under unitary $\phi$-congruence with nonnegative
  primal diagonal entries $0 \le r_1 < \dots < r_r$ when $\phi \in \mathbb{S}$
  (Proposition 4.9 ).
* `Papers.arxiv_2610_14692.exists_dualQuatUnitary_phiCongruence_nonrealNonpure`: diagonalization
  of $\phi$-Hermitian dual quaternion matrices under unitary $\phi$-congruence when
  $\phi \in \mathbb{S}'$ (Proposition 4.14 ).
* `Papers.arxiv_2610_14692.exists_dualQuatUnitary_phiCongruence_diag`: generalized
  Autonne--Takagi factorization $W A W^{*\phi} = \Lambda$ for every $\phi \in \mathbb{S}^3$ and
  every $\phi$-Hermitian $A \in \mathbb{DQ}^{n \times n}$ (Theorem 4.15), together with Remark 4.16
  and non-vacuity witnesses on `Fin 2`.

## Source correspondence

* `DiagonalizationofskewHermitiandual.tex` (`arXiv:2610.14692`):
  - Lemma 4.6: `exists_dualQuatUnitary_hermitian_blockDiag`.
  - Proposition 4.7: `exists_dualQuatUnitary_phiCongruence_one_or_neg_one`.
  - Proposition 4.9: `exists_dualQuatUnitary_phiCongruence_unitPureImag`.
  - Proposition 4.14: `exists_dualQuatUnitary_phiCongruence_nonrealNonpure`.
  - Theorem 4.15 & Remark 4.16: `exists_dualQuatUnitary_phiCongruence_diag`,
    `exists_dualQuatUnitary_phiCongruence_nonneg_of_mem_unitPureImag`.

## Formalization Notes

None.
-/

public section

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

namespace Papers.arxiv_2610_14692

/-! ### 1. Hermitian dual quaternion spectral decomposition (Lemma 4.6) and $\phi = \pm 1$
(Proposition 4.7) -/

section HermitianAndSignCases

/-- **Lemma 4.6**: Suppose that $A = A_{st} + A_{\mathcal{I}}\varepsilon \in
\mathbb{DQ}^{n \times n}$ is Hermitian ($A^* = A$). Then there exist a unitary matrix
$V \in \mathbb{DQ}^{n \times n}$ and a real-dual diagonal matrix
$$\Sigma = V^* A V = \mathrm{diag}\bigl(
  \lambda_1 + \lambda_{11}\varepsilon, \dots, \lambda_1 + \lambda_{1k_1}\varepsilon,
  \lambda_2 + \lambda_{21}\varepsilon, \dots, \lambda_r + \lambda_{rk_r}\varepsilon
\bigr)$$
with $\lambda_1 < \dots < \lambda_r$, $\lambda_{i1} \le \dots \le \lambda_{ik_i}$,
$\sum_{i=1}^r k_i = n$, and every diagonal entry $\Sigma_{mm}$ is a right eigenvalue of $A$. -/
theorem exists_dualQuatUnitary_hermitian_blockDiag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])) (r : ℕ) (k : Fin r → ℕ)
      (lamVal : Fin r → ℝ) (lamSub : ∀ s : Fin r, Fin (k s) → ℝ)
      (e : (Σ s : Fin r, Fin (k s)) ≃ Fin n),
      (∀ s, 0 < k s) ∧ (∑ s, k s = n) ∧ StrictMono lamVal ∧ (∀ s, Monotone (lamSub s)) ∧
      V.1ᴴ * A * V.1 =
        (Matrix.diagonal fun m ↦
          Quaternion.dualNumberEquiv.symm
            ((lamVal (e.symm m).1 : ℍ[ℝ]), (lamSub (e.symm m).1 (e.symm m).2 : ℍ[ℝ]))) ∧
      ∀ m : Fin n,
        Matrix.IsDualQuatRightEigenpair A (fun l ↦ V.1 l m)
          (Quaternion.dualNumberEquiv.symm
            ((lamVal (e.symm m).1 : ℍ[ℝ]), (lamSub (e.symm m).1 (e.symm m).2 : ℍ[ℝ]))) := by
  obtain ⟨V, d, hd_mono, hV_diag⟩ :=
    hA.exists_unitary_conjTranspose_mul_mul_eq_diagonal_dualQuat
  have hfst_mono : Monotone (fun i : Fin n ↦ (d i).fst) := fun i j hij ↦
    ((DualNumber.leLex_iff (d i) (d j)).mp
      ((DualNumber.toLexProd_le_iff (d i) (d j)).mp (hd_mono hij))).1
  obtain ⟨r, k, lamVal, hk_pos, hk_sum, hlam_strict, e, he_ord, he_fst⟩ :=
    Fin.exists_monotone_blockPartition hfst_mono
  let lamSub : ∀ s : Fin r, Fin (k s) → ℝ := fun s i ↦ (d (e ⟨s, i⟩)).snd
  have hlamSub_mono : ∀ s : Fin r, Monotone (lamSub s) := by
    intro s i j hij
    have he_le : e ⟨s, i⟩ ≤ e ⟨s, j⟩ := (he_ord ⟨s, i⟩ ⟨s, j⟩).mpr (Or.inr ⟨rfl, hij⟩)
    have hle := (DualNumber.leLex_iff _ _).mp
      ((DualNumber.toLexProd_le_iff _ _).mp (hd_mono he_le))
    apply hle.2
    rw [he_fst ⟨s, i⟩, he_fst ⟨s, j⟩]
  have hd_eq : ∀ m : Fin n,
      (d m : ℍ[ℝ[ε]]) =
        Quaternion.dualNumberEquiv.symm
          ((lamVal (e.symm m).1 : ℍ[ℝ]), (lamSub (e.symm m).1 (e.symm m).2 : ℍ[ℝ])) := by
    intro m
    have hfst_m : (d m).fst = lamVal (e.symm m).1 := by
      have h := he_fst (e.symm m)
      simpa only [Equiv.apply_symm_apply] using h
    have hsnd_m : (d m).snd = lamSub (e.symm m).1 (e.symm m).2 := by
      dsimp only [lamSub]
      simp only [Sigma.eta, Equiv.apply_symm_apply]
    apply Quaternion.dualNumberEquiv.injective
    ext <;> simp [hfst_m, hsnd_m]
  have hV_diag' : V.1ᴴ * A * V.1 =
      Matrix.diagonal fun m ↦
        Quaternion.dualNumberEquiv.symm
          ((lamVal (e.symm m).1 : ℍ[ℝ]), (lamSub (e.symm m).1 (e.symm m).2 : ℍ[ℝ])) := by
    rw [hV_diag]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hd_eq]
    · simp [hij]
  refine ⟨V, r, k, lamVal, lamSub, e, hk_pos, hk_sum, hlam_strict, hlamSub_mono, hV_diag', ?_⟩
  intro m
  exact Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal
    V.2 hV_diag' m

/-- When $\phi = \pm 1$, $\phi$-conjugation $\overline{A}^\phi$ equals $A$. -/
theorem phiConj_eq_self_of_one_or_neg_one {m n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ = 1 ∨ φ = -1) (A : Matrix m n ℍ[ℝ[ε]]) :
    phiConj φ A = A := by
  refine Matrix.ext fun i j ↦ ?_
  rcases hφ with rfl | rfl
  · simp [phiConj_apply]
  · simp [phiConj_apply]

/-- When $\phi = \pm 1$, $\phi$-conjugate transpose $A^{*\phi}$ equals $A^*$. -/
theorem phiConjTranspose_eq_conjTranspose_of_one_or_neg_one {m n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ = 1 ∨ φ = -1) (A : Matrix m n ℍ[ℝ[ε]]) :
    phiConjTranspose φ A = Aᴴ := by
  rw [phiConjTranspose_def, phiConj_eq_self_of_one_or_neg_one hφ]

/-- **Proposition 4.7**: Assume $\phi = \pm 1$ and $A \in \mathbb{DQ}^{n \times n}$
is $\phi$-Hermitian. Then there exist a unitary matrix $V \in \mathbb{DQ}^{n \times n}$ and a
real-dual diagonal matrix
$$\Sigma = V A V^{*\phi} = \mathrm{diag}\bigl(
  \lambda_1 + \lambda_{11}\varepsilon, \dots, \lambda_1 + \lambda_{1k_1}\varepsilon,
  \lambda_2 + \lambda_{21}\varepsilon, \dots, \lambda_r + \lambda_{rk_r}\varepsilon
\bigr)$$
with $\lambda_1 < \dots < \lambda_r$, $\lambda_{i1} \le \dots \le \lambda_{ik_i}$, and
$\sum_{i=1}^r k_i = n$. -/
theorem exists_dualQuatUnitary_phiCongruence_one_or_neg_one {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ = 1 ∨ φ = -1) {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : IsPhiHermitian φ A) :
    ∃ (V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])) (r : ℕ) (k : Fin r → ℕ)
      (lamVal : Fin r → ℝ) (lamSub : ∀ s : Fin r, Fin (k s) → ℝ)
      (e : (Σ s : Fin r, Fin (k s)) ≃ Fin n),
      (∀ s, 0 < k s) ∧ (∑ s, k s = n) ∧ StrictMono lamVal ∧ (∀ s, Monotone (lamSub s)) ∧
      V.1 * A * phiConjTranspose φ V.1 =
        Matrix.diagonal fun m ↦
          Quaternion.dualNumberEquiv.symm
            ((lamVal (e.symm m).1 : ℍ[ℝ]), (lamSub (e.symm m).1 (e.symm m).2 : ℍ[ℝ])) := by
  have hAH : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    have h1 : phiConj φ A = Aᴴ := hA
    rw [phiConj_eq_self_of_one_or_neg_one hφ] at h1
    exact h1.symm
  obtain ⟨U, r, k, lamVal, lamSub, e, hk_pos, hk_sum, hlam_strict, hlamSub_mono, hU_diag, _⟩ :=
    exists_dualQuatUnitary_hermitian_blockDiag hAH
  let V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) :=
    ⟨U.1ᴴ, by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem U.2⟩
  refine ⟨V, r, k, lamVal, lamSub, e, hk_pos, hk_sum, hlam_strict, hlamSub_mono, ?_⟩
  rw [phiConjTranspose_eq_conjTranspose_of_one_or_neg_one hφ]
  change U.1ᴴ * A * U.1ᴴᴴ = _
  rw [Matrix.conjTranspose_conjTranspose]
  exact hU_diag

end HermitianAndSignCases

/-! ### 2. Pure imaginary unit $\phi \in \mathbb{S}$ (Proposition 4.9 ) -/

section UnitPureImagCase

private theorem unitQuatSphere_of_unitPureImag {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) : φ ∈ unitQuatSphere := by
  have hsq : φ * φ = -1 := (mem_unitPureImagQuatSphere_iff_sq_eq_neg_one φ).mp hφ
  have hns : Quaternion.normSq φ = 1 := by
    have h1 := congrArg Quaternion.normSq hsq
    rw [map_mul Quaternion.normSq, Quaternion.normSq_neg, map_one Quaternion.normSq] at h1
    nlinarith [Quaternion.normSq_nonneg (a := φ)]
  rw [mem_unitQuatSphere_iff_mem_unitary, Unitary.mem_iff, Quaternion.star_mul_self,
    Quaternion.self_mul_star, hns, Quaternion.coe_one, and_self]

private theorem star_eq_neg_of_unitPureImag {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) : star φ = -φ := by
  have hsq : φ * φ = -1 := (mem_unitPureImagQuatSphere_iff_sq_eq_neg_one φ).mp hφ
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp (unitQuatSphere_of_unitPureImag hφ)
  have h1 : star φ * φ = (-φ) * φ := by
    rw [Unitary.star_mul_self_of_mem hu, neg_mul, hsq, neg_neg]
  have hunit : IsUnit φ :=
    ⟨⟨φ, -φ, by rw [mul_neg, hsq, neg_neg], by rw [neg_mul, hsq, neg_neg]⟩, rfl⟩
  exact hunit.mul_right_cancel h1

/-- **Proposition 4.9**: Assume $\phi \in \mathbb{S}$ and
$B \in \mathbb{DQ}^{n \times n}$ is $\phi$-Hermitian. Then there exist a unitary matrix
$V \in \mathbb{DQ}^{n \times n}$ and a real-dual diagonal matrix
$$\Gamma = V B V^{*\phi} = \mathrm{diag}\bigl(
  r_1 + R_{11}\varepsilon, \dots, r_1 + R_{1m_1}\varepsilon,
  r_2 + R_{21}\varepsilon, \dots, r_r + R_{rm_r}\varepsilon
\bigr)$$
with $0 \le r_1 < \dots < r_r$, $R_{i1} \le \dots \le R_{im_i}$, and $\sum_{i=1}^r m_i = n$. -/
theorem exists_dualQuatUnitary_phiCongruence_unitPureImag {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) {B : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    (hB : IsPhiHermitian φ B) :
    ∃ (V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])) (r : ℕ) (m : Fin r → ℕ)
      (rVal : Fin r → ℝ) (RVal : ∀ s : Fin r, Fin (m s) → ℝ)
      (e : (Σ s : Fin r, Fin (m s)) ≃ Fin n),
      (∀ s, 0 < m s) ∧ (∑ s, m s = n) ∧ (∀ s, 0 ≤ rVal s) ∧ StrictMono rVal ∧
      (∀ s, Monotone (RVal s)) ∧
      V.1 * B * phiConjTranspose φ V.1 =
        Matrix.diagonal fun k ↦
          Quaternion.dualNumberEquiv.symm
            ((rVal (e.symm k).1 : ℍ[ℝ]), (RVal (e.symm k).1 (e.symm k).2 : ℍ[ℝ])) := by
  have hφ_sphere : φ ∈ unitQuatSphere := unitQuatSphere_of_unitPureImag hφ
  have hu_phi := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ_sphere
  have hsq : φ * φ = -1 := (mem_unitPureImagQuatSphere_iff_sq_eq_neg_one φ).mp hφ
  have hstar : star φ = -φ := star_eq_neg_of_unitPureImag hφ
  have hskew : (quatToDualQuat φ • B)ᴴ = -(quatToDualQuat φ • B) :=
    (isPhiHermitian_iff_mul_skewHermitian hφ B).mp hB
  obtain ⟨X, r, m, rVal, RVal, e, hm_pos, hm_sum, hr_nonneg, hr_strict, hRVal_mono, hX_diag, _⟩ :=
    exists_dualQuatUnitary_skewHermitian_diag hskew
  have hre_eq : quatI.re = φ.re := by
    have hre0 : φ.re = 0 := by
      have h1 := congrArg QuaternionAlgebra.re hstar
      simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg] at h1
      linarith
    simp [hre0]
  have hnorm_eq : ‖quatI‖ = ‖φ‖ := by
    have hns1 : Quaternion.normSq quatI = 1 := by simp [Quaternion.normSq_def']
    have hns2 : Quaternion.normSq φ = 1 := by
      have h1 := Unitary.star_mul_self_of_mem hu_phi
      rw [Quaternion.star_mul_self, ← Quaternion.coe_one, Quaternion.coe_inj] at h1
      exact h1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
      ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self, hns1, hns2]
  obtain ⟨u, hu_unit, hu_conj⟩ := (exists_quatUnitary_conj_eq_iff_re_eq_and_norm_eq quatI φ).mpr
    ⟨hre_eq, hnorm_eq⟩
  let uDual : ℍ[ℝ[ε]] := quatToDualQuat u
  have huDual_unit : uDual ∈ unitary ℍ[ℝ[ε]] := by
    rw [Unitary.mem_iff] at hu_unit ⊢
    dsimp only [uDual]
    rw [← quatToDualQuat_star, ← quatToDualQuat_mul, ← quatToDualQuat_mul, hu_unit.1, hu_unit.2,
      quatToDualQuat_one]
    exact ⟨rfl, rfl⟩
  let Y : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := Matrix.diagonal fun _ ↦ uDual
  have hY_unit : Y ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    have hu1 := (Unitary.mem_iff.mp huDual_unit).1
    have hu2 := (Unitary.mem_iff.mp huDual_unit).2
    refine ⟨?_, ?_⟩ <;>
      (refine Matrix.ext fun i j ↦ ?_;
       by_cases hij : i = j <;> simp [Y, hij, hu1, hu2, Matrix.one_apply])
  let YX : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := Y * X.1
  have hYX_unit : YX ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := mul_mem hY_unit X.2
  have hYX_diag : YX * (quatToDualQuat φ • B) * YXᴴ =
      Matrix.diagonal fun k ↦
        Quaternion.dualNumberEquiv.symm
          (rVal (e.symm k).1 • φ, RVal (e.symm k).1 (e.symm k).2 • φ) := by
    calc YX * (quatToDualQuat φ • B) * YXᴴ
        = Y * (X.1 * (quatToDualQuat φ • B) * X.1ᴴ) * Yᴴ := by
            simp only [YX, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Y * (Matrix.diagonal fun k ↦
            Quaternion.dualNumberEquiv.symm
              (rVal (e.symm k).1 • quatI, RVal (e.symm k).1 (e.symm k).2 • quatI)) * Yᴴ := by
            rw [hX_diag]
      _ = Matrix.diagonal fun k ↦
            Quaternion.dualNumberEquiv.symm
              (rVal (e.symm k).1 • φ, RVal (e.symm k).1 (e.symm k).2 • φ) := by
            refine Matrix.ext fun i j ↦ ?_
            by_cases hij : i = j
            · subst hij
              have hdiag_ii :
                  (Y * (Matrix.diagonal fun k ↦
                    Quaternion.dualNumberEquiv.symm
                      (rVal (e.symm k).1 • quatI,
                        RVal (e.symm k).1 (e.symm k).2 • quatI)) * Yᴴ) i i =
                  uDual * Quaternion.dualNumberEquiv.symm
                    (rVal (e.symm i).1 • quatI,
                      RVal (e.symm i).1 (e.symm i).2 • quatI) * star uDual := by
                simp [Y, Matrix.mul_apply, Matrix.diagonal_apply]
              rw [hdiag_ii]
              dsimp only [uDual]
              rw [quatToDualQuat_def]
              apply Quaternion.dualNumberEquiv.injective
              ext <;> simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu_conj]
            · simp [Y, hij]
  let V : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := phiConj φ YX
  have hV_unit : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hYX_unit ⊢
    dsimp only [V]
    rw [conjTranspose_phiConj, phiConjTranspose_def, ← phiConj_mul hφ_sphere,
      ← phiConj_mul hφ_sphere, hYX_unit.1, hYX_unit.2, phiConj_one hφ_sphere]
    exact ⟨rfl, rfl⟩
  have hV_phiConj : phiConjTranspose φ V = YXᴴ := by
    dsimp only [V]
    rw [phiConjTranspose_def, conjTranspose_phiConj,
      phiConj_phiConjTranspose_of_mem_unitPureImag hφ]
  have hV_mul : V * B = star (quatToDualQuat φ) • (YX * (quatToDualQuat φ • B)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [V, phiConj_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul_assoc]
  refine ⟨⟨V, hV_unit⟩, r, m, rVal, RVal, e, hm_pos, hm_sum, hr_nonneg, hr_strict, hRVal_mono, ?_⟩
  rw [hV_phiConj, hV_mul, Matrix.smul_mul, hYX_diag]
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
    have hstar_mul_phi : star φ * φ = 1 := Unitary.star_mul_self_of_mem hu_phi
    rw [quatToDualQuat_def]
    apply Quaternion.dualNumberEquiv.injective
    ext <;> simp [Algebra.mul_smul_comm, hstar_mul_phi]
  · simp [hij]

end UnitPureImagCase

/-! ### 3. General $\phi \in \mathbb{S}'$ (Proposition 4.14 ) and Main Theorem 4.15 -/

section NonrealNonpureAndMainTheorem

/-- Lift the complex subfield embedding `Quaternion.complexSubfieldHom φ hφ : ℂ →⋆ₐ[ℝ] ℍ[ℝ]` to
dual numbers `ℂ[ε] →⋆ₐ[ℝ] ℍ[ℝ[ε]]`. -/
private noncomputable def dualComplexSubfieldHom (φ : ℍ[ℝ]) (hφ : φ.im ≠ 0) :
    ℂ[ε] →⋆ₐ[ℝ] ℍ[ℝ[ε]] :=
  let f := Quaternion.complexSubfieldHom φ hφ
  { toFun := fun z ↦ Quaternion.dualNumberEquiv.symm (f z.fst, f z.snd)
    map_one' := by
      apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [f]
    map_mul' := fun z w ↦ by
      apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [f, map_add, map_mul]
    map_zero' := by
      apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [f]
    map_add' := fun z w ↦ by
      apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [f, map_add]
    map_star' := fun z ↦ by
      have h1 : f (star z.fst) = star (f z.fst) := map_star f z.fst
      have h2 : f (star z.snd) = star (f z.snd) := map_star f z.snd
      change Quaternion.dualNumberEquiv.symm (f (star z.fst), f (star z.snd)) =
        star (Quaternion.dualNumberEquiv.symm (f z.fst, f z.snd))
      rw [h1, h2]
      ext <;> simp
    commutes' := fun r ↦ by
      apply Quaternion.dualNumberEquiv.injective
      ext <;> simp [f, Algebra.algebraMap_eq_smul_one] }

private theorem dualComplexSubfieldHom_injective (φ : ℍ[ℝ]) (hφ : φ.im ≠ 0) :
    Function.Injective (dualComplexSubfieldHom φ hφ) := by
  intro z w hzw
  have h1 := congrArg Quaternion.dualNumberEquiv hzw
  have hfst : Quaternion.complexSubfieldHom φ hφ z.fst =
      Quaternion.complexSubfieldHom φ hφ w.fst := congrArg Prod.fst h1
  have hsnd : Quaternion.complexSubfieldHom φ hφ z.snd =
      Quaternion.complexSubfieldHom φ hφ w.snd := congrArg Prod.snd h1
  have hf_inj := Quaternion.complexSubfieldHom_injective φ hφ
  ext
  · exact hf_inj hfst
  · exact hf_inj hsnd

private theorem commute_dualComplexSubfieldHom_quatToDualQuat {φ : ℍ[ℝ]} (hφ : φ.im ≠ 0)
    (z : ℂ[ε]) :
    dualComplexSubfieldHom φ hφ z * quatToDualQuat φ =
      quatToDualQuat φ * dualComplexSubfieldHom φ hφ z := by
  let f := Quaternion.complexSubfieldHom φ hφ
  obtain ⟨zφ, hzφ⟩ := Quaternion.mem_range_complexSubfieldHom_self φ hφ
  have hcomm1 : f z.fst * φ = φ * f z.fst := by
    have h1 : f z.fst * f zφ = f zφ * f z.fst := by rw [← map_mul, ← map_mul, mul_comm]
    rwa [hzφ] at h1
  have hcomm2 : f z.snd * φ = φ * f z.snd := by
    have h1 : f z.snd * f zφ = f zφ * f z.snd := by rw [← map_mul, ← map_mul, mul_comm]
    rwa [hzφ] at h1
  rw [quatToDualQuat_def]
  apply Quaternion.dualNumberEquiv.injective
  ext <;> simp [dualComplexSubfieldHom, f, hcomm1, hcomm2]

/-- **Proposition 4.14**: Let $\phi \in \mathbb{S}'$ and
$A \in \mathbb{DQ}^{n \times n}$ be $\phi$-Hermitian. Then there exist a unitary matrix
$W \in \mathbb{DQ}^{n \times n}$ and a real-dual diagonal matrix
$$\Lambda = W A W^{*\phi} = \mathrm{diag}\bigl(
  r_1 + R_{11}\varepsilon, \dots, r_1 + R_{1m_1}\varepsilon,
  r_2 + R_{21}\varepsilon, \dots, r_r + R_{rm_r}\varepsilon
\bigr)$$
with $r_1 < \dots < r_r$, $R_{i1} \le \dots \le R_{im_i}$, and $\sum_{i=1}^r m_i = n$. -/
theorem exists_dualQuatUnitary_phiCongruence_nonrealNonpure {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonrealNonpureUnitQuatSphere) {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    (hA : IsPhiHermitian φ A) :
    ∃ (W : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])) (r : ℕ) (m : Fin r → ℕ)
      (rVal : Fin r → ℝ) (RVal : ∀ s : Fin r, Fin (m s) → ℝ)
      (e : (Σ s : Fin r, Fin (m s)) ≃ Fin n),
      (∀ s, 0 < m s) ∧ (∑ s, m s = n) ∧ StrictMono rVal ∧ (∀ s, Monotone (RVal s)) ∧
      W.1 * A * phiConjTranspose φ W.1 =
        Matrix.diagonal fun k ↦
          Quaternion.dualNumberEquiv.symm
            ((rVal (e.symm k).1 : ℍ[ℝ]), (RVal (e.symm k).1 (e.symm k).2 : ℍ[ℝ])) := by
  have hφ' := (mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ'.1
  have h2 : star φ * φ = 1 := Unitary.star_mul_self_of_mem hu
  obtain ⟨hA_fst_phi, hA_snd_phi⟩ := (isPhiHermitian_iff_parts φ A).mp hA
  have hmem_fst := (mem_complexSubfieldMatrices_iff hφ'.2.2 _).mp
    (mem_complexSubfieldMatrices_of_isQuatPhiHermitian hφ hA_fst_phi)
  have hmem_snd := (mem_complexSubfieldMatrices_iff hφ'.2.2 _).mp
    (mem_complexSubfieldMatrices_of_isQuatPhiHermitian hφ hA_snd_phi)
  have hH_fst := isHermitian_of_isQuatPhiHermitian hφ hA_fst_phi
  have hH_snd := isHermitian_of_isQuatPhiHermitian hφ hA_snd_phi
  let f := Quaternion.complexSubfieldHom φ hφ'.2.2
  let fε := dualComplexSubfieldHom φ hφ'.2.2
  have hfε_inj : Function.Injective fε := dualComplexSubfieldHom_injective φ hφ'.2.2
  let C : Matrix (Fin n) (Fin n) ℂ[ε] :=
    Matrix.of fun i j ↦ ((Classical.choose (hmem_fst i j), Classical.choose (hmem_snd i j)) : ℂ[ε])
  have hCA : C.map fε = A := by
    apply Matrix.ext_quatDual
    · refine Matrix.ext fun i j ↦ ?_
      have h1 : Matrix.quatDualFst (C.map fε) i j = f (Classical.choose (hmem_fst i j)) := by
        rw [Matrix.quatDualFst_apply, Matrix.map_apply]
        exact congrArg Prod.fst (Quaternion.dualNumberEquiv.apply_symm_apply
          (f (Classical.choose (hmem_fst i j)), f (Classical.choose (hmem_snd i j))))
      rw [h1]
      exact Classical.choose_spec (hmem_fst i j)
    · refine Matrix.ext fun i j ↦ ?_
      have h1 : Matrix.quatDualSnd (C.map fε) i j = f (Classical.choose (hmem_snd i j)) := by
        rw [Matrix.quatDualSnd_apply, Matrix.map_apply]
        exact congrArg Prod.snd (Quaternion.dualNumberEquiv.apply_symm_apply
          (f (Classical.choose (hmem_fst i j)), f (Classical.choose (hmem_snd i j))))
      rw [h1]
      exact Classical.choose_spec (hmem_snd i j)
  have hCH : C.IsHermitian := by
    refine Matrix.ext fun i j ↦ ?_
    apply hfε_inj
    have hA_herm : A.IsHermitian := by
      apply Matrix.ext_quatDual
      · rw [Matrix.quatDualFst_conjTranspose]; exact hH_fst.eq
      · rw [Matrix.quatDualSnd_conjTranspose]; exact hH_snd.eq
    have hij := congr_fun₂ hA_herm.eq i j
    rw [← hCA] at hij
    simpa only [Matrix.conjTranspose_apply, Matrix.map_apply, map_star] using hij
  obtain ⟨U, d, hd_mono, hU_diag⟩ :=
    hCH.exists_unitary_conjTranspose_mul_mul_eq_diagonal_dualComplex
  have hfst_mono : Monotone (fun i : Fin n ↦ (d i).fst) := fun i j hij ↦
    ((DualNumber.leLex_iff (d i) (d j)).mp
      ((DualNumber.toLexProd_le_iff (d i) (d j)).mp (hd_mono hij))).1
  obtain ⟨r, m, rVal, hm_pos, hm_sum, hr_strict, e, he_ord, he_fst⟩ :=
    Fin.exists_monotone_blockPartition hfst_mono
  let RVal : ∀ s : Fin r, Fin (m s) → ℝ := fun s i ↦ (d (e ⟨s, i⟩)).snd
  have hRVal_mono : ∀ s : Fin r, Monotone (RVal s) := by
    intro s i j hij
    have he_le : e ⟨s, i⟩ ≤ e ⟨s, j⟩ := (he_ord ⟨s, i⟩ ⟨s, j⟩).mpr (Or.inr ⟨rfl, hij⟩)
    have hle := (DualNumber.leLex_iff _ _).mp
      ((DualNumber.toLexProd_le_iff _ _).mp (hd_mono he_le))
    apply hle.2
    rw [he_fst ⟨s, i⟩, he_fst ⟨s, j⟩]
  have hd_eq : ∀ k : Fin n,
      fε (((d k).fst : ℂ), ((d k).snd : ℂ)) =
        Quaternion.dualNumberEquiv.symm
          ((rVal (e.symm k).1 : ℍ[ℝ]), (RVal (e.symm k).1 (e.symm k).2 : ℍ[ℝ])) := by
    intro k
    have hfst_k : (d k).fst = rVal (e.symm k).1 := by
      simpa only [Equiv.apply_symm_apply] using he_fst (e.symm k)
    have hsnd_k : (d k).snd = RVal (e.symm k).1 (e.symm k).2 := by
      dsimp only [RVal]
      simp only [Sigma.eta, Equiv.apply_symm_apply]
    have h1 : f ((d k).fst : ℂ) = (rVal (e.symm k).1 : ℍ[ℝ]) := by
      rw [hfst_k]
      exact Quaternion.complexSubfieldHom_coe φ hφ'.2.2 (rVal (e.symm k).1)
    have h2' : f ((d k).snd : ℂ) = (RVal (e.symm k).1 (e.symm k).2 : ℍ[ℝ]) := by
      rw [hsnd_k]
      exact Quaternion.complexSubfieldHom_coe φ hφ'.2.2 (RVal (e.symm k).1 (e.symm k).2)
    have hfε_dk : fε (((d k).fst : ℂ), ((d k).snd : ℂ)) =
        Quaternion.dualNumberEquiv.symm (f ((d k).fst : ℂ), f ((d k).snd : ℂ)) := rfl
    rw [hfε_dk, h1, h2']
  let W : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := (U.1ᴴ).map fε
  have hW_star : Wᴴ = U.1.map fε := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [W, Matrix.conjTranspose_apply, Matrix.map_apply, ← map_star, star_star]
  have hmap_mul : ∀ X Y : Matrix (Fin n) (Fin n) ℂ[ε], (X * Y).map fε = X.map fε * Y.map fε := by
    intro X Y
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℂ[ε]).map fε = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.map_apply]
    · simp [Matrix.map_apply, hij]
  have hU_unit := U.2
  rw [Unitary.mem_iff] at hU_unit
  have hW_unit : W ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hW_star]
    refine ⟨?_, ?_⟩
    · rw [← hmap_mul, ← Matrix.star_eq_conjTranspose, hU_unit.2, hmap_one]
    · rw [← hmap_mul, ← Matrix.star_eq_conjTranspose, hU_unit.1, hmap_one]
  have hW_phi : phiConjTranspose φ W = Wᴴ := by
    refine Matrix.ext fun i j ↦ ?_
    have hcomm := commute_dualComplexSubfieldHom_quatToDualQuat hφ'.2.2 (star (U.1ᴴ j i))
    have h2_dual : star (quatToDualQuat φ) * quatToDualQuat φ = 1 := by
      rw [← quatToDualQuat_star, ← quatToDualQuat_mul, h2, quatToDualQuat_one]
    simp only [phiConjTranspose_apply, Matrix.conjTranspose_apply, W, Matrix.map_apply, ← map_star]
    calc star (quatToDualQuat φ) * fε (star (U.1ᴴ j i)) * quatToDualQuat φ
        = star (quatToDualQuat φ) * (fε (star (U.1ᴴ j i)) * quatToDualQuat φ) := by rw [mul_assoc]
      _ = star (quatToDualQuat φ) * (quatToDualQuat φ * fε (star (U.1ᴴ j i))) := by rw [hcomm]
      _ = (star (quatToDualQuat φ) * quatToDualQuat φ) * fε (star (U.1ᴴ j i)) := by
            rw [← mul_assoc]
      _ = fε (star (U.1ᴴ j i)) := by rw [h2_dual, one_mul]
  refine ⟨⟨W, hW_unit⟩, r, m, rVal, RVal, e, hm_pos, hm_sum, hr_strict, hRVal_mono, ?_⟩
  rw [hW_phi, hW_star, ← hCA, ← hmap_mul, ← hmap_mul, hU_diag]
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [Matrix.map, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact hd_eq i
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
    exact map_zero fε

/-- **Main Theorem 4.15 (Generalized Autonne--Takagi factorization of $\phi$-Hermitian dual
quaternion matrices)**: Let $\phi \in \mathbb{S}^3$ and $A \in \mathbb{DQ}^{n \times n}$.
If $A$ is $\phi$-Hermitian ($\overline{A}^\phi = A^*$), then there exist a unitary matrix
$W \in \mathbb{DQ}^{n \times n}$ and a real-dual diagonal matrix
$$\Lambda = W A W^{*\phi} = \mathrm{diag}\bigl(
  r_1 + R_{11}\varepsilon, \dots, r_1 + R_{1m_1}\varepsilon,
  r_2 + R_{21}\varepsilon, \dots, r_r + R_{rm_r}\varepsilon
\bigr)$$
with $r_1 < \dots < r_r$, $R_{i1} \le \dots \le R_{im_i}$, and $\sum_{i=1}^r m_i = n$. -/
theorem exists_dualQuatUnitary_phiCongruence_diag {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuatSphere) {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : IsPhiHermitian φ A) :
    ∃ (W : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])) (r : ℕ) (m : Fin r → ℕ)
      (rVal : Fin r → ℝ) (RVal : ∀ s : Fin r, Fin (m s) → ℝ)
      (e : (Σ s : Fin r, Fin (m s)) ≃ Fin n),
      (∀ s, 0 < m s) ∧ (∑ s, m s = n) ∧ StrictMono rVal ∧ (∀ s, Monotone (RVal s)) ∧
      W.1 * A * phiConjTranspose φ W.1 =
        Matrix.diagonal fun k ↦
          Quaternion.dualNumberEquiv.symm
            ((rVal (e.symm k).1 : ℍ[ℝ]), (RVal (e.symm k).1 (e.symm k).2 : ℍ[ℝ])) := by
  rcases unitQuatSphere_trichotomy hφ with h1 | hm1 | hS | hS'
  · exact exists_dualQuatUnitary_phiCongruence_one_or_neg_one (Or.inl h1) hA
  · exact exists_dualQuatUnitary_phiCongruence_one_or_neg_one (Or.inr hm1) hA
  · obtain ⟨W, r, m, rVal, RVal, e, hm_pos, hm_sum, _, hr_strict, hRVal_mono, hW_diag⟩ :=
      exists_dualQuatUnitary_phiCongruence_unitPureImag hS hA
    exact ⟨W, r, m, rVal, RVal, e, hm_pos, hm_sum, hr_strict, hRVal_mono, hW_diag⟩
  · exact exists_dualQuatUnitary_phiCongruence_nonrealNonpure hS' hA

/-- **Remark 4.16**: When $\phi \in \mathbb{S}$, the primal diagonal entries of $\Lambda$ in the
unitary $\phi$-congruence diagonalization $W A W^{*\phi} = \Lambda$ can additionally be taken
nonnegative ($0 \le r_1 < \dots < r_r$). -/
theorem exists_dualQuatUnitary_phiCongruence_nonneg_of_mem_unitPureImag {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    (hA : IsPhiHermitian φ A) :
    ∃ (W : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])) (r : ℕ) (m : Fin r → ℕ)
      (rVal : Fin r → ℝ) (RVal : ∀ s : Fin r, Fin (m s) → ℝ)
      (e : (Σ s : Fin r, Fin (m s)) ≃ Fin n),
      (∀ s, 0 < m s) ∧ (∑ s, m s = n) ∧ (∀ s, 0 ≤ rVal s) ∧ StrictMono rVal ∧
      (∀ s, Monotone (RVal s)) ∧
      W.1 * A * phiConjTranspose φ W.1 =
        Matrix.diagonal fun k ↦
          Quaternion.dualNumberEquiv.symm
            ((rVal (e.symm k).1 : ℍ[ℝ]), (RVal (e.symm k).1 (e.symm k).2 : ℍ[ℝ])) :=
  exists_dualQuatUnitary_phiCongruence_unitPureImag hφ hA

end NonrealNonpureAndMainTheorem

/-! ### 4. Concrete $2 \times 2$ non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for Theorem 3.8: there exists a non-diagonal $2 \times 2$
skew-Hermitian dual quaternion matrix $A^* = -A$ with nonzero primal and infinitesimal parts,
and it admits unitary diagonalization $W A W^* = \Sigma$ with right eigenpairs. -/
theorem exists_nondegenerate_skewHermitian_diag_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]]),
      Aᴴ = -A ∧ A 0 1 ≠ 0 ∧ Matrix.quatDualSnd A ≠ 0 ∧
      ∃ (W : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]])) (r : ℕ) (k : Fin r → ℕ)
        (rVal : Fin r → ℝ) (RVal : ∀ s : Fin r, Fin (k s) → ℝ)
        (e : (Σ s : Fin r, Fin (k s)) ≃ Fin 2),
        (∀ s, 0 < k s) ∧ (∑ s, k s = 2) ∧ (∀ s, 0 ≤ rVal s) ∧ StrictMono rVal ∧
        (∀ s, Monotone (RVal s)) ∧
        W.1 * A * W.1ᴴ =
          (Matrix.diagonal fun m ↦
            Quaternion.dualNumberEquiv.symm
              (rVal (e.symm m).1 • quatI, RVal (e.symm m).1 (e.symm m).2 • quatI)) := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] :=
    !![dualQuatI, dualQuatJ; dualQuatJ, -dualQuatI + dualQuatIEps]
  have hA : Aᴴ = -A := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]; abel
  have h01 : A 0 1 ≠ 0 := by
    intro h
    have h1 := congrArg (fun x ↦ (Quaternion.dualNumberEquiv x).fst.imJ) h
    simp [A] at h1
  have hsnd : Matrix.quatDualSnd A ≠ 0 := by
    intro h
    have h1 := congrArg (fun M ↦ (M 1 1).imI) h
    simp [A] at h1
  obtain ⟨W, r, k, rVal, RVal, e, hk_pos, hk_sum, hr_nonneg, hr_strict, hRVal_mono, hW_diag, _⟩ :=
    exists_dualQuatUnitary_skewHermitian_diag hA
  exact ⟨A, hA, h01, hsnd, W, r, k, rVal, RVal, e, hk_pos, hk_sum, hr_nonneg, hr_strict,
    hRVal_mono, hW_diag⟩

/-- Non-vacuity witness for Theorem 4.15: for $\phi = \boldsymbol{i} \in \mathbb{S} \subseteq
\mathbb{S}^3$, there exists a non-diagonal $2 \times 2$ $\phi$-Hermitian dual quaternion matrix
$B$ with nonzero off-diagonal and infinitesimal parts, and it admits unitary $\phi$-congruence
diagonalization $W B W^{*\phi} = \Lambda$. -/
theorem exists_nondegenerate_phiHermitian_diag_fin_two :
    ∃ (φ : ℍ[ℝ]) (B : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]]),
      φ ∈ unitQuatSphere ∧ IsPhiHermitian φ B ∧ B 0 1 ≠ 0 ∧ Matrix.quatDualSnd B ≠ 0 ∧
      ∃ (W : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]])) (r : ℕ) (m : Fin r → ℕ)
        (rVal : Fin r → ℝ) (RVal : ∀ s : Fin r, Fin (m s) → ℝ)
        (e : (Σ s : Fin r, Fin (m s)) ≃ Fin 2),
        (∀ s, 0 < m s) ∧ (∑ s, m s = 2) ∧ StrictMono rVal ∧ (∀ s, Monotone (RVal s)) ∧
        W.1 * B * phiConjTranspose φ W.1 =
          Matrix.diagonal fun k ↦
            Quaternion.dualNumberEquiv.symm
              ((rVal (e.symm k).1 : ℍ[ℝ]), (RVal (e.symm k).1 (e.symm k).2 : ℍ[ℝ])) := by
  let B : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] :=
    !![1, dualQuatK; dualQuatK, dualQuatJEps]
  have hphi_sphere : quatI ∈ unitQuatSphere := by
    rw [mem_unitQuatSphere_iff_mem_unitary, Unitary.mem_iff, star_quatI, neg_mul, mul_neg,
      quatI_mul_quatI, neg_neg]
    exact ⟨rfl, rfl⟩
  have hB : IsPhiHermitian quatI B := by
    rw [isPhiHermitian_def]
    refine Matrix.ext fun i j ↦ ?_
    apply Quaternion.dualNumberEquiv.injective
    fin_cases i <;> fin_cases j <;>
      (ext <;> simp [B, phiConj_apply, Matrix.conjTranspose_apply])
  have h01 : B 0 1 ≠ 0 := by
    intro h
    have h1 := congrArg (fun x ↦ (Quaternion.dualNumberEquiv x).fst.imK) h
    simp [B] at h1
  have hsnd : Matrix.quatDualSnd B ≠ 0 := by
    intro h
    have h1 := congrArg (fun M ↦ (M 1 1).imJ) h
    simp [B] at h1
  obtain ⟨W, r, m, rVal, RVal, e, hm_pos, hm_sum, hr_strict, hRVal_mono, hW_diag⟩ :=
    exists_dualQuatUnitary_phiCongruence_diag hphi_sphere hB
  exact ⟨quatI, B, hphi_sphere, hB, h01, hsnd, W, r, m, rVal, RVal, e, hm_pos, hm_sum,
    hr_strict, hRVal_mono, hW_diag⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_14692
