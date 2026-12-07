module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Xiangke Wang, Ziyan Luo, "Dual
   Quaternion Matrices in Multi-Agent Formation Control", arXiv:2204.01229,
   https://arxiv.org/abs/2204.01229. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01229.DualQuatOrder
public import PaperLib.LinearAlgebra.Quaternion.DualComplexAdjoint
public import PaperLib.LinearAlgebra.Quaternion.DualSVD
public import PaperLib.LinearAlgebra.Quaternion.PosSemidef
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum

/-!
# Dual Quaternion Matrices, Eigenvalues, and Spectral Theory

This module formalizes Section 2.4 of Qi, Wang, and Luo (`arXiv:2204.01229`) on canonical
`Mathlib` and `PaperLib` carriers (`DualNumber.Order`, `DualNumber.IsAppreciable`,
`Matrix.quatDualFst`, `Matrix.quatDualSnd`, `Matrix.IsDualQuatRightEigenpair`,
`Matrix.IsRightEigenpair`, `Matrix.PosSemidef`, `Matrix.PosDef`, and `DualSVD`), including
complete unconditional proofs of the four cited spectral theorems from Qi–Luo:

1. **Matrix structure & algebraic operations**: standard/infinitesimal splitting
   `Â = A + A_d ε`, explicit matrix inverse `Â⁻¹ = A⁻¹ - A⁻¹ A_d A⁻¹ ε`, product and
   conjugate-transpose inverse laws `(Â B̂)⁻¹ = B̂⁻¹ Â⁻¹` and `(Â^*)⁻¹ = (Â⁻¹)^*`,
   Hermiticity (`isHermitian_iff_quatDualFst_and_quatDualSnd`), unitary column/row
   orthonormality, quadratic forms `x̂^* Â x̂`, positive semi-definiteness, and positive
   definiteness.
2. **Right, left, and dual-number eigenvalues & Theorem `\ref{p3.0}`**: Rayleigh quotient
   identities `\eqref{e5}`–`\eqref{e6}` and primal eigenvalue reduction `\eqref{e3}`.
3. **Theorem `\ref{t3.2}`**: right eigenvalues of Hermitian dual quaternion matrices are dual
   numbers, perturbation formula `\eqref{e7}` for the dual part, at most `n` distinct dual-number
   eigenvalues (and no other right eigenvalues), and eigenvalue sign implications under PSD/PD.
4. **Theorem `\ref{t4.1}` & Theorem `\ref{t2.4}`**: full unitary diagonalization
   `U^* Â U = diag(λ_1 + λ_{1,1} ε, ...)` (`\eqref{eee1}`–`\eqref{eee2}`), uniqueness of the
   sorted diagonal form, completeness of the `n` dual-number eigenvalues, PSD/PD equivalence with
   eigenvalue signs, and a non-diagonal `2 × 2` positive definite witness.

## Source correspondence

- `main.tex`, Section 2.4 (`\ref{p3.0}`, `\ref{t3.2}`, `\ref{t4.1}`,
  `\ref{t2.4}`, `\eqref{eigen}`–`\eqref{eee2}`).
-/

public section

namespace Papers.arxiv_2204_01229

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix DualNumber.Order QuaternionOrder

private lemma quat_re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma dq_re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma qPrimal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    qPrimal (∑ i ∈ s, f i) = ∑ i ∈ s, qPrimal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma qDual_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    qDual (∑ i ∈ s, f i) = ∑ i ∈ s, qDual (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma unitary_conj_mul {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R]
    {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU

private lemma unitary_mul_conj {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R]
    {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU

private lemma quat_conjTranspose_mul_eq_one_imp {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℍ[ℝ]} (h1 : Wᴴ * W = 1) : W * Wᴴ = 1 := by
  apply Matrix.quatToComplexStarAlgHom_injective (n := n)
  have hc1 : (Matrix.quatToComplexStarAlgHom n W)ᴴ * Matrix.quatToComplexStarAlgHom n W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using congrArg (Matrix.quatToComplexStarAlgHom n) h1
  simpa [Matrix.star_eq_conjTranspose] using mul_eq_one_comm.mp hc1

/-! ### 1. Dual quaternion matrix inverse, Hermiticity, unitarity, and quadratic forms -/

section MatrixBasics

/-- Explicit inverse `A⁻¹ - A⁻¹ A_d A⁻¹ ε` of a dual quaternion matrix `Â = A + A_d ε`
(Section 2.4). -/
noncomputable def dualQuatMatInv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ[ε]]) : Matrix n n ℍ[ℝ[ε]] :=
  let A₀ := Matrix.quatDualFst A
  let A₁ := Matrix.quatDualSnd A
  Matrix.quatDualMk (Ring.inverse A₀) (-(Ring.inverse A₀ * A₁ * Ring.inverse A₀))

theorem dualQuatMatInv_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℍ[ℝ[ε]]) :
    dualQuatMatInv A =
      Matrix.quatDualMk (Ring.inverse (Matrix.quatDualFst A))
        (-(Ring.inverse (Matrix.quatDualFst A) * Matrix.quatDualSnd A *
          Ring.inverse (Matrix.quatDualFst A))) := by
  unfold dualQuatMatInv
  rfl

theorem dualQuatMatInv_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : IsUnit (Matrix.quatDualFst A)) :
    dualQuatMatInv A * A = 1 := by
  apply Matrix.ext_quatDual
  · simp [dualQuatMatInv, Ring.inverse_mul_cancel _ hA]
  · simp only [Matrix.quatDualSnd_mul, dualQuatMatInv, Matrix.quatDualFst_quatDualMk,
      Matrix.quatDualSnd_quatDualMk, Matrix.quatDualSnd_one, neg_mul]
    rw [Matrix.mul_assoc (Ring.inverse (Matrix.quatDualFst A) * Matrix.quatDualSnd A),
      Ring.inverse_mul_cancel _ hA, Matrix.mul_one, add_neg_cancel]

theorem mul_dualQuatMatInv_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : IsUnit (Matrix.quatDualFst A)) :
    A * dualQuatMatInv A = 1 := by
  apply Matrix.ext_quatDual
  · simp [dualQuatMatInv, Ring.mul_inverse_cancel _ hA]
  · simp only [Matrix.quatDualSnd_mul, dualQuatMatInv, Matrix.quatDualFst_quatDualMk,
      Matrix.quatDualSnd_quatDualMk, Matrix.quatDualSnd_one]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc (Matrix.quatDualFst A),
      ← Matrix.mul_assoc (Matrix.quatDualFst A), Ring.mul_inverse_cancel _ hA,
      Matrix.one_mul, neg_add_cancel]

theorem isUnit_iff_isUnit_quatDualFst {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ[ε]]) :
    IsUnit A ↔ IsUnit (Matrix.quatDualFst A) := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Matrix.quatDualFst u.val * Matrix.quatDualFst u.inv = 1 := by
      rw [← Matrix.quatDualFst_mul, u.val_inv, Matrix.quatDualFst_one]
    have h2 : Matrix.quatDualFst u.inv * Matrix.quatDualFst u.val = 1 := by
      rw [← Matrix.quatDualFst_mul, u.inv_val, Matrix.quatDualFst_one]
    exact ⟨⟨Matrix.quatDualFst u.val, Matrix.quatDualFst u.inv, h1, h2⟩, rfl⟩
  · intro hA
    exact ⟨⟨A, dualQuatMatInv A, mul_dualQuatMatInv_self hA, dualQuatMatInv_mul_self hA⟩, rfl⟩

/-- Right-inverse uniqueness (`main.tex` Section 2.4): if `Â * B̂ = 1` for square dual quaternion
matrices `Â, B̂`, then `B̂ = dualQuatMatInv Â` and `B̂ * Â = 1`. -/
theorem mul_eq_one_imp_eq_dualQuatMatInv {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℍ[ℝ[ε]]} (hAB : A * B = 1) :
    B = dualQuatMatInv A ∧ B * A = 1 := by
  have hf1 : Matrix.quatDualFst A * Matrix.quatDualFst B = 1 := by
    rw [← Matrix.quatDualFst_mul, hAB, Matrix.quatDualFst_one]
  have hf2 : Matrix.quatDualFst B * Matrix.quatDualFst A = 1 := by
    apply Matrix.quatToComplexStarAlgHom_injective (n := n)
    have hc : Matrix.quatToComplexStarAlgHom n (Matrix.quatDualFst A) *
        Matrix.quatToComplexStarAlgHom n (Matrix.quatDualFst B) = 1 := by
      simpa using congrArg (Matrix.quatToComplexStarAlgHom n) hf1
    simpa using mul_eq_one_comm.mp hc
  have hA₀ : IsUnit (Matrix.quatDualFst A) :=
    ⟨⟨Matrix.quatDualFst A, Matrix.quatDualFst B, hf1, hf2⟩, rfl⟩
  have hB : B = dualQuatMatInv A := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (dualQuatMatInv A * A) * B := by rw [dualQuatMatInv_mul_self hA₀]
      _ = dualQuatMatInv A * (A * B) := Matrix.mul_assoc _ _ _
      _ = dualQuatMatInv A := by rw [hAB, Matrix.mul_one]
  refine ⟨hB, ?_⟩
  rw [hB, dualQuatMatInv_mul_self hA₀]

/-- Product inverse law `(Â B̂)⁻¹ = B̂⁻¹ Â⁻¹` for invertible dual quaternion matrices. -/
theorem dualQuatMatInv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℍ[ℝ[ε]]} (hA : IsUnit A) (hB : IsUnit B) :
    dualQuatMatInv (A * B) = dualQuatMatInv B * dualQuatMatInv A := by
  have hA₀ := (isUnit_iff_isUnit_quatDualFst A).mp hA
  have hB₀ := (isUnit_iff_isUnit_quatDualFst B).mp hB
  have hAB₀ := (isUnit_iff_isUnit_quatDualFst (A * B)).mp (hA.mul hB)
  have hprod : (dualQuatMatInv B * dualQuatMatInv A) * (A * B) = 1 := by
    calc (dualQuatMatInv B * dualQuatMatInv A) * (A * B)
        = dualQuatMatInv B * (dualQuatMatInv A * A) * B := by simp only [Matrix.mul_assoc]
      _ = dualQuatMatInv B * B := by rw [dualQuatMatInv_mul_self hA₀, Matrix.mul_one]
      _ = 1 := dualQuatMatInv_mul_self hB₀
  calc dualQuatMatInv (A * B)
      = 1 * dualQuatMatInv (A * B) := (Matrix.one_mul _).symm
    _ = ((dualQuatMatInv B * dualQuatMatInv A) * (A * B)) * dualQuatMatInv (A * B) := by rw [hprod]
    _ = (dualQuatMatInv B * dualQuatMatInv A) * ((A * B) * dualQuatMatInv (A * B)) :=
          Matrix.mul_assoc _ _ _
    _ = dualQuatMatInv B * dualQuatMatInv A := by rw [mul_dualQuatMatInv_self hAB₀, Matrix.mul_one]

/-- Conjugate-transpose inverse law `(Â^*)⁻¹ = (Â⁻¹)^*` for invertible dual quaternion
matrices. -/
theorem dualQuatMatInv_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : IsUnit A) :
    dualQuatMatInv Aᴴ = (dualQuatMatInv A)ᴴ := by
  have hA₀ := (isUnit_iff_isUnit_quatDualFst A).mp hA
  obtain ⟨u, hu⟩ := id hA₀
  have hAh₀ : IsUnit (Matrix.quatDualFst Aᴴ) := by
    rw [Matrix.quatDualFst_conjTranspose, ← hu]
    refine ⟨⟨u.valᴴ, u.invᴴ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.conjTranspose_mul, u.inv_val, Matrix.conjTranspose_one]
    · rw [← Matrix.conjTranspose_mul, u.val_inv, Matrix.conjTranspose_one]
  calc dualQuatMatInv Aᴴ
      = 1 * dualQuatMatInv Aᴴ := (Matrix.one_mul _).symm
    _ = ((dualQuatMatInv A)ᴴ * Aᴴ) * dualQuatMatInv Aᴴ := by
          rw [← Matrix.conjTranspose_mul, mul_dualQuatMatInv_self hA₀, Matrix.conjTranspose_one]
    _ = (dualQuatMatInv A)ᴴ * (Aᴴ * dualQuatMatInv Aᴴ) := Matrix.mul_assoc _ _ _
    _ = (dualQuatMatInv A)ᴴ := by rw [mul_dualQuatMatInv_self hAh₀, Matrix.mul_one]

/-- Hermiticity splitting: `Â = A + A_d ε` is Hermitian iff both `A` and `A_d` are Hermitian. -/
theorem isHermitian_iff_quatDualFst_and_quatDualSnd {n : Type*} (A : Matrix n n ℍ[ℝ[ε]]) :
    A.IsHermitian ↔ (Matrix.quatDualFst A).IsHermitian ∧ (Matrix.quatDualSnd A).IsHermitian :=
  Matrix.isHermitian_quatDual_iff

/-- A dual quaternion matrix `U` is unitary iff its columns are orthonormal in `ℍ[ℝ[ε]]^n`. -/
theorem mem_unitary_iff_orthonormal_cols {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) :
    U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) ↔
      ∀ i j : n, dualVecInner (fun k ↦ U k i) (fun k ↦ U k j) = if i = j then 1 else 0 := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  have hmul : Uᴴ * U = 1 ↔
      ∀ i j : n, dualVecInner (fun k ↦ U k i) (fun k ↦ U k j) = if i = j then 1 else 0 := by
    constructor
    · intro h i j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dualVecInner_def]
        using congr_fun₂ h i j
    · intro h
      refine Matrix.ext fun i j ↦ ?_
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dualVecInner_def]
        using h i j
  refine ⟨fun h ↦ hmul.mp h.1, fun h ↦ ?_⟩
  have h1 : Uᴴ * U = 1 := hmul.mpr h
  refine ⟨h1, ?_⟩
  have hf1 : (Matrix.quatDualFst U)ᴴ * Matrix.quatDualFst U = 1 := by
    simpa using congrArg Matrix.quatDualFst h1
  have hfst_unit : IsUnit (Matrix.quatDualFst U) :=
    ⟨⟨Matrix.quatDualFst U, (Matrix.quatDualFst U)ᴴ,
      quat_conjTranspose_mul_eq_one_imp hf1, hf1⟩, rfl⟩
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_quatDualFst U).mpr hfst_unit
  have hU_inv : Uᴴ = u.inv := by
    calc Uᴴ = Uᴴ * (u.val * u.inv) := by rw [u.val_inv, mul_one]
      _ = (Uᴴ * U) * u.inv := by rw [hu, mul_assoc]
      _ = u.inv := by rw [h1, one_mul]
  rw [hU_inv, ← hu, u.val_inv]

private lemma isAppreciableVec_iff_exists {n : Type*} (x : n → ℍ[ℝ[ε]]) :
    isAppreciableVec x ↔ ∃ i : n, qPrimal (x i) ≠ 0 := by
  simp only [isAppreciableVec_def, isAppreciable_iff]

private lemma isAppreciableVec_col_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℍ[ℝ[ε]]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]])) (j : n) :
    isAppreciableVec (fun i ↦ U i j) := by
  have hcol := (mem_unitary_iff_orthonormal_cols U).mp hU j j
  simp only [↓reduceIte] at hcol
  by_contra hnot
  rw [isAppreciableVec_iff_exists, not_exists] at hnot
  have h0' : ∀ i : n, qPrimal (U i j) = 0 := fun i ↦ not_ne_iff.mp (hnot i)
  have hfst0 : qPrimal (dualVecInner (fun i ↦ U i j) (fun i ↦ U i j)) = 0 := by
    simp [dualVecInner_def, qPrimal_finset_sum, qPrimal_mul, h0']
  rw [hcol, qPrimal_one] at hfst0
  exact one_ne_zero hfst0

/-- A square dual quaternion matrix `U` is unitary iff `U^* U = I_n` (`main.tex`, Section 2.4). -/
theorem mem_unitary_iff_conjTranspose_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) :
    U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) ↔ Uᴴ * U = 1 := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
  have hf1 : (Matrix.quatDualFst U)ᴴ * Matrix.quatDualFst U = 1 := by
    simpa using congrArg Matrix.quatDualFst h1
  have hfst_unit : IsUnit (Matrix.quatDualFst U) :=
    ⟨⟨Matrix.quatDualFst U, (Matrix.quatDualFst U)ᴴ,
      quat_conjTranspose_mul_eq_one_imp hf1, hf1⟩, rfl⟩
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_quatDualFst U).mpr hfst_unit
  have hU_inv : Uᴴ = u.inv := by
    calc Uᴴ = Uᴴ * (u.val * u.inv) := by rw [u.val_inv, mul_one]
      _ = (Uᴴ * U) * u.inv := by rw [hu, mul_assoc]
      _ = u.inv := by rw [h1, one_mul]
  rw [hU_inv, ← hu, u.val_inv]

/-- A dual quaternion matrix `U` is unitary iff its rows are orthonormal in `ℍ[ℝ[ε]]^n`. -/
theorem mem_unitary_iff_orthonormal_rows {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) :
    U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) ↔
      ∀ i j : n, dualVecInner (fun k ↦ star (U i k)) (fun k ↦ star (U j k)) =
        if i = j then 1 else 0 := by
  rw [← Unitary.star_mem_iff, Matrix.star_eq_conjTranspose, mem_unitary_iff_orthonormal_cols]
  simp [Matrix.conjTranspose_apply]

/-- Quaternion vector inner product `x^* y = ∑ i, x_i^* y_i ∈ ℍ[ℝ]`. -/
def quatVecInner {n : Type*} [Fintype n] (x y : n → ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ i : n, star (x i) * y i

theorem quatVecInner_def {n : Type*} [Fintype n] (x y : n → ℍ[ℝ]) :
    quatVecInner x y = ∑ i : n, star (x i) * y i := by
  unfold quatVecInner
  rfl

@[simp] theorem quatVecInner_eq_dotProduct {n : Type*} [Fintype n] (x y : n → ℍ[ℝ]) :
    quatVecInner x y = star x ⬝ᵥ y := by
  unfold quatVecInner
  rfl

/-- Quaternion vector squared norm `x^* x = ∑ i, ‖x_i‖^2 ∈ ℝ`. -/
def quatVecNormSq {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) : ℝ :=
  (quatVecInner x x).re

theorem quatVecNormSq_def {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) :
    quatVecNormSq x = (quatVecInner x x).re := by
  unfold quatVecNormSq
  rfl

/-- Quaternion quadratic form `x^* A x ∈ ℍ[ℝ]`. -/
def quatQuadForm {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (x : n → ℍ[ℝ]) : ℍ[ℝ] :=
  quatVecInner x (A *ᵥ x)

theorem quatQuadForm_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    quatQuadForm A x = quatVecInner x (A *ᵥ x) := by
  unfold quatQuadForm
  rfl

@[simp] theorem quatQuadForm_eq_dotProduct {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ])
    (x : n → ℍ[ℝ]) : quatQuadForm A x = star x ⬝ᵥ (A *ᵥ x) := by
  unfold quatQuadForm quatVecInner
  rfl

/-- Dual quaternion quadratic form `x̂^* Â x̂ ∈ ℍ[ℝ[ε]]`. -/
def dualQuadForm {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) (x : n → ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] :=
  dualVecInner x (A *ᵥ x)

theorem dualQuadForm_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) (x : n → ℍ[ℝ[ε]]) :
    dualQuadForm A x = dualVecInner x (A *ᵥ x) := by
  unfold dualQuadForm
  rfl

private lemma quat_re_star_mul_self (q : ℍ[ℝ]) : (star q * q).re = Quaternion.normSq q := by
  simp [Quaternion.normSq_def']; ring

theorem quatVecNormSq_nonneg {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) : 0 ≤ quatVecNormSq x := by
  simp only [quatVecNormSq_def, quatVecInner_def, quat_re_finset_sum, quat_re_star_mul_self]
  exact Finset.sum_nonneg fun _ _ ↦ Quaternion.normSq_nonneg

theorem quatVecNormSq_pos_of_ne_zero {n : Type*} [Fintype n] {x : n → ℍ[ℝ]} (hx : x ≠ 0) :
    0 < quatVecNormSq x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  simp only [quatVecNormSq_def, quatVecInner_def, quat_re_finset_sum, quat_re_star_mul_self]
  exact Finset.sum_pos' (fun _ _ ↦ Quaternion.normSq_nonneg)
    ⟨i₀, Finset.mem_univ i₀,
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_eq_zero.not.mpr hi₀))⟩

theorem star_dualQuadForm {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) (x : n → ℍ[ℝ[ε]]) :
    star (dualQuadForm A x) = dualQuadForm Aᴴ x := by
  simp only [dualQuadForm_def, dualVecInner_def, Matrix.mulVec, dotProduct, star_sum,
    Finset.mul_sum, star_mul, star_star, Matrix.conjTranspose_apply, mul_assoc]
  rw [Finset.sum_comm]

theorem IsHermitian.star_dualQuadForm_eq_self {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    (x : n → ℍ[ℝ[ε]]) : star (dualQuadForm A x) = dualQuadForm A x := by
  rw [star_dualQuadForm, hA.eq]

theorem IsHermitian.ofDualNumber_dualQuadForm_re {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    (x : n → ℍ[ℝ[ε]]) : ((dualQuadForm A x).re : ℍ[ℝ[ε]]) = dualQuadForm A x := by
  obtain ⟨z, hz⟩ := (star_eq_self_iff_exists_dualNumber (dualQuadForm A x)).mp
    (IsHermitian.star_dualQuadForm_eq_self hA x)
  rw [hz]
  ext <;> simp

/-- Positive semi-definite dual quaternion Hermitian matrix (Section 2.4). -/
def IsDualQuatPSD {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) : Prop :=
  A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], (0 : ℝ[ε]) ≤ (dualQuadForm A x).re

theorem isDualQuatPSD_iff {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) :
    IsDualQuatPSD A ↔ A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], (0 : ℝ[ε]) ≤ (dualQuadForm A x).re :=
  Iff.rfl

/-- Positive definite dual quaternion Hermitian matrix (Section 2.4). -/
def IsDualQuatPD {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) : Prop :=
  A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], isAppreciableVec x →
    (0 : ℝ[ε]) < (dualQuadForm A x).re ∧ DualNumber.IsAppreciable (dualQuadForm A x).re

theorem isDualQuatPD_iff {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) :
    IsDualQuatPD A ↔ A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], isAppreciableVec x →
      (0 : ℝ[ε]) < (dualQuadForm A x).re ∧ DualNumber.IsAppreciable (dualQuadForm A x).re :=
  Iff.rfl

theorem IsDualQuatPD.toPSD {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]} (hA : IsDualQuatPD A) :
    IsDualQuatPSD A := by
  refine ⟨hA.1, fun x ↦ ?_⟩
  by_cases hx : isAppreciableVec x
  · exact le_of_lt (hA.2 x hx).1
  · rw [isAppreciableVec_iff_exists, not_exists] at hx
    have h0 : ∀ i : n, qPrimal (x i) = 0 := fun i ↦ not_ne_iff.mp (hx i)
    have hqf : (dualQuadForm A x).re = 0 := by
      ext
      · change (qPrimal (dualQuadForm A x)).re = 0
        simp [dualQuadForm_def, dualVecInner_def, Matrix.mulVec, dotProduct, qPrimal_finset_sum,
          qPrimal_mul, h0]
      · change (qDual (dualQuadForm A x)).re = 0
        simp [dualQuadForm_def, dualVecInner_def, Matrix.mulVec, dotProduct, qDual_finset_sum,
          qDual_mul, qPrimal_finset_sum, qPrimal_mul, h0]
    rw [hqf]

end MatrixBasics

/-! ### 2. Eigenvalues, eigenvectors, and Theorems `\ref{p3.0}` & `\ref{t3.2}` -/

section Eigenvalues

variable {n : Type*} [Fintype n]

/-- Right eigenpair `(λ̂, x̂)` of `Â`: `x̂` is appreciable and `Â x̂ = x̂ λ̂`. -/
def IsDualQuatRightEigenpair (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) : Prop :=
  Matrix.IsDualQuatRightEigenpair A x lam

theorem isDualQuatRightEigenpair_def (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) :
    IsDualQuatRightEigenpair A lam x ↔ Matrix.IsDualQuatRightEigenpair A x lam := Iff.rfl

@[simp] theorem isDualQuatRightEigenpair_iff (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) :
    IsDualQuatRightEigenpair A lam x ↔ isAppreciableVec x ∧ A *ᵥ x = fun i ↦ x i * lam := by
  rw [isDualQuatRightEigenpair_def, Matrix.isDualQuatRightEigenpair_def]
  refine and_congr ?_ Iff.rfl
  simp [isAppreciableVec_def, isAppreciable_iff, qPrimal_def, funext_iff]

/-- Right eigenvalue `λ̂ ∈ ℍ[ℝ[ε]]` of `Â`. -/
def IsDualQuatRightEigenvalue (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]]) : Prop :=
  ∃ x : n → ℍ[ℝ[ε]], IsDualQuatRightEigenpair A lam x

theorem isDualQuatRightEigenvalue_def (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]]) :
    IsDualQuatRightEigenvalue A lam ↔ ∃ x : n → ℍ[ℝ[ε]], IsDualQuatRightEigenpair A lam x :=
  Iff.rfl

/-- Left eigenpair `(λ̂, x̂)` of `Â`: `x̂` is appreciable and `Â x̂ = λ̂ x̂`. -/
def IsDualQuatLeftEigenpair (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) : Prop :=
  isAppreciableVec x ∧ A *ᵥ x = fun i ↦ lam * x i

theorem isDualQuatLeftEigenpair_def (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) :
    IsDualQuatLeftEigenpair A lam x ↔ isAppreciableVec x ∧ A *ᵥ x = fun i ↦ lam * x i := Iff.rfl

/-- Left eigenvalue `λ̂ ∈ ℍ[ℝ[ε]]` of `Â`. -/
def IsDualQuatLeftEigenvalue (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]]) : Prop :=
  ∃ x : n → ℍ[ℝ[ε]], IsDualQuatLeftEigenpair A lam x

theorem isDualQuatLeftEigenvalue_def (A : Matrix n n ℍ[ℝ[ε]]) (lam : ℍ[ℝ[ε]]) :
    IsDualQuatLeftEigenvalue A lam ↔ ∃ x : n → ℍ[ℝ[ε]], IsDualQuatLeftEigenpair A lam x :=
  Iff.rfl

/-- Dual-number eigenpair `(μ̂, x̂)` of `Â` (`μ̂ ∈ ℝ[ε]`). -/
def IsDualQuatEigenpair (A : Matrix n n ℍ[ℝ[ε]]) (mu : ℝ[ε])
    (x : n → ℍ[ℝ[ε]]) : Prop :=
  IsDualQuatRightEigenpair A (mu : ℍ[ℝ[ε]]) x

theorem isDualQuatEigenpair_def (A : Matrix n n ℍ[ℝ[ε]]) (mu : ℝ[ε]) (x : n → ℍ[ℝ[ε]]) :
    IsDualQuatEigenpair A mu x ↔ IsDualQuatRightEigenpair A (mu : ℍ[ℝ[ε]]) x := Iff.rfl

/-- Dual-number eigenvalue `μ̂ ∈ ℝ[ε]` of `Â`. -/
def IsDualQuatEigenvalue (A : Matrix n n ℍ[ℝ[ε]]) (mu : ℝ[ε]) : Prop :=
  IsDualQuatRightEigenvalue A (mu : ℍ[ℝ[ε]])

theorem isDualQuatEigenvalue_def (A : Matrix n n ℍ[ℝ[ε]]) (mu : ℝ[ε]) :
    IsDualQuatEigenvalue A mu ↔ IsDualQuatRightEigenvalue A (mu : ℍ[ℝ[ε]]) := Iff.rfl

/-- A dual number scalar `μ̂ ∈ ℝ[ε]` commutes with every dual quaternion `q̂ ∈ ℍ[ℝ[ε]]`. -/
private lemma coe_dualNumber_mul_comm (mu : ℝ[ε]) (q : ℍ[ℝ[ε]]) :
    (mu : ℍ[ℝ[ε]]) * q = q * (mu : ℍ[ℝ[ε]]) := Algebra.commutes mu q

theorem isDualQuatRightEigenpair_coe_dual_iff_left (A : Matrix n n ℍ[ℝ[ε]]) (mu : ℝ[ε])
    (x : n → ℍ[ℝ[ε]]) :
    IsDualQuatRightEigenpair A (mu : ℍ[ℝ[ε]]) x ↔
      IsDualQuatLeftEigenpair A (mu : ℍ[ℝ[ε]]) x := by
  simp [isDualQuatLeftEigenpair_def, coe_dualNumber_mul_comm]

private lemma isAppreciable_dualVecNormSq {x : n → ℍ[ℝ[ε]]} (hx : isAppreciableVec x) :
    isAppreciable (dualVecNormSq x : ℍ[ℝ[ε]]) := by
  rw [isAppreciable_iff, qPrimal_coe_dual]
  have hpos := (dualVecNormSq_pos_of_isAppreciableVec hx).2
  intro h0
  exact hpos (by simpa using congrArg QuaternionAlgebra.re h0)

/-- **Theorem `\ref{p3.0}` (Quadratic form identity)**: if `(λ̂, x̂)` is a right eigenpair of
`Â`, then `(x̂^* x̂) λ̂ = x̂^* Â x̂`. -/
theorem IsDualQuatRightEigenpair.dualVecNormSq_mul_eq_dualQuadForm
    {A : Matrix n n ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} {x : n → ℍ[ℝ[ε]]}
    (h : IsDualQuatRightEigenpair A lam x) :
    (dualVecNormSq x : ℍ[ℝ[ε]]) * lam = dualQuadForm A x := by
  obtain ⟨_, heig⟩ := (isDualQuatRightEigenpair_iff A lam x).mp h
  rw [ofDualNumber_dualVecNormSq]
  simp only [dualVecInner_def, dualQuadForm_def, heig, Finset.sum_mul, mul_assoc]

/-- **Theorem `\ref{p3.0}` (`\eqref{e5}`)**: Rayleigh quotient formula
`λ̂ = (x̂^* x̂)⁻¹ (x̂^* Â x̂)` for any right eigenpair `(λ̂, x̂)` of `Â`. -/
theorem IsDualQuatRightEigenpair.eq_rayleigh_quotient
    {A : Matrix n n ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} {x : n → ℍ[ℝ[ε]]}
    (h : IsDualQuatRightEigenpair A lam x) :
    lam = dualQuatInv (dualVecNormSq x : ℍ[ℝ[ε]]) * dualQuadForm A x := by
  have happ := isAppreciable_dualVecNormSq ((isDualQuatRightEigenpair_iff A lam x).mp h).1
  rw [← h.dualVecNormSq_mul_eq_dualQuadForm, ← mul_assoc, dualQuatInv_mul_self happ, one_mul]

/-- **Theorem `\ref{p3.0}` (`\eqref{e3}`)**: the standard part `(λ, x)` of a right eigenpair
`(λ̂, x̂)` of `Â` is a right eigenpair of the standard part `A = quatDualFst Â`. -/
theorem IsDualQuatRightEigenpair.primal_rightEigenpair
    {A : Matrix n n ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} {x : n → ℍ[ℝ[ε]]}
    (h : IsDualQuatRightEigenpair A lam x) :
    Matrix.IsRightEigenpair (Matrix.quatDualFst A) (fun i ↦ qPrimal (x i)) (qPrimal lam) := by
  obtain ⟨hx_app, heig⟩ := (isDualQuatRightEigenpair_iff A lam x).mp h
  obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_iff_exists x).mp hx_app
  rw [Matrix.isRightEigenpair_iff]
  refine ⟨fun h0 ↦ hi₀ (congrFun h0 i₀), funext fun i ↦ ?_⟩
  have hi := congrArg qPrimal (congrFun heig i)
  simp only [Matrix.mulVec, dotProduct, qPrimal_finset_sum, qPrimal_mul] at hi
  simp only [Matrix.mulVec, dotProduct, Matrix.quatDualFst_apply]
  exact hi

/-- **Theorem `\ref{p3.0}` (`\eqref{e6}`)**: Rayleigh quotient formula
`λ = (x^* A x) / (x^* x)` for the standard part of a right eigenpair. -/
theorem IsDualQuatRightEigenpair.primal_eq_rayleigh_quotient
    {A : Matrix n n ℍ[ℝ[ε]]} {lam : ℍ[ℝ[ε]]} {x : n → ℍ[ℝ[ε]]}
    (h : IsDualQuatRightEigenpair A lam x) :
    qPrimal lam = ((quatVecNormSq (fun i ↦ qPrimal (x i)) : ℝ) : ℍ[ℝ])⁻¹ *
      quatQuadForm (Matrix.quatDualFst A) (fun i ↦ qPrimal (x i)) := by
  obtain ⟨hp_ne, hp_eq⟩ := (Matrix.isRightEigenpair_iff _ _ _).mp h.primal_rightEigenpair
  have hnorm_pos := quatVecNormSq_pos_of_ne_zero hp_ne
  have hnorm_coe : ((quatVecNormSq (fun i ↦ qPrimal (x i)) : ℝ) : ℍ[ℝ]) =
      quatVecInner (fun i ↦ qPrimal (x i)) (fun i ↦ qPrimal (x i)) := by
    have hsum_eq : ∑ i : n, star (qPrimal (x i)) * qPrimal (x i) =
        ∑ i : n, ((star (qPrimal (x i)) * qPrimal (x i)).re : ℍ[ℝ]) :=
      Finset.sum_congr rfl fun i _ ↦ by ext <;> simp <;> linarith
    have hcoe_sum : ∀ (s : Finset n) (f : n → ℝ),
        ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [quatVecNormSq_def, quatVecInner_def, quat_re_finset_sum, hsum_eq, hcoe_sum]
  have hqf : ((quatVecNormSq (fun i ↦ qPrimal (x i)) : ℝ) : ℍ[ℝ]) * qPrimal lam =
      quatQuadForm (Matrix.quatDualFst A) (fun i ↦ qPrimal (x i)) := by
    rw [hnorm_coe]
    simp only [quatVecInner_def, quatQuadForm_def, hp_eq, Finset.sum_mul, mul_assoc]
  rw [← hqf, ← mul_assoc, ← Quaternion.coe_inv, ← Quaternion.coe_mul,
    inv_mul_cancel₀ (ne_of_gt hnorm_pos), Quaternion.coe_one, one_mul]

/-- **Theorem `\ref{t3.2}` (Part 1)**: every right eigenvalue `λ̂` of a Hermitian dual
quaternion matrix `Â` is a dual number (`λ̂ = (lam.re : ℍ[ℝ[ε]])`), hence an eigenvalue of
`Â`, and its standard part is a right eigenvalue of `quatDualFst Â`. -/
theorem IsHermitian.rightEigenvalue_is_dualNumber {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    {lam : ℍ[ℝ[ε]]} {x : n → ℍ[ℝ[ε]]} (h : IsDualQuatRightEigenpair A lam x) :
    lam = (lam.re : ℍ[ℝ[ε]]) ∧
      IsDualQuatEigenpair A lam.re x ∧
      Matrix.IsRightEigenpair (Matrix.quatDualFst A) (fun i ↦ qPrimal (x i))
        (lam.re.fst : ℍ[ℝ]) := by
  have hmul := h.dualVecNormSq_mul_eq_dualQuadForm
  have hstar : star ((dualVecNormSq x : ℍ[ℝ[ε]]) * lam) = (dualVecNormSq x : ℍ[ℝ[ε]]) * lam := by
    rw [hmul, IsHermitian.star_dualQuadForm_eq_self hA x]
  have hstar_coe : star (dualVecNormSq x : ℍ[ℝ[ε]]) = (dualVecNormSq x : ℍ[ℝ[ε]]) := by
    apply dqExt <;> simp
  rw [star_mul, hstar_coe, coe_dualNumber_mul_comm,
    ← coe_dualNumber_mul_comm (dualVecNormSq x) (star lam),
    ← coe_dualNumber_mul_comm (dualVecNormSq x) lam] at hstar
  have happ := isAppreciable_dualVecNormSq ((isDualQuatRightEigenpair_iff A lam x).mp h).1
  have hstar_lam : star lam = lam := by
    calc star lam
        = (dualQuatInv (dualVecNormSq x : ℍ[ℝ[ε]]) * (dualVecNormSq x : ℍ[ℝ[ε]])) * star lam := by
            rw [dualQuatInv_mul_self happ, one_mul]
      _ = dualQuatInv (dualVecNormSq x : ℍ[ℝ[ε]]) * ((dualVecNormSq x : ℍ[ℝ[ε]]) * lam) := by
            rw [mul_assoc, hstar]
      _ = lam := by rw [← mul_assoc, dualQuatInv_mul_self happ, one_mul]
  obtain ⟨mu, hmu⟩ := (star_eq_self_iff_exists_dualNumber lam).mp hstar_lam
  have hmu_eq : lam.re = mu := by ext <;> simp [hmu]
  have hlam_eq : lam = (lam.re : ℍ[ℝ[ε]]) := by rw [hmu_eq, hmu]
  have heig : IsDualQuatEigenpair A lam.re x := by
    rw [isDualQuatEigenpair_def, ← hlam_eq]; exact h
  have hp := heig.primal_rightEigenpair
  rw [qPrimal_coe_dual] at hp
  exact ⟨hlam_eq, heig, hp⟩

/-- **Theorem `\ref{t3.2}` (Part 2, `\eqref{e7}`)**: if `(μ̂, x̂)` is an eigenpair of a
Hermitian dual quaternion matrix `Â = A + A_d ε` (`μ̂ = μ + μ_d ε`, `x̂ = x + x_d ε`), then
`μ_d = (x^* A_d x).re / (x^* x)`. -/
theorem IsDualQuatEigenpair.dualPart_eq_rayleigh {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    {mu : ℝ[ε]} {x : n → ℍ[ℝ[ε]]} (h : IsDualQuatEigenpair A mu x) :
    mu.snd = (quatQuadForm (Matrix.quatDualSnd A) (fun i ↦ qPrimal (x i))).re /
      quatVecNormSq (fun i ↦ qPrimal (x i)) := by
  let x₀ : n → ℍ[ℝ] := fun i ↦ qPrimal (x i)
  let x₁ : n → ℍ[ℝ] := fun i ↦ qDual (x i)
  let A₀ : Matrix n n ℍ[ℝ] := Matrix.quatDualFst A
  let A₁ : Matrix n n ℍ[ℝ] := Matrix.quatDualSnd A
  have hA₀ : A₀.IsHermitian := (isHermitian_iff_quatDualFst_and_quatDualSnd A).mp hA |>.1
  obtain ⟨hp_ne, hp_eq⟩ := (Matrix.isRightEigenpair_iff _ _ _).mp h.primal_rightEigenpair
  have hAx₀ : ∀ i : n, (A₀ *ᵥ x₀) i = mu.fst • x₀ i := fun i ↦ by
    simpa [x₀, A₀, Quaternion.mul_coe_eq_smul] using congrFun hp_eq i
  have hmul_snd : (dualQuadForm A x).re.snd =
      (dualVecNormSq x).fst * mu.snd + (dualVecNormSq x).snd * mu.fst := by
    have h1 := congrArg (fun q : ℍ[ℝ[ε]] ↦ q.re.snd) h.dualVecNormSq_mul_eq_dualQuadForm
    have h2 : ((dualVecNormSq x : ℍ[ℝ[ε]]) * (mu : ℍ[ℝ[ε]])).re.snd =
        (dualVecNormSq x).fst * mu.snd + (dualVecNormSq x).snd * mu.fst := by
      change (qDual ((dualVecNormSq x : ℍ[ℝ[ε]]) * (mu : ℍ[ℝ[ε]]))).re = _
      simp [qDual_mul]
    exact (h2 ▸ h1).symm
  have hnorm_fst : (dualVecNormSq x).fst = quatVecNormSq x₀ := by
    simp only [dualVecNormSq_def, dualVecInner_def, quatVecNormSq_def, quatVecInner_def,
      dq_re_finset_sum, fst_sum, quat_re_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (qPrimal (star (x i) * x i)).re = _
    rw [qPrimal_mul, qPrimal_star]
  have hnorm_snd : (dualVecNormSq x).snd =
      ∑ i : n, (star (x₀ i) * x₁ i + star (x₁ i) * x₀ i).re := by
    simp only [dualVecNormSq_def, dualVecInner_def, dq_re_finset_sum, snd_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (qDual (star (x i) * x i)).re = _
    rw [qDual_mul, qPrimal_star, qDual_star]
  have hcross1 : (∑ i : n, ∑ j : n, (star (x₀ i) * A₀ i j * x₁ j).re) =
      mu.fst * ∑ i : n, (star (x₀ i) * x₁ i).re := by
    have hrew : ∀ i j : n, (star (x₀ i) * A₀ i j * x₁ j).re =
        (star (A₀ j i * x₀ i) * x₁ j).re := fun i j ↦ by
      have hij : star (A₀ i j) = A₀ j i := congr_fun₂ hA₀.eq j i
      rw [← hij, star_mul, star_star]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    simp_rw [← quat_re_finset_sum, ← Finset.sum_mul]
    have hsum : ∀ j : n, ∑ i : n, star (A₀ j i * x₀ i) = star ((A₀ *ᵥ x₀) j) := fun j ↦ by
      simp [Matrix.mulVec, dotProduct, star_sum]
    simp_rw [hsum, hAx₀]
    rw [quat_re_finset_sum, quat_re_finset_sum]
    simp only [QuaternionAlgebra.star_smul, smul_mul_assoc, QuaternionAlgebra.re_smul,
      smul_eq_mul, ← Finset.mul_sum]
  have hcross2 : (∑ i : n, ∑ j : n, (star (x₁ i) * A₀ i j * x₀ j).re) =
      mu.fst * ∑ i : n, (star (x₁ i) * x₀ i).re := by
    simp_rw [fun i j ↦ mul_assoc (star (x₁ i)) (A₀ i j) (x₀ j),
      ← quat_re_finset_sum, ← Finset.mul_sum]
    have hsum : ∀ i : n, ∑ j : n, A₀ i j * x₀ j = (A₀ *ᵥ x₀) i := fun _ ↦ rfl
    simp_rw [hsum, hAx₀]
    rw [quat_re_finset_sum, quat_re_finset_sum]
    simp only [mul_smul_comm, QuaternionAlgebra.re_smul, smul_eq_mul, ← Finset.mul_sum]
  have hqf_snd : (dualQuadForm A x).re.snd =
      (quatQuadForm A₁ x₀).re + (dualVecNormSq x).snd * mu.fst := by
    simp only [dualQuadForm_def, dualVecInner_def, Matrix.mulVec, dotProduct, Finset.mul_sum,
      dq_re_finset_sum, snd_sum]
    have hterm : ∀ i j : n,
        (star (x i) * (A i j * x j)).re.snd =
        (star (x₀ i) * A₀ i j * x₁ j).re + (star (x₁ i) * A₀ i j * x₀ j).re +
          (star (x₀ i) * A₁ i j * x₀ j).re := fun i j ↦ by
      have h1 : (star (x i) * (A i j * x j)).re.snd =
          (qDual (star (x i) * (A i j * x j))).re := rfl
      have hA₀_ij : qPrimal (A i j) = A₀ i j := (Matrix.quatDualFst_apply A i j).symm
      have hA₁_ij : qDual (A i j) = A₁ i j := (Matrix.quatDualSnd_apply A i j).symm
      rw [h1, qDual_mul, qPrimal_mul, qDual_mul, qPrimal_star, qDual_star, hA₀_ij, hA₁_ij]
      change (star (x₀ i) * (A₀ i j * x₁ j + A₁ i j * x₀ j) +
        star (x₁ i) * (A₀ i j * x₀ j)).re = _
      simp only [mul_add, QuaternionAlgebra.re_add, mul_assoc]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [hcross1, hcross2, hnorm_snd]
    have hqA1 : (quatQuadForm A₁ x₀).re =
        ∑ i : n, ∑ j : n, (star (x₀ i) * A₁ i j * x₀ j).re := by
      simp only [quatQuadForm_def, quatVecInner_def, Matrix.mulVec, dotProduct, Finset.mul_sum,
        quat_re_finset_sum, mul_assoc]
    rw [hqA1, Finset.mul_sum]
    simp only [QuaternionAlgebra.re_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hqf_snd, hnorm_fst] at hmul_snd
  exact (eq_div_iff (ne_of_gt (quatVecNormSq_pos_of_ne_zero hp_ne))).mpr (by linarith)

/-- **Theorem `\ref{t3.2}` (Part 3)**: an eigenvalue of a PSD Hermitian matrix `Â` is a
nonnegative dual number, and `quatDualFst Â` is quaternion PSD. -/
theorem IsDualQuatPSD.eigenvalue_nonneg {A : Matrix n n ℍ[ℝ[ε]]} (hA : IsDualQuatPSD A)
    {mu : ℝ[ε]} (h : IsDualQuatEigenvalue A mu) :
    (0 : ℝ[ε]) ≤ mu ∧ (Matrix.quatDualFst A).PosSemidef := by
  obtain ⟨x, hx⟩ := h
  refine ⟨?_, ?_⟩
  · have hqf := hA.2 x
    have hmul : (dualQuadForm A x).re = dualVecNormSq x * mu := by
      simpa using (congrArg QuaternionAlgebra.re hx.dualVecNormSq_mul_eq_dualQuadForm).symm
    rw [hmul] at hqf
    obtain ⟨hpos, happ⟩ := dualVecNormSq_pos_of_isAppreciableVec
      ((isDualQuatRightEigenpair_iff A (mu : ℍ[ℝ[ε]]) x).mp hx).1
    have hp1 : 0 < (dualVecNormSq x).fst := by
      rcases DualNumber.pos_iff.mp hpos with h1 | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 (DualNumber.isAppreciable_iff.mp happ)
    rw [DualNumber.nonneg_iff] at hqf ⊢
    rcases hqf with h1 | ⟨h1, h2⟩
    · rw [TrivSqZeroExt.fst_mul] at h1
      exact Or.inl ((mul_pos_iff_of_pos_left hp1).mp h1)
    · rw [TrivSqZeroExt.fst_mul] at h1
      have h2' : 0 ≤ (dualVecNormSq x).fst * mu.snd + (dualVecNormSq x).snd * mu.fst := by
        simpa [TrivSqZeroExt.snd_mul, add_comm] using h2
      have hmu1 : mu.fst = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hp1)
      rw [hmu1, mul_zero, add_zero] at h2'
      exact Or.inr ⟨hmu1, nonneg_of_mul_nonneg_right h2' hp1⟩
  · have hA₀ : (Matrix.quatDualFst A).IsHermitian :=
      (isHermitian_iff_quatDualFst_and_quatDualSnd A).mp hA.1 |>.1
    refine hA₀.posSemidef_iff_re_dotProduct_mulVec_nonneg.mpr fun y ↦ ?_
    let y_hat : n → ℍ[ℝ[ε]] := fun i ↦ ofQuat (y i)
    have hqf := DualNumber.nonneg_iff.mp (hA.2 y_hat)
    have hfst : (dualQuadForm A y_hat).re.fst =
        (star y ⬝ᵥ (Matrix.quatDualFst A *ᵥ y)).re := by
      rw [← quatQuadForm_eq_dotProduct]
      simp only [dualQuadForm_def, quatQuadForm_def, dualVecInner_def, quatVecInner_def,
        Matrix.mulVec, dotProduct, Finset.mul_sum, dq_re_finset_sum, fst_sum, quat_re_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change (qPrimal (star (y_hat i) * (A i j * y_hat j))).re = _
      rw [qPrimal_mul, qPrimal_mul, qPrimal_star]
      simp [y_hat]; rfl
    rcases hqf with h1 | ⟨h1, _⟩ <;> linarith

/-- **Theorem `\ref{t3.2}` (Part 4)**: an eigenvalue of a PD Hermitian matrix `Â` is an
appreciable positive dual number, and `quatDualFst Â` is quaternion PD. -/
theorem IsDualQuatPD.eigenvalue_pos {A : Matrix n n ℍ[ℝ[ε]]} (hA : IsDualQuatPD A)
    {mu : ℝ[ε]} (h : IsDualQuatEigenvalue A mu) :
    ((0 : ℝ[ε]) < mu ∧ DualNumber.IsAppreciable mu) ∧ (Matrix.quatDualFst A).PosDef := by
  obtain ⟨x, hx⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨hqf_pos, hqf_app⟩ := hA.2 x ((isDualQuatRightEigenpair_iff A (mu : ℍ[ℝ[ε]]) x).mp hx).1
    have hmul : (dualQuadForm A x).re = dualVecNormSq x * mu := by
      simpa using (congrArg QuaternionAlgebra.re hx.dualVecNormSq_mul_eq_dualQuadForm).symm
    rw [hmul] at hqf_pos hqf_app
    have hpos := (dualVecNormSq_pos_of_isAppreciableVec
      ((isDualQuatRightEigenpair_iff A (mu : ℍ[ℝ[ε]]) x).mp hx).1).2
    have hfst_ne : (dualVecNormSq x).fst * mu.fst ≠ 0 := by
      simpa [DualNumber.isAppreciable_iff, TrivSqZeroExt.fst_mul] using hqf_app
    have hmu_fst_ne : mu.fst ≠ 0 := right_ne_zero_of_mul hfst_ne
    rcases DualNumber.pos_iff.mp hqf_pos with h1 | ⟨h1, _⟩
    · rw [TrivSqZeroExt.fst_mul] at h1
      have hnorm_pos : 0 < (dualVecNormSq x).fst := by
        rcases DualNumber.nonneg_iff.mp (dualVecNormSq_nonneg x) with ha | ⟨ha, _⟩
        · exact ha
        · exact absurd ha (DualNumber.isAppreciable_iff.mp hpos)
      have hmu_pos : 0 < mu.fst := (mul_pos_iff_of_pos_left hnorm_pos).mp h1
      exact ⟨DualNumber.lt_of_fst_lt hmu_pos, DualNumber.isAppreciable_iff.mpr hmu_fst_ne⟩
    · rw [TrivSqZeroExt.fst_mul] at h1
      exact absurd h1 hfst_ne
  · have hA₀ : (Matrix.quatDualFst A).IsHermitian :=
      (isHermitian_iff_quatDualFst_and_quatDualSnd A).mp hA.1 |>.1
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hA₀ ?_
    intro y hy
    rw [hA₀.star_dotProduct_mulVec_eq_coe_re y, Quaternion.zero_lt_real]
    let y_hat : n → ℍ[ℝ[ε]] := fun i ↦ ofQuat (y i)
    have hy_app : isAppreciableVec y_hat := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
      exact (isAppreciableVec_iff_exists y_hat).mpr ⟨i₀, by simpa [y_hat] using hi₀⟩
    obtain ⟨hqf_pos, hqf_app⟩ := hA.2 y_hat hy_app
    have hfst : (dualQuadForm A y_hat).re.fst =
        (star y ⬝ᵥ (Matrix.quatDualFst A *ᵥ y)).re := by
      rw [← quatQuadForm_eq_dotProduct]
      simp only [dualQuadForm_def, quatQuadForm_def, dualVecInner_def, quatVecInner_def,
        Matrix.mulVec, dotProduct, Finset.mul_sum, dq_re_finset_sum, fst_sum, quat_re_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change (qPrimal (star (y_hat i) * (A i j * y_hat j))).re = _
      rw [qPrimal_mul, qPrimal_mul, qPrimal_star]
      simp [y_hat]; rfl
    rcases DualNumber.pos_iff.mp hqf_pos with h1 | ⟨h1, _⟩
    · linarith
    · exact absurd h1 (DualNumber.isAppreciable_iff.mp hqf_app)

end Eigenvalues

/-! ### 3. Unitary diagonalization (`\ref{t4.1}`), completeness (`\ref{t2.4}`), and PD witness -/

section SpectralDecomposition

private lemma dualQuadForm_re_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ[ε]]} {sigma : n → ℝ[ε]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])))
    (x : n → ℍ[ℝ[ε]]) :
    (dualQuadForm A x).re = ∑ i : n, sigma i * (star ((Uᴴ *ᵥ x) i) * (Uᴴ *ᵥ x) i).re := by
  let y : n → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
  have hUhU : Uᴴ * U = 1 := unitary_conj_mul hU
  have hU_mul_h : U * Uᴴ = 1 := unitary_mul_conj hU
  have hx_eq : x = U *ᵥ y := by rw [Matrix.mulVec_mulVec, hU_mul_h, Matrix.one_mulVec]
  have hA_eq : A = U * Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) * Uᴴ := by
    calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU_mul_h, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) * Uᴴ := by rw [hdiag]
  have hAx : A *ᵥ x = U *ᵥ (Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) *ᵥ y) := by
    rw [hA_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hqf_eq : dualQuadForm A x = ∑ i : n, star (y i) * (sigma i : ℍ[ℝ[ε]]) * y i := by
    rw [dualQuadForm_def]
    nth_rw 1 [hx_eq]
    rw [hAx]
    have h2 : dualVecInner (U *ᵥ y)
        (U *ᵥ (Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) *ᵥ y)) =
        dualVecInner y (Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) *ᵥ y) := by
      simp only [dualVecInner_def, Matrix.mulVec, dotProduct, star_sum, star_mul,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      have hsum_kl : ∑ l : n, ∑ i : n, ∑ m : n,
          star (y m) * (star (U i m) * (U i j *
            (Matrix.diagonal (fun r ↦ (sigma r : ℍ[ℝ[ε]])) j l * y l))) =
          ∑ l : n, ∑ m : n,
            star (y m) * ((Uᴴ * U) m j) *
              (Matrix.diagonal (fun r ↦ (sigma r : ℍ[ℝ[ε]])) j l * y l) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
          Finset.sum_mul, mul_assoc]
      rw [hsum_kl, hUhU]
      simp [Matrix.one_apply]
    rw [h2]
    simp [dualVecInner_def, Matrix.mulVec_diagonal, mul_assoc]
  rw [hqf_eq, dq_re_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← coe_dualNumber_mul_comm (sigma i) (star (y i)), mul_assoc,
    Quaternion.coe_mul_eq_smul, QuaternionAlgebra.re_smul, smul_eq_mul]

/-- **Theorem `\ref{t4.1}` (Unitary diagonalization of Hermitian dual quaternion matrices)**:
for every Hermitian `Â : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]`, there exist a unitary matrix
`U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])` and antitone dual numbers `σ : Fin n → ℝ[ε]`
such that `U^* Â U = diag(σ_1, ..., σ_n)` (`\eqref{eee1}`) and each column of `U` is an
eigenvector of `Â` (`\eqref{eee2}`). -/
theorem IsHermitian.exists_unitary_diag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) (sigma : Fin n → ℝ[ε]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      Uᴴ * A * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) ∧
      (∀ j : Fin n, IsDualQuatEigenpair A (sigma j) (fun i ↦ U i j)) ∧
      Antitone sigma ∧
      Antitone (fun i ↦ (sigma i).fst) ∧
      (∀ i j : Fin n, i ≤ j → (sigma i).fst = (sigma j).fst → (sigma j).snd ≤ (sigma i).snd) := by
  obtain ⟨U, sigma, hU, hanti, hdiag⟩ :=
    hA.exists_unitary_conjTranspose_mul_mul_eq_diagonal_quatDual
  refine ⟨U, sigma, hU, hdiag, ?_, hanti, fun _ _ hij ↦ DualNumber.fst_mono (hanti hij), ?_⟩
  · intro j
    exact Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal hU hdiag j
  · intro i j hij heq
    rcases DualNumber.le_def.mp (hanti hij) with hlt | ⟨_, hsnd⟩
    · exact absurd heq (ne_of_gt hlt)
    · exact hsnd

/-- **Theorem `\ref{t4.1}` (Uniqueness of the sorted diagonal form `\hat\Sigma`)**: any two
unitary diagonalizations `(U₁, σ₁)` and `(U₂, σ₂)` of a Hermitian matrix `Â` whose eigenvalues
are sorted in descending lexicographic order have `σ₁ = σ₂`. -/
theorem IsHermitian.unitary_diag_sigma_unique {n : ℕ}
    {A U₁ U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} {sigma₁ sigma₂ : Fin n → ℝ[ε]}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hdiag₁ : U₁ᴴ * A * U₁ = Matrix.diagonal (fun i ↦ (sigma₁ i : ℍ[ℝ[ε]])))
    (hanti₁_fst : Antitone (fun i ↦ (sigma₁ i).fst))
    (hanti₁_snd : ∀ i j : Fin n, i ≤ j → (sigma₁ i).fst = (sigma₁ j).fst →
      (sigma₁ j).snd ≤ (sigma₁ i).snd)
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hdiag₂ : U₂ᴴ * A * U₂ = Matrix.diagonal (fun i ↦ (sigma₂ i : ℍ[ℝ[ε]])))
    (hanti₂_fst : Antitone (fun i ↦ (sigma₂ i).fst))
    (hanti₂_snd : ∀ i j : Fin n, i ≤ j → (sigma₂ i).fst = (sigma₂ j).fst →
      (sigma₂ j).snd ≤ (sigma₂ i).snd) :
    sigma₁ = sigma₂ := by
  have hanti₁ : Antitone sigma₁ := fun i j hij ↦ by
    rw [DualNumber.le_def]
    rcases lt_or_eq_of_le (hanti₁_fst hij) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hanti₁_snd i j hij heq.symm⟩
  have hanti₂ : Antitone sigma₂ := fun i j hij ↦ by
    rw [DualNumber.le_def]
    rcases lt_or_eq_of_le (hanti₂_fst hij) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hanti₂_snd i j hij heq.symm⟩
  have hA₁ : A = U₁ * Matrix.diagonal (fun i ↦ (sigma₁ i : ℍ[ℝ[ε]])) * U₁ᴴ := by
    calc A = (U₁ * U₁ᴴ) * A * (U₁ * U₁ᴴ) := by
          rw [unitary_mul_conj hU₁, Matrix.one_mul, Matrix.mul_one]
      _ = U₁ * (U₁ᴴ * A * U₁) * U₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = U₁ * Matrix.diagonal (fun i ↦ (sigma₁ i : ℍ[ℝ[ε]])) * U₁ᴴ := by rw [hdiag₁]
  have hA₂ : A = U₂ * Matrix.diagonal (fun i ↦ (sigma₂ i : ℍ[ℝ[ε]])) * U₂ᴴ := by
    calc A = (U₂ * U₂ᴴ) * A * (U₂ * U₂ᴴ) := by
          rw [unitary_mul_conj hU₂, Matrix.one_mul, Matrix.mul_one]
      _ = U₂ * (U₂ᴴ * A * U₂) * U₂ᴴ := by simp only [Matrix.mul_assoc]
      _ = U₂ * Matrix.diagonal (fun i ↦ (sigma₂ i : ℍ[ℝ[ε]])) * U₂ᴴ := by rw [hdiag₂]
  exact Matrix.eq_of_unitary_diagonal_quatDual hU₁ hU₂ hanti₁ hanti₂ (hA₁.symm.trans hA₂)

/-- **Theorem `\ref{t4.1}` (Standard-part unitary diagonalization and eigenvalue multiplicities)**:
if `Uᴴ * Â * U = diag(σ_1, ..., σ_n)` with `U` unitary and `σ_i ∈ ℝ[ε]`, then the standard part
`quatDualFst U` is a unitary quaternion matrix satisfying
`(quatDualFst U)ᴴ * quatDualFst Â * quatDualFst U = diag(σ_{1,0}, ..., σ_{n,0})`, displaying
the repeated standard-part eigenvalues `σ_{i,0}` with their algebraic multiplicities `k_i`. -/
theorem IsHermitian.primal_unitary_diag_of_dual_unitary_diag
    {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ[ε]]} {sigma : n → ℝ[ε]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]]))) :
    Matrix.quatDualFst U ∈ unitary (Matrix n n ℍ[ℝ]) ∧
      (Matrix.quatDualFst U)ᴴ * Matrix.quatDualFst A * Matrix.quatDualFst U =
        Matrix.diagonal (fun i ↦ ((sigma i).fst : ℍ[ℝ])) := by
  refine ⟨(Matrix.mem_unitary_quatDual_iff U).mp hU |>.1, ?_⟩
  simpa only [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose,
    Matrix.quatDualFst_diagonal] using congrArg Matrix.quatDualFst hdiag

/-- **Theorem `\ref{t4.1}` (Block-partition spectral form `\eqref{eee1}`–`\eqref{eee2}`)**:
for every Hermitian `Â : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]`, there exist a unitary matrix
`U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])`, `r` strictly decreasing real eigenvalues
`λ_1 > λ_2 > ... > λ_r` with multiplicities `k_1, ..., k_r > 0` (`∑ i, k_i = n`), antitone dual
parts `λ_{i,1} ≥ ... ≥ λ_{i,k_i}`, and an order-preserving block equivalence
`e : (Σ i : Fin r, Fin (k i)) ≃ Fin n` such that
`U^* Â U = diag(λ_1 + λ_{1,1} ε, ..., λ_r + λ_{r,k_r} ε)` (`\eqref{eee1}`), each column
`U_{·, e ⟨i, j⟩}` is an eigenvector of `Â` with eigenvalue `λ_i + λ_{i,j} ε` (`\eqref{eee2}`),
and `(quatDualFst U)^* (quatDualFst Â) (quatDualFst U)` is block-diagonal with entries `λ_i`. -/
theorem IsHermitian.exists_unitary_block_eigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) (r : ℕ) (k : Fin r → ℕ)
      (lam : Fin r → ℝ) (lam_d : (i : Fin r) → Fin (k i) → ℝ)
      (e : (Σ i : Fin r, Fin (k i)) ≃ Fin n),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      (∀ i, 0 < k i) ∧
      (∑ i, k i = n) ∧
      StrictAnti lam ∧
      (∀ i, Antitone (lam_d i)) ∧
      Uᴴ * A * U = Matrix.diagonal (fun m ↦
        ((inl (lam (e.symm m).1) + inr (lam_d (e.symm m).1 (e.symm m).2) : ℝ[ε]) :
          ℍ[ℝ[ε]])) ∧
      (∀ i j, IsDualQuatEigenpair A (inl (lam i) + inr (lam_d i j))
        (fun m ↦ U m (e ⟨i, j⟩))) ∧
      (Matrix.quatDualFst U)ᴴ * Matrix.quatDualFst A * Matrix.quatDualFst U =
        Matrix.diagonal (fun m ↦ (lam (e.symm m).1 : ℍ[ℝ])) ∧
      (∀ p q : Σ i : Fin r, Fin (k i),
        e p ≤ e q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) ≤ q.2)) := by
  obtain ⟨U, sigma, hU, hdiag, heig, _, hanti_fst, hanti_snd⟩ :=
    IsHermitian.exists_unitary_diag hA
  let f : Fin n → ℝ := fun i ↦ -(sigma i).fst
  have hf : Monotone f := fun _ _ hij ↦ neg_le_neg (hanti_fst hij)
  obtain ⟨r, k, vals, hk_pos, hk_sum, hvals, e, he_ord, he_val⟩ :=
    Fin.exists_monotone_blockPartition hf
  let lam : Fin r → ℝ := fun i ↦ -vals i
  let lam_d : (i : Fin r) → Fin (k i) → ℝ := fun i j ↦ (sigma (e ⟨i, j⟩)).snd
  have hfst_ij : ∀ (i : Fin r) (j : Fin (k i)), (sigma (e ⟨i, j⟩)).fst = lam i := by
    intro i j
    have hij := he_val ⟨i, j⟩
    dsimp only [f] at hij
    linarith
  have hsigma_ij : ∀ (i : Fin r) (j : Fin (k i)),
      sigma (e ⟨i, j⟩) = inl (lam i) + inr (lam_d i j) := by
    intro i j
    ext <;> simp [hfst_ij i j, lam_d]
  have hsigma_m : ∀ m : Fin n,
      sigma m = inl (lam (e.symm m).1) + inr (lam_d (e.symm m).1 (e.symm m).2) := by
    intro m
    have hm : sigma m = sigma (e ⟨(e.symm m).1, (e.symm m).2⟩) := by simp
    rw [hm, hsigma_ij]
  have hdiag' : Uᴴ * A * U = Matrix.diagonal (fun m ↦
      ((inl (lam (e.symm m).1) + inr (lam_d (e.symm m).1 (e.symm m).2) : ℝ[ε]) :
        ℍ[ℝ[ε]])) := by
    simpa only [hsigma_m] using hdiag
  refine ⟨U, r, k, lam, lam_d, e, hU, hk_pos, hk_sum,
    fun _ _ hij ↦ neg_lt_neg (hvals hij), ?_, hdiag', ?_, ?_, he_ord⟩
  · intro i j₁ j₂ hij
    have hle : e ⟨i, j₁⟩ ≤ e ⟨i, j₂⟩ :=
      (he_ord ⟨i, j₁⟩ ⟨i, j₂⟩).mpr (Or.inr ⟨rfl, hij⟩)
    exact hanti_snd (e ⟨i, j₁⟩) (e ⟨i, j₂⟩) hle ((hfst_ij i j₁).trans (hfst_ij i j₂).symm)
  · intro i j
    simpa only [hsigma_ij i j] using heig (e ⟨i, j⟩)
  · simpa using (IsHermitian.primal_unitary_diag_of_dual_unitary_diag hU hdiag').2

/-- General-index-type unitary diagonalization for Hermitian dual quaternion matrices on any
`[Fintype n] [DecidableEq n]`. -/
theorem IsHermitian.exists_unitary_diag_fintype {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℍ[ℝ[ε]]) (sigma : n → ℝ[ε]),
      U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) ∧
      Uᴴ * A * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) ∧
      ∀ j : n, IsDualQuatEigenpair A (sigma j) (fun i ↦ U i j) := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ[ε]] := Matrix.reindex e e A
  have hA' : A'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, hA.eq]
  obtain ⟨U', sigma', hU', hdiag', _⟩ := IsHermitian.exists_unitary_diag hA'
  let U : Matrix n n ℍ[ℝ[ε]] := Matrix.reindex e.symm e.symm U'
  let sigma : n → ℝ[ε] := sigma' ∘ e
  have hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    refine ⟨?_, ?_⟩
    · calc Uᴴ * U
          = Matrix.reindex e.symm e.symm U'ᴴ * Matrix.reindex e.symm e.symm U' := by
              simp [U]
        _ = Matrix.reindex e.symm e.symm (U'ᴴ * U') := by
              simp only [Matrix.reindex_apply, Equiv.symm_symm]
              exact Matrix.submatrix_mul_equiv U'ᴴ U' e e e
        _ = 1 := by
              rw [unitary_conj_mul hU', Matrix.reindex_apply, Equiv.symm_symm]
              exact Matrix.submatrix_one_equiv e
    · calc U * Uᴴ
          = Matrix.reindex e.symm e.symm U' * Matrix.reindex e.symm e.symm U'ᴴ := by
              simp [U]
        _ = Matrix.reindex e.symm e.symm (U' * U'ᴴ) := by
              simp only [Matrix.reindex_apply, Equiv.symm_symm]
              exact Matrix.submatrix_mul_equiv U' U'ᴴ e e e
        _ = 1 := by
              rw [unitary_mul_conj hU', Matrix.reindex_apply, Equiv.symm_symm]
              exact Matrix.submatrix_one_equiv e
  have hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) := by
    have hA_re : A = Matrix.reindex e.symm e.symm A' := by simp [A']
    calc Uᴴ * A * U
        = (Matrix.reindex e.symm e.symm U'ᴴ * Matrix.reindex e.symm e.symm A') *
            Matrix.reindex e.symm e.symm U' := by
            rw [hA_re]; simp [U]
      _ = Matrix.reindex e.symm e.symm (U'ᴴ * A' * U') := by
            simp only [Matrix.reindex_apply, Equiv.symm_symm]
            rw [Matrix.submatrix_mul_equiv U'ᴴ A' e e e,
              Matrix.submatrix_mul_equiv (U'ᴴ * A') U' e e e]
      _ = Matrix.reindex e.symm e.symm (Matrix.diagonal fun k ↦ (sigma' k : ℍ[ℝ[ε]])) := by
            rw [hdiag']
      _ = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) := by
            refine Matrix.ext fun i j ↦ ?_
            simp [sigma, Matrix.diagonal_apply]
  refine ⟨U, sigma, hU, hdiag, fun j ↦ ?_⟩
  exact Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal hU hdiag j

/-- **Theorem `\ref{t2.4}` (Existence of `n` orthonormal eigenvectors)**: every Hermitian dual
quaternion matrix `Â : Matrix n n ℍ[ℝ[ε]]` admits `n` eigenvalues `σ : n → ℝ[ε]` and `n`
associated eigenvectors `v : n → n → ℍ[ℝ[ε]]` forming an orthonormal family. -/
theorem IsHermitian.exists_orthonormal_eigenvectors
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (sigma : n → ℝ[ε]) (v : n → n → ℍ[ℝ[ε]]),
      (∀ j : n, IsDualQuatEigenpair A (sigma j) (v j)) ∧
      (∀ i j : n, dualVecInner (v i) (v j) = if i = j then 1 else 0) := by
  obtain ⟨U, sigma, hU, _, heig⟩ := IsHermitian.exists_unitary_diag_fintype hA
  exact ⟨sigma, fun j i ↦ U i j, heig, (mem_unitary_iff_orthonormal_cols U).mp hU⟩

/-- **Theorem `\ref{t2.4}` (Part 1 — Completeness of the `n` diagonal eigenvalues)**: if
`Uᴴ * Â * U = diag(σ_1, ..., σ_n)` with unitary `U` and dual numbers `σ_i ∈ ℝ[ε]`, then
every right eigenvalue `λ̂ ∈ ℍ[ℝ[ε]]` of `Â` equals `(σ_i : ℍ[ℝ[ε]])` for some `i : n`. -/
theorem all_rightEigenvalues_in_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ[ε]]} {sigma : n → ℝ[ε]}
    (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])))
    {lam : ℍ[ℝ[ε]]} (hlam : IsDualQuatRightEigenvalue A lam) :
    ∃ i : n, lam = (sigma i : ℍ[ℝ[ε]]) := by
  obtain ⟨x, hx⟩ := hlam
  obtain ⟨hx_app, hx_eig⟩ := (isDualQuatRightEigenpair_iff A lam x).mp hx
  let y : n → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
  have hU_mul_h : U * Uᴴ = 1 := unitary_mul_conj hU
  have hy_app : isAppreciableVec y := by
    by_contra hnot
    rw [isAppreciableVec_iff_exists, not_exists] at hnot
    have hy0 : ∀ i : n, qPrimal (y i) = 0 := fun i ↦ not_ne_iff.mp (hnot i)
    have hx_eq : x = U *ᵥ y := by rw [Matrix.mulVec_mulVec, hU_mul_h, Matrix.one_mulVec]
    obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_iff_exists x).mp hx_app
    have hx0 : qPrimal (x i₀) = 0 := by
      rw [hx_eq]
      simp [Matrix.mulVec, dotProduct, qPrimal_finset_sum, qPrimal_mul, hy0]
    exact hi₀ hx0
  have hDy : Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) *ᵥ y = fun i ↦ y i * lam := by
    calc Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]])) *ᵥ y
        = (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ x) := by rw [← hdiag]
      _ = (Uᴴ * A * (U * Uᴴ)) *ᵥ x := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Uᴴ *ᵥ (A *ᵥ x) := by rw [hU_mul_h, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = Uᴴ *ᵥ (fun i ↦ x i * lam) := by rw [hx_eig]
      _ = fun i ↦ y i * lam := by
            funext i; simp [y, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_def y).mp hy_app
  have hi₀_eq : y i₀ * (sigma i₀ : ℍ[ℝ[ε]]) = y i₀ * lam := by
    rw [← coe_dualNumber_mul_comm]
    simpa [Matrix.mulVec_diagonal] using congrFun hDy i₀
  refine ⟨i₀, ?_⟩
  calc lam = (dualQuatInv (y i₀) * y i₀) * lam := by rw [dualQuatInv_mul_self hi₀, one_mul]
    _ = dualQuatInv (y i₀) * (y i₀ * (sigma i₀ : ℍ[ℝ[ε]])) := by rw [mul_assoc, hi₀_eq]
    _ = (sigma i₀ : ℍ[ℝ[ε]]) := by rw [← mul_assoc, dualQuatInv_mul_self hi₀, one_mul]

/-- **Theorem `\ref{t3.2}` (At most `n` eigenvalues)**: a Hermitian dual quaternion matrix `Â`
of order `n` has at most `n` dual-number eigenvalues and no other right eigenvalues. -/
theorem IsHermitian.exists_finset_rightEigenvalues_card_le
    {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ s : Finset ℝ[ε], s.card ≤ Fintype.card n ∧
      ∀ lam : ℍ[ℝ[ε]], IsDualQuatRightEigenvalue A lam ↔ ∃ mu ∈ s, lam = (mu : ℍ[ℝ[ε]]) := by
  classical
  obtain ⟨U, sigma, hU, hdiag, heig⟩ := IsHermitian.exists_unitary_diag_fintype hA
  refine ⟨Finset.univ.image sigma, Finset.card_image_le.trans_eq Finset.card_univ, fun lam ↦ ?_⟩
  constructor
  · intro hlam
    obtain ⟨i, rfl⟩ := all_rightEigenvalues_in_diag hU hdiag hlam
    exact ⟨sigma i, Finset.mem_image_of_mem sigma (Finset.mem_univ i), rfl⟩
  · rintro ⟨mu, hmu, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmu
    exact ⟨fun r ↦ U r i, heig i⟩

/-- **Theorem `\ref{t2.4}` (Part 2 — PSD equivalence for diagonalization)**: `Â` is PSD iff
all `n` diagonal eigenvalues `σ_i` are nonnegative dual numbers. -/
theorem isDualQuatPSD_iff_eigenvalues_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ[ε]]} {sigma : n → ℝ[ε]}
    (hA : A.IsHermitian) (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]]))) :
    IsDualQuatPSD A ↔ ∀ i : n, (0 : ℝ[ε]) ≤ sigma i := by
  constructor
  · intro hpsd j
    have heig : IsDualQuatEigenvalue A (sigma j) :=
      ⟨fun i ↦ U i j,
        Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal hU hdiag j⟩
    exact (hpsd.eigenvalue_nonneg heig).1
  · intro hnn
    refine ⟨hA, fun x ↦ ?_⟩
    rw [dualQuadForm_re_of_unitary_diag hU hdiag x]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hyi_nn : (0 : ℝ[ε]) ≤ (star ((Uᴴ *ᵥ x) i) * (Uᴴ *ᵥ x) i).re := by
      simpa [dualVecNormSq_def, dualVecInner_def] using
        dualVecNormSq_nonneg (fun _ : Unit ↦ (Uᴴ *ᵥ x) i)
    exact DualNumber.mul_nonneg (hnn i) hyi_nn

/-- **Theorem `\ref{t2.4}` (Part 2 — PSD equivalence)**: a Hermitian dual quaternion matrix
`Â` is positive semi-definite iff every eigenvalue `μ̂` of `Â` satisfies `0 ≤ μ̂`. -/
theorem IsHermitian.isDualQuatPSD_iff_forall_eigenvalue_nonneg
    {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    IsDualQuatPSD A ↔ ∀ mu : ℝ[ε], IsDualQuatEigenvalue A mu → (0 : ℝ[ε]) ≤ mu := by
  classical
  refine ⟨fun hpsd _ hmu ↦ (hpsd.eigenvalue_nonneg hmu).1, fun hall ↦ ?_⟩
  obtain ⟨U, sigma, hU, hdiag, heig⟩ := IsHermitian.exists_unitary_diag_fintype hA
  rw [isDualQuatPSD_iff_eigenvalues_nonneg hA hU hdiag]
  exact fun i ↦ hall (sigma i) ⟨fun r ↦ U r i, heig i⟩

/-- **Theorem `\ref{t2.4}` (Part 3 — PD equivalence for diagonalization)**: `Â` is PD iff
all `n` diagonal eigenvalues `σ_i` are appreciable positive dual numbers. -/
theorem isDualQuatPD_iff_eigenvalues_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ[ε]]} {sigma : n → ℝ[ε]}
    (hA : A.IsHermitian) (hU : U ∈ unitary (Matrix n n ℍ[ℝ[ε]]))
    (hdiag : Uᴴ * A * U = Matrix.diagonal (fun i ↦ (sigma i : ℍ[ℝ[ε]]))) :
    IsDualQuatPD A ↔ ∀ i : n, (0 : ℝ[ε]) < sigma i ∧ DualNumber.IsAppreciable (sigma i) := by
  have hU_mul_h : U * Uᴴ = 1 := unitary_mul_conj hU
  constructor
  · intro hpd j
    have heig : IsDualQuatEigenvalue A (sigma j) :=
      ⟨fun i ↦ U i j,
        Matrix.IsDualQuatRightEigenpair.col_of_conjTranspose_mul_mul_eq_diagonal hU hdiag j⟩
    exact (hpd.eigenvalue_pos heig).1
  · intro hpos_all
    refine ⟨hA, fun x hx_app ↦ ?_⟩
    let y : n → ℍ[ℝ[ε]] := Uᴴ *ᵥ x
    have hy_app : isAppreciableVec y := by
      by_contra hnot
      rw [isAppreciableVec_iff_exists, not_exists] at hnot
      have hy0 : ∀ i : n, qPrimal (y i) = 0 := fun i ↦ not_ne_iff.mp (hnot i)
      have hx_eq : x = U *ᵥ y := by rw [Matrix.mulVec_mulVec, hU_mul_h, Matrix.one_mulVec]
      obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_iff_exists x).mp hx_app
      have hx0 : qPrimal (x i₀) = 0 := by
        rw [hx_eq]; simp [Matrix.mulVec, dotProduct, qPrimal_finset_sum, qPrimal_mul, hy0]
      exact hi₀ hx0
    have hre_eq := dualQuadForm_re_of_unitary_diag hU hdiag x
    have hfst_sum : (dualQuadForm A x).re.fst =
        ∑ i : n, (sigma i).fst * Quaternion.normSq (qPrimal (y i)) := by
      rw [hre_eq, fst_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TrivSqZeroExt.fst_mul]
      congr 1
      change (qPrimal (star (y i) * y i)).re = _
      rw [qPrimal_mul, qPrimal_star, quat_re_star_mul_self]
    have hsi_pos : ∀ i : n, 0 < (sigma i).fst := fun i ↦ by
      rcases DualNumber.pos_iff.mp (hpos_all i).1 with h1 | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 (DualNumber.isAppreciable_iff.mp (hpos_all i).2)
    obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_iff_exists y).mp hy_app
    have hfst_pos : 0 < (dualQuadForm A x).re.fst := by
      rw [hfst_sum]
      refine Finset.sum_pos' (fun i _ ↦
        mul_nonneg (le_of_lt (hsi_pos i)) Quaternion.normSq_nonneg)
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hsi_pos i₀)
          (lt_of_le_of_ne Quaternion.normSq_nonneg
            (Ne.symm (Quaternion.normSq_eq_zero.not.mpr hi₀)))⟩
    exact ⟨DualNumber.lt_of_fst_lt hfst_pos, DualNumber.isAppreciable_iff.mpr (ne_of_gt hfst_pos)⟩

/-- **Theorem `\ref{t2.4}` (Part 3 — PD equivalence)**: a Hermitian dual quaternion matrix `Â`
is positive definite iff every eigenvalue `μ̂` of `Â` is positive and appreciable. -/
theorem IsHermitian.isDualQuatPD_iff_forall_eigenvalue_pos
    {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    IsDualQuatPD A ↔
      ∀ mu : ℝ[ε], IsDualQuatEigenvalue A mu → (0 : ℝ[ε]) < mu ∧ DualNumber.IsAppreciable mu := by
  classical
  refine ⟨fun hpd _ hmu ↦ (hpd.eigenvalue_pos hmu).1, fun hall ↦ ?_⟩
  obtain ⟨U, sigma, hU, hdiag, heig⟩ := IsHermitian.exists_unitary_diag_fintype hA
  rw [isDualQuatPD_iff_eigenvalues_pos hA hU hdiag]
  exact fun i ↦ hall (sigma i) ⟨fun r ↦ U r i, heig i⟩

/-- **Theorem `\ref{t2.4}` (Complete spectral characterization of Hermitian dual quaternion
matrices)**: every Hermitian matrix `Â : Matrix n n ℍ[ℝ[ε]]` has `n` dual-number eigenvalues
`σ_1, ..., σ_n ∈ ℝ[ε]` with orthonormal eigenvectors `v_1, ..., v_n` exhausting all right
eigenvalues of `Â`, and `Â` is PSD (resp. PD) iff every `σ_j` is nonnegative (resp. positive
and appreciable). -/
theorem IsHermitian.spectral_characterization
    {n : Type*} [Fintype n]
    {A : Matrix n n ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (sigma : n → ℝ[ε]) (v : n → n → ℍ[ℝ[ε]]),
      (∀ j : n, IsDualQuatEigenpair A (sigma j) (v j)) ∧
      (∀ i j : n, dualVecInner (v i) (v j) = @ite _ (i = j) (Classical.propDecidable _) 1 0) ∧
      (∀ lam : ℍ[ℝ[ε]], IsDualQuatRightEigenvalue A lam ↔ ∃ j : n, lam = (sigma j : ℍ[ℝ[ε]])) ∧
      (IsDualQuatPSD A ↔ ∀ j : n, (0 : ℝ[ε]) ≤ sigma j) ∧
      (IsDualQuatPD A ↔ ∀ j : n, (0 : ℝ[ε]) < sigma j ∧ DualNumber.IsAppreciable (sigma j)) := by
  classical
  obtain ⟨U, sigma, hU, hdiag, heig⟩ := IsHermitian.exists_unitary_diag_fintype hA
  refine ⟨sigma, fun j i ↦ U i j, heig, ?_, ?_,
    isDualQuatPSD_iff_eigenvalues_nonneg hA hU hdiag,
    isDualQuatPD_iff_eigenvalues_pos hA hU hdiag⟩
  · intro i j
    rw [(mem_unitary_iff_orthonormal_cols U).mp hU i j]
  · intro lam
    exact ⟨fun hlam ↦ all_rightEigenvalues_in_diag hU hdiag hlam,
      fun ⟨j, hj⟩ ↦ ⟨fun i ↦ U i j, hj ▸ heig j⟩⟩

/-- Non-degenerate witness on `Fin 2`: a non-diagonal positive definite Hermitian dual quaternion
matrix with nonzero off-diagonal primal and dual parts. -/
theorem exists_nondiag_isDualQuatPD_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]],
      IsDualQuatPD A ∧ A 0 1 ≠ 0 ∧ Matrix.quatDualSnd A 0 1 ≠ 0 := by
  let q : ℍ[ℝ[ε]] := dqMk ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] := !![(3 : ℍ[ℝ[ε]]), q; star q, (3 : ℍ[ℝ[ε]])]
  have hA_herm : A.IsHermitian := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A, q, Matrix.conjTranspose_apply]
  refine ⟨A, ⟨hA_herm, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · have hfst : (dualQuadForm A x).re.fst =
        3 * Quaternion.normSq (qPrimal (x 0)) + 3 * Quaternion.normSq (qPrimal (x 1)) +
          2 * (star (qPrimal (x 0)) * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * qPrimal (x 1)).re := by
      simp only [dualQuadForm_def, dualVecInner_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      change (qPrimal (star (x 0) * (3 * x 0 + q * x 1) +
        star (x 1) * (star q * x 0 + 3 * x 1))).re = _
      simp only [qPrimal_add, qPrimal_mul, qPrimal_star, q, qPrimal_dqMk]
      have h3 : qPrimal (3 : ℍ[ℝ[ε]]) = (3 : ℍ[ℝ]) := by ext <;> rfl
      have h3_mk : (3 : ℍ[ℝ]) = ⟨3, 0, 0, 0⟩ := by ext <;> rfl
      rw [h3, h3_mk]
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
        Quaternion.normSq_def']
      ring
    have hcs : 0 ≤ Quaternion.normSq (qPrimal (x 0) + (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * qPrimal (x 1)) :=
      Quaternion.normSq_nonneg
    have hcs_exp : Quaternion.normSq (qPrimal (x 0) + (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * qPrimal (x 1)) =
        Quaternion.normSq (qPrimal (x 0)) + Quaternion.normSq (qPrimal (x 1)) +
          2 * (star (qPrimal (x 0)) * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * qPrimal (x 1)).re := by
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
        Quaternion.normSq_def']
      ring
    have hnorm_pos : 0 < Quaternion.normSq (qPrimal (x 0)) + Quaternion.normSq (qPrimal (x 1)) := by
      obtain ⟨i₀, hi₀⟩ := (isAppreciableVec_iff_exists x).mp hx
      have hi₀_pos : 0 < Quaternion.normSq (qPrimal (x i₀)) :=
        lt_of_le_of_ne Quaternion.normSq_nonneg
          (Ne.symm (Quaternion.normSq_eq_zero.not.mpr hi₀))
      fin_cases i₀
      · dsimp at hi₀_pos
        linarith [@Quaternion.normSq_nonneg ℝ _ _ _ (qPrimal (x 1))]
      · dsimp at hi₀_pos
        linarith [@Quaternion.normSq_nonneg ℝ _ _ _ (qPrimal (x 0))]
    have hfst_pos : 0 < (dualQuadForm A x).re.fst := by linarith
    exact ⟨DualNumber.lt_of_fst_lt hfst_pos, DualNumber.isAppreciable_iff.mpr (ne_of_gt hfst_pos)⟩
  · intro h0
    have h1 := congrArg (fun z : ℍ[ℝ[ε]] ↦ (qPrimal z).imI) h0
    simp [A, q] at h1
  · intro h0
    have h1 := congrArg QuaternionAlgebra.imJ h0
    rw [Matrix.quatDualSnd_apply] at h1
    change (qDual (A 0 1)).imJ = 0 at h1
    simp [A, q] at h1

end SpectralDecomposition

end Papers.arxiv_2204_01229

end
