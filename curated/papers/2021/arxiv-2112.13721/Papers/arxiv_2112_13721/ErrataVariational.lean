module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.QuadraticGroup
public import PaperLib.Geometry.Lie.ScaledCayley
public import Papers.arxiv_2112_13721.LiePoisson
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Algebra.Lie.Symplectic.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Variational & Physical Errata Witnesses for `arXiv:2112.13721`

Formal disproofs and sharp positive repair theorems for Errata 4--6 in
`arXiv:2112.13721`:
(4) nonsymmetric `B` and non-unitary `g * μ * g⁻¹` in
`\label{th:variational_generalSDIRK}` (`variational.tex:9-48, 212`);
(5) sign of continuous Euler--Poincar\'e (`variational.tex:202-209`);
(6) factor of 2 in extended Toda Hamiltonian (`numerics.tex:94`).

## Main declarations

* **Erratum 4**: `erratum4a_nonSymmetric_B_violates_discreteEP`,
  `erratum4c_nonUnitary_conj_mismatch`,
  `erratum4_variational_discreteEP_repaired`, `erratum4_sdirk_chain_discreteEP_repaired`,
  `erratum4_conjTranspose_similarity_repaired`.
* **Erratum 5**: `erratum5_pos_bracket_not_conj_constant`,
  `erratum5_hasDerivAt_conj_eq_zero_iff`, `erratum5_hasDerivAt_inv_conj_eq_zero_of_right_triv`.
* **Erratum 6**: `todaBOp`, `todaBOp_def`, `todaBOp_apply`, `todaH`, `todaH_def`,
  `todaHtilde`, `todaHtilde_def`, `todaHtildeRepaired`, `todaHtildeRepaired_def`, `todaW0`,
  `todaW0_apply`, `hasFDerivAt_todaHtilde`, `hasFDerivAt_todaHtildeRepaired`,
  `erratum6_toda_factor_two_discrepancy`, `erratum6_toda_repaired_flow`.

## Source correspondence

* `variational.tex`: lines 9--48, 202--212
  (`\label{th:variational_generalSDIRK}`).
* `numerics.tex`: lines 85--99.

## Formalization notes

Disproves and provides sharp repairs for Errata 4--6 in `arXiv:2112.13721`.
-/

public section

namespace Papers.arxiv_2112_13721

open Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma transpose_real_smul_ev {m n : Type*} (r : ℝ) (A : Matrix m n ℝ) :
    (r • A)ᵀ = r • Aᵀ := by
  ext i j; simp

private lemma sp_upper_mem_quadraticLieSubalgebra_ev :
    (Matrix.single (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) (1 : ℝ)) ∈
      quadraticLieSubalgebra (Matrix.J (Fin 1) ℝ) := by
  rw [mem_quadraticLieSubalgebra_J_iff_sp, Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0]

/-! ### Erratum 4: `\label{th:variational_generalSDIRK}` (`variational.tex:9-48, 212`) -/

section Erratum4

section Erratum4a

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

private def j2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0

private noncomputable def nonSymM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A + (j2Mat * A - A * j2Mat)
      map_add' := fun A B ↦ by noncomm_ring
      map_smul' := fun r A ↦ by
        simp only [RingHom.id_apply, smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }

private noncomputable def nonSymMInv :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        (1 / 5 : ℝ) • ((5 : ℝ) • A - (j2Mat * A - A * j2Mat) +
          (j2Mat * (j2Mat * A - A * j2Mat) - (j2Mat * A - A * j2Mat) * j2Mat))
      map_add' := fun A B ↦ by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
      map_smul' := fun r A ↦ by
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.mul_apply, smul_eq_mul, RingHom.id_apply, Fin.sum_univ_two]; ring }

private lemma nonSymM_nonSymMInv (Y : Matrix (Fin 2) (Fin 2) ℝ) :
    nonSymM (nonSymMInv Y) = Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonSymM, nonSymMInv, j2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma nonSymMInv_nonSymM (A : Matrix (Fin 2) (Fin 2) ℝ) :
    nonSymMInv (nonSymM A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonSymM, nonSymMInv, j2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma inner_nonSymM_self (A : Matrix (Fin 2) (Fin 2) ℝ) :
    inner ℝ (nonSymM A) A = inner ℝ A A := by
  have hbr : inner ℝ (j2Mat * A - A * j2Mat) A = 0 := by
    have h1 : inner ℝ ⁅j2Mat, A⁆ A = inner ℝ A ⁅j2Matᴴ, A⁆ :=
      frobeniusRealInner_lie_left j2Mat A A
    have hj : j2Matᴴ = -j2Mat := by
      rw [conjTransposeRealEqTranspose]; ext i j; fin_cases i <;> fin_cases j <;> simp [j2Mat]
    have h2 : ⁅j2Matᴴ, A⁆ = -⁅j2Mat, A⁆ := by
      rw [hj]; change (-j2Mat) * A - A * (-j2Mat) = -(j2Mat * A - A * j2Mat); noncomm_ring
    rw [h2, inner_neg_right, real_inner_comm A ⁅j2Mat, A⁆] at h1
    have h0 : inner ℝ A ⁅j2Mat, A⁆ = 0 := by linarith
    rwa [real_inner_comm] at h0
  change inner ℝ (A + (j2Mat * A - A * j2Mat)) A = inner ℝ A A
  rw [inner_add_left, hbr, add_zero]

/-- **Disproof of Erratum 4a (`variational.tex:9-48`, nonsymmetric `B`)**: Even on `GL₂(ℝ)` with
constant step size `h = 1` and smooth invertible linear map `B(μ) = (nonSymMInv μ)ᴴ`, the
Lagrangian `ℓ(ξ) = (1 / 2) ⟪B⁻¹(ξᴴ), ξ⟫_ℝ = (1 / 2) ‖ξ‖²` admits a constant trajectory
`(g₀, g₁, g₂)` stationary under every smooth fixed-endpoint variation `g₁(ε)`, yet
`μ₀ = B⁻¹(ξ₀ᴴ)` violates `eq:discrete_euler_poincare`. -/
theorem erratum4a_nonSymmetric_B_violates_discreteEP :
    ∃ (B Binv : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      (g₀ g₁ g₂ ξ₀ : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ μ, Binv (B μ) = μ) ∧ (∀ ν, B (Binv ν) = ν) ∧
      IsUnit g₀ ∧ IsUnit g₁ ∧ IsUnit g₂ ∧
      g₁ = g₀ * scaledCayley ξ₀ ∧ g₂ = g₁ * scaledCayley ξ₀ ∧
      (let ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun A ↦ (1 / 2 : ℝ) * inner ℝ (Binv Aᴴ) A
       HasFDerivAt ℓ (frobeniusRealDualCLM ξ₀) ξ₀ ∧
       (∀ (g₁_var : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (δg₁ : Matrix (Fin 2) (Fin 2) ℝ),
         g₁_var 0 = g₁ → HasDerivAt g₁_var δg₁ 0 →
         let ξ₀_var : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦ scaledCayleyInv (g₀⁻¹ * g₁_var ε)
         let ξ₁_var : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
           fun ε ↦ scaledCayleyInv ((g₁_var ε)⁻¹ * g₂)
         (∀ᶠ ε in 𝓝 (0 : ℝ),
           g₁_var ε = g₀ * scaledCayley (ξ₀_var ε) ∧
           g₂ = g₁_var ε * scaledCayley (ξ₁_var ε)) ∧
         HasDerivAt (fun ε ↦ ℓ (ξ₀_var ε) + ℓ (ξ₁_var ε)) 0 0) ∧
       dScaledCayleyInv ξ₀ᴴ (Binv ξ₀ᴴ) ≠ dScaledCayleyInv (-ξ₀ᴴ) (Binv ξ₀ᴴ)) := by
  let ctCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Aᴴ
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A ↦ by
          rw [conjTransposeRealEqTranspose, conjTransposeRealEqTranspose, transpose_real_smul_ev]
          rfl }
  let B : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := ctCLM.comp nonSymMInv
  let Binv : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := nonSymM.comp ctCLM
  have hBinvB : ∀ μ, Binv (B μ) = μ := fun μ ↦ by
    change nonSymM ((nonSymMInv μ)ᴴ)ᴴ = μ
    rw [Matrix.conjTranspose_conjTranspose, nonSymM_nonSymMInv]
  have hBBinv : ∀ ν, B (Binv ν) = ν := fun ν ↦ by
    change (nonSymMInv (nonSymM νᴴ))ᴴ = ν
    rw [nonSymMInv_nonSymM, Matrix.conjTranspose_conjTranspose]
  let ξ₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
  have hsub0 : IsUnit (1 - (1 / 2 : ℝ) • ξ₀) := isUnit_of_mul_eq_one
    (B := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else if i = j then 1 else 0) (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ξ₀]; norm_num)
  have hadd0 : IsUnit (1 + (1 / 2 : ℝ) • ξ₀) := isUnit_of_mul_eq_one
    (B := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 2 / 3 else if i = j then 1 else 0) (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ξ₀]; norm_num)
  have hu_cay : IsUnit (scaledCayley ξ₀) := isUnit_scaledCayley hsub0 hadd0
  let g₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g₁ : Matrix (Fin 2) (Fin 2) ℝ := scaledCayley ξ₀
  let g₂ : Matrix (Fin 2) (Fin 2) ℝ := scaledCayley ξ₀ * scaledCayley ξ₀
  have hℓ_eq : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (1 / 2 : ℝ) * inner ℝ (Binv Aᴴ) A =
      (1 / 2 : ℝ) * inner ℝ A A := fun A ↦ by
    have hct : Binv Aᴴ = nonSymM A := by
      change nonSymM (Aᴴ)ᴴ = nonSymM A; rw [Matrix.conjTranspose_conjTranspose]
    rw [hct, inner_nonSymM_self]
  have hfd_id : HasFDerivAt (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2 : ℝ) * inner ℝ A A)
      (frobeniusRealDualCLM ξ₀) ξ₀ :=
    hasFDerivAt_quadraticForm (ContinuousLinearMap.id ℝ _) (fun _ _ ↦ rfl) ξ₀
  have hℓ_fd : HasFDerivAt (fun A ↦ (1 / 2 : ℝ) * inner ℝ (Binv Aᴴ) A)
      (frobeniusRealDualCLM ξ₀) ξ₀ := by
    rw [show (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2 : ℝ) * inner ℝ (Binv Aᴴ) A) =
        fun A ↦ (1 / 2 : ℝ) * inner ℝ A A from funext hℓ_eq]
    exact hfd_id
  have hstat : ∀ (g₁_var : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (δg₁ : Matrix (Fin 2) (Fin 2) ℝ),
      g₁_var 0 = g₁ → HasDerivAt g₁_var δg₁ 0 →
      let ξ₀_var : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦ scaledCayleyInv (g₀⁻¹ * g₁_var ε)
      let ξ₁_var : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦ scaledCayleyInv ((g₁_var ε)⁻¹ * g₂)
      (∀ᶠ ε in 𝓝 (0 : ℝ),
        g₁_var ε = g₀ * scaledCayley (ξ₀_var ε) ∧
        g₂ = g₁_var ε * scaledCayley (ξ₁_var ε)) ∧
      HasDerivAt (fun ε ↦ (1 / 2 : ℝ) * inner ℝ (Binv (ξ₀_var ε)ᴴ) (ξ₀_var ε) +
        (1 / 2 : ℝ) * inner ℝ (Binv (ξ₁_var ε)ᴴ) (ξ₁_var ε)) 0 0 := by
    intro g₁_var δg₁ hg₁_0 hg₁_deriv ξ₀_var ξ₁_var
    obtain ⟨hev, h0, h1, hd0, hd1⟩ := twoStep_scaledCayley_variation (h₀ := 1) (h₁ := 1)
      one_ne_zero one_ne_zero isUnit_one (by rw [one_smul]; exact hsub0)
      (by rw [one_smul]; exact hadd0) (by rw [one_smul]; exact hsub0)
      (by rw [one_smul]; exact hadd0) (by simp [g₁]) rfl hg₁_0 hg₁_deriv
    have hev' : ∀ᶠ ε in 𝓝 (0 : ℝ), g₁_var ε = g₀ * scaledCayley (ξ₀_var ε) ∧
        g₂ = g₁_var ε * scaledCayley (ξ₁_var ε) := by
      simpa [ξ₀_var, ξ₁_var, g₀, g₂] using hev
    have h0' : ξ₀_var 0 = ξ₀ := by simpa [ξ₀_var, g₀] using h0
    have h1' : ξ₁_var 0 = ξ₀ := by simpa [ξ₁_var, g₂] using h1
    have hd0' : HasDerivAt ξ₀_var (dScaledCayleyInv (-ξ₀) (g₁⁻¹ * δg₁)) 0 := by
      simpa [ξ₀_var, g₀] using hd0
    have hd1' : HasDerivAt ξ₁_var (-dScaledCayleyInv ξ₀ (g₁⁻¹ * δg₁)) 0 := by
      simpa [ξ₁_var, g₂] using hd1
    have hξ₀_ct : ξ₀ᴴ = ξ₀ := by
      rw [conjTransposeRealEqTranspose]; ext i j; fin_cases i <;> fin_cases j <;> simp [ξ₀]
    have hcomm_self : dScaledCayleyInv (-ξ₀) ξ₀ = dScaledCayleyInv ξ₀ ξ₀ := by
      rw [dScaledCayleyInv_def, dScaledCayleyInv_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ξ₀]; norm_num
    have hd_sum : HasDerivAt (fun ε ↦ (1 / 2 : ℝ) * inner ℝ (Binv (ξ₀_var ε)ᴴ) (ξ₀_var ε) +
        (1 / 2 : ℝ) * inner ℝ (Binv (ξ₁_var ε)ᴴ) (ξ₁_var ε))
        (frobeniusRealDualCLM ξ₀ (dScaledCayleyInv (-ξ₀) (g₁⁻¹ * δg₁)) +
          frobeniusRealDualCLM ξ₀ (-dScaledCayleyInv ξ₀ (g₁⁻¹ * δg₁))) 0 := by
      simp_rw [hℓ_eq]
      exact (hfd_id.comp_hasDerivAt_of_eq 0 hd0' h0'.symm).add
        (hfd_id.comp_hasDerivAt_of_eq 0 hd1' h1'.symm)
    have hzero : frobeniusRealDualCLM ξ₀ (dScaledCayleyInv (-ξ₀) (g₁⁻¹ * δg₁)) +
        frobeniusRealDualCLM ξ₀ (-dScaledCayleyInv ξ₀ (g₁⁻¹ * δg₁)) = 0 := by
      rw [frobeniusRealDualCLM_apply, frobeniusRealDualCLM_apply, inner_neg_right]
      nth_rw 1 [real_inner_comm]; nth_rw 2 [real_inner_comm]
      rw [frobeniusRealInner_dScaledCayleyInv_left,
        frobeniusRealInner_dScaledCayleyInv_left, Matrix.conjTranspose_neg, hξ₀_ct,
        hcomm_self, add_neg_cancel]
    exact ⟨hev', hd_sum.congr_deriv hzero⟩
  refine ⟨B, Binv, g₀, g₁, g₂, ξ₀, hBinvB, hBBinv, isUnit_one, hu_cay, hu_cay.mul hu_cay,
    by simp [g₀, g₁], rfl, hℓ_fd, hstat, fun heq ↦ ?_⟩
  have hct : Binv ξ₀ᴴ = nonSymM ξ₀ := by
    change nonSymM (ξ₀ᴴ)ᴴ = nonSymM ξ₀; rw [Matrix.conjTranspose_conjTranspose]
  have hξ₀_ct : ξ₀ᴴ = ξ₀ := by
    rw [conjTransposeRealEqTranspose]; ext i j; fin_cases i <;> fin_cases j <;> simp [ξ₀]
  rw [hct, hξ₀_ct, dScaledCayleyInv_def, dScaledCayleyInv_def] at heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [nonSymM, j2Mat, ξ₀, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01

end Erratum4a

/-- **Disproof of Erratum 4c (`variational.tex:212`, non-unitary conjugation mismatch)**:
In `Sp(2, ℝ)` (`J = Matrix.J (Fin 1) ℝ`), take `g₀ = 1`, `Q = diag(2, 1/2) ∈ Sp(2, ℝ)`,
`g₁ = g₀ * Q`, `μ₀ = [[0, 1], [0, 0]] ∈ sp(1, ℝ)`, and `μ₁ = Qᵀ * μ₀ * (Qᵀ)⁻¹`. Then
`g₁ * μ₁ * g₁⁻¹ ≠ g₀ * μ₀ * g₀⁻¹`, whereas `(g₁ᵀ)⁻¹ * μ₁ * g₁ᵀ = (g₀ᵀ)⁻¹ * μ₀ * g₀ᵀ` holds. -/
theorem erratum4c_nonUnitary_conj_mismatch :
    let J := Matrix.J (Fin 1) ℝ
    let g₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let Qmat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ 2) (fun _ ↦ 1 / 2))
    let g₁ := g₀ * Qmat
    let μ₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.single (Sum.inl 0) (Sum.inr 0) 1
    let μ₁ := Qmatᵀ * μ₀ * (Qmatᵀ)⁻¹
    ∃ hQ : IsUnit Qmat,
      hQ.unit ∈ quadraticSubgroup J ∧
      μ₀ ∈ quadraticLieSubalgebra J ∧
      g₁ * μ₁ * g₁⁻¹ ≠ g₀ * μ₀ * g₀⁻¹ ∧
      (g₁ᵀ)⁻¹ * μ₁ * g₁ᵀ = (g₀ᵀ)⁻¹ * μ₀ * g₀ᵀ := by
  intro J g₀ Qmat g₁ μ₀ μ₁
  let Qinv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 2))
  have hQmul : Qmat * Qinv = 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [Qmat, Qinv, Matrix.mul_apply, Fintype.sum_sum_type]
  have hQ : IsUnit Qmat := isUnit_of_mul_eq_one hQmul
  have hQ_mem : hQ.unit ∈ quadraticSubgroup J := by
    rw [mem_quadraticSubgroup_J_iff_symplecticGroup, SymplecticGroup.mem_iff]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Qmat, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
        Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hQinv_eq : Qmat⁻¹ = Qinv := Matrix.inv_eq_right_inv hQmul
  have hQt_eq : Qmatᵀ = Qmat := by simp [Qmat]
  refine ⟨hQ, hQ_mem, sp_upper_mem_quadraticLieSubalgebra_ev, fun heq ↦ ?_, ?_⟩
  · have h01 := congrFun (congrFun heq (Sum.inl 0)) (Sum.inr 0)
    simp only [g₁, g₀, Matrix.one_mul, inv_one, μ₁, hQt_eq, hQinv_eq, Matrix.mul_apply,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.diagonal_apply, Sum.elim_inl, Sum.elim_inr, Matrix.single_apply, Qmat, Qinv,
      μ₀] at h01
    norm_num at h01
  · have hdQt : IsUnit Qmatᵀ.det := by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hQ
    rw [show g₁ = Qmat by simp [g₁, g₀], show g₀ = 1 by rfl, Matrix.transpose_one, inv_one,
      Matrix.one_mul, Matrix.mul_one]
    calc (Qmatᵀ)⁻¹ * (Qmatᵀ * μ₀ * (Qmatᵀ)⁻¹) * Qmatᵀ
        = ((Qmatᵀ)⁻¹ * Qmatᵀ) * μ₀ * ((Qmatᵀ)⁻¹ * Qmatᵀ) := by simp only [Matrix.mul_assoc]
      _ = μ₀ := by rw [nonsing_inv_mul _ hdQt, Matrix.one_mul, Matrix.mul_one]

section Erratum4Repaired

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- **Sharp Positive Repair 4a (Two-step discrete Euler--Poincar\'e for symmetric quadratic
Lagrangians)**: If `M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜` is self-adjoint wrt the real Frobenius
inner product (`∀ u v, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ`), `h₀, h₁ ≠ 0`, `g₁ = g₀ * cay(h₀ • ξ₀)` and
`g₂ = g₁ * cay(h₁ • ξ₁)` have invertible Cayley factors, and `(g₀, g₁, g₂)` is stationary under
single-node group variations `g₁_var ε = g₁ * cay(ε • η)` (`η ∈ g`), then
`frobeniusProj g (dScaledCayleyInv (h₁ • ξ₁)ᴴ (M ξ₁)) =
 frobeniusProj g (dScaledCayleyInv (-h₀ • ξ₀)ᴴ (M ξ₀))`. -/
theorem erratum4_variational_discreteEP_repaired {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (g : LieSubalgebra ℝ (Matrix n n 𝕜))
    (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (hM : ∀ u v : Matrix n n 𝕜, inner ℝ (M u) v = inner ℝ u (M v))
    {g₀ g₁ g₂ ξ₀ ξ₁ : Matrix n n 𝕜} {h₀ h₁ : ℝ} (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0)
    (hu₀ : IsUnit g₀)
    (hsub₀ : IsUnit (1 - (1 / 2 : ℝ) • (h₀ • ξ₀)))
    (hadd₀ : IsUnit (1 + (1 / 2 : ℝ) • (h₀ • ξ₀)))
    (hsub₁ : IsUnit (1 - (1 / 2 : ℝ) • (h₁ • ξ₁)))
    (hadd₁ : IsUnit (1 + (1 / 2 : ℝ) • (h₁ • ξ₁)))
    (hg₁ : g₁ = g₀ * scaledCayley (h₀ • ξ₀))
    (hg₂ : g₂ = g₁ * scaledCayley (h₁ • ξ₁))
    (hstat : ∀ η ∈ g,
      let g₁_var : ℝ → Matrix n n 𝕜 := fun ε ↦ g₁ * scaledCayley (ε • η)
      let ξ₀_var : ℝ → Matrix n n 𝕜 := fun ε ↦ h₀⁻¹ • scaledCayleyInv (g₀⁻¹ * g₁_var ε)
      let ξ₁_var : ℝ → Matrix n n 𝕜 := fun ε ↦ h₁⁻¹ • scaledCayleyInv ((g₁_var ε)⁻¹ * g₂)
      HasDerivAt (fun ε ↦
        h₀ * ((1 / 2 : ℝ) * inner ℝ (M (ξ₀_var ε)) (ξ₀_var ε)) +
        h₁ * ((1 / 2 : ℝ) * inner ℝ (M (ξ₁_var ε)) (ξ₁_var ε))) 0 0) :
    frobeniusProj g (dScaledCayleyInv (h₁ • ξ₁)ᴴ (M ξ₁)) =
      frobeniusProj g (dScaledCayleyInv (-h₀ • ξ₀)ᴴ (M ξ₀)) := by
  have hu₁ : IsUnit g₁ := hg₁ ▸ hu₀.mul (isUnit_scaledCayley hsub₀ hadd₀)
  have hd₁ : IsUnit g₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hu₁
  refine (frobeniusProj_eq_iff g).mpr ⟨frobeniusProj_mem g _, fun η hη ↦ ?_⟩
  let g₁_var : ℝ → Matrix n n 𝕜 := fun ε ↦ g₁ * scaledCayley (ε • η)
  let ξ₀_var : ℝ → Matrix n n 𝕜 := fun ε ↦ h₀⁻¹ • scaledCayleyInv (g₀⁻¹ * g₁_var ε)
  let ξ₁_var : ℝ → Matrix n n 𝕜 := fun ε ↦ h₁⁻¹ • scaledCayleyInv ((g₁_var ε)⁻¹ * g₂)
  have hg₁_deriv : HasDerivAt g₁_var (g₁ * η) 0 := by
    have hsmul : HasDerivAt (fun ε : ℝ ↦ ε • η) η 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const η).congr_deriv (one_smul ℝ η)
    have hcay : HasDerivAt (fun ε : ℝ ↦ scaledCayley (ε • η)) η 0 := by
      simpa [Function.comp_def] using
        hasFDerivAt_scaledCayley_zero.comp_hasDerivAt_of_eq 0 hsmul (zero_smul ℝ η).symm
    exact ((hasDerivAt_const (0 : ℝ) g₁).mul hcay).congr_deriv (by
      simp only [scaledCayley_zero, zero_smul, Matrix.zero_mul, zero_add])
  obtain ⟨_, h0, h1, hd0, hd1⟩ := twoStep_scaledCayley_variation hh₀ hh₁ hu₀ hsub₀ hadd₀
    hsub₁ hadd₁ hg₁ hg₂ (by simp [g₁_var]) hg₁_deriv
  have hg1_eta : g₁⁻¹ * (g₁ * η) = η := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd₁, Matrix.one_mul]
  rw [hg1_eta] at hd0 hd1
  have hd_in : HasDerivAt (fun ε ↦ h₀ * ((1 / 2 : ℝ) * inner ℝ (M (ξ₀_var ε)) (ξ₀_var ε)))
      (h₀ * frobeniusRealDualCLM (M ξ₀) (h₀⁻¹ • dScaledCayleyInv (-h₀ • ξ₀) η)) 0 :=
    ((hasFDerivAt_quadraticForm M hM ξ₀).comp_hasDerivAt_of_eq 0 hd0 h0.symm).const_mul h₀
  have hd_out : HasDerivAt (fun ε ↦ h₁ * ((1 / 2 : ℝ) * inner ℝ (M (ξ₁_var ε)) (ξ₁_var ε)))
      (h₁ * frobeniusRealDualCLM (M ξ₁) (h₁⁻¹ • (-dScaledCayleyInv (h₁ • ξ₁) η))) 0 :=
    ((hasFDerivAt_quadraticForm M hM ξ₁).comp_hasDerivAt_of_eq 0 hd1 h1.symm).const_mul h₁
  have heq0 := (hstat η hη).unique (hd_in.add hd_out)
  have h0_eq : h₀ * frobeniusRealDualCLM (M ξ₀) (h₀⁻¹ • dScaledCayleyInv (-h₀ • ξ₀) η) =
      inner ℝ η (dScaledCayleyInv (-h₀ • ξ₀)ᴴ (M ξ₀)) := by
    rw [frobeniusRealDualCLM_apply, frobInnerSmulRight, ← mul_assoc, mul_inv_cancel₀ hh₀, one_mul,
      real_inner_comm, frobeniusRealInner_dScaledCayleyInv_left, neg_smul]
  have h1_eq : h₁ * frobeniusRealDualCLM (M ξ₁) (h₁⁻¹ • (-dScaledCayleyInv (h₁ • ξ₁) η)) =
      -inner ℝ η (dScaledCayleyInv (h₁ • ξ₁)ᴴ (M ξ₁)) := by
    rw [frobeniusRealDualCLM_apply, frobInnerSmulRight, ← mul_assoc, mul_inv_cancel₀ hh₁, one_mul,
      inner_neg_right, real_inner_comm, frobeniusRealInner_dScaledCayleyInv_left]
  rw [h0_eq, h1_eq] at heq0
  have hdiff0 : inner ℝ η (dScaledCayleyInv (-h₀ • ξ₀)ᴴ (M ξ₀)) -
      inner ℝ η (dScaledCayleyInv (h₁ • ξ₁)ᴴ (M ξ₁)) = 0 := by linarith
  rw [inner_sub_right, ← frobeniusRealInner_frobeniusProj_left,
    (frobeniusProj_eq_self_iff g).mpr hη]
  exact hdiff0

/-- **Sharp Positive Repair 4b (Full `m + 2`-step SDIRK discrete Euler--Poincar\'e chain)**:
For any chain of `m + 2` nonzero-step Cayley updates `g_{k+1} = g_k * cay(h_k • ξ_k)` with
invertible factors `1 ± (h_k / 2) • ξ_k` stationary under single-node variations at each
interior point `k : Fin (m + 1)`, every consecutive pair `(k, k + 1)` satisfies the discrete
Euler--Poincar\'e equation. -/
theorem erratum4_sdirk_chain_discreteEP_repaired {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {m : ℕ} (g : LieSubalgebra ℝ (Matrix n n 𝕜))
    (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (hM : ∀ u v : Matrix n n 𝕜, inner ℝ (M u) v = inner ℝ u (M v))
    (g_seq : Fin (m + 3) → Matrix n n 𝕜) (ξ_seq : Fin (m + 2) → Matrix n n 𝕜)
    (h_seq : Fin (m + 2) → ℝ) (hh : ∀ k, h_seq k ≠ 0) (hu₀ : IsUnit (g_seq 0))
    (hsub : ∀ k, IsUnit (1 - (1 / 2 : ℝ) • (h_seq k • ξ_seq k)))
    (hadd : ∀ k, IsUnit (1 + (1 / 2 : ℝ) • (h_seq k • ξ_seq k)))
    (hstep : ∀ k : Fin (m + 2),
      g_seq k.succ = g_seq k.castSucc * scaledCayley (h_seq k • ξ_seq k))
    (hstat : ∀ k : Fin (m + 1), ∀ η ∈ g,
      let g_mid_var : ℝ → Matrix n n 𝕜 :=
        fun ε ↦ g_seq k.castSucc.succ * scaledCayley (ε • η)
      let ξ_in_var : ℝ → Matrix n n 𝕜 :=
        fun ε ↦ (h_seq k.castSucc)⁻¹ •
          scaledCayleyInv ((g_seq k.castSucc.castSucc)⁻¹ * g_mid_var ε)
      let ξ_out_var : ℝ → Matrix n n 𝕜 :=
        fun ε ↦ (h_seq k.succ)⁻¹ • scaledCayleyInv ((g_mid_var ε)⁻¹ * g_seq k.succ.succ)
      HasDerivAt (fun ε ↦
        h_seq k.castSucc * ((1 / 2 : ℝ) * inner ℝ (M (ξ_in_var ε)) (ξ_in_var ε)) +
        h_seq k.succ * ((1 / 2 : ℝ) * inner ℝ (M (ξ_out_var ε)) (ξ_out_var ε))) 0 0)
    (k : Fin (m + 1)) :
    frobeniusProj g (dScaledCayleyInv (h_seq k.succ • ξ_seq k.succ)ᴴ (M (ξ_seq k.succ))) =
      frobeniusProj g
        (dScaledCayleyInv (-h_seq k.castSucc • ξ_seq k.castSucc)ᴴ (M (ξ_seq k.castSucc))) := by
  have hu_seq : ∀ j : Fin (m + 3), IsUnit (g_seq j) := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact hu₀
    | succ i hi => rw [hstep i]; exact hi.mul (isUnit_scaledCayley (hsub i) (hadd i))
  exact erratum4_variational_discreteEP_repaired g M hM (hh k.castSucc) (hh k.succ)
    (hu_seq k.castSucc.castSucc) (hsub k.castSucc) (hadd k.castSucc) (hsub k.succ) (hadd k.succ)
    (hstep k.castSucc) (hstep k.succ) (hstat k)

end Erratum4Repaired

/-- **Sharp Positive Repair 4c (`variational.tex:212`, exact coadjoint similarity invariant)**:
For any `g₀` and invertible `Q` with `g₁ = g₀ * Q` and Frobenius coadjoint update
`μ₁ = Qᴴ * μ₀ * (Qᴴ)⁻¹`, one has `(g₁ᴴ)⁻¹ * μ₁ * g₁ᴴ = (g₀ᴴ)⁻¹ * μ₀ * g₀ᴴ`. -/
theorem erratum4_conjTranspose_similarity_repaired {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {g₀ Q μ₀ : Matrix n n 𝕜} (hQ : IsUnit Q) :
    let g₁ := g₀ * Q
    let μ₁ := Qᴴ * μ₀ * (Qᴴ)⁻¹
    (g₁ᴴ)⁻¹ * μ₁ * g₁ᴴ = (g₀ᴴ)⁻¹ * μ₀ * g₀ᴴ := by
  intro g₁ μ₁
  have hdQ : IsUnit (Qᴴ).det := by
    rw [Matrix.det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hQ).star
  calc (g₁ᴴ)⁻¹ * μ₁ * g₁ᴴ
      = (g₀ᴴ)⁻¹ * ((Qᴴ)⁻¹ * Qᴴ) * μ₀ * ((Qᴴ)⁻¹ * Qᴴ) * g₀ᴴ := by
        dsimp only [g₁, μ₁]; rw [Matrix.conjTranspose_mul, Matrix.mul_inv_rev]
        simp only [Matrix.mul_assoc]
    _ = (g₀ᴴ)⁻¹ * μ₀ * g₀ᴴ := by
        rw [nonsing_inv_mul _ hdQ, Matrix.mul_one, Matrix.mul_one]

end Erratum4

/-! ### Erratum 5: Continuous Euler--Poincar\'e Sign (`variational.tex:202-209`) -/

section Erratum5

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- **Disproof of Erratum 5 (`variational.tex:202-209`)**: Taking the genuine `SO(3)` rotation
curve `g(t) = R_x(t)` with constant body velocity `ξ = crossProductMatrix ℝ ![1, 0, 0] ∈ so(3)`
and the global ODE solution `μ(t) = g(t) * μ₀ * g(t)ᵀ ∈ so(3)` (`μ₀ = ŷ ∈ so(3)`), we have
`g(t) ∈ SO(3)`, `μ(t) ∈ so(3)`, `g'(t) = g(t) * ξ`, and `μ'(t) = +⁅ξ, μ(t)⁆` for all `t : ℝ`,
yet `g(t) * μ(t) * g(t)⁻¹` is not constant (`d/dt|_{t=0} = 2 • ⁅ξ, μ₀⁆ ≠ 0` and value at
`t = π / 4` differs strictly from `t = 0`). -/
theorem erratum5_pos_bracket_not_conj_constant :
    let ξ : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ ![1, 0, 0]
    let μ₀ : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ ![0, 1, 0]
    let g : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]
    let μ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ g t * μ₀ * (g t)ᵀ
    (∀ t : ℝ, g t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t : ℝ, μ t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
      (∀ t : ℝ, HasDerivAt g (g t * ξ) t) ∧
      (∀ t : ℝ, HasDerivAt μ ⁅ξ, μ t⁆ t) ∧
      (∀ t : ℝ, IsUnit (g t)) ∧
      HasDerivAt (fun t ↦ g t * μ t * (g t)⁻¹) ((2 : ℝ) • ⁅ξ, μ₀⁆) 0 ∧
      (2 : ℝ) • ⁅ξ, μ₀⁆ ≠ 0 ∧
      g (Real.pi / 4) * μ (Real.pi / 4) * (g (Real.pi / 4))⁻¹ ≠ g 0 * μ 0 * (g 0)⁻¹ := by
  intro ξ μ₀ g μ
  have hg_so3 : ∀ t : ℝ, g t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun t ↦ by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [g, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [g, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [g, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [g, Matrix.mul_apply, Fin.sum_univ_three]
      · simpa [g, Matrix.mul_apply, Fin.sum_univ_three, sq] using Real.cos_sq_add_sin_sq t
      · simpa [g, Matrix.mul_apply, Fin.sum_univ_three] using
          (by ring : Real.cos t * Real.sin t + (-Real.sin t) * Real.cos t = 0)
      · simp [g, Matrix.mul_apply, Fin.sum_univ_three]
      · simpa [g, Matrix.mul_apply, Fin.sum_univ_three] using
          (by ring : Real.sin t * Real.cos t + Real.cos t * (-Real.sin t) = 0)
      · simpa [g, Matrix.mul_apply, Fin.sum_univ_three, sq] using
          (show Real.sin t ^ 2 + Real.cos t ^ 2 = 1 from by
            rw [add_comm]; exact Real.cos_sq_add_sin_sq t)
    · simp only [g, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h := Real.cos_sq_add_sin_sq t
      nlinarith [h]
  have hgt_mul : ∀ t : ℝ, g t * (g t)ᵀ = 1 := fun t ↦ by
    have hmem := hg_so3 t
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hmem
    exact hmem.1
  have htg_mul : ∀ t : ℝ, (g t)ᵀ * g t = 1 := fun t ↦ by
    have hmem := hg_so3 t
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hmem
    exact hmem.1
  have hu : ∀ t : ℝ, IsUnit (g t) := fun t ↦ isUnit_of_mul_eq_one (hgt_mul t)
  have hginv : ∀ t : ℝ, (g t)⁻¹ = (g t)ᵀ := fun t ↦ Matrix.inv_eq_right_inv (hgt_mul t)
  have hμ₀_so : μ₀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := TauCeti.crossProductMatrix_mem_so _
  have hμ₀_tr : μ₀ᵀ = -μ₀ := (LieAlgebra.Orthogonal.mem_so _ _ _).mp hμ₀_so
  have hξ_so : ξ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := TauCeti.crossProductMatrix_mem_so _
  have hξ_tr : ξᵀ = -ξ := (LieAlgebra.Orthogonal.mem_so _ _ _).mp hξ_so
  have hξval : ξ = !![0, 0, 0; 0, 0, -1; 0, 1, 0] := by
    dsimp only [ξ]; rw [TauCeti.crossProductMatrix_apply]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hμ_so : ∀ t : ℝ, μ t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := fun t ↦ by
    rw [LieAlgebra.Orthogonal.mem_so]
    dsimp only [μ]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hμ₀_tr]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  let E0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  let Ec : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 1]
  let Es : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
  have hg_decomp : g = fun t ↦ E0 + (Real.cos t • Ec + Real.sin t • Es) := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [g, E0, Ec, Es]
  have hgt_decomp : (fun t ↦ (g t)ᵀ) = fun t ↦ E0 + (Real.cos t • Ec - Real.sin t • Es) := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [g, E0, Ec, Es]
  have hg : ∀ t : ℝ, HasDerivAt g (g t * ξ) t := fun t ↦ by
    rw [hg_decomp]
    refine ((hasDerivAt_const t E0).add
      (((Real.hasDerivAt_cos t).smul_const Ec).add
        ((Real.hasDerivAt_sin t).smul_const Es))).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E0, Ec, Es, hξval, Matrix.mul_apply, Fin.sum_univ_three]
  have hcomm : ∀ t : ℝ, g t * ξ = ξ * g t := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, hξval, Matrix.mul_apply, Fin.sum_univ_three]
  have hcomm_tr : ∀ t : ℝ, ξ * (g t)ᵀ = (g t)ᵀ * ξ := fun t ↦ by
    have h := congrArg Matrix.transpose (hcomm t)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hξ_tr] at h
    calc ξ * (g t)ᵀ = -(-ξ * (g t)ᵀ) := by rw [Matrix.neg_mul, neg_neg]
      _ = -((g t)ᵀ * -ξ) := by rw [← h]
      _ = (g t)ᵀ * ξ := by rw [Matrix.mul_neg, neg_neg]
  have hμ_deriv : ∀ t : ℝ, HasDerivAt μ ⁅ξ, μ t⁆ t := fun t ↦ by
    have hgt : HasDerivAt (fun s ↦ (g s)ᵀ) ((g t * ξ)ᵀ) t := by
      rw [hgt_decomp]
      refine ((hasDerivAt_const t E0).add
        (((Real.hasDerivAt_cos t).smul_const Ec).sub
          ((Real.hasDerivAt_sin t).smul_const Es))).congr_deriv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [g, Ec, Es, hξval]
    refine (((hg t).mul (hasDerivAt_const t μ₀)).mul hgt).congr_deriv ?_
    have hbr : ⁅ξ, μ t⁆ = ξ * μ t - μ t * ξ := rfl
    change (g t * ξ * μ₀ + g t * 0) * (g t)ᵀ + g t * μ₀ * (g t * ξ)ᵀ = ⁅ξ, μ t⁆
    rw [hbr, Matrix.transpose_mul, hξ_tr, Matrix.mul_zero, add_zero, Matrix.neg_mul]
    calc (g t * ξ * μ₀) * (g t)ᵀ + (g t * μ₀) * -(ξ * (g t)ᵀ)
        = (g t * ξ) * ((g t)ᵀ * g t) * μ₀ * (g t)ᵀ - g t * μ₀ * ((g t)ᵀ * g t) * ξ * (g t)ᵀ := by
          rw [htg_mul t]; simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_assoc]
          abel
      _ = ξ * (g t * μ₀ * (g t)ᵀ) - (g t * μ₀ * (g t)ᵀ) * ξ := by
          rw [htg_mul t, Matrix.mul_one, Matrix.mul_one, hcomm t]
          simp only [Matrix.mul_assoc, hcomm_tr t]
  have hg0 : g 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g]
  have hμ0 : μ 0 = μ₀ := by simp [μ, hg0]
  have hinv0 : HasDerivAt (fun t ↦ (g t)⁻¹) (-ξ) 0 := by
    simpa [hg0] using hasDerivAt_inv_apply (hg 0) (hu 0)
  have hprod : HasDerivAt (fun t ↦ g t * μ t * (g t)⁻¹) ((2 : ℝ) • ⁅ξ, μ₀⁆) 0 := by
    refine (((hg 0).mul (hμ_deriv 0)).mul hinv0).congr_deriv ?_
    have hbr : ⁅ξ, μ₀⁆ = ξ * μ₀ - μ₀ * ξ := rfl
    change (g 0 * ξ * μ 0 + g 0 * ⁅ξ, μ 0⁆) * (g 0)⁻¹ + (g 0 * μ 0) * (-ξ) = (2 : ℝ) • ⁅ξ, μ₀⁆
    rw [hg0, hμ0, inv_one, Matrix.one_mul, Matrix.mul_one, hbr]
    ext i j; simp; ring
  have hne : (2 : ℝ) • ⁅ξ, μ₀⁆ ≠ 0 := by
    have hlie := congrArg Subtype.val (TauCeti.lie_soThreeEquiv (R := ℝ) ![1, 0, 0] ![0, 1, 0])
    have hmat : ⁅ξ, μ₀⁆ = TauCeti.crossProductMatrix ℝ (![1, 0, 0] ⨯₃ ![0, 1, 0]) := by
      rw [LieSubalgebra.coe_bracket, TauCeti.coe_soThreeEquiv, TauCeti.coe_soThreeEquiv,
        TauCeti.coe_soThreeEquiv] at hlie
      exact hlie
    intro heq
    have h10 := congrFun (congrFun heq 1) 0
    rw [hmat, TauCeti.crossProductMatrix_apply] at h10
    simp [cross_apply] at h10
  have hne_pi4 :
      g (Real.pi / 4) * μ (Real.pi / 4) * (g (Real.pi / 4))⁻¹ ≠ g 0 * μ 0 * (g 0)⁻¹ := by
    intro heq
    have h02 := congrFun (congrFun heq 0) 2
    rw [hginv (Real.pi / 4), hg0, inv_one, hμ0, Matrix.one_mul, Matrix.mul_one] at h02
    simp only [μ, g, μ₀, TauCeti.crossProductMatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h02
    norm_num at h02
  exact ⟨hg_so3, hμ_so, hg, hμ_deriv, hu, hprod, hne, hne_pi4⟩

/-- **Sharp Positive Repair 5a**: Whenever `g'(t) = g(t) * ξ`, `μ'(t) = μ'`, and `g(t)` is a unit,
`d/dt (g(t) * μ(t) * g(t)⁻¹) = g(t) * (μ' + ⁅ξ, μ(t)⁆) * g(t)⁻¹`, so similarity constancy
at `t` holds if and only if `μ' = -⁅ξ, μ(t)⁆`. -/
theorem erratum5_hasDerivAt_conj_eq_zero_iff {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {g μ : ℝ → Matrix n n 𝕜} {ξ μ' : Matrix n n 𝕜} {t : ℝ}
    (hg : HasDerivAt g (g t * ξ) t) (hμ : HasDerivAt μ μ' t) (hu : IsUnit (g t)) :
    HasDerivAt (fun s ↦ g s * μ s * (g s)⁻¹) (g t * (μ' + ⁅ξ, μ t⁆) * (g t)⁻¹) t ∧
      (HasDerivAt (fun s ↦ g s * μ s * (g s)⁻¹) 0 t ↔ μ' = -⁅ξ, μ t⁆) := by
  have hd : IsUnit (g t).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hder : HasDerivAt (fun s ↦ g s * μ s * (g s)⁻¹) (g t * (μ' + ⁅ξ, μ t⁆) * (g t)⁻¹) t := by
    refine ((hg.mul hμ).mul (hasDerivAt_inv_apply hg hu)).congr_deriv ?_
    have hbr : ⁅ξ, μ t⁆ = ξ * μ t - μ t * ξ := rfl
    rw [hbr]
    change (g t * ξ * μ t + g t * μ') * (g t)⁻¹ +
        (g t * μ t) * -((g t)⁻¹ * (g t * ξ) * (g t)⁻¹) = _
    calc (g t * ξ * μ t + g t * μ') * (g t)⁻¹ + (g t * μ t) * -((g t)⁻¹ * (g t * ξ) * (g t)⁻¹)
        = g t * (μ' + ξ * μ t) * (g t)⁻¹ - g t * μ t * ((g t)⁻¹ * g t) * ξ * (g t)⁻¹ := by
          noncomm_ring
      _ = g t * (μ' + (ξ * μ t - μ t * ξ)) * (g t)⁻¹ := by
          rw [nonsing_inv_mul _ hd, Matrix.mul_one]; noncomm_ring
  refine ⟨hder, ⟨fun h0 ↦ ?_, fun hneg ↦ ?_⟩⟩
  · have hconj := congrArg (fun M ↦ (g t)⁻¹ * M * g t) (h0.unique hder)
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hconj
    have hcancel : (g t)⁻¹ * (g t * (μ' + ⁅ξ, μ t⁆) * (g t)⁻¹) * g t = μ' + ⁅ξ, μ t⁆ := by
      calc (g t)⁻¹ * (g t * (μ' + ⁅ξ, μ t⁆) * (g t)⁻¹) * g t
          = ((g t)⁻¹ * g t) * (μ' + ⁅ξ, μ t⁆) * ((g t)⁻¹ * g t) := by simp only [Matrix.mul_assoc]
        _ = μ' + ⁅ξ, μ t⁆ := by rw [nonsing_inv_mul _ hd, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel] at hconj; exact eq_neg_of_add_eq_zero_left hconj.symm
  · subst hneg; exact hasDerivAt_conj_eq_zero_of_hasDerivAt_bracket hg hμ hu

/-- **Sharp Positive Repair 5b (Right-trivialized companion)**: If `g'(t) = ξ * g(t)` (`g' g⁻¹ = ξ`)
and `μ'(t) = +⁅ξ, μ(t)⁆` with `g(t)` invertible, then `(g(t)⁻¹ * μ(t) * g(t))' = 0`. -/
theorem erratum5_hasDerivAt_inv_conj_eq_zero_of_right_triv {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {g μ : ℝ → Matrix n n 𝕜} {ξ : Matrix n n 𝕜} {t : ℝ}
    (hg : HasDerivAt g (ξ * g t) t) (hμ : HasDerivAt μ ⁅ξ, μ t⁆ t) (hu : IsUnit (g t)) :
    HasDerivAt (fun s ↦ (g s)⁻¹ * μ s * g s) 0 t := by
  have hd : IsUnit (g t).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine (((hasDerivAt_inv_apply hg hu).mul hμ).mul hg).congr_deriv ?_
  have hbr : ⁅ξ, μ t⁆ = ξ * μ t - μ t * ξ := rfl
  rw [hbr]
  change (-((g t)⁻¹ * (ξ * g t) * (g t)⁻¹) * μ t + (g t)⁻¹ * (ξ * μ t - μ t * ξ)) * g t +
      ((g t)⁻¹ * μ t) * (ξ * g t) = 0
  calc _ = -((g t)⁻¹ * ξ * (g t * (g t)⁻¹) * μ t * g t) +
          ((g t)⁻¹ * ξ * μ t * g t - (g t)⁻¹ * μ t * ξ * g t) + (g t)⁻¹ * μ t * ξ * g t := by
        noncomm_ring
    _ = 0 := by rw [mul_nonsing_inv _ hd, Matrix.mul_one]; noncomm_ring

end Erratum5

/-! ### Erratum 6: Toda Extended Hamiltonian Factor of 2 (`numerics.tex:94`) -/

section Erratum6

/-- Periodic Toda skew-projection operator `B(W)` on `n × n` real matrices (`numerics.tex:85-92`):
keeps `W_{i, i+1}`, negates `W_{i+1, i}`, puts `-W_{0, n-1}` at `(0, n-1)` and `+W_{n-1, 0}` at
`(n-1, 0)`, and zeroes all other entries. -/
def todaBOp {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then W i j
    else if i.1 = j.1 + 1 then -W i j
    else if i.1 = 0 ∧ j.1 + 1 = n then -W i j
    else if j.1 = 0 ∧ i.1 + 1 = n then W i j
    else 0

/-- Definitional unfolding of `todaBOp`. -/
theorem todaBOp_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    todaBOp W = Matrix.of fun i j ↦
      if j.1 = i.1 + 1 then W i j else if i.1 = j.1 + 1 then -W i j
      else if i.1 = 0 ∧ j.1 + 1 = n then -W i j
      else if j.1 = 0 ∧ i.1 + 1 = n then W i j else 0 := by rfl

/-- Entrywise evaluation of `todaBOp`. -/
@[simp, grind =]
theorem todaBOp_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    todaBOp W i j =
      if j.1 = i.1 + 1 then W i j else if i.1 = j.1 + 1 then -W i j
      else if i.1 = 0 ∧ j.1 + 1 = n then -W i j
      else if j.1 = 0 ∧ i.1 + 1 = n then W i j else 0 := by rfl

/-- Toda kinetic Hamiltonian `H(W) = 2 * tr(W^2)` (`numerics.tex:57`). -/
noncomputable def todaH {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ := 2 * (W * W).trace

/-- Definitional unfolding of `todaH`. -/
theorem todaH_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : todaH W = 2 * (W * W).trace := by rfl

/-- Paper's extended Toda Hamiltonian `H̃(W) = -tr(Wᵀ * B(W)) + H(W)` (`numerics.tex:94`). -/
noncomputable def todaHtilde {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(Wᵀ * todaBOp W).trace + todaH W

/-- Definitional unfolding of `todaHtilde`. -/
theorem todaHtilde_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    todaHtilde W = -(Wᵀ * todaBOp W).trace + todaH W := by rfl

/-- Repaired extended Toda Hamiltonian `H̃_rep(W) = -(1 / 2) * tr(Wᵀ * B(W)) + H(W)` whose
Frobenius Lie--Poisson flow yields `W' = [B(W), W]` without an extra factor of 2. -/
noncomputable def todaHtildeRepaired {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Wᵀ * todaBOp W).trace + todaH W

/-- Definitional unfolding of `todaHtildeRepaired`. -/
theorem todaHtildeRepaired_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    todaHtildeRepaired W = -(1 / 2 : ℝ) * (Wᵀ * todaBOp W).trace + todaH W := by rfl

/-- Initial `4 × 4` periodic Toda matrix `W₀` from `numerics.tex:99` (`a_i = b_i = (-1)^i` for
`i = 1, …, 4`). -/
def todaW0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (-1 : ℝ) ^ (i.1 + 1) else if j.1 = i.1 + 1 then (-1 : ℝ) ^ (i.1 + 1)
    else if i.1 = j.1 + 1 then (-1 : ℝ) ^ (j.1 + 1)
    else if (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 0) then 1 else 0

/-- Entrywise evaluation of `todaW0`. -/
@[simp, grind =]
theorem todaW0_apply (i j : Fin 4) :
    todaW0 i j =
      if i = j then (-1 : ℝ) ^ (i.1 + 1) else if j.1 = i.1 + 1 then (-1 : ℝ) ^ (i.1 + 1)
      else if i.1 = j.1 + 1 then (-1 : ℝ) ^ (j.1 + 1)
      else if (i.1 = 0 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 0) then 1 else 0 := by rfl

private lemma inner_todaBOp_symm {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ (todaBOp U) V = inner ℝ U (todaBOp V) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [todaBOp_apply, todaBOp_apply]; split_ifs <;> ring

private lemma todaBOp_transpose_of_symm {n : ℕ} (hn : 3 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : Wᵀ = W) : (todaBOp W)ᵀ = -todaBOp W := by
  ext i j
  have hsym : W j i = W i j := congrFun (congrFun hW i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, todaBOp_apply, hsym]
  by_cases h1 : i.1 = j.1 + 1
  · have h2 : ¬(j.1 = i.1 + 1) := by omega
    simp only [eq_true h1, eq_false h2, ↓reduceIte, neg_neg]
  · by_cases h2 : j.1 = i.1 + 1
    · simp only [eq_false h1, eq_true h2, ↓reduceIte]
    · by_cases h3 : j.1 = 0 ∧ i.1 + 1 = n
      · have h4 : ¬(i.1 = 0 ∧ j.1 + 1 = n) := by rcases h3 with ⟨-, h3b⟩; rintro ⟨h4a, -⟩; omega
        simp only [eq_false h1, eq_false h2, eq_true h3, eq_false h4, ↓reduceIte]
      · by_cases h4 : i.1 = 0 ∧ j.1 + 1 = n
        · simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, ↓reduceIte, neg_neg]
        · simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceIte, neg_zero]

section TodaCalculus

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

private noncomputable def todaGradCLM (n : ℕ) (c : ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ (4 : ℝ) • Wᵀ + c • todaBOp W
      map_add' := fun A B ↦ by
        ext i j; simp only [Matrix.add_apply, Matrix.transpose_add, Matrix.smul_apply,
          todaBOp_apply, smul_eq_mul]; split_ifs <;> ring
      map_smul' := fun r A ↦ by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, transpose_real_smul_ev,
          todaBOp_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

private lemma todaGradCLM_symm (n : ℕ) (c : ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ (todaGradCLM n c U) V = inner ℝ U (todaGradCLM n c V) := by
  change inner ℝ ((4 : ℝ) • Uᵀ + c • todaBOp U) V = inner ℝ U ((4 : ℝ) • Vᵀ + c • todaBOp V)
  rw [inner_add_left, inner_add_right, frobInnerSmulLeft, frobInnerSmulLeft,
    frobInnerSmulRight, frobInnerSmulRight, inner_todaBOp_symm]
  have htr : inner ℝ Uᵀ V = inner ℝ U Vᵀ := by
    rw [frobeniusRealInner_eq_trace, frobeniusRealInner_eq_trace,
      conjTransposeRealEqTranspose, conjTransposeRealEqTranspose, RCLike.re_to_real,
      RCLike.re_to_real, Matrix.transpose_transpose, Matrix.trace_mul_comm,
      ← Matrix.trace_transpose, Matrix.transpose_mul]
  rw [htr]

private lemma hasFDerivAt_todaQuad {n : ℕ} (c : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ c * (Xᵀ * todaBOp X).trace + 2 * (X * X).trace)
      (frobeniusRealDualCLM ((4 : ℝ) • Wᵀ + (2 * c) • todaBOp W)) W := by
  have heq : (fun X : Matrix (Fin n) (Fin n) ℝ ↦ c * (Xᵀ * todaBOp X).trace + 2 * (X * X).trace) =
      fun X ↦ (1 / 2 : ℝ) * inner ℝ (todaGradCLM n (2 * c) X) X := by
    ext X; change _ = (1 / 2 : ℝ) * inner ℝ ((4 : ℝ) • Xᵀ + (2 * c) • todaBOp X) X
    have h1 : inner ℝ Xᵀ X = (X * X).trace := by
      rw [frobeniusRealInner_eq_trace, conjTransposeRealEqTranspose,
        Matrix.transpose_transpose, RCLike.re_to_real]
    have h2 : inner ℝ (todaBOp X) X = (Xᵀ * todaBOp X).trace := by
      rw [real_inner_comm, frobeniusRealInner_eq_trace, conjTransposeRealEqTranspose,
        RCLike.re_to_real]
    rw [inner_add_left, frobInnerSmulLeft, frobInnerSmulLeft, h1, h2]; ring
  rw [heq]
  exact hasFDerivAt_quadraticForm (todaGradCLM n (2 * c)) (todaGradCLM_symm n (2 * c)) W

/-- Exact Fr\'echet derivative of `todaHtilde`: its Frobenius gradient at `W` is
`4 • Wᵀ - 2 • todaBOp W`. -/
theorem hasFDerivAt_todaHtilde {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt todaHtilde (frobeniusRealDualCLM ((4 : ℝ) • Wᵀ - (2 : ℝ) • todaBOp W)) W := by
  rw [show (todaHtilde : Matrix (Fin n) (Fin n) ℝ → ℝ) =
    fun X ↦ (-1) * (Xᵀ * todaBOp X).trace + 2 * (X * X).trace from by
      ext X; rw [todaHtilde_def, todaH_def]; ring]
  exact (hasFDerivAt_todaQuad (-1) W).congr_fderiv (by congr 1; ext i j; simp; ring)

/-- Exact Fr\'echet derivative of `todaHtildeRepaired`: its Frobenius gradient at `W` is
`4 • Wᵀ - todaBOp W`. -/
theorem hasFDerivAt_todaHtildeRepaired {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt todaHtildeRepaired (frobeniusRealDualCLM ((4 : ℝ) • Wᵀ - todaBOp W)) W := by
  rw [show (todaHtildeRepaired : Matrix (Fin n) (Fin n) ℝ → ℝ) =
    fun X ↦ (-(1 / 2 : ℝ)) * (Xᵀ * todaBOp X).trace + 2 * (X * X).trace from by
      ext X; rw [todaHtildeRepaired_def, todaH_def]]
  exact (hasFDerivAt_todaQuad (-(1 / 2 : ℝ)) W).congr_fderiv (by congr 1; ext i j; simp; ring)

/-- **Disproof of Erratum 6 (`numerics.tex:94`, factor-of-2 Toda discrepancy)**:
At the symmetric `4 × 4` initial matrix `todaW0` (`numerics.tex:99`), the paper's extended
Hamiltonian `todaHtilde` has Frobenius gradient `4 • todaW0ᵀ - 2 • todaBOp todaW0`, so its
Lie--Poisson vector field is `2 • ⁅todaBOp todaW0, todaW0⁆ ≠ ⁅todaBOp todaW0, todaW0⁆`. -/
theorem erratum6_toda_factor_two_discrepancy :
    todaW0ᵀ = todaW0 ∧
      HasFDerivAt todaHtilde
        (frobeniusRealDualCLM ((4 : ℝ) • todaW0ᵀ - (2 : ℝ) • todaBOp todaW0)) todaW0 ∧
      ⁅((4 : ℝ) • todaW0ᵀ - (2 : ℝ) • todaBOp todaW0)ᵀ, todaW0⁆ =
        (2 : ℝ) • ⁅todaBOp todaW0, todaW0⁆ ∧
      ⁅((4 : ℝ) • todaW0ᵀ - (2 : ℝ) • todaBOp todaW0)ᵀ, todaW0⁆ ≠
        ⁅todaBOp todaW0, todaW0⁆ := by
  have hsym : todaW0ᵀ = todaW0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [todaW0_apply]
  have hBtr : (todaBOp todaW0)ᵀ = -todaBOp todaW0 := todaBOp_transpose_of_symm (by norm_num) hsym
  have hbr_eq : ⁅((4 : ℝ) • todaW0ᵀ - (2 : ℝ) • todaBOp todaW0)ᵀ, todaW0⁆ =
      (2 : ℝ) • ⁅todaBOp todaW0, todaW0⁆ := by
    rw [Matrix.transpose_sub, transpose_real_smul_ev, transpose_real_smul_ev,
      Matrix.transpose_transpose, hBtr, smul_neg, sub_neg_eq_add, add_lie, smul_lie, lie_self,
      smul_zero, zero_add, smul_lie]
  refine ⟨hsym, hasFDerivAt_todaHtilde todaW0, hbr_eq, fun heq ↦ ?_⟩
  rw [hbr_eq] at heq; have h01 := congrFun (congrFun heq 0) 1
  have hbr : ∀ X Y : Matrix (Fin 4) (Fin 4) ℝ, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
  simp only [hbr, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
    todaBOp_apply, todaW0_apply, smul_eq_mul] at h01; norm_num at h01

/-- **Sharp Positive Repair 6 (`numerics.tex:94`, repaired Toda extended Hamiltonian)**:
Replacing `-tr(Wᵀ B(W))` by `-(1 / 2) tr(Wᵀ B(W))` in `todaHtildeRepaired` preserves `todaH` on
every symmetric `n × n` real matrix `W` with `n ≥ 3` (`Wᵀ = W`) and yields the exact Lie--Poisson
flow `⁅(∇todaHtildeRepaired W)ᵀ, W⁆ = ⁅todaBOp W, W⁆`. -/
theorem erratum6_toda_repaired_flow {n : ℕ} (hn : 3 ≤ n) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : Wᵀ = W) :
    todaHtildeRepaired W = todaH W ∧
      HasFDerivAt todaHtildeRepaired (frobeniusRealDualCLM ((4 : ℝ) • Wᵀ - todaBOp W)) W ∧
      ⁅((4 : ℝ) • Wᵀ - todaBOp W)ᵀ, W⁆ = ⁅todaBOp W, W⁆ := by
  have hBtr : (todaBOp W)ᵀ = -todaBOp W := todaBOp_transpose_of_symm hn hW
  have htr0 : (Wᵀ * todaBOp W).trace = 0 := by
    have h1 : inner ℝ W (todaBOp W) = (Wᵀ * todaBOp W).trace := by
      rw [frobeniusRealInner_eq_trace, conjTransposeRealEqTranspose, RCLike.re_to_real]
    have h2 : inner ℝ W (todaBOp W) = -inner ℝ W (todaBOp W) := by
      calc inner ℝ W (todaBOp W)
          = inner ℝ Wᵀ (todaBOp W)ᵀ := by
            rw [← conjTransposeRealEqTranspose, ← conjTransposeRealEqTranspose,
              frobeniusRealInner_conjTranspose]
        _ = -inner ℝ W (todaBOp W) := by rw [hW, hBtr, inner_neg_right]
    linarith
  refine ⟨by rw [todaHtildeRepaired_def, htr0, mul_zero, zero_add],
    hasFDerivAt_todaHtildeRepaired W, ?_⟩
  rw [Matrix.transpose_sub, transpose_real_smul_ev, Matrix.transpose_transpose, hBtr,
    sub_neg_eq_add, add_lie, smul_lie, lie_self, smul_zero, zero_add]

end TodaCalculus

end Erratum6

end Papers.arxiv_2112_13721

end
