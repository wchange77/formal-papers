module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-Driven Model Selections of Second-Order Particle Dynamics via Integrating Gaussian
   Processes with Low-Dimensional Interacting Structures", arXiv:2311.00902 (v1),
   https://arxiv.org/abs/2311.00902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2311_00902.GaussianPosterior
public import Papers.arxiv_2311_00902.SamplingOperator

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Basis Representation and Representer Theorem for Second-Order Particle Dynamics

This module formalizes Section 3.1 and
Appendix D of `arXiv:2311.00902v1` on the product
reproducing kernel Hilbert space $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$, proved under
standard Lean axioms:

* `Papers.arxiv_2311_00902.rescaledPriorKernel`,
  `Papers.arxiv_2311_00902.regForceCovMatrixE`, `Papers.arxiv_2311_00902.regForceCovMatrixA`,
  `Papers.arxiv_2311_00902.representerCoeffE`, `Papers.arxiv_2311_00902.representerCoeffA`,
  `Papers.arxiv_2311_00902.unscaledRepresenterCoeffE`,
  `Papers.arxiv_2311_00902.unscaledRepresenterCoeffA`,
  `Papers.arxiv_2311_00902.representerCoeff_eq_unscaled_of_eq`: rescaled Gaussian-process prior
  kernels, channel-weighted regularized covariance matrices, exact $(\lambda^E, \lambda^A)$
  basis-coefficient vectors, and their reduction to `\label{eq:solution1}` / `\label{solution1}`
  when $\lambda^E = \lambda^A$.
* `Papers.arxiv_2311_00902.normalOp_mem_sampleSubspace`,
  `Papers.arxiv_2311_00902.isUnit_det_rMatX_gram_add_smul_one`,
  `Papers.arxiv_2311_00902.isUnit_det_rMatV_gram_add_smul_one`,
  `Papers.arxiv_2311_00902.representerCoeff_normal_matrix_system`,
  `Papers.arxiv_2311_00902.krrMinimizer_eq_basis_sum`,
  `Papers.arxiv_2311_00902.krrMinimizer_eq_unscaled_basis_sum_of_eq`: invariance of the
  empirical kernel-span subspaces under $B_M$, invertibility of the diagonal Gram blocks, the
  $2 \times 2$ normal-equation block system, and the finite kernel-section basis
  representation of `krrMinimizer`.
* `Papers.arxiv_2311_00902.representer_theorem`,
  `Papers.arxiv_2311_00902.representer_theorem_unscaled_of_eq`: equivalence of the GP posterior
  mean under rescaled priors and `krrMinimizer` for all $\lambda^E, \lambda^A, \sigma > 0$.
* `Papers.arxiv_2311_00902.representer_unequal_lambda_counterexample`,
  `Papers.arxiv_2311_00902.exists_joint_gp_krr_witness`: concrete Moore–Aronszajn Mercer-kernel
  RKHS counterexample for $\lambda^E \ne \lambda^A$ (`Papers/arxiv_2311_00902/README.md`,
  `## Formalization Notes` §1) and joint probability-space non-vacuity witness realizing the GP
  prior, i.i.d. noise, conditional distributions, and Representer Theorem together.

## Source correspondence

* Section 3.1, `\label{representerthm}` (`ms.tex:944–962`), `\label{solutionformat}`
  (`ms.tex:952`), and `\label{eq:solution1}` (`ms.tex:956–959`).
* Appendix D, `\label{representerthm2}` (`ms.tex:2323–2381`), `\label{solution1}` (`ms.tex:2334`),
  `\label{brep}` (`ms.tex:2355`), `\label{mtxid}` (`ms.tex:2360–2363`), and `ms.tex:2386–2398`.
* See `Papers/arxiv_2311_00902/README.md` (`## Formalization Notes` §1) for the cross-channel
  regularization ratios $\lambda^E / \lambda^A$ and $\lambda^A / \lambda^E$ when
  $\lambda^E \ne \lambda^A$.
-/

public section

namespace Papers.arxiv_2311_00902

open ContinuousLinearMap
open scoped RealInnerProductSpace Matrix

/-! ### Rescaled prior kernels, weighted covariance matrices, and basis-coefficient vectors -/

/-- Rescaled Gaussian-process prior covariance kernel $\tilde{K} = \frac{\sigma^2 K}{MNL\lambda}$
from `\label{representerthm}` (`ms.tex:945`, `ms.tex:2387`). -/
noncomputable def rescaledPriorKernel (M L N : ℕ) (σ lam : ℝ) {R : ℝ}
    (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) :
    Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ :=
  ((σ ^ 2) / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lam)) • K

theorem rescaledPriorKernel_def (M L N : ℕ) (σ lam : ℝ) {R : ℝ}
    (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) :
    rescaledPriorKernel M L N σ lam K =
      ((σ ^ 2) / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lam)) • K := by rfl

@[simp]
theorem rescaledPriorKernel_apply (M L N : ℕ) (σ lam : ℝ) {R : ℝ}
    (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ) (r r' : Set.Icc (0 : ℝ) R) :
    rescaledPriorKernel M L N σ lam K r r' =
      ((σ ^ 2) / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lam)) * K r r' := by rfl

theorem isMercerKernel_rescaledPriorKernel (M L N : ℕ) (σ : ℝ) {lam R : ℝ}
    (hlam : 0 ≤ lam) {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hK : IsMercerKernel R K) :
    IsMercerKernel R (rescaledPriorKernel M L N σ lam K) := by
  rw [isMercerKernel_iff] at hK ⊢
  have hc : 0 ≤ (σ ^ 2) / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lam) := by positivity
  refine ⟨?_, hK.2.smul hc⟩
  change Continuous (fun p : Set.Icc (0 : ℝ) R × Set.Icc (0 : ℝ) R ↦
    ((σ ^ 2) / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lam)) * Function.uncurry K p)
  exact continuous_const.mul hK.1

section Coefficients

variable {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
  (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
  (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)

/-- Energy-channel regularized interaction-force covariance matrix
(`Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §1; `\label{eq:solution1}`). -/
noncomputable def regForceCovMatrixE (lamE lamA : ℝ) :
    Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ :=
  forceCovMatrix R hR KE ((lamE / lamA) • KA) Y + (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1

theorem regForceCovMatrixE_def (lamE lamA : ℝ) :
    regForceCovMatrixE R hR KE KA Y lamE lamA =
      forceCovMatrix R hR KE ((lamE / lamA) • KA) Y +
        (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1 := by rfl

@[simp]
theorem regForceCovMatrixE_apply (lamE lamA : ℝ) (row col : TrajIdx M L N d) :
    regForceCovMatrixE R hR KE KA Y lamE lamA row col =
      (forceCovMatrix R hR KE ((lamE / lamA) • KA) Y +
        (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1) row col := by rfl

/-- Alignment-channel regularized interaction-force covariance matrix
(`Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §1; `\label{eq:solution1}`). -/
noncomputable def regForceCovMatrixA (lamE lamA : ℝ) :
    Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ :=
  forceCovMatrix R hR ((lamA / lamE) • KE) KA Y + (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1

theorem regForceCovMatrixA_def (lamE lamA : ℝ) :
    regForceCovMatrixA R hR KE KA Y lamE lamA =
      forceCovMatrix R hR ((lamA / lamE) • KE) KA Y +
        (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1 := by rfl

@[simp]
theorem regForceCovMatrixA_apply (lamE lamA : ℝ) (row col : TrajIdx M L N d) :
    regForceCovMatrixA R hR KE KA Y lamE lamA row col =
      (forceCovMatrix R hR ((lamA / lamE) • KE) KA Y +
        (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1) row col := by rfl

/-- Exact energy-channel basis-coefficient vector $\hat{\mathbf{c}}_{r^x} \in \mathbb{R}^{MLN^2}$
for general $\lambda^E, \lambda^A > 0$ (`\label{eq:solution1}`;
`Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §1). -/
noncomputable def representerCoeffE (lamE lamA : ℝ) : TrajPairIdx M L N → ℝ :=
  (N : ℝ)⁻¹ • ((rMatX Y)ᵀ *ᵥ ((forceCovMatrix R hR KE ((lamE / lamA) • KA) Y +
      (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
    fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2))

theorem representerCoeffE_def (lamE lamA : ℝ) :
    representerCoeffE R hR KE KA Y Z lamE lamA =
      (N : ℝ)⁻¹ • ((rMatX Y)ᵀ *ᵥ ((forceCovMatrix R hR KE ((lamE / lamA) • KA) Y +
          (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
        fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) := by rfl

@[simp]
theorem representerCoeffE_apply (lamE lamA : ℝ) (p : TrajPairIdx M L N) :
    representerCoeffE R hR KE KA Y Z lamE lamA p =
      (N : ℝ)⁻¹ * (((rMatX Y)ᵀ *ᵥ ((forceCovMatrix R hR KE ((lamE / lamA) • KA) Y +
          (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
        fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) p) := by rfl

/-- Exact alignment-channel basis-coefficient vector $\hat{\mathbf{c}}_{r^v} \in
\mathbb{R}^{MLN^2}$ for general $\lambda^E, \lambda^A > 0$ (`\label{eq:solution1}`;
`Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §1). -/
noncomputable def representerCoeffA (lamE lamA : ℝ) : TrajPairIdx M L N → ℝ :=
  (N : ℝ)⁻¹ • ((rMatV Y)ᵀ *ᵥ ((forceCovMatrix R hR ((lamA / lamE) • KE) KA Y +
      (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
    fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2))

theorem representerCoeffA_def (lamE lamA : ℝ) :
    representerCoeffA R hR KE KA Y Z lamE lamA =
      (N : ℝ)⁻¹ • ((rMatV Y)ᵀ *ᵥ ((forceCovMatrix R hR ((lamA / lamE) • KE) KA Y +
          (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
        fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) := by rfl

@[simp]
theorem representerCoeffA_apply (lamE lamA : ℝ) (p : TrajPairIdx M L N) :
    representerCoeffA R hR KE KA Y Z lamE lamA p =
      (N : ℝ)⁻¹ * (((rMatV Y)ᵀ *ᵥ ((forceCovMatrix R hR ((lamA / lamE) • KE) KA Y +
          (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
        fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) p) := by rfl

/-- Unscaled energy-channel coefficient formula in `\label{eq:solution1}` (`ms.tex:957`) and
`\label{solution1}` (`ms.tex:2335`), coinciding with `representerCoeffE` when
$\lambda^E = \lambda^A$. -/
noncomputable def unscaledRepresenterCoeffE (lamE : ℝ) : TrajPairIdx M L N → ℝ :=
  (N : ℝ)⁻¹ • ((rMatX Y)ᵀ *ᵥ ((forceCovMatrix R hR KE KA Y +
      (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
    fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2))

theorem unscaledRepresenterCoeffE_def (lamE : ℝ) :
    unscaledRepresenterCoeffE R hR KE KA Y Z lamE =
      (N : ℝ)⁻¹ • ((rMatX Y)ᵀ *ᵥ ((forceCovMatrix R hR KE KA Y +
          (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
        fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) := by rfl

@[simp]
theorem unscaledRepresenterCoeffE_apply (lamE : ℝ) (p : TrajPairIdx M L N) :
    unscaledRepresenterCoeffE R hR KE KA Y Z lamE p =
      (N : ℝ)⁻¹ * (((rMatX Y)ᵀ *ᵥ ((forceCovMatrix R hR KE KA Y +
          (lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
        fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) p) := by rfl

/-- Unscaled alignment-channel coefficient formula in `\label{eq:solution1}` (`ms.tex:958`) and
`\label{solution1}` (`ms.tex:2336`), coinciding with `representerCoeffA` when
$\lambda^E = \lambda^A$. -/
noncomputable def unscaledRepresenterCoeffA (lamA : ℝ) : TrajPairIdx M L N → ℝ :=
  (N : ℝ)⁻¹ • ((rMatV Y)ᵀ *ᵥ ((forceCovMatrix R hR KE KA Y +
      (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
    fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2))

theorem unscaledRepresenterCoeffA_def (lamA : ℝ) :
    unscaledRepresenterCoeffA R hR KE KA Y Z lamA =
      (N : ℝ)⁻¹ • ((rMatV Y)ᵀ *ᵥ ((forceCovMatrix R hR KE KA Y +
          (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
        fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) := by rfl

@[simp]
theorem unscaledRepresenterCoeffA_apply (lamA : ℝ) (p : TrajPairIdx M L N) :
    unscaledRepresenterCoeffA R hR KE KA Y Z lamA p =
      (N : ℝ)⁻¹ * (((rMatV Y)ᵀ *ᵥ ((forceCovMatrix R hR KE KA Y +
          (lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)) • 1)⁻¹ *ᵥ
        fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) p) := by rfl

/-- When $\lambda^E = \lambda^A > 0$, the exact $(\lambda^E, \lambda^A)$ basis-coefficient vectors
reduce verbatim to `\label{eq:solution1}` (`ms.tex:957–958`) and `\label{solution1}`
(`ms.tex:2335–2336`). -/
theorem representerCoeff_eq_unscaled_of_eq {lamE lamA : ℝ}
    (hlamE : 0 < lamE) (hEq : lamE = lamA) :
    representerCoeffE R hR KE KA Y Z lamE lamA =
        unscaledRepresenterCoeffE R hR KE KA Y Z lamE ∧
      representerCoeffA R hR KE KA Y Z lamE lamA =
        unscaledRepresenterCoeffA R hR KE KA Y Z lamA := by
  subst hEq
  simp [representerCoeffE_def, representerCoeffA_def, unscaledRepresenterCoeffE_def,
    unscaledRepresenterCoeffA_def, div_self hlamE.ne']

end Coefficients

private theorem natCast_pos_of_neZero (k : ℕ) [NeZero k] : (0 : ℝ) < k :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))

theorem posDef_regForceCovMatrixE {M L N d : ℕ} [NeZero M] [NeZero L] [NeZero N]
    (R : ℝ) (hR : 0 ≤ R) {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {lamE lamA : ℝ}
    (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    (regForceCovMatrixE R hR KE KA Y lamE lamA).PosDef :=
  have := natCast_pos_of_neZero M
  have := natCast_pos_of_neZero L
  have := natCast_pos_of_neZero N
  posDef_forceCovMatrix_add_smul_one R hR hKE (hKA.smul (div_pos hlamE hlamA).le) Y
    (by positivity)

theorem posDef_regForceCovMatrixA {M L N d : ℕ} [NeZero M] [NeZero L] [NeZero N]
    (R : ℝ) (hR : 0 ≤ R) {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {lamE lamA : ℝ}
    (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    (regForceCovMatrixA R hR KE KA Y lamE lamA).PosDef :=
  have := natCast_pos_of_neZero M
  have := natCast_pos_of_neZero L
  have := natCast_pos_of_neZero N
  posDef_forceCovMatrix_add_smul_one R hR (hKE.smul (div_pos hlamA hlamE).le) hKA Y
    (by positivity)

/-! ### Scaling identities, sample-subspace invariance, and normal-equation block system -/

private theorem forceCovMatrix_smul {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (c : ℝ) :
    forceCovMatrix R hR (c • KE) (c • KA) Y = c • forceCovMatrix R hR KE KA Y := by
  ext row col
  simp only [forceCovMatrix_apply, snapForceCovBlock_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, mul_comm c ((N : ℝ) ^ 2)⁻¹, mul_assoc]
  congr 1; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem forceCrossCovE_smul {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) (c : ℝ) :
    forceCrossCovE R hR (c • KE) Y rStar = c • forceCrossCovE R hR KE Y rStar := by
  ext ⟨m, l, i, a⟩
  simp only [forceCrossCovE_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm c (N : ℝ)⁻¹, mul_assoc]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem forceCrossCovA_smul {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) (c : ℝ) :
    forceCrossCovA R hR (c • KA) Y rStar = c • forceCrossCovA R hR KA Y rStar := by
  ext ⟨m, l, i, a⟩
  simp only [forceCrossCovA_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm c (N : ℝ)⁻¹, mul_assoc]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem inv_smul_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hRight : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A hUnit]
  have hUnitSmul : IsUnit (c • A).det := Matrix.isUnit_det_of_right_inverse hRight
  calc
    (c • A)⁻¹ = (c • A)⁻¹ * ((c • A) * (c⁻¹ • A⁻¹)) := by rw [hRight, Matrix.mul_one]
    _ = c⁻¹ • A⁻¹ := Matrix.nonsing_inv_mul_cancel_left (c • A) (c⁻¹ • A⁻¹) hUnitSmul

private theorem mulVec_dotProduct_eq_dotProduct_transpose_mulVec {α β : Type*}
    [Fintype α] [Fintype β] (A : Matrix α β ℝ) (u : β → ℝ) (v : α → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem isUnit_det_psd_mul_psd_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P G : Matrix ι ι ℝ} (hP : P.PosSemidef) (hG : G.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit ((P * G + γ • (1 : Matrix ι ι ℝ)).det) := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  set x := u - v
  have hDiff : (P * G + γ • (1 : Matrix ι ι ℝ)) *ᵥ x = 0 := by
    dsimp [x]; rw [Matrix.mulVec_sub, huv, sub_self]
  have hxEq : P *ᵥ (G *ᵥ x) + γ • x = 0 := by
    simpa [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using
      hDiff
  have hDotZero : (G *ᵥ x) ⬝ᵥ (P *ᵥ (G *ᵥ x) + γ • x) = 0 := by rw [hxEq, dotProduct_zero]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm (G *ᵥ x) x] at hDotZero
  have hTerm1 : 0 ≤ (G *ᵥ x) ⬝ᵥ (P *ᵥ (G *ᵥ x)) := by
    simpa using hP.dotProduct_mulVec_nonneg (G *ᵥ x)
  have hTerm2 : 0 ≤ star x ⬝ᵥ (G *ᵥ x) := hG.dotProduct_mulVec_nonneg x
  rw [star_trivial] at hTerm2
  have hGx : G *ᵥ x = 0 := hG.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial]; nlinarith)
  rw [hGx, Matrix.mulVec_zero, zero_add] at hxEq
  exact sub_eq_zero.mp ((smul_eq_zero.mp hxEq).resolve_left hγ.ne')

/-- Invertibility of the energy diagonal block
$\mathbf{r}_{\mathbb{X}_M}^\top \mathbf{r}_{\mathbb{X}_M} K^E(r_{\mathbb{X}_M},
r_{\mathbb{X}_M}) + \lambda^E N^3 M L I$ in `\label{mtxid}` (`ms.tex:2372`). -/
theorem isUnit_det_rMatX_gram_add_smul_one {M L N d : ℕ} [NeZero M] [NeZero L] [NeZero N]
    (R : ℝ) (hR : 0 ≤ R) {KE : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (Y : Fin M → Fin L → StateConfig d N)
    {lamE : ℝ} (hlamE : 0 < lamE) :
    IsUnit (((rMatX Y)ᵀ * rMatX Y * pairGramMatrix R hR KE Y +
      (lamE * (N : ℝ) ^ 3 * (M : ℝ) * (L : ℝ)) • 1).det) := by
  have := natCast_pos_of_neZero M
  have := natCast_pos_of_neZero L
  have := natCast_pos_of_neZero N
  have hP : ((rMatX Y)ᵀ * rMatX Y).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (rMatX Y)
  exact isUnit_det_psd_mul_psd_add_smul_one hP (posSemidef_pairGramMatrix R hR hKE Y)
    (by positivity)

/-- Invertibility of the alignment diagonal block
$\mathbf{r}_{\mathbb{V}_M}^\top \mathbf{r}_{\mathbb{V}_M} K^A(r_{\mathbb{X}_M},
r_{\mathbb{X}_M}) + \lambda^A N^3 M L I$ in `\label{mtxid}` (`ms.tex:2372`). -/
theorem isUnit_det_rMatV_gram_add_smul_one {M L N d : ℕ} [NeZero M] [NeZero L] [NeZero N]
    (R : ℝ) (hR : 0 ≤ R) {KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKA : Matrix.PosSemidef KA) (Y : Fin M → Fin L → StateConfig d N)
    {lamA : ℝ} (hlamA : 0 < lamA) :
    IsUnit (((rMatV Y)ᵀ * rMatV Y * pairGramMatrix R hR KA Y +
      (lamA * (N : ℝ) ^ 3 * (M : ℝ) * (L : ℝ)) • 1).det) := by
  have := natCast_pos_of_neZero M
  have := natCast_pos_of_neZero L
  have := natCast_pos_of_neZero N
  have hP : ((rMatV Y)ᵀ * rMatV Y).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (rMatV Y)
  exact isUnit_det_psd_mul_psd_add_smul_one hP (posSemidef_pairGramMatrix R hR hKA Y)
    (by positivity)

private noncomputable def scaledResidualVec {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    (lamE lamA : ℝ) : TrajIdx M L N d → ℝ :=
  (forceCovMatrix R hR (((M : ℝ) * (N : ℝ) * (L : ℝ) * lamE)⁻¹ • KE)
      (((M : ℝ) * (N : ℝ) * (L : ℝ) * lamA)⁻¹ • KA) Y + 1)⁻¹ *ᵥ
    fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2

private theorem representerCoeff_and_residual_identities {M L N d : ℕ}
    [NeZero M] [NeZero L] [NeZero N] (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    let w := scaledResidualVec R hR KE KA Y Z lamE lamA
    let Zvec : TrajIdx M L N d → ℝ := fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
    representerCoeffE R hR KE KA Y Z lamE lamA =
        ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lamE)⁻¹ • ((rMatX Y)ᵀ *ᵥ w) ∧
      representerCoeffA R hR KE KA Y Z lamE lamA =
        ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lamA)⁻¹ • ((rMatV Y)ᵀ *ᵥ w) ∧
      (N : ℝ)⁻¹ • (rMatX Y *ᵥ (pairGramMatrix R hR KE Y *ᵥ
            representerCoeffE R hR KE KA Y Z lamE lamA) +
          rMatV Y *ᵥ (pairGramMatrix R hR KA Y *ᵥ
            representerCoeffA R hR KE KA Y Z lamE lamA)) + w = Zvec ∧
      ∀ {σ : ℝ}, σ ≠ 0 →
        (noisyForceCovMatrix R hR (rescaledPriorKernel M L N σ lamE KE)
          (rescaledPriorKernel M L N σ lamA KA) Y σ)⁻¹ *ᵥ Zvec = (σ ^ 2)⁻¹ • w := by
  dsimp only [scaledResidualVec]
  have hM := natCast_pos_of_neZero M
  have hL := natCast_pos_of_neZero L
  have hN := natCast_pos_of_neZero N
  set αE : ℝ := ((M : ℝ) * (N : ℝ) * (L : ℝ) * lamE)⁻¹
  set αA : ℝ := ((M : ℝ) * (N : ℝ) * (L : ℝ) * lamA)⁻¹
  have hαE : 0 < αE := by positivity
  have hαA : 0 < αA := by positivity
  set S₀ := forceCovMatrix R hR (αE • KE) (αA • KA) Y + 1
  have hS₀ : S₀.PosDef := by
    rw [show S₀ = forceCovMatrix R hR (αE • KE) (αA • KA) Y + (1 : ℝ) • 1 by simp [S₀]]
    exact posDef_forceCovMatrix_add_smul_one R hR (hKE.smul hαE.le) (hKA.smul hαA.le) Y
      zero_lt_one
  set γE : ℝ := lamE * (N : ℝ) * (M : ℝ) * (L : ℝ)
  set γA : ℝ := lamA * (N : ℝ) * (M : ℝ) * (L : ℝ)
  have hγE : 0 < γE := by positivity
  have hγA : 0 < γA := by positivity
  have hMatE : forceCovMatrix R hR KE ((lamE / lamA) • KA) Y + γE • 1 = γE • S₀ := by
    have h1 : γE * αE = 1 := by dsimp [γE, αE]; field_simp [hM.ne', hL.ne', hN.ne', hlamE.ne']
    have h2 : γE * αA = lamE / lamA := by
      dsimp [γE, αA]; field_simp [hM.ne', hL.ne', hN.ne', hlamA.ne']
    rw [smul_add, ← forceCovMatrix_smul, smul_smul, smul_smul, h1, h2, one_smul]
  have hMatA : forceCovMatrix R hR ((lamA / lamE) • KE) KA Y + γA • 1 = γA • S₀ := by
    have h1 : γA * αE = lamA / lamE := by
      dsimp [γA, αE]; field_simp [hM.ne', hL.ne', hN.ne', hlamE.ne']
    have h2 : γA * αA = 1 := by dsimp [γA, αA]; field_simp [hM.ne', hL.ne', hN.ne', hlamA.ne']
    rw [smul_add, ← forceCovMatrix_smul, smul_smul, smul_smul, h1, h2, one_smul]
  set Zvec : TrajIdx M L N d → ℝ := fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  set w := S₀⁻¹ *ᵥ Zvec
  have hcE : representerCoeffE R hR KE KA Y Z lamE lamA =
      ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lamE)⁻¹ • ((rMatX Y)ᵀ *ᵥ w) := by
    rw [representerCoeffE_def]
    change (N : ℝ)⁻¹ • ((rMatX Y)ᵀ *ᵥ ((forceCovMatrix R hR KE ((lamE / lamA) • KA) Y +
      γE • 1)⁻¹ *ᵥ Zvec)) = _
    rw [hMatE, inv_smul_of_posDef hS₀ hγE.ne', Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    congr 1; dsimp [γE]; field_simp [hM.ne', hL.ne', hN.ne', hlamE.ne']
  have hcA : representerCoeffA R hR KE KA Y Z lamE lamA =
      ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lamA)⁻¹ • ((rMatV Y)ᵀ *ᵥ w) := by
    rw [representerCoeffA_def]
    change (N : ℝ)⁻¹ • ((rMatV Y)ᵀ *ᵥ ((forceCovMatrix R hR ((lamA / lamE) • KE) KA Y +
      γA • 1)⁻¹ *ᵥ Zvec)) = _
    rw [hMatA, inv_smul_of_posDef hS₀ hγA.ne', Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    congr 1; dsimp [γA]; field_simp [hM.ne', hL.ne', hN.ne', hlamA.ne']
  refine ⟨hcE, hcA, ?_, ?_⟩
  · have hFactorE : ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lamE)⁻¹ = (N : ℝ)⁻¹ * αE := by
      dsimp [αE]; field_simp [hM.ne', hL.ne', hN.ne', hlamE.ne']
    have hFactorA : ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lamA)⁻¹ = (N : ℝ)⁻¹ * αA := by
      dsimp [αA]; field_simp [hM.ne', hL.ne', hN.ne', hlamA.ne']
    rw [hcE, hcA, hFactorE, hFactorA, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, ← smul_smul, ← smul_smul, ← smul_add, smul_smul]
    have hGram (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
        (Rmat : Matrix (TrajIdx M L N d) (TrajPairIdx M L N) ℝ) (α : ℝ) :
        α • (Rmat *ᵥ (pairGramMatrix R hR K Y *ᵥ (Rmatᵀ *ᵥ w))) =
          (Rmat * pairGramMatrix R hR (α • K) Y * Rmatᵀ) *ᵥ w := by
      have hPG : pairGramMatrix R hR (α • K) Y = α • pairGramMatrix R hR K Y := by
        ext p q; simp [pairGramMatrix_apply]
      rw [hPG, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have hNCancel : ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * (N : ℝ) ^ 2 = 1 := by field_simp [hN.ne']
    rw [hGram KE (rMatX Y) αE, hGram KA (rMatV Y) αA, ← Matrix.add_mulVec,
      rMat_pairGram_mul_transpose_eq_sq_smul_forceCovMatrix, Matrix.smul_mulVec, smul_smul,
      hNCancel, one_smul]
    have hUnitS₀ : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀.det_pos.ne'
    have hS₀w : S₀ *ᵥ w = Zvec := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S₀ hUnitS₀, Matrix.one_mulVec]
    simpa [S₀, Matrix.add_mulVec, Matrix.one_mulVec] using hS₀w
  · intro σ hσ
    have hNoisy : noisyForceCovMatrix R hR (rescaledPriorKernel M L N σ lamE KE)
        (rescaledPriorKernel M L N σ lamA KA) Y σ = (σ ^ 2) • S₀ := by
      rw [noisyForceCovMatrix_def, rescaledPriorKernel_def, rescaledPriorKernel_def,
        div_eq_mul_inv, div_eq_mul_inv]
      dsimp [S₀, αE, αA]
      rw [smul_add, ← forceCovMatrix_smul, smul_smul, smul_smul]
    rw [hNoisy, inv_smul_of_posDef hS₀ (pow_ne_zero 2 hσ), Matrix.smul_mulVec]

private theorem kerFun_one_sum_apply {R : ℝ} {H ι : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Icc (0 : ℝ) R) ℝ]
    {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ} (hk : RKHS.IsScalarIdKernel H K)
    (c : ι → ℝ) (x : ι → Set.Icc (0 : ℝ) R) (r : Set.Icc (0 : ℝ) R) :
    (∑ p : ι, c p • RKHS.kerFun H (x p) 1) r = ∑ p : ι, c p * K r (x p) := by
  rw [← RKHS.eval_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, RKHS.eval_apply, RKHS.kerFun_apply, (RKHS.isScalarIdKernel_iff H K).mp hk r (x p),
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul, mul_one]

/-! ### Basis representation and Representer Theorem -/

section RepresenterTheorems

variable {M L N d : ℕ} [NeZero M] [NeZero L] [NeZero N] (R : ℝ) (hR : 0 ≤ R)
  (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]

/-- The finite-rank adjoint $A_M^*$ maps into the empirical kernel-span product subspace
$\mathcal{H}_{K^E, M} \times \mathcal{H}_{K^A, M}$ (`ms.tex:2352–2356`). -/
theorem adjoint_samplingOp_mem_sampleSubspace
    (Y : Fin M → Fin L → StateConfig d N) (W : EmpiricalTrajSpace M L N d) :
    ((samplingOp R hR HE HA Y).adjoint W).fst ∈ RKHS.sampleSubspace HE (pairDistVec R hR Y) ∧
      ((samplingOp R hR HE HA Y).adjoint W).snd ∈
        RKHS.sampleSubspace HA (pairDistVec R hR Y) := by
  refine ⟨?_, ?_⟩
  · rw [adjoint_samplingOp_fst_eq_sum_trajPairIdx]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
      (RKHS.kerFun_one_mem_sampleSubspace (H := HE) (pairDistVec R hR Y) p))
  · rw [adjoint_samplingOp_snd_eq_sum_trajPairIdx]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
      (RKHS.kerFun_one_mem_sampleSubspace (H := HA) (pairDistVec R hR Y) p))

/-- Invariance of $\mathcal{H}_{K^E, M} \times \mathcal{H}_{K^A, M}$ under the normal operator
$B_M = A_M^* A_M$ (`ms.tex:2352–2353`). -/
theorem normalOp_mem_sampleSubspace
    (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    (normalOp R hR HE HA Y φ).fst ∈ RKHS.sampleSubspace HE (pairDistVec R hR Y) ∧
      (normalOp R hR HE HA Y φ).snd ∈ RKHS.sampleSubspace HA (pairDistVec R hR Y) := by
  rw [normalOp_apply]
  exact adjoint_samplingOp_mem_sampleSubspace R hR HE HA Y (samplingOp R hR HE HA Y φ)

/-- The $2 \times 2$ normal-equation block matrix system `\label{mtxid}` (`ms.tex:2360–2363`)
satisfied by `representerCoeffE` and `representerCoeffA` for all $\lambda^E, \lambda^A > 0$. -/
theorem representerCoeff_normal_matrix_system
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    (((rMatX Y)ᵀ * rMatX Y * pairGramMatrix R hR KE Y +
          (lamE * (N : ℝ) ^ 3 * (M : ℝ) * (L : ℝ)) • 1) *ᵥ
        representerCoeffE R hR KE KA Y Z lamE lamA +
      ((rMatX Y)ᵀ * rMatV Y * pairGramMatrix R hR KA Y) *ᵥ
        representerCoeffA R hR KE KA Y Z lamE lamA =
      (N : ℝ) • ((rMatX Y)ᵀ *ᵥ fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) ∧
    (((rMatV Y)ᵀ * rMatV Y * pairGramMatrix R hR KA Y +
          (lamA * (N : ℝ) ^ 3 * (M : ℝ) * (L : ℝ)) • 1) *ᵥ
        representerCoeffA R hR KE KA Y Z lamE lamA +
      ((rMatV Y)ᵀ * rMatX Y * pairGramMatrix R hR KE Y) *ᵥ
        representerCoeffE R hR KE KA Y Z lamE lamA =
      (N : ℝ) • ((rMatV Y)ᵀ *ᵥ fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) := by
  obtain ⟨_, hKE_mercer, hKA_mercer, _, _⟩ := mercerKernelAssump_iff.mp hMercer
  have hM := natCast_pos_of_neZero M
  have hL := natCast_pos_of_neZero L
  have hN := natCast_pos_of_neZero N
  obtain ⟨hcE, hcA, hRes, _⟩ := representerCoeff_and_residual_identities R hR
    (isMercerKernel_iff.mp hKE_mercer).2 (isMercerKernel_iff.mp hKA_mercer).2 Y Z hlamE hlamA
  set w := scaledResidualVec R hR KE KA Y Z lamE lamA
  set Zvec : TrajIdx M L N d → ℝ := fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  set cE := representerCoeffE R hR KE KA Y Z lamE lamA
  set cA := representerCoeffA R hR KE KA Y Z lamE lamA
  have hScaledRes : (rMatX Y *ᵥ (pairGramMatrix R hR KE Y *ᵥ cE) +
      rMatV Y *ᵥ (pairGramMatrix R hR KA Y *ᵥ cA)) + (N : ℝ) • w = (N : ℝ) • Zvec := by
    simpa [smul_add, smul_smul, mul_inv_cancel₀ hN.ne'] using congr_arg ((N : ℝ) • ·) hRes
  have hwX : (lamE * (N : ℝ) ^ 3 * (M : ℝ) * (L : ℝ)) • cE = (N : ℝ) • ((rMatX Y)ᵀ *ᵥ w) := by
    rw [hcE, smul_smul]; congr 1; field_simp [hM.ne', hL.ne', hN.ne', hlamE.ne']
  have hwV : (lamA * (N : ℝ) ^ 3 * (M : ℝ) * (L : ℝ)) • cA = (N : ℝ) • ((rMatV Y)ᵀ *ᵥ w) := by
    rw [hcA, smul_smul]; congr 1; field_simp [hM.ne', hL.ne', hN.ne', hlamA.ne']
  refine ⟨?_, ?_⟩
  · have hMulX := congr_arg ((rMatX Y)ᵀ *ᵥ ·) hScaledRes
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hMulX
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, hwX, ← hMulX]
    abel
  · have hMulV := congr_arg ((rMatV Y)ᵀ *ᵥ ·) hScaledRes
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hMulV
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, hwV, ← hMulV]
    abel

/-- Theorem D.2 (`\label{representerthm2}`, `ms.tex:2323–2350`;
`Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §1): for all
$\lambda^E, \lambda^A > 0$, the unique regularized empirical risk minimizer `krrMinimizer` admits
the exact finite kernel-section basis expansion with coefficients `representerCoeffE` and
`representerCoeffA`. -/
theorem krrMinimizer_eq_basis_sum
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst =
        ∑ p : TrajPairIdx M L N,
          representerCoeffE R hR KE KA Y Z lamE lamA p •
            RKHS.kerFun HE (pairDistVec R hR Y p) 1 ∧
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd =
        ∑ p : TrajPairIdx M L N,
          representerCoeffA R hR KE KA Y Z lamE lamA p •
            RKHS.kerFun HA (pairDistVec R hR Y p) 1 := by
  obtain ⟨_, hKE_mercer, hKA_mercer, hKE_scalar, hKA_scalar⟩ := mercerKernelAssump_iff.mp hMercer
  obtain ⟨hcE, hcA, hRes, _⟩ := representerCoeff_and_residual_identities R hR
    (isMercerKernel_iff.mp hKE_mercer).2 (isMercerKernel_iff.mp hKA_mercer).2 Y Z hlamE hlamA
  set w := scaledResidualVec R hR KE KA Y Z lamE lamA
  set cE := representerCoeffE R hR KE KA Y Z lamE lamA
  set cA := representerCoeffA R hR KE KA Y Z lamE lamA
  let φE : HE := ∑ p : TrajPairIdx M L N, cE p • RKHS.kerFun HE (pairDistVec R hR Y p) 1
  let φA : HA := ∑ p : TrajPairIdx M L N, cA p • RKHS.kerFun HA (pairDistVec R hR Y p) 1
  let φ : WithLp 2 (HE × HA) := WithLp.toLp 2 (φE, φA)
  have hEvalE : (fun q ↦ φE (pairDistVec R hR Y q)) = pairGramMatrix R hR KE Y *ᵥ cE := by
    ext q; rw [kerFun_one_sum_apply hKE_scalar]
    simp only [Matrix.mulVec, dotProduct, pairGramMatrix_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hEvalA : (fun q ↦ φA (pairDistVec R hR Y q)) = pairGramMatrix R hR KA Y *ᵥ cA := by
    ext q; rw [kerFun_one_sum_apply hKA_scalar]
    simp only [Matrix.mulVec, dotProduct, pairGramMatrix_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hResidualVec : (fun idx : TrajIdx M L N d ↦
      (Z - samplingOp R hR HE HA Y φ).val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) = w := by
    have hSamp := samplingOp_val_eq_rMat_mulVec R hR HE HA Y φ
    change (fun idx : TrajIdx M L N d ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 -
      (samplingOp R hR HE HA Y φ).val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) = w
    ext idx
    have hSampIdx := congr_fun hSamp idx
    have hResIdx := congr_fun hRes idx
    simp only [φ, WithLp.toLp_fst, WithLp.toLp_snd, hEvalE, hEvalA] at hSampIdx
    simp only [Pi.add_apply] at hResIdx
    linarith
  have hCancel {lam : ℝ} (hlam : lam ≠ 0) : ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2)⁻¹ =
      lam * ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lam)⁻¹ := by
    conv_rhs => rw [mul_inv, mul_comm]
    exact (inv_mul_cancel_right₀ hlam _).symm
  have hAdjFst : ((samplingOp R hR HE HA Y).adjoint (Z - samplingOp R hR HE HA Y φ)).fst =
      lamE • φE := by
    rw [adjoint_samplingOp_fst_eq_sum_trajPairIdx, hResidualVec]; dsimp [φE]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcEp := congr_fun hcE p; simp only [Pi.smul_apply, smul_eq_mul] at hcEp
    rw [smul_smul, smul_smul, hcEp, hCancel hlamE.ne', mul_assoc]
  have hAdjSnd : ((samplingOp R hR HE HA Y).adjoint (Z - samplingOp R hR HE HA Y φ)).snd =
      lamA • φA := by
    rw [adjoint_samplingOp_snd_eq_sum_trajPairIdx, hResidualVec]; dsimp [φA]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcAp := congr_fun hcA p; simp only [Pi.smul_apply, smul_eq_mul] at hcAp
    rw [smul_smul, smul_smul, hcAp, hCancel hlamA.ne', mul_assoc]
  have hAdjEq : (samplingOp R hR HE HA Y).adjoint (Z - samplingOp R hR HE HA Y φ) =
      regDiagOp HE HA lamE lamA φ := by
    rw [regDiagOp_def]
    apply WithLp.ofLp_injective
    exact Prod.ext hAdjFst hAdjSnd
  have hNormEq : normalOp R hR HE HA Y φ + regDiagOp HE HA lamE lamA φ =
      (samplingOp R hR HE HA Y).adjoint Z := by
    rw [map_sub, ← normalOp_apply, sub_eq_iff_eq_add] at hAdjEq
    rw [add_comm]; exact hAdjEq.symm
  have hEqMin := eq_krrMinimizer_of_normal_eq R hR HE HA Y Z hlamE hlamA hNormEq
  exact ⟨by rw [← hEqMin]; rfl, by rw [← hEqMin]; rfl⟩

/-- The regularized empirical risk minimizer belongs to the finite-dimensional product kernel-span
subspace $\mathcal{H}_{K^E, M} \times \mathcal{H}_{K^A, M}$ (`\label{brep}`,
`ms.tex:2354–2356`). -/
theorem krrMinimizer_mem_sampleSubspace
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst ∈
        RKHS.sampleSubspace HE (pairDistVec R hR Y) ∧
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd ∈
        RKHS.sampleSubspace HA (pairDistVec R hR Y) := by
  obtain ⟨hFst, hSnd⟩ := krrMinimizer_eq_basis_sum R hR HE HA hMercer Y Z hlamE hlamA
  refine ⟨hFst ▸ Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
      (RKHS.kerFun_one_mem_sampleSubspace (H := HE) (pairDistVec R hR Y) p),
    hSnd ▸ Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
      (RKHS.kerFun_one_mem_sampleSubspace (H := HA) (pairDistVec R hR Y) p)⟩

/-- Equal-regularization ($\lambda^E = \lambda^A$) corollary of `krrMinimizer_eq_basis_sum`,
recovering `\label{solution1}` (`ms.tex:2334–2337`) verbatim. -/
theorem krrMinimizer_eq_unscaled_basis_sum_of_eq
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) (hEq : lamE = lamA) :
    (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst =
        ∑ p : TrajPairIdx M L N,
          unscaledRepresenterCoeffE R hR KE KA Y Z lamE p •
            RKHS.kerFun HE (pairDistVec R hR Y p) 1 ∧
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd =
        ∑ p : TrajPairIdx M L N,
          unscaledRepresenterCoeffA R hR KE KA Y Z lamA p •
            RKHS.kerFun HA (pairDistVec R hR Y p) 1 := by
  obtain ⟨hFst, hSnd⟩ := krrMinimizer_eq_basis_sum R hR HE HA hMercer Y Z hlamE hlamA
  obtain ⟨hCoeffE, hCoeffA⟩ := representerCoeff_eq_unscaled_of_eq R hR KE KA Y Z hlamE hEq
  rw [hFst, hSnd, hCoeffE, hCoeffA]; exact ⟨rfl, rfl⟩

/-- Energy-channel equivalence between the Gaussian-process posterior mean under rescaled priors
and `krrMinimizer` (`ms.tex:2390–2397`). -/
theorem posteriorMeanE_rescaledPrior_eq_krrMinimizer_fst
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA σ : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) (hσ : σ ≠ 0)
    (rStar : Set.Icc (0 : ℝ) R) :
    posteriorMeanE R hR (rescaledPriorKernel M L N σ lamE KE)
        (rescaledPriorKernel M L N σ lamA KA) Y σ
        (fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) rStar =
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst rStar := by
  obtain ⟨_, hKE_mercer, hKA_mercer, hKE_scalar, _⟩ := mercerKernelAssump_iff.mp hMercer
  have hM := natCast_pos_of_neZero M
  have hL := natCast_pos_of_neZero L
  have hN := natCast_pos_of_neZero N
  obtain ⟨hcE, _, _, hNoisyInv⟩ := representerCoeff_and_residual_identities R hR
    (isMercerKernel_iff.mp hKE_mercer).2 (isMercerKernel_iff.mp hKA_mercer).2 Y Z hlamE hlamA
  rw [posteriorMeanE_apply, hNoisyInv hσ, rescaledPriorKernel_def, forceCrossCovE_smul,
    forceCrossCovE_eq_rMatX_mulVec, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    mulVec_dotProduct_eq_dotProduct_transpose_mulVec, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨hMinFst, _⟩ := krrMinimizer_eq_basis_sum R hR HE HA hMercer Y Z hlamE hlamA
  rw [hMinFst, kerFun_one_sum_apply hKE_scalar]
  have hScale : ((σ ^ 2) / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lamE)) *
      (σ ^ 2)⁻¹ * (N : ℝ)⁻¹ = ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lamE)⁻¹ := by
    field_simp [hM.ne', hL.ne', hN.ne', hlamE.ne', hσ]
  rw [← mul_assoc, ← mul_assoc, hScale, ← smul_eq_mul, ← dotProduct_smul, ← hcE]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hKE_mercer.symm (pairDistVec R hR Y p) rStar, mul_comm]

/-- Alignment-channel equivalence between the Gaussian-process posterior mean under rescaled
priors and `krrMinimizer` (`ms.tex:2397`). -/
theorem posteriorMeanA_rescaledPrior_eq_krrMinimizer_snd
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA σ : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) (hσ : σ ≠ 0)
    (rStar : Set.Icc (0 : ℝ) R) :
    posteriorMeanA R hR (rescaledPriorKernel M L N σ lamE KE)
        (rescaledPriorKernel M L N σ lamA KA) Y σ
        (fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) rStar =
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd rStar := by
  obtain ⟨_, hKE_mercer, hKA_mercer, _, hKA_scalar⟩ := mercerKernelAssump_iff.mp hMercer
  have hM := natCast_pos_of_neZero M
  have hL := natCast_pos_of_neZero L
  have hN := natCast_pos_of_neZero N
  obtain ⟨_, hcA, _, hNoisyInv⟩ := representerCoeff_and_residual_identities R hR
    (isMercerKernel_iff.mp hKE_mercer).2 (isMercerKernel_iff.mp hKA_mercer).2 Y Z hlamE hlamA
  rw [posteriorMeanA_apply, hNoisyInv hσ, rescaledPriorKernel_def, forceCrossCovA_smul,
    forceCrossCovA_eq_rMatV_mulVec, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    mulVec_dotProduct_eq_dotProduct_transpose_mulVec, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨_, hMinSnd⟩ := krrMinimizer_eq_basis_sum R hR HE HA hMercer Y Z hlamE hlamA
  rw [hMinSnd, kerFun_one_sum_apply hKA_scalar]
  have hScale : ((σ ^ 2) / ((M : ℝ) * (N : ℝ) * (L : ℝ) * lamA)) *
      (σ ^ 2)⁻¹ * (N : ℝ)⁻¹ = ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2 * lamA)⁻¹ := by
    field_simp [hM.ne', hL.ne', hN.ne', hlamA.ne', hσ]
  rw [← mul_assoc, ← mul_assoc, hScale, ← smul_eq_mul, ← dotProduct_smul, ← hcA]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hKA_mercer.symm (pairDistVec R hR Y p) rStar, mul_comm]

/-- Theorem 3.2 — Representer Theorem (`\label{representerthm}`, `ms.tex:944–962`, `2386–2398`;
`Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §1): under `\label{assump1}` and
rescaled Gaussian-process priors $\tilde{K}^E = \frac{\sigma^2 K^E}{MNL\lambda^E}$ and
$\tilde{K}^A = \frac{\sigma^2 K^A}{MNL\lambda^A}$ with $\lambda^E, \lambda^A, \sigma > 0$, the
predictive posterior mean $(\bar{\phi}^E, \bar{\phi}^A)$ coincides pointwise on $[0, R]$ with the
unique global minimizer `krrMinimizer` of $\mathcal{E}^{\boldsymbol{\lambda}, M}$ and admits the
finite kernel-section basis expansion with coefficients `representerCoeffE` and
`representerCoeffA`. -/
theorem representer_theorem
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA σ : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) (hσ : 0 < σ) :
    (∀ rStar : Set.Icc (0 : ℝ) R,
        posteriorMeanE R hR (rescaledPriorKernel M L N σ lamE KE)
            (rescaledPriorKernel M L N σ lamA KA) Y σ
            (fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) rStar =
          (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst rStar) ∧
      (∀ rStar : Set.Icc (0 : ℝ) R,
        posteriorMeanA R hR (rescaledPriorKernel M L N σ lamE KE)
            (rescaledPriorKernel M L N σ lamA KA) Y σ
            (fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) rStar =
          (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd rStar) ∧
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst =
        ∑ p : TrajPairIdx M L N,
          representerCoeffE R hR KE KA Y Z lamE lamA p •
            RKHS.kerFun HE (pairDistVec R hR Y p) 1 ∧
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd =
        ∑ p : TrajPairIdx M L N,
          representerCoeffA R hR KE KA Y Z lamE lamA p •
            RKHS.kerFun HA (pairDistVec R hR Y p) 1 := by
  obtain ⟨hBasisE, hBasisA⟩ := krrMinimizer_eq_basis_sum R hR HE HA hMercer Y Z hlamE hlamA
  exact
    ⟨posteriorMeanE_rescaledPrior_eq_krrMinimizer_fst R hR HE HA hMercer Y Z hlamE hlamA hσ.ne',
      posteriorMeanA_rescaledPrior_eq_krrMinimizer_snd R hR HE HA hMercer Y Z hlamE hlamA hσ.ne',
      hBasisE, hBasisA⟩

/-- Equal-regularization ($\lambda^E = \lambda^A$) specialization of `representer_theorem`,
recovering `\label{solutionformat}` and `\label{eq:solution1}` (`ms.tex:951–959`) verbatim. -/
theorem representer_theorem_unscaled_of_eq
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hMercer : MercerKernelAssump R HE HA KE KA)
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA σ : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) (hσ : 0 < σ)
    (hEq : lamE = lamA) :
    (∀ rStar : Set.Icc (0 : ℝ) R,
        posteriorMeanE R hR (rescaledPriorKernel M L N σ lamE KE)
            (rescaledPriorKernel M L N σ lamA KA) Y σ
            (fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) rStar =
          (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst rStar) ∧
      (∀ rStar : Set.Icc (0 : ℝ) R,
        posteriorMeanA R hR (rescaledPriorKernel M L N σ lamE KE)
            (rescaledPriorKernel M L N σ lamA KA) Y σ
            (fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) rStar =
          (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd rStar) ∧
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst =
        ∑ p : TrajPairIdx M L N,
          unscaledRepresenterCoeffE R hR KE KA Y Z lamE p •
            RKHS.kerFun HE (pairDistVec R hR Y p) 1 ∧
      (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd =
        ∑ p : TrajPairIdx M L N,
          unscaledRepresenterCoeffA R hR KE KA Y Z lamA p •
            RKHS.kerFun HA (pairDistVec R hR Y p) 1 := by
  obtain ⟨hPostE, hPostA, _, _⟩ := representer_theorem R hR HE HA hMercer Y Z hlamE hlamA hσ
  obtain ⟨hBasisE, hBasisA⟩ :=
    krrMinimizer_eq_unscaled_basis_sum_of_eq R hR HE HA hMercer Y Z hlamE hlamA hEq
  exact ⟨hPostE, hPostA, hBasisE, hBasisA⟩

end RepresenterTheorems

/-! ### Genuine Mercer-kernel RKHS counterexample for $\lambda^E \ne \lambda^A$
(`Papers/arxiv_2311_00902/README.md`, `## Formalization Notes` §1) -/

private noncomputable def counterexamplePosConfig : PosConfig 1 2 :=
  fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (0 : ℝ) else 1

private noncomputable def counterexampleTraj : Fin 1 → Fin 1 → StateConfig 1 2 :=
  fun _ _ ↦ (counterexamplePosConfig, counterexamplePosConfig)

private noncomputable def counterexampleObs : EmpiricalTrajSpace 1 1 2 1 :=
  ⟨fun _ _ i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then (1 : ℝ) else -1⟩

private theorem counterexample_sum_channel {c₁ c₂ γ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hγ : 0 < γ)
    {Kconst : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ}
    (hK : Kconst = fun _ _ ↦ (1 : ℝ)) (hPSD : Matrix.PosSemidef Kconst) :
    (∑ p : TrajPairIdx 1 1 2,
      (((2 : ℕ) : ℝ)⁻¹ • ((rMatX counterexampleTraj)ᵀ *ᵥ
        ((forceCovMatrix 1 zero_le_one (c₁ • Kconst) (c₂ • Kconst) counterexampleTraj +
            γ • 1)⁻¹ *ᵥ
          fun idx : TrajIdx 1 1 2 1 ↦
            counterexampleObs.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2))) p * 1) =
      ((c₁ + c₂) / 2 + γ)⁻¹ := by
  set Zvec : TrajIdx 1 1 2 1 → ℝ :=
    fun idx ↦ counterexampleObs.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  set A := forceCovMatrix 1 zero_le_one (c₁ • Kconst) (c₂ • Kconst) counterexampleTraj + γ • 1
  have hPD : A.PosDef := posDef_forceCovMatrix_add_smul_one 1 zero_le_one
    (hPSD.smul hc₁) (hPSD.smul hc₂) counterexampleTraj hγ
  set μ : ℝ := (c₁ + c₂) / 2 + γ
  have hμ : 0 < μ := by positivity
  have hEig : A *ᵥ Zvec = μ • Zvec := by
    ext ⟨m, l, i, a⟩
    fin_cases m; fin_cases l; fin_cases a; fin_cases i <;>
      · simp [A, μ, Zvec, counterexampleTraj, counterexamplePosConfig, counterexampleObs,
          Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hK]
        ring
  have hUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hPD.det_pos.ne'
  have hInvEig : A⁻¹ *ᵥ Zvec = μ⁻¹ • Zvec := by
    apply hPD.mulVec_injective
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hUnit, Matrix.one_mulVec,
      Matrix.mulVec_smul, hEig, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  have hSumZ : (∑ p : TrajPairIdx 1 1 2, ((rMatX counterexampleTraj)ᵀ *ᵥ Zvec) p) = 2 := by
    simp [Zvec, Fintype.sum_prod_type, Fin.sum_univ_two, rMatX_transpose_mulVec_apply,
      counterexampleTraj, counterexamplePosConfig, counterexampleObs]
  simp only [hInvEig, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_one]
  have hFactor : (∑ p : TrajPairIdx 1 1 2,
      ((2 : ℕ) : ℝ)⁻¹ * (μ⁻¹ * ((rMatX counterexampleTraj)ᵀ *ᵥ Zvec) p)) =
      (((2 : ℕ) : ℝ)⁻¹ * μ⁻¹) * ∑ p : TrajPairIdx 1 1 2,
        ((rMatX counterexampleTraj)ᵀ *ᵥ Zvec) p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hFactor, hSumZ]
  push_cast
  ring

/-- Concrete Moore–Aronszajn Mercer-kernel RKHS counterexample (`Papers/arxiv_2311_00902/README.md`,
`## Formalization Notes` §1) on $[0, 1]$ with $d = 1, N = 2, M = L = 1$, $K^E = K^A \equiv 1$,
$\lambda^E = 1 / 2$, $\lambda^A = 1$, positions $(0, 1)$, velocities $(0, 1)$, and observation
$(1, -1)$: `\label{assump1}` and `PairDistBounded 1` hold, the unique minimizer `krrMinimizer`
(and the rescaled GP posterior mean for every $\sigma > 0$) evaluates at $0$ to $(4 / 7, 2 / 7)$,
whereas the unscaled formula `\label{eq:solution1}` / `\label{solution1}` evaluates at $0$ to
$(1 / 2, 1 / 3) \ne (4 / 7, 2 / 7)$. -/
theorem representer_unequal_lambda_counterexample :
    ∃ (HE HA : Type) (_ : NormedAddCommGroup HE) (_ : InnerProductSpace ℝ HE)
      (_ : CompleteSpace HE) (_ : RKHS ℝ HE (Set.Icc (0 : ℝ) 1) ℝ)
      (_ : NormedAddCommGroup HA) (_ : InnerProductSpace ℝ HA)
      (_ : CompleteSpace HA) (_ : RKHS ℝ HA (Set.Icc (0 : ℝ) 1) ℝ)
      (Y : Fin 1 → Fin 1 → StateConfig 1 2)
      (Z : EmpiricalTrajSpace 1 1 2 1),
      MercerKernelAssump 1 HE HA (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
      PairDistBounded 1 (Y 0 0).1 ∧
      (Y 0 0).1 0 0 = 0 ∧ (Y 0 0).1 1 0 = 1 ∧
      (Y 0 0).2 0 0 = 0 ∧ (Y 0 0).2 1 0 = 1 ∧
      Z.val 0 0 0 0 = 1 ∧ Z.val 0 0 1 0 = -1 ∧
      (krrMinimizer 1 zero_le_one HE HA Y Z one_half_pos zero_lt_one).fst
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 4 / 7 ∧
      (krrMinimizer 1 zero_le_one HE HA Y Z one_half_pos zero_lt_one).snd
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 2 / 7 ∧
      (∀ {σ : ℝ}, 0 < σ →
        posteriorMeanE 1 zero_le_one (rescaledPriorKernel 1 1 2 σ (1 / 2) (fun _ _ ↦ 1))
            (rescaledPriorKernel 1 1 2 σ 1 (fun _ _ ↦ 1)) Y σ
            (fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
            ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 4 / 7 ∧
          posteriorMeanA 1 zero_le_one (rescaledPriorKernel 1 1 2 σ (1 / 2) (fun _ _ ↦ 1))
            (rescaledPriorKernel 1 1 2 σ 1 (fun _ _ ↦ 1)) Y σ
            (fun idx ↦ Z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
            ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 2 / 7) ∧
      (∑ p : TrajPairIdx 1 1 2,
          unscaledRepresenterCoeffE 1 zero_le_one (fun _ _ ↦ 1) (fun _ _ ↦ 1) Y Z (1 / 2) p •
            RKHS.kerFun HE (pairDistVec 1 zero_le_one Y p) 1)
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 / 2 ∧
      (∑ p : TrajPairIdx 1 1 2,
          unscaledRepresenterCoeffA 1 zero_le_one (fun _ _ ↦ 1) (fun _ _ ↦ 1) Y Z 1 p •
            RKHS.kerFun HA (pairDistVec 1 zero_le_one Y p) 1)
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 / 3 ∧
      (∑ p : TrajPairIdx 1 1 2,
          unscaledRepresenterCoeffE 1 zero_le_one (fun _ _ ↦ 1) (fun _ _ ↦ 1) Y Z (1 / 2) p •
            RKHS.kerFun HE (pairDistVec 1 zero_le_one Y p) 1)
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ≠
        (krrMinimizer 1 zero_le_one HE HA Y Z one_half_pos zero_lt_one).fst
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      (∑ p : TrajPairIdx 1 1 2,
          unscaledRepresenterCoeffA 1 zero_le_one (fun _ _ ↦ 1) (fun _ _ ↦ 1) Y Z 1 p •
            RKHS.kerFun HA (pairDistVec 1 zero_le_one Y p) 1)
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ≠
        (krrMinimizer 1 zero_le_one HE HA Y Z one_half_pos zero_lt_one).snd
          ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  let Kconst : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := fun _ _ ↦ 1
  let Kop : Matrix (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) (ℝ →L[ℝ] ℝ) :=
    RKHS.outerKernel ℝ (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ))
  let HE := RKHS.OfKernel Kop
  have hScalar : RKHS.IsScalarIdKernel HE Kconst := by
    rw [RKHS.isScalarIdKernel_iff]
    intro x y
    apply ContinuousLinearMap.ext_ring
    apply ext_inner_right ℝ
    intro w
    rw [RKHS.OfKernel.kernel_ofKernel, RKHS.outerKernel_inner]
    simp [Kconst, RCLike.inner_apply]
  have hPSD : Matrix.PosSemidef Kconst :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := HE) (fun x y ↦ by
      rw [(RKHS.isScalarIdKernel_iff HE Kconst).mp hScalar x y]
      simp [Kconst])).1
  have hMercerOne : IsMercerKernel 1 Kconst := isMercerKernel_iff.mpr ⟨continuous_const, hPSD⟩
  have hMercer : MercerKernelAssump 1 HE HE Kconst Kconst :=
    mercerKernelAssump_iff.mpr ⟨zero_lt_one, hMercerOne, hMercerOne, hScalar, hScalar⟩
  have hBounded : PairDistBounded 1 (counterexampleTraj 0 0).1 := by
    rw [pairDistBounded_iff]
    intro i j
    have hSq : ‖(counterexampleTraj 0 0).1 j - (counterexampleTraj 0 0).1 i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> simp [counterexampleTraj, counterexamplePosConfig]
    nlinarith [norm_nonneg ((counterexampleTraj 0 0).1 j - (counterexampleTraj 0 0).1 i)]
  have hRmatEq : rMatV counterexampleTraj = rMatX counterexampleTraj := by
    ext row col; simp [rMatV_apply, rMatX_apply, counterexampleTraj]
  let r₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hExactE :
      (krrMinimizer 1 zero_le_one HE HE counterexampleTraj counterexampleObs
        one_half_pos zero_lt_one).fst r₀ = 4 / 7 := by
    obtain ⟨hFst, _⟩ := krrMinimizer_eq_basis_sum 1 zero_le_one HE HE hMercer
      counterexampleTraj counterexampleObs one_half_pos zero_lt_one
    rw [hFst, kerFun_one_sum_apply hScalar]
    have hEq := counterexample_sum_channel (c₁ := 1) (c₂ := (1 / 2 : ℝ) / 1)
      (γ := (1 / 2 : ℝ) * (2 : ℕ) * (1 : ℕ) * (1 : ℕ)) zero_le_one (by positivity) (by positivity)
      rfl hPSD
    rw [one_smul, ← representerCoeffE_def] at hEq
    exact hEq.trans (by norm_num)
  have hExactA :
      (krrMinimizer 1 zero_le_one HE HE counterexampleTraj counterexampleObs
        one_half_pos zero_lt_one).snd r₀ = 2 / 7 := by
    obtain ⟨_, hSnd⟩ := krrMinimizer_eq_basis_sum 1 zero_le_one HE HE hMercer
      counterexampleTraj counterexampleObs one_half_pos zero_lt_one
    rw [hSnd, kerFun_one_sum_apply hScalar]
    have hEq := counterexample_sum_channel (c₁ := 1 / (1 / 2 : ℝ)) (c₂ := 1)
      (γ := (1 : ℝ) * (2 : ℕ) * (1 : ℕ) * (1 : ℕ)) (by positivity) zero_le_one (by positivity)
      rfl hPSD
    rw [one_smul, ← hRmatEq, ← representerCoeffA_def] at hEq
    exact hEq.trans (by norm_num)
  have hUnscaledE :
      (∑ p : TrajPairIdx 1 1 2,
          unscaledRepresenterCoeffE 1 zero_le_one Kconst Kconst counterexampleTraj
            counterexampleObs (1 / 2) p •
            RKHS.kerFun HE (pairDistVec 1 zero_le_one counterexampleTraj p) 1) r₀ = 1 / 2 := by
    rw [kerFun_one_sum_apply hScalar]
    have hEq := counterexample_sum_channel (c₁ := 1) (c₂ := 1)
      (γ := (1 / 2 : ℝ) * (2 : ℕ) * (1 : ℕ) * (1 : ℕ)) zero_le_one zero_le_one (by positivity)
      rfl hPSD
    rw [one_smul, ← unscaledRepresenterCoeffE_def] at hEq
    exact hEq.trans (by norm_num)
  have hUnscaledA :
      (∑ p : TrajPairIdx 1 1 2,
          unscaledRepresenterCoeffA 1 zero_le_one Kconst Kconst counterexampleTraj
            counterexampleObs 1 p •
            RKHS.kerFun HE (pairDistVec 1 zero_le_one counterexampleTraj p) 1) r₀ = 1 / 3 := by
    rw [kerFun_one_sum_apply hScalar]
    have hEq := counterexample_sum_channel (c₁ := 1) (c₂ := 1)
      (γ := (1 : ℝ) * (2 : ℕ) * (1 : ℕ) * (1 : ℕ)) zero_le_one zero_le_one (by positivity)
      rfl hPSD
    rw [one_smul, ← hRmatEq, ← unscaledRepresenterCoeffA_def] at hEq
    exact hEq.trans (by norm_num)
  refine ⟨HE, HE, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    counterexampleTraj, counterexampleObs, hMercer, hBounded,
    by simp [counterexampleTraj, counterexamplePosConfig],
    by simp [counterexampleTraj, counterexamplePosConfig],
    by simp [counterexampleTraj, counterexamplePosConfig],
    by simp [counterexampleTraj, counterexamplePosConfig],
    by simp [counterexampleObs],
    by simp [counterexampleObs],
    hExactE, hExactA, ?_, hUnscaledE, hUnscaledA,
    by rw [hUnscaledE, hExactE]; norm_num,
    by rw [hUnscaledA, hExactA]; norm_num⟩
  intro σ hσ
  obtain ⟨hPostE, hPostA, _, _⟩ := representer_theorem 1 zero_le_one HE HE hMercer
    counterexampleTraj counterexampleObs one_half_pos zero_lt_one hσ
  exact ⟨(hPostE r₀).trans hExactE, (hPostA r₀).trans hExactA⟩

section JointGPKRRWitness

open MeasureTheory ProbabilityTheory

private noncomputable def quadMercerKernel (r r' : Set.Icc (0 : ℝ) 1) : ℝ :=
  1 + r.1 * r'.1

private theorem continuous_quadMercerKernel :
    Continuous (Function.uncurry quadMercerKernel) :=
  continuous_const.add
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))

private theorem posSemidef_quadMercerKernel : Matrix.PosSemidef quadMercerKernel := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext r r'
    change quadMercerKernel r' r = quadMercerKernel r r'
    simp only [quadMercerKernel]
    ring
  · have hEq : (v.sum fun x vx ↦ v.sum fun y vy ↦ star vx * quadMercerKernel x y * vy) =
        (∑ x ∈ v.support, v x) ^ 2 + (∑ x ∈ v.support, v x * x.1) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, quadMercerKernel, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hEq]
    positivity

private def toPosConfig12 (v : EuclideanSpace ℝ (SnapIdx 2 1)) : PosConfig 1 2 :=
  fun i ↦ WithLp.toLp 2 fun a ↦ v (i, a)

private theorem vecSnap_toPosConfig12 (v : EuclideanSpace ℝ (SnapIdx 2 1)) :
    vecSnap (toPosConfig12 v) = v := by
  ext ⟨i, a⟩
  rw [vecSnap_apply]
  rfl

/-- Joint non-vacuity witness on a concrete product probability space $\Omega_1 \times \Omega_2$
and genuine quadratic Mercer-kernel RKHS ($\lambda^E = 1, \lambda^A = 2, \mathbf{m} = 2,
\sigma = 1, d = 1, N = 2, M = L = 1$), simultaneously satisfying `IndepCenteredGPPrior` under
rescaled priors, i.i.d. Gaussian noise laws, mutual independence of priors and noise, the linear
force observation model, the predictive posterior `condDistrib` laws for both $\phi^E$ and $\phi^A$,
and the Representer Theorem coincidence between posterior means and `krrMinimizer`. -/
theorem exists_joint_gp_krr_witness :
    let K : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := fun r r' ↦ 1 + r.1 * r'.1
    let Fα : StateConfig 1 2 → PosConfig 1 2 := fun Y ↦ (-1 : ℝ) • Y.2
    let KEtilde := rescaledPriorKernel 1 1 2 1 1 K
    let KAtilde := rescaledPriorKernel 1 1 2 1 2 K
    ∃ (HE HA : Type) (_ : NormedAddCommGroup HE) (_ : InnerProductSpace ℝ HE)
      (_ : CompleteSpace HE) (_ : RKHS ℝ HE (Set.Icc (0 : ℝ) 1) ℝ)
      (_ : NormedAddCommGroup HA) (_ : InnerProductSpace ℝ HA)
      (_ : CompleteSpace HA) (_ : RKHS ℝ HA (Set.Icc (0 : ℝ) 1) ℝ)
      (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P)
      (Y : Fin 1 → Fin 1 → StateConfig 1 2)
      (φE φA : Set.Icc (0 : ℝ) 1 → Ω → ℝ) (ε Z : Fin 1 → Fin 1 → Ω → PosConfig 1 2),
      MercerKernelAssump 1 HE HA K K ∧
      PairDistBounded 1 (Y 0 0).1 ∧
      (Y 0 0).1 0 0 = 0 ∧ (Y 0 0).1 1 0 = 1 ∧
      (Y 0 0).2 0 0 = 0 ∧ (Y 0 0).2 1 0 = 1 ∧
      IndepCenteredGPPrior P 1 KEtilde KAtilde φE φA ∧
      (∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω))
        (multivariateGaussian 0 (((1 : ℝ) ^ 2) • 1)) P) ∧
      iIndepFun (fun (p : Fin 1 × Fin 1) ω ↦ vecSnap (ε p.1 p.2 ω)) P ∧
      IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
        (fun ω (p : Fin 1 × Fin 1) ↦ vecSnap (ε p.1 p.2 ω)) P ∧
      (∀ m l ω, (2 : ℝ) • Z m l ω =
        Fα (Y m l) + interactionForceIcc 1 zero_le_one (φE · ω) (φA · ω) (Y m l) + ε m l ω) ∧
      (∀ rStar : Set.Icc (0 : ℝ) 1,
        let Zscaled := fun ω ↦ vecTraj (fun m l ↦ (2 : ℝ) • Z m l ω)
        condDistrib (φE rStar) Zscaled P =ᵐ[P.map Zscaled] fun z ↦
          gaussianReal
            (posteriorMeanE 1 zero_le_one KEtilde KAtilde Y 1
              (fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar)
            (Real.toNNReal (posteriorVarE 1 zero_le_one KEtilde KAtilde Y 1 rStar))) ∧
      (∀ rStar : Set.Icc (0 : ℝ) 1,
        let Zscaled := fun ω ↦ vecTraj (fun m l ↦ (2 : ℝ) • Z m l ω)
        condDistrib (φA rStar) Zscaled P =ᵐ[P.map Zscaled] fun z ↦
          gaussianReal
            (posteriorMeanA 1 zero_le_one KEtilde KAtilde Y 1
              (fun idx ↦ z idx - vecTraj (fun m l ↦ Fα (Y m l)) idx) rStar)
            (Real.toNNReal (posteriorVarA 1 zero_le_one KEtilde KAtilde Y 1 rStar))) ∧
      (∀ (z : EmpiricalTrajSpace 1 1 2 1) (rStar : Set.Icc (0 : ℝ) 1),
        posteriorMeanE 1 zero_le_one KEtilde KAtilde Y 1
            (fun idx ↦ z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) rStar =
          (krrMinimizer 1 zero_le_one HE HA Y z zero_lt_one (show (0 : ℝ) < 2 by norm_num)).fst
            rStar ∧
        posteriorMeanA 1 zero_le_one KEtilde KAtilde Y 1
            (fun idx ↦ z.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) rStar =
          (krrMinimizer 1 zero_le_one HE HA Y z zero_lt_one (show (0 : ℝ) < 2 by norm_num)).snd
            rStar) := by
  intro K Fα KEtilde KAtilde
  let Y := counterexampleTraj
  have hKeq : K = quadMercerKernel := rfl
  have hMercerK : IsMercerKernel 1 K :=
    isMercerKernel_iff.mpr ⟨continuous_quadMercerKernel, posSemidef_quadMercerKernel⟩
  let Kop : Matrix (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) (ℝ →L[ℝ] ℝ) :=
    Matrix.of fun r r' ↦ quadMercerKernel r r' • ContinuousLinearMap.id ℝ ℝ
  have hKopPSD : Kop.PosSemidef := by
    rw [RKHS.posSemidef_iff_re_sum_kernel']
    have hsym (a b : Set.Icc (0 : ℝ) 1) : quadMercerKernel a b = quadMercerKernel b a :=
      by simpa using posSemidef_quadMercerKernel.isHermitian.apply b a
    refine ⟨?_, fun vv ↦ ?_⟩
    · ext x y
      rw [Matrix.conjTranspose_apply]
      dsimp only [Kop]
      rw [Matrix.of_apply, Matrix.of_apply, ContinuousLinearMap.star_eq_adjoint]
      refine ext_inner_right ℝ fun (w : ℝ) ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_smul_right, hsym y x]
    · have hEq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦
          ⟪Kop x' x w, w'⟫) =
          vv.sum fun x w ↦ vv.sum fun x' w' ↦ star w * quadMercerKernel x x' * w' :=
        Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun x' _ ↦ by
          dsimp only [Kop]
          simp only [Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
            RCLike.inner_apply, conj_trivial, star_trivial, hsym x' x]
          ring
      simpa only [RCLike.re_to_real, hEq] using posSemidef_quadMercerKernel.2 vv
  let : Fact Kop.PosSemidef := ⟨hKopPSD⟩
  let HE := RKHS.OfKernel Kop
  have hScalar : RKHS.IsScalarIdKernel HE K := by
    rw [RKHS.isScalarIdKernel_iff]
    intro r r'
    rw [RKHS.OfKernel.kernel_ofKernel]
    rfl
  have hMercer : MercerKernelAssump 1 HE HE K K :=
    mercerKernelAssump_iff.mpr ⟨zero_lt_one, hMercerK, hMercerK, hScalar, hScalar⟩
  have hKEtildePSD : Matrix.PosSemidef KEtilde :=
    (isMercerKernel_iff.mp
      (isMercerKernel_rescaledPriorKernel 1 1 2 1 (by norm_num : (0 : ℝ) ≤ 1) hMercerK)).2
  have hKAtildePSD : Matrix.PosSemidef KAtilde :=
    (isMercerKernel_iff.mp
      (isMercerKernel_rescaledPriorKernel 1 1 2 1 (by norm_num : (0 : ℝ) ≤ 2) hMercerK)).2
  obtain ⟨Ω₁, hNontriv₁, _, P₁, φE₀, φA₀, hGP₁⟩ :=
    exists_indepCenteredGPPrior zero_le_one hKEtildePSD hKAtildePSD
  have hIff₁ := indepCenteredGPPrior_iff.mp hGP₁
  have _ : IsProbabilityMeasure P₁ := hIff₁.1
  let Ω₂ := (Fin 1 × Fin 1) → EuclideanSpace ℝ (SnapIdx 2 1)
  let μNoise : Measure (EuclideanSpace ℝ (SnapIdx 2 1)) :=
    multivariateGaussian 0 (((1 : ℝ) ^ 2) • 1)
  let P₂ : Measure Ω₂ := Measure.pi fun _ : Fin 1 × Fin 1 ↦ μNoise
  have _ : IsProbabilityMeasure P₂ := inferInstance
  let Ω := Ω₁ × Ω₂
  have hNontriv : Nontrivial Ω :=
    let ⟨ω₁, ω₁', hne⟩ := hNontriv₁
    ⟨(ω₁, 0), (ω₁', 0), fun h ↦ hne (congrArg Prod.fst h)⟩
  let P : Measure Ω := P₁.prod P₂
  have _ : IsProbabilityMeasure P := inferInstance
  let φE : Set.Icc (0 : ℝ) 1 → Ω → ℝ := fun r ω ↦ φE₀ r ω.1
  let φA : Set.Icc (0 : ℝ) 1 → Ω → ℝ := fun r ω ↦ φA₀ r ω.1
  let ε : Fin 1 → Fin 1 → Ω → PosConfig 1 2 := fun m l ω ↦ toPosConfig12 (ω.2 (m, l))
  let Z : Fin 1 → Fin 1 → Ω → PosConfig 1 2 := fun m l ω ↦
    (2⁻¹ : ℝ) • (Fα (Y m l) + interactionForceIcc 1 zero_le_one (φE · ω) (φA · ω) (Y m l) +
      ε m l ω)
  have hLawFst : HasLaw (Prod.fst : Ω → Ω₁) P₁ P := measurePreserving_fst.hasLaw
  have hLawSnd : HasLaw (Prod.snd : Ω → Ω₂) P₂ P := measurePreserving_snd.hasLaw
  have hMeasE : ∀ r, Measurable (φE r) := fun r ↦ (hIff₁.2.2.2.1 r).comp measurable_fst
  have hMeasA : ∀ r, Measurable (φA r) := fun r ↦ (hIff₁.2.2.2.2.1 r).comp measurable_fst
  have hGP : IndepCenteredGPPrior P 1 KEtilde KAtilde φE φA := by
    rw [indepCenteredGPPrior_iff]
    refine ⟨inferInstance, ⟨fun I ↦ ?_⟩, ⟨fun I ↦ ?_⟩, hMeasE, hMeasA, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := hIff₁.2.1.hasGaussianLaw I
      have hL : HasLaw (fun ω : Ω ↦ I.restrict (φE · ω))
          (P₁.map fun ω₁ ↦ I.restrict (φE₀ · ω₁)) P :=
        (hasLaw_map h0.aemeasurable).comp hLawFst
      exact ⟨hL.aemeasurable, by rw [hL.map_eq]; exact h0.isGaussian_map⟩
    · have h0 := hIff₁.2.2.1.hasGaussianLaw I
      have hL : HasLaw (fun ω : Ω ↦ I.restrict (φA · ω))
          (P₁.map fun ω₁ ↦ I.restrict (φA₀ · ω₁)) P :=
        (hasLaw_map h0.aemeasurable).comp hLawFst
      exact ⟨hL.aemeasurable, by rw [hL.map_eq]; exact h0.isGaussian_map⟩
    · have hMeasE0 : Measurable (fun ω₁ (r : Set.Icc (0 : ℝ) 1) ↦ φE₀ r ω₁) :=
        measurable_pi_iff.mpr hIff₁.2.2.2.1
      have hMeasA0 : Measurable (fun ω₁ (r : Set.Icc (0 : ℝ) 1) ↦ φA₀ r ω₁) :=
        measurable_pi_iff.mpr hIff₁.2.2.2.2.1
      change ((fun ω₁ r ↦ φE₀ r ω₁) ∘ Prod.fst) ⟂ᵢ[P] ((fun ω₁ r ↦ φA₀ r ω₁) ∘ Prod.fst)
      rw [indepFun_iff_map_prod_eq_prod_map_map
        (hMeasE0.comp measurable_fst).aemeasurable (hMeasA0.comp measurable_fst).aemeasurable]
      change (P.map ((fun ω₁ ↦ ((fun r ↦ φE₀ r ω₁), (fun r ↦ φA₀ r ω₁))) ∘ Prod.fst)) =
        (P.map ((fun ω₁ r ↦ φE₀ r ω₁) ∘ Prod.fst)).prod
          (P.map ((fun ω₁ r ↦ φA₀ r ω₁) ∘ Prod.fst))
      rw [← Measure.map_map (hMeasE0.prodMk hMeasA0) measurable_fst,
        ← Measure.map_map hMeasE0 measurable_fst, ← Measure.map_map hMeasA0 measurable_fst,
        measurePreserving_fst.map_eq]
      exact hIff₁.2.2.2.2.2.1.map_prod_eq_prod_map_map hMeasE0.aemeasurable hMeasA0.aemeasurable
    · intro r
      change ∫ ω, φE₀ r (Prod.fst ω) ∂P = 0
      rw [← integral_map measurable_fst.aemeasurable (hIff₁.2.2.2.1 r).aestronglyMeasurable,
        measurePreserving_fst.map_eq]
      exact hIff₁.2.2.2.2.2.2.1 r
    · intro r
      change ∫ ω, φA₀ r (Prod.fst ω) ∂P = 0
      rw [← integral_map measurable_fst.aemeasurable (hIff₁.2.2.2.2.1 r).aestronglyMeasurable,
        measurePreserving_fst.map_eq]
      exact hIff₁.2.2.2.2.2.2.2.1 r
    · intro r r'
      rw [hLawFst.covariance_fun_comp (hIff₁.2.2.2.1 r).aemeasurable
        (hIff₁.2.2.2.1 r').aemeasurable]
      exact hIff₁.2.2.2.2.2.2.2.2.1 r r'
    · intro r r'
      rw [hLawFst.covariance_fun_comp (hIff₁.2.2.2.2.1 r).aemeasurable
        (hIff₁.2.2.2.2.1 r').aemeasurable]
      exact hIff₁.2.2.2.2.2.2.2.2.2 r r'
  have hε_law : ∀ m l, HasLaw (fun ω ↦ vecSnap (ε m l ω)) μNoise P := fun m l ↦ by
    have hEq : (fun ω : Ω ↦ vecSnap (ε m l ω)) = fun ω ↦ ω.2 (m, l) :=
      funext fun ω ↦ vecSnap_toPosConfig12 (ω.2 (m, l))
    rw [hEq]
    exact ((MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 × Fin 1 ↦ μNoise) (m, l)).hasLaw).comp hLawSnd
  have hε_iIndep : iIndepFun (fun (p : Fin 1 × Fin 1) ω ↦ vecSnap (ε p.1 p.2 ω)) P := by
    have hPi : iIndepFun (fun (p : Fin 1 × Fin 1) (ω₂ : Ω₂) ↦ ω₂ p) P₂ :=
      iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
    have hEq : (fun (p : Fin 1 × Fin 1) ω ↦ vecSnap (ε p.1 p.2 ω)) =
        fun p ω ↦ ω.2 p := by
      funext p ω; exact vecSnap_toPosConfig12 (ω.2 p)
    rw [hEq]
    rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun (p : Fin 1 × Fin 1) (ω : Ω) ↦ ω.2 p) fun p ↦
      ((measurable_pi_apply p).comp measurable_snd).aemeasurable]
    have h1 : P.map (fun ω (p : Fin 1 × Fin 1) ↦ ω.2 p) = P₂.map id := by
      change P.map (id ∘ Prod.snd) = _
      rw [← Measure.map_map measurable_id measurable_snd, measurePreserving_snd.map_eq]
    rw [h1]
    have h2 : ∀ p : Fin 1 × Fin 1,
        P.map (fun ω ↦ ω.2 p) = P₂.map (fun ω₂ : Ω₂ ↦ ω₂ p) := fun p ↦ by
      change P.map ((fun ω₂ : Ω₂ ↦ ω₂ p) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply p) measurable_snd, measurePreserving_snd.map_eq]
    simp_rw [h2]
    exact hPi.map_fun_eq_pi_map fun _ ↦ (measurable_pi_apply _).aemeasurable
  have hIndep : IndepFun (fun ω ↦ ((fun r ↦ φE r ω), (fun r ↦ φA r ω)))
      (fun ω (p : Fin 1 × Fin 1) ↦ vecSnap (ε p.1 p.2 ω)) P := by
    have hMeasPair : Measurable (fun ω₁ : Ω₁ ↦ ((fun r ↦ φE₀ r ω₁), (fun r ↦ φA₀ r ω₁))) :=
      (measurable_pi_iff.mpr hIff₁.2.2.2.1).prodMk (measurable_pi_iff.mpr hIff₁.2.2.2.2.1)
    have hEqVec : (fun ω (p : Fin 1 × Fin 1) ↦ vecSnap (ε p.1 p.2 ω)) = fun ω p ↦ ω.2 p := by
      funext ω p; exact vecSnap_toPosConfig12 (ω.2 p)
    rw [hEqVec]
    exact ((indepFun_iff_hasLaw_prodMk_prod hLawFst hLawSnd).mpr HasLaw.id).comp
      hMeasPair measurable_id
  have hZ : ∀ m l ω, (2 : ℝ) • Z m l ω =
      Fα (Y m l) + interactionForceIcc 1 zero_le_one (φE · ω) (φA · ω) (Y m l) + ε m l ω :=
    fun m l ω ↦ by
      simp only [Z, smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul]
  have hBounded : PairDistBounded 1 (Y 0 0).1 := by
    rw [pairDistBounded_iff]
    intro i j
    have hSq : ‖(Y 0 0).1 j - (Y 0 0).1 i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> simp [Y, counterexampleTraj, counterexamplePosConfig]
    nlinarith [norm_nonneg ((Y 0 0).1 j - (Y 0 0).1 i)]
  refine ⟨HE, HE, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    Ω, hNontriv, inferInstance, P, inferInstance, Y, φE, φA, ε, Z, hMercer, hBounded,
    by simp [Y, counterexampleTraj, counterexamplePosConfig],
    by simp [Y, counterexampleTraj, counterexamplePosConfig],
    by simp [Y, counterexampleTraj, counterexamplePosConfig],
    by simp [Y, counterexampleTraj, counterexamplePosConfig],
    hGP, hε_law, hε_iIndep, hIndep, hZ, ?_, ?_, ?_⟩
  · intro rStar
    exact condDistrib_phiE_given_noisyTraj zero_le_one hGP Fα Y one_ne_zero 2
      hε_law hε_iIndep hIndep hZ rStar
  · intro rStar
    exact condDistrib_phiA_given_noisyTraj zero_le_one hGP Fα Y one_ne_zero 2
      hε_law hε_iIndep hIndep hZ rStar
  · intro z rStar
    obtain ⟨hE, hA, _, _⟩ := representer_theorem 1 zero_le_one HE HE hMercer Y z
      zero_lt_one (show (0 : ℝ) < 2 by norm_num) zero_lt_one
    exact ⟨hE rStar, hA rStar⟩

end JointGPKRRWitness

end Papers.arxiv_2311_00902
