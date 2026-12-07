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
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2311_00902.EmpiricalSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Empirical Sampling Operator, Finite-Rank Adjoint, and Regularized Risk Minimizer

This module formalizes the operator-theoretic framework of Appendix D and
Section 3.1 of `arXiv:2311.00902v1` on the product reproducing kernel
Hilbert space $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ (`WithLp 2 (HE × HA)`) and the weighted
empirical trajectory Hilbert space `EmpiricalTrajSpace M L N d`, proved under
standard Lean axioms:

* `Papers.arxiv_2311_00902.samplingOp`: the continuous linear empirical sampling operator
  $A_M : \mathcal{H}_{K^E} \times \mathcal{H}_{K^A} \to \mathbb{R}^{dNML}$, together with
  Euclidean and difference-matrix coordinate bridges.
* `Papers.arxiv_2311_00902.finiteDimensional_range_adjoint_samplingOp`,
  `Papers.arxiv_2311_00902.isCompactOperator_samplingOp`,
  `Papers.arxiv_2311_00902.adjoint_samplingOp_fst_eq`,
  `Papers.arxiv_2311_00902.adjoint_samplingOp_snd_eq`: finite-rank and compactness properties of
  $A_M$ and $A_M^*$, and explicit kernel-section expansions of $A_M^* \mathbb{W}$ both in verbatim
  nested sum form (`ms.tex:2294–2296`) and flat `TrajPairIdx` difference-matrix transpose form.
* `Papers.arxiv_2311_00902.normalOp`, `Papers.arxiv_2311_00902.isSelfAdjoint_normalOp`,
  `Papers.arxiv_2311_00902.isPositive_normalOp`, `Papers.arxiv_2311_00902.normalOp_fst_eq`,
  `Papers.arxiv_2311_00902.normalOp_snd_eq`: the positive self-adjoint normal operator
  $B_M = A_M^* A_M$ and its double-sum kernel expansion (`ms.tex:2299–2303`).
* `Papers.arxiv_2311_00902.regDiagOp`, `Papers.arxiv_2311_00902.normalAddRegEquiv`,
  `Papers.arxiv_2311_00902.regularizedEmpiricalRisk`,
  `Papers.arxiv_2311_00902.krrMinimizer`,
  `Papers.arxiv_2311_00902.existsUnique_isMinOn_regularizedEmpiricalRisk`: invertible shifted
  normal operator $B_M + \boldsymbol{\lambda}$, regularized empirical risk functional
  $\mathcal{E}^{\boldsymbol{\lambda}, M}$, normal-equation
  characterization, exact quadratic excess identity, and existence and uniqueness of the global
  minimizer $\phi_{\mathcal{H}_{K^E}\times\mathcal{H}_{K^A}}^{\boldsymbol{\lambda}, M} =
  (B_M + \boldsymbol{\lambda})^{-1} A_M^* \mathbb{Z}_{\sigma^2, M}$.

## Source correspondence

* Equation `\label{regularizedrisk1}` (`ms.tex:947–949`).
* Proposition `\label{eoperator}` (`ms.tex:2285–2316`), equations `\label{finiterank}`
  (`ms.tex:2288`), `ms.tex:2294–2296`, `ms.tex:2299–2303`, and `\label{em}` (`ms.tex:2310`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_00902

open ContinuousLinearMap
open scoped RealInnerProductSpace Matrix

/-! ### Empirical sampling operator $A_M$ -/

section SamplingOp

variable {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
  (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]

private noncomputable def samplingCoordCLM
    (Y : Fin M → Fin L → StateConfig d N) (idx : TrajIdx M L N d) :
    WithLp 2 (HE × HA) →L[ℝ] ℝ :=
  (N : ℝ)⁻¹ • ∑ j : Fin N,
    ((((Y idx.1 idx.2.1).1 j idx.2.2.2 - (Y idx.1 idx.2.1).1 idx.2.2.1 idx.2.2.2) •
        (RKHS.eval HE (pairDistIcc R hR (Y idx.1 idx.2.1).1 idx.2.2.1 j)).comp
          (WithLp.fstL 2 ℝ HE HA)) +
      (((Y idx.1 idx.2.1).2 j idx.2.2.2 - (Y idx.1 idx.2.1).2 idx.2.2.1 idx.2.2.2) •
        (RKHS.eval HA (pairDistIcc R hR (Y idx.1 idx.2.1).1 idx.2.2.1 j)).comp
          (WithLp.sndL 2 ℝ HE HA)))

private theorem samplingCoordCLM_apply
    (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA))
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    samplingCoordCLM R hR HE HA Y (m, l, i, a) φ =
      interactionForceIcc R hR φ.fst φ.snd (Y m l) i a := by
  simp only [samplingCoordCLM, smul_apply, sum_apply, add_apply, comp_apply, RKHS.eval_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, interactionForceIcc_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Continuous linear empirical sampling operator
$A_M : \mathcal{H}_{K^E} \times \mathcal{H}_{K^A} \to \mathbb{R}^{dNML}$
(`\label{eoperator}`, `ms.tex:2285–2290`), mapping
$\boldsymbol{\varphi} = (\varphi^E, \varphi^A)$ to the trajectory interaction-force evaluations
$\{\mathbf{f}_{\boldsymbol{\varphi}}(\mathbf{Y}^{(m,l)})\}_{m,l=1}^{M,L}$ in
`EmpiricalTrajSpace M L N d`. -/
noncomputable def samplingOp (Y : Fin M → Fin L → StateConfig d N) :
    WithLp 2 (HE × HA) →L[ℝ] EmpiricalTrajSpace M L N d :=
  let toPiLp :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : TrajIdx M L N d ↦ ℝ)).symm.toContinuousLinearMap
  EmpiricalTrajSpace.empScale M L N •
    (EmpiricalTrajSpace.toEuclideanEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (toPiLp.comp (ContinuousLinearMap.pi (samplingCoordCLM R hR HE HA Y))))

theorem samplingOp_val (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    (samplingOp R hR HE HA Y φ).val =
      fun m l ↦ interactionForceIcc R hR φ.fst φ.snd (Y m l) := by
  ext m l i a
  have hScale : EmpiricalTrajSpace.empScale M L N ≠ 0 :=
    (EmpiricalTrajSpace.empScale_pos M L N).ne'
  simp only [samplingOp, smul_apply, comp_apply, EmpiricalTrajSpace.smul_val, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul]
  change EmpiricalTrajSpace.empScale M L N *
      ((EmpiricalTrajSpace.empScale M L N)⁻¹ * samplingCoordCLM R hR HE HA Y (m, l, i, a) φ) =
    interactionForceIcc R hR φ.fst φ.snd (Y m l) i a
  rw [← mul_assoc, mul_inv_cancel₀ hScale, one_mul, samplingCoordCLM_apply]

theorem samplingOp_def (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    samplingOp R hR HE HA Y φ =
      ⟨fun m l ↦ interactionForceIcc R hR φ.fst φ.snd (Y m l)⟩ :=
  EmpiricalTrajSpace.ext (samplingOp_val R hR HE HA Y φ)

@[simp]
theorem samplingOp_val_apply (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA))
    (m : Fin M) (l : Fin L) (i : Fin N) :
    (samplingOp R hR HE HA Y φ).val m l i =
      interactionForceIcc R hR φ.fst φ.snd (Y m l) i := by
  rw [samplingOp_val]

theorem vecTraj_samplingOp_val (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    vecTraj (samplingOp R hR HE HA Y φ).val =
      vecTraj (fun m l ↦ interactionForceIcc R hR φ.fst φ.snd (Y m l)) := by
  rw [samplingOp_val]

theorem toEuclideanEquiv_samplingOp_apply [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    EmpiricalTrajSpace.toEuclideanEquiv (samplingOp R hR HE HA Y φ) =
      (Real.sqrt ((M : ℝ) * (L : ℝ) * (N : ℝ)))⁻¹ •
        vecTraj (fun m l ↦ interactionForceIcc R hR φ.fst φ.snd (Y m l)) := by
  rw [EmpiricalTrajSpace.toEuclideanEquiv_apply, vecTraj_samplingOp_val]

/-- Coordinate representation of `samplingOp` via the block-diagonal difference matrices `rMatX`
and `rMatV` (`ms.tex:960–961`, `2338–2349`). -/
theorem samplingOp_val_eq_rMat_mulVec
    (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    (fun idx : TrajIdx M L N d ↦
        (samplingOp R hR HE HA Y φ).val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) =
      (N : ℝ)⁻¹ • (rMatX Y *ᵥ (fun p ↦ φ.fst (pairDistVec R hR Y p)) +
        rMatV Y *ᵥ (fun p ↦ φ.snd (pairDistVec R hR Y p))) := by
  ext ⟨m, l, i, a⟩
  simp only [samplingOp_val_apply, interactionForceIcc_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul, rMatX_mulVec_apply, rMatV_mulVec_apply,
    pairDistVec_apply, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem finiteDimensional_range_samplingOp (Y : Fin M → Fin L → StateConfig d N) :
    FiniteDimensional ℝ (LinearMap.range (samplingOp R hR HE HA Y).toLinearMap) :=
  inferInstance

theorem isCompactOperator_samplingOp (Y : Fin M → Fin L → StateConfig d N) :
    IsCompactOperator (samplingOp R hR HE HA Y) :=
  isCompactOperator_of_locallyCompactSpace_dom (samplingOp R hR HE HA Y)

end SamplingOp

/-! ### Diagonal regularization and empirical risk functional -/

/-- Componentwise regularization operator $\boldsymbol{\lambda} \cdot \boldsymbol{\varphi} =
(\lambda^E \varphi^E, \lambda^A \varphi^A)$ on `WithLp 2 (HE × HA)` (`ms.tex:2311`). -/
def regDiagOp (HE HA : Type*) [NormedAddCommGroup HE] [NormedSpace ℝ HE]
    [NormedAddCommGroup HA] [NormedSpace ℝ HA] (lamE lamA : ℝ) :
    WithLp 2 (HE × HA) →L[ℝ] WithLp 2 (HE × HA) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ HE HA).symm.toContinuousLinearMap.comp
    (((lamE • ContinuousLinearMap.id ℝ HE).prodMap (lamA • ContinuousLinearMap.id ℝ HA)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ HE HA).toContinuousLinearMap)

theorem regDiagOp_def (HE HA : Type*) [NormedAddCommGroup HE] [NormedSpace ℝ HE]
    [NormedAddCommGroup HA] [NormedSpace ℝ HA] (lamE lamA : ℝ) (φ : WithLp 2 (HE × HA)) :
    regDiagOp HE HA lamE lamA φ = WithLp.toLp 2 (lamE • φ.fst, lamA • φ.snd) := by rfl

@[simp]
theorem regDiagOp_fst (HE HA : Type*) [NormedAddCommGroup HE] [NormedSpace ℝ HE]
    [NormedAddCommGroup HA] [NormedSpace ℝ HA] (lamE lamA : ℝ) (φ : WithLp 2 (HE × HA)) :
    (regDiagOp HE HA lamE lamA φ).fst = lamE • φ.fst := by rfl

@[simp]
theorem regDiagOp_snd (HE HA : Type*) [NormedAddCommGroup HE] [NormedSpace ℝ HE]
    [NormedAddCommGroup HA] [NormedSpace ℝ HA] (lamE lamA : ℝ) (φ : WithLp 2 (HE × HA)) :
    (regDiagOp HE HA lamE lamA φ).snd = lamA • φ.snd := by rfl

theorem inner_regDiagOp_apply (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] (lamE lamA : ℝ)
    (φ ψ : WithLp 2 (HE × HA)) :
    ⟪regDiagOp HE HA lamE lamA φ, ψ⟫ = lamE * ⟪φ.fst, ψ.fst⟫ + lamA * ⟪φ.snd, ψ.snd⟫ := by
  rw [WithLp.prod_inner_apply]
  simp [real_inner_smul_left]

theorem isPositive_regDiagOp (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] {lamE lamA : ℝ}
    (hlamE : 0 ≤ lamE) (hlamA : 0 ≤ lamA) :
    (regDiagOp HE HA lamE lamA).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun φ ψ ↦ ?_, fun φ ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, regDiagOp_fst, regDiagOp_snd, real_inner_smul_left, real_inner_smul_right]
  · rw [inner_regDiagOp_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity

section EmpiricalRisk

variable {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
  (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]

/-- Regularized empirical risk functional
$\mathcal{E}^{\boldsymbol{\lambda}, M}(\boldsymbol{\varphi}) =
\|A_M \boldsymbol{\varphi} - \mathbb{Z}_{\sigma^2, M}\|^2 +
\lambda^E \|\varphi^E\|_{\mathcal{H}_{K^E}}^2 +
\lambda^A \|\varphi^A\|_{\mathcal{H}_{K^A}}^2$
(`\label{regularizedrisk1}`, `ms.tex:947–949`, `2306–2307`). -/
noncomputable def regularizedEmpiricalRisk
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d) (lamE lamA : ℝ)
    (φ : WithLp 2 (HE × HA)) : ℝ :=
  ‖samplingOp R hR HE HA Y φ - Z‖ ^ 2 + lamE * ‖φ.fst‖ ^ 2 + lamA * ‖φ.snd‖ ^ 2

theorem regularizedEmpiricalRisk_def
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d) (lamE lamA : ℝ) :
    regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA =
      fun φ ↦ ‖samplingOp R hR HE HA Y φ - Z‖ ^ 2 + lamE * ‖φ.fst‖ ^ 2 + lamA * ‖φ.snd‖ ^ 2 := by
  rfl

@[simp]
theorem regularizedEmpiricalRisk_apply
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d) (lamE lamA : ℝ)
    (φ : WithLp 2 (HE × HA)) :
    regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA φ =
      ‖samplingOp R hR HE HA Y φ - Z‖ ^ 2 + lamE * ‖φ.fst‖ ^ 2 + lamA * ‖φ.snd‖ ^ 2 := by
  rfl

/-- Explicit empirical-sum form of `\label{regularizedrisk1}` (`ms.tex:947–949`). -/
theorem regularizedEmpiricalRisk_eq_sum [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d) (lamE lamA : ℝ)
    (φ : WithLp 2 (HE × HA)) :
    regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA φ =
      ((L : ℝ) * (M : ℝ))⁻¹ * ∑ l : Fin L, ∑ m : Fin M,
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖interactionForceIcc R hR φ.fst φ.snd (Y m l) i - Z.val m l i‖ ^ 2) +
        lamE * ‖φ.fst‖ ^ 2 + lamA * ‖φ.snd‖ ^ 2 := by
  rw [regularizedEmpiricalRisk_apply, EmpiricalTrajSpace.norm_sq_eq]
  congr 2
  rw [Finset.sum_comm]
  simp only [EmpiricalTrajSpace.sub_val, Pi.sub_apply, samplingOp_val_apply, ← Finset.mul_sum]
  ring

/-- Operator-norm form $\|A_M \boldsymbol{\varphi} - \mathbb{Z}_{\sigma^2, M}\|^2 +
\|\sqrt{\boldsymbol{\lambda}} \cdot \boldsymbol{\varphi}\|_{\mathcal{H}_{K^E} \times
\mathcal{H}_{K^A}}^2$ (`ms.tex:2306–2307`). -/
theorem regularizedEmpiricalRisk_eq_norm_sq_add_sqrt_regDiagOp
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 ≤ lamE) (hlamA : 0 ≤ lamA) (φ : WithLp 2 (HE × HA)) :
    regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA φ =
      ‖samplingOp R hR HE HA Y φ - Z‖ ^ 2 +
        ‖regDiagOp HE HA (Real.sqrt lamE) (Real.sqrt lamA) φ‖ ^ 2 := by
  rw [regularizedEmpiricalRisk_apply, WithLp.prod_norm_sq_eq_of_L2, regDiagOp_fst, regDiagOp_snd,
    norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg lamE),
    Real.norm_of_nonneg (Real.sqrt_nonneg lamA), mul_pow, mul_pow, Real.sq_sqrt hlamE,
    Real.sq_sqrt hlamA, add_assoc]

end EmpiricalRisk

/-! ### Finite-rank adjoint $A_M^*$, normal operator $B_M$, and unique minimizer -/

private theorem rkhs_inner_kerFun_one {R : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Set.Icc (0 : ℝ) R) ℝ]
    (f : H) (r : Set.Icc (0 : ℝ) R) :
    ⟪f, RKHS.kerFun H r 1⟫ = f r := by
  rw [RKHS.inner_kerFun]
  simp

section NormalAndMinimizer

variable {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
  (HE HA : Type*) [NormedAddCommGroup HE] [InnerProductSpace ℝ HE] [CompleteSpace HE]
  [RKHS ℝ HE (Set.Icc (0 : ℝ) R) ℝ]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
  [RKHS ℝ HA (Set.Icc (0 : ℝ) R) ℝ]

/-- Normal operator $B_M = A_M^* A_M$ on $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$
(`ms.tex:2299`). -/
noncomputable def normalOp (Y : Fin M → Fin L → StateConfig d N) :
    WithLp 2 (HE × HA) →L[ℝ] WithLp 2 (HE × HA) :=
  (samplingOp R hR HE HA Y).adjoint.comp (samplingOp R hR HE HA Y)

theorem normalOp_def (Y : Fin M → Fin L → StateConfig d N) :
    normalOp R hR HE HA Y =
      (samplingOp R hR HE HA Y).adjoint.comp (samplingOp R hR HE HA Y) := by rfl

@[simp]
theorem normalOp_apply (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    normalOp R hR HE HA Y φ =
      (samplingOp R hR HE HA Y).adjoint (samplingOp R hR HE HA Y φ) := by rfl

/-- Proposition D.1, Part 1 (`\label{eoperator}`, `ms.tex:2292`): the adjoint $A_M^*$ of the
empirical sampling operator is a finite-rank operator. -/
theorem finiteDimensional_range_adjoint_samplingOp (Y : Fin M → Fin L → StateConfig d N) :
    FiniteDimensional ℝ (LinearMap.range (samplingOp R hR HE HA Y).adjoint.toLinearMap) :=
  LinearMap.finiteDimensional_range _

theorem finiteDimensional_range_normalOp (Y : Fin M → Fin L → StateConfig d N) :
    FiniteDimensional ℝ (LinearMap.range (normalOp R hR HE HA Y).toLinearMap) :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

theorem isCompactOperator_adjoint_samplingOp (Y : Fin M → Fin L → StateConfig d N) :
    IsCompactOperator (samplingOp R hR HE HA Y).adjoint :=
  isCompactOperator_of_locallyCompactSpace_rng (samplingOp R hR HE HA Y).adjoint

theorem isCompactOperator_normalOp (Y : Fin M → Fin L → StateConfig d N) :
    IsCompactOperator (normalOp R hR HE HA Y) :=
  (isCompactOperator_samplingOp R hR HE HA Y).clm_comp (samplingOp R hR HE HA Y).adjoint

theorem isPositive_normalOp (Y : Fin M → Fin L → StateConfig d N) :
    (normalOp R hR HE HA Y).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (samplingOp R hR HE HA Y)

theorem isSelfAdjoint_normalOp (Y : Fin M → Fin L → StateConfig d N) :
    IsSelfAdjoint (normalOp R hR HE HA Y) :=
  (isPositive_normalOp R hR HE HA Y).isSelfAdjoint

theorem inner_normalOp_self (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    ⟪normalOp R hR HE HA Y φ, φ⟫ = ‖samplingOp R hR HE HA Y φ‖ ^ 2 := by
  rw [normalOp_apply, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

private theorem adjoint_samplingOp_eq_toLp [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (W : EmpiricalTrajSpace M L N d) :
    (samplingOp R hR HE HA Y).adjoint W =
      WithLp.toLp 2
        (((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2)⁻¹ • ∑ p : TrajPairIdx M L N,
            ((rMatX Y)ᵀ *ᵥ fun idx ↦ W.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) p •
              RKHS.kerFun HE (pairDistVec R hR Y p) 1,
          ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2)⁻¹ • ∑ p : TrajPairIdx M L N,
            ((rMatV Y)ᵀ *ᵥ fun idx ↦ W.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) p •
              RKHS.kerFun HA (pairDistVec R hR Y p) 1) := by
  apply ext_inner_left ℝ
  intro φ
  rw [ContinuousLinearMap.adjoint_inner_right, EmpiricalTrajSpace.inner_eq,
    WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, real_inner_smul_right, inner_sum,
    rkhs_inner_kerFun_one]
  simp_rw [Fintype.sum_prod_type]
  have hInnerTerm : ∀ (m : Fin M) (l : Fin L) (i : Fin N),
      ⟪(samplingOp R hR HE HA Y φ).val m l i, W.val m l i⟫ =
        (N : ℝ)⁻¹ * ∑ j : Fin N,
          (((rMatX Y)ᵀ *ᵥ fun idx ↦ W.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) (m, l, i, j) *
              φ.fst (pairDistVec R hR Y (m, l, i, j)) +
            ((rMatV Y)ᵀ *ᵥ fun idx ↦ W.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) (m, l, i, j) *
              φ.snd (pairDistVec R hR Y (m, l, i, j))) := by
    intro m l i
    rw [samplingOp_val_apply, interactionForceIcc_apply, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, rMatX_transpose_mulVec_apply,
      rMatV_transpose_mulVec_apply, pairDistVec_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    have hE : (∑ a : Fin d, (W.val m l i).ofLp a *
        (((Y m l).1 j).ofLp a - ((Y m l).1 i).ofLp a)) =
        ∑ a : Fin d, (((Y m l).1 j).ofLp a - ((Y m l).1 i).ofLp a) * (W.val m l i).ofLp a :=
      Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hA : (∑ a : Fin d, (W.val m l i).ofLp a *
        (((Y m l).2 j).ofLp a - ((Y m l).2 i).ofLp a)) =
        ∑ a : Fin d, (((Y m l).2 j).ofLp a - ((Y m l).2 i).ofLp a) * (W.val m l i).ofLp a :=
      Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hE, hA]
    ring
  simp_rw [hInnerTerm, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Flat `TrajPairIdx` difference-matrix transpose formula for the energy component of $A_M^* W$
(`\label{eoperator}`, `ms.tex:2294`). -/
theorem adjoint_samplingOp_fst_eq_sum_trajPairIdx [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (W : EmpiricalTrajSpace M L N d) :
    ((samplingOp R hR HE HA Y).adjoint W).fst =
      ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2)⁻¹ • ∑ p : TrajPairIdx M L N,
        ((rMatX Y)ᵀ *ᵥ fun idx ↦ W.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) p •
          RKHS.kerFun HE (pairDistVec R hR Y p) 1 := by
  rw [adjoint_samplingOp_eq_toLp, WithLp.toLp_fst]

/-- Flat `TrajPairIdx` difference-matrix transpose formula for the alignment component of
$A_M^* W$ (`\label{eoperator}`, `ms.tex:2295`). -/
theorem adjoint_samplingOp_snd_eq_sum_trajPairIdx [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (W : EmpiricalTrajSpace M L N d) :
    ((samplingOp R hR HE HA Y).adjoint W).snd =
      ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2)⁻¹ • ∑ p : TrajPairIdx M L N,
        ((rMatV Y)ᵀ *ᵥ fun idx ↦ W.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) p •
          RKHS.kerFun HA (pairDistVec R hR Y p) 1 := by
  rw [adjoint_samplingOp_eq_toLp, WithLp.toLp_snd]

/-- Proposition D.1, Part 1 (`\label{eoperator}`, `ms.tex:2294`): explicit energy-channel formula
for the adjoint $A_M^* \mathbb{W}$. -/
theorem adjoint_samplingOp_fst_eq [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (W : EmpiricalTrajSpace M L N d) :
    ((samplingOp R hR HE HA Y).adjoint W).fst =
      ((L : ℝ) * (M : ℝ))⁻¹ • ∑ l : Fin L, ∑ m : Fin M, ∑ i : Fin N,
        ∑ i' ∈ Finset.univ.erase i,
          (((N : ℝ) ^ 2)⁻¹ * ⟪pairDiff (Y m l).1 i i', W.val m l i⟫) •
            RKHS.kerFun HE (pairDistIcc R hR (Y m l).1 i i') 1 := by
  rw [adjoint_samplingOp_fst_eq_sum_trajPairIdx]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hFactor : ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2)⁻¹ =
      ((L : ℝ) * (M : ℝ))⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
    rw [mul_comm (M : ℝ) (L : ℝ), mul_inv]
  rw [hFactor, ← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hSelf : ((rMatX Y)ᵀ *ᵥ fun idx ↦ W.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) (m, l, i, i) =
      0 := by
    simp [rMatX_transpose_mulVec_apply]
  rw [hSelf, zero_smul, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [smul_smul, pairDistVec_apply, rMatX_transpose_mulVec_apply]
  congr 1
  rw [PiLp.inner_apply, pairDiff_apply]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]

/-- Proposition D.1, Part 1 (`\label{eoperator}`, `ms.tex:2295`): explicit alignment-channel
formula for the adjoint $A_M^* \mathbb{W}$. -/
theorem adjoint_samplingOp_snd_eq [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (W : EmpiricalTrajSpace M L N d) :
    ((samplingOp R hR HE HA Y).adjoint W).snd =
      ((L : ℝ) * (M : ℝ))⁻¹ • ∑ l : Fin L, ∑ m : Fin M, ∑ i : Fin N,
        ∑ i' ∈ Finset.univ.erase i,
          (((N : ℝ) ^ 2)⁻¹ * ⟪pairDiff (Y m l).2 i i', W.val m l i⟫) •
            RKHS.kerFun HA (pairDistIcc R hR (Y m l).1 i i') 1 := by
  rw [adjoint_samplingOp_snd_eq_sum_trajPairIdx]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hFactor : ((M : ℝ) * (L : ℝ) * (N : ℝ) ^ 2)⁻¹ =
      ((L : ℝ) * (M : ℝ))⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
    rw [mul_comm (M : ℝ) (L : ℝ), mul_inv]
  rw [hFactor, ← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hSelf : ((rMatV Y)ᵀ *ᵥ fun idx ↦ W.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) (m, l, i, i) =
      0 := by
    simp [rMatV_transpose_mulVec_apply]
  rw [hSelf, zero_smul, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [smul_smul, pairDistVec_apply, rMatV_transpose_mulVec_apply]
  congr 1
  rw [PiLp.inner_apply, pairDiff_apply]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]

/-- Proposition D.1, Part 1 (`\label{eoperator}`, `ms.tex:2299–2300`): explicit double-sum
kernel-section expansion for the energy component of $B_M \boldsymbol{\varphi} = A_M^* A_M
\boldsymbol{\varphi}$. -/
theorem normalOp_fst_eq [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    (normalOp R hR HE HA Y φ).fst =
      ((L : ℝ) * (M : ℝ))⁻¹ • ∑ l : Fin L, ∑ m : Fin M, ∑ i : Fin N,
        ∑ i' ∈ Finset.univ.erase i, ∑ i'' ∈ Finset.univ.erase i,
          (((N : ℝ) ^ 3)⁻¹ *
            (⟪φ.fst, RKHS.kerFun HE (pairDistIcc R hR (Y m l).1 i i'') 1⟫ *
                ⟪pairDiff (Y m l).1 i i', pairDiff (Y m l).1 i i''⟫ +
              ⟪φ.snd, RKHS.kerFun HA (pairDistIcc R hR (Y m l).1 i i'') 1⟫ *
                ⟪pairDiff (Y m l).1 i i', pairDiff (Y m l).2 i i''⟫)) •
            RKHS.kerFun HE (pairDistIcc R hR (Y m l).1 i i') 1 := by
  rw [normalOp_apply, adjoint_samplingOp_fst_eq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [samplingOp_val_apply, interactionForceIcc_apply_erase_self, real_inner_smul_right,
    inner_sum, ← mul_assoc, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i'' _ ↦ ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, rkhs_inner_kerFun_one,
    rkhs_inner_kerFun_one]
  congr 1
  simp only [pairDiff_apply]
  ring

/-- Proposition D.1, Part 1 (`\label{eoperator}`, `ms.tex:2301–2303`): explicit double-sum
kernel-section expansion for the alignment component of $B_M \boldsymbol{\varphi} = A_M^* A_M
\boldsymbol{\varphi}$. -/
theorem normalOp_snd_eq [NeZero M] [NeZero L] [NeZero N]
    (Y : Fin M → Fin L → StateConfig d N) (φ : WithLp 2 (HE × HA)) :
    (normalOp R hR HE HA Y φ).snd =
      ((L : ℝ) * (M : ℝ))⁻¹ • ∑ l : Fin L, ∑ m : Fin M, ∑ i : Fin N,
        ∑ i' ∈ Finset.univ.erase i, ∑ i'' ∈ Finset.univ.erase i,
          (((N : ℝ) ^ 3)⁻¹ *
            (⟪φ.snd, RKHS.kerFun HA (pairDistIcc R hR (Y m l).1 i i'') 1⟫ *
                ⟪pairDiff (Y m l).2 i i', pairDiff (Y m l).2 i i''⟫ +
              ⟪φ.fst, RKHS.kerFun HE (pairDistIcc R hR (Y m l).1 i i'') 1⟫ *
                ⟪pairDiff (Y m l).2 i i', pairDiff (Y m l).1 i i''⟫)) •
            RKHS.kerFun HA (pairDistIcc R hR (Y m l).1 i i') 1 := by
  rw [normalOp_apply, adjoint_samplingOp_snd_eq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [samplingOp_val_apply, interactionForceIcc_apply_erase_self, real_inner_smul_right,
    inner_sum, ← mul_assoc, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i'' _ ↦ ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, rkhs_inner_kerFun_one,
    rkhs_inner_kerFun_one]
  congr 1
  simp only [pairDiff_apply]
  ring

/-- Invertible shifted normal operator $B_M + \boldsymbol{\lambda}$ on
$\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$ for $\lambda^E, \lambda^A > 0$ (`\label{em}`,
`ms.tex:2310`). -/
noncomputable def normalAddRegEquiv
    (Y : Fin M → Fin L → StateConfig d N) {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    WithLp 2 (HE × HA) ≃L[ℝ] WithLp 2 (HE × HA) :=
  let c : ℝ := min lamE lamA
  let hc : 0 < c := lt_min hlamE hlamA
  let T : WithLp 2 (HE × HA) →L[ℝ] WithLp 2 (HE × HA) :=
    normalOp R hR HE HA Y + regDiagOp HE HA (lamE - c) (lamA - c)
  let hT : T.IsPositive :=
    (isPositive_normalOp R hR HE HA Y).add
      (isPositive_regDiagOp HE HA (sub_nonneg.mpr (min_le_left lamE lamA))
        (sub_nonneg.mpr (min_le_right lamE lamA)))
  let e₀ := ContinuousLinearMap.posAddSmulEquiv T hT hc
  have hFwd : ∀ φ : WithLp 2 (HE × HA),
      (normalOp R hR HE HA Y + regDiagOp HE HA lamE lamA) φ = e₀ φ := by
    intro φ
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · simp only [e₀, T, ContinuousLinearMap.posAddSmulEquiv_apply, add_apply, WithLp.ofLp_fst,
        WithLp.add_fst, WithLp.smul_fst, regDiagOp_fst]
      rw [add_assoc, ← add_smul, sub_add_cancel]
    · simp only [e₀, T, ContinuousLinearMap.posAddSmulEquiv_apply, add_apply, WithLp.ofLp_snd,
        WithLp.add_snd, WithLp.smul_snd, regDiagOp_snd]
      rw [add_assoc, ← add_smul, sub_add_cancel]
  ContinuousLinearEquiv.equivOfInverse
    (normalOp R hR HE HA Y + regDiagOp HE HA lamE lamA)
    e₀.symm.toContinuousLinearMap
    (fun φ ↦ by rw [ContinuousLinearEquiv.coe_coe, hFwd φ]; exact e₀.symm_apply_apply φ)
    (fun ψ ↦ by rw [ContinuousLinearEquiv.coe_coe, hFwd (e₀.symm ψ)]; exact e₀.apply_symm_apply ψ)

@[simp]
theorem normalAddRegEquiv_apply
    (Y : Fin M → Fin L → StateConfig d N) {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA)
    (φ : WithLp 2 (HE × HA)) :
    normalAddRegEquiv R hR HE HA Y hlamE hlamA φ =
      normalOp R hR HE HA Y φ + regDiagOp HE HA lamE lamA φ := by rfl

theorem normalAddRegEquiv_toCLM
    (Y : Fin M → Fin L → StateConfig d N) {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    (normalAddRegEquiv R hR HE HA Y hlamE hlamA : WithLp 2 (HE × HA) →L[ℝ] WithLp 2 (HE × HA)) =
      normalOp R hR HE HA Y + regDiagOp HE HA lamE lamA := by rfl

/-- Unique minimizer $\phi_{\mathcal{H}_{K^E}\times\mathcal{H}_{K^A}}^{\boldsymbol{\lambda}, M} =
(B_M + \boldsymbol{\lambda})^{-1} A_M^* \mathbb{Z}_{\sigma^2, M}$ of the regularized empirical
risk `\label{em}` (`ms.tex:2309–2311`). -/
noncomputable def krrMinimizer
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) : WithLp 2 (HE × HA) :=
  (normalAddRegEquiv R hR HE HA Y hlamE hlamA).symm ((samplingOp R hR HE HA Y).adjoint Z)

theorem krrMinimizer_def
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    krrMinimizer R hR HE HA Y Z hlamE hlamA =
      (normalAddRegEquiv R hR HE HA Y hlamE hlamA).symm
        ((samplingOp R hR HE HA Y).adjoint Z) := by
  rfl

/-- Normal equation `(B_M + λ) φ* = A_M^* Z` satisfied by `krrMinimizer`. -/
theorem krrMinimizer_normal_eq
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    normalOp R hR HE HA Y (krrMinimizer R hR HE HA Y Z hlamE hlamA) +
        regDiagOp HE HA lamE lamA (krrMinimizer R hR HE HA Y Z hlamE hlamA) =
      (samplingOp R hR HE HA Y).adjoint Z :=
  (normalAddRegEquiv R hR HE HA Y hlamE hlamA).apply_symm_apply
    ((samplingOp R hR HE HA Y).adjoint Z)

/-- Uniqueness of solutions to the shifted normal equation `(B_M + λ) φ = A_M^* Z`. -/
theorem eq_krrMinimizer_of_normal_eq
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) {φ : WithLp 2 (HE × HA)}
    (h : normalOp R hR HE HA Y φ + regDiagOp HE HA lamE lamA φ =
      (samplingOp R hR HE HA Y).adjoint Z) :
    φ = krrMinimizer R hR HE HA Y Z hlamE hlamA :=
  (normalAddRegEquiv R hR HE HA Y hlamE hlamA).eq_symm_apply.mpr h

/-- Exact quadratic excess (Pythagoras) identity around `krrMinimizer`. -/
theorem regularizedEmpiricalRisk_sub_krrMinimizer
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) (φ : WithLp 2 (HE × HA)) :
    regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA φ -
        regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA
          (krrMinimizer R hR HE HA Y Z hlamE hlamA) =
      ‖samplingOp R hR HE HA Y (φ - krrMinimizer R hR HE HA Y Z hlamE hlamA)‖ ^ 2 +
        lamE * ‖φ.fst - (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst‖ ^ 2 +
        lamA * ‖φ.snd - (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd‖ ^ 2 := by
  set φStar := krrMinimizer R hR HE HA Y Z hlamE hlamA
  set δ := φ - φStar
  have hRes : samplingOp R hR HE HA Y φ - Z =
      (samplingOp R hR HE HA Y φStar - Z) + samplingOp R hR HE HA Y δ := by
    rw [map_sub]; abel
  have hFstSq : ‖φ.fst‖ ^ 2 = ‖φStar.fst‖ ^ 2 + 2 * ⟪φStar.fst, δ.fst⟫ + ‖δ.fst‖ ^ 2 := by
    rw [show φ.fst = φStar.fst + δ.fst by simp [δ], norm_add_sq_real]
  have hSndSq : ‖φ.snd‖ ^ 2 = ‖φStar.snd‖ ^ 2 + 2 * ⟪φStar.snd, δ.snd⟫ + ‖δ.snd‖ ^ 2 := by
    rw [show φ.snd = φStar.snd + δ.snd by simp [δ], norm_add_sq_real]
  have hCross : ⟪samplingOp R hR HE HA Y φStar - Z, samplingOp R hR HE HA Y δ⟫ +
      lamE * ⟪φStar.fst, δ.fst⟫ + lamA * ⟪φStar.snd, δ.snd⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, ← normalOp_apply, inner_sub_left,
      add_assoc, ← inner_regDiagOp_apply]
    have hEq := krrMinimizer_normal_eq R hR HE HA Y Z hlamE hlamA
    have hInner := congr_arg (fun u ↦ ⟪u, δ⟫) hEq
    simp only [inner_add_left] at hInner
    linarith
  rw [regularizedEmpiricalRisk_apply, regularizedEmpiricalRisk_apply, hRes, norm_add_sq_real,
    hFstSq, hSndSq]
  simp only [δ, WithLp.sub_fst, WithLp.sub_snd] at hCross ⊢
  linarith

theorem regularizedEmpiricalRisk_krrMinimizer_le
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) (φ : WithLp 2 (HE × HA)) :
    regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA (krrMinimizer R hR HE HA Y Z hlamE hlamA) ≤
      regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA φ := by
  have hSub := regularizedEmpiricalRisk_sub_krrMinimizer R hR HE HA Y Z hlamE hlamA φ
  have hNonneg : 0 ≤ ‖samplingOp R hR HE HA Y (φ - krrMinimizer R hR HE HA Y Z hlamE hlamA)‖ ^ 2 +
      lamE * ‖φ.fst - (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst‖ ^ 2 +
      lamA * ‖φ.snd - (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd‖ ^ 2 := by
    positivity
  linarith

/-- Global optimality of `krrMinimizer` (`\label{eoperator}`, Part 2). -/
theorem isLeast_regularizedEmpiricalRisk
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    IsLeast (Set.range (regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA))
      (regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA
        (krrMinimizer R hR HE HA Y Z hlamE hlamA)) :=
  ⟨⟨krrMinimizer R hR HE HA Y Z hlamE hlamA, rfl⟩, by
    rintro _ ⟨φ, rfl⟩
    exact regularizedEmpiricalRisk_krrMinimizer_le R hR HE HA Y Z hlamE hlamA φ⟩

/-- Strict global optimality of `krrMinimizer` (`\label{eoperator}`, Part 2). -/
theorem regularizedEmpiricalRisk_lt_of_ne_krrMinimizer
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) {φ : WithLp 2 (HE × HA)}
    (hφ : φ ≠ krrMinimizer R hR HE HA Y Z hlamE hlamA) :
    regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA (krrMinimizer R hR HE HA Y Z hlamE hlamA) <
      regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA φ := by
  have hSub := regularizedEmpiricalRisk_sub_krrMinimizer R hR HE HA Y Z hlamE hlamA φ
  have hNe : φ.fst ≠ (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst ∨
      φ.snd ≠ (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd := by
    by_contra hBoth
    push Not at hBoth
    apply hφ
    apply WithLp.ofLp_injective
    exact Prod.ext hBoth.1 hBoth.2
  rcases hNe with hFst | hSnd
  · have hPos : 0 < lamE * ‖φ.fst - (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst‖ ^ 2 :=
      mul_pos hlamE (sq_pos_of_pos (norm_sub_pos_iff.mpr hFst))
    have hNonneg1 :
        0 ≤ ‖samplingOp R hR HE HA Y (φ - krrMinimizer R hR HE HA Y Z hlamE hlamA)‖ ^ 2 :=
      sq_nonneg _
    have hNonneg2 : 0 ≤ lamA * ‖φ.snd - (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd‖ ^ 2 := by
      positivity
    linarith
  · have hPos : 0 < lamA * ‖φ.snd - (krrMinimizer R hR HE HA Y Z hlamE hlamA).snd‖ ^ 2 :=
      mul_pos hlamA (sq_pos_of_pos (norm_sub_pos_iff.mpr hSnd))
    have hNonneg1 :
        0 ≤ ‖samplingOp R hR HE HA Y (φ - krrMinimizer R hR HE HA Y Z hlamE hlamA)‖ ^ 2 :=
      sq_nonneg _
    have hNonneg2 : 0 ≤ lamE * ‖φ.fst - (krrMinimizer R hR HE HA Y Z hlamE hlamA).fst‖ ^ 2 := by
      positivity
    linarith

theorem isMinOn_regularizedEmpiricalRisk_krrMinimizer
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    IsMinOn (regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA) Set.univ
      (krrMinimizer R hR HE HA Y Z hlamE hlamA) :=
  fun φ _ ↦ regularizedEmpiricalRisk_krrMinimizer_le R hR HE HA Y Z hlamE hlamA φ

theorem eq_krrMinimizer_of_isMinOn
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) {φ : WithLp 2 (HE × HA)}
    (hmin : IsMinOn (regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA) Set.univ φ) :
    φ = krrMinimizer R hR HE HA Y Z hlamE hlamA := by
  by_contra hNe
  exact not_lt_of_ge (hmin (Set.mem_univ _))
    (regularizedEmpiricalRisk_lt_of_ne_krrMinimizer R hR HE HA Y Z hlamE hlamA hNe)

/-- Proposition D.1, Part 2 (`\label{eoperator}`, `ms.tex:2304–2312`): for
$\lambda^E, \lambda^A > 0$, there exists a unique global minimizer of
$\mathcal{E}^{\boldsymbol{\lambda}, M}$ on $\mathcal{H}_{K^E} \times \mathcal{H}_{K^A}$, namely
`krrMinimizer R hR HE HA Y Z hlamE hlamA`. -/
theorem existsUnique_isMinOn_regularizedEmpiricalRisk
    (Y : Fin M → Fin L → StateConfig d N) (Z : EmpiricalTrajSpace M L N d)
    {lamE lamA : ℝ} (hlamE : 0 < lamE) (hlamA : 0 < lamA) :
    ∃! φ : WithLp 2 (HE × HA),
      IsMinOn (regularizedEmpiricalRisk R hR HE HA Y Z lamE lamA) Set.univ φ :=
  ⟨krrMinimizer R hR HE HA Y Z hlamE hlamA,
    isMinOn_regularizedEmpiricalRisk_krrMinimizer R hR HE HA Y Z hlamE hlamA,
    fun _ hφ ↦ eq_krrMinimizer_of_isMinOn R hR HE HA Y Z hlamE hlamA hφ⟩

end NormalAndMinimizer

end Papers.arxiv_2311_00902
