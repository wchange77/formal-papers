module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
"Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems",
arXiv:2201.07327 (v1), https://arxiv.org/abs/2201.07327. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2201_07327.OneStepMethods

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symplectic Analysis of One-Step Variational and Galerkin Integrators

Formalization of the linear-conservative, implicit-step, and two-point discrete-mechanics portions
of Subsection 4.2 (`\subsection{Symplectic Nature}`, `main.tex`,
lines 414–440) of Harsh Sharma, Mayuresh Patil, and Craig Woolsey, *Hermite-based, One-step,
Variational and Galerkin Time Integrators for Mechanical Systems* (`arXiv:2201.07327v1`), under
standard Lean axioms. The companion nonlinear-potential non-symplecticity results of Subsection 4.2
are formalized in `Papers.arxiv_2201_07327.NonlinearSymplecticity`.

## Main declarations

* **Canonical symplectic structure & implicit step criterion** (lines 416–428, 439):
  `canonicalJ`, `stdSymplecticForm_eq_dotProduct_canonicalJ`,
  `transpose_mul_canonicalJ_mul_eq_det_smul`, `isSymplecticMatrix_iff_det_eq_one`,
  `transpose_mul_canonicalJ_mul_eq_iff`, `jacobianMatrix`, `jacobianMatrix_entries_eq_deriv`,
  `matrixToProdCLM_jacobianMatrix`, `jacobianMatrix_of_hasFDerivAt`,
  `symplectic_jacobianMatrix_iff`, `implicitStep_symplectic_iff`.
* **Two-point variational integrator baseline** (lines 416–417):
  `twoPointDiscreteFlow_symplectic`, `exists_twoPointDiscreteFlow_symplectic`.
* **Exact symplecticity on linear conservative systems & printed Jacobian discrepancies**
  (lines 428–439): `linearConservativeLagrangian`, `linearConservativeResidual`,
  `linearVariationalJacobian`, `linearVariationalFlow`, `linearGalerkinJacobian`,
  `linearGalerkinFlow`, `hasDerivAt_linearAction_v0`, `hasDerivAt_linearAction_v1`,
  `isScalarOneStepVariationalStep_linearConservative_iff`, `linearVariationalFlow_symplectic`,
  `isScalarOneStepGalerkinStep_linearConservative_iff`, `linearGalerkinFlow_symplectic`,
  `shoUnitVariationalJacobian`, `shoUnitVariationalFlow`, `shoUnitGalerkinJacobian`,
  `shoUnitGalerkinFlow`, `shoUnitVariationalFlow_iff_step`, `shoUnitVariationalFlow_symplectic`,
  `shoUnitGalerkinFlow_iff_step`, `shoUnitGalerkinFlow_symplectic`, `printedVariationalJacobian`,
  `printedVariationalJacobian_discrepancy`, `printedGalerkinJacobian`,
  `printedGalerkinJacobian_discrepancy`.

## Source correspondence

* `main.tex` (Subsection 4.2, lines 414–440):
  * Eqs. (35)–(36) & baseline discrete-mechanics contrast (lines 416–427): `canonicalJ`,
    `jacobianMatrix`, `symplectic_jacobianMatrix_iff`, `twoPointDiscreteFlow_symplectic`,
    `exists_twoPointDiscreteFlow_symplectic`.
  * Implicit step symplecticity characterization (lines 428, 439): `implicitStep_symplectic_iff`.
  * Harmonic oscillator & linear conservative symplecticity (lines 428–439):
    `shoUnitVariationalFlow_symplectic`, `shoUnitGalerkinFlow_symplectic`,
    `linearVariationalFlow_symplectic`, `linearGalerkinFlow_symplectic`.

## Formalization Notes

* In `arXiv:2201.07327v1`, Subsection 4.2, the unnumbered displays at lines 433 and 437 print
  corrupted rational matrices for $\frac{\partial \phi_{\Delta t, V}}{\partial \mathbf{y}_k}$ and
  $\frac{\partial \phi_{\Delta t, G}}{\partial \mathbf{y}_k}$ on the unit simple harmonic
  oscillator: line 433 has singular $\Delta t^{-1}$ denominator factors and determinant
  $\frac{68621}{68644} \ne 1$ at $\Delta t = 2$ (`printedVariationalJacobian_discrepancy`), while
  line 437 has nonsingular denominators and unit determinant for all $\Delta t$ yet differs in
  signs/numerators from `shoUnitGalerkinJacobian` at $\Delta t = 1$
  (`printedGalerkinJacobian_discrepancy`). Both actual unit harmonic oscillator Jacobians satisfy
  $J_{\phi}^\top J J_{\phi} = J$ identically.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

namespace Papers.arxiv_2201_07327

open NumericalAnalysis VariationalIntegrator

/-! ### 1. Canonical Symplectic Matrix, Phase-Space Jacobians, and Implicit Step Criterion -/

section CanonicalSymplectic

/-- Canonical planar symplectic matrix $J = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ on
phase space $\mathbf{y} = (p, q) \in \mathbb{R} \times \mathbb{R}$. -/
@[expose] def canonicalJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => -1 | ⟨1, _⟩, ⟨1, _⟩ => 0

theorem canonicalJ_def : canonicalJ = Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => -1 | ⟨1, _⟩, ⟨1, _⟩ => 0 := rfl

@[simp, grind =] theorem canonicalJ_zero_zero : canonicalJ 0 0 = 0 := rfl
@[simp, grind =] theorem canonicalJ_zero_one : canonicalJ 0 1 = 1 := rfl
@[simp, grind =] theorem canonicalJ_one_zero : canonicalJ 1 0 = -1 := rfl
@[simp, grind =] theorem canonicalJ_one_one : canonicalJ 1 1 = 0 := rfl

@[simp, grind =] theorem det_canonicalJ : canonicalJ.det = 1 := by
  rw [Matrix.det_fin_two]; norm_num

/-- Coordinate representation of `TauCeti.stdSymplecticForm` on $\mathbb{R} \times \mathbb{R}$ via
`canonicalJ`. -/
theorem stdSymplecticForm_eq_dotProduct_canonicalJ (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm u v =
      dotProduct (prodToFinTwo u) (canonicalJ.mulVec (prodToFinTwo v)) := by
  simp only [TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, prodToFinTwo_apply_zero, prodToFinTwo_apply_one,
    canonicalJ_zero_zero, canonicalJ_zero_one, canonicalJ_one_zero, canonicalJ_one_one]; ring

/-- Congruence of `canonicalJ` by any $2 \times 2$ real matrix `M` scales `canonicalJ` by `M.det`.
-/
theorem transpose_mul_canonicalJ_mul_eq_det_smul (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.transpose * canonicalJ * M = M.det • canonicalJ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- Planar symplectic matrix criterion: $M^\top J M = J$ iff $\det M = 1$. -/
theorem isSymplecticMatrix_iff_det_eq_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.transpose * canonicalJ * M = canonicalJ ↔ M.det = 1 := by
  rw [transpose_mul_canonicalJ_mul_eq_det_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) h

/-- Equivalence between $M^\top J M = J$, $\det M = 1$, and `SeparableSplitting.IsSymplecticLinear`
for `matrixToProdCLM M`. -/
theorem transpose_mul_canonicalJ_mul_eq_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.transpose * canonicalJ * M = canonicalJ ↔ M.det = 1) ∧
      (M.transpose * canonicalJ * M = canonicalJ ↔
        SeparableSplitting.IsSymplecticLinear (matrixToProdCLM M)) :=
  ⟨isSymplecticMatrix_iff_det_eq_one M,
    (isSymplecticMatrix_iff_det_eq_one M).trans (isSymplecticLinear_matrixToProdCLM_iff M).symm⟩

/-- Phase-space Jacobian matrix $\frac{\partial \phi}{\partial \mathbf{y}}$ of a step map
$\phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ in coordinates
$\mathbf{y} = (p, q)$. -/
@[expose] noncomputable def jacobianMatrix (ϕ : ℝ × ℝ → ℝ × ℝ) (y : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (fderiv ℝ ϕ y (1, 0)).1
    | ⟨0, _⟩, ⟨1, _⟩ => (fderiv ℝ ϕ y (0, 1)).1
    | ⟨1, _⟩, ⟨0, _⟩ => (fderiv ℝ ϕ y (1, 0)).2
    | ⟨1, _⟩, ⟨1, _⟩ => (fderiv ℝ ϕ y (0, 1)).2

theorem jacobianMatrix_def (ϕ : ℝ × ℝ → ℝ × ℝ) (y : ℝ × ℝ) :
    jacobianMatrix ϕ y = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (fderiv ℝ ϕ y (1, 0)).1
      | ⟨0, _⟩, ⟨1, _⟩ => (fderiv ℝ ϕ y (0, 1)).1
      | ⟨1, _⟩, ⟨0, _⟩ => (fderiv ℝ ϕ y (1, 0)).2
      | ⟨1, _⟩, ⟨1, _⟩ => (fderiv ℝ ϕ y (0, 1)).2 := rfl

/-- Coordinate partial-derivative formulas for `jacobianMatrix ϕ y`. -/
theorem jacobianMatrix_entries_eq_deriv {ϕ : ℝ × ℝ → ℝ × ℝ} {y : ℝ × ℝ}
    (hϕ : DifferentiableAt ℝ ϕ y) :
    jacobianMatrix ϕ y 0 0 = deriv (fun p ↦ (ϕ (p, y.2)).1) y.1 ∧
      jacobianMatrix ϕ y 0 1 = deriv (fun q ↦ (ϕ (y.1, q)).1) y.2 ∧
      jacobianMatrix ϕ y 1 0 = deriv (fun p ↦ (ϕ (p, y.2)).2) y.1 ∧
      jacobianMatrix ϕ y 1 1 = deriv (fun q ↦ (ϕ (y.1, q)).2) y.2 := by
  have hp : HasDerivAt (fun p ↦ ϕ (p, y.2)) (fderiv ℝ ϕ y (1, 0)) y.1 :=
    hϕ.hasFDerivAt.comp_hasDerivAt y.1 ((hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2))
  have hq : HasDerivAt (fun q ↦ ϕ (y.1, q)) (fderiv ℝ ϕ y (0, 1)) y.2 :=
    hϕ.hasFDerivAt.comp_hasDerivAt y.2 ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2))
  exact ⟨(((fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y.1 hp).deriv).symm,
    (((fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y.2 hq).deriv).symm,
    (((snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y.1 hp).deriv).symm,
    (((snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y.2 hq).deriv).symm⟩

/-- `matrixToProdCLM (jacobianMatrix ϕ y)` equals `fderiv ℝ ϕ y` for any map `ϕ`. -/
@[simp, grind =] theorem matrixToProdCLM_jacobianMatrix (ϕ : ℝ × ℝ → ℝ × ℝ) (y : ℝ × ℝ) :
    matrixToProdCLM (jacobianMatrix ϕ y) = fderiv ℝ ϕ y := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hz, map_add, map_smul, map_smul]
  ext <;> simp [jacobianMatrix_def, mul_comm]

private theorem matrixToProdCLM_injective {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : matrixToProdCLM M₁ = matrixToProdCLM M₂) : M₁ = M₂ := by
  have h10 := DFunLike.congr_fun h (1, 0)
  have h01 := DFunLike.congr_fun h (0, 1)
  ext i j; fin_cases i <;> fin_cases j
  · simpa using congrArg Prod.fst h10
  · simpa using congrArg Prod.fst h01
  · simpa using congrArg Prod.snd h10
  · simpa using congrArg Prod.snd h01

/-- If `HasFDerivAt ϕ (matrixToProdCLM M) y`, then `jacobianMatrix ϕ y = M`. -/
theorem jacobianMatrix_of_hasFDerivAt {ϕ : ℝ × ℝ → ℝ × ℝ} {y : ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hϕ : HasFDerivAt ϕ (matrixToProdCLM M) y) :
    jacobianMatrix ϕ y = M :=
  matrixToProdCLM_injective ((matrixToProdCLM_jacobianMatrix ϕ y).trans hϕ.fderiv)

/-- Equivalence between $J_\phi^\top J J_\phi = J$, `IsSymplecticFDerivAt ϕ y`, and unit Jacobian
determinant for a map `ϕ` differentiable at `y`. -/
theorem symplectic_jacobianMatrix_iff {ϕ : ℝ × ℝ → ℝ × ℝ} {y : ℝ × ℝ}
    (hϕ : DifferentiableAt ℝ ϕ y) :
    ((jacobianMatrix ϕ y).transpose * canonicalJ * jacobianMatrix ϕ y = canonicalJ ↔
        SeparableSplitting.IsSymplecticFDerivAt ϕ y) ∧
      ((jacobianMatrix ϕ y).transpose * canonicalJ * jacobianMatrix ϕ y = canonicalJ ↔
        (jacobianMatrix ϕ y).det = 1) := by
  have hdet := isSymplecticMatrix_iff_det_eq_one (jacobianMatrix ϕ y)
  refine ⟨?_, hdet⟩
  rw [(transpose_mul_canonicalJ_mul_eq_iff (jacobianMatrix ϕ y)).2,
    matrixToProdCLM_jacobianMatrix, SeparableSplitting.isSymplecticFDerivAt_iff]
  exact ⟨fun hs ↦ ⟨fderiv ℝ ϕ y, hϕ.hasFDerivAt, hs⟩,
    fun ⟨L, hL, hs⟩ ↦ hL.fderiv.symm ▸ hs⟩

private theorem det_neg_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) : (-M).det = M.det := by
  simp [Matrix.det_fin_two]

/-- **General Implicit Symplecticity Characterization**: if a planar residual
$F(\mathbf{y}_0, \mathbf{y}_1) = 0$ is strictly differentiable at $(\mathbf{y}_0, \mathbf{y}_1)$
with partial Jacobians $B = \partial_{\mathbf{y}_0} F$ and $A = \partial_{\mathbf{y}_1} F$ and
$\det A \ne 0$, then there exists a local step map $\phi$ with $\phi(\mathbf{y}_0) = \mathbf{y}_1$,
$F(\mathbf{y}, \phi(\mathbf{y})) = 0$ near $\mathbf{y}_0$, and $\mathrm{D}\phi(\mathbf{y}_0) =
-A^{-1} B$; every differentiable local solution branch $\psi$ shares the same Jacobian $-A^{-1} B$
of determinant $\det B / \det A$; and $\phi$ is canonically symplectic at $\mathbf{y}_0$ iff
$\det A = \det B$. -/
theorem implicitStep_symplectic_iff {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ} {y₀ y₁ : ℝ × ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : HasStrictFDerivAt F ((matrixToProdCLM B).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
      (matrixToProdCLM A).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) (y₀, y₁))
    (h0 : F (y₀, y₁) = 0) (hA : A.det ≠ 0) :
    (∀ ψ : ℝ × ℝ → ℝ × ℝ, ψ y₀ = y₁ → DifferentiableAt ℝ ψ y₀ →
        (∀ᶠ y in 𝓝 y₀, F (y, ψ y) = 0) → jacobianMatrix ψ y₀ = -A⁻¹ * B) ∧
      ∃ ϕ : ℝ × ℝ → ℝ × ℝ, ϕ y₀ = y₁ ∧ (∀ᶠ y in 𝓝 y₀, F (y, ϕ y) = 0) ∧
        HasFDerivAt ϕ (matrixToProdCLM (-A⁻¹ * B)) y₀ ∧
        jacobianMatrix ϕ y₀ = -A⁻¹ * B ∧
        (jacobianMatrix ϕ y₀).det = B.det / A.det ∧
        ((jacobianMatrix ϕ y₀).transpose * canonicalJ * jacobianMatrix ϕ y₀ = canonicalJ ↔
          A.det = B.det) ∧
        (SeparableSplitting.IsSymplecticFDerivAt ϕ y₀ ↔ A.det = B.det) := by
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hinv_l : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A huA
  have hinv_r : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A huA
  have hbranch : ∀ ψ : ℝ × ℝ → ℝ × ℝ, ψ y₀ = y₁ → DifferentiableAt ℝ ψ y₀ →
      (∀ᶠ y in 𝓝 y₀, F (y, ψ y) = 0) → jacobianMatrix ψ y₀ = -A⁻¹ * B := by
    intro ψ hψ0 hψd hψeq
    have hcomp : HasFDerivAt (fun y ↦ F (y, ψ y))
        (matrixToProdCLM B + (matrixToProdCLM A).comp (fderiv ℝ ψ y₀)) y₀ := by
      have hf0 : HasFDerivAt F _ (y₀, ψ y₀) := hψ0 ▸ hF.hasFDerivAt
      exact (hf0.comp y₀ ((hasFDerivAt_id y₀).prodMk hψd.hasFDerivAt)).congr_fderiv
        (by refine ContinuousLinearMap.ext fun z ↦ ?_; ext <;> simp)
    have hzero : HasFDerivAt (fun y ↦ F (y, ψ y)) 0 y₀ :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ × ℝ) y₀).congr_of_eventuallyEq (hψeq.mono fun _ h ↦ h)
    have hrel := hcomp.unique hzero
    rw [← matrixToProdCLM_jacobianMatrix, ← matrixToProdCLM_mul] at hrel
    have hadd : ∀ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ,
        matrixToProdCLM M₁ + matrixToProdCLM M₂ = matrixToProdCLM (M₁ + M₂) := fun M₁ M₂ ↦ by
      refine ContinuousLinearMap.ext fun z ↦ ?_; ext <;> simp [Matrix.add_apply] <;> ring
    rw [hadd] at hrel
    have hmat : B + A * jacobianMatrix ψ y₀ = 0 :=
      matrixToProdCLM_injective
        (hrel.trans (by refine ContinuousLinearMap.ext fun z ↦ ?_; ext <;> simp))
    calc jacobianMatrix ψ y₀
        = (A⁻¹ * A) * jacobianMatrix ψ y₀ := by rw [hinv_l, Matrix.one_mul]
      _ = A⁻¹ * (A * jacobianMatrix ψ y₀) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ * (-B) := by rw [eq_neg_of_add_eq_zero_right hmat]
      _ = -A⁻¹ * B := by simp
  let G : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p ↦ (p.1, F p)
  let L : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod ((matrixToProdCLM B).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
      (matrixToProdCLM A).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
  let Linv : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod ((matrixToProdCLM A⁻¹).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)) +
      (matrixToProdCLM (-A⁻¹ * B)).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)))
  have hAB1 : A * (-A⁻¹ * B) = -B := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hinv_r, Matrix.one_mul]
  have hleft : Function.LeftInverse Linv L := fun ⟨u, v⟩ ↦ by
    have hv : matrixToProdCLM A⁻¹ (matrixToProdCLM B u + matrixToProdCLM A v) +
        matrixToProdCLM (-A⁻¹ * B) u = v := by
      rw [map_add, ← ContinuousLinearMap.comp_apply, ← matrixToProdCLM_mul,
        ← ContinuousLinearMap.comp_apply, ← matrixToProdCLM_mul, hinv_l, matrixToProdCLM_one,
        id_apply, Matrix.neg_mul]
      ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    simpa [L, Linv] using hv
  have hright : Function.RightInverse Linv L := fun ⟨u, w⟩ ↦ by
    have hw : matrixToProdCLM B u + matrixToProdCLM A
        (matrixToProdCLM A⁻¹ w + matrixToProdCLM (-A⁻¹ * B) u) = w := by
      rw [map_add, ← ContinuousLinearMap.comp_apply, ← matrixToProdCLM_mul, hinv_r,
        matrixToProdCLM_one, id_apply, ← ContinuousLinearMap.comp_apply, ← matrixToProdCLM_mul,
        hAB1]
      ext <;> simp <;> ring
    simpa [L, Linv] using hw
  let Lequiv : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ContinuousLinearEquiv.equivOfInverse L Linv hleft hright
  have hG : HasStrictFDerivAt G (Lequiv : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)))
      (y₀, y₁) := hasStrictFDerivAt_fst.prodMk hF
  let invG := hG.localInverse G Lequiv (y₀, y₁)
  let ϕ : ℝ × ℝ → ℝ × ℝ := fun y ↦ (invG (y, 0)).2
  have hG0 : G (y₀, y₁) = (y₀, 0) := Prod.ext rfl h0
  have hϕ0 : ϕ y₀ = y₁ := by
    dsimp [ϕ, invG]
    rw [← hG0, hG.localInverse_apply_image]
  have hϕ_eq : ∀ᶠ y in 𝓝 y₀, F (y, ϕ y) = 0 := by
    have hev := (continuousAt_id.prodMk (continuousAt_const (y := (0 : ℝ × ℝ)))).eventually
      (hG0 ▸ hG.eventually_right_inverse)
    refine hev.mono fun y hy ↦ ?_
    have hy1 : (invG (y, 0)).1 = y := congrArg Prod.fst hy
    have hy2 : F (invG (y, 0)) = 0 := congrArg Prod.snd hy
    have hpair : invG (y, 0) = (y, ϕ y) := Prod.ext hy1 rfl
    rwa [hpair] at hy2
  have hϕ_fderiv : HasFDerivAt ϕ (matrixToProdCLM (-A⁻¹ * B)) y₀ := by
    have hinv_d : HasStrictFDerivAt invG (Lequiv.symm : _ →L[ℝ] _) (y₀, 0) :=
      hG0 ▸ hG.to_localInverse
    have hcomp := (snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasStrictFDerivAt.comp y₀
      (hinv_d.comp y₀ ((hasStrictFDerivAt_id y₀).prodMk (hasStrictFDerivAt_const (0 : ℝ × ℝ) y₀)))
    exact hcomp.hasFDerivAt.congr_fderiv
      (by refine ContinuousLinearMap.ext fun z ↦ ?_; ext <;> simp [Lequiv, Linv])
  have hjac : jacobianMatrix ϕ y₀ = -A⁻¹ * B := jacobianMatrix_of_hasFDerivAt hϕ_fderiv
  have hdet : (jacobianMatrix ϕ y₀).det = B.det / A.det := by
    rw [hjac, Matrix.neg_mul, det_neg_fin_two, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, div_eq_inv_mul]
  have hsym_iff : (jacobianMatrix ϕ y₀).det = 1 ↔ A.det = B.det := by
    rw [hdet, div_eq_one_iff_eq hA, eq_comm]
  obtain ⟨hsym1, hsym2⟩ := symplectic_jacobianMatrix_iff hϕ_fderiv.differentiableAt
  exact ⟨hbranch, ϕ, hϕ0, hϕ_eq, hϕ_fderiv, hjac, hdet, hsym2.trans hsym_iff,
    hsym1.symm.trans (hsym2.trans hsym_iff)⟩

end CanonicalSymplectic

/-! ### 2. Automatic Symplecticity of Two-Point Variational Flows -/

section TwoPointVIBaseline

/-- **Two-point discrete variational symplecticity**: for any $C^2$ two-point discrete Lagrangian
$L_{\mathrm{d}} : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, every differentiable phase-space
transition $\phi(p_0, q_0) = (p_1, q_1)$ satisfying the discrete Legendre equations
$p_0 = -\partial_1 L_{\mathrm{d}}(q_0, q_1)$ and $p_1 = \partial_2 L_{\mathrm{d}}(q_0, q_1)$ near
$\mathbf{y}$ automatically preserves `canonicalJ` ($J_\phi^\top J J_\phi = J$). -/
theorem twoPointDiscreteFlow_symplectic {Ld : ℝ → ℝ → ℝ}
    (hLd : ContDiff ℝ 2 (Function.uncurry Ld)) {ϕ : ℝ × ℝ → ℝ × ℝ} {y : ℝ × ℝ}
    (hϕ : DifferentiableAt ℝ ϕ y)
    (hmom : ∀ᶠ z in 𝓝 y, z.1 = scalarDiscreteMomentumMinus Ld z.2 (ϕ z).2 ∧
      (ϕ z).1 = scalarDiscreteMomentumPlus Ld z.2 (ϕ z).2) :
    (jacobianMatrix ϕ y).transpose * canonicalJ * jacobianMatrix ϕ y = canonicalJ ∧
      SeparableSplitting.IsSymplecticFDerivAt ϕ y := by
  let Lu : ℝ × ℝ → ℝ := Function.uncurry Ld
  have hLu_c1 : ContDiff ℝ 1 (fderiv ℝ Lu) :=
    (contDiff_succ_iff_fderiv.mp hLd).2.2
  have hp1 (x z : ℝ) : deriv (fun s ↦ Ld s z) x = fderiv ℝ Lu (x, z) (1, 0) := by
    have hc1 : HasDerivAt (fun s ↦ (s, z)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x z)
    exact (((hLd.of_le (by norm_num)).differentiable one_ne_zero (x, z)).hasFDerivAt.comp_hasDerivAt
      x hc1).deriv
  have hp2 (x z : ℝ) : deriv (fun s ↦ Ld x s) z = fderiv ℝ Lu (x, z) (0, 1) := by
    have hc2 : HasDerivAt (fun s ↦ (x, s)) (0, 1) z :=
      (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
    exact (((hLd.of_le (by norm_num)).differentiable one_ne_zero (x, z)).hasFDerivAt.comp_hasDerivAt
      z hc2).deriv
  let H := fderiv ℝ (fderiv ℝ Lu) (y.2, (ϕ y).2)
  have hsymm : H (0, 1) (1, 0) = H (1, 0) (0, 1) :=
    hLd.contDiffAt.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
  let γ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.2, (ϕ z).2)
  have hγ : HasFDerivAt γ ((snd ℝ ℝ ℝ).prod ((snd ℝ ℝ ℝ).comp (fderiv ℝ ϕ y))) y :=
    hasFDerivAt_snd.prodMk ((snd ℝ ℝ ℝ).hasFDerivAt.comp y hϕ.hasFDerivAt)
  have hd_fderiv : HasFDerivAt (fderiv ℝ Lu) H (γ y) :=
    (hLu_c1.differentiable one_ne_zero (γ y)).hasFDerivAt
  have hev1 : (fun z : ℝ × ℝ ↦ -fderiv ℝ Lu (γ z) (1, 0)) =ᶠ[𝓝 y] fun z ↦ z.1 :=
    hmom.mono fun z hz ↦ by dsimp only [γ]; rw [← hp1, ← scalarDiscreteMomentumMinus_def, hz.1]
  have hev2 : (fun z : ℝ × ℝ ↦ fderiv ℝ Lu (γ z) (0, 1)) =ᶠ[𝓝 y] fun z ↦ (ϕ z).1 :=
    hmom.mono fun z hz ↦ by dsimp only [γ]; rw [← hp2, ← scalarDiscreteMomentumPlus_def, hz.2]
  have hf1 : HasFDerivAt (fun z : ℝ × ℝ ↦ -fderiv ℝ Lu (γ z) (1, 0)) (fst ℝ ℝ ℝ) y :=
    hasFDerivAt_fst.congr_of_eventuallyEq hev1
  have hf2 : HasFDerivAt (fun z : ℝ × ℝ ↦ fderiv ℝ Lu (γ z) (0, 1))
      ((fst ℝ ℝ ℝ).comp (fderiv ℝ ϕ y)) y :=
    ((fst ℝ ℝ ℝ).hasFDerivAt.comp y hϕ.hasFDerivAt).congr_of_eventuallyEq hev2
  have hchain1 := (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (γ y)
    hd_fderiv).comp y hγ).neg.unique hf1
  have hchain2 := (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (γ y)
    hd_fderiv).comp y hγ).unique hf2
  have e10 := DFunLike.congr_fun hchain1 (1, 0)
  have e11 := DFunLike.congr_fun hchain1 (0, 1)
  have e20 := DFunLike.congr_fun hchain2 (1, 0)
  have e21 := DFunLike.congr_fun hchain2 (0, 1)
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, coe_snd',
    coe_fst', ContinuousLinearMap.apply_apply] at e10 e11 e20 e21
  have hsplit (a b : ℝ) : H (a, b) = a • H (1, 0) + b • H (0, 1) := by
    rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul]
  rw [hsplit] at e10 e11 e20 e21
  simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, one_mul, zero_add] at e10 e11 e20 e21
  have hdet1 : (jacobianMatrix ϕ y).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [jacobianMatrix_def, Matrix.of_apply]
    linear_combination -e20 * (fderiv ℝ ϕ y (0, 1)).2 + e21 * (fderiv ℝ ϕ y (1, 0)).2 + e10 +
      (fderiv ℝ ϕ y (1, 0)).2 * hsymm
  obtain ⟨hs1, hs2⟩ := symplectic_jacobianMatrix_iff hϕ
  have hJ := hs2.mpr hdet1
  exact ⟨hJ, hs1.mp hJ⟩

/-- **Existence and symplecticity of the local two-point variational integrator step**: when
$L_{\mathrm{d}}$ is $C^2$ and $\partial_2 \partial_1 L_{\mathrm{d}}(q_0, q_1) \ne 0$, the discrete
Legendre transform defines a differentiable local phase-space map $\phi(p_0, q_0) = (p_1, q_1)$
satisfying $J_\phi^\top J J_\phi = J$. -/
theorem exists_twoPointDiscreteFlow_symplectic {Ld : ℝ → ℝ → ℝ}
    (hLd : ContDiff ℝ 2 (Function.uncurry Ld)) {q₀ q₁ : ℝ}
    (hmix : deriv (fun z ↦ deriv (fun x ↦ Ld x z) q₀) q₁ ≠ 0) :
    let p₀ := scalarDiscreteMomentumMinus Ld q₀ q₁
    let p₁ := scalarDiscreteMomentumPlus Ld q₀ q₁
    ∃ ϕ : ℝ × ℝ → ℝ × ℝ, ϕ (p₀, q₀) = (p₁, q₁) ∧ DifferentiableAt ℝ ϕ (p₀, q₀) ∧
      (∀ᶠ y in 𝓝 (p₀, q₀), y.1 = scalarDiscreteMomentumMinus Ld y.2 (ϕ y).2 ∧
        (ϕ y).1 = scalarDiscreteMomentumPlus Ld y.2 (ϕ y).2) ∧
      (jacobianMatrix ϕ (p₀, q₀)).transpose * canonicalJ * jacobianMatrix ϕ (p₀, q₀) = canonicalJ ∧
      SeparableSplitting.IsSymplecticFDerivAt ϕ (p₀, q₀) := by
  intro p₀ p₁
  let Lu : ℝ × ℝ → ℝ := Function.uncurry Ld
  have hp1 (x z : ℝ) : deriv (fun s ↦ Ld s z) x = fderiv ℝ Lu (x, z) (1, 0) := by
    have hc1 : HasDerivAt (fun s ↦ (s, z)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x z)
    exact (((hLd.of_le (by norm_num)).differentiable one_ne_zero (x, z)).hasFDerivAt.comp_hasDerivAt
      x hc1).deriv
  have hLu_c1 : ContDiff ℝ 1 (fderiv ℝ Lu) := (contDiff_succ_iff_fderiv.mp hLd).2.2
  let mMinus : ℝ × ℝ → ℝ := fun r ↦ -fderiv ℝ Lu r (1, 0)
  have hm_c1 : ContDiff ℝ 1 mMinus :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.of_le le_top).comp hLu_c1).neg
  let H := fderiv ℝ (fderiv ℝ Lu) (q₀, q₁)
  have hm_strict : HasStrictFDerivAt mMinus
      ((-H (1, 0) (1, 0)) • fst ℝ ℝ ℝ + (-H (0, 1) (1, 0)) • snd ℝ ℝ ℝ) (q₀, q₁) := by
    have hd : HasFDerivAt mMinus
        ((-H (1, 0) (1, 0)) • fst ℝ ℝ ℝ + (-H (0, 1) (1, 0)) • snd ℝ ℝ ℝ) (q₀, q₁) := by
      refine ((((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (q₀, q₁)
        (hLu_c1.differentiable one_ne_zero (q₀, q₁)).hasFDerivAt)).neg).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
      have hsplit : H (a, b) = a • H (1, 0) + b • H (0, 1) := by
        rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by ext <;> simp, map_add, map_smul,
          map_smul]
      change -(H (a, b) (1, 0)) = _
      rw [hsplit]; simp; ring
    exact hm_c1.contDiffAt.hasStrictFDerivAt hd one_ne_zero
  have hmix' : H (0, 1) (1, 0) ≠ 0 := by
    have hdz : HasDerivAt (fun z ↦ deriv (fun x ↦ Ld x z) q₀) (H (0, 1) (1, 0)) q₁ := by
      simp_rw [hp1 q₀]
      have hcz : HasDerivAt (fun z ↦ (q₀, z)) (0, 1) q₁ :=
        (hasDerivAt_const q₁ q₀).prodMk (hasDerivAt_id q₁)
      exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (q₀, q₁)
        (hLu_c1.differentiable one_ne_zero (q₀, q₁)).hasFDerivAt).comp_hasDerivAt q₁
        hcz).congr_deriv rfl
    rwa [hdz.deriv] at hmix
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦
    (p.1.1 - mMinus (p.1.2, p.2.2), p.2.1 - scalarDiscreteMomentumPlus Ld p.1.2 p.2.2)
  have hp2 (x z : ℝ) : scalarDiscreteMomentumPlus Ld x z = fderiv ℝ Lu (x, z) (0, 1) := by
    rw [scalarDiscreteMomentumPlus_def]
    have hc2 : HasDerivAt (fun s ↦ (x, s)) (0, 1) z :=
      (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
    exact (((hLd.of_le (by norm_num)).differentiable one_ne_zero (x, z)).hasFDerivAt.comp_hasDerivAt
      z hc2).deriv
  let mPlus : ℝ × ℝ → ℝ := fun r ↦ fderiv ℝ Lu r (0, 1)
  have hmp_c1 : ContDiff ℝ 1 mPlus :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.of_le le_top).comp hLu_c1
  have hmp_strict : HasStrictFDerivAt mPlus
      (H (1, 0) (0, 1) • fst ℝ ℝ ℝ + H (0, 1) (0, 1) • snd ℝ ℝ ℝ) (q₀, q₁) := by
    have hd : HasFDerivAt mPlus
        (H (1, 0) (0, 1) • fst ℝ ℝ ℝ + H (0, 1) (0, 1) • snd ℝ ℝ ℝ) (q₀, q₁) := by
      refine (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (q₀, q₁)
        (hLu_c1.differentiable one_ne_zero (q₀, q₁)).hasFDerivAt)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
      have hsplit : H (a, b) = a • H (1, 0) + b • H (0, 1) := by
        rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by ext <;> simp, map_add, map_smul,
          map_smul]
      change H (a, b) (0, 1) = _
      rw [hsplit]; simp; ring
    exact hmp_c1.contDiffAt.hasStrictFDerivAt hd one_ne_zero
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => H (0, 1) (1, 0)
    | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => -H (0, 1) (0, 1)
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => H (1, 0) (1, 0)
    | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => -H (1, 0) (0, 1)
  have hF_eq : F = fun p ↦ (p.1.1 - mMinus (p.1.2, p.2.2), p.2.1 - mPlus (p.1.2, p.2.2)) := by
    ext p <;> simp [F, mPlus, hp2]
  let pt₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((p₀, q₀), (p₁, q₁))
  have hproj : HasStrictFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.2, p.2.2))
      (((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
        ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) pt₀ :=
    (hasStrictFDerivAt_snd.comp pt₀ hasStrictFDerivAt_fst).prodMk
      (hasStrictFDerivAt_snd.comp pt₀ hasStrictFDerivAt_snd)
  have hF_strict : HasStrictFDerivAt F ((matrixToProdCLM B).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
      (matrixToProdCLM A).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) pt₀ := by
    rw [hF_eq]
    refine (((hasStrictFDerivAt_fst.comp pt₀ hasStrictFDerivAt_fst).sub
      (hm_strict.comp pt₀ hproj)).prodMk
      ((hasStrictFDerivAt_fst.comp pt₀ hasStrictFDerivAt_snd).sub
        (hmp_strict.comp pt₀ hproj))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨⟨dp₀, dq₀⟩, ⟨dp₁, dq₁⟩⟩ ↦ ?_
    ext <;> simp [A, B] <;> ring
  have hF0 : F pt₀ = 0 := by
    ext
    · simp [F, pt₀, p₀, scalarDiscreteMomentumMinus_def, mMinus, hp1]
    · simp [F, pt₀, p₁]
  have hAdet : A.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [A, hmix']
  obtain ⟨_, ϕ, hϕ0, hϕeq, hϕd, _, _, _, _⟩ := implicitStep_symplectic_iff hF_strict hF0 hAdet
  have hmom : ∀ᶠ y in 𝓝 (p₀, q₀), y.1 = scalarDiscreteMomentumMinus Ld y.2 (ϕ y).2 ∧
      (ϕ y).1 = scalarDiscreteMomentumPlus Ld y.2 (ϕ y).2 :=
    hϕeq.mono fun y hy ↦ ⟨sub_eq_zero.mp (by
        simpa [F, mMinus, scalarDiscreteMomentumMinus_def, hp1] using congrArg Prod.fst hy),
      sub_eq_zero.mp (congrArg Prod.snd hy)⟩
  obtain ⟨hJ, hS⟩ := twoPointDiscreteFlow_symplectic hLd hϕd.differentiableAt hmom
  exact ⟨ϕ, hϕ0, hϕd.differentiableAt, hmom, hJ, hS⟩

end TwoPointVIBaseline

/-! ### 3. Exact Symplecticity on Linear Conservative Systems & Printed Jacobian Discrepancies -/

section LinearConservativeSymplecticity

/-- General 1-DOF linear conservative Lagrangian $L(q, v) = \frac{1}{2} m v^2 - \frac{1}{2} k q^2$.
-/
@[expose] noncomputable def linearConservativeLagrangian (m k : ℝ) (qv : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * qv.2 ^ 2 - (1 / 2 : ℝ) * k * qv.1 ^ 2

theorem linearConservativeLagrangian_def (m k : ℝ) (qv : ℝ × ℝ) :
    linearConservativeLagrangian m k qv =
      (1 / 2 : ℝ) * m * qv.2 ^ 2 - (1 / 2 : ℝ) * k * qv.1 ^ 2 := rfl

/-- General 1-DOF linear conservative Euler–Lagrange residual $m \ddot{q} + k q$. -/
@[expose] def linearConservativeResidual (m k : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun q _ q'' ↦ m * q'' + k * q

theorem linearConservativeResidual_def (m k q q' q'' : ℝ) :
    linearConservativeResidual m k q q' q'' = m * q'' + k * q := rfl

/-- Phase-space step matrix of the one-step variational method on $L(q, v) = \frac{1}{2} m v^2 -
\frac{1}{2} k q^2$ in canonical coordinates $(p, q) = (m v, q)$, with $\mu = k \Delta t^2 / m$. -/
@[expose] noncomputable def linearVariationalJacobian (m k dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let μ := k * dt ^ 2 / m
  let DV := 2 * μ ^ 2 + 18 * μ + 420
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (7 * μ ^ 2 - 192 * μ + 420) / DV
    | ⟨0, _⟩, ⟨1, _⟩ => 15 * k * dt * (3 * μ - 28) / DV
    | ⟨1, _⟩, ⟨0, _⟩ => (dt / m) * (μ ^ 2 - 52 * μ + 420) / DV
    | ⟨1, _⟩, ⟨1, _⟩ => (7 * μ ^ 2 - 192 * μ + 420) / DV

/-- Phase-space step map of the one-step variational method on $L(q, v) = \frac{1}{2} m v^2 -
\frac{1}{2} k q^2$. -/
@[expose] noncomputable def linearVariationalFlow (m k dt : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  matrixToProdCLM (linearVariationalJacobian m k dt) y

/-- Phase-space step matrix of the one-step Petrov–Galerkin method on $m \ddot{q} + k q = 0$ in
canonical coordinates $(p, q) = (m v, q)$, with $\mu = k \Delta t^2 / m$. -/
@[expose] noncomputable def linearGalerkinJacobian (m k dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let μ := k * dt ^ 2 / m
  let DG := μ ^ 2 + 16 * μ + 240
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (3 * μ ^ 2 - 104 * μ + 240) / DG
    | ⟨0, _⟩, ⟨1, _⟩ => 24 * k * dt * (μ - 10) / DG
    | ⟨1, _⟩, ⟨0, _⟩ => dt * (μ ^ 2 - 72 * μ + 720) / (3 * m * DG)
    | ⟨1, _⟩, ⟨1, _⟩ => (3 * μ ^ 2 - 104 * μ + 240) / DG

/-- Phase-space step map of the one-step Petrov–Galerkin method on $m \ddot{q} + k q = 0$. -/
@[expose] noncomputable def linearGalerkinFlow (m k dt : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  matrixToProdCLM (linearGalerkinJacobian m k dt) y

private theorem solve_two_by_two {a₁₁ a₁₂ a₂₁ a₂₂ r₁ r₂ x₁ x₂ : ℝ}
    (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) :
    (a₁₁ * x₁ + a₁₂ * x₂ = r₁ ∧ a₂₁ * x₁ + a₂₂ * x₂ = r₂) ↔
      (x₁ = (a₂₂ * r₁ - a₁₂ * r₂) / (a₁₁ * a₂₂ - a₁₂ * a₂₁) ∧
        x₂ = (a₁₁ * r₂ - a₂₁ * r₁) / (a₁₁ * a₂₂ - a₁₂ * a₂₁)) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(eq_div_iff hdet).mpr (by linear_combination a₂₂ * h1 - a₁₂ * h2),
      (eq_div_iff hdet).mpr (by linear_combination a₁₁ * h2 - a₂₁ * h1)⟩,
    fun ⟨hx1, hx2⟩ ↦ by
      subst hx1 hx2
      exact ⟨by rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring,
        by rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring⟩⟩

private theorem oneStepDiscreteAction_linearConservative {dt : ℝ} (hdt : dt ≠ 0)
    (m k q₀ v₀ q₁ v₁ : ℝ) :
    oneStepDiscreteAction (linearConservativeLagrangian m k) dt q₀ v₀ q₁ v₁ =
      (1 / 2 : ℝ) * m * ((6 / (5 * dt)) * (q₀ - q₁) ^ 2 + (1 / 5 : ℝ) * (q₀ - q₁) * (v₀ + v₁) +
        (2 * dt / 15) * (v₀ ^ 2 + v₁ ^ 2) - (dt / 15) * (v₀ * v₁)) -
      (1 / 2 : ℝ) * k * ((13 * dt / 35) * (q₀ ^ 2 + q₁ ^ 2) + (9 * dt / 35) * q₀ * q₁ +
        (11 * dt ^ 2 / 105) * (q₀ * v₀ - q₁ * v₁) + (13 * dt ^ 2 / 210) * (q₁ * v₀ - q₀ * v₁) +
        (dt ^ 3 / 105) * (v₀ ^ 2 + v₁ ^ 2) - (dt ^ 3 / 70) * v₀ * v₁) := by
  let qd := panelCubicHermite dt q₀ v₀ q₁ v₁
  have hc := contDiff_panelCubicHermite (E := ℝ) dt q₀ v₀ q₁ v₁
  have hi1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * m * (deriv qd t) ^ 2) volume 0 dt :=
    (continuous_const.mul
      (((hc.of_le (by simp)).continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 dt
  have hi2 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * k * (qd t) ^ 2) volume 0 dt :=
    (continuous_const.mul (hc.continuous.pow 2)).intervalIntegrable 0 dt
  have hkin := integral_inner_deriv_panelCubicHermite_self hdt q₀ v₀ q₁ v₁
  simp only [RCLike.inner_apply, conj_trivial] at hkin
  rw [oneStepDiscreteAction_def]
  change (∫ t in (0 : ℝ)..dt, ((1 / 2 : ℝ) * m * (deriv qd t) ^ 2 -
    (1 / 2 : ℝ) * k * (qd t) ^ 2)) = _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_panelCubicHermite_sq hdt]
  have hsq : (∫ t in (0 : ℝ)..dt, (deriv qd t) ^ 2) =
      ∫ t in (0 : ℝ)..dt, deriv qd t * deriv qd t := by simp_rw [sq]
  rw [hsq, hkin]; ring

/-- Closed-form left-velocity derivative $\partial_{v_0} L_{\mathrm{d}}$ of `oneStepDiscreteAction`
for `linearConservativeLagrangian m k` (`dt ≠ 0`). -/
theorem hasDerivAt_linearAction_v0 {dt : ℝ} (hdt : dt ≠ 0) (m k q₀ v₀ q₁ v₁ : ℝ) :
    HasDerivAt (fun w₀ ↦ oneStepDiscreteAction (linearConservativeLagrangian m k) dt q₀ w₀ q₁ v₁)
      (m * ((1 / 10 : ℝ) * (q₀ - q₁) + (2 * dt / 15) * v₀ - (dt / 30) * v₁) -
        k * dt ^ 2 * ((11 / 210 : ℝ) * q₀ + (13 / 420 : ℝ) * q₁ + (dt / 105) * v₀ -
          (dt / 140) * v₁)) v₀ := by
  let a₁ := m * (2 * dt / 15) - k * dt ^ 3 / 105
  let b₁ := m * ((1 / 10 : ℝ) * (q₀ - q₁) - (dt / 30) * v₁) -
    k * dt ^ 2 * ((11 / 210 : ℝ) * q₀ + (13 / 420 : ℝ) * q₁ - (dt / 140) * v₁)
  let c₁ := (1 / 2 : ℝ) * m * ((6 / (5 * dt)) * (q₀ - q₁) ^ 2 + (1 / 5 : ℝ) * (q₀ - q₁) * v₁ +
      (2 * dt / 15) * v₁ ^ 2) -
    (1 / 2 : ℝ) * k * ((13 * dt / 35) * (q₀ ^ 2 + q₁ ^ 2) + (9 * dt / 35) * q₀ * q₁ -
      (11 * dt ^ 2 / 105) * q₁ * v₁ - (13 * dt ^ 2 / 210) * q₀ * v₁ + (dt ^ 3 / 105) * v₁ ^ 2)
  refine ((((((hasDerivAt_pow 2 v₀).const_mul ((1 / 2 : ℝ) * a₁)).add
    ((hasDerivAt_id v₀).const_mul b₁)).add (hasDerivAt_const v₀ c₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun w₀ ↦ ?_))).congr_deriv (by dsimp [a₁, b₁]; ring)
  rw [oneStepDiscreteAction_linearConservative hdt]; dsimp [a₁, b₁, c₁]; ring

/-- Closed-form right-velocity derivative $\partial_{v_1} L_{\mathrm{d}}$ of `oneStepDiscreteAction`
for `linearConservativeLagrangian m k` (`dt ≠ 0`). -/
theorem hasDerivAt_linearAction_v1 {dt : ℝ} (hdt : dt ≠ 0) (m k q₀ v₀ q₁ v₁ : ℝ) :
    HasDerivAt (fun w₁ ↦ oneStepDiscreteAction (linearConservativeLagrangian m k) dt q₀ v₀ q₁ w₁)
      (m * ((1 / 10 : ℝ) * (q₀ - q₁) - (dt / 30) * v₀ + (2 * dt / 15) * v₁) -
        k * dt ^ 2 * (-(13 / 420 : ℝ) * q₀ - (11 / 210 : ℝ) * q₁ - (dt / 140) * v₀ +
          (dt / 105) * v₁)) v₁ := by
  let a₂ := m * (2 * dt / 15) - k * dt ^ 3 / 105
  let b₂ := m * ((1 / 10 : ℝ) * (q₀ - q₁) - (dt / 30) * v₀) -
    k * dt ^ 2 * (-(13 / 420 : ℝ) * q₀ - (11 / 210 : ℝ) * q₁ - (dt / 140) * v₀)
  let c₂ := (1 / 2 : ℝ) * m * ((6 / (5 * dt)) * (q₀ - q₁) ^ 2 + (1 / 5 : ℝ) * (q₀ - q₁) * v₀ +
      (2 * dt / 15) * v₀ ^ 2) -
    (1 / 2 : ℝ) * k * ((13 * dt / 35) * (q₀ ^ 2 + q₁ ^ 2) + (9 * dt / 35) * q₀ * q₁ +
      (11 * dt ^ 2 / 105) * q₀ * v₀ + (13 * dt ^ 2 / 210) * q₁ * v₀ + (dt ^ 3 / 105) * v₀ ^ 2)
  refine ((((((hasDerivAt_pow 2 v₁).const_mul ((1 / 2 : ℝ) * a₂)).add
    ((hasDerivAt_id v₁).const_mul b₂)).add (hasDerivAt_const v₁ c₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun w₁ ↦ ?_))).congr_deriv (by dsimp [a₂, b₂]; ring)
  rw [oneStepDiscreteAction_linearConservative hdt]; dsimp [a₂, b₂, c₂]; ring

/-- Exact equivalence between `IsScalarOneStepVariationalStep` and the explicit phase-space step
`linearVariationalFlow` for any 1-DOF linear conservative system (`0 < m`, `0 < dt`, `k : ℝ`). -/
theorem isScalarOneStepVariationalStep_linearConservative_iff {m dt : ℝ} (hm : 0 < m)
    (hdt : 0 < dt) (k : ℝ) (y₀ y₁ : ℝ × ℝ) :
    IsScalarOneStepVariationalStep (linearConservativeLagrangian m k) 0 dt
      y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m) ↔ y₁ = linearVariationalFlow m k dt y₀ := by
  have hm0 : m ≠ 0 := hm.ne'
  have hdt0 : dt ≠ 0 := hdt.ne'
  let μ := k * dt ^ 2 / m
  have hDV_pos : 0 < 2 * μ ^ 2 + 18 * μ + 420 := by nlinarith [sq_nonneg (μ + 9 / 2)]
  have hdet_ne : ((14 - 3 * μ) * dt) * (m * (22 * μ - 42)) -
      (m * (42 + 13 * μ)) * ((56 - 4 * μ) * dt) ≠ 0 := by
    have heq : ((14 - 3 * μ) * dt) * (m * (22 * μ - 42)) -
        (m * (42 + 13 * μ)) * ((56 - 4 * μ) * dt) = -7 * m * dt * (2 * μ ^ 2 + 18 * μ + 420) := by
      ring
    rw [heq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm0) hdt0) hDV_pos.ne'
  rw [isScalarOneStepVariationalStep_zero_force,
    (hasDerivAt_linearAction_v0 hdt0 m k y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)).deriv,
    (hasDerivAt_linearAction_v1 hdt0 m k y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)).deriv]
  have hlin : (m * ((1 / 10 : ℝ) * (y₀.2 - y₁.2) + (2 * dt / 15) * (y₀.1 / m) -
        (dt / 30) * (y₁.1 / m)) - k * dt ^ 2 * ((11 / 210 : ℝ) * y₀.2 + (13 / 420 : ℝ) * y₁.2 +
        (dt / 105) * (y₀.1 / m) - (dt / 140) * (y₁.1 / m)) = 0 ∧
      m * ((1 / 10 : ℝ) * (y₀.2 - y₁.2) - (dt / 30) * (y₀.1 / m) +
        (2 * dt / 15) * (y₁.1 / m)) - k * dt ^ 2 * (-(13 / 420 : ℝ) * y₀.2 -
        (11 / 210 : ℝ) * y₁.2 - (dt / 140) * (y₀.1 / m) + (dt / 105) * (y₁.1 / m)) = 0) ↔
      (((14 - 3 * μ) * dt) * y₁.1 + (m * (42 + 13 * μ)) * y₁.2 =
        (56 - 4 * μ) * dt * y₀.1 + m * (42 - 22 * μ) * y₀.2 ∧
      ((56 - 4 * μ) * dt) * y₁.1 + (m * (22 * μ - 42)) * y₁.2 =
        (14 - 3 * μ) * dt * y₀.1 - m * (42 + 13 * μ) * y₀.2) := by
    dsimp only [μ]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · field_simp [hm0] at h1 ⊢; linarith
    · field_simp [hm0] at h2 ⊢; linarith
    · field_simp [hm0] at h1 ⊢; linarith
    · field_simp [hm0] at h2 ⊢; linarith
  rw [hlin, solve_two_by_two hdet_ne, Prod.ext_iff]
  simp only [linearVariationalFlow, linearVariationalJacobian, matrixToProdCLM_apply_fst,
    matrixToProdCLM_apply_snd, Matrix.of_apply]
  let DV := 2 * (k * dt ^ 2 / m) ^ 2 + 18 * (k * dt ^ 2 / m) + 420
  have hDV_ne : DV ≠ 0 := hDV_pos.ne'
  refine and_congr (eq_iff_eq_cancel_left.mpr ?_) (eq_iff_eq_cancel_left.mpr ?_)
  · rw [div_mul_eq_mul_div _ DV, div_mul_eq_mul_div _ DV, ← add_div, div_eq_div_iff hdet_ne hDV_ne]
    dsimp only [μ, DV]; field_simp [hm0]; ring
  · rw [div_mul_eq_mul_div _ DV, div_mul_eq_mul_div _ DV, ← add_div, div_eq_div_iff hdet_ne hDV_ne]
    dsimp only [μ, DV]; field_simp [hm0]; ring

/-- Exact canonical symplecticity ($J_\phi^\top J J_\phi = J$) of the one-step variational method
on any 1-DOF linear conservative system (`m ≠ 0`, `k, dt : ℝ`). -/
theorem linearVariationalFlow_symplectic {m : ℝ} (hm : m ≠ 0) (k dt : ℝ) (y : ℝ × ℝ) :
    jacobianMatrix (linearVariationalFlow m k dt) y = linearVariationalJacobian m k dt ∧
      (linearVariationalJacobian m k dt).det = 1 ∧
      (linearVariationalJacobian m k dt).transpose * canonicalJ *
        linearVariationalJacobian m k dt = canonicalJ ∧
      SeparableSplitting.IsSymplecticFDerivAt (linearVariationalFlow m k dt) y := by
  have hf : HasFDerivAt (linearVariationalFlow m k dt)
      (matrixToProdCLM (linearVariationalJacobian m k dt)) y :=
    (matrixToProdCLM (linearVariationalJacobian m k dt)).hasFDerivAt
  have hjac := jacobianMatrix_of_hasFDerivAt hf
  let μ := k * dt ^ 2 / m
  let DV := 2 * μ ^ 2 + 18 * μ + 420
  have hDV_pos : 0 < DV := by dsimp [DV]; nlinarith [sq_nonneg (μ + 9 / 2)]
  have hDV : DV ≠ 0 := hDV_pos.ne'
  have hdet : (linearVariationalJacobian m k dt).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [linearVariationalJacobian, Matrix.of_apply]
    change _ / DV * (_ / DV) - _ / DV * (_ / DV) = 1
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_one_iff_eq (mul_ne_zero hDV hDV)]
    dsimp only [μ, DV]; field_simp [hm]; ring
  have hJ := (isSymplecticMatrix_iff_det_eq_one _).mpr hdet
  obtain ⟨hs1, _⟩ := symplectic_jacobianMatrix_iff hf.differentiableAt
  exact ⟨hjac, hdet, hJ, hs1.mp (hjac ▸ hJ)⟩

/-- Exact equivalence between `IsScalarOneStepGalerkinStep` and the explicit phase-space step
`linearGalerkinFlow` for any 1-DOF linear conservative system (`0 < m`, `0 < dt`, `k : ℝ`). -/
theorem isScalarOneStepGalerkinStep_linearConservative_iff {m dt : ℝ} (hm : 0 < m)
    (hdt : 0 < dt) (k : ℝ) (y₀ y₁ : ℝ × ℝ) :
    IsScalarOneStepGalerkinStep (linearConservativeResidual m k) dt
      y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m) ↔ y₁ = linearGalerkinFlow m k dt y₀ := by
  have hm0 : m ≠ 0 := hm.ne'
  have hdt0 : dt ≠ 0 := hdt.ne'
  let qd := panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  have hc := contDiff_panelCubicHermite (E := ℝ) dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  have hqd''_cont : Continuous (iteratedDeriv 2 qd) := by
    have h2 : iteratedDeriv 2 qd = deriv (deriv qd) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]; exact ((contDiff_succ_iff_deriv (n := 1)).1 (hc.of_le (by simp))).2.2.continuous_deriv
      le_rfl
  have hp1_cont : Continuous (fun t : ℝ ↦ (2 * t - dt) / dt) := by fun_prop
  have hi0_a : IntervalIntegrable (fun t ↦ m * iteratedDeriv 2 qd t) volume 0 dt :=
    (continuous_const.mul hqd''_cont).intervalIntegrable 0 dt
  have hi0_b : IntervalIntegrable (fun t ↦ k * qd t) volume 0 dt :=
    (continuous_const.mul hc.continuous).intervalIntegrable 0 dt
  have hi1_a' : IntervalIntegrable (fun t ↦ m * (((2 * t - dt) / dt) * iteratedDeriv 2 qd t))
      volume 0 dt := (continuous_const.mul (hp1_cont.mul hqd''_cont)).intervalIntegrable 0 dt
  have hi1_b' : IntervalIntegrable (fun t ↦ k * (((2 * t - dt) / dt) * qd t)) volume 0 dt :=
    (continuous_const.mul (hp1_cont.mul hc.continuous)).intervalIntegrable 0 dt
  rw [isScalarOneStepGalerkinStep_iff]
  change ((∫ t in (0 : ℝ)..dt, (m * iteratedDeriv 2 qd t + k * qd t)) = 0 ∧
    (∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * (m * iteratedDeriv 2 qd t + k * qd t)) = 0) ↔ _
  have hmul_dist : (fun t ↦ ((2 * t - dt) / dt) * (m * iteratedDeriv 2 qd t + k * qd t)) =
      fun t ↦ m * (((2 * t - dt) / dt) * iteratedDeriv 2 qd t) +
        k * (((2 * t - dt) / dt) * qd t) := by ext t; ring
  rw [intervalIntegral.integral_add hi0_a hi0_b, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hmul_dist, intervalIntegral.integral_add hi1_a' hi1_b',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hI1 := integral_iteratedDeriv_two_panelCubicHermite hdt0 y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  have hI2 := integral_panelCubicHermite hdt0 y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  have hI3 := integral_p1_smul_iteratedDeriv_two_panelCubicHermite hdt0
    y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  have hI4 := integral_p1_smul_panelCubicHermite hdt0 y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  simp only [smul_eq_mul] at hI2 hI3 hI4
  rw [show qd = panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m) from rfl, hI1, hI2, hI3, hI4]
  let μ := k * dt ^ 2 / m
  have hDG_pos : 0 < μ ^ 2 + 16 * μ + 240 := by nlinarith [sq_nonneg (μ + 8)]
  have hdet_ne : (12 - μ) * (12 * m * (10 - μ)) - (6 * k * dt) * ((μ - 60) * dt) ≠ 0 := by
    have heq : (12 - μ) * (12 * m * (10 - μ)) - (6 * k * dt) * ((μ - 60) * dt) =
        6 * m * (μ ^ 2 + 16 * μ + 240) := by dsimp [μ]; field_simp [hm0]; ring
    rw [heq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hm0) hDG_pos.ne'
  have hlin : (m * (y₁.1 / m - y₀.1 / m) +
        k * (dt / 2 * (y₀.2 + y₁.2) + dt ^ 2 / 12 * (y₀.1 / m - y₁.1 / m)) = 0 ∧
      m * (2 / dt * (y₀.2 - y₁.2) + y₀.1 / m + y₁.1 / m) +
        k * (dt / 5 * (y₁.2 - y₀.2) - dt ^ 2 / 60 * (y₀.1 / m + y₁.1 / m)) = 0) ↔
      ((12 - μ) * y₁.1 + (6 * k * dt) * y₁.2 = (12 - μ) * y₀.1 - 6 * k * dt * y₀.2 ∧
        ((μ - 60) * dt) * y₁.1 + (12 * m * (10 - μ)) * y₁.2 =
          (60 - μ) * dt * y₀.1 + 12 * m * (10 - μ) * y₀.2) := by
    dsimp only [μ]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · field_simp [hm0] at h1 ⊢; linarith
    · field_simp [hm0, hdt0] at h2 ⊢; linarith
    · field_simp [hm0] at h1 ⊢; linarith
    · field_simp [hm0, hdt0] at h2 ⊢; linarith
  rw [hlin, solve_two_by_two hdet_ne, Prod.ext_iff]
  simp only [linearGalerkinFlow, linearGalerkinJacobian, matrixToProdCLM_apply_fst,
    matrixToProdCLM_apply_snd, Matrix.of_apply]
  let DG := (k * dt ^ 2 / m) ^ 2 + 16 * (k * dt ^ 2 / m) + 240
  have hDG_ne : DG ≠ 0 := hDG_pos.ne'
  have h3mDG_ne : 3 * m * DG ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hm0) hDG_ne
  refine and_congr (eq_iff_eq_cancel_left.mpr ?_) (eq_iff_eq_cancel_left.mpr ?_)
  · rw [div_mul_eq_mul_div _ DG, div_mul_eq_mul_div _ DG, ← add_div, div_eq_div_iff hdet_ne hDG_ne]
    dsimp only [μ, DG]; field_simp [hm0]; ring
  · rw [div_mul_eq_mul_div _ (3 * m * DG), div_mul_eq_mul_div _ DG,
      div_add_div _ _ h3mDG_ne hDG_ne, div_eq_div_iff hdet_ne (mul_ne_zero h3mDG_ne hDG_ne)]
    dsimp only [μ, DG]; field_simp [hm0]; ring

/-- Exact canonical symplecticity ($J_\phi^\top J J_\phi = J$) of the one-step Petrov–Galerkin
method on any 1-DOF linear conservative system (`m ≠ 0`, `k, dt : ℝ`). -/
theorem linearGalerkinFlow_symplectic {m : ℝ} (hm : m ≠ 0) (k dt : ℝ) (y : ℝ × ℝ) :
    jacobianMatrix (linearGalerkinFlow m k dt) y = linearGalerkinJacobian m k dt ∧
      (linearGalerkinJacobian m k dt).det = 1 ∧
      (linearGalerkinJacobian m k dt).transpose * canonicalJ *
        linearGalerkinJacobian m k dt = canonicalJ ∧
      SeparableSplitting.IsSymplecticFDerivAt (linearGalerkinFlow m k dt) y := by
  have hf : HasFDerivAt (linearGalerkinFlow m k dt)
      (matrixToProdCLM (linearGalerkinJacobian m k dt)) y :=
    (matrixToProdCLM (linearGalerkinJacobian m k dt)).hasFDerivAt
  have hjac := jacobianMatrix_of_hasFDerivAt hf
  let μ := k * dt ^ 2 / m
  let DG := μ ^ 2 + 16 * μ + 240
  have hDG_pos : 0 < DG := by dsimp [DG]; nlinarith [sq_nonneg (μ + 8)]
  have hDG : DG ≠ 0 := hDG_pos.ne'
  have h3mDG : 3 * m * DG ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hm) hDG
  have hdet : (linearGalerkinJacobian m k dt).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [linearGalerkinJacobian, Matrix.of_apply]
    change _ / DG * (_ / DG) - _ / DG * (_ / (3 * m * DG)) = 1
    rw [div_mul_div_comm, div_mul_div_comm,
      div_sub_div _ _ (mul_ne_zero hDG hDG) (mul_ne_zero hDG h3mDG),
      div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hDG hDG) (mul_ne_zero hDG h3mDG))]
    dsimp only [μ, DG]; field_simp [hm]; ring
  have hJ := (isSymplecticMatrix_iff_det_eq_one _).mpr hdet
  obtain ⟨hs1, _⟩ := symplectic_jacobianMatrix_iff hf.differentiableAt
  exact ⟨hjac, hdet, hJ, hs1.mp (hjac ▸ hJ)⟩

/-- Exact phase-space Jacobian of the one-step variational method on the unit harmonic oscillator
$L(q, \dot{q}) = \frac{1}{2}\dot{q}^2 - \frac{1}{2}q^2$ ($m = 1, \omega = 1$). -/
@[expose] noncomputable def shoUnitVariationalJacobian (dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let DV := 2 * dt ^ 4 + 18 * dt ^ 2 + 420
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (7 * dt ^ 4 - 192 * dt ^ 2 + 420) / DV
    | ⟨0, _⟩, ⟨1, _⟩ => 15 * dt * (3 * dt ^ 2 - 28) / DV
    | ⟨1, _⟩, ⟨0, _⟩ => dt * (dt ^ 4 - 52 * dt ^ 2 + 420) / DV
    | ⟨1, _⟩, ⟨1, _⟩ => (7 * dt ^ 4 - 192 * dt ^ 2 + 420) / DV

/-- Phase-space step map of the one-step variational method on $L(q, \dot{q}) =
\frac{1}{2}\dot{q}^2 - \frac{1}{2}q^2$. -/
@[expose] noncomputable def shoUnitVariationalFlow (dt : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  matrixToProdCLM (shoUnitVariationalJacobian dt) y

/-- Exact phase-space Jacobian of the one-step Petrov–Galerkin method on $\ddot{q} + q = 0$
($m = 1, \omega = 1$). -/
@[expose] noncomputable def shoUnitGalerkinJacobian (dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let DG := dt ^ 4 + 16 * dt ^ 2 + 240
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (3 * dt ^ 4 - 104 * dt ^ 2 + 240) / DG
    | ⟨0, _⟩, ⟨1, _⟩ => 24 * dt * (dt ^ 2 - 10) / DG
    | ⟨1, _⟩, ⟨0, _⟩ => dt * (dt ^ 4 - 72 * dt ^ 2 + 720) / (3 * DG)
    | ⟨1, _⟩, ⟨1, _⟩ => (3 * dt ^ 4 - 104 * dt ^ 2 + 240) / DG

/-- Phase-space step map of the one-step Petrov–Galerkin method on $\ddot{q} + q = 0$. -/
@[expose] noncomputable def shoUnitGalerkinFlow (dt : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  matrixToProdCLM (shoUnitGalerkinJacobian dt) y

private theorem shoUnitVariationalJacobian_eq_linear (dt : ℝ) :
    shoUnitVariationalJacobian dt = linearVariationalJacobian 1 1 dt := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shoUnitVariationalJacobian,
    linearVariationalJacobian] <;> ring_nf

private theorem shoUnitGalerkinJacobian_eq_linear (dt : ℝ) :
    shoUnitGalerkinJacobian dt = linearGalerkinJacobian 1 1 dt := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shoUnitGalerkinJacobian,
    linearGalerkinJacobian] <;> ring_nf

/-- For $\Delta t > 0$, `(p₁, q₁) = shoUnitVariationalFlow dt (p₀, q₀)` iff `(q₀, p₀, q₁, p₁)`
solves `IsScalarOneStepVariationalStep` for $L(q, \dot{q}) = \frac{1}{2}\dot{q}^2 - \frac{1}{2}q^2$.
-/
theorem shoUnitVariationalFlow_iff_step {dt : ℝ} (hdt : 0 < dt) (p₀ q₀ p₁ q₁ : ℝ) :
    (p₁, q₁) = shoUnitVariationalFlow dt (p₀, q₀) ↔
      IsScalarOneStepVariationalStep (fun qv ↦ (1 / 2 : ℝ) * qv.2 ^ 2 - (1 / 2 : ℝ) * qv.1 ^ 2)
        0 dt q₀ p₀ q₁ p₁ := by
  have hL : (fun qv : ℝ × ℝ ↦ (1 / 2 : ℝ) * qv.2 ^ 2 - (1 / 2 : ℝ) * qv.1 ^ 2) =
      linearConservativeLagrangian 1 1 := by ext ⟨q, v⟩; simp [linearConservativeLagrangian_def]
  rw [hL, shoUnitVariationalFlow, shoUnitVariationalJacobian_eq_linear]
  simpa [linearVariationalFlow] using
    (isScalarOneStepVariationalStep_linearConservative_iff zero_lt_one hdt 1 (p₀, q₀) (p₁, q₁)).symm

/-- Exact symplecticity of `shoUnitVariationalFlow dt`. -/
theorem shoUnitVariationalFlow_symplectic (dt : ℝ) (y : ℝ × ℝ) :
    jacobianMatrix (shoUnitVariationalFlow dt) y = shoUnitVariationalJacobian dt ∧
      (shoUnitVariationalJacobian dt).det = 1 ∧
      (shoUnitVariationalJacobian dt).transpose * canonicalJ *
        shoUnitVariationalJacobian dt = canonicalJ ∧
      SeparableSplitting.IsSymplecticFDerivAt (shoUnitVariationalFlow dt) y := by
  have hflow : shoUnitVariationalFlow dt = linearVariationalFlow 1 1 dt := by
    ext z <;> simp [shoUnitVariationalFlow, linearVariationalFlow,
      shoUnitVariationalJacobian_eq_linear]
  rw [hflow, shoUnitVariationalJacobian_eq_linear]
  exact linearVariationalFlow_symplectic one_ne_zero 1 dt y

/-- For $\Delta t > 0$, `(p₁, q₁) = shoUnitGalerkinFlow dt (p₀, q₀)` iff `(q₀, p₀, q₁, p₁)`
solves `IsScalarOneStepGalerkinStep` for $\ddot{q} + q = 0$. -/
theorem shoUnitGalerkinFlow_iff_step {dt : ℝ} (hdt : 0 < dt) (p₀ q₀ p₁ q₁ : ℝ) :
    (p₁, q₁) = shoUnitGalerkinFlow dt (p₀, q₀) ↔
      IsScalarOneStepGalerkinStep (fun q _ q'' ↦ q'' + q) dt q₀ p₀ q₁ p₁ := by
  have hR : (fun q (_ : ℝ) q'' ↦ q'' + q) = linearConservativeResidual 1 1 := by
    ext q q' q''; simp [linearConservativeResidual_def]
  rw [hR, shoUnitGalerkinFlow, shoUnitGalerkinJacobian_eq_linear]
  simpa [linearGalerkinFlow] using
    (isScalarOneStepGalerkinStep_linearConservative_iff zero_lt_one hdt 1 (p₀, q₀) (p₁, q₁)).symm

/-- Exact symplecticity of `shoUnitGalerkinFlow dt`. -/
theorem shoUnitGalerkinFlow_symplectic (dt : ℝ) (y : ℝ × ℝ) :
    jacobianMatrix (shoUnitGalerkinFlow dt) y = shoUnitGalerkinJacobian dt ∧
      (shoUnitGalerkinJacobian dt).det = 1 ∧
      (shoUnitGalerkinJacobian dt).transpose * canonicalJ *
        shoUnitGalerkinJacobian dt = canonicalJ ∧
      SeparableSplitting.IsSymplecticFDerivAt (shoUnitGalerkinFlow dt) y := by
  have hflow : shoUnitGalerkinFlow dt = linearGalerkinFlow 1 1 dt := by
    ext z <;> simp [shoUnitGalerkinFlow, linearGalerkinFlow, shoUnitGalerkinJacobian_eq_linear]
  rw [hflow, shoUnitGalerkinJacobian_eq_linear]
  exact linearGalerkinFlow_symplectic one_ne_zero 1 dt y

/-- Displayed rational matrix expression for the unit harmonic oscillator variational Jacobian with
singular $\Delta t^{-1}$ denominator factors. -/
@[expose] noncomputable def printedVariationalJacobian (dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := dt ^ 4 + 9 * dt ^ 2 + 210
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
        (44 * dt ^ 5 + 143 * dt ^ 4 - 700 * dt ^ 3 + 189 * dt ^ 2 + 1176 * dt - 882) /
          (7 * dt * D)
    | ⟨0, _⟩, ⟨1, _⟩ =>
        (8 * dt ^ 5 + 33 * dt ^ 4 - 224 * dt ^ 3 - 217 * dt ^ 2 + 1568 * dt + 294) / (7 * D)
    | ⟨1, _⟩, ⟨0, _⟩ =>
        -(66 * dt ^ 5 + 169 * dt ^ 4 - 434 * dt ^ 3 + 1092 * dt ^ 2 + 588 * dt + 1764) /
          (14 * dt * D)
    | ⟨1, _⟩, ⟨1, _⟩ =>
        -(12 * dt ^ 5 + 39 * dt ^ 4 - 224 * dt ^ 3 - 56 * dt ^ 2 + 784 * dt - 588) /
          (14 * dt * D)

/-- Discrepancy witness for `printedVariationalJacobian`: at $\Delta t = 2$,
`printedVariationalJacobian 2` has determinant $\frac{68621}{68644} \ne 1$, hence fails
$M^\top J M = J$, and at $\Delta t = 1$ it differs from `shoUnitVariationalJacobian 1`. -/
theorem printedVariationalJacobian_discrepancy :
    (printedVariationalJacobian 2).det = 68621 / 68644 ∧
      (printedVariationalJacobian 2).transpose * canonicalJ * printedVariationalJacobian 2 ≠
        canonicalJ ∧
      printedVariationalJacobian 1 ≠ shoUnitVariationalJacobian 1 := by
  have hdet : (printedVariationalJacobian 2).det = 68621 / 68644 := by
    rw [Matrix.det_fin_two]; norm_num [printedVariationalJacobian]
  refine ⟨hdet, fun hJ ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := (isSymplecticMatrix_iff_det_eq_one _).mp hJ
    rw [hdet] at h1; norm_num at h1
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    norm_num [printedVariationalJacobian, shoUnitVariationalJacobian] at h00

/-- Displayed rational matrix expression for the unit harmonic oscillator Petrov–Galerkin Jacobian.
-/
@[expose] noncomputable def printedGalerkinJacobian (dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let DG := dt ^ 4 + 16 * dt ^ 2 + 240
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 2 * (dt ^ 4 - 52 * dt ^ 2 + 120) / DG
    | ⟨0, _⟩, ⟨1, _⟩ => dt * (dt ^ 4 - 132 * dt ^ 2 + 1440) / (6 * DG)
    | ⟨1, _⟩, ⟨0, _⟩ => -(dt * (dt ^ 4 - 130 * dt ^ 2 + 1200)) / (5 * DG)
    | ⟨1, _⟩, ⟨1, _⟩ => -(dt ^ 6 - 240 * dt ^ 4 + 6240 * dt ^ 2 - 14400) / (60 * DG)

/-- Discrepancy witness for `printedGalerkinJacobian`: `printedGalerkinJacobian 1` differs from the
actual Jacobian `shoUnitGalerkinJacobian 1` (while `printedGalerkinJacobian dt` has unit
determinant for all `dt`). -/
theorem printedGalerkinJacobian_discrepancy :
    printedGalerkinJacobian 1 ≠ shoUnitGalerkinJacobian 1 ∧
      ∀ dt : ℝ, (printedGalerkinJacobian dt).det = 1 := by
  refine ⟨fun heq ↦ ?_, fun dt ↦ ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    norm_num [printedGalerkinJacobian, shoUnitGalerkinJacobian] at h00
  · have hDG_pos : 0 < dt ^ 4 + 16 * dt ^ 2 + 240 := by positivity
    have hDG : dt ^ 4 + 16 * dt ^ 2 + 240 ≠ 0 := hDG_pos.ne'
    rw [Matrix.det_fin_two]
    simp only [printedGalerkinJacobian, Matrix.of_apply]
    field_simp [hDG]; ring

end LinearConservativeSymplecticity

end Papers.arxiv_2201_07327
