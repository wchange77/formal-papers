module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chouchoulis, Jochen Schütz,
   "Jacobian-free implicit MDRK methods for stiff systems of ODEs", arXiv:2302.02882 (v1),
   https://arxiv.org/abs/2302.02882v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.NumericalAnalysis.LinearAlgebra.GohbergSemencul
public import PaperLib.NumericalAnalysis.TimeIntegration.ExtendedButcherTableau
public import Papers.arxiv_2302_02882.StiffJets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Direct-Method FSMDRK Block Jacobians and Two-Variable Taylor-2 Determinant Analysis

This module formalizes Section 3.1 and Example 1 of Section 3.2 (`sec_newton_stability.tex`) of
Chouchoulis and Schütz (`arXiv:2302.02882v1`):

1. **Pareschi–Russo problem and condition-number statistics**:
   `pareschiRussoFlux`, `pareschiRussoInit`, `pareschiRussoFlux_eq_stiffFlux`, `meanL1CondNumber`,
   and `empiricalOrderEps` with exact power-law reproduction.
2. **FSMDRK block-matrix Jacobian and Remark 4**:
   `stageJacobianBlock`, `fsmdrkBlockJacobian`, unconditional block `ℓ¹`-norm bounds, and
   explicit-first-stage reduction (`stageResidual`, `reducedStageResidual`).
3. **Two-variable stiff ODE, implicit Taylor `r = 2`, Jacobian, and determinant**:
   `twoVarStiffFlux`, `taylor2TwoVarSystem` with exact equivalence to
   `NumericalAnalysis.implicitTaylorTableau 2`, `taylor2TwoVarJacobian`, `twoVarDetFactor`
   ($Dg = \partial_u g \, \partial_{vv} g - \partial_v g \, \partial_{uv} g$), exact determinant
   expansion, uniform and `O(ε⁻²)` remainder bounds, and `2 × 2` adjugate/condition-number
   identities.

## Main declarations

* `pareschiRussoFlux`, `pareschiRussoInit`, `pareschiRussoFlux_eq_stiffFlux`, `meanL1CondNumber`,
  `empiricalOrderEps`, `empiricalOrderEps_of_power_law`.
* `stageJacobianBlock`, `fsmdrkBlockJacobian`, `maxColL1Norm_stageJacobianBlock_le`,
  `maxColL1Norm_fsmdrkBlockJacobian_le_sum`, `stageResidual`, `reducedStageResidual`,
  `isStageSolution_hasExplicitFirstStage_iff_reduced`.
* `twoVarStiffFlux`, `partialU`, `partialV`, `partialUU`, `partialUV`, `partialVU`, `partialVV`,
  `partialVU_eq_partialUV`, `taylor2TwoVarSystem`,
  `taylor2TwoVarSystem_eq_iff_isExactStageSolution`, `taylor2TwoVarJacobian`,
  `fderiv_taylor2TwoVarSystem_eq_jacobian`, `twoVarDetFactor`, `det_taylor2TwoVarJacobian_eq`,
  `detRemBound`, `abs_det_sub_leading_le`, `det_taylor2TwoVarJacobian_sub_leading_isBigO`,
  `maxColL1Norm_finTwo`, `maxColL1Norm_adjugate_finTwo_le`,
  `l1CondNumber_eq_mul_adjugate_div_abs_det`.

## Source correspondence

* `arXiv:2302.02882v1`, `sec_newton_stability.tex` (, , lines 1–446):
  Section 1 declarations.
* `arXiv:2302.02882v1`, `sec_newton_stability.tex` (, Remark 4,
  lines 448–470): Section 2 declarations.
* `arXiv:2302.02882v1`, `sec_newton_stability.tex` (,
  , ,
  , lines 1200–1282): Section 3 declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter Finset Matrix NumericalAnalysis Set
open scoped ContDiff Topology

/-! ### 1. Pareschi–Russo Problem and Condition-Number Statistics -/

section PareschiRussoAndStatistics

/-- The Pareschi–Russo stiff ODE flux `y₁' = -y₂`, `y₂' = y₁ + (sin(y₁) - y₂) / ε`. -/
noncomputable def pareschiRussoFlux (ε : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-y 1, y 0 + (Real.sin (y 0) - y 1) / ε]

theorem pareschiRussoFlux_def (ε : ℝ) (y : Fin 2 → ℝ) :
    pareschiRussoFlux ε y = ![-y 1, y 0 + (Real.sin (y 0) - y 1) / ε] := rfl

/-- Initial condition `y(0) = (π / 2, 1)` for the Pareschi–Russo problem. -/
noncomputable def pareschiRussoInit : Fin 2 → ℝ := ![Real.pi / 2, 1]

theorem pareschiRussoInit_def : pareschiRussoInit = ![Real.pi / 2, 1] := rfl

/-- `pareschiRussoFlux` decomposes as `stiffFlux` with slow part `(-y₂, y₁)` and fast part
`(0, sin(y₁) - y₂)`. -/
theorem pareschiRussoFlux_eq_stiffFlux {ε : ℝ} :
    pareschiRussoFlux ε =
      stiffFlux (fun y : Fin 2 → ℝ ↦ ![-y 1, y 0])
        (fun y : Fin 2 → ℝ ↦ ![0, Real.sin (y 0) - y 1]) ε := by
  ext y i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp [pareschiRussoFlux_def, stiffFlux_apply, div_eq_inv_mul]

/-- Arithmetic mean of the induced `ℓ¹` condition numbers over `N` Newton Jacobian iterates. -/
noncomputable def meanL1CondNumber {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (J : Fin N → Matrix n n ℝ) : ℝ :=
  (∑ i : Fin N, (J i).l1CondNumber) / (N : ℝ)

theorem meanL1CondNumber_def {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (J : Fin N → Matrix n n ℝ) :
    meanL1CondNumber J = (∑ i : Fin N, (J i).l1CondNumber) / (N : ℝ) := rfl

/-- The mean `ℓ¹` condition number is always nonnegative. -/
theorem meanL1CondNumber_nonneg {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (J : Fin N → Matrix n n ℝ) : 0 ≤ meanL1CondNumber J :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ Matrix.l1CondNumber_nonneg (J i)) (Nat.cast_nonneg N)

/-- If `N > 0`, `n` is nonempty, and every `J i` is invertible, `1 ≤ meanL1CondNumber J`. -/
theorem one_le_meanL1CondNumber {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {N : ℕ}
    (hN : 0 < N) {J : Fin N → Matrix n n ℝ} (hJ : ∀ i : Fin N, IsUnit (J i)) :
    1 ≤ meanL1CondNumber J := by
  rw [meanL1CondNumber_def, one_le_div (Nat.cast_pos.mpr hN)]
  calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin N, (J i).l1CondNumber :=
      Finset.sum_le_sum fun i _ ↦ Matrix.one_le_l1CondNumber (hJ i)

/-- Empirical order w.r.t. `ε`: `EO_ε = log(μ(ε) / μ(10 ε)) / log(10)`. -/
noncomputable def empiricalOrderEps (μ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  Real.log (μ ε / μ (10 * ε)) / Real.log 10

theorem empiricalOrderEps_def (μ : ℝ → ℝ) (ε : ℝ) :
    empiricalOrderEps μ ε = Real.log (μ ε / μ (10 * ε)) / Real.log 10 := rfl

/-- Exact power-law reproduction: if `μ(t) = C · t^(-r)` for `t > 0` (`C > 0`, `ε > 0`), then
`empiricalOrderEps μ ε = r`. -/
theorem empiricalOrderEps_of_power_law {μ : ℝ → ℝ} {C ε : ℝ} {r : ℤ}
    (hC : 0 < C) (hε : 0 < ε) (hμ : ∀ t : ℝ, 0 < t → μ t = C * t ^ (-r)) :
    empiricalOrderEps μ ε = (r : ℝ) := by
  have hratio : μ ε / μ (10 * ε) = (10 : ℝ) ^ r := by
    rw [hμ ε hε, hμ (10 * ε) (by positivity), mul_zpow, _root_.zpow_neg, _root_.zpow_neg]
    have hCne : C ≠ 0 := hC.ne'
    have hεne : ε ^ r ≠ 0 := zpow_ne_zero r hε.ne'
    have h10ne : (10 : ℝ) ^ r ≠ 0 := zpow_ne_zero r (by norm_num)
    field_simp [hCne, hεne, h10ne]
  rw [empiricalOrderEps_def, hratio, Real.log_zpow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

end PareschiRussoAndStatistics

/-! ### 2. FSMDRK Block-Matrix Newton Jacobian and Explicit-First-Stage Reduction -/

section FSMDRKBlockJacobian

/-- Stage-to-stage `M × M` Jacobian block `∂_{Y_ν} F_l(Y)` for a stage residual `F`. -/
noncomputable def stageJacobianBlock {s M : ℕ}
    (F : (Fin s → Fin M → ℝ) → (Fin s → Fin M → ℝ))
    (Y : Fin s → Fin M → ℝ) (l ν : Fin s) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ F Y (Pi.single ν (Pi.single j (1 : ℝ))) l i

theorem stageJacobianBlock_apply {s M : ℕ}
    (F : (Fin s → Fin M → ℝ) → (Fin s → Fin M → ℝ))
    (Y : Fin s → Fin M → ℝ) (l ν : Fin s) (i j : Fin M) :
    stageJacobianBlock F Y l ν i j = fderiv ℝ F Y (Pi.single ν (Pi.single j (1 : ℝ))) l i := rfl

/-- Assembled `(Fin s × Fin M) × (Fin s × Fin M)` direct FSMDRK Newton Jacobian `F'(Y)`. -/
noncomputable def fsmdrkBlockJacobian {s M : ℕ}
    (F : (Fin s → Fin M → ℝ) → (Fin s → Fin M → ℝ))
    (Y : Fin s → Fin M → ℝ) : Matrix (Fin s × Fin M) (Fin s × Fin M) ℝ :=
  Matrix.of fun li νj ↦ fderiv ℝ F Y (Pi.single νj.1 (Pi.single νj.2 (1 : ℝ))) li.1 li.2

/-- Block-entry identity `(F'(Y))_{(l,i), (ν,j)} = (∂_{Y_ν} F_l(Y))_{i,j}`. -/
@[simp, grind =]
theorem fsmdrkBlockJacobian_apply {s M : ℕ}
    (F : (Fin s → Fin M → ℝ) → (Fin s → Fin M → ℝ))
    (Y : Fin s → Fin M → ℝ) (l ν : Fin s) (i j : Fin M) :
    fsmdrkBlockJacobian F Y (l, i) (ν, j) = stageJacobianBlock F Y l ν i j := rfl

/-- Column `ℓ¹`-norm decomposition of `fsmdrkBlockJacobian` into stage blocks. -/
theorem colL1Norm_fsmdrkBlockJacobian {s M : ℕ}
    (F : (Fin s → Fin M → ℝ) → (Fin s → Fin M → ℝ))
    (Y : Fin s → Fin M → ℝ) (ν : Fin s) (j : Fin M) :
    Matrix.colL1Norm (fsmdrkBlockJacobian F Y) (ν, j) =
      ∑ l : Fin s, Matrix.colL1Norm (stageJacobianBlock F Y l ν) j := by
  simp only [Matrix.colL1Norm_def, Fintype.sum_prod_type, fsmdrkBlockJacobian_apply]

/-- Unconditional block `ℓ¹`-norm lower bound: every stage block's induced `ℓ¹` norm is bounded
above by the induced `ℓ¹` norm of the full FSMDRK Jacobian. -/
theorem maxColL1Norm_stageJacobianBlock_le {s M : ℕ}
    (F : (Fin s → Fin M → ℝ) → (Fin s → Fin M → ℝ))
    (Y : Fin s → Fin M → ℝ) (l ν : Fin s) :
    Matrix.maxColL1Norm (stageJacobianBlock F Y l ν) ≤
      Matrix.maxColL1Norm (fsmdrkBlockJacobian F Y) := by
  refine (Matrix.maxColL1Norm_le_iff _).mpr ⟨Matrix.maxColL1Norm_nonneg _, fun j ↦ ?_⟩
  calc Matrix.colL1Norm (stageJacobianBlock F Y l ν) j
      ≤ ∑ l' : Fin s, Matrix.colL1Norm (stageJacobianBlock F Y l' ν) j :=
        Finset.single_le_sum (f := fun l' ↦ Matrix.colL1Norm (stageJacobianBlock F Y l' ν) j)
          (fun l' _ ↦ Matrix.colL1Norm_nonneg _ j) (Finset.mem_univ l)
    _ = Matrix.colL1Norm (fsmdrkBlockJacobian F Y) (ν, j) :=
        (colL1Norm_fsmdrkBlockJacobian F Y ν j).symm
    _ ≤ Matrix.maxColL1Norm (fsmdrkBlockJacobian F Y) :=
        Matrix.colL1Norm_le_maxColL1Norm _ (ν, j)

/-- Unconditional block `ℓ¹`-norm upper bound: the induced `ℓ¹` norm of the full FSMDRK Jacobian
is bounded by the sum of all stage-block induced `ℓ¹` norms. -/
theorem maxColL1Norm_fsmdrkBlockJacobian_le_sum {s M : ℕ}
    (F : (Fin s → Fin M → ℝ) → (Fin s → Fin M → ℝ))
    (Y : Fin s → Fin M → ℝ) :
    Matrix.maxColL1Norm (fsmdrkBlockJacobian F Y) ≤
      ∑ l : Fin s, ∑ ν : Fin s, Matrix.maxColL1Norm (stageJacobianBlock F Y l ν) := by
  refine (Matrix.maxColL1Norm_le_iff _).mpr
    ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Matrix.maxColL1Norm_nonneg _,
      fun ⟨ν, j⟩ ↦ ?_⟩
  rw [colL1Norm_fsmdrkBlockJacobian]
  refine Finset.sum_le_sum fun l _ ↦ (Matrix.colL1Norm_le_maxColL1Norm _ j).trans ?_
  exact Finset.single_le_sum (f := fun ν' ↦ Matrix.maxColL1Norm (stageJacobianBlock F Y l ν'))
    (fun ν' _ ↦ Matrix.maxColL1Norm_nonneg _) (Finset.mem_univ ν)

/-- Direct FSMDRK stage residual `F(Y) = Y - T.stageMap D Δt y₀ Y`. -/
def stageResidual {r s M : ℕ} (T : ExtendedButcherTableau r s)
    (D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)) (Δt : ℝ) (y₀ : Fin M → ℝ)
    (Y : Fin s → Fin M → ℝ) : Fin s → Fin M → ℝ :=
  fun l ↦ Y l - T.stageMap D Δt y₀ Y l

@[simp, grind =]
theorem stageResidual_apply {r s M : ℕ} (T : ExtendedButcherTableau r s)
    (D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)) (Δt : ℝ) (y₀ : Fin M → ℝ)
    (Y : Fin s → Fin M → ℝ) (l : Fin s) :
    stageResidual T D Δt y₀ Y l = Y l - T.stageMap D Δt y₀ Y l := rfl

/-- Vanishing of `stageResidual` is equivalent to `T.IsStageSolution D Δt y₀ Y`. -/
theorem stageResidual_eq_zero_iff {r s M : ℕ} (T : ExtendedButcherTableau r s)
    (D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)) (Δt : ℝ) (y₀ : Fin M → ℝ)
    (Y : Fin s → Fin M → ℝ) :
    stageResidual T D Δt y₀ Y = 0 ↔ T.IsStageSolution D Δt y₀ Y := by
  rw [ExtendedButcherTableau.isStageSolution_iff, funext_iff, funext_iff]
  exact forall_congr' fun l ↦ by rw [Pi.zero_apply, stageResidual_apply, sub_eq_zero, eq_comm]

/-- When `T` has an explicit first stage (`s = s' + 1`), the first stage residual equals
`Y 0 - y₀`. -/
theorem stageResidual_hasExplicitFirstStage_zero {r s' M : ℕ}
    {T : ExtendedButcherTableau r (s' + 1)} (hT : T.HasExplicitFirstStage)
    (D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)) (Δt : ℝ) (y₀ : Fin M → ℝ)
    (Y : Fin (s' + 1) → Fin M → ℝ) :
    stageResidual T D Δt y₀ Y 0 = Y 0 - y₀ := by
  rw [stageResidual_apply, hT.stageMap_apply_of_val_zero D Δt y₀ Y rfl]

private lemma fderiv_stageResidual_zero_explicit {r s' M : ℕ}
    {T : ExtendedButcherTableau r (s' + 1)} (hT : T.HasExplicitFirstStage)
    {D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)} {Δt : ℝ} {y₀ : Fin M → ℝ}
    {Y : Fin (s' + 1) → Fin M → ℝ} (hF : DifferentiableAt ℝ (stageResidual T D Δt y₀) Y)
    (h : Fin (s' + 1) → Fin M → ℝ) :
    fderiv ℝ (stageResidual T D Δt y₀) Y h 0 = h 0 := by
  let p0 : (Fin (s' + 1) → Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin (s' + 1))
  have hcomp : p0 ∘ stageResidual T D Δt y₀ = fun Z ↦ p0 Z - y₀ := by
    ext Z i; change stageResidual T D Δt y₀ Z 0 i = Z 0 i - y₀ i
    rw [stageResidual_hasExplicitFirstStage_zero hT]; rfl
  have hd1 := p0.hasFDerivAt.comp Y hF.hasFDerivAt
  rw [hcomp] at hd1
  have hd2 : HasFDerivAt (fun Z : Fin (s' + 1) → Fin M → ℝ ↦ p0 Z - y₀) p0 Y := by
    simpa using p0.hasFDerivAt.sub (hasFDerivAt_const y₀ Y)
  exact congrArg (fun L : (Fin (s' + 1) → Fin M → ℝ) →L[ℝ] (Fin M → ℝ) ↦ L h) (hd1.unique hd2)

/-- When `T` has an explicit first stage, the `(0, 0)` Jacobian block is `1`. -/
theorem stageJacobianBlock_stageResidual_first_row_zero {r s' M : ℕ}
    {T : ExtendedButcherTableau r (s' + 1)} (hT : T.HasExplicitFirstStage)
    {D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)} {Δt : ℝ} {y₀ : Fin M → ℝ}
    {Y : Fin (s' + 1) → Fin M → ℝ} (hF : DifferentiableAt ℝ (stageResidual T D Δt y₀) Y) :
    stageJacobianBlock (stageResidual T D Δt y₀) Y 0 0 = 1 := by
  ext i j
  rw [stageJacobianBlock_apply, fderiv_stageResidual_zero_explicit hT hF]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, hij]

/-- When `T` has an explicit first stage, every off-diagonal block `(0, ν.succ)` in the first block
row vanishes. -/
theorem stageJacobianBlock_stageResidual_first_row_succ {r s' M : ℕ}
    {T : ExtendedButcherTableau r (s' + 1)} (hT : T.HasExplicitFirstStage)
    {D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)} {Δt : ℝ} {y₀ : Fin M → ℝ}
    {Y : Fin (s' + 1) → Fin M → ℝ} (hF : DifferentiableAt ℝ (stageResidual T D Δt y₀) Y)
    (ν : Fin s') :
    stageJacobianBlock (stageResidual T D Δt y₀) Y 0 ν.succ = 0 := by
  ext i j
  rw [stageJacobianBlock_apply, fderiv_stageResidual_zero_explicit hT hF]
  simp [Fin.succ_ne_zero]

/-- Reduced `s'`-stage residual obtained by fixing the explicit first stage `Y 0 = y₀`. -/
def reducedStageResidual {r s' M : ℕ} (T : ExtendedButcherTableau r (s' + 1))
    (D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)) (Δt : ℝ) (y₀ : Fin M → ℝ)
    (Z : Fin s' → Fin M → ℝ) : Fin s' → Fin M → ℝ :=
  fun l ↦ stageResidual T D Δt y₀ (Fin.cons y₀ Z) l.succ

/-- Explicit-first-stage reduction equivalence: when `T` has an explicit first stage, `Y` solves
the `s' + 1` stage equations iff `Y 0 = y₀` and `Fin.tail Y` solves `reducedStageResidual`. -/
theorem isStageSolution_hasExplicitFirstStage_iff_reduced {r s' M : ℕ}
    {T : ExtendedButcherTableau r (s' + 1)} (hT : T.HasExplicitFirstStage)
    (D : Fin r → (Fin M → ℝ) → (Fin M → ℝ)) (Δt : ℝ) (y₀ : Fin M → ℝ)
    (Y : Fin (s' + 1) → Fin M → ℝ) :
    T.IsStageSolution D Δt y₀ Y ↔
      Y 0 = y₀ ∧ reducedStageResidual T D Δt y₀ (Fin.tail Y) = 0 := by
  rw [← stageResidual_eq_zero_iff]
  constructor
  · intro h
    have h0 : Y 0 = y₀ := by
      have h_at_0 : stageResidual T D Δt y₀ Y 0 = 0 := by rw [h]; rfl
      rwa [stageResidual_hasExplicitFirstStage_zero hT, sub_eq_zero] at h_at_0
    have hcons : Fin.cons y₀ (Fin.tail Y) = Y := by rw [← h0, Fin.cons_self_tail]
    refine ⟨h0, funext fun l ↦ ?_⟩
    change stageResidual T D Δt y₀ (Fin.cons y₀ (Fin.tail Y)) l.succ = 0
    rw [hcons, h]; rfl
  · rintro ⟨h0, hred⟩
    have hcons : Fin.cons y₀ (Fin.tail Y) = Y := by rw [← h0, Fin.cons_self_tail]
    refine funext (Fin.cases ?_ fun k ↦ ?_)
    · rw [stageResidual_hasExplicitFirstStage_zero hT, h0, sub_self]; rfl
    · have hk : reducedStageResidual T D Δt y₀ (Fin.tail Y) k = 0 := by rw [hred]; rfl
      simpa only [reducedStageResidual, hcons, Pi.zero_apply] using hk

end FSMDRKBlockJacobian

/-! ### 3. Two-Variable Stiff System, Implicit Taylor `r = 2`, Jacobian, and Determinant -/

section TwoVarStiffTaylor2

/-- Simplified two-variable stiff ODE flux `y₁' = y₂`, `y₂' = α y₁ + g(y₁, y₂) / ε`. -/
noncomputable def twoVarStiffFlux (α : ℝ) (g : ℝ × ℝ → ℝ) (ε : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![y 1, α * y 0 + g (y 0, y 1) / ε]

theorem twoVarStiffFlux_def (α : ℝ) (g : ℝ × ℝ → ℝ) (ε : ℝ) (y : Fin 2 → ℝ) :
    twoVarStiffFlux α g ε y = ![y 1, α * y 0 + g (y 0, y 1) / ε] := rfl

/-- First partial derivative `∂_u g(u, v)` of `g : ℝ × ℝ → ℝ`. -/
noncomputable def partialU (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ g (x, p.2)) p.1

/-- First partial derivative `∂_v g(u, v)` of `g : ℝ × ℝ → ℝ`. -/
noncomputable def partialV (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ g (p.1, y)) p.2

/-- Second pure partial derivative `∂_{uu} g(u, v)`. -/
noncomputable def partialUU (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialU (partialU g) p

/-- Mixed partial derivative `∂_{uv} g(u, v) = ∂_u (∂_v g)(u, v)`. -/
noncomputable def partialUV (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialU (partialV g) p

/-- Mixed partial derivative `∂_{vu} g(u, v) = ∂_v (∂_u g)(u, v)`. -/
noncomputable def partialVU (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialV (partialU g) p

/-- Second pure partial derivative `∂_{vv} g(u, v)`. -/
noncomputable def partialVV (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialV (partialV g) p

private lemma partialU_eq_fderiv {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    partialU g p = fderiv ℝ g p (1, 0) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 := by
    simpa using ((ContinuousLinearMap.inl ℝ ℝ ℝ).hasDerivAt (x := p.1)).add_const (0, p.2)
  exact (hg.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

private lemma partialV_eq_fderiv {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    partialV g p = fderiv ℝ g p (0, 1) := by
  have h2 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 := by
    simpa using ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasDerivAt (x := p.2)).const_add (p.1, 0)
  exact (hg.hasFDerivAt.comp_hasDerivAt p.2 h2).deriv

private lemma hasFDerivAt_of_partials {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) (a b : ℝ) :
    fderiv ℝ g p (a, b) = partialU g p * a + partialV g p * b := by
  have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, ← partialU_eq_fderiv hg, ← partialV_eq_fderiv hg]
  simp [smul_eq_mul, mul_comm]

/-- If `g : ℝ × ℝ → ℝ` is `C^{n + 1}`, then `partialU g` is `C^n`. -/
theorem contDiff_partialU {g : ℝ × ℝ → ℝ} {n : ℕ∞ω} (hg : ContDiff ℝ (n + 1) g) :
    ContDiff ℝ n (partialU g) := by
  rw [show partialU g = fun p ↦ fderiv ℝ g p (1, 0) from funext fun p ↦
    partialU_eq_fderiv ((hg.of_le (le_add_left le_rfl)).differentiable one_ne_zero p)]
  exact (hg.fderiv_right le_rfl).clm_apply contDiff_const

/-- If `g : ℝ × ℝ → ℝ` is `C^{n + 1}`, then `partialV g` is `C^n`. -/
theorem contDiff_partialV {g : ℝ × ℝ → ℝ} {n : ℕ∞ω} (hg : ContDiff ℝ (n + 1) g) :
    ContDiff ℝ n (partialV g) := by
  rw [show partialV g = fun p ↦ fderiv ℝ g p (0, 1) from funext fun p ↦
    partialV_eq_fderiv ((hg.of_le (le_add_left le_rfl)).differentiable one_ne_zero p)]
  exact (hg.fderiv_right le_rfl).clm_apply contDiff_const

/-- Schwarz symmetry `∂_{vu} g = ∂_{uv} g` for `C²` functions `g : ℝ × ℝ → ℝ`. -/
theorem partialVU_eq_partialUV {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (p : ℝ × ℝ) :
    partialVU g p = partialUV g p := by
  have hdiff : ∀ q : ℝ × ℝ, DifferentiableAt ℝ g q := fun q ↦ hg.differentiable two_ne_zero q
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero p
  have hdu : HasFDerivAt (partialU g) ((fderiv ℝ (fderiv ℝ g) p).flip ((1 : ℝ), (0 : ℝ))) p := by
    rw [show partialU g = fun q ↦ fderiv ℝ g q (1, 0) from
      funext fun q ↦ partialU_eq_fderiv (hdiff q)]
    simpa using hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)
  have hdv : HasFDerivAt (partialV g) ((fderiv ℝ (fderiv ℝ g) p).flip ((0 : ℝ), (1 : ℝ))) p := by
    rw [show partialV g = fun q ↦ fderiv ℝ g q (0, 1) from
      funext fun q ↦ partialV_eq_fderiv (hdiff q)]
    simpa using hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
  rw [partialVU, partialUV, partialV_eq_fderiv hdu.differentiableAt,
    partialU_eq_fderiv hdv.differentiableAt, hdu.fderiv, hdv.fderiv]
  exact hg.contDiffAt.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

/-- The implicit Taylor `r = 2` nonlinear residual operator `F(u, v)` for `twoVarStiffFlux`. -/
noncomputable def taylor2TwoVarSystem (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt ε u v : ℝ) : Fin 2 → ℝ :=
  ![u - Δt * v + (Δt ^ 2 / 2) * (α * u + g (u, v) / ε),
    v - Δt * (α * u + g (u, v) / ε) +
      (Δt ^ 2 / 2) *
        (α * v + (partialU g (u, v) / ε) * v +
          (partialV g (u, v) / ε) * (α * u + g (u, v) / ε))]

/-- Exact autonomous second jet of `twoVarStiffFlux α g ε` at `(u, v)`. -/
theorem autonomousJet_two_twoVarStiffFlux {α : ℝ} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {ε : ℝ} (u v : ℝ) :
    ODE.autonomousJet (twoVarStiffFlux α g ε) 2 ![u, v] =
      ![α * u + g (u, v) / ε,
        α * v + (partialU g (u, v) / ε) * v +
          (partialV g (u, v) / ε) * (α * u + g (u, v) / ε)] := by
  let Φ := twoVarStiffFlux α g ε
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let toPair : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ := p0.prod p1
  have hdg : DifferentiableAt ℝ g (u, v) := hg.differentiable one_ne_zero (u, v)
  have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Φ y 0) p1 ![u, v] :=
    p1.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [Φ, twoVarStiffFlux, p1])
  have hd_gcomp := hdg.hasFDerivAt.comp (f := toPair) ![u, v] toPair.hasFDerivAt
  have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Φ y 1)
      (α • p0 + ε⁻¹ • ((fderiv ℝ g (u, v)).comp toPair)) ![u, v] :=
    ((p0.hasFDerivAt.const_mul α).add (hd_gcomp.const_mul ε⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [Φ, twoVarStiffFlux, p0, p1, toPair, div_eq_inv_mul])
  have hdΦ : DifferentiableAt ℝ Φ ![u, v] :=
    differentiableAt_pi.mpr fun i ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact hd0.differentiableAt
      · exact hd1.differentiableAt
  rw [ODE.autonomousJet_two]
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have hproj := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Φ ![u, v]))
      ((p0.hasFDerivAt.comp ![u, v] hdΦ.hasFDerivAt).unique hd0)
    simp only [ContinuousLinearMap.comp_apply, p0, ContinuousLinearMap.proj_apply] at hproj
    rw [hproj]; simp [Φ, twoVarStiffFlux, p1]
  · have hproj := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Φ ![u, v]))
      ((p1.hasFDerivAt.comp ![u, v] hdΦ.hasFDerivAt).unique hd1)
    simp only [ContinuousLinearMap.comp_apply, p1, ContinuousLinearMap.proj_apply] at hproj
    rw [hproj]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, p0, p1, toPair,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, Φ, twoVarStiffFlux,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hasFDerivAt_of_partials hdg]; ring

/-- **Exact correspondence with `ExtendedButcherTableau.implicitTaylorTableau 2`**:
for `ContDiff ℝ 2 g`, `taylor2TwoVarSystem α g Δt ε u v - ![u₀, v₀] = 0` holds iff
`fun _ : Fin 1 ↦ ![u, v]` is an exact stage solution of `NumericalAnalysis.implicitTaylorTableau 2`
for `twoVarStiffFlux α g ε` from initial state `![u₀, v₀]` with step size `Δt`. -/
theorem taylor2TwoVarSystem_eq_iff_isExactStageSolution {α : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (Δt ε u v u₀ v₀ : ℝ) :
    taylor2TwoVarSystem α g Δt ε u v - ![u₀, v₀] = 0 ↔
      (NumericalAnalysis.implicitTaylorTableau 2).IsExactStageSolution
        (twoVarStiffFlux α g ε) Δt ![u₀, v₀] (fun _ ↦ ![u, v]) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  rw [ExtendedButcherTableau.isExactStageSolution_iff, sub_eq_zero]
  have hrhs : ((NumericalAnalysis.implicitTaylorTableau 2).exactStageMap
      (twoVarStiffFlux α g ε) Δt ![u₀, v₀] (fun _ ↦ ![u, v]) = fun _ ↦ ![u, v]) ↔
      (NumericalAnalysis.implicitTaylorTableau 2).exactStageMap
        (twoVarStiffFlux α g ε) Δt ![u₀, v₀] (fun _ ↦ ![u, v]) 0 = ![u, v] := by
    rw [funext_iff, Fin.forall_fin_one]
  rw [hrhs, ExtendedButcherTableau.exactStageMap_apply, Fin.sum_univ_two]
  simp only [Fin.sum_univ_one, NumericalAnalysis.implicitTaylorTableau_matrix_apply, Fin.val_zero,
    Fin.val_one, Nat.zero_add, Nat.factorial_one, Nat.cast_one, ODE.autonomousJet_one,
    autonomousJet_two_twoVarStiffFlux hg1 u v]
  rw [funext_iff, funext_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [taylor2TwoVarSystem, twoVarStiffFlux, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Explicit `2 × 2` Newton Jacobian matrix `F'(u, v)` of `taylor2TwoVarSystem α g Δt ε`. -/
noncomputable def taylor2TwoVarJacobian (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt ε u v : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![1 + (α / 2) * Δt ^ 2 + (1 / 2) * (Δt ^ 2 / ε) * partialU g (u, v),
        -Δt + (1 / 2) * (Δt ^ 2 / ε) * partialV g (u, v)],
      ![-α * Δt - (Δt / ε) * partialU g (u, v) +
          (1 / 2) * (Δt ^ 2 / ε) *
            (partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v))) +
          (1 / 2) * (Δt ^ 2 / ε ^ 2) *
            (partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v)),
        1 - (Δt / ε) * partialV g (u, v) + (α / 2) * Δt ^ 2 +
          (1 / 2) * (Δt ^ 2 / ε) *
            (partialUV g (u, v) * v + partialU g (u, v) + α * partialVV g (u, v) * u) +
          (1 / 2) * (Δt ^ 2 / ε ^ 2) *
            (partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2)]]

/-- For `ContDiff ℝ 3 g`, the Fréchet derivative of `y ↦ taylor2TwoVarSystem α g Δt ε (y 0) (y 1)`
at `![u, v]` is represented identically by `taylor2TwoVarJacobian α g Δt ε u v`. -/
theorem fderiv_taylor2TwoVarSystem_eq_jacobian {α : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (Δt ε u v : ℝ) (w : Fin 2 → ℝ) :
    fderiv ℝ (fun y : Fin 2 → ℝ ↦ taylor2TwoVarSystem α g Δt ε (y 0) (y 1)) ![u, v] w =
      taylor2TwoVarJacobian α g Δt ε u v *ᵥ w := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let toPair : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ := p0.prod p1
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hg3' : ContDiff ℝ ((2 : ℕ∞ω) + 1) g := by
    have : (2 : ℕ∞ω) + 1 = 3 := by norm_num
    rwa [this]
  have hcomp_deriv : ∀ {φ : ℝ × ℝ → ℝ}, DifferentiableAt ℝ φ (u, v) →
      HasFDerivAt (fun y : Fin 2 → ℝ ↦ φ (toPair y))
        (partialU φ (u, v) • p0 + partialV φ (u, v) • p1) ![u, v] := fun {φ} hφ ↦ by
    have h := hφ.hasFDerivAt.comp (f := toPair) ![u, v] toPair.hasFDerivAt
    have hL : (fderiv ℝ φ (u, v)).comp toPair =
        partialU φ (u, v) • p0 + partialV φ (u, v) • p1 := by
      ext z
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, toPair,
        ContinuousLinearMap.prod_apply]
      exact hasFDerivAt_of_partials hφ (p0 z) (p1 z)
    rwa [hL] at h
  have hd_g := hcomp_deriv (hg2.differentiable two_ne_zero (u, v))
  have hd_gu := hcomp_deriv ((contDiff_partialU hg3').differentiable two_ne_zero (u, v))
  have hd_gv := hcomp_deriv ((contDiff_partialV hg3').differentiable two_ne_zero (u, v))
  have hVu : partialVU g (u, v) = partialUV g (u, v) := partialVU_eq_partialUV hg2 (u, v)
  let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ taylor2TwoVarSystem α g Δt ε (y 0) (y 1)
  have hd_inner := (p0.hasFDerivAt.const_mul α).add (hd_g.const_mul ε⁻¹)
  have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ F y 0) _ ![u, v] :=
    ((p0.hasFDerivAt.sub (p1.hasFDerivAt.const_mul Δt)).add
      (hd_inner.const_mul (Δt ^ 2 / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp [F, taylor2TwoVarSystem, p0, p1, toPair, div_eq_inv_mul])
  have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ F y 1) _ ![u, v] :=
    ((p1.hasFDerivAt.sub (hd_inner.const_mul Δt)).add
      ((((p1.hasFDerivAt.const_mul α).add ((hd_gu.const_mul ε⁻¹).mul p1.hasFDerivAt)).add
        ((hd_gv.const_mul ε⁻¹).mul hd_inner)).const_mul (Δt ^ 2 / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp [F, taylor2TwoVarSystem, p0, p1, toPair, div_eq_inv_mul])
  have hdF : DifferentiableAt ℝ F ![u, v] :=
    differentiableAt_pi.mpr fun i ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact hd0.differentiableAt
      · exact hd1.differentiableAt
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have hw := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L w)
      ((p0.hasFDerivAt.comp ![u, v] hdF.hasFDerivAt).unique hd0)
    simp only [ContinuousLinearMap.comp_apply, p0, ContinuousLinearMap.proj_apply] at hw
    rw [hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [taylor2TwoVarJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_apply, sub_apply, smul_apply, p1,
      ContinuousLinearMap.proj_apply, smul_eq_mul, div_eq_inv_mul]
    ring
  · have hw := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L w)
      ((p1.hasFDerivAt.comp ![u, v] hdF.hasFDerivAt).unique hd1)
    simp only [ContinuousLinearMap.comp_apply, p1, ContinuousLinearMap.proj_apply] at hw
    rw [hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [taylor2TwoVarJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_apply, sub_apply, smul_apply, Pi.add_apply, p0, p1, toPair,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, div_eq_inv_mul,
      show partialU (partialU g) (u, v) = partialUU g (u, v) from rfl,
      show partialV (partialU g) (u, v) = partialVU g (u, v) from rfl,
      show partialU (partialV g) (u, v) = partialUV g (u, v) from rfl,
      show partialV (partialV g) (u, v) = partialVV g (u, v) from rfl, hVu]
    ring

/-- The differential determinant factor `Dg = ∂_u g · ∂_{vv} g - ∂_v g · ∂_{uv} g` appearing in
the leading `ε⁻³` term of `det(F')`. -/
noncomputable def twoVarDetFactor (g : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  partialU g (u, v) * partialVV g (u, v) - partialV g (u, v) * partialUV g (u, v)

theorem twoVarDetFactor_def (g : ℝ × ℝ → ℝ) (u v : ℝ) :
    twoVarDetFactor g u v =
      partialU g (u, v) * partialVV g (u, v) - partialV g (u, v) * partialUV g (u, v) := rfl

private noncomputable def detCoeff0 (α Δt : ℝ) : ℝ := (α ^ 2 / 4) * Δt ^ 4

private noncomputable def detCoeff1 (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt u v : ℝ) : ℝ :=
  -Δt * partialV g (u, v)
    + (1 / 2) * Δt ^ 2 * (partialUV g (u, v) * v + α * partialVV g (u, v) * u)
    + (1 / 2) * Δt ^ 3 *
        (partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v)))
    + (α / 4) * Δt ^ 4 *
        (partialUV g (u, v) * v + 2 * partialU g (u, v) + α * partialVV g (u, v) * u)

private noncomputable def detCoeff2 (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt u v : ℝ) : ℝ :=
  (1 / 2) * Δt ^ 2 * (partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2)
    + (1 / 2) * Δt ^ 3 *
        (partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v))
    + (1 / 4) * Δt ^ 4 *
        (partialU g (u, v) * partialUV g (u, v) * v + (partialU g (u, v)) ^ 2
          - partialV g (u, v) * partialUU g (u, v) * v
          + α * (partialVV g (u, v) * g (u, v) + twoVarDetFactor g u v * u))

/-- Exact algebraic determinant expansion of `taylor2TwoVarJacobian α g Δt ε u v`
ordered in powers of `ε⁻¹` (valid for all `ε ≠ 0`). -/
theorem det_taylor2TwoVarJacobian_eq (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (u v : ℝ) :
    (taylor2TwoVarJacobian α g Δt ε u v).det =
      1 + (α ^ 2 / 4) * Δt ^ 4
        + (-Δt * partialV g (u, v)
            + (1 / 2) * Δt ^ 2 * (partialUV g (u, v) * v + α * partialVV g (u, v) * u)
            + (1 / 2) * Δt ^ 3 *
                (partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v)))
            + (α / 4) * Δt ^ 4 *
                (partialUV g (u, v) * v + 2 * partialU g (u, v) + α * partialVV g (u, v) * u))
          * ε⁻¹
        + ((1 / 2) * Δt ^ 2 * (partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2)
            + (1 / 2) * Δt ^ 3 *
                (partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v))
            + (1 / 4) * Δt ^ 4 *
                (partialU g (u, v) * partialUV g (u, v) * v + (partialU g (u, v)) ^ 2
                  - partialV g (u, v) * partialUU g (u, v) * v
                  + α * (partialVV g (u, v) * g (u, v) + twoVarDetFactor g u v * u)))
          * ε⁻¹ ^ 2
        + (1 / 4) * (Δt ^ 4 / ε ^ 3) * twoVarDetFactor g u v * g (u, v) := by
  rw [Matrix.det_fin_two]
  simp only [taylor2TwoVarJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, twoVarDetFactor_def]
  field_simp [hε]; ring

private lemma abs_mul_le_of_le {a b A B : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hA

private lemma abs_pow_le_of_le {a A : ℝ} (ha : |a| ≤ A) (k : ℕ) : |a ^ k| ≤ A ^ k := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) ha k

private lemma abs_detCoeff0_le {α Δt M : ℝ} (h1M : 1 ≤ M) (hα : |α| ≤ M) (hΔt : |Δt| ≤ M) :
    |detCoeff0 α Δt| ≤ M ^ 8 := by
  have hM : 0 ≤ M := by linarith
  rw [detCoeff0, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |α ^ 2| / 4 * |Δt ^ 4|
      ≤ M ^ 2 / 4 * M ^ 4 := by
        gcongr
        · exact abs_pow_le_of_le hα 2
        · exact abs_pow_le_of_le hΔt 4
    _ ≤ M ^ 2 * M ^ 4 :=
        mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg M) (by norm_num)) (pow_nonneg hM 4)
    _ = M ^ 6 := by ring
    _ ≤ M ^ 8 := pow_le_pow_right₀ h1M (by norm_num)

private lemma abs_detCoeff1_le {α Δt u v M : ℝ} {g : ℝ × ℝ → ℝ}
    (h1M : 1 ≤ M) (hα : |α| ≤ M) (hΔt : |Δt| ≤ M) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hgu : |partialU g (u, v)| ≤ M) (hgv : |partialV g (u, v)| ≤ M)
    (hguu : |partialUU g (u, v)| ≤ M) (hguv : |partialUV g (u, v)| ≤ M)
    (hgvv : |partialVV g (u, v)| ≤ M) :
    |detCoeff1 α g Δt u v| ≤ 6 * M ^ 8 := by
  have hM : 0 ≤ M := by linarith
  have hpow : ∀ {k : ℕ}, k ≤ 8 → M ^ k ≤ M ^ 8 := fun hk ↦ pow_le_pow_right₀ h1M hk
  have ht1 : |-Δt * partialV g (u, v)| ≤ M ^ 8 := by
    rw [abs_mul, abs_neg]
    calc |Δt| * |partialV g (u, v)| ≤ M * M := mul_le_mul hΔt hgv (abs_nonneg _) hM
      _ = M ^ 2 := by ring
      _ ≤ M ^ 8 := hpow (by norm_num)
  have ht2 : |(1 / 2) * Δt ^ 2 * (partialUV g (u, v) * v + α * partialVV g (u, v) * u)| ≤
      M ^ 8 := by
    have hp1 : |partialUV g (u, v) * v| ≤ M ^ 3 :=
      ((abs_mul_le_of_le hM hguv hv).trans_eq (by ring : M * M = M ^ 2)).trans
        (pow_le_pow_right₀ h1M (by norm_num))
    have hp2 : |α * partialVV g (u, v) * u| ≤ M ^ 3 :=
      (abs_mul_le_of_le (by positivity) (abs_mul_le_of_le hM hα hgvv) hu).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Δt ^ 2| * |partialUV g (u, v) * v + α * partialVV g (u, v) * u|
        ≤ (1 / 2) * M ^ 2 * (M ^ 3 + M ^ 3) := by
          gcongr
          · exact abs_pow_le_of_le hΔt 2
          · exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
      _ = M ^ 5 := by ring
      _ ≤ M ^ 8 := hpow (by norm_num)
  have ht3 : |(1 / 2) * Δt ^ 3 *
      (partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v)))| ≤
      2 * M ^ 8 := by
    have hp1 : |partialUU g (u, v) * v| ≤ M ^ 3 :=
      ((abs_mul_le_of_le hM hguu hv).trans_eq (by ring : M * M = M ^ 2)).trans
        (pow_le_pow_right₀ h1M (by norm_num))
    have hp2 : |α * (partialUV g (u, v) * u + partialV g (u, v))| ≤ 2 * M ^ 3 := by
      have hsub : |partialUV g (u, v) * u + partialV g (u, v)| ≤ 2 * M ^ 2 := by
        have ha : |partialUV g (u, v) * u| ≤ M ^ 2 :=
          (abs_mul_le_of_le hM hguv hu).trans_eq (by ring)
        have hb : |partialV g (u, v)| ≤ M ^ 2 :=
          hgv.trans ((pow_one M).symm.le.trans (pow_le_pow_right₀ h1M (by norm_num)))
        exact (abs_add_le _ _).trans (by linarith)
      exact (abs_mul_le_of_le hM hα hsub).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Δt ^ 3| *
          |partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v))|
        ≤ (1 / 2) * M ^ 3 * (M ^ 3 + 2 * M ^ 3) := by
          gcongr
          · exact abs_pow_le_of_le hΔt 3
          · exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
      _ ≤ 2 * M ^ 6 := by linarith [pow_nonneg hM 6]
      _ ≤ 2 * M ^ 8 := mul_le_mul_of_nonneg_left (hpow (k := 6) (by norm_num)) (by norm_num)
  have ht4 : |(α / 4) * Δt ^ 4 *
      (partialUV g (u, v) * v + 2 * partialU g (u, v) + α * partialVV g (u, v) * u)| ≤
      2 * M ^ 8 := by
    have hp1 : |partialUV g (u, v) * v| ≤ M ^ 3 :=
      ((abs_mul_le_of_le hM hguv hv).trans_eq (by ring : M * M = M ^ 2)).trans
        (pow_le_pow_right₀ h1M (by norm_num))
    have hp2 : |2 * partialU g (u, v)| ≤ 2 * M ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hgu3 : |partialU g (u, v)| ≤ M ^ 3 :=
        hgu.trans ((pow_one M).symm.le.trans (pow_le_pow_right₀ h1M (by norm_num)))
      linarith
    have hp3 : |α * partialVV g (u, v) * u| ≤ M ^ 3 :=
      (abs_mul_le_of_le (by positivity) (abs_mul_le_of_le hM hα hgvv) hu).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc |α| / 4 * |Δt ^ 4| *
          |partialUV g (u, v) * v + 2 * partialU g (u, v) + α * partialVV g (u, v) * u|
        ≤ M / 4 * M ^ 4 * (M ^ 3 + 2 * M ^ 3 + M ^ 3) := by
          gcongr
          · exact abs_pow_le_of_le hΔt 4
          · exact (abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hp2)) hp3)
      _ = M ^ 8 := by ring
      _ ≤ 2 * M ^ 8 := by linarith [pow_nonneg hM 8]
  rw [detCoeff1]
  set s1 := -Δt * partialV g (u, v)
  set s2 := (1 / 2) * Δt ^ 2 * (partialUV g (u, v) * v + α * partialVV g (u, v) * u)
  set s3 := (1 / 2) * Δt ^ 3 *
    (partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v)))
  set s4 := (α / 4) * Δt ^ 4 *
    (partialUV g (u, v) * v + 2 * partialU g (u, v) + α * partialVV g (u, v) * u)
  have h12 := abs_add_le s1 s2
  have h123 := abs_add_le (s1 + s2) s3
  have h1234 := abs_add_le (s1 + s2 + s3) s4
  linarith

private lemma abs_detCoeff2_le {α Δt u v M : ℝ} {g : ℝ × ℝ → ℝ}
    (h1M : 1 ≤ M) (hα : |α| ≤ M) (hΔt : |Δt| ≤ M) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hg : |g (u, v)| ≤ M) (hgu : |partialU g (u, v)| ≤ M) (hgv : |partialV g (u, v)| ≤ M)
    (hguu : |partialUU g (u, v)| ≤ M) (hguv : |partialUV g (u, v)| ≤ M)
    (hgvv : |partialVV g (u, v)| ≤ M) :
    |detCoeff2 α g Δt u v| ≤ 5 * M ^ 8 := by
  have hM : 0 ≤ M := by linarith
  have hpow : ∀ {k : ℕ}, k ≤ 8 → M ^ k ≤ M ^ 8 := fun hk ↦ pow_le_pow_right₀ h1M hk
  have hDg : |twoVarDetFactor g u v| ≤ 2 * M ^ 2 := by
    rw [twoVarDetFactor_def]
    have h1 : |partialU g (u, v) * partialVV g (u, v)| ≤ M ^ 2 :=
      (abs_mul_le_of_le hM hgu hgvv).trans_eq (by ring)
    have h2 : |partialV g (u, v) * partialUV g (u, v)| ≤ M ^ 2 :=
      (abs_mul_le_of_le hM hgv hguv).trans_eq (by ring)
    exact (abs_sub _ _).trans (by linarith)
  have ht1 : |(1 / 2) * Δt ^ 2 * (partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2)| ≤
      M ^ 8 := by
    have hp1 : |partialVV g (u, v) * g (u, v)| ≤ M ^ 2 :=
      (abs_mul_le_of_le hM hgvv hg).trans_eq (by ring)
    have hp2 : |(partialV g (u, v)) ^ 2| ≤ M ^ 2 := abs_pow_le_of_le hgv 2
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Δt ^ 2| * |partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2|
        ≤ (1 / 2) * M ^ 2 * (M ^ 2 + M ^ 2) := by
          gcongr
          · exact abs_pow_le_of_le hΔt 2
          · exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
      _ = M ^ 4 := by ring
      _ ≤ M ^ 8 := hpow (by norm_num)
  have ht2 : |(1 / 2) * Δt ^ 3 *
      (partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v))| ≤ M ^ 8 := by
    have hp1 : |partialUV g (u, v) * g (u, v)| ≤ M ^ 2 :=
      (abs_mul_le_of_le hM hguv hg).trans_eq (by ring)
    have hp2 : |partialU g (u, v) * partialV g (u, v)| ≤ M ^ 2 :=
      (abs_mul_le_of_le hM hgu hgv).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Δt ^ 3| *
          |partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v)|
        ≤ (1 / 2) * M ^ 3 * (M ^ 2 + M ^ 2) := by
          gcongr
          · exact abs_pow_le_of_le hΔt 3
          · exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
      _ = M ^ 5 := by ring
      _ ≤ M ^ 8 := hpow (by norm_num)
  have ht3 : |(1 / 4) * Δt ^ 4 *
      (partialU g (u, v) * partialUV g (u, v) * v + (partialU g (u, v)) ^ 2
        - partialV g (u, v) * partialUU g (u, v) * v
        + α * (partialVV g (u, v) * g (u, v) + twoVarDetFactor g u v * u))| ≤ 3 * M ^ 8 := by
    have hp1 : |partialU g (u, v) * partialUV g (u, v) * v| ≤ M ^ 4 :=
      ((abs_mul_le_of_le (by positivity) (abs_mul_le_of_le hM hgu hguv) hv).trans_eq
        (by ring : M * M * M = M ^ 3)).trans (pow_le_pow_right₀ h1M (by norm_num))
    have hp2 : |(partialU g (u, v)) ^ 2| ≤ M ^ 4 :=
      (abs_pow_le_of_le hgu 2).trans (pow_le_pow_right₀ h1M (by norm_num))
    have hp3 : |partialV g (u, v) * partialUU g (u, v) * v| ≤ M ^ 4 :=
      ((abs_mul_le_of_le (by positivity) (abs_mul_le_of_le hM hgv hguu) hv).trans_eq
        (by ring : M * M * M = M ^ 3)).trans (pow_le_pow_right₀ h1M (by norm_num))
    have hp4 : |α * (partialVV g (u, v) * g (u, v) + twoVarDetFactor g u v * u)| ≤ 3 * M ^ 4 := by
      have ha : |partialVV g (u, v) * g (u, v)| ≤ M ^ 3 :=
        ((abs_mul_le_of_le hM hgvv hg).trans_eq (by ring : M * M = M ^ 2)).trans
          (pow_le_pow_right₀ h1M (by norm_num))
      have hb : |twoVarDetFactor g u v * u| ≤ 2 * M ^ 3 :=
        (abs_mul_le_of_le (by positivity) hDg hu).trans_eq (by ring)
      exact (abs_mul_le_of_le hM hα ((abs_add_le _ _).trans (add_le_add ha hb))).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    calc (1 / 4 : ℝ) * |Δt ^ 4| *
          |partialU g (u, v) * partialUV g (u, v) * v + (partialU g (u, v)) ^ 2
            - partialV g (u, v) * partialUU g (u, v) * v
            + α * (partialVV g (u, v) * g (u, v) + twoVarDetFactor g u v * u)|
        ≤ (1 / 4) * M ^ 4 * (M ^ 4 + M ^ 4 + M ^ 4 + 3 * M ^ 4) := by
          gcongr
          · exact abs_pow_le_of_le hΔt 4
          · exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hp2)) hp3)) hp4)
      _ ≤ 3 * M ^ 8 := by linarith [pow_nonneg hM 8, show M ^ 4 * M ^ 4 = M ^ 8 by ring]
  rw [detCoeff2]
  set s1 := (1 / 2) * Δt ^ 2 * (partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2)
  set s2 := (1 / 2) * Δt ^ 3 *
    (partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v))
  set s3 := (1 / 4) * Δt ^ 4 *
    (partialU g (u, v) * partialUV g (u, v) * v + (partialU g (u, v)) ^ 2
      - partialV g (u, v) * partialUU g (u, v) * v
      + α * (partialVV g (u, v) * g (u, v) + twoVarDetFactor g u v * u))
  have h12 := abs_add_le s1 s2
  have h123 := abs_add_le (s1 + s2) s3
  linarith

/-- Uniform polynomial remainder constant bounding the `O(ε⁻²)` terms of
`det(taylor2TwoVarJacobian α g Δt ε u v)` over `|Δt| ≤ D`, `|u|, |v| ≤ R`, and bounded partials. -/
noncomputable def detRemBound (α D R B : ℝ) : ℝ :=
  1 + 12 * (max (max (max D R) (max B |α|)) 1) ^ 8

theorem detRemBound_def (α D R B : ℝ) :
    detRemBound α D R B = 1 + 12 * (max (max (max D R) (max B |α|)) 1) ^ 8 := rfl

/-- `detRemBound α D R B` is strictly positive for all `(α, D, R, B)`. -/
theorem detRemBound_pos (α D R B : ℝ) : 0 < detRemBound α D R B := by
  rw [detRemBound_def]
  have h1 : (1 : ℝ) ≤ max (max (max D R) (max B |α|)) 1 := le_max_right _ _
  positivity

/-- Uniform non-asymptotic bound on the subleading `O(ε⁻²)` remainder of
`det(taylor2TwoVarJacobian α g Δt ε u v)` for `0 < ε ≤ 1`. -/
theorem abs_det_sub_leading_le {α Δt ε u v D R B : ℝ} {g : ℝ × ℝ → ℝ}
    (hD : |Δt| ≤ D) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (hg : |g (u, v)| ≤ B) (hgu : |partialU g (u, v)| ≤ B) (hgv : |partialV g (u, v)| ≤ B)
    (hguu : |partialUU g (u, v)| ≤ B) (hguv : |partialUV g (u, v)| ≤ B)
    (hgvv : |partialVV g (u, v)| ≤ B) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    |(taylor2TwoVarJacobian α g Δt ε u v).det -
        (1 / 4 : ℝ) * (Δt ^ 4 / ε ^ 3) * twoVarDetFactor g u v * g (u, v)| ≤
      detRemBound α D R B * ε⁻¹ ^ 2 := by
  set M : ℝ := max (max (max D R) (max B |α|)) 1
  have h1M : 1 ≤ M := le_max_right _ _
  have hDM : |Δt| ≤ M :=
    hD.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hRM : R ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBM : B ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hαM : |α| ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hc0 := abs_detCoeff0_le h1M hαM hDM
  have hc1 := abs_detCoeff1_le h1M hαM hDM (hu.trans hRM) (hv.trans hRM)
    (hgu.trans hBM) (hgv.trans hBM) (hguu.trans hBM) (hguv.trans hBM) (hgvv.trans hBM)
  have hc2 := abs_detCoeff2_le h1M hαM hDM (hu.trans hRM) (hv.trans hRM) (hg.trans hBM)
    (hgu.trans hBM) (hgv.trans hBM) (hguu.trans hBM) (hguv.trans hBM) (hgvv.trans hBM)
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le1
  have hinv_le_sq : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ ε⁻¹ ^ 2 := hinv_ge.trans hinv_le_sq
  rw [show (taylor2TwoVarJacobian α g Δt ε u v).det -
      (1 / 4 : ℝ) * (Δt ^ 4 / ε ^ 3) * twoVarDetFactor g u v * g (u, v) =
      1 + detCoeff0 α Δt + detCoeff1 α g Δt u v * ε⁻¹ + detCoeff2 α g Δt u v * ε⁻¹ ^ 2 by
    rw [det_taylor2TwoVarJacobian_eq α g Δt hε_pos.ne' u v]
    simp only [detCoeff0, detCoeff1, detCoeff2]; ring]
  have htri : |1 + detCoeff0 α Δt + detCoeff1 α g Δt u v * ε⁻¹ +
      detCoeff2 α g Δt u v * ε⁻¹ ^ 2| ≤
      1 + |detCoeff0 α Δt| + |detCoeff1 α g Δt u v| * ε⁻¹ +
        |detCoeff2 α g Δt u v| * ε⁻¹ ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (by rw [abs_one])) ?_)) ?_)
    · rw [abs_mul, abs_inv, abs_of_pos hε_pos]
    · rw [abs_mul, abs_pow, abs_inv, abs_of_pos hε_pos]
  have hb0 := (add_le_add le_rfl hc0).trans
    (le_mul_of_one_le_right (by positivity : 0 ≤ 1 + M ^ 8) h1_le_sq)
  have hb1 := (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans
    (mul_le_mul_of_nonneg_left hinv_le_sq (by positivity))
  have hb2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ ε⁻¹ ^ 2)
  exact htri.trans (by rw [detRemBound]; linarith)

/-- Asymptotic determinant expansion:
`det(F') - (1 + (1/4) (Δt⁴ / ε³) · (Dg)(u, v) · g(u, v)) = O(ε⁻²)` as `ε → 0`, `ε ≠ 0`. -/
theorem det_taylor2TwoVarJacobian_sub_leading_isBigO (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt u v : ℝ) :
    (fun ε : ℝ ↦ (taylor2TwoVarJacobian α g Δt ε u v).det -
        (1 + (1 / 4 : ℝ) * (Δt ^ 4 / ε ^ 3) * twoVarDetFactor g u v * g (u, v)))
      =O[𝓝[≠] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ ^ 2 := by
  refine isBigO_iff.mpr ⟨|detCoeff0 α Δt| + |detCoeff1 α g Δt u v| + |detCoeff2 α g Δt u v|, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
    self_mem_nhdsWithin] with ε hball (hε : ε ≠ 0)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
  have hinv_ge : 1 ≤ |ε|⁻¹ := (one_le_inv₀ (abs_pos.mpr hε)).mpr hball.le
  have hinv_le_sq : |ε|⁻¹ ≤ |ε|⁻¹ ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ |ε|⁻¹ ^ 2 := hinv_ge.trans hinv_le_sq
  rw [show (taylor2TwoVarJacobian α g Δt ε u v).det -
      (1 + (1 / 4 : ℝ) * (Δt ^ 4 / ε ^ 3) * twoVarDetFactor g u v * g (u, v)) =
      detCoeff0 α Δt + detCoeff1 α g Δt u v * ε⁻¹ + detCoeff2 α g Δt u v * ε⁻¹ ^ 2 by
    rw [det_taylor2TwoVarJacobian_eq α g Δt hε u v]
    simp only [detCoeff0, detCoeff1, detCoeff2]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_inv]
  calc |detCoeff0 α Δt + detCoeff1 α g Δt u v * ε⁻¹ + detCoeff2 α g Δt u v * ε⁻¹ ^ 2|
      ≤ |detCoeff0 α Δt| + |detCoeff1 α g Δt u v * ε⁻¹| + |detCoeff2 α g Δt u v * ε⁻¹ ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |detCoeff0 α Δt| * 1 + |detCoeff1 α g Δt u v| * |ε|⁻¹ +
          |detCoeff2 α g Δt u v| * |ε|⁻¹ ^ 2 := by simp [abs_mul, abs_pow, abs_inv]
    _ ≤ |detCoeff0 α Δt| * |ε|⁻¹ ^ 2 + |detCoeff1 α g Δt u v| * |ε|⁻¹ ^ 2 +
          |detCoeff2 α g Δt u v| * |ε|⁻¹ ^ 2 := by gcongr
    _ = (|detCoeff0 α Δt| + |detCoeff1 α g Δt u v| + |detCoeff2 α g Δt u v|) * |ε|⁻¹ ^ 2 := by
        ring

/-- Exact `2 × 2` induced `ℓ¹` norm formula:
`maxColL1Norm A = max (|A 0 0| + |A 1 0|) (|A 0 1| + |A 1 1|)`. -/
theorem maxColL1Norm_finTwo (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.maxColL1Norm A = max (|A 0 0| + |A 1 0|) (|A 0 1| + |A 1 1|) := by
  have hcol0 : Matrix.colL1Norm A 0 = |A 0 0| + |A 1 0| := by
    simp [Matrix.colL1Norm_def, Fin.sum_univ_two, Real.norm_eq_abs]
  have hcol1 : Matrix.colL1Norm A 1 = |A 0 1| + |A 1 1| := by
    simp [Matrix.colL1Norm_def, Fin.sum_univ_two, Real.norm_eq_abs]
  refine le_antisymm ?_ (max_le (hcol0 ▸ Matrix.colL1Norm_le_maxColL1Norm A 0)
    (hcol1 ▸ Matrix.colL1Norm_le_maxColL1Norm A 1))
  refine (Matrix.maxColL1Norm_le_iff A).mpr
    ⟨le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_left _ _), fun j ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rw [hcol0]; exact le_max_left _ _
  · rw [hcol1]; exact le_max_right _ _

/-- For every `2 × 2` real matrix `A`, `‖adj(A)‖₁ ≤ 2 ‖A‖₁`. -/
theorem maxColL1Norm_adjugate_finTwo_le (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.maxColL1Norm A.adjugate ≤ 2 * Matrix.maxColL1Norm A := by
  rw [maxColL1Norm_finTwo, maxColL1Norm_finTwo]
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, abs_neg]
  have h1 : |A 0 0| + |A 1 0| ≤ max (|A 0 0| + |A 1 0|) (|A 0 1| + |A 1 1|) := le_max_left _ _
  have h2 : |A 0 1| + |A 1 1| ≤ max (|A 0 0| + |A 1 0|) (|A 0 1| + |A 1 1|) := le_max_right _ _
  exact max_le (by linarith [abs_nonneg (A 0 0), abs_nonneg (A 0 1)])
    (by linarith [abs_nonneg (A 1 0), abs_nonneg (A 1 1)])

/-- Adjugate formula for the `ℓ¹` condition number of any nonsingular `n × n` real matrix:
`cond₁(A) = ‖A‖₁ · ‖adj(A)‖₁ / |det(A)|`. -/
theorem l1CondNumber_eq_mul_adjugate_div_abs_det {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hdet : A.det ≠ 0) :
    A.l1CondNumber = Matrix.maxColL1Norm A * Matrix.maxColL1Norm A.adjugate / |A.det| := by
  have hinv : A⁻¹ = A.det⁻¹ • A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_of_isUnit (Ne.isUnit hdet)]; simp [Units.val_inv_eq_inv_val]
  rw [Matrix.l1CondNumber_def, hinv, Matrix.maxColL1Norm_smul, Real.norm_eq_abs, abs_inv]; ring

end TwoVarStiffTaylor2

end Papers.arxiv_2302_02882
