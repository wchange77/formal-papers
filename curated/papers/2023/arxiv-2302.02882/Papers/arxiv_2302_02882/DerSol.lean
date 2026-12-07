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

public import Papers.arxiv_2302_02882.DerSolConditioning

/-!
# Scaled A-DerSol Operators, Multi-Stage FSMDRK-DerSol Systems, and System Dimensions

This module completes Section 4 (`sec_DerSol.tex`, lines 114–156, 427–444, and 679–682) and the
Newton linear-system dimension taxonomy of Figure 1 (`AMDRK-scheme.pdf`, )
of Chouchoulis and Schütz (`arXiv:2302.02882v1`):

1. **Scaled `A-DerSol` operators and `Φ'`-only Fréchet derivative**: denominator-free scaled
   operators `aDerSolArg`, `aDerSolShiftedFlux`, and `aDerSolPsi`, exact rescaling equivalence with
   `centeredStencilDeriv` and `scaledApproxTimeDeriv`, and `Φ'`-only differentiability
   (`differentiable_aDerSolPsi`, `fderiv_aDerSolPsi` requiring only `Differentiable ℝ Φ` and zero
   higher-order tensors `Φ''`).
2. **Subsection 4.3 and Figure 1: Multi-stage FSMDRK-DerSol block system and dimensions**:
   stage-ordered multi-stage residuals `fsmdrkDerSolResidual` and `fsmdrkADerSolResidual` with exact
   stage-solution root equivalences, `((r + 1) M)²`-block Jacobian `fsmdrkDerSolBlockJacobian` with
   `ℓ¹` block norm bounds, and Figure 1 index-set cardinalities `figure1_system_dimensions`.

## Main declarations

* `aDerSolArg`, `aDerSolShiftedFlux`, `aDerSolPsi`, `aDerSolPsi_eq_smul_centeredStencilDeriv`,
  `aDerSolPsi_eq_scaledApproxTimeDeriv`, `differentiable_aDerSolPsi`, `fderiv_aDerSolPsi`.
* `fsmdrkDerSolResidual`, `fsmdrkDerSolResidual_eq_zero_iff`, `aDerSolFamily`,
  `evalFinDerOperators_aDerSolFamily`, `fsmdrkADerSolResidual`, `fsmdrkADerSolResidual_eq_zero_iff`,
  `differentiable_fsmdrkADerSolResidual`, `derSolStageJacobianBlock`,
  `derSolStageJacobianBlock_apply`, `fsmdrkDerSolBlockJacobian`,
  `fsmdrkDerSolBlockJacobian_derSolStageJacobianBlock_mulVec`,
  `colL1Norm_fsmdrkDerSolBlockJacobian`, `maxColL1Norm_stageBlock_le_fsmdrkDerSolBlockJacobian`,
  `maxColL1Norm_fsmdrkDerSolBlockJacobian_le_max_sum`,
  `maxColL1Norm_fsmdrkDerSolBlockJacobian_le_sum`, `maxColL1Norm_derSolStageJacobianBlock_le`,
  `maxColL1Norm_fsmdrkDerSolBlockJacobian_derSol_le_sum`, `figure1_system_dimensions`.

## Source correspondence

* `arXiv:2302.02882v1`, `sec_DerSol.tex` (Subsection 4.2, ,
  , , lines 114–156): Section 1
  declarations.
* `arXiv:2302.02882v1`, `sec_DerSol.tex` (Subsection 4.3, ,
  lines 427–444 and 679–682) and `sec_mdrk.tex`: Section 2
  declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter Finset Matrix NumericalAnalysis Set
open scoped ContDiff Nat Topology

private lemma sum_Icc_one_eq_sum_fin {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 m, f i = ∑ i : Fin m, f (i.1 + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ f (n + 1))]
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun n hn ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega,
      by rw [Finset.mem_range] at hn; omega⟩, Nat.add_sub_cancel n 1⟩)
    fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1]

/-! ### 1. Scaled A-DerSol Operators and `Φ'`-Only Fréchet Derivative -/

section ScaledADerSol

/-- Shifted Taylor argument `z₀ + Δt • ∑_{m=1}^k (j^m / m!) • z_m` at centered node `j` for the
scaled A-DerSol unknowns `z_m ≈ Δt^{m-1} ỹ^{(m)}`. -/
noncomputable def aDerSolArg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Δt : ℝ) (k : ℕ) (z : Fin (k + 1) → E) (j : Fin (2 * p + 1)) : E :=
  z 0 + Δt • ∑ m : Fin k,
    (((centeredNodes p j) ^ (m.1 + 1)) / ((m.1 + 1).factorial : ℝ)) • z m.succ

/-- Definitional unfolding of `aDerSolArg`. -/
theorem aDerSolArg_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Δt : ℝ) (k : ℕ) (z : Fin (k + 1) → E) :
    aDerSolArg p Δt k z = fun j : Fin (2 * p + 1) ↦
      z 0 + Δt • ∑ m : Fin k,
        (((centeredNodes p j) ^ (m.1 + 1)) / ((m.1 + 1).factorial : ℝ)) • z m.succ := rfl

@[simp, grind =]
theorem aDerSolArg_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Δt : ℝ) (k : ℕ) (z : Fin (k + 1) → E) (j : Fin (2 * p + 1)) :
    aDerSolArg p Δt k z j =
      z 0 + Δt • ∑ m : Fin k,
        (((centeredNodes p j) ^ (m.1 + 1)) / ((m.1 + 1).factorial : ℝ)) • z m.succ := rfl

/-- Shifted flux evaluation `Φ^{k, n+j}_T := Φ(aDerSolArg p Δt k z j)`. -/
noncomputable def aDerSolShiftedFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) (k : ℕ) (z : Fin (k + 1) → E) (j : Fin (2 * p + 1)) : E :=
  Φ (aDerSolArg p Δt k z j)

/-- Definitional unfolding of `aDerSolShiftedFlux`. -/
theorem aDerSolShiftedFlux_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) (k : ℕ) (z : Fin (k + 1) → E) :
    aDerSolShiftedFlux p Φ Δt k z = fun j ↦ Φ (aDerSolArg p Δt k z j) := rfl

@[simp, grind =]
theorem aDerSolShiftedFlux_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) (k : ℕ) (z : Fin (k + 1) → E) (j : Fin (2 * p + 1)) :
    aDerSolShiftedFlux p Φ Δt k z j = Φ (aDerSolArg p Δt k z j) := rfl

/-- Denominator-free scaled A-DerSol operator `Ψ̃_{k+1}(z₀, ..., z_k)` defined by centered
finite-difference weights `∑_j δ^k_{p, j} • Φ(aDerSolArg p Δt k z j)`. -/
noncomputable def aDerSolPsi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) (k : ℕ) (z : Fin (k + 1) → E) : E :=
  ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • aDerSolShiftedFlux p Φ Δt k z j

/-- Definitional unfolding of `aDerSolPsi`. -/
theorem aDerSolPsi_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) (k : ℕ) :
    aDerSolPsi p Φ Δt k = fun z ↦
      ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • aDerSolShiftedFlux p Φ Δt k z j := rfl

@[simp, grind =]
theorem aDerSolPsi_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) (k : ℕ) (z : Fin (k + 1) → E) :
    aDerSolPsi p Φ Δt k z =
      ∑ j : Fin (2 * p + 1), centeredDiffWeight p k j • aDerSolShiftedFlux p Φ Δt k z j := rfl

/-- Step-scaled identity: for `Δt ≠ 0`,
`aDerSolPsi p Φ Δt k z = Δt ^ k • centeredStencilDeriv p k Δt (aDerSolShiftedFlux p Φ Δt k z)`. -/
theorem aDerSolPsi_eq_smul_centeredStencilDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) {Δt : ℝ} (hΔt : Δt ≠ 0) (k : ℕ) (z : Fin (k + 1) → E) :
    aDerSolPsi p Φ Δt k z =
      Δt ^ k • centeredStencilDeriv p k Δt (aDerSolShiftedFlux p Φ Δt k z) := by
  rw [centeredStencilDeriv_apply, smul_smul, mul_inv_cancel₀ (pow_ne_zero k hΔt), one_smul,
    aDerSolPsi_apply]

/-- Evaluating `aDerSolPsi p Φ Δt k` (`1 ≤ k`) on `(y, scaledApproxTimeDeriv p Φ Δt 1 y, ...,
scaledApproxTimeDeriv p Φ Δt k y)` reproduces `scaledApproxTimeDeriv p Φ Δt (k + 1) y`. -/
theorem aDerSolPsi_eq_scaledApproxTimeDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) {k : ℕ} (hk : 1 ≤ k) {z : Fin (k + 1) → E} {y : E}
    (hz : ∀ m : Fin (k + 1), z m = scaledApproxTimeDeriv p Φ Δt m.1 y) :
    aDerSolPsi p Φ Δt k z = scaledApproxTimeDeriv p Φ Δt (k + 1) y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [aDerSolPsi_apply, show n + 1 + 1 = n + 2 from rfl, scaledApproxTimeDeriv_add_two]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [aDerSolShiftedFlux_apply, aDerSolArg_apply, hz 0, Fin.val_zero, scaledApproxTimeDeriv_zero]
  congr 2
  congr 1
  rw [sum_Icc_one_eq_sum_fin]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hz m.succ, Fin.val_succ]

private noncomputable def aDerSolArgCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (Δt : ℝ) (k : ℕ) (j : Fin (2 * p + 1)) : (Fin (k + 1) → E) →L[ℝ] E :=
  ContinuousLinearMap.proj (R := ℝ) (0 : Fin (k + 1)) +
    Δt • ∑ m : Fin k,
      (((centeredNodes p j) ^ (m.1 + 1)) / ((m.1 + 1).factorial : ℝ)) •
        ContinuousLinearMap.proj (R := ℝ) m.succ

private lemma aDerSolArgCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (Δt : ℝ) (k : ℕ) (j : Fin (2 * p + 1)) (z : Fin (k + 1) → E) :
    aDerSolArgCLM p Δt k j z = aDerSolArg p Δt k z j := by
  simp [aDerSolArgCLM, aDerSolArg_apply]

/-- First-order differentiability of `aDerSolPsi`: for any differentiable vector field `Φ : E → E`
(requiring zero second- or higher-order tensors `Φ''`), `aDerSolPsi p Φ Δt k` is differentiable on
`Fin (k + 1) → E`. -/
theorem differentiable_aDerSolPsi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) {Φ : E → E} (hΦ : Differentiable ℝ Φ) (Δt : ℝ) (k : ℕ) :
    Differentiable ℝ (aDerSolPsi p Φ Δt k) := by
  rw [aDerSolPsi_def]
  refine Differentiable.fun_sum fun j _ ↦ Differentiable.const_smul ?_ _
  have heq : (fun z ↦ aDerSolShiftedFlux p Φ Δt k z j) = Φ ∘ aDerSolArgCLM p Δt k j := by
    ext z; simp [aDerSolShiftedFlux_apply, aDerSolArgCLM_apply]
  rw [heq]
  exact hΦ.comp (ContinuousLinearMap.differentiable (𝕜 := ℝ) (aDerSolArgCLM (E := E) p Δt k j))

/-- Explicit `Φ'`-only Fréchet derivative of `aDerSolPsi`: for any differentiable `Φ : E → E`
(requiring zero higher-order tensors `Φ''`), `fderiv ℝ (aDerSolPsi p Φ Δt k) z dz` is computed
purely from first-order Jacobian actions `fderiv ℝ Φ` at stencil points. -/
theorem fderiv_aDerSolPsi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) {Φ : E → E} (hΦ : Differentiable ℝ Φ) (Δt : ℝ) (k : ℕ)
    (z dz : Fin (k + 1) → E) :
    fderiv ℝ (aDerSolPsi p Φ Δt k) z dz =
      ∑ j : Fin (2 * p + 1),
        centeredDiffWeight p k j •
          fderiv ℝ Φ (aDerSolArg p Δt k z j)
            (dz 0 + Δt • ∑ m : Fin k,
              (((centeredNodes p j) ^ (m.1 + 1)) / ((m.1 + 1).factorial : ℝ)) • dz m.succ) := by
  have hterm : ∀ j : Fin (2 * p + 1),
      HasFDerivAt (fun w : Fin (k + 1) → E ↦
          centeredDiffWeight p k j • aDerSolShiftedFlux p Φ Δt k w j)
        (centeredDiffWeight p k j •
          ((fderiv ℝ Φ (aDerSolArg p Δt k z j)).comp (aDerSolArgCLM p Δt k j))) z := fun j ↦ by
    have hcomp := (hΦ (aDerSolArg p Δt k z j)).hasFDerivAt.comp z
      ((aDerSolArgCLM p Δt k j).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (aDerSolArgCLM_apply p Δt k j w).symm))
    exact (hcomp.const_smul (centeredDiffWeight p k j)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [aDerSolShiftedFlux_apply])
  have hsum : HasFDerivAt (aDerSolPsi p Φ Δt k)
      (∑ j : Fin (2 * p + 1),
        centeredDiffWeight p k j •
          ((fderiv ℝ Φ (aDerSolArg p Δt k z j)).comp (aDerSolArgCLM p Δt k j))) z := by
    rw [aDerSolPsi_def]
    exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
  rw [hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, ContinuousLinearMap.comp_apply, aDerSolArgCLM_apply,
    aDerSolArg_apply p Δt k dz j]

end ScaledADerSol

/-! ### 2. Subsection 4.3 and Figure 1: Multi-Stage FSMDRK-DerSol System and Dimensions -/

section MultiStageFSMDRKDerSol

/-- General `s`-stage stage-based FSMDRK-DerSol nonlinear residual `𝓕(z)` on unknown
`z : Fin s → Fin (r + 1) → E` (`z l 0 = y^{n,l}`, `z l k.succ ≈ y^{(k+1)}(t^{n,l})`). -/
def fsmdrkDerSolResidual {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ExtendedButcherTableau r s) (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E)
    (Δt : ℝ) (yn : E) (z : Fin s → Fin (r + 1) → E) (l : Fin s) : Fin (r + 1) → E :=
  Fin.cons
    (z l 0 - (yn + ∑ k : Fin r, Δt ^ (k.1 + 1) • ∑ ν : Fin s, T.matrix k l ν • z ν k.succ))
    (fun k : Fin r ↦ Ψ k (fun m : Fin (k.1 + 1) ↦ z l (Fin.castLE (by omega) m)) - z l k.succ)

@[simp, grind =]
theorem fsmdrkDerSolResidual_zero {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ExtendedButcherTableau r s) (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E)
    (Δt : ℝ) (yn : E) (z : Fin s → Fin (r + 1) → E) (l : Fin s) :
    fsmdrkDerSolResidual T Ψ Δt yn z l 0 =
      z l 0 - (yn + ∑ k : Fin r, Δt ^ (k.1 + 1) • ∑ ν : Fin s, T.matrix k l ν • z ν k.succ) := by
  simp [fsmdrkDerSolResidual]

@[simp, grind =]
theorem fsmdrkDerSolResidual_succ {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ExtendedButcherTableau r s) (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E)
    (Δt : ℝ) (yn : E) (z : Fin s → Fin (r + 1) → E) (l : Fin s) (k : Fin r) :
    fsmdrkDerSolResidual T Ψ Δt yn z l k.succ =
      Ψ k (fun m : Fin (k.1 + 1) ↦ z l (Fin.castLE (by omega) m)) - z l k.succ := by
  simp [fsmdrkDerSolResidual]

/-- Exact root equivalence for multi-stage FSMDRK-DerSol: when `Ψ` recursively evaluates a jet
family `D : Fin r → E → E` (`∀ k, evalFinDerOperators Ψ k.succ = D k`), `fsmdrkDerSolResidual`
vanishes iff `fun l ↦ z l 0` solves `T.IsStageSolution D Δt yn` and `z l k.succ = D k (z l 0)`. -/
theorem fsmdrkDerSolResidual_eq_zero_iff {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ExtendedButcherTableau r s) (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E)
    {D : Fin r → E → E} (hD : ∀ k : Fin r, evalFinDerOperators Ψ k.succ = D k)
    (Δt : ℝ) (yn : E) (z : Fin s → Fin (r + 1) → E) :
    fsmdrkDerSolResidual T Ψ Δt yn z = 0 ↔
      T.IsStageSolution D Δt yn (fun l ↦ z l 0) ∧
        ∀ l : Fin s, ∀ k : Fin r, z l k.succ = D k (z l 0) := by
  constructor
  · intro h0
    have hjets : ∀ l : Fin s, ∀ k : Fin r, z l k.succ = D k (z l 0) := fun l k ↦ by
      have hsucc : ∀ m : Fin r,
          z l m.succ = Ψ m (fun i : Fin (m.1 + 1) ↦ z l (Fin.castLE (by omega) i)) := fun m ↦ by
        have hm := congrFun (congrFun h0 l) m.succ
        rw [fsmdrkDerSolResidual_succ, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at hm
        exact hm.symm
      rw [eq_evalFinDerOperators_of_forall_succ hsucc k.succ, hD k]
    refine ⟨ExtendedButcherTableau.isStageSolution_iff_forall.mpr fun l ↦ ?_, hjets⟩
    have hl0 := congrFun (congrFun h0 l) 0
    rw [fsmdrkDerSolResidual_zero, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at hl0
    rw [hl0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [hjets ν k]
  · rintro ⟨hstage, hjets⟩
    rw [ExtendedButcherTableau.isStageSolution_iff_forall] at hstage
    ext l j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [fsmdrkDerSolResidual_zero, Pi.zero_apply, Pi.zero_apply, sub_eq_zero, ← hstage l]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [hjets ν k]
    · rw [fsmdrkDerSolResidual_succ, Pi.zero_apply, Pi.zero_apply, hjets l k, ← hD k,
        evalFinDerOperators_succ]
      have hall : ∀ i : Fin (r + 1), z l i = evalFinDerOperators Ψ i (z l 0) :=
        Fin.cases (by simp) fun m ↦ by rw [hjets l m, ← hD m]
      have harg : (fun m : Fin (k.1 + 1) ↦ z l (Fin.castLE (by omega) m)) =
          fun m : Fin (k.1 + 1) ↦ evalFinDerOperators Ψ (Fin.castLE (by omega) m) (z l 0) :=
        funext fun m ↦ hall (Fin.castLE (by omega) m)
      rw [harg, sub_self]

/-- Scaled `A-DerSol` operator family on `Fin r`: order `0` is `w ↦ Φ (w 0)` (`z₁ = Φ(z₀)`) and
order `k` (`k.1 ≥ 1`) is `aDerSolPsi p Φ Δt k.1`. -/
noncomputable def aDerSolFamily {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) (k : Fin r) (w : Fin (k.1 + 1) → E) : E :=
  if k.1 = 0 then Φ (w 0) else aDerSolPsi p Φ Δt k.1 w

/-- Recursive evaluation of `aDerSolFamily` agrees at every index `j : Fin (r + 1)` with
`scaledApproxTimeDeriv`. -/
theorem evalFinDerOperators_aDerSolFamily {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (Φ : E → E) (Δt : ℝ) (j : Fin (r + 1)) (y : E) :
    evalFinDerOperators (aDerSolFamily p Φ Δt) j y = scaledApproxTimeDeriv p Φ Δt j.1 y := by
  rcases j with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · let k : Fin r := ⟨n, by omega⟩
      change evalFinDerOperators (aDerSolFamily p Φ Δt) k.succ y =
        scaledApproxTimeDeriv p Φ Δt (n + 1) y
      rw [evalFinDerOperators_succ, aDerSolFamily]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [k]
      · have hk0 : k.1 ≠ 0 := hn0
        simp only [hk0, ↓reduceIte]
        exact aDerSolPsi_eq_scaledApproxTimeDeriv p Φ Δt (Nat.pos_of_ne_zero hn0) fun m ↦
          ih m.1 (Nat.lt_succ_of_le (Nat.le_of_lt_succ m.2)) (by omega)

/-- Multi-stage scaled `A-DerSol` residual `𝓕̃(z)` factoring `Δt` out of stage equation `0` and
coupling via `aDerSolFamily p Φ Δt`. -/
noncomputable def fsmdrkADerSolResidual {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) (Δt : ℝ) (yn : E)
    (z : Fin s → Fin (r + 1) → E) (l : Fin s) : Fin (r + 1) → E :=
  Fin.cons
    (z l 0 - (yn + Δt • ∑ k : Fin r, ∑ ν : Fin s, T.matrix k l ν • z ν k.succ))
    (fun k : Fin r ↦
      aDerSolFamily p Φ Δt k (fun m : Fin (k.1 + 1) ↦ z l (Fin.castLE (by omega) m)) - z l k.succ)

/-- Exact root equivalence between scaled `A-DerSol` and Direct AMDRK: for `Δt ≠ 0`,
`fsmdrkADerSolResidual p T Φ Δt yn z = 0` iff `fun l ↦ z l 0` solves the AMDRK stage equations and
`z l k.succ = scaledApproxTimeDeriv p Φ Δt (k.1 + 1) (z l 0)`. -/
theorem fsmdrkADerSolResidual_eq_zero_iff {r s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (T : ExtendedButcherTableau r s) (Φ : E → E) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (yn : E) (z : Fin s → Fin (r + 1) → E) :
    fsmdrkADerSolResidual p T Φ Δt yn z = 0 ↔
      T.IsStageSolution (fun k : Fin r ↦ approxTimeDeriv p Φ Δt (k.1 + 1)) Δt yn (fun l ↦ z l 0) ∧
        ∀ l : Fin s, ∀ k : Fin r,
          z l k.succ = scaledApproxTimeDeriv p Φ Δt (k.1 + 1) (z l 0) := by
  constructor
  · intro h0
    have hjets : ∀ l : Fin s, ∀ k : Fin r,
        z l k.succ = scaledApproxTimeDeriv p Φ Δt (k.1 + 1) (z l 0) := fun l k ↦ by
      have hsucc : ∀ m : Fin r, z l m.succ =
          aDerSolFamily p Φ Δt m (fun i : Fin (m.1 + 1) ↦ z l (Fin.castLE (by omega) i)) :=
        fun m ↦ by
          have hm := congrFun (congrFun h0 l) m.succ
          simp only [fsmdrkADerSolResidual, Fin.cons_succ, Pi.zero_apply, sub_eq_zero] at hm
          exact hm.symm
      rw [eq_evalFinDerOperators_of_forall_succ hsucc k.succ, evalFinDerOperators_aDerSolFamily,
        Fin.val_succ]
    refine ⟨ExtendedButcherTableau.isStageSolution_iff_forall.mpr fun l ↦ ?_, hjets⟩
    have hl0 := congrFun (congrFun h0 l) 0
    simp only [fsmdrkADerSolResidual, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at hl0
    rw [hl0, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hjets ν k, smul_comm Δt, smul_comm (Δt ^ (k.1 + 1)),
      smul_pow_approxTimeDeriv_eq_smul_scaled p Φ hΔt (Nat.succ_pos k.1) (z ν 0)]
  · rintro ⟨hstage, hjets⟩
    rw [ExtendedButcherTableau.isStageSolution_iff_forall] at hstage
    ext l j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [fsmdrkADerSolResidual, Fin.cons_zero, Pi.zero_apply, sub_eq_zero, ← hstage l]
      rw [Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hjets ν k, smul_comm Δt, smul_comm (Δt ^ (k.1 + 1)),
        smul_pow_approxTimeDeriv_eq_smul_scaled p Φ hΔt (Nat.succ_pos k.1) (z ν 0)]
    · simp only [fsmdrkADerSolResidual, Fin.cons_succ, Pi.zero_apply]
      have hall : ∀ i : Fin (r + 1),
          z l i = evalFinDerOperators (aDerSolFamily p Φ Δt) i (z l 0) :=
        Fin.cases (by simp) fun m ↦ by
          rw [hjets l m, evalFinDerOperators_aDerSolFamily, Fin.val_succ]
      have harg : (fun m : Fin (k.1 + 1) ↦ z l (Fin.castLE (by omega) m)) =
          fun m : Fin (k.1 + 1) ↦
            evalFinDerOperators (aDerSolFamily (r := r) p Φ Δt)
              (Fin.castLE (by omega) m) (z l 0) :=
        funext fun m ↦ hall (Fin.castLE (by omega) m)
      rw [harg, hall k.succ, evalFinDerOperators_succ, sub_self]

private lemma differentiable_aDerSolFamily {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) {Φ : E → E} (hΦ : Differentiable ℝ Φ) (Δt : ℝ) (k : Fin r) :
    Differentiable ℝ (aDerSolFamily p Φ Δt k) := by
  by_cases hk : k.1 = 0
  · have heq : aDerSolFamily (r := r) p Φ Δt k = fun w ↦ Φ (w 0) := by
      ext w; simp [aDerSolFamily, hk]
    rw [heq]
    exact hΦ.comp (differentiable_apply 0)
  · have heq : aDerSolFamily (r := r) p Φ Δt k = aDerSolPsi p Φ Δt k.1 := by
      ext w; simp [aDerSolFamily, hk]
    rw [heq]
    exact differentiable_aDerSolPsi p hΦ Δt k.1

/-- First-order differentiability of the multi-stage scaled `A-DerSol` residual `𝓕̃`: for any
differentiable vector field `Φ : E → E` (requiring zero second- or higher-order tensors `Φ''`),
`fsmdrkADerSolResidual p T Φ Δt yn` is differentiable on `Fin s → Fin (r + 1) → E`. -/
theorem differentiable_fsmdrkADerSolResidual {r s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (T : ExtendedButcherTableau r s) {Φ : E → E} (hΦ : Differentiable ℝ Φ)
    (Δt : ℝ) (yn : E) :
    Differentiable ℝ (fsmdrkADerSolResidual p T Φ Δt yn) := by
  let pStage : Fin s → (Fin s → Fin (r + 1) → E) →L[ℝ] (Fin (r + 1) → E) :=
    fun ν ↦ ContinuousLinearMap.proj (R := ℝ) ν
  let pJet : Fin (r + 1) → (Fin (r + 1) → E) →L[ℝ] E :=
    fun m ↦ ContinuousLinearMap.proj (R := ℝ) m
  rw [differentiable_pi]
  intro l
  rw [differentiable_pi]
  intro j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · change Differentiable ℝ fun z : Fin s → Fin (r + 1) → E ↦
      z l 0 - (yn + Δt • ∑ k : Fin r, ∑ ν : Fin s, T.matrix k l ν • z ν k.succ)
    refine ((pJet 0).comp (pStage l)).differentiable.sub ?_
    refine (differentiable_const yn).add (Differentiable.const_smul ?_ Δt)
    refine Differentiable.fun_sum fun k _ ↦ Differentiable.fun_sum fun ν _ ↦ ?_
    exact Differentiable.const_smul ((pJet k.succ).comp (pStage ν)).differentiable (T.matrix k l ν)
  · change Differentiable ℝ fun z : Fin s → Fin (r + 1) → E ↦
      aDerSolFamily p Φ Δt k (fun m : Fin (k.1 + 1) ↦ z l (Fin.castLE (by omega) m)) - z l k.succ
    refine ((differentiable_aDerSolFamily p hΦ Δt k).comp ?_).sub
      ((pJet k.succ).comp (pStage l)).differentiable
    rw [differentiable_pi]
    intro m
    exact ((pJet (Fin.castLE (by omega) m)).comp (pStage l)).differentiable

/-- Stage-to-stage `((r + 1) M) × ((r + 1) M)` Jacobian block `∂_{z^{n,ν}} 𝓕_l(z)` of a
stage-ordered multi-stage DerSol residual on `Fin M → ℝ`. -/
noncomputable def derSolStageJacobianBlock {s r M : ℕ}
    (F : (Fin s → Fin (r + 1) → Fin M → ℝ) → (Fin s → Fin (r + 1) → Fin M → ℝ))
    (z : Fin s → Fin (r + 1) → Fin M → ℝ) (l ν : Fin s) :
    Matrix (Fin (r + 1) × Fin M) (Fin (r + 1) × Fin M) ℝ :=
  Matrix.of fun ki mj ↦
    fderiv ℝ F z (Pi.single ν (Pi.single mj.1 (Pi.single mj.2 (1 : ℝ)))) l ki.1 ki.2

@[simp, grind =]
theorem derSolStageJacobianBlock_apply {s r M : ℕ}
    (F : (Fin s → Fin (r + 1) → Fin M → ℝ) → (Fin s → Fin (r + 1) → Fin M → ℝ))
    (z : Fin s → Fin (r + 1) → Fin M → ℝ) (l ν : Fin s) (ki mj : Fin (r + 1) × Fin M) :
    derSolStageJacobianBlock F z l ν ki mj =
      fderiv ℝ F z (Pi.single ν (Pi.single mj.1 (Pi.single mj.2 (1 : ℝ)))) l ki.1 ki.2 := rfl

/-- Assembled `(Fin s × Fin (r + 1) × Fin M)` block Jacobian matrix `𝓕'(z)` from stage blocks
`B`. -/
def fsmdrkDerSolBlockJacobian {s r M : ℕ}
    (B : Fin s → Fin s → Matrix (Fin (r + 1) × Fin M) (Fin (r + 1) × Fin M) ℝ) :
    Matrix (Fin s × Fin (r + 1) × Fin M) (Fin s × Fin (r + 1) × Fin M) ℝ :=
  Matrix.of fun lki νmj ↦ B lki.1 νmj.1 lki.2 νmj.2

@[simp, grind =]
theorem fsmdrkDerSolBlockJacobian_apply {s r M : ℕ}
    (B : Fin s → Fin s → Matrix (Fin (r + 1) × Fin M) (Fin (r + 1) × Fin M) ℝ)
    (l ν : Fin s) (ki mj : Fin (r + 1) × Fin M) :
    fsmdrkDerSolBlockJacobian B (l, ki) (ν, mj) = B l ν ki mj := rfl

/-- Matrix-vector product representation: multiplying `fsmdrkDerSolBlockJacobian` of
`derSolStageJacobianBlock F z` by the flattened stage-ordered perturbation vector `v` equals
the Fréchet derivative action `fderiv ℝ F z v l k i`. -/
theorem fsmdrkDerSolBlockJacobian_derSolStageJacobianBlock_mulVec {s r M : ℕ}
    {F : (Fin s → Fin (r + 1) → Fin M → ℝ) → (Fin s → Fin (r + 1) → Fin M → ℝ)}
    {z : Fin s → Fin (r + 1) → Fin M → ℝ} (hF : DifferentiableAt ℝ F z)
    (v : Fin s → Fin (r + 1) → Fin M → ℝ) (l : Fin s) (k : Fin (r + 1)) (i : Fin M) :
    (fsmdrkDerSolBlockJacobian (derSolStageJacobianBlock F z) *ᵥ
      (fun νmj : Fin s × Fin (r + 1) × Fin M ↦ v νmj.1 νmj.2.1 νmj.2.2)) (l, (k, i)) =
      fderiv ℝ F z v l k i := by
  obtain ⟨df, hdf⟩ := hF
  let singleStage : Fin s → (Fin (r + 1) → Fin M → ℝ) →ₗ[ℝ]
      (Fin s → Fin (r + 1) → Fin M → ℝ) :=
    LinearMap.single ℝ (fun _ : Fin s ↦ Fin (r + 1) → Fin M → ℝ)
  let singleJet : Fin (r + 1) → (Fin M → ℝ) →ₗ[ℝ] (Fin (r + 1) → Fin M → ℝ) :=
    LinearMap.single ℝ (fun _ : Fin (r + 1) ↦ Fin M → ℝ)
  have hv : v = ∑ ν : Fin s, ∑ m : Fin (r + 1), ∑ j : Fin M,
      v ν m j • Pi.single ν (Pi.single m (Pi.single j (1 : ℝ))) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    conv_lhs => rw [← Finset.univ_sum_single (v ν)]
    change singleStage ν (∑ m : Fin (r + 1), Pi.single m (v ν m)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [← Finset.univ_sum_single (v ν m)]
    change singleStage ν (singleJet m (∑ j : Fin M, Pi.single j (v ν m j))) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : Pi.single j (v ν m j) = v ν m j • Pi.single j (1 : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hj, map_smul, map_smul]
    rfl
  rw [hdf.fderiv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fsmdrkDerSolBlockJacobian_apply, derSolStageJacobianBlock_apply, hdf.fderiv, mul_comm]

/-- Column `ℓ¹` norm of `fsmdrkDerSolBlockJacobian B` decomposes into the sum of block column `ℓ¹`
norms down block-column `ν`. -/
theorem colL1Norm_fsmdrkDerSolBlockJacobian {s r M : ℕ}
    (B : Fin s → Fin s → Matrix (Fin (r + 1) × Fin M) (Fin (r + 1) × Fin M) ℝ)
    (ν : Fin s) (mj : Fin (r + 1) × Fin M) :
    Matrix.colL1Norm (fsmdrkDerSolBlockJacobian B) (ν, mj) =
      ∑ l : Fin s, Matrix.colL1Norm (B l ν) mj := by
  simp only [Matrix.colL1Norm_def, Fintype.sum_prod_type, fsmdrkDerSolBlockJacobian_apply]

/-- Block `ℓ¹` lower bound: every stage block `B l ν` satisfies
`‖B l ν‖₁ ≤ ‖fsmdrkDerSolBlockJacobian B‖₁`. -/
theorem maxColL1Norm_stageBlock_le_fsmdrkDerSolBlockJacobian {s r M : ℕ}
    (B : Fin s → Fin s → Matrix (Fin (r + 1) × Fin M) (Fin (r + 1) × Fin M) ℝ) (l ν : Fin s) :
    Matrix.maxColL1Norm (B l ν) ≤ Matrix.maxColL1Norm (fsmdrkDerSolBlockJacobian B) := by
  refine (Matrix.maxColL1Norm_le_iff _).mpr ⟨Matrix.maxColL1Norm_nonneg _, fun mj ↦ ?_⟩
  calc Matrix.colL1Norm (B l ν) mj
      ≤ ∑ l' : Fin s, Matrix.colL1Norm (B l' ν) mj :=
        Finset.single_le_sum (f := fun l' ↦ Matrix.colL1Norm (B l' ν) mj)
          (fun l' _ ↦ Matrix.colL1Norm_nonneg _ mj) (Finset.mem_univ l)
    _ = Matrix.colL1Norm (fsmdrkDerSolBlockJacobian B) (ν, mj) :=
        (colL1Norm_fsmdrkDerSolBlockJacobian B ν mj).symm
    _ ≤ Matrix.maxColL1Norm (fsmdrkDerSolBlockJacobian B) :=
        Matrix.colL1Norm_le_maxColL1Norm _ (ν, mj)

/-- Block-column `ℓ¹` upper bound: if `∑_l ‖B l ν‖₁ ≤ C` for every block-column `ν` (`0 ≤ C`),
then `‖fsmdrkDerSolBlockJacobian B‖₁ ≤ C`. -/
theorem maxColL1Norm_fsmdrkDerSolBlockJacobian_le_max_sum {s r M : ℕ}
    (B : Fin s → Fin s → Matrix (Fin (r + 1) × Fin M) (Fin (r + 1) × Fin M) ℝ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ ν : Fin s, (∑ l : Fin s, Matrix.maxColL1Norm (B l ν)) ≤ C) :
    Matrix.maxColL1Norm (fsmdrkDerSolBlockJacobian B) ≤ C := by
  refine (Matrix.maxColL1Norm_le_iff _).mpr ⟨hC0, fun ⟨ν, mj⟩ ↦ ?_⟩
  rw [colL1Norm_fsmdrkDerSolBlockJacobian]
  exact (Finset.sum_le_sum fun l _ ↦ Matrix.colL1Norm_le_maxColL1Norm (B l ν) mj).trans (hC ν)

/-- Total block `ℓ¹` sum upper bound:
`‖fsmdrkDerSolBlockJacobian B‖₁ ≤ ∑_l ∑_ν ‖B l ν‖₁`. -/
theorem maxColL1Norm_fsmdrkDerSolBlockJacobian_le_sum {s r M : ℕ}
    (B : Fin s → Fin s → Matrix (Fin (r + 1) × Fin M) (Fin (r + 1) × Fin M) ℝ) :
    Matrix.maxColL1Norm (fsmdrkDerSolBlockJacobian B) ≤
      ∑ l : Fin s, ∑ ν : Fin s, Matrix.maxColL1Norm (B l ν) := by
  refine maxColL1Norm_fsmdrkDerSolBlockJacobian_le_max_sum B
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Matrix.maxColL1Norm_nonneg _)
    fun ν ↦ Finset.sum_le_sum fun l _ ↦ ?_
  exact Finset.single_le_sum (f := fun ν' ↦ Matrix.maxColL1Norm (B l ν'))
    (fun _ _ ↦ Matrix.maxColL1Norm_nonneg _) (Finset.mem_univ ν)

/-- Unconditional block `ℓ¹`-norm lower bound for `derSolStageJacobianBlock`: every stage block
satisfies `‖∂_{z^{n,ν}} 𝓕_l(z)‖₁ ≤ ‖𝓕'(z)‖₁`. -/
theorem maxColL1Norm_derSolStageJacobianBlock_le {s r M : ℕ}
    (F : (Fin s → Fin (r + 1) → Fin M → ℝ) → (Fin s → Fin (r + 1) → Fin M → ℝ))
    (z : Fin s → Fin (r + 1) → Fin M → ℝ) (l ν : Fin s) :
    Matrix.maxColL1Norm (derSolStageJacobianBlock F z l ν) ≤
      Matrix.maxColL1Norm (fsmdrkDerSolBlockJacobian (derSolStageJacobianBlock F z)) :=
  maxColL1Norm_stageBlock_le_fsmdrkDerSolBlockJacobian (derSolStageJacobianBlock F z) l ν

/-- Unconditional block `ℓ¹`-norm upper bound for `derSolStageJacobianBlock`: the induced `ℓ¹` norm
of the full FSMDRK-DerSol Jacobian is bounded by the sum of all stage-block induced `ℓ¹` norms. -/
theorem maxColL1Norm_fsmdrkDerSolBlockJacobian_derSol_le_sum {s r M : ℕ}
    (F : (Fin s → Fin (r + 1) → Fin M → ℝ) → (Fin s → Fin (r + 1) → Fin M → ℝ))
    (z : Fin s → Fin (r + 1) → Fin M → ℝ) :
    Matrix.maxColL1Norm (fsmdrkDerSolBlockJacobian (derSolStageJacobianBlock F z)) ≤
      ∑ l : Fin s, ∑ ν : Fin s, Matrix.maxColL1Norm (derSolStageJacobianBlock F z l ν) :=
  maxColL1Norm_fsmdrkDerSolBlockJacobian_le_sum (derSolStageJacobianBlock F z)

/-- Exact cardinalities of the Newton linear-system unknown and residual index types across all
four MDRK implementation regimes: Direct DIMDRK (`M`), Direct FSMDRK (`s * M`), DerSol DIMDRK
(`(r + 1) * M`), and DerSol FSMDRK (`s * ((r + 1) * M) = (r + 1) * s * M`). -/
theorem figure1_system_dimensions (r s M : ℕ) :
    Fintype.card (Fin M) = M ∧
      Fintype.card (Fin s × Fin M) = s * M ∧
      Fintype.card (Fin (r + 1) × Fin M) = (r + 1) * M ∧
      Fintype.card (Fin s × Fin (r + 1) × Fin M) = s * ((r + 1) * M) ∧
      s * ((r + 1) * M) = (r + 1) * s * M := by
  refine ⟨Fintype.card_fin M, ?_, ?_, ?_, by ring⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

end MultiStageFSMDRKDerSol

end Papers.arxiv_2302_02882
