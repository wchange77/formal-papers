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

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Ideal Rigid Body Isospectral Lie--Poisson System (`arXiv:2112.13721`, Section 5.2)

Formalization of the ideal rigid body system from Section 5.2
(`numerics.tex`, lines 39--51):

1. Inverse-inertia operator `rigidBodyInvCLM`, its `so(3, ℝ)` membership and equivalence with
   `TauCeti.soThreeEquiv`, and Frobenius self-adjointness for symmetric inertia tensors.
2. Kinetic Hamiltonian `rigidBodyHamiltonian` and generator `rigidBodyB`, Fréchet derivative,
   gradient, and strict positivity for positive-definite inertia inverses.
3. Continuous conservation of energy, Casimir trace powers, squared Frobenius norm (angular
   momentum squared), and `so(3, ℝ)` invariance along Euler's Lax flow.
4. Concrete diagonal asymmetric inertia tensor `rigidBodyDiagInertiaInv` and non-axis-aligned
   witness `rigidBodyWitnessW0` proving non-vacuity.

## Main declarations

* `rigidBodyInvCLM`, `rigidBodyInvCLM_apply`, `rigidBodyInvCLM_mem_so`,
  `rigidBodyInvCLM_eq_soThreeEquiv`, `frobeniusRealInner_crossProductMatrix`,
  `frobeniusRealInner_rigidBodyInvCLM_symm`.
* `rigidBodyHamiltonian`, `rigidBodyHamiltonian_def`, `rigidBodyB`, `rigidBodyB_def`,
  `rigidBodyB_eq_neg`, `rigidBodyB_mem_so`, `hasFDerivAt_rigidBodyHamiltonian`,
  `hasGradientAt_rigidBodyHamiltonian`, `rigidBodyHamiltonian_pos_of_posDef`.
* `hasDerivAt_rigidBodyHamiltonian_eq_zero`, `hasDerivAt_rigidBody_trace_pow_eq_zero`,
  `hasDerivAt_rigidBody_norm_sq_eq_zero`, `neg_trace_sq_eq_norm_sq_of_mem_so`,
  `norm_sq_eq_two_dotProduct_of_mem_so`, `hasDerivAt_rigidBody_mem_so`.
* `rigidBodyDiagInertiaInv`, `rigidBodyDiagInertiaInv_def`,
  `rigidBodyDiagInertiaInv_transpose`, `rigidBodyDiagInertiaInv_posDef`, `rigidBodyWitnessW0`,
  `rigidBodyWitness_nontrivial`.

## Source correspondence

* `numerics.tex`: lines 39--51 (Euler equations for the ideal
  rigid body, $H(W) = \frac{1}{2} \langle \mathcal{I}^{-1} W, W \rangle$, angular momentum and
  eigenvalue conservation).

## Formalization notes

None for Section 5.2 itself (cf. `Papers.«arxiv-2112.13721».ErrataAlgebraic` for the general
reductive/step-size/right-trivialization errata).
-/

public section

namespace Papers.arxiv_2112_13721

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

section RigidBody

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

/-- Inverse-inertia operator `W ↦ (I⁻¹ *ᵥ w)̂` on `M₃(ℝ)` projecting `W` onto its skew-symmetric
part `(W - Wᵀ) / 2` before multiplying by `I_inv` and applying `TauCeti.crossProductMatrix ℝ`. -/
noncomputable def rigidBodyInvCLM (I_inv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦
        TauCeti.crossProductMatrix ℝ
          (I_inv *ᵥ ![(W 2 1 - W 1 2) / 2, (W 0 2 - W 2 0) / 2, (W 1 0 - W 0 1) / 2])
      map_add' := fun U V ↦ by
        have hvec :
            ![((U + V) 2 1 - (U + V) 1 2) / 2, ((U + V) 0 2 - (U + V) 2 0) / 2,
              ((U + V) 1 0 - (U + V) 0 1) / 2] =
            ![(U 2 1 - U 1 2) / 2, (U 0 2 - U 2 0) / 2, (U 1 0 - U 0 1) / 2] +
            ![(V 2 1 - V 1 2) / 2, (V 0 2 - V 2 0) / 2, (V 1 0 - V 0 1) / 2] := by
          ext i; fin_cases i <;> (simp; ring)
        rw [hvec, Matrix.mulVec_add, map_add]
      map_smul' := fun r W ↦ by
        have hvec :
            ![((r • W) 2 1 - (r • W) 1 2) / 2, ((r • W) 0 2 - (r • W) 2 0) / 2,
              ((r • W) 1 0 - (r • W) 0 1) / 2] =
            r • ![(W 2 1 - W 1 2) / 2, (W 0 2 - W 2 0) / 2, (W 1 0 - W 0 1) / 2] := by
          ext i; fin_cases i <;> (simp; ring)
        rw [hvec, Matrix.mulVec_smul, map_smul, RingHom.id_apply] }

/-- Evaluation formula for `rigidBodyInvCLM`. -/
@[simp, grind =]
theorem rigidBodyInvCLM_apply (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidBodyInvCLM I_inv W =
      TauCeti.crossProductMatrix ℝ
        (I_inv *ᵥ ![(W 2 1 - W 1 2) / 2, (W 0 2 - W 2 0) / 2, (W 1 0 - W 0 1) / 2]) := by rfl

/-- `rigidBodyInvCLM I_inv W` always belongs to `so(3, ℝ)`. -/
theorem rigidBodyInvCLM_mem_so (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidBodyInvCLM I_inv W ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  TauCeti.crossProductMatrix_mem_so _

/-- On `W ∈ so(3, ℝ)`, `rigidBodyInvCLM I_inv W` agrees with `TauCeti.soThreeEquiv`. -/
theorem rigidBodyInvCLM_eq_soThreeEquiv (I_inv : Matrix (Fin 3) (Fin 3) ℝ)
    {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : W ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    rigidBodyInvCLM I_inv W =
      TauCeti.soThreeEquiv ℝ (I_inv *ᵥ (TauCeti.soThreeEquiv ℝ).symm ⟨W, hW⟩) := by
  have hsym : Wᵀ = -W := (LieAlgebra.Orthogonal.mem_so _ _ _).mp hW
  have h12 : W 1 2 = -W 2 1 := congrFun (congrFun hsym 2) 1
  have h20 : W 2 0 = -W 0 2 := congrFun (congrFun hsym 0) 2
  have h01 : W 0 1 = -W 1 0 := congrFun (congrFun hsym 1) 0
  have hvec : ![(W 2 1 - W 1 2) / 2, (W 0 2 - W 2 0) / 2, (W 1 0 - W 0 1) / 2] =
      (TauCeti.soThreeEquiv ℝ).symm ⟨W, hW⟩ := by
    rw [TauCeti.soThreeEquiv_symm_apply]; ext i; fin_cases i
    · dsimp; rw [h12]; ring
    · dsimp; rw [h20]; ring
    · dsimp; rw [h01]; ring
  rw [rigidBodyInvCLM_apply, hvec, TauCeti.coe_soThreeEquiv]

private lemma frobeniusRealInner_crossProductMatrix_left (u : Fin 3 → ℝ)
    (V : Matrix (Fin 3) (Fin 3) ℝ) :
    inner ℝ (TauCeti.crossProductMatrix ℝ u) V =
      2 * (u ⬝ᵥ ![(V 2 1 - V 1 2) / 2, (V 0 2 - V 2 0) / 2, (V 1 0 - V 0 1) / 2]) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, TauCeti.crossProductMatrix_apply]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, dotProduct]
  ring

/-- Real Frobenius inner product of two hat-map matrices: `⟪û, v̂⟫_ℝ = 2 * (u ⬝ᵥ v)`. -/
theorem frobeniusRealInner_crossProductMatrix (u v : Fin 3 → ℝ) :
    inner ℝ (TauCeti.crossProductMatrix ℝ u) (TauCeti.crossProductMatrix ℝ v) = 2 * (u ⬝ᵥ v) := by
  rw [frobeniusRealInner_crossProductMatrix_left]
  have hv : ![(TauCeti.crossProductMatrix ℝ v 2 1 - TauCeti.crossProductMatrix ℝ v 1 2) / 2,
      (TauCeti.crossProductMatrix ℝ v 0 2 - TauCeti.crossProductMatrix ℝ v 2 0) / 2,
      (TauCeti.crossProductMatrix ℝ v 1 0 - TauCeti.crossProductMatrix ℝ v 0 1) / 2] = v := by
    rw [TauCeti.crossProductMatrix_apply]; ext i; fin_cases i <;> simp
  rw [hv]

/-- For symmetric `I_inv` (`I_invᵀ = I_inv`), `rigidBodyInvCLM I_inv` is self-adjoint on
`M₃(ℝ)` with respect to the real Frobenius inner product. -/
theorem frobeniusRealInner_rigidBodyInvCLM_symm {I_inv : Matrix (Fin 3) (Fin 3) ℝ}
    (hI : I_invᵀ = I_inv) (U V : Matrix (Fin 3) (Fin 3) ℝ) :
    inner ℝ (rigidBodyInvCLM I_inv U) V = inner ℝ U (rigidBodyInvCLM I_inv V) := by
  let u : Fin 3 → ℝ := ![(U 2 1 - U 1 2) / 2, (U 0 2 - U 2 0) / 2, (U 1 0 - U 0 1) / 2]
  let v : Fin 3 → ℝ := ![(V 2 1 - V 1 2) / 2, (V 0 2 - V 2 0) / 2, (V 1 0 - V 0 1) / 2]
  change inner ℝ (TauCeti.crossProductMatrix ℝ (I_inv *ᵥ u)) V =
    inner ℝ U (TauCeti.crossProductMatrix ℝ (I_inv *ᵥ v))
  rw [frobeniusRealInner_crossProductMatrix_left]; nth_rw 1 [real_inner_comm]
  rw [frobeniusRealInner_crossProductMatrix_left,
    show (I_inv *ᵥ u) ⬝ᵥ v = (I_inv *ᵥ v) ⬝ᵥ u by
      rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, hI]]

/-- Ideal rigid-body kinetic Hamiltonian `H(W) = (1 / 2) * ⟪I⁻¹ W, W⟫_ℝ` (`numerics.tex:46`). -/
noncomputable def rigidBodyHamiltonian (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (rigidBodyInvCLM I_inv W) W

/-- Definitional unfolding of `rigidBodyHamiltonian`. -/
theorem rigidBodyHamiltonian_def (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidBodyHamiltonian I_inv W = (1 / 2 : ℝ) * inner ℝ (rigidBodyInvCLM I_inv W) W := by rfl

/-- Ideal rigid-body Lie--Poisson generator `B(W) = (∇H(W))ᴴ` (`numerics.tex:44`). -/
noncomputable def rigidBodyB (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (rigidBodyInvCLM I_inv W)ᴴ

/-- Definitional unfolding of `rigidBodyB`. -/
theorem rigidBodyB_def (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidBodyB I_inv W = (rigidBodyInvCLM I_inv W)ᴴ := by rfl

/-- `rigidBodyB I_inv W = -rigidBodyInvCLM I_inv W`. -/
theorem rigidBodyB_eq_neg (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidBodyB I_inv W = -rigidBodyInvCLM I_inv W := by
  rw [rigidBodyB_def, conjTransposeRealEqTranspose]
  exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp (rigidBodyInvCLM_mem_so I_inv W)

/-- `rigidBodyB I_inv W` lies in `so(3, ℝ)`. -/
theorem rigidBodyB_mem_so (I_inv W : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidBodyB I_inv W ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [rigidBodyB_eq_neg]
  exact (LieAlgebra.Orthogonal.so (Fin 3) ℝ).neg_mem (rigidBodyInvCLM_mem_so I_inv W)

/-- Exact Fréchet derivative of `rigidBodyHamiltonian I_inv` when `I_invᵀ = I_inv`. -/
theorem hasFDerivAt_rigidBodyHamiltonian {I_inv : Matrix (Fin 3) (Fin 3) ℝ} (hI : I_invᵀ = I_inv)
    (W : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (rigidBodyHamiltonian I_inv) (frobeniusRealDualCLM (rigidBodyInvCLM I_inv W)) W :=
  hasFDerivAt_quadraticForm (rigidBodyInvCLM I_inv) (frobeniusRealInner_rigidBodyInvCLM_symm hI) W

/-- Exact Frobenius gradient of `rigidBodyHamiltonian I_inv` when `I_invᵀ = I_inv`. -/
theorem hasGradientAt_rigidBodyHamiltonian {I_inv : Matrix (Fin 3) (Fin 3) ℝ} (hI : I_invᵀ = I_inv)
    (W : Matrix (Fin 3) (Fin 3) ℝ) :
    HasGradientAt (rigidBodyHamiltonian I_inv) (rigidBodyInvCLM I_inv W) W :=
  hasGradientAt_quadraticForm (rigidBodyInvCLM I_inv) (frobeniusRealInner_rigidBodyInvCLM_symm hI) W

/-- Positivity of `rigidBodyHamiltonian I_inv W` for positive-definite `I_inv` and nonzero
`W ∈ so(3, ℝ)`. -/
theorem rigidBodyHamiltonian_pos_of_posDef {I_inv : Matrix (Fin 3) (Fin 3) ℝ} (hI : I_inv.PosDef)
    {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : W ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) (hWne : W ≠ 0) :
    0 < rigidBodyHamiltonian I_inv W := by
  let m : Fin 3 → ℝ := (TauCeti.soThreeEquiv ℝ).symm ⟨W, hW⟩
  have hm_eq : (TauCeti.soThreeEquiv ℝ m : Matrix (Fin 3) (Fin 3) ℝ) = W :=
    congrArg Subtype.val ((TauCeti.soThreeEquiv ℝ).apply_symm_apply ⟨W, hW⟩)
  have hm_ne : m ≠ 0 := fun hm0 ↦ hWne (by rw [← hm_eq, hm0, map_zero]; rfl)
  have hW_hat : W = TauCeti.crossProductMatrix ℝ m := by rw [← hm_eq, TauCeti.coe_soThreeEquiv]
  have hI_hat : rigidBodyInvCLM I_inv W = TauCeti.crossProductMatrix ℝ (I_inv *ᵥ m) := by
    rw [rigidBodyInvCLM_eq_soThreeEquiv I_inv hW, TauCeti.coe_soThreeEquiv]
  have hham : rigidBodyHamiltonian I_inv W = m ⬝ᵥ (I_inv *ᵥ m) := by
    rw [rigidBodyHamiltonian_def, hI_hat]; conv_lhs => rw [hW_hat]
    rw [frobeniusRealInner_crossProductMatrix, dotProduct_comm (I_inv *ᵥ m) m]; ring
  rw [hham]; simpa using hI.dotProduct_mulVec_pos hm_ne

/-- Continuous energy conservation along `W'(t) = [rigidBodyB I_inv (W t), W t]`. -/
theorem hasDerivAt_rigidBodyHamiltonian_eq_zero {I_inv : Matrix (Fin 3) (Fin 3) ℝ}
    (hI : I_invᵀ = I_inv) {W : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hW : HasDerivAt W ⁅rigidBodyB I_inv (W t), W t⁆ t) :
    HasDerivAt (fun s ↦ rigidBodyHamiltonian I_inv (W s)) 0 t := by
  refine ((hasFDerivAt_rigidBodyHamiltonian hI (W t)).comp_hasDerivAt t hW).congr_deriv ?_
  rw [frobeniusRealDualCLM_apply, rigidBodyB_def]
  exact inner_lie_conjTranspose_self (rigidBodyInvCLM I_inv (W t)) (W t)

/-- Continuous Casimir conservation `d/dt tr(W(t)^k) = 0` along the rigid-body flow. -/
theorem hasDerivAt_rigidBody_trace_pow_eq_zero {I_inv : Matrix (Fin 3) (Fin 3) ℝ}
    {W : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hW : HasDerivAt W ⁅rigidBodyB I_inv (W t), W t⁆ t) (k : ℕ) :
    HasDerivAt (fun s ↦ (W s ^ k).trace) 0 t :=
  Matrix.hasDerivAt_trace_pow_eq_zero_of_bracket hW k

/-- Continuous squared-norm conservation `d/dt ‖W(t)‖^2 = 0` along the rigid-body flow. -/
theorem hasDerivAt_rigidBody_norm_sq_eq_zero {I_inv : Matrix (Fin 3) (Fin 3) ℝ}
    {W : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hW : HasDerivAt W ⁅rigidBodyB I_inv (W t), W t⁆ t) :
    HasDerivAt (fun s ↦ ‖W s‖ ^ 2) 0 t := by
  have hB : (rigidBodyB I_inv (W t))ᴴ = -rigidBodyB I_inv (W t) := by
    rw [conjTransposeRealEqTranspose]
    exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp (rigidBodyB_mem_so I_inv (W t))
  exact hasDerivAt_norm_sq_eq_zero_of_skewHermitian_flow hB hW

/-- For `W ∈ so(3, ℝ)`, `-(W^2).trace = ‖W‖^2`. -/
theorem neg_trace_sq_eq_norm_sq_of_mem_so {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hW : W ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) : -(W ^ 2).trace = ‖W‖ ^ 2 := by
  have hsym : Wᴴ = -W := by
    rw [conjTransposeRealEqTranspose]; exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp hW
  rw [← real_inner_self_eq_norm_sq, Matrix.frobeniusRealInner_eq_trace, RCLike.re_to_real, hsym,
    Matrix.neg_mul, Matrix.trace_neg, pow_two]

/-- For `W ∈ so(3, ℝ)`, `‖W‖^2 = 2 * (m ⬝ᵥ m)` for the axial angular-momentum vector `m`. -/
theorem norm_sq_eq_two_dotProduct_of_mem_so {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hW : W ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    let m : Fin 3 → ℝ := (TauCeti.soThreeEquiv ℝ).symm ⟨W, hW⟩
    ‖W‖ ^ 2 = 2 * (m ⬝ᵥ m) := by
  intro m
  have hm_eq : W = TauCeti.crossProductMatrix ℝ m := by
    have h := congrArg Subtype.val ((TauCeti.soThreeEquiv ℝ).apply_symm_apply ⟨W, hW⟩)
    rw [TauCeti.coe_soThreeEquiv] at h; exact h.symm
  rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [hm_eq]
  exact frobeniusRealInner_crossProductMatrix m m

/-- Global solutions to `W'(t) = [rigidBodyB I_inv (W t), W t]` preserve `so(3, ℝ)`. -/
theorem hasDerivAt_rigidBody_mem_so {I_inv : Matrix (Fin 3) (Fin 3) ℝ}
    {W : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hW : ∀ s, HasDerivAt W ⁅rigidBodyB I_inv (W s), W s⁆ s)
    {t₀ : ℝ} (ht₀ : W t₀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) (t : ℝ) :
    W t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so, ← conjTransposeRealEqTranspose]
  refine skewHermitian_const_along_flow (fun s ↦ rigidBodyB I_inv (W s)) (fun s ↦ ?_) hW
    (t₀ := t₀) ?_ t
  · rw [conjTransposeRealEqTranspose]
    exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp (rigidBodyB_mem_so I_inv (W s))
  · rw [conjTransposeRealEqTranspose]
    exact (LieAlgebra.Orthogonal.mem_so _ _ _).mp ht₀

/-- Concrete diagonal asymmetric inverse-inertia tensor `diag(1, 1/2, 1/3)`. -/
noncomputable def rigidBodyDiagInertiaInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1 / 2, 1 / 3]

/-- Definitional unfolding of `rigidBodyDiagInertiaInv`. -/
theorem rigidBodyDiagInertiaInv_def :
    rigidBodyDiagInertiaInv = Matrix.diagonal ![1, 1 / 2, 1 / 3] := by rfl

/-- `rigidBodyDiagInertiaInv` is symmetric. -/
theorem rigidBodyDiagInertiaInv_transpose :
    rigidBodyDiagInertiaInvᵀ = rigidBodyDiagInertiaInv := by
  rw [rigidBodyDiagInertiaInv_def, Matrix.diagonal_transpose]

/-- `rigidBodyDiagInertiaInv` is positive definite. -/
theorem rigidBodyDiagInertiaInv_posDef : rigidBodyDiagInertiaInv.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr rigidBodyDiagInertiaInv_transpose) fun x hx ↦ ?_
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (funext fun i ↦ by fin_cases i <;> tauto)
  have hpos : 0 < x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 3 : ℝ) * x 2 ^ 2 := by
    rcases hx_ne with h | h | h <;>
      nlinarith [sq_pos_iff.mpr h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  simp only [star_trivial, rigidBodyDiagInertiaInv_def, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, Fin.ext_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  convert hpos using 1; norm_num; ring

/-- Non-axis-aligned angular-momentum witness `(1, 1, 0)^ ∈ so(3, ℝ)`. -/
def rigidBodyWitnessW0 : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ ![1, 1, 0]

/-- Definitional unfolding of `rigidBodyWitnessW0`. -/
theorem rigidBodyWitnessW0_def :
    rigidBodyWitnessW0 = TauCeti.crossProductMatrix ℝ ![1, 1, 0] := by rfl

/-- Non-vacuousness witness for the rigid-body Lie--Poisson system. -/
theorem rigidBodyWitness_nontrivial :
    rigidBodyWitnessW0 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
      rigidBodyWitnessW0 ≠ 0 ∧
      0 < rigidBodyHamiltonian rigidBodyDiagInertiaInv rigidBodyWitnessW0 ∧
      ⁅rigidBodyB rigidBodyDiagInertiaInv rigidBodyWitnessW0, rigidBodyWitnessW0⁆ ≠ 0 := by
  have hmem : rigidBodyWitnessW0 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
    rw [rigidBodyWitnessW0_def]; exact TauCeti.crossProductMatrix_mem_so _
  have hne : rigidBodyWitnessW0 ≠ 0 := by
    intro h0; have h21 := congrFun (congrFun h0 2) 1
    rw [rigidBodyWitnessW0_def, TauCeti.crossProductMatrix_apply] at h21; simp at h21
  have hpos := rigidBodyHamiltonian_pos_of_posDef rigidBodyDiagInertiaInv_posDef hmem hne
  have hbr : ⁅rigidBodyB rigidBodyDiagInertiaInv rigidBodyWitnessW0, rigidBodyWitnessW0⁆ ≠ 0 := by
    have hsym : (TauCeti.soThreeEquiv ℝ).symm ⟨rigidBodyWitnessW0, hmem⟩ = ![1, 1, 0] := by
      have heq : (⟨rigidBodyWitnessW0, hmem⟩ : LieAlgebra.Orthogonal.so (Fin 3) ℝ) =
          TauCeti.soThreeEquiv ℝ ![1, 1, 0] :=
        Subtype.ext (rigidBodyWitnessW0_def.trans
          (TauCeti.coe_soThreeEquiv (R := ℝ) ![1, 1, 0]).symm)
      rw [heq, LinearEquiv.symm_apply_apply]
    have hB_eq : rigidBodyB rigidBodyDiagInertiaInv rigidBodyWitnessW0 =
        TauCeti.crossProductMatrix ℝ (-(rigidBodyDiagInertiaInv *ᵥ ![1, 1, 0])) := by
      rw [rigidBodyB_eq_neg, rigidBodyInvCLM_eq_soThreeEquiv _ hmem, hsym,
        TauCeti.coe_soThreeEquiv, ← map_neg]
    have hcross : ⁅rigidBodyB rigidBodyDiagInertiaInv rigidBodyWitnessW0, rigidBodyWitnessW0⁆ =
        TauCeti.crossProductMatrix ℝ (-(rigidBodyDiagInertiaInv *ᵥ ![1, 1, 0]) ⨯₃ ![1, 1, 0]) := by
      rw [hB_eq]; conv_lhs => rw [rigidBodyWitnessW0_def]
      exact (TauCeti.crossProductMatrix_cross _ _).symm
    intro h0; have h10 := congrFun (congrFun h0 1) 0
    rw [hcross, TauCeti.crossProductMatrix_apply] at h10
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      cross_apply, Pi.neg_apply, Matrix.mulVec, rigidBodyDiagInertiaInv_def, Matrix.diagonal_apply,
      dotProduct, Fin.sum_univ_three] at h10
    norm_num at h10
  exact ⟨hmem, hne, hpos, hbr⟩

end RigidBody

end Papers.arxiv_2112_13721

end
