module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dingling Yao, Adeel Pervez, Dan
   Alistarh, Francesco Locatello, "Scalable Mechanistic Neural Networks for Differential
   Equations and Machine Learning", arXiv:2410.06074 (v1), https://arxiv.org/abs/2410.06074v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2410_06074.BlockTridiagSolver

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Analytic Backward Pass Gradients and Training/Testing Algorithms (`arXiv:2410.06074v1`)

Formalization of the analytic backward pass for the block-tridiagonal linear solver and the
training/testing procedures for Scalable Mechanistic Neural Networks (S-MNN) under standard Lean
axioms:

1. **Analytic matrix inverse and linear solve differentiation** (Appendix A.3):
   * `isOpen_isUnit_matrix`: openness of the invertible matrix locus `{X | IsUnit X}`.
   * `hasFDerivAt_inv_mulVec_rhs`, `fderiv_inv_mulVec_rhs_apply`: Fréchet derivative of
     `β ↦ M⁻¹ *ᵥ β` is `dβ ↦ M⁻¹ *ᵥ dβ`.
   * `invMulVecMatDeriv`, `hasFDerivAt_inv_mulVec_mat`, `fderiv_inv_mulVec_mat_apply`: Fréchet
     derivative of `X ↦ X⁻¹ *ᵥ β` at invertible `M` is `dM ↦ -(M⁻¹ *ᵥ (dM *ᵥ (M⁻¹ *ᵥ β)))`
     via `hasFDerivAt_ringInverse` and `Matrix.nonsing_inv_eq_ringInverse`.
   * `gradBeta_eq` and `gradMat_eq`: chain-rule gradient formulas `∂ℓ/∂β = M⁻¹ (∂ℓ/∂y)` and
     `∂ℓ/∂M = -(∂ℓ/∂β) yᵀ` for symmetric invertible `M`.
2. **Algorithm 2 `SolverBackwardPass`**:
   * `solverBackwardPass`: computes `gradBeta = substituteVec L_blk P_blk gradY`, diagonal block
     adjoints `gradM_blk t = -(gradBeta_t y_tᵀ)`, and subdiagonal block adjoints
     `gradN_blk t = -(gradBeta_{t+1} y_tᵀ) - y_{t+1} gradBeta_tᵀ`.
   * `solverBackwardPass_gradBeta_eq`: proves `gradBeta = M⁻¹ *ᵥ gradY` under `PosDef`.
   * `solverBackwardPass_blockAdjoints_eq` and `gradBlockTridiag_eq`: proves that the blockwise
     Frobenius inner product against `(dM_blk, dN_blk)` equals the full matrix Frobenius inner
     product against `blockTridiag dM_blk dN_blk` and matches the chain-rule directional
     derivative of `ℓ((blockTridiag M' N')⁻¹ *ᵥ β)`.
3. **Training and Testing Procedures** (Algorithms 5 and 6):
   * `smnnBatchEval`, `smnnTestDataset`, `systemAdjointCLM`, and `smnnTrainStep`.
   * `smnnTrainStep_forward_eq_test` and `smnnTrainStep_solves_and_differentiates`: proves
     forward evaluation equivalence with testing, exact forward/backward linear solves, and
     end-to-end chain-rule differentiation through the block-tridiagonal linear solver.

## Main declarations

* `isOpen_isUnit_matrix`, `hasFDerivAt_inv_mulVec_rhs`, `fderiv_inv_mulVec_rhs_apply`,
  `invMulVecMatDeriv`, `hasFDerivAt_inv_mulVec_mat`, `fderiv_inv_mulVec_mat_apply`,
  `gradBeta_eq`, `gradMat_eq`.
* `solverBackwardPass`, `solverBackwardPass_gradBeta_eq`, `solverBackwardPass_blockAdjoints_eq`,
  `gradBlockTridiag_eq`.
* `smnnBatchEval`, `smnnTestDataset`, `systemAdjointCLM`, `smnnTrainStep`,
  `smnnTrainStep_forward_eq_test`, `smnnTrainStep_solves_and_differentiates`.

## Source correspondence

Corresponds to `arXiv:2410.06074v1` (`main.tex`):
* Section 3.2: `gradBeta_eq`,
  `gradMat_eq`, `solverBackwardPass`, `solverBackwardPass_gradBeta_eq`,
  `solverBackwardPass_blockAdjoints_eq`.
* Appendix A.3: `hasFDerivAt_inv_mulVec_rhs`,
  `hasFDerivAt_inv_mulVec_mat`, `gradBeta_eq`, `gradMat_eq`.
* Appendix A.4:
  `smnnBatchEval`, `smnnTestDataset`, `smnnTrainStep`, `smnnTrainStep_forward_eq_test`,
  `smnnTrainStep_solves_and_differentiates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_06074

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Analytic Matrix Inverse and Linear Solve Differentiation -/

section InverseDiff

private noncomputable def mulVecRightCLM {m n : Type*} [Fintype m] [Fintype n]
    (v : n → ℝ) : Matrix m n ℝ →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A *ᵥ v
      map_add' := fun A B ↦ Matrix.add_mulVec A B v
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A v }

/-- The set of invertible real `n × n` matrices is open. -/
theorem isOpen_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen {X : Matrix n n ℝ | IsUnit X} := by
  have hset : {X : Matrix n n ℝ | IsUnit X} = Matrix.det ⁻¹' {c : ℝ | c ≠ 0} := by
    ext X
    simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [hset]
  exact isOpen_ne.preimage (Continuous.matrix_det continuous_id)

/-- For an invertible matrix `M`, `M⁻¹ *ᵥ β` solves `M *ᵥ y = β` and the map `β ↦ M⁻¹ *ᵥ β` has
Fréchet derivative `dβ ↦ M⁻¹ *ᵥ dβ` at `β`. -/
theorem hasFDerivAt_inv_mulVec_rhs {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (β : n → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ β) = β ∧
      HasFDerivAt (fun β' : n → ℝ ↦ M⁻¹ *ᵥ β')
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M⁻¹)) β :=
  ⟨by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mulVec],
   (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M⁻¹)).hasFDerivAt⟩

/-- Evaluation of `fderiv ℝ (fun β' ↦ M⁻¹ *ᵥ β') β dβ` as `M⁻¹ *ᵥ dβ` for invertible `M`. -/
theorem fderiv_inv_mulVec_rhs_apply {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (β dβ : n → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ dβ) = dβ ∧
      fderiv ℝ (fun β' : n → ℝ ↦ M⁻¹ *ᵥ β') β dβ = M⁻¹ *ᵥ dβ :=
  ⟨(hasFDerivAt_inv_mulVec_rhs hM dβ).1,
   by rw [(hasFDerivAt_inv_mulVec_rhs hM β).2.fderiv]; rfl⟩

/-- Continuous linear map `dM ↦ -(M⁻¹ *ᵥ (dM *ᵥ (M⁻¹ *ᵥ β)))` representing the Fréchet derivative
of `X ↦ X⁻¹ *ᵥ β` at `M`. -/
@[expose] noncomputable def invMulVecMatDeriv {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (β : n → ℝ) : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dM ↦ -(M⁻¹ *ᵥ (dM *ᵥ (M⁻¹ *ᵥ β)))
      map_add' := fun A B ↦ by
        rw [Matrix.add_mulVec, Matrix.mulVec_add, neg_add]
      map_smul' := fun c A ↦ by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, RingHom.id_apply, smul_neg] }

/-- Evaluation of `invMulVecMatDeriv M β dM`. -/
@[simp]
theorem invMulVecMatDeriv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (β : n → ℝ) (dM : Matrix n n ℝ) :
    invMulVecMatDeriv M β dM = -(M⁻¹ *ᵥ (dM *ᵥ (M⁻¹ *ᵥ β))) :=
  rfl

/-- For an invertible matrix `M` and right-hand side `β`, `X ↦ X⁻¹ *ᵥ β` has Fréchet derivative
`dM ↦ -(M⁻¹ *ᵥ (dM *ᵥ (M⁻¹ *ᵥ β)))` at `M`. -/
theorem hasFDerivAt_inv_mulVec_mat {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (β : n → ℝ) :
    HasFDerivAt (fun X : Matrix n n ℝ ↦ X⁻¹ *ᵥ β) (invMulVecMatDeriv M β) M := by
  rcases hM with ⟨u, rfl⟩
  have hinv_unit : (↑u⁻¹ : Matrix n n ℝ) = (u : Matrix n n ℝ)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  have hinv :
      HasFDerivAt (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹))
        (u : Matrix n n ℝ) :=
    hasFDerivAt_ringInverse u
  have hcomp :
      HasFDerivAt ((mulVecRightCLM β) ∘ Ring.inverse)
        ((mulVecRightCLM β).comp
          (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)))
        (u : Matrix n n ℝ) :=
    (mulVecRightCLM β).hasFDerivAt.comp (u : Matrix n n ℝ) hinv
  have hfun : ((mulVecRightCLM β) ∘ Ring.inverse) =
      (fun X : Matrix n n ℝ ↦ X⁻¹ *ᵥ β) := by
    funext X
    change Ring.inverse X *ᵥ β = X⁻¹ *ᵥ β
    rw [Matrix.nonsing_inv_eq_ringInverse]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dM ↦ ?_
  change (-((↑u⁻¹ : Matrix n n ℝ) * dM * (↑u⁻¹ : Matrix n n ℝ))) *ᵥ β =
    invMulVecMatDeriv (u : Matrix n n ℝ) β dM
  rw [hinv_unit, invMulVecMatDeriv_apply, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- Evaluation of `fderiv ℝ (fun X ↦ X⁻¹ *ᵥ β) M dM` as `-(M⁻¹ *ᵥ (dM *ᵥ (M⁻¹ *ᵥ β)))`. -/
theorem fderiv_inv_mulVec_mat_apply {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (β : n → ℝ) (dM : Matrix n n ℝ) :
    fderiv ℝ (fun X : Matrix n n ℝ ↦ X⁻¹ *ᵥ β) M dM = -(M⁻¹ *ᵥ (dM *ᵥ (M⁻¹ *ᵥ β))) := by
  rw [(hasFDerivAt_inv_mulVec_mat hM β).fderiv, invMulVecMatDeriv_apply]

/-- Frobenius inner product identity `trace ((-(u ⊗ v))ᵀ * D) = -(u ⬝ᵥ (D *ᵥ v))`. -/
theorem trace_transpose_neg_vecMulVec_mul {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (v : n → ℝ) (D : Matrix m n ℝ) :
    Matrix.trace ((-(Matrix.vecMulVec u v))ᵀ * D) = -(u ⬝ᵥ (D *ᵥ v)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.neg_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Gradient with respect to `β`** (`eq:gradients_m_and_beta`): for symmetric invertible `M`
and differentiable scalar loss `ℓ` with gradient `g_y` at `y = M⁻¹ *ᵥ β`, `M *ᵥ g_β = g_y` and
the gradient `g_β = M⁻¹ *ᵥ g_y` satisfies `fderiv ℝ (fun β' ↦ ℓ (M⁻¹ *ᵥ β')) β dβ = g_β ⬝ᵥ dβ`. -/
theorem gradBeta_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (hSymm : M.IsSymm)
    (β : n → ℝ) {ℓ : (n → ℝ) → ℝ} {g_y : n → ℝ}
    (hℓ : DifferentiableAt ℝ ℓ (M⁻¹ *ᵥ β))
    (hg_y : ∀ dy : n → ℝ, fderiv ℝ ℓ (M⁻¹ *ᵥ β) dy = g_y ⬝ᵥ dy)
    (dβ : n → ℝ) :
    let g_β : n → ℝ := M⁻¹ *ᵥ g_y
    M *ᵥ g_β = g_y ∧
      fderiv ℝ (fun β' : n → ℝ ↦ ℓ (M⁻¹ *ᵥ β')) β dβ = g_β ⬝ᵥ dβ := by
  intro g_β
  refine ⟨(hasFDerivAt_inv_mulVec_rhs hM g_y).1, ?_⟩
  have hcomp : HasFDerivAt (fun β' : n → ℝ ↦ ℓ (M⁻¹ *ᵥ β'))
      ((fderiv ℝ ℓ (M⁻¹ *ᵥ β)).comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M⁻¹))) β :=
    hℓ.hasFDerivAt.comp β (hasFDerivAt_inv_mulVec_rhs hM β).2
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ ℓ (M⁻¹ *ᵥ β) (M⁻¹ *ᵥ dβ) = g_β ⬝ᵥ dβ
  rw [hg_y (M⁻¹ *ᵥ dβ), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_nonsing_inv, hSymm.eq]

/-- **Gradient with respect to `M`** (`eq:gradients_m_and_beta`): for symmetric invertible `M`
and differentiable scalar loss `ℓ` with gradient `g_y` at `y = M⁻¹ *ᵥ β`, the matrix gradient
`g_M = -(g_β ⊗ y)` (with `g_β = M⁻¹ *ᵥ g_y`) satisfies
`fderiv ℝ (fun X ↦ ℓ (X⁻¹ *ᵥ β)) M dM = trace (g_Mᵀ * dM)`. -/
theorem gradMat_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (hSymm : M.IsSymm)
    (β : n → ℝ) {ℓ : (n → ℝ) → ℝ} {g_y : n → ℝ}
    (hℓ : DifferentiableAt ℝ ℓ (M⁻¹ *ᵥ β))
    (hg_y : ∀ dy : n → ℝ, fderiv ℝ ℓ (M⁻¹ *ᵥ β) dy = g_y ⬝ᵥ dy)
    (dM : Matrix n n ℝ) :
    let y : n → ℝ := M⁻¹ *ᵥ β
    let g_β : n → ℝ := M⁻¹ *ᵥ g_y
    let g_M : Matrix n n ℝ := -(Matrix.vecMulVec g_β y)
    fderiv ℝ (fun X : Matrix n n ℝ ↦ ℓ (X⁻¹ *ᵥ β)) M dM = Matrix.trace (g_Mᵀ * dM) := by
  intro y g_β g_M
  have hcomp : HasFDerivAt (fun X : Matrix n n ℝ ↦ ℓ (X⁻¹ *ᵥ β))
      ((fderiv ℝ ℓ (M⁻¹ *ᵥ β)).comp (invMulVecMatDeriv M β)) M :=
    hℓ.hasFDerivAt.comp M (hasFDerivAt_inv_mulVec_mat hM β)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, invMulVecMatDeriv_apply,
    hg_y (-(M⁻¹ *ᵥ (dM *ᵥ (M⁻¹ *ᵥ β)))), dotProduct_neg, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hSymm.eq]
  change -(g_β ⬝ᵥ (dM *ᵥ y)) = Matrix.trace ((-(Matrix.vecMulVec g_β y))ᵀ * dM)
  rw [trace_transpose_neg_vecMulVec_mul]

end InverseDiff

/-! ### 2. Algorithm 2: `SolverBackwardPass` and Block Adjoints -/

section BackwardPass

/-- Algorithm 2: analytic backward pass of the block-tridiagonal
linear solver `M y = β`, returning `(∂ℓ/∂M_{1:T}, ∂ℓ/∂N_{1:T-1}, ∂ℓ/∂β_{1:T})`. -/
@[expose] noncomputable def solverBackwardPass {T d : ℕ}
    (L_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (y gradY : Fin T × Fin d → ℝ) :
    (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin T × Fin d → ℝ) :=
  let gradBeta : Fin T × Fin d → ℝ := substituteVec L_blk P_blk gradY
  let gradM_blk : Fin T → Matrix (Fin d) (Fin d) ℝ := fun t ↦
    -(Matrix.vecMulVec (fun a ↦ gradBeta (t, a)) (fun b ↦ y (t, b)))
  let gradN_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ := fun t ↦
    -(Matrix.vecMulVec (fun a ↦ gradBeta (⟨t.1 + 1, by omega⟩, a))
        (fun b ↦ y (⟨t.1, by omega⟩, b))) -
      Matrix.vecMulVec (fun a ↦ y (⟨t.1 + 1, by omega⟩, a))
        (fun b ↦ gradBeta (⟨t.1, by omega⟩, b))
  (gradM_blk, gradN_blk, gradBeta)

/-- Definitional formula for `solverBackwardPass`. -/
theorem solverBackwardPass_def {T d : ℕ}
    (L_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (y gradY : Fin T × Fin d → ℝ) :
    solverBackwardPass L_blk P_blk y gradY =
      (fun t ↦ -(Matrix.vecMulVec (fun a ↦ substituteVec L_blk P_blk gradY (t, a))
        (fun b ↦ y (t, b))),
       fun t ↦ -(Matrix.vecMulVec (fun a ↦ substituteVec L_blk P_blk gradY
          (⟨t.1 + 1, by omega⟩, a)) (fun b ↦ y (⟨t.1, by omega⟩, b))) -
        Matrix.vecMulVec (fun a ↦ y (⟨t.1 + 1, by omega⟩, a))
          (fun b ↦ substituteVec L_blk P_blk gradY (⟨t.1, by omega⟩, b)),
       substituteVec L_blk P_blk gradY) := by
  rfl

/-- Diagonal block gradient `∂ℓ/∂M_t` produced by `solverBackwardPass`. -/
@[simp]
theorem solverBackwardPass_fst {T d : ℕ}
    (L_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (y gradY : Fin T × Fin d → ℝ) (t : Fin T) :
    (solverBackwardPass L_blk P_blk y gradY).1 t =
      -(Matrix.vecMulVec (fun a ↦ substituteVec L_blk P_blk gradY (t, a))
        (fun b ↦ y (t, b))) :=
  rfl

/-- Subdiagonal block gradient `∂ℓ/∂N_t` produced by `solverBackwardPass`. -/
@[simp]
theorem solverBackwardPass_snd_fst {T d : ℕ}
    (L_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (y gradY : Fin T × Fin d → ℝ) (t : Fin (T - 1)) :
    (solverBackwardPass L_blk P_blk y gradY).2.1 t =
      -(Matrix.vecMulVec (fun a ↦ substituteVec L_blk P_blk gradY
          (⟨t.1 + 1, by omega⟩, a)) (fun b ↦ y (⟨t.1, by omega⟩, b))) -
        Matrix.vecMulVec (fun a ↦ y (⟨t.1 + 1, by omega⟩, a))
          (fun b ↦ substituteVec L_blk P_blk gradY (⟨t.1, by omega⟩, b)) :=
  rfl

/-- Right-hand side gradient `∂ℓ/∂β` produced by `solverBackwardPass`. -/
@[simp]
theorem solverBackwardPass_snd_snd {T d : ℕ}
    (L_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (y gradY : Fin T × Fin d → ℝ) :
    (solverBackwardPass L_blk P_blk y gradY).2.2 = substituteVec L_blk P_blk gradY :=
  rfl

/-- When `M = blockTridiag M_blk N_blk` is positive definite, `solverBackwardPass` computes
`gradBeta = M⁻¹ *ᵥ gradY`. -/
theorem solverBackwardPass_gradBeta_eq {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef)
    (y gradY : Fin T × Fin d → ℝ) :
    (solverBackwardPass (decomposeCholeskyBlocks M_blk N_blk)
      (decomposeLowerBlocks M_blk N_blk) y gradY).2.2 =
      (blockTridiag M_blk N_blk)⁻¹ *ᵥ gradY := by
  rw [solverBackwardPass_snd_snd, ← solverForwardPass_def]
  exact solverForwardPass_eq_inv_mulVec hM gradY

private lemma sum_fin_subdiag {T : ℕ} (f : Fin (T - 1) → ℝ) :
    (∑ i : Fin T, if h0 : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0) =
      ∑ t : Fin (T - 1), f t := by
  cases T with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
      Fin.val_succ, Nat.succ_pos', Nat.add_sub_cancel]
    rfl

private lemma sum_fin_supdiag {T : ℕ} (f : Fin (T - 1) → ℝ) :
    (∑ i : Fin T, if hT : i.1 + 1 < T then f ⟨i.1, by omega⟩ else 0) =
      ∑ t : Fin (T - 1), f t := by
  cases T with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last n : Fin (n + 1)).1 + 1 < n + 1 := by simp
    simp only [hlast, ↓reduceDIte, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : t.1 + 1 < n + 1 := Nat.succ_lt_succ t.2
    simp [ht]

/-- **Blockwise Frobenius adjoint identity** (Algorithm 2): pairing the block gradients
`(gradM_blk, gradN_blk)` from `solverBackwardPass` against any perturbation `(dM_blk, dN_blk)`
equals pairing `-(gradBeta ⊗ y)` against `blockTridiag dM_blk dN_blk`. -/
theorem solverBackwardPass_blockAdjoints_eq {T d : ℕ}
    (L_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (y gradY : Fin T × Fin d → ℝ)
    (dM_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (dN_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) :
    let res := solverBackwardPass L_blk P_blk y gradY
    (∑ t : Fin T, Matrix.trace ((res.1 t)ᵀ * dM_blk t)) +
      (∑ t : Fin (T - 1), Matrix.trace ((res.2.1 t)ᵀ * dN_blk t)) =
    Matrix.trace ((-(Matrix.vecMulVec res.2.2 y))ᵀ * blockTridiag dM_blk dN_blk) := by
  intro res
  set g : Fin T × Fin d → ℝ := res.2.2
  rw [trace_transpose_neg_vecMulVec_mul]
  have hrhs :
      -(g ⬝ᵥ (blockTridiag dM_blk dN_blk *ᵥ y)) =
        -(∑ t : Fin (T - 1),
            (fun a ↦ g (⟨t.1 + 1, by omega⟩, a)) ⬝ᵥ
              (dN_blk t *ᵥ fun b ↦ y (⟨t.1, by omega⟩, b))) -
        (∑ t : Fin T,
            (fun a ↦ g (t, a)) ⬝ᵥ (dM_blk t *ᵥ fun b ↦ y (t, b))) -
        (∑ t : Fin (T - 1),
            (fun a ↦ y (⟨t.1 + 1, by omega⟩, a)) ⬝ᵥ
              (dN_blk t *ᵥ fun b ↦ g (⟨t.1, by omega⟩, b))) := by
    simp only [dotProduct, Fintype.sum_prod_type]
    have hsplit :
        (∑ i : Fin T, ∑ a : Fin d, g (i, a) * (blockTridiag dM_blk dN_blk *ᵥ y) (i, a)) =
          (∑ i : Fin T, if h0 : 0 < i.1 then
              ∑ a : Fin d, g (i, a) *
                (dN_blk ⟨i.1 - 1, by omega⟩ *ᵥ fun b ↦ y (⟨i.1 - 1, by omega⟩, b)) a
            else 0) +
          (∑ i : Fin T, ∑ a : Fin d,
              g (i, a) * (dM_blk i *ᵥ fun b ↦ y (i, b)) a) +
          (∑ i : Fin T, if hT : i.1 + 1 < T then
              ∑ a : Fin d, g (i, a) *
                ((dN_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ y (⟨i.1 + 1, by omega⟩, b)) a
            else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi :
          (∑ a : Fin d, g (i, a) * (blockTridiag dM_blk dN_blk *ᵥ y) (i, a)) =
            (∑ a : Fin d, g (i, a) *
              (if h0 : 0 < i.1 then
                dN_blk ⟨i.1 - 1, by omega⟩ *ᵥ fun b ↦ y (⟨i.1 - 1, by omega⟩, b) else 0) a) +
            (∑ a : Fin d, g (i, a) * (dM_blk i *ᵥ fun b ↦ y (i, b)) a) +
            (∑ a : Fin d, g (i, a) *
              (if hT : i.1 + 1 < T then
                (dN_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ y (⟨i.1 + 1, by omega⟩, b) else 0) a) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [blockTridiag_mulVec_apply]
        ring
      rw [hi]
      congr 1
      · congr 1
        by_cases h0 : 0 < i.1 <;> simp [h0]
      · by_cases hT : i.1 + 1 < T <;> simp [hT]
    rw [hsplit]
    have hsub :
        (∑ i : Fin T, if h0 : 0 < i.1 then
            ∑ a : Fin d, g (i, a) *
              (dN_blk ⟨i.1 - 1, by omega⟩ *ᵥ fun b ↦ y (⟨i.1 - 1, by omega⟩, b)) a
          else 0) =
        ∑ t : Fin (T - 1), ∑ a : Fin d,
          g (⟨t.1 + 1, by omega⟩, a) *
            (dN_blk t *ᵥ fun b ↦ y (⟨t.1, by omega⟩, b)) a := by
      have hcongr :
          (∑ i : Fin T, if h0 : 0 < i.1 then
              ∑ a : Fin d, g (i, a) *
                (dN_blk ⟨i.1 - 1, by omega⟩ *ᵥ fun b ↦ y (⟨i.1 - 1, by omega⟩, b)) a
            else 0) =
          (∑ i : Fin T, if h0 : 0 < i.1 then
              ∑ a : Fin d, g (⟨(⟨i.1 - 1, by omega⟩ : Fin (T - 1)).1 + 1, by omega⟩, a) *
                (dN_blk ⟨i.1 - 1, by omega⟩ *ᵥ
                  fun b ↦ y (⟨(⟨i.1 - 1, by omega⟩ : Fin (T - 1)).1, by omega⟩, b)) a
            else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h0 : 0 < i.1
        · simp only [h0, ↓reduceDIte]
          have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin T) = i := Fin.ext (by simp; omega)
          rw [hi_eq]
        · simp [h0]
      rw [hcongr]
      exact sum_fin_subdiag (fun t : Fin (T - 1) ↦ ∑ a : Fin d,
        g (⟨t.1 + 1, by omega⟩, a) * (dN_blk t *ᵥ fun b ↦ y (⟨t.1, by omega⟩, b)) a)
    have hsup :
        (∑ i : Fin T, if hT : i.1 + 1 < T then
            ∑ a : Fin d, g (i, a) *
              ((dN_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ y (⟨i.1 + 1, by omega⟩, b)) a
          else 0) =
        ∑ t : Fin (T - 1), ∑ a : Fin d,
          y (⟨t.1 + 1, by omega⟩, a) *
            (dN_blk t *ᵥ fun b ↦ g (⟨t.1, by omega⟩, b)) a := by
      rw [sum_fin_supdiag (fun t : Fin (T - 1) ↦ ∑ a : Fin d,
        g (⟨t.1, by omega⟩, a) * ((dN_blk t)ᵀ *ᵥ fun b ↦ y (⟨t.1 + 1, by omega⟩, b)) a)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hsub, hsup]
    ring
  rw [hrhs]
  have hM_sum :
      (∑ t : Fin T, Matrix.trace ((res.1 t)ᵀ * dM_blk t)) =
        -(∑ t : Fin T,
            (fun a ↦ g (t, a)) ⬝ᵥ (dM_blk t *ᵥ fun b ↦ y (t, b))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change Matrix.trace ((-(Matrix.vecMulVec (fun a ↦ g (t, a)) (fun b ↦ y (t, b))))ᵀ *
      dM_blk t) = _
    rw [trace_transpose_neg_vecMulVec_mul]
  have hN_sum :
      (∑ t : Fin (T - 1), Matrix.trace ((res.2.1 t)ᵀ * dN_blk t)) =
        -(∑ t : Fin (T - 1),
            (fun a ↦ g (⟨t.1 + 1, by omega⟩, a)) ⬝ᵥ
              (dN_blk t *ᵥ fun b ↦ y (⟨t.1, by omega⟩, b))) -
        (∑ t : Fin (T - 1),
            (fun a ↦ y (⟨t.1 + 1, by omega⟩, a)) ⬝ᵥ
              (dN_blk t *ᵥ fun b ↦ g (⟨t.1, by omega⟩, b))) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsplit_mat :
        ((res.2.1 t)ᵀ * dN_blk t) =
          (-(Matrix.vecMulVec (fun a ↦ g (⟨t.1 + 1, by omega⟩, a))
              (fun b ↦ y (⟨t.1, by omega⟩, b))))ᵀ * dN_blk t +
          (-(Matrix.vecMulVec (fun a ↦ y (⟨t.1 + 1, by omega⟩, a))
              (fun b ↦ g (⟨t.1, by omega⟩, b))))ᵀ * dN_blk t := by
      change (-(Matrix.vecMulVec (fun a ↦ g (⟨t.1 + 1, by omega⟩, a))
          (fun b ↦ y (⟨t.1, by omega⟩, b))) -
        Matrix.vecMulVec (fun a ↦ y (⟨t.1 + 1, by omega⟩, a))
          (fun b ↦ g (⟨t.1, by omega⟩, b)))ᵀ * dN_blk t = _
      rw [sub_eq_add_neg, Matrix.transpose_add, Matrix.add_mul]
    rw [hsplit_mat, Matrix.trace_add, trace_transpose_neg_vecMulVec_mul,
      trace_transpose_neg_vecMulVec_mul]
  rw [hM_sum, hN_sum]
  ring

private noncomputable def blockTridiagCLM {T d : ℕ} :
    ((Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)) →L[ℝ]
      Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ blockTridiag p.1 p.2
      map_add' := fun p q ↦ by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [blockTridiag_apply, Pi.add_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> simp
      map_smul' := fun c p ↦ by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [blockTridiag_apply, Pi.smul_apply, Matrix.smul_apply, Prod.smul_fst,
          Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }

/-- **Chain-rule gradient with respect to block-tridiagonal parameters `(M_blk, N_blk)`**:
combining `gradMat_eq` with `solverBackwardPass` proves that the directional derivative of
`ℓ((blockTridiag M' N')⁻¹ *ᵥ β)` along `(dM_blk, dN_blk)` equals the blockwise Frobenius inner
product with `(gradM_blk, gradN_blk)`. -/
theorem gradBlockTridiag_eq {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef)
    (β : Fin T × Fin d → ℝ) {ℓ : (Fin T × Fin d → ℝ) → ℝ} {gradY : Fin T × Fin d → ℝ}
    (hℓ : DifferentiableAt ℝ ℓ ((blockTridiag M_blk N_blk)⁻¹ *ᵥ β))
    (hgradY : ∀ dy : Fin T × Fin d → ℝ,
      fderiv ℝ ℓ ((blockTridiag M_blk N_blk)⁻¹ *ᵥ β) dy = gradY ⬝ᵥ dy)
    (dM_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (dN_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) :
    let y := solverForwardPass M_blk N_blk β
    let res := solverBackwardPass (decomposeCholeskyBlocks M_blk N_blk)
      (decomposeLowerBlocks M_blk N_blk) y gradY
    fderiv ℝ (fun p : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ↦
        ℓ ((blockTridiag p.1 p.2)⁻¹ *ᵥ β)) (M_blk, N_blk) (dM_blk, dN_blk) =
      (∑ t : Fin T, Matrix.trace ((res.1 t)ᵀ * dM_blk t)) +
        (∑ t : Fin (T - 1), Matrix.trace ((res.2.1 t)ᵀ * dN_blk t)) := by
  intro y res
  have hSymm : (blockTridiag M_blk N_blk).IsSymm :=
    isHermitian_iff_isSymm.mp hM.isHermitian
  have houter : HasFDerivAt (fun X : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ ↦ ℓ (X⁻¹ *ᵥ β))
      ((fderiv ℝ ℓ ((blockTridiag M_blk N_blk)⁻¹ *ᵥ β)).comp
        (invMulVecMatDeriv (blockTridiag M_blk N_blk) β))
      (blockTridiag M_blk N_blk) :=
    hℓ.hasFDerivAt.comp (blockTridiag M_blk N_blk)
      (hasFDerivAt_inv_mulVec_mat hM.isUnit β)
  have hcomp : HasFDerivAt
      ((fun X : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ ↦ ℓ (X⁻¹ *ᵥ β)) ∘
        blockTridiagCLM (T := T) (d := d))
      (((fderiv ℝ ℓ ((blockTridiag M_blk N_blk)⁻¹ *ᵥ β)).comp
        (invMulVecMatDeriv (blockTridiag M_blk N_blk) β)).comp
        (blockTridiagCLM (T := T) (d := d)))
      (M_blk, N_blk) :=
    houter.comp (M_blk, N_blk) (blockTridiagCLM (T := T) (d := d)).hasFDerivAt
  have hfun :
      (fun p : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
          (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ↦
          ℓ ((blockTridiag p.1 p.2)⁻¹ *ᵥ β)) =
        ((fun X : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ ↦ ℓ (X⁻¹ *ᵥ β)) ∘
          blockTridiagCLM (T := T) (d := d)) := by
    funext p
    rfl
  rw [hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← houter.fderiv]
  change fderiv ℝ (fun X ↦ ℓ (X⁻¹ *ᵥ β)) (blockTridiag M_blk N_blk)
      (blockTridiag dM_blk dN_blk) = _
  rw [gradMat_eq hM.isUnit hSymm β hℓ hgradY (blockTridiag dM_blk dN_blk),
    solverBackwardPass_blockAdjoints_eq]
  have hy : y = (blockTridiag M_blk N_blk)⁻¹ *ᵥ β := solverForwardPass_eq_inv_mulVec hM β
  have hg : res.2.2 = (blockTridiag M_blk N_blk)⁻¹ *ᵥ gradY :=
    solverBackwardPass_gradBeta_eq hM y gradY
  rw [hg, hy]

end BackwardPass

/-! ### 3. Algorithms 5 and 6: S-MNN Training and Testing Steps -/

section TrainAndTest

/-- Algorithm 6 (`\label{alg:test}`, per-batch evaluation): runs encoder `enc`, assembles
`(M_{1:T}, N_{1:T-1}, β_{1:T})`, solves via `solverForwardPass`, decodes `z`, and computes
loss `ℓ(z)`. -/
@[expose] noncomputable def smnnBatchEval {T d : ℕ} {Θ_enc Θ_dec B S Z : Type*}
    (enc : Θ_enc → B → S)
    (assemble : S → (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) × (Fin T × Fin d → ℝ))
    (dec : Θ_dec → (Fin T × Fin d → ℝ) → Z)
    (loss : Z → ℝ)
    (θ_enc : Θ_enc) (θ_dec : Θ_dec) (x : B) : Z × ℝ :=
  let sys := assemble (enc θ_enc x)
  let y := solverForwardPass sys.1 sys.2.1 sys.2.2
  let z := dec θ_dec y
  (z, loss z)

/-- Algorithm 6: evaluates `(θ_enc, θ_dec)` across a test batch list
`X_test`, returning the decoded outputs `Z` and losses `L`. -/
noncomputable def smnnTestDataset {T d : ℕ} {Θ_enc Θ_dec B S Z : Type*}
    (enc : Θ_enc → B → S)
    (assemble : S → (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) × (Fin T × Fin d → ℝ))
    (dec : Θ_dec → (Fin T × Fin d → ℝ) → Z)
    (loss : Z → ℝ)
    (θ_enc : Θ_enc) (θ_dec : Θ_dec) (X_test : List B) : List Z × List ℝ :=
  let evals := X_test.map (smnnBatchEval enc assemble dec loss θ_enc θ_dec)
  (evals.map Prod.fst, evals.map Prod.snd)

/-- Continuous linear functional pairing block-tridiagonal system perturbations
`(dM_blk, dN_blk, dβ)` with the backward-pass adjoints `(gradM_blk, gradN_blk, gradBeta)`. -/
@[expose] noncomputable def systemAdjointCLM {T d : ℕ}
    (gradM_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (gradN_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (gradBeta : Fin T × Fin d → ℝ) :
    ((Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin T × Fin d → ℝ)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦
        (∑ t : Fin T, Matrix.trace ((gradM_blk t)ᵀ * p.1 t)) +
          (∑ t : Fin (T - 1), Matrix.trace ((gradN_blk t)ᵀ * p.2.1 t)) +
          (gradBeta ⬝ᵥ p.2.2)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mul_add, Matrix.trace_add,
          Finset.sum_add_distrib, dotProduct_add]
        ring
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, dotProduct_smul, RingHom.id_apply, ← Finset.mul_sum]
        ring }

/-- Evaluation of `systemAdjointCLM`. -/
@[simp]
theorem systemAdjointCLM_apply {T d : ℕ}
    (gradM_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (gradN_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (gradBeta : Fin T × Fin d → ℝ)
    (p : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin T × Fin d → ℝ)) :
    systemAdjointCLM gradM_blk gradN_blk gradBeta p =
      (∑ t : Fin T, Matrix.trace ((gradM_blk t)ᵀ * p.1 t)) +
        (∑ t : Fin (T - 1), Matrix.trace ((gradN_blk t)ᵀ * p.2.1 t)) +
        (gradBeta ⬝ᵥ p.2.2) :=
  rfl

/-- Algorithm 5 (`\label{alg:train}`, single-batch training step): runs the forward pass,
backpropagates through `solverBackwardPass` and `fderiv`, and updates `(θ_enc, θ_dec)`, returning
`((θ_enc', θ_dec'), (z, ℓ(z)), (∂ℓ/∂θ_enc, ∂ℓ/∂θ_dec))`. -/
@[expose] noncomputable def smnnTrainStep {T d : ℕ} {Θ_enc Θ_dec B S Z : Type*}
    [NormedAddCommGroup Θ_enc] [NormedSpace ℝ Θ_enc]
    [NormedAddCommGroup Θ_dec] [NormedSpace ℝ Θ_dec]
    (enc : Θ_enc → B → S)
    (assemble : S → (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) × (Fin T × Fin d → ℝ))
    (dec : Θ_dec → (Fin T × Fin d → ℝ) → Z)
    (loss : Z → ℝ)
    (updateEnc : Θ_enc → (Θ_enc →L[ℝ] ℝ) → Θ_enc)
    (updateDec : Θ_dec → (Θ_dec →L[ℝ] ℝ) → Θ_dec)
    (θ_enc : Θ_enc) (θ_dec : Θ_dec) (x : B) :
    (Θ_enc × Θ_dec) × (Z × ℝ) × ((Θ_enc →L[ℝ] ℝ) × (Θ_dec →L[ℝ] ℝ)) :=
  let sys := assemble (enc θ_enc x)
  let L_blk := decomposeCholeskyBlocks sys.1 sys.2.1
  let P_blk := decomposeLowerBlocks sys.1 sys.2.1
  let y := solverForwardPass sys.1 sys.2.1 sys.2.2
  let z := dec θ_dec y
  let l := loss z
  let gradY : Fin T × Fin d → ℝ := fun idx ↦
    fderiv ℝ (fun y' ↦ loss (dec θ_dec y')) y (Pi.single idx 1)
  let bwd := solverBackwardPass L_blk P_blk y gradY
  let gradThetaDec : Θ_dec →L[ℝ] ℝ := fderiv ℝ (fun θ' ↦ loss (dec θ' y)) θ_dec
  let gradThetaEnc : Θ_enc →L[ℝ] ℝ :=
    (systemAdjointCLM bwd.1 bwd.2.1 bwd.2.2).comp
      (fderiv ℝ (fun θ' ↦ assemble (enc θ' x)) θ_enc)
  ((updateEnc θ_enc gradThetaEnc, updateDec θ_dec gradThetaDec), (z, l),
    (gradThetaEnc, gradThetaDec))

/-- The forward evaluation `(z, ℓ(z))` computed inside `smnnTrainStep` coincides identically with
`smnnBatchEval`. -/
theorem smnnTrainStep_forward_eq_test {T d : ℕ} {Θ_enc Θ_dec B S Z : Type*}
    [NormedAddCommGroup Θ_enc] [NormedSpace ℝ Θ_enc]
    [NormedAddCommGroup Θ_dec] [NormedSpace ℝ Θ_dec]
    (enc : Θ_enc → B → S)
    (assemble : S → (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) × (Fin T × Fin d → ℝ))
    (dec : Θ_dec → (Fin T × Fin d → ℝ) → Z)
    (loss : Z → ℝ)
    (updateEnc : Θ_enc → (Θ_enc →L[ℝ] ℝ) → Θ_enc)
    (updateDec : Θ_dec → (Θ_dec →L[ℝ] ℝ) → Θ_dec)
    (θ_enc : Θ_enc) (θ_dec : Θ_dec) (x : B) :
    (smnnTrainStep enc assemble dec loss updateEnc updateDec θ_enc θ_dec x).2.1 =
      smnnBatchEval enc assemble dec loss θ_enc θ_dec x :=
  rfl

private lemma clm_apply_eq_dotProduct_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (dy : ι → ℝ) :
    L dy = (fun idx ↦ L (Pi.single idx 1)) ⬝ᵥ dy := by
  have hdecomp : dy = ∑ idx : ι, dy idx • Pi.single idx 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

private noncomputable def blockTridiagSolveDeriv {T d : ℕ}
    (M : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ)
    (β : Fin T × Fin d → ℝ) :
    ((Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin T × Fin d → ℝ)) →L[ℝ] (Fin T × Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ invMulVecMatDeriv M β (blockTridiag q.1 q.2.1) + M⁻¹ *ᵥ q.2.2
      map_add' := fun q₁ q₂ ↦ by
        have hbt : blockTridiag (q₁ + q₂).1 (q₁ + q₂).2.1 =
            blockTridiag q₁.1 q₁.2.1 + blockTridiag q₂.1 q₂.2.1 := by
          ext ⟨i, a⟩ ⟨j, b⟩
          simp only [blockTridiag_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply]
          split_ifs <;> simp
        rw [hbt, map_add, Prod.snd_add, Prod.snd_add, Matrix.mulVec_add]
        abel
      map_smul' := fun c q ↦ by
        have hbt : blockTridiag (c • q).1 (c • q).2.1 = c • blockTridiag q.1 q.2.1 := by
          ext ⟨i, a⟩ ⟨j, b⟩
          simp only [blockTridiag_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> simp
        rw [hbt, map_smul, Prod.smul_snd, Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply,
          smul_add] }

private lemma hasFDerivAt_blockTridiag_inv_mulVec {T d : ℕ}
    (sys : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin T × Fin d → ℝ))
    (hM : IsUnit (blockTridiag sys.1 sys.2.1)) :
    HasFDerivAt
      (fun q : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
          (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
          (Fin T × Fin d → ℝ) ↦
        (blockTridiag q.1 q.2.1)⁻¹ *ᵥ q.2.2)
      (blockTridiagSolveDeriv (blockTridiag sys.1 sys.2.1) sys.2.2) sys := by
  rcases hM with ⟨u, hu⟩
  have hunit : (↑u⁻¹ : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ) =
      (blockTridiag sys.1 sys.2.1)⁻¹ := by
    rw [← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  let fst12 :
      ((Fin T → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin T × Fin d → ℝ)) →L[ℝ]
      ((Fin T → Matrix (Fin d) (Fin d) ℝ) × (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ (q.1, q.2.1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let snd3 :
      ((Fin T → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin T × Fin d → ℝ)) →L[ℝ]
      (Fin T × Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ q.2.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let B : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ →L[ℝ]
      ((Fin T × Fin d → ℝ) →L[ℝ] (Fin T × Fin d → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
        map_add' := fun A₁ A₂ ↦ by
          ext v j
          exact congrFun (Matrix.add_mulVec A₁ A₂ v) j
        map_smul' := fun c A ↦ by
          ext v j
          exact congrFun (Matrix.smul_mulVec c A v) j }
  have hinv0 : HasFDerivAt
      (Ring.inverse : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ →
        Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ
        (Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ) (↑u⁻¹) (↑u⁻¹))
      (blockTridiag sys.1 sys.2.1) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have hinv1 : HasFDerivAt
      (fun X : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ ↦ X⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ
        (Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ) (↑u⁻¹) (↑u⁻¹))
      (blockTridiag sys.1 sys.2.1) := by
    have hfun : (Ring.inverse : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ → _) =
        fun X ↦ X⁻¹ := by
      funext X
      exact (Matrix.nonsing_inv_eq_ringInverse X).symm
    rwa [hfun] at hinv0
  have hbt : HasFDerivAt
      (fun q : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
          (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
          (Fin T × Fin d → ℝ) ↦ blockTridiag q.1 q.2.1)
      ((blockTridiagCLM (T := T) (d := d)).comp fst12) sys :=
    ((blockTridiagCLM (T := T) (d := d)).comp fst12).hasFDerivAt
  have hInvA := hinv1.comp sys hbt
  have hB := B.hasFDerivAt.comp sys hInvA
  have hpair := hB.clm_apply snd3.hasFDerivAt
  refine hpair.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q ↦ ?_
  change (blockTridiag sys.1 sys.2.1)⁻¹ *ᵥ q.2.2 +
      (-((↑u⁻¹ : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ) *
        blockTridiag q.1 q.2.1 *
        (↑u⁻¹ : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ))) *ᵥ sys.2.2 =
    invMulVecMatDeriv (blockTridiag sys.1 sys.2.1) sys.2.2 (blockTridiag q.1 q.2.1) +
      (blockTridiag sys.1 sys.2.1)⁻¹ *ᵥ q.2.2
  rw [hunit, invMulVecMatDeriv_apply, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, add_comm]

/-- **End-to-end forward solve and backward differentiation of `smnnTrainStep`**: whenever the
assembled block-tridiagonal matrix `M = blockTridiag M_blk N_blk` is positive definite and the
forward maps are differentiable, `smnnTrainStep` solves `M *ᵥ y = β` and `M *ᵥ gradBeta = gradY`
and its encoder gradient `gradThetaEnc` equals the exact Fréchet derivative of the composed loss
`θ' ↦ loss (dec θ_dec ((blockTridiag (assemble (enc θ' x)).1 (assemble (enc θ' x)).2.1)⁻¹ *ᵥ
(assemble (enc θ' x)).2.2))`. -/
theorem smnnTrainStep_solves_and_differentiates {T d : ℕ} {Θ_enc Θ_dec B S Z : Type*}
    [NormedAddCommGroup Θ_enc] [NormedSpace ℝ Θ_enc]
    [NormedAddCommGroup Θ_dec] [NormedSpace ℝ Θ_dec]
    (enc : Θ_enc → B → S)
    (assemble : S → (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) × (Fin T × Fin d → ℝ))
    (dec : Θ_dec → (Fin T × Fin d → ℝ) → Z)
    (loss : Z → ℝ)
    (updateEnc : Θ_enc → (Θ_enc →L[ℝ] ℝ) → Θ_enc)
    (updateDec : Θ_dec → (Θ_dec →L[ℝ] ℝ) → Θ_dec)
    (θ_enc : Θ_enc) (θ_dec : Θ_dec) (x : B)
    (hM : (blockTridiag (assemble (enc θ_enc x)).1 (assemble (enc θ_enc x)).2.1).PosDef)
    (hdec_loss : DifferentiableAt ℝ (fun y' ↦ loss (dec θ_dec y'))
      (solverForwardPass (assemble (enc θ_enc x)).1 (assemble (enc θ_enc x)).2.1
        (assemble (enc θ_enc x)).2.2))
    (henc_sys : DifferentiableAt ℝ (fun θ' ↦ assemble (enc θ' x)) θ_enc) :
    let sys := assemble (enc θ_enc x)
    let M := blockTridiag sys.1 sys.2.1
    let y := solverForwardPass sys.1 sys.2.1 sys.2.2
    let gradY : Fin T × Fin d → ℝ := fun idx ↦
      fderiv ℝ (fun y' ↦ loss (dec θ_dec y')) y (Pi.single idx 1)
    let step := smnnTrainStep enc assemble dec loss updateEnc updateDec θ_enc θ_dec x
    M *ᵥ y = sys.2.2 ∧
      y = M⁻¹ *ᵥ sys.2.2 ∧
      (solverBackwardPass (decomposeCholeskyBlocks sys.1 sys.2.1)
        (decomposeLowerBlocks sys.1 sys.2.1) y gradY).2.2 = M⁻¹ *ᵥ gradY ∧
      ∀ dθ : Θ_enc,
        step.2.2.1 dθ =
          fderiv ℝ (fun θ' ↦ loss (dec θ_dec
            ((blockTridiag (assemble (enc θ' x)).1 (assemble (enc θ' x)).2.1)⁻¹ *ᵥ
              (assemble (enc θ' x)).2.2))) θ_enc dθ := by
  intro sys M y gradY step
  have hy_eq : y = M⁻¹ *ᵥ sys.2.2 := solverForwardPass_eq_inv_mulVec hM sys.2.2
  have hdec_loss' : DifferentiableAt ℝ (fun y' ↦ loss (dec θ_dec y')) (M⁻¹ *ᵥ sys.2.2) := by
    rwa [← hy_eq]
  have hgradY_spec : ∀ dy : Fin T × Fin d → ℝ,
      fderiv ℝ (fun y' ↦ loss (dec θ_dec y')) (M⁻¹ *ᵥ sys.2.2) dy = gradY ⬝ᵥ dy := by
    intro dy
    rw [← hy_eq]
    exact clm_apply_eq_dotProduct_single (fderiv ℝ (fun y' ↦ loss (dec θ_dec y')) y) dy
  refine ⟨solverForwardPass_mulVec hM sys.2.2, hy_eq,
    solverBackwardPass_gradBeta_eq hM y gradY, ?_⟩
  intro dθ
  set p := fderiv ℝ (fun θ' ↦ assemble (enc θ' x)) θ_enc dθ
  have hSymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  have hsolve := hasFDerivAt_blockTridiag_inv_mulVec sys hM.isUnit
  have hmid := hdec_loss'.hasFDerivAt.comp sys hsolve
  have hfull := hmid.comp θ_enc henc_sys.hasFDerivAt
  have hcomp_eq :
      (fun θ' ↦ loss (dec θ_dec
        ((blockTridiag (assemble (enc θ' x)).1 (assemble (enc θ' x)).2.1)⁻¹ *ᵥ
          (assemble (enc θ' x)).2.2))) =
        ((fun y' ↦ loss (dec θ_dec y')) ∘
          (fun q : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
              (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
              (Fin T × Fin d → ℝ) ↦ (blockTridiag q.1 q.2.1)⁻¹ *ᵥ q.2.2)) ∘
          (fun θ' ↦ assemble (enc θ' x)) := by
    funext θ'
    rfl
  rw [hcomp_eq, hfull.fderiv]
  change (systemAdjointCLM
      (solverBackwardPass (decomposeCholeskyBlocks sys.1 sys.2.1)
        (decomposeLowerBlocks sys.1 sys.2.1) y gradY).1
      (solverBackwardPass (decomposeCholeskyBlocks sys.1 sys.2.1)
        (decomposeLowerBlocks sys.1 sys.2.1) y gradY).2.1
      (solverBackwardPass (decomposeCholeskyBlocks sys.1 sys.2.1)
        (decomposeLowerBlocks sys.1 sys.2.1) y gradY).2.2) p =
    fderiv ℝ (fun y' ↦ loss (dec θ_dec y')) (M⁻¹ *ᵥ sys.2.2)
      (invMulVecMatDeriv M sys.2.2 (blockTridiag p.1 p.2.1) + M⁻¹ *ᵥ p.2.2)
  have hterm1 :
      gradY ⬝ᵥ (-(M⁻¹ *ᵥ (blockTridiag p.1 p.2.1 *ᵥ (M⁻¹ *ᵥ sys.2.2)))) =
        -((M⁻¹ *ᵥ gradY) ⬝ᵥ (blockTridiag p.1 p.2.1 *ᵥ (M⁻¹ *ᵥ sys.2.2))) := by
    rw [dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_nonsing_inv, hSymm.eq]
  have hterm2 :
      gradY ⬝ᵥ (M⁻¹ *ᵥ p.2.2) = (M⁻¹ *ᵥ gradY) ⬝ᵥ p.2.2 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_nonsing_inv, hSymm.eq]
  rw [hgradY_spec, dotProduct_add, invMulVecMatDeriv_apply, hterm1, hterm2]
  rw [systemAdjointCLM_apply, solverBackwardPass_blockAdjoints_eq,
    trace_transpose_neg_vecMulVec_mul]
  have hgb : (solverBackwardPass (decomposeCholeskyBlocks sys.1 sys.2.1)
      (decomposeLowerBlocks sys.1 sys.2.1) y gradY).2.2 = M⁻¹ *ᵥ gradY :=
    solverBackwardPass_gradBeta_eq hM y gradY
  rw [hgb, hy_eq]

end TrainAndTest

end Papers.arxiv_2410_06074
