module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wu, Sicheng He, "DKFNet:
   Differentiable Kalman Filter for Field Inversion and Machine Learning", arXiv:2509.07474,
   https://arxiv.org/abs/2509.07474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07474.ResidualJacobians

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Coupled Block Lower-Bidiagonal Global Jacobian and Backward Adjoint Sweep

Formalization of the assembled `2 × 2` augmented residual Jacobian blocks, the global block
lower-bidiagonal residual Jacobian `∂r/∂y`, and the backward-in-time coupled state-covariance
adjoint sweep solving `(∂r/∂y)ᵀ ψ = rhs` (`\label{eq:adjoint}`, `\label{eq:Akk}`,
`\label{eq:Akk-1}`, `\label{eq:yk_def}`, `\label{eq:psi}`, lines 421–535) of Yuan Wu and Sicheng
He, *DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning*
(`arXiv:2509.07474v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- **Assembled augmented step Jacobians** (`\label{eq:Akk}`, `\label{eq:Akk-1}`):
  `dkfAdjointSubdiagBlock`, `coordJacobian_dkfAugStepResidual_curr`,
  `coordJacobian_dkfAugStepResidual_prev`.
- **Global block lower-bidiagonal residual Jacobian** (lines 421–456):
  `dkfAdjointSubdiagSeq`, `coordJacobian_dkfAugGlobalResidual`.
- **Coupled state-covariance backward adjoint sweep** (`\label{eq:psi}`, lines 435–515):
  `dkfAdjointSweep`, `dkfAdjointSystem_eq_iff`, `dkfAdjointSweep_last`,
  `dkfAdjointSweep_step_state`, `dkfAdjointSweep_step_cov`.

## Source correspondence

- `\label{eq:Akk}`, `\label{eq:Akk-1}` (lines 460–478): `dkfAdjointSubdiagBlock`,
  `coordJacobian_dkfAugStepResidual_curr`, `coordJacobian_dkfAugStepResidual_prev`.
- `\label{subsubsec:Sensitivity computation}` global block-bidiagonal residual Jacobian (lines
  421–456): `dkfAdjointSubdiagSeq`, `coordJacobian_dkfAugGlobalResidual`.
- `\label{eq:adjoint}`, `\label{eq:yk_def}`, `\label{eq:psi}` (lines 421–515):
  `dkfAdjointSweep`, `dkfAdjointSystem_eq_iff`, `dkfAdjointSweep_last`,
  `dkfAdjointSweep_step_state`, `dkfAdjointSweep_step_cov`.
-/

public section

namespace Papers.arxiv_2509_07474

open AdjointSensitivity Filter Matrix Set Topology
open scoped Kronecker Matrix

section SubdiagAndGlobalJac

variable {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- Assembled `2 × 2` subdiagonal Jacobian block `A_{k, k-1}` over `nx ⊕ (nx × nx)`. -/
noncomputable def dkfAdjointSubdiagBlock
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) :
    Matrix (nx ⊕ (nx × nx)) (nx ⊕ (nx × nx)) ℝ :=
  let xPred := F *ᵥ xPrev + B *ᵥ u + f
  let PPred := F * PPrev * Fᵀ + Q
  let S := H * PPred * Hᵀ + R
  let K := kalmanStepGain F H Q R PPrev
  Matrix.fromBlocks
    (-((1 - K * H) * F))
    (-(Matrix.rowVecKronecker ((Hᵀ * S⁻¹) *ᵥ (z - H *ᵥ xPred)) (1 - K * H) * (F ⊗ₖ F)))
    (0 : Matrix (nx × nx) nx ℝ)
    (((PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F))

lemma dkfAdjointSubdiagBlock_def
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) :
    dkfAdjointSubdiagBlock F B H u f Q R z xPrev PPrev =
      let xPred := F *ᵥ xPrev + B *ᵥ u + f
      let PPred := F * PPrev * Fᵀ + Q
      let S := H * PPred * Hᵀ + R
      let K := kalmanStepGain F H Q R PPrev
      Matrix.fromBlocks
        (-((1 - K * H) * F))
        (-(Matrix.rowVecKronecker ((Hᵀ * S⁻¹) *ᵥ (z - H *ᵥ xPred)) (1 - K * H) * (F ⊗ₖ F)))
        (0 : Matrix (nx × nx) nx ℝ)
        (((PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F)) := by rfl

@[simp, grind =] lemma dkfAdjointSubdiagBlock_inl_inl
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (i j : nx) :
    dkfAdjointSubdiagBlock F B H u f Q R z xPrev PPrev (Sum.inl i) (Sum.inl j) =
      (-((1 - kalmanStepGain F H Q R PPrev * H) * F) : Matrix nx nx ℝ) i j := by rfl

@[simp, grind =] lemma dkfAdjointSubdiagBlock_inl_inr
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (i : nx) (jk : nx × nx) :
    dkfAdjointSubdiagBlock F B H u f Q R z xPrev PPrev (Sum.inl i) (Sum.inr jk) =
      (-(Matrix.rowVecKronecker
          ((Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹) *ᵥ
            (z - H *ᵥ (F *ᵥ xPrev + B *ᵥ u + f)))
          (1 - kalmanStepGain F H Q R PPrev * H) * (F ⊗ₖ F)) :
        Matrix nx (nx × nx) ℝ) i jk := by rfl

@[simp, grind =] lemma dkfAdjointSubdiagBlock_inr_inl
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (ij : nx × nx) (k : nx) :
    dkfAdjointSubdiagBlock F B H u f Q R z xPrev PPrev (Sum.inr ij) (Sum.inl k) = 0 := by rfl

@[simp, grind =] lemma dkfAdjointSubdiagBlock_inr_inr
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (ij kl : nx × nx) :
    dkfAdjointSubdiagBlock F B H u f Q R z xPrev PPrev (Sum.inr ij) (Sum.inr kl) =
      ((((F * PPrev * Fᵀ + Q)ᵀ * Hᵀ * ((H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹)ᵀ * H - 1) * F) ⊗ₖ
        ((1 - kalmanStepGain F H Q R PPrev * H) * F)) ij kl := by rfl

private def sumInlCLM (α β : Type*) : (α → ℝ) →L[ℝ] (α ⊕ β → ℝ) where
  toFun v := Sum.elim v 0
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp
  cont := continuous_pi fun | Sum.inl i => continuous_apply i | Sum.inr _ => continuous_const

private def sumInrCLM (α β : Type*) : (β → ℝ) →L[ℝ] (α ⊕ β → ℝ) where
  toFun w := Sum.elim 0 w
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp
  cont := continuous_pi fun | Sum.inl _ => continuous_const | Sum.inr j => continuous_apply j

private def sumProjInlCLM (α β : Type*) : (α ⊕ β → ℝ) →L[ℝ] (α → ℝ) where
  toFun y i := y (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inl i)

private def sumProjInrCLM (α β : Type*) : (α ⊕ β → ℝ) →L[ℝ] (β → ℝ) where
  toFun y j := y (Sum.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (Sum.inr j)

private def blockSlotCLM {B : Type*} {n_t : ℕ} (q : Fin n_t) :
    (B → ℝ) →L[ℝ] (Fin n_t × B → ℝ) where
  toFun v r := if r.1 = q then v r.2 else 0
  map_add' _ _ := by ext ⟨p, b⟩; by_cases hpq : p = q <;> simp [hpq]
  map_smul' _ _ := by ext ⟨p, b⟩; by_cases hpq : p = q <;> simp [hpq]
  cont := continuous_pi fun ⟨p, b⟩ ↦ by
    by_cases hpq : p = q
    · simpa only [hpq, ↓reduceIte] using (continuous_apply b : Continuous fun v : B → ℝ ↦ v b)
    · simpa only [hpq, ↓reduceIte] using (continuous_const : Continuous fun _ : B → ℝ ↦ (0 : ℝ))

private def blockReadCLM {B : Type*} {n_t : ℕ} (p : Fin n_t) :
    (Fin n_t × B → ℝ) →L[ℝ] (B → ℝ) where
  toFun y b := y (p, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun b ↦ continuous_apply (p, b)

private lemma coordJacobian_const_add_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (c : κ → ℝ) (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    coordJacobian (fun x' : ι → ℝ ↦ c + M *ᵥ x') x = M := by
  let p : ι → (ι → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k
  ext i j
  have hmulVec : HasFDerivAt (fun x' : ι → ℝ ↦ (M *ᵥ x') i) (∑ k : ι, M i k • p k) x := by
    change HasFDerivAt (fun x' : ι → ℝ ↦ ∑ k : ι, M i k * x' k) (∑ k : ι, M i k • p k) x
    exact HasFDerivAt.fun_sum fun k _ ↦ (p k).hasFDerivAt.const_mul (M i k)
  rw [coordJacobian_apply]
  change fderiv ℝ (fun x' : ι → ℝ ↦ c i + (M *ᵥ x') i) x (Pi.single j 1) = M i j
  rw [(hmulVec.const_add (c i)).fderiv]
  simp [p, Pi.single_apply]

private lemma differentiableAt_dkfAugStepResidual_prev_curr
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    {yPrev yCurr : nx ⊕ (nx × nx) → ℝ}
    (hS : IsUnit (H * (F * ((dkfAugStateEquiv nx).symm yPrev).2 * Fᵀ + Q) * Hᵀ + R)) :
    DifferentiableAt ℝ
      (fun p : (nx ⊕ (nx × nx) → ℝ) × (nx ⊕ (nx × nx) → ℝ) ↦
        dkfAugStepResidual F B H u f Q R z p.1 p.2) (yPrev, yCurr) := by
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  let _ : NormedAddCommGroup (Matrix nx nz ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nz ℝ) := Matrix.normedSpace
  let BType := nx ⊕ (nx × nx)
  let LP1 := ((vecSymmCLM nx nx).comp (sumProjInrCLM nx (nx × nx))).comp
    (ContinuousLinearMap.fst ℝ (BType → ℝ) (BType → ℝ))
  let Lx1 := (sumProjInlCLM nx (nx × nx)).comp
    (ContinuousLinearMap.fst ℝ (BType → ℝ) (BType → ℝ))
  let Lx2 := (sumProjInlCLM nx (nx × nx)).comp
    (ContinuousLinearMap.snd ℝ (BType → ℝ) (BType → ℝ))
  let LP2 := ((vecSymmCLM nx nx).comp (sumProjInrCLM nx (nx × nx))).comp
    (ContinuousLinearMap.snd ℝ (BType → ℝ) (BType → ℝ))
  have hPPrev : HasFDerivAt
      (fun p : (BType → ℝ) × (BType → ℝ) ↦ ((dkfAugStateEquiv nx).symm p.1).2)
      LP1 (yPrev, yCurr) := by
    have heq : (fun p : (BType → ℝ) × (BType → ℝ) ↦ ((dkfAugStateEquiv nx).symm p.1).2) = LP1 := by
      ext p i j; simp [LP1, dkfAugStateEquiv_symm_snd, sumProjInrCLM]
    rw [heq]; exact LP1.hasFDerivAt
  have hxPrev : HasFDerivAt
      (fun p : (BType → ℝ) × (BType → ℝ) ↦ ((dkfAugStateEquiv nx).symm p.1).1)
      Lx1 (yPrev, yCurr) := by
    have heq : (fun p : (BType → ℝ) × (BType → ℝ) ↦ ((dkfAugStateEquiv nx).symm p.1).1) = Lx1 := by
      ext p i; simp [Lx1, dkfAugStateEquiv_symm_fst, sumProjInlCLM]
    rw [heq]; exact Lx1.hasFDerivAt
  have hxCurr : HasFDerivAt
      (fun p : (BType → ℝ) × (BType → ℝ) ↦ ((dkfAugStateEquiv nx).symm p.2).1)
      Lx2 (yPrev, yCurr) := by
    have heq : (fun p : (BType → ℝ) × (BType → ℝ) ↦ ((dkfAugStateEquiv nx).symm p.2).1) = Lx2 := by
      ext p i; simp [Lx2, dkfAugStateEquiv_symm_fst, sumProjInlCLM]
    rw [heq]; exact Lx2.hasFDerivAt
  have hPCurr : HasFDerivAt
      (fun p : (BType → ℝ) × (BType → ℝ) ↦ ((dkfAugStateEquiv nx).symm p.2).2)
      LP2 (yPrev, yCurr) := by
    have heq : (fun p : (BType → ℝ) × (BType → ℝ) ↦ ((dkfAugStateEquiv nx).symm p.2).2) = LP2 := by
      ext p i j; simp [LP2, dkfAugStateEquiv_symm_snd, sumProjInrCLM]
    rw [heq]; exact LP2.hasFDerivAt
  have hPPred := (hasFDerivAt_predictedCov_prev F Q ((dkfAugStateEquiv nx).symm yPrev).2).comp
    (yPrev, yCurr) hPPrev
  have hK := (hasFDerivAt_kalmanFilterGain H R hS).comp (yPrev, yCurr) hPPred
  have h1KH := ((mulRightCLM nx nz nx H).hasFDerivAt.comp (yPrev, yCurr) hK).const_sub
    (1 : Matrix nx nx ℝ)
  have hxPred := (((mulVecLeftCLM nx nx F).hasFDerivAt.comp (yPrev, yCurr) hxPrev).add_const
    (B *ᵥ u)).add_const f
  have hState : DifferentiableAt ℝ
      (fun p : (BType → ℝ) × (BType → ℝ) ↦
        kalmanStateStepResidual F B H u f Q R z
          ((dkfAugStateEquiv nx).symm p.1).1 ((dkfAugStateEquiv nx).symm p.1).2
          ((dkfAugStateEquiv nx).symm p.2).1) (yPrev, yCurr) := by
    have heqS : (fun p : (BType → ℝ) × (BType → ℝ) ↦
        kalmanStateStepResidual F B H u f Q R z
          ((dkfAugStateEquiv nx).symm p.1).1 ((dkfAugStateEquiv nx).symm p.1).2
          ((dkfAugStateEquiv nx).symm p.2).1) =
        fun p ↦ (((dkfAugStateEquiv nx).symm p.2).1 -
          (1 - kalmanStepGain F H Q R ((dkfAugStateEquiv nx).symm p.1).2 * H) *ᵥ
            (F *ᵥ ((dkfAugStateEquiv nx).symm p.1).1 + B *ᵥ u + f)) -
          kalmanStepGain F H Q R ((dkfAugStateEquiv nx).symm p.1).2 *ᵥ z :=
      funext fun p ↦ kalmanStateStepResidual_def _ _ _ _ _ _ _ _ _ _ _
    rw [heqS]
    exact ((hxCurr.sub (hasFDerivAt_matrix_mulVec h1KH hxPred)).sub
      ((mulVecRightCLM nx nz z).hasFDerivAt.comp (yPrev, yCurr) hK)).differentiableAt
  have hCov : DifferentiableAt ℝ
      (fun p : (BType → ℝ) × (BType → ℝ) ↦
        (kalmanCovStepResidual F H Q R
          ((dkfAugStateEquiv nx).symm p.1).2 ((dkfAugStateEquiv nx).symm p.2).2).vec)
      (yPrev, yCurr) := by
    have heqC : (fun p : (BType → ℝ) × (BType → ℝ) ↦
        (kalmanCovStepResidual F H Q R
          ((dkfAugStateEquiv nx).symm p.1).2 ((dkfAugStateEquiv nx).symm p.2).2).vec) =
        fun p ↦ (((dkfAugStateEquiv nx).symm p.2).2 -
          (1 - kalmanStepGain F H Q R ((dkfAugStateEquiv nx).symm p.1).2 * H) *
            (F * ((dkfAugStateEquiv nx).symm p.1).2 * Fᵀ + Q)).vec :=
      funext fun p ↦ congr_arg Matrix.vec (kalmanCovStepResidual_def _ _ _ _ _ _)
    rw [heqC]
    exact (hasFDerivAt_matrix_vec
      (hPCurr.sub (hasFDerivAt_matrix_mul h1KH hPPred))).differentiableAt
  refine differentiableAt_pi.mpr fun b ↦ ?_
  rcases b with i | ij
  · simpa only [dkfAugStepResidual_inl] using (differentiableAt_pi.mp hState) i
  · simpa only [dkfAugStepResidual_inr] using (differentiableAt_pi.mp hCov) ij

/-- Assembled diagonal Jacobian `A_{k, k} = 1` of `dkfAugStepResidual` wrt `yCurr`. -/
theorem coordJacobian_dkfAugStepResidual_curr
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (yPrev yCurr : nx ⊕ (nx × nx) → ℝ) :
    coordJacobian (fun yCurr' ↦ dkfAugStepResidual F B H u f Q R z yPrev yCurr') yCurr = 1 := by
  let c : nx ⊕ (nx × nx) → ℝ := dkfAugStepResidual F B H u f Q R z yPrev 0
  have heq : (fun yCurr' ↦ dkfAugStepResidual F B H u f Q R z yPrev yCurr') =
      fun yCurr' ↦ c + (1 : Matrix (nx ⊕ (nx × nx)) (nx ⊕ (nx × nx)) ℝ) *ᵥ yCurr' := by
    ext yCurr' (i | ⟨j, i⟩)
    · rw [Matrix.one_mulVec, Pi.add_apply,
        show c (Sum.inl i) = dkfAugStepResidual F B H u f Q R z yPrev 0 (Sum.inl i) from rfl,
        dkfAugStepResidual_inl, dkfAugStepResidual_inl,
        kalmanStateStepResidual_def, kalmanStateStepResidual_def]
      simp only [map_zero, Prod.fst_zero, dkfAugStateEquiv_symm_fst, Pi.sub_apply, Pi.zero_apply]
      ring
    · rw [Matrix.one_mulVec, Pi.add_apply,
        show c (Sum.inr (j, i)) =
          dkfAugStepResidual F B H u f Q R z yPrev 0 (Sum.inr (j, i)) from rfl,
        dkfAugStepResidual_inr, dkfAugStepResidual_inr,
        kalmanCovStepResidual_def, kalmanCovStepResidual_def]
      simp only [map_zero, Prod.snd_zero, dkfAugStateEquiv_symm_snd, Matrix.vec, Matrix.sub_apply,
        Matrix.zero_apply, Matrix.vecLinearEquiv_symm_apply]
      ring
  rw [heq, coordJacobian_const_add_mulVec]

/-- Assembled subdiagonal Jacobian `A_{k, k-1}` of `dkfAugStepResidual` wrt `yPrev`. -/
theorem coordJacobian_dkfAugStepResidual_prev
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    {yPrev : nx ⊕ (nx × nx) → ℝ} (yCurr : nx ⊕ (nx × nx) → ℝ)
    (hS : IsUnit (H * (F * ((dkfAugStateEquiv nx).symm yPrev).2 * Fᵀ + Q) * Hᵀ + R)) :
    coordJacobian (fun yPrev' ↦ dkfAugStepResidual F B H u f Q R z yPrev' yCurr) yPrev =
      dkfAdjointSubdiagBlock F B H u f Q R z
        ((dkfAugStateEquiv nx).symm yPrev).1 ((dkfAugStateEquiv nx).symm yPrev).2 := by
  let xPrev := ((dkfAugStateEquiv nx).symm yPrev).1
  let PPrev := ((dkfAugStateEquiv nx).symm yPrev).2
  let xCurr := ((dkfAugStateEquiv nx).symm yCurr).1
  let PCurr := ((dkfAugStateEquiv nx).symm yCurr).2
  have hdiff : DifferentiableAt ℝ
      (fun yPrev' ↦ dkfAugStepResidual F B H u f Q R z yPrev' yCurr) yPrev := by
    have hpair : DifferentiableAt ℝ
        (fun yPrev' : nx ⊕ (nx × nx) → ℝ ↦ (yPrev', yCurr)) yPrev :=
      (ContinuousLinearMap.id ℝ (nx ⊕ (nx × nx) → ℝ)).differentiableAt.prodMk
        (differentiableAt_const yCurr)
    exact (differentiableAt_dkfAugStepResidual_prev_curr F B H u f Q R z hS).comp
      (f := fun yPrev' ↦ (yPrev', yCurr)) yPrev hpair
  have hy : Sum.elim xPrev PPrev.vec = yPrev := by
    rw [← dkfAugStateEquiv_def nx (xPrev, PPrev)]
    exact (dkfAugStateEquiv nx).apply_symm_apply yPrev
  have hsymm_elim : ∀ (x' : nx → ℝ) (w : nx × nx → ℝ),
      (dkfAugStateEquiv nx).symm (Sum.elim x' w) =
        (x', (Matrix.vecLinearEquiv ℝ nx nx).symm w) := fun x' w ↦
    Prod.ext (by simp [dkfAugStateEquiv_symm_fst]) (by simp [dkfAugStateEquiv_symm_snd])
  have hsliceL : HasFDerivAt (fun x' : nx → ℝ ↦ Sum.elim x' PPrev.vec)
      (sumInlCLM nx (nx × nx)) xPrev := by
    have heq : (fun x' : nx → ℝ ↦ Sum.elim x' PPrev.vec) =
        fun x' ↦ sumInlCLM nx (nx × nx) x' + Sum.elim (0 : nx → ℝ) PPrev.vec := by
      ext x' (_ | _) <;> simp [sumInlCLM]
    rw [heq]; exact (sumInlCLM nx (nx × nx)).hasFDerivAt.add_const _
  have hsliceR : HasFDerivAt (fun w : nx × nx → ℝ ↦ Sum.elim xPrev w)
      (sumInrCLM nx (nx × nx)) PPrev.vec := by
    have heq : (fun w : nx × nx → ℝ ↦ Sum.elim xPrev w) =
        fun w ↦ Sum.elim xPrev (0 : nx × nx → ℝ) + sumInrCLM nx (nx × nx) w := by
      ext w (_ | _) <;> simp [sumInrCLM]
    rw [heq]; exact (sumInrCLM nx (nx × nx)).hasFDerivAt.const_add _
  have hf_b : ∀ b, HasFDerivAt (fun x ↦ dkfAugStepResidual F B H u f Q R z x yCurr b)
      (fderiv ℝ (fun x ↦ dkfAugStepResidual F B H u f Q R z x yCurr b) yPrev)
      (Sum.elim xPrev PPrev.vec) := fun b ↦ by
    rw [hy]; exact (differentiableAt_pi.mp hdiff b).hasFDerivAt
  have hsingleL : ∀ j : nx, sumInlCLM nx (nx × nx) (Pi.single j 1) = Pi.single (Sum.inl j) 1 :=
    fun j ↦ by ext (a | b) <;> simp [sumInlCLM, Pi.single_apply]
  have hsingleR : ∀ kl : nx × nx,
      sumInrCLM nx (nx × nx) (Pi.single kl 1) = Pi.single (Sum.inr kl) 1 :=
    fun kl ↦ by ext (a | b) <;> simp [sumInrCLM, Pi.single_apply]
  ext row col
  rcases row with i | ij <;> rcases col with j | kl
  · have hcomp := (hf_b (Sum.inl i)).comp xPrev hsliceL
    have hjac := congr_fun (congr_fun
      (coordJacobian_kalmanStateStepResidual_prev F B H u f Q R z xPrev PPrev xCurr) i) j
    rw [coordJacobian_apply] at hjac ⊢
    rw [dkfAdjointSubdiagBlock_inl_inl, ← hjac]
    simpa [Function.comp_def, hsingleL, hy, hsymm_elim, Matrix.vecLinearEquiv_symm_vec,
      xCurr, PPrev] using (DFunLike.congr_fun hcomp.fderiv (Pi.single j 1)).symm
  · have hcomp := (hf_b (Sum.inl i)).comp PPrev.vec hsliceR
    have hjac := congr_fun (congr_fun
      (matrixVecActionJac_kalmanStateStepResidual_prev F B H u f Q R z xPrev xCurr hS) i) kl
    rw [matrixVecActionJac_apply] at hjac
    rw [coordJacobian_apply, dkfAdjointSubdiagBlock_inl_inr, ← hjac]
    simpa [Function.comp_def, hsingleR, hy, hsymm_elim, xPrev, xCurr, PPrev] using
      (DFunLike.congr_fun hcomp.fderiv (Pi.single kl 1)).symm
  · have hcomp := (hf_b (Sum.inr ij)).comp xPrev hsliceL
    have hjac := congr_fun (congr_fun
      (coordJacobian_kalmanCovStepResidual_prev_state F H Q R PPrev PCurr xPrev) ij) j
    rw [coordJacobian_apply, Matrix.zero_apply] at hjac
    rw [coordJacobian_apply, dkfAdjointSubdiagBlock_inr_inl, ← hjac]
    simpa [Function.comp_def, hsingleL, hy, hsymm_elim, Matrix.vecLinearEquiv_symm_vec,
      PPrev, PCurr] using (DFunLike.congr_fun hcomp.fderiv (Pi.single j 1)).symm
  · have hcomp := (hf_b (Sum.inr ij)).comp PPrev.vec hsliceR
    have hjac := congr_fun (congr_fun
      (matrixCoordJac_kalmanCovStepResidual_prev F H Q R PCurr hS) ij) kl
    rw [matrixCoordJac_apply] at hjac
    rw [coordJacobian_apply, dkfAdjointSubdiagBlock_inr_inr, ← hjac]
    simpa [Function.comp_def, hsingleR, hy, hsymm_elim, PPrev, PCurr] using
      (DFunLike.congr_fun hcomp.fderiv (Pi.single kl 1)).symm

/-- Subdiagonal sequence `m ↦ A_{m+1, m}` along an augmented trajectory `y`. -/
noncomputable def dkfAdjointSubdiagSeq {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) (m : ℕ) :
    Matrix (nx ⊕ (nx × nx)) (nx ⊕ (nx × nx)) ℝ :=
  if hm : m < n_t then
    let yPrev := prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y ⟨m, hm⟩
    dkfAdjointSubdiagBlock (op.F (m + 1)) (op.B (m + 1)) (op.H (m + 1))
      (op.u (m + 1)) (op.f (m + 1)) (op.Q (m + 1)) (op.R (m + 1)) (z (m + 1))
      ((dkfAugStateEquiv nx).symm yPrev).1 ((dkfAugStateEquiv nx).symm yPrev).2
  else 0

lemma dkfAdjointSubdiagSeq_def {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) (m : ℕ) :
    dkfAdjointSubdiagSeq op x₀ P₀ z y m =
      if hm : m < n_t then
        let yPrev := prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y ⟨m, hm⟩
        dkfAdjointSubdiagBlock (op.F (m + 1)) (op.B (m + 1)) (op.H (m + 1))
          (op.u (m + 1)) (op.f (m + 1)) (op.Q (m + 1)) (op.R (m + 1)) (z (m + 1))
          ((dkfAugStateEquiv nx).symm yPrev).1 ((dkfAugStateEquiv nx).symm yPrev).2
      else 0 := by rfl

@[simp, grind =] lemma dkfAdjointSubdiagSeq_of_lt {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) {m : ℕ} (hm : m < n_t) :
    dkfAdjointSubdiagSeq op x₀ P₀ z y m =
      let yPrev := prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y ⟨m, hm⟩
      dkfAdjointSubdiagBlock (op.F (m + 1)) (op.B (m + 1)) (op.H (m + 1))
        (op.u (m + 1)) (op.f (m + 1)) (op.Q (m + 1)) (op.R (m + 1)) (z (m + 1))
        ((dkfAugStateEquiv nx).symm yPrev).1 ((dkfAugStateEquiv nx).symm yPrev).2 := by
  rw [dkfAdjointSubdiagSeq_def]; simp [hm]

private lemma prevStepVal_eq_zero_idx {α : Type*} {n_t : ℕ} (a₀ : α) (a : Fin n_t → α)
    {k : Fin n_t} (hk : k.val = 0) : prevStepVal a₀ a k = a₀ := by
  rcases k with ⟨_ | _, _⟩
  · rfl
  · exact absurd hk (Nat.succ_ne_zero _)

private lemma prevStepVal_eq_succ_idx {α : Type*} {n_t : ℕ} (a₀ : α) (a : Fin n_t → α)
    {k : Fin n_t} {m : ℕ} (hm : m < n_t) (hk : k.val = m + 1) :
    prevStepVal a₀ a k = a ⟨m, hm⟩ := by
  rcases k with ⟨_ | k', _⟩
  · exact absurd hk (Nat.zero_ne_add_one _)
  · obtain rfl : k' = m := Nat.succ.inj hk; rfl

/-- Global coordinate Jacobian of the flattened augmented residual equals the flattened block
lower-bidiagonal matrix
`blockFlattenMatrix n_t (Matrix.blockBidiag n_t (dkfAdjointSubdiagSeq ...))`. -/
theorem coordJacobian_dkfAugGlobalResidual {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ))
    (hS : ∀ k : Fin n_t, 0 < k.val →
      IsUnit (op.H (k.val + 1) *
        (op.F (k.val + 1) *
          ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y k)).2 *
          (op.F (k.val + 1))ᵀ + op.Q (k.val + 1)) * (op.H (k.val + 1))ᵀ + op.R (k.val + 1))) :
    coordJacobian
      (fun y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ ↦
        blockFlattenEquiv n_t (nx ⊕ (nx × nx))
          (dkfAugGlobalResidual op x₀ P₀ z
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm y_flat)))
      (blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y) =
      blockFlattenMatrix n_t (Matrix.blockBidiag n_t (dkfAdjointSubdiagSeq op x₀ P₀ z y)) := by
  let y0 : nx ⊕ (nx × nx) → ℝ := dkfAugStateEquiv nx (x₀, P₀)
  let G : (Fin n_t × (nx ⊕ (nx × nx)) → ℝ) → (Fin n_t × (nx ⊕ (nx × nx)) → ℝ) := fun y_flat ↦
    blockFlattenEquiv n_t (nx ⊕ (nx × nx))
      (dkfAugGlobalResidual op x₀ P₀ z
        ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm y_flat))
  have hdiff_p : ∀ p : Fin n_t, DifferentiableAt ℝ
      (fun y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ ↦
        dkfAugGlobalResidual op x₀ P₀ z
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm y_flat) p)
      (blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y) := by
    intro p
    rcases hp : p.val with _ | m
    · have heq : (fun y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ ↦
          dkfAugGlobalResidual op x₀ P₀ z
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm y_flat) p) =
          fun y_flat ↦ dkfAugStepResidual (op.F (p.val + 1)) (op.B (p.val + 1))
            (op.H (p.val + 1)) (op.u (p.val + 1)) (op.f (p.val + 1)) (op.Q (p.val + 1))
            (op.R (p.val + 1)) (z (p.val + 1)) y0 0 + blockReadCLM p y_flat := by
        ext y_flat (i | ⟨j, i⟩)
        · rw [dkfAugGlobalResidual_apply, prevStepVal_eq_zero_idx _ _ hp, dkfAugStepResidual_inl,
            Pi.add_apply, dkfAugStepResidual_inl, kalmanStateStepResidual_def,
            kalmanStateStepResidual_def]
          simp only [blockReadCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            map_zero, Prod.fst_zero, dkfAugStateEquiv_symm_fst, blockFlattenEquiv_symm_apply,
            Pi.sub_apply, Pi.zero_apply]
          ring
        · rw [dkfAugGlobalResidual_apply, prevStepVal_eq_zero_idx _ _ hp, dkfAugStepResidual_inr,
            Pi.add_apply, dkfAugStepResidual_inr, kalmanCovStepResidual_def,
            kalmanCovStepResidual_def]
          simp only [blockReadCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            map_zero, Prod.snd_zero, dkfAugStateEquiv_symm_snd, Matrix.vec, Matrix.sub_apply,
            Matrix.zero_apply, Matrix.vecLinearEquiv_symm_apply, blockFlattenEquiv_symm_apply]
          ring
      rw [heq]; exact (differentiableAt_const _).add (blockReadCLM p).differentiableAt
    · have hm : m < n_t := by omega
      have hstep := differentiableAt_dkfAugStepResidual_prev_curr
        (op.F (p.val + 1)) (op.B (p.val + 1)) (op.H (p.val + 1)) (op.u (p.val + 1))
        (op.f (p.val + 1)) (op.Q (p.val + 1)) (op.R (p.val + 1)) (z (p.val + 1))
        (yPrev := prevStepVal y0 y p) (yCurr := y p) (hS p (by omega))
      have hpair : DifferentiableAt ℝ
          (fun y_flat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ ↦
            (blockReadCLM ⟨m, hm⟩ y_flat, blockReadCLM p y_flat))
          (blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y) :=
        (blockReadCLM ⟨m, hm⟩).differentiableAt.prodMk (blockReadCLM p).differentiableAt
      have hpt : (prevStepVal y0 y p, y p) =
          (blockReadCLM ⟨m, hm⟩ (blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y),
           blockReadCLM p (blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y)) := by
        rw [prevStepVal_eq_succ_idx y0 y hm hp]; rfl
      rw [hpt] at hstep
      have hcomp := hstep.comp (blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y) hpair
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y_flat ↦ ?_)
      simp only [Function.comp_apply, dkfAugGlobalResidual_apply,
        prevStepVal_eq_succ_idx (dkfAugStateEquiv nx (x₀, P₀)) _ hm hp]
      rfl
  ext ⟨p, bi⟩ ⟨q, bj⟩
  let shiftQ : (nx ⊕ (nx × nx) → ℝ) → (Fin n_t × (nx ⊕ (nx × nx)) → ℝ) :=
    fun v r ↦ if r.1 = q then v r.2 else y r.1 r.2
  have hshiftQ_val : shiftQ (y q) = blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y := by
    ext ⟨r, b⟩; dsimp [shiftQ]; split_ifs with hr <;> [subst hr; skip] <;> rfl
  have hshiftQ_fderiv : HasFDerivAt shiftQ (blockSlotCLM q) (y q) := by
    have heq : shiftQ = fun v ↦
        (fun r : Fin n_t × (nx ⊕ (nx × nx)) ↦ if r.1 = q then 0 else y r.1 r.2) +
        blockSlotCLM q v := by
      ext v ⟨r, b⟩; dsimp [shiftQ, blockSlotCLM]; by_cases hr : r = q <;> simp [hr]
    rw [heq]
    exact (blockSlotCLM q).hasFDerivAt.const_add _
  have hsingle : blockSlotCLM q (Pi.single bj 1) = Pi.single (q, bj) 1 := by
    ext ⟨r, b⟩; dsimp [blockSlotCLM]
    by_cases hr : r = q
    · subst hr; simp [Pi.single_apply]
    · simp [hr]
  have hf_at : HasFDerivAt (fun y_flat ↦ G y_flat (p, bi))
      (fderiv ℝ (fun y_flat ↦ G y_flat (p, bi)) (shiftQ (y q))) (shiftQ (y q)) := by
    rw [hshiftQ_val]
    exact (differentiableAt_pi.mp (hdiff_p p) bi).hasFDerivAt
  have hcomp := hf_at.comp (y q) hshiftQ_fderiv
  have hcomp_eval : fderiv ℝ (fun y_flat ↦ G y_flat (p, bi))
      (blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y) (Pi.single (q, bj) 1) =
      fderiv ℝ (fun v : nx ⊕ (nx × nx) → ℝ ↦ G (shiftQ v) (p, bi)) (y q) (Pi.single bj 1) := by
    have hf := DFunLike.congr_fun hcomp.fderiv (Pi.single bj 1)
    simpa [G, Function.comp_def, hsingle, hshiftQ_val] using hf.symm
  rw [coordJacobian_apply]
  change fderiv ℝ (fun y_flat ↦ G y_flat (p, bi))
    (blockFlattenEquiv n_t (nx ⊕ (nx × nx)) y) (Pi.single (q, bj) 1) = _
  rw [hcomp_eval, blockFlattenMatrix_apply]
  dsimp only
  by_cases hpq : p.val = q.val
  · have heq_pq : p = q := Fin.ext hpq; subst heq_pq
    have hprev_const : ∀ v : nx ⊕ (nx × nx) → ℝ,
        prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (shiftQ v)) p =
          prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y p := by
      intro v; rcases hp : p.val with _ | m
      · rw [prevStepVal_eq_zero_idx _ _ hp, prevStepVal_eq_zero_idx _ _ hp]
      · have hm : m < n_t := by omega
        rw [prevStepVal_eq_succ_idx _ _ hm hp, prevStepVal_eq_succ_idx _ _ hm hp]
        ext b
        have hne : (⟨m, hm⟩ : Fin n_t) ≠ p := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [shiftQ, hne]
    have hcurr_id : ∀ v : nx ⊕ (nx × nx) → ℝ,
        (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (shiftQ v) p = v := by
      intro v; ext b; simp [shiftQ]
    have hfn : (fun v : nx ⊕ (nx × nx) → ℝ ↦ G (shiftQ v) (p, bi)) = fun v ↦
        dkfAugStepResidual (op.F (p.val + 1)) (op.B (p.val + 1)) (op.H (p.val + 1))
          (op.u (p.val + 1)) (op.f (p.val + 1)) (op.Q (p.val + 1)) (op.R (p.val + 1))
          (z (p.val + 1)) (prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y p) v bi := by
      ext v; simp [G, dkfAugGlobalResidual_apply, hprev_const, hcurr_id]
    rw [hfn, Matrix.blockBidiag_apply_diag]
    simpa [coordJacobian_apply] using congr_fun (congr_fun
      (coordJacobian_dkfAugStepResidual_curr (op.F (p.val + 1)) (op.B (p.val + 1))
        (op.H (p.val + 1)) (op.u (p.val + 1)) (op.f (p.val + 1)) (op.Q (p.val + 1))
        (op.R (p.val + 1)) (z (p.val + 1))
        (prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y p) (y p)) bi) bj
  · by_cases hsub : p.val = q.val + 1
    · have hne_pq : p ≠ q := fun h ↦ hpq (congr_arg Fin.val h)
      have hprev_id : ∀ v : nx ⊕ (nx × nx) → ℝ,
          prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (shiftQ v)) p = v := by
        intro v; rw [prevStepVal_eq_succ_idx _ _ q.isLt hsub]; ext b; simp [shiftQ]
      have hcurr_const : ∀ v : nx ⊕ (nx × nx) → ℝ,
          (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (shiftQ v) p = y p := by
        intro v; ext b; simp [shiftQ, hne_pq]
      have hfn : (fun v : nx ⊕ (nx × nx) → ℝ ↦ G (shiftQ v) (p, bi)) = fun v ↦
          dkfAugStepResidual (op.F (p.val + 1)) (op.B (p.val + 1)) (op.H (p.val + 1))
            (op.u (p.val + 1)) (op.f (p.val + 1)) (op.Q (p.val + 1)) (op.R (p.val + 1))
            (z (p.val + 1)) v (y p) bi := by
        ext v; simp [G, dkfAugGlobalResidual_apply, hprev_id, hcurr_const]
      rw [hfn, Matrix.blockBidiag_apply_subdiag _ _ hsub,
        dkfAdjointSubdiagSeq_of_lt _ _ _ _ _ p.isLt]
      have hprev_y : prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y p = y q :=
        prevStepVal_eq_succ_idx _ y q.isLt hsub
      have hSp := hS p (by omega); rw [hprev_y] at hSp ⊢
      simpa [coordJacobian_apply] using congr_fun (congr_fun
        (coordJacobian_dkfAugStepResidual_prev (op.F (p.val + 1)) (op.B (p.val + 1))
          (op.H (p.val + 1)) (op.u (p.val + 1)) (op.f (p.val + 1)) (op.Q (p.val + 1))
          (op.R (p.val + 1)) (z (p.val + 1)) (y p) hSp) bi) bj
    · have hne_pq : p ≠ q := fun h ↦ hpq (congr_arg Fin.val h)
      have hprev_const : ∀ v : nx ⊕ (nx × nx) → ℝ,
          prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (shiftQ v)) p =
            prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y p := by
        intro v; rcases hp : p.val with _ | m
        · rw [prevStepVal_eq_zero_idx _ _ hp, prevStepVal_eq_zero_idx _ _ hp]
        · have hm : m < n_t := by omega
          rw [prevStepVal_eq_succ_idx _ _ hm hp, prevStepVal_eq_succ_idx _ _ hm hp]
          have hne_mq : (⟨m, hm⟩ : Fin n_t) ≠ q := fun h ↦ hsub (by
            have := congr_arg Fin.val h; dsimp at this; omega)
          ext b; simp [shiftQ, hne_mq]
      have hcurr_const : ∀ v : nx ⊕ (nx × nx) → ℝ,
          (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (shiftQ v) p = y p := by
        intro v; ext b; simp [shiftQ, hne_pq]
      have hfn : (fun v : nx ⊕ (nx × nx) → ℝ ↦ G (shiftQ v) (p, bi)) =
          fun _ ↦ dkfAugGlobalResidual op x₀ P₀ z y p bi := by
        ext v; simp [G, dkfAugGlobalResidual_apply, hprev_const, hcurr_const]
      rw [hfn, (hasFDerivAt_const (dkfAugGlobalResidual op x₀ P₀ z y p bi) (y q)).fderiv,
        zero_apply, Matrix.blockBidiag_apply_of_ne _ _ hpq hsub, Matrix.zero_apply]

/-- Coupled state-covariance backward adjoint sweep computing `ψ_k = [ψ_{k, x}; ψ_{k, P}]`. -/
noncomputable def dkfAdjointSweep {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ))
    (rhs : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) : Fin n_t → (nx ⊕ (nx × nx) → ℝ) :=
  adjointSweepBackward n_t (dkfAdjointSubdiagSeq op x₀ P₀ z y) rhs

lemma dkfAdjointSweep_def {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ))
    (rhs : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) :
    dkfAdjointSweep op x₀ P₀ z y rhs =
      adjointSweepBackward n_t (dkfAdjointSubdiagSeq op x₀ P₀ z y) rhs := by rfl

/-- Unique backward-sweep solvability of the coupled DKF block lower-bidiagonal adjoint system. -/
theorem dkfAdjointSystem_eq_iff {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y ψ rhs : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) :
    blockVecMulVec n_t
      (blockTransposeVec n_t (Matrix.blockBidiag n_t (dkfAdjointSubdiagSeq op x₀ P₀ z y))) ψ =
      rhs ↔ ψ = dkfAdjointSweep op x₀ P₀ z y rhs := by
  rw [dkfAdjointSweep_def]
  exact blockVecMulVec_transpose_blockBidiag_eq_iff n_t (dkfAdjointSubdiagSeq op x₀ P₀ z y) ψ rhs

/-- Terminal step of the coupled adjoint sweep (`p.val + 1 = n_t`): `ψ_p = rhs_p`. -/
@[simp, grind =] theorem dkfAdjointSweep_last {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y rhs : Fin n_t → (nx ⊕ (nx × nx) → ℝ))
    {p : Fin n_t} (hp : p.val + 1 = n_t) :
    dkfAdjointSweep op x₀ P₀ z y rhs p = rhs p := by
  rw [dkfAdjointSweep_def]
  exact adjointSweepBackward_last n_t (dkfAdjointSubdiagSeq op x₀ P₀ z y) rhs hp

/-- State-block backward recurrence of the coupled adjoint sweep. -/
theorem dkfAdjointSweep_step_state {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y rhs : Fin n_t → (nx ⊕ (nx × nx) → ℝ))
    {p : Fin n_t} (hp : p.val + 1 < n_t) :
    (fun i ↦ dkfAdjointSweep op x₀ P₀ z y rhs p (Sum.inl i)) =
      (fun i ↦ rhs p (Sum.inl i)) +
        ((1 - kalmanStepGain (op.F (p.val + 2)) (op.H (p.val + 2)) (op.Q (p.val + 2))
            (op.R (p.val + 2)) ((dkfAugStateEquiv nx).symm (y p)).2 * op.H (p.val + 2)) *
          op.F (p.val + 2))ᵀ *ᵥ
        (fun i ↦ dkfAdjointSweep op x₀ P₀ z y rhs ⟨p.val + 1, hp⟩ (Sum.inl i)) := by
  have hstep := adjointSweepBackward_step n_t (dkfAdjointSubdiagSeq op x₀ P₀ z y) rhs hp
  have hprev : prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y ⟨p.val + 1, hp⟩ = y p :=
    prevStepVal_eq_succ_idx _ _ p.isLt rfl
  ext i
  have hi := congr_fun hstep (Sum.inl i)
  rw [dkfAdjointSweep_def, hi, dkfAdjointSubdiagSeq_of_lt _ _ _ _ _ hp, hprev]
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, dkfAdjointSubdiagBlock_inl_inl, dkfAdjointSubdiagBlock_inr_inl,
    zero_mul, Finset.sum_const_zero, add_zero, Matrix.neg_apply, neg_mul,
    Finset.sum_neg_distrib, sub_neg_eq_add]

/-- Covariance-block backward recurrence of the coupled adjoint sweep. -/
theorem dkfAdjointSweep_step_cov {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y rhs : Fin n_t → (nx ⊕ (nx × nx) → ℝ))
    {p : Fin n_t} (hp : p.val + 1 < n_t) :
    let xPrev := ((dkfAugStateEquiv nx).symm (y p)).1
    let PPrev := ((dkfAugStateEquiv nx).symm (y p)).2
    let F := op.F (p.val + 2); let B := op.B (p.val + 2); let H := op.H (p.val + 2)
    let u := op.u (p.val + 2); let f := op.f (p.val + 2)
    let Q := op.Q (p.val + 2); let R := op.R (p.val + 2); let z' := z (p.val + 2)
    let xPred := F *ᵥ xPrev + B *ᵥ u + f
    let PPred := F * PPrev * Fᵀ + Q
    let S := H * PPred * Hᵀ + R
    let K := kalmanStepGain F H Q R PPrev
    let AxP := -(Matrix.rowVecKronecker ((Hᵀ * S⁻¹) *ᵥ (z' - H *ᵥ xPred)) (1 - K * H) * (F ⊗ₖ F))
    let APP := ((PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F)
    (fun ij ↦ dkfAdjointSweep op x₀ P₀ z y rhs p (Sum.inr ij)) =
      (fun ij ↦ rhs p (Sum.inr ij)) -
        AxPᵀ *ᵥ (fun i ↦ dkfAdjointSweep op x₀ P₀ z y rhs ⟨p.val + 1, hp⟩ (Sum.inl i)) -
        APPᵀ *ᵥ (fun kl ↦ dkfAdjointSweep op x₀ P₀ z y rhs ⟨p.val + 1, hp⟩ (Sum.inr kl)) := by
  dsimp only
  have hstep := adjointSweepBackward_step n_t (dkfAdjointSubdiagSeq op x₀ P₀ z y) rhs hp
  have hprev : prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y ⟨p.val + 1, hp⟩ = y p :=
    prevStepVal_eq_succ_idx _ _ p.isLt rfl
  ext ij
  have hij := congr_fun hstep (Sum.inr ij)
  rw [dkfAdjointSweep_def, hij, dkfAdjointSubdiagSeq_of_lt _ _ _ _ _ hp, hprev]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, dkfAdjointSubdiagBlock_inl_inr, dkfAdjointSubdiagBlock_inr_inr]
  ring

end SubdiagAndGlobalJac

end Papers.arxiv_2509_07474
