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

public import Papers.arxiv_2509_07474.AdjointSensitivity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# End-to-End Transition-Matrix Field-Inversion Sensitivity, Witnesses, and Errata Counterexamples

Formalization of the concrete end-to-end Differentiable Kalman Filter (DKF) field-inversion
optimization sensitivity with respect to the stacked transition matrices
`d = [vec(F̂_1), …, vec(F̂_{n_t})]` (`\label{eq:opt}`, `\label{Subsubsec:Field inv.}`,
`\label{subsubsec:Sensitivity computation}`, lines 354–427), intended-domain `Fin 2` witnesses,
and compiling counterexamples to the two `k|k-1` vs. `k-1` subscript substitutions in
`\label{eq:sensitivity}` / Appendix B of Yuan Wu and Sicheng He, *DKFNet: Differentiable Kalman
Filter for Field Inversion and Machine Learning* (`arXiv:2509.07474v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Transition-matrix parameterization & filtered augmented trajectory** (`\label{eq:opt}`):
  `dkfWithTransition`, `dkfFilteredAugTrajectory`, `dkfTransitionGlobalResidual`,
  `dkfTransitionAdjointVec`.
- **End-to-end transition-matrix sensitivity theorems** (`\label{eq:opt}`, `\label{eq:adjoint}`,
  Eq. (17)): `coordGrad_dkfTransitionFieldInversionSqLoss`,
  `rowGrad_dkfTransitionFieldInversionSqLoss`, `coordGrad_dkfTransitionFieldInversionNormLoss`.
- **Intended-domain `Fin 2` witnesses & errata counterexamples**:
  `exists_dkf_jacobian_and_adjoint_sweep_fin_two`,
  `exists_dkf_transition_sensitivity_fin_two`,
  `exists_dkf_errata_counterexample_xP_fin_two`,
  `exists_dkf_errata_counterexample_PP_fin_two`.

## Source correspondence

- `\label{Subsubsec:Field inv.}`, `\label{eq:opt}` (lines 354–410) and
  `\label{subsubsec:Sensitivity computation}`, `\label{eq:adjoint}` (lines 421–535):
  `dkfWithTransition`, `dkfFilteredAugTrajectory`, `dkfTransitionGlobalResidual`,
  `dkfTransitionAdjointVec`, `coordGrad_dkfTransitionFieldInversionSqLoss`,
  `rowGrad_dkfTransitionFieldInversionSqLoss`, `coordGrad_dkfTransitionFieldInversionNormLoss`,
  `exists_dkf_jacobian_and_adjoint_sweep_fin_two`, `exists_dkf_transition_sensitivity_fin_two`.
- `\label{eq:sensitivity}` (lines 525–529) and Appendix B `\label{eq:Akk-1xP}`,
  `\label{eq:Akk-1PP}` (lines 1379–1453, 1489–1493):
  `exists_dkf_errata_counterexample_xP_fin_two`, `exists_dkf_errata_counterexample_PP_fin_two`.
  (See `README.md#formalization-notes` for discussion of the `k|k-1` vs. `k-1` subscript
  discrepancies.)
-/

public section

namespace Papers.arxiv_2509_07474

open AdjointSensitivity Filter Matrix Set Topology
open ProbabilityTheory (IsWellPosedStateSpaceCov isWellPosedStateSpaceCov_iff kalmanFilterGain)
open scoped Kronecker Matrix

/-! ### 1. End-to-End Transition-Matrix Field-Inversion Sensitivity (`d = [vec(F̂_1), …]`) -/

section TransitionFieldInversionSensitivity

variable {nx nu nz : Type*}

/-- State-space operator family substituting the stacked design vector
`d = [vec(F̂_1), …, vec(F̂_{n_t})] : Fin n_t × (nx × nx) → ℝ` for `op.F 1, …, op.F n_t` while
holding `B, H, u, f, Q, R` fixed (`\label{eq:opt}`, lines 354–409). -/
noncomputable def dkfWithTransition {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (d : Fin n_t × (nx × nx) → ℝ) : LinearStateSpaceOperators nx nu nz where
  F m := if hm : 0 < m ∧ m ≤ n_t then
      (Matrix.vecLinearEquiv ℝ nx nx).symm (fun ij ↦ d (⟨m - 1, by omega⟩, ij))
    else op.F m
  B := op.B
  H := op.H
  u := op.u
  f := op.f
  Q := op.Q
  R := op.R

@[simp, grind =] lemma dkfWithTransition_F_succ_of_lt {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (d : Fin n_t × (nx × nx) → ℝ)
    {k : ℕ} (hk : k < n_t) :
    (dkfWithTransition op d).F (k + 1) =
      (Matrix.vecLinearEquiv ℝ nx nx).symm (fun ij ↦ d (⟨k, hk⟩, ij)) := by
  have hm : 0 < k + 1 ∧ k + 1 ≤ n_t := ⟨Nat.succ_pos k, Nat.succ_le_of_lt hk⟩
  simp [dkfWithTransition, hm]

@[simp, grind =] lemma dkfWithTransition_B {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (d : Fin n_t × (nx × nx) → ℝ) : (dkfWithTransition op d).B = op.B := by rfl
@[simp, grind =] lemma dkfWithTransition_H {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (d : Fin n_t × (nx × nx) → ℝ) : (dkfWithTransition op d).H = op.H := by rfl
@[simp, grind =] lemma dkfWithTransition_u {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (d : Fin n_t × (nx × nx) → ℝ) : (dkfWithTransition op d).u = op.u := by rfl
@[simp, grind =] lemma dkfWithTransition_f {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (d : Fin n_t × (nx × nx) → ℝ) : (dkfWithTransition op d).f = op.f := by rfl
@[simp, grind =] lemma dkfWithTransition_Q {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (d : Fin n_t × (nx × nx) → ℝ) : (dkfWithTransition op d).Q = op.Q := by rfl
@[simp, grind =] lemma dkfWithTransition_R {n_t : ℕ} (op : LinearStateSpaceOperators nx nu nz)
    (d : Fin n_t × (nx × nx) → ℝ) : (dkfWithTransition op d).R = op.R := by rfl

private def dSlotProjCLM {n_t : ℕ} (k : Fin n_t) :
    (Fin n_t × (nx × nx) → ℝ) →L[ℝ] (nx × nx → ℝ) where
  toFun d ij := d (k, ij)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun ij ↦ continuous_apply (k, ij)

private def dSlotCLM {n_t : ℕ} (k : Fin n_t) :
    (Fin n_t × (nx × nx) → ℝ) →L[ℝ] Matrix nx nx ℝ :=
  (vecSymmCLM nx nx).comp (dSlotProjCLM k)

private lemma differentiableAt_dkfWithTransition_F {n_t : ℕ} [Finite nx]
    (op : LinearStateSpaceOperators nx nu nz) (m : ℕ) (d : Fin n_t × (nx × nx) → ℝ) :
    DifferentiableAt ℝ (fun d' ↦ (dkfWithTransition op d').F m) d := by
  cases nonempty_fintype nx
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  by_cases hm : 0 < m ∧ m ≤ n_t
  · have hlt : m - 1 < n_t := by omega
    have heq : (fun d' ↦ (dkfWithTransition op d').F m) = dSlotCLM (n_t := n_t) ⟨m - 1, hlt⟩ := by
      ext d' i j; simp [dkfWithTransition, hm, dSlotCLM, dSlotProjCLM]
    rw [heq]; exact (dSlotCLM (n_t := n_t) ⟨m - 1, hlt⟩).differentiableAt
  · have heq : (fun d' : Fin n_t × (nx × nx) → ℝ ↦ (dkfWithTransition op d').F m) =
        fun _ ↦ op.F m := by
      ext d' i j; simp [dkfWithTransition, hm]
    rw [heq]; exact differentiableAt_const _

variable [Fintype nx] [Fintype nu] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Stacked augmented filtered trajectory `y_k = [x̂_{k+1}; vec(P_{k+1})]` over `k : Fin n_t`. -/
noncomputable def dkfFilteredAugTrajectory {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) : Fin n_t → (nx ⊕ (nx × nx) → ℝ) := fun k ↦
  dkfAugStateEquiv nx (dkfFilteredState op x₀ P₀ z (k.val + 1), dkfFilteredCov op P₀ (k.val + 1))

@[simp, grind =] lemma dkfFilteredAugTrajectory_apply {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (k : Fin n_t) :
    dkfFilteredAugTrajectory op x₀ P₀ z k = dkfAugStateEquiv nx
      (dkfFilteredState op x₀ P₀ z (k.val + 1), dkfFilteredCov op P₀ (k.val + 1)) := by rfl

private lemma differentiableAt_dkfFiltered_of_wellPosed {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)))
    (d : Fin n_t × (nx × nx) → ℝ) (m : ℕ) :
    DifferentiableAt ℝ (fun d' ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z m) d ∧
      DifferentiableAt ℝ (fun d' ↦ dkfFilteredCov (dkfWithTransition op d') P₀ m) d := by
  let D := Fin n_t × (nx × nx) → ℝ
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  let _ : NormedAddCommGroup (Matrix nx nz ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nz ℝ) := Matrix.normedSpace
  induction m with
  | zero =>
    simp only [dkfFilteredState_zero, dkfFilteredCov_zero]
    exact ⟨differentiableAt_const x₀, differentiableAt_const P₀⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hPk⟩
    have hF := (differentiableAt_dkfWithTransition_F op (k + 1) d).hasFDerivAt
    have hPPred_diff : DifferentiableAt ℝ
        (fun d' : D ↦ dkfPredictedCov (dkfWithTransition op d') P₀ k) d := by
      have heq : (fun d' : D ↦ dkfPredictedCov (dkfWithTransition op d') P₀ k) = fun d' : D ↦
          (dkfWithTransition op d').F (k + 1) * dkfFilteredCov (dkfWithTransition op d') P₀ k *
            ((dkfWithTransition op d').F (k + 1))ᵀ + op.Q (k + 1) := by
        ext d' i j; simp [dkfPredictedCov_apply]
      rw [heq]
      exact ((hasFDerivAt_matrix_mul (hasFDerivAt_matrix_mul hF hPk.hasFDerivAt)
        (hasFDerivAt_matrix_transpose hF)).add_const (op.Q (k + 1))).differentiableAt
    have hCov_d : IsWellPosedStateSpaceCov P₀
        (fun j ↦ (dkfWithTransition op d).Q (j + 1))
        (fun j ↦ (dkfWithTransition op d).R (j + 1)) := hCov
    have hS : IsUnit (op.H (k + 1) * dkfPredictedCov (dkfWithTransition op d) P₀ k *
        (op.H (k + 1))ᵀ + op.R (k + 1)) := by
      simpa [dkfInnovCov_apply] using isUnit_dkfInnovCov hCov_d k
    have hK_diff : DifferentiableAt ℝ
        (fun d' : D ↦ dkfGain (dkfWithTransition op d') P₀ k) d := by
      have heq : (fun d' : D ↦ dkfGain (dkfWithTransition op d') P₀ k) =
          fun d' : D ↦ kalmanFilterGain (op.H (k + 1)) (op.R (k + 1))
            (dkfPredictedCov (dkfWithTransition op d') P₀ k) := by
        ext d' i j; simp [dkfGain_apply, dkfInnovCov_apply]
      rw [heq]
      exact ((hasFDerivAt_kalmanFilterGain (op.H (k + 1)) (op.R (k + 1)) hS).comp d
        hPPred_diff.hasFDerivAt).differentiableAt
    have h1KH := ((mulRightCLM nx nz nx (op.H (k + 1))).hasFDerivAt.comp d
      hK_diff.hasFDerivAt).const_sub (1 : Matrix nx nx ℝ)
    have hxPred_diff : DifferentiableAt ℝ
        (fun d' : D ↦ dkfPredictedState (dkfWithTransition op d') x₀ P₀ z k) d := by
      have heq : (fun d' : D ↦ dkfPredictedState (dkfWithTransition op d') x₀ P₀ z k) =
          fun d' : D ↦ (dkfWithTransition op d').F (k + 1) *ᵥ
            dkfFilteredState (dkfWithTransition op d') x₀ P₀ z k +
            op.B (k + 1) *ᵥ op.u (k + 1) + op.f (k + 1) := by
        ext d' i; simp [dkfPredictedState_apply]
      rw [heq]
      exact (((hasFDerivAt_matrix_mulVec hF hxk.hasFDerivAt).add_const _).add_const
        _).differentiableAt
    have hInnov_diff : DifferentiableAt ℝ
        (fun d' : D ↦ dkfInnovation (dkfWithTransition op d') x₀ P₀ z k) d := by
      have heq : (fun d' : D ↦ dkfInnovation (dkfWithTransition op d') x₀ P₀ z k) = fun d' : D ↦
          z (k + 1) - op.H (k + 1) *ᵥ dkfPredictedState (dkfWithTransition op d') x₀ P₀ z k := by
        ext d' i; simp [dkfInnovation_apply]
      rw [heq]
      exact (((mulVecLeftCLM nz nx (op.H (k + 1))).hasFDerivAt.comp d
        hxPred_diff.hasFDerivAt).const_sub _).differentiableAt
    have hx_succ : DifferentiableAt ℝ
        (fun d' : D ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k + 1)) d := by
      have heq : (fun d' : D ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k + 1)) =
          fun d' : D ↦ dkfPredictedState (dkfWithTransition op d') x₀ P₀ z k +
            dkfGain (dkfWithTransition op d') P₀ k *ᵥ
              dkfInnovation (dkfWithTransition op d') x₀ P₀ z k :=
        funext fun d' ↦ dkfFilteredState_succ _ _ _ _ _
      rw [heq]
      exact (hxPred_diff.hasFDerivAt.add
        (hasFDerivAt_matrix_mulVec hK_diff.hasFDerivAt hInnov_diff.hasFDerivAt)).differentiableAt
    have hP_succ : DifferentiableAt ℝ
        (fun d' : D ↦ dkfFilteredCov (dkfWithTransition op d') P₀ (k + 1)) d := by
      have heq : (fun d' : D ↦ dkfFilteredCov (dkfWithTransition op d') P₀ (k + 1)) = fun d' : D ↦
          (1 - dkfGain (dkfWithTransition op d') P₀ k * op.H (k + 1)) *
            dkfPredictedCov (dkfWithTransition op d') P₀ k :=
        funext fun d' ↦ dkfFilteredCov_succ _ _ _
      rw [heq]; exact (hasFDerivAt_matrix_mul h1KH hPPred_diff.hasFDerivAt).differentiableAt
    exact ⟨hx_succ, hP_succ⟩

private lemma prevStepVal_dkfFilteredAugTrajectory {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (k : Fin n_t) :
    (dkfAugStateEquiv nx).symm
      (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
        (dkfFilteredAugTrajectory op x₀ P₀ z) k) =
      (dkfFilteredState op x₀ P₀ z k.val, dkfFilteredCov op P₀ k.val) := by
  rcases k with ⟨_ | m, hm⟩
  · change (dkfAugStateEquiv nx).symm (dkfAugStateEquiv nx (x₀, P₀)) = _
    rw [(dkfAugStateEquiv nx).symm_apply_apply, dkfFilteredState_zero, dkfFilteredCov_zero]
  · change (dkfAugStateEquiv nx).symm
      (dkfFilteredAugTrajectory op x₀ P₀ z ⟨m, Nat.lt_of_succ_lt hm⟩) = _
    rw [dkfFilteredAugTrajectory_apply, (dkfAugStateEquiv nx).symm_apply_apply]

private def augProjInrVecCLM : (nx ⊕ (nx × nx) → ℝ) →L[ℝ] (nx × nx → ℝ) where
  toFun v jk := v (Sum.inr jk)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun jk ↦ continuous_apply (Sum.inr jk)

private def augProjInrCLM : (nx ⊕ (nx × nx) → ℝ) →L[ℝ] Matrix nx nx ℝ :=
  (vecSymmCLM nx nx).comp augProjInrVecCLM

private lemma differentiableAt_uncurry_transition_res {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)))
    (d : Fin n_t × (nx × nx) → ℝ) :
    let yMap := fun d' ↦ blockFlattenEquiv n_t (nx ⊕ (nx × nx))
      (dkfFilteredAugTrajectory (dkfWithTransition op d') x₀ P₀ z)
    DifferentiableAt ℝ
      (Function.uncurry fun y_flat d' ↦
        blockFlattenEquiv n_t (nx ⊕ (nx × nx))
          (dkfAugGlobalResidual (dkfWithTransition op d') x₀ P₀ z
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm y_flat)))
      (yMap d, d) := by
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  let _ : NormedAddCommGroup (Matrix nx nz ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nz ℝ) := Matrix.normedSpace
  intro yMap
  let I := Fin n_t × (nx ⊕ (nx × nx))
  let D := Fin n_t × (nx × nx)
  let pt : (I → ℝ) × (D → ℝ) := (yMap d, d)
  refine differentiableAt_pi.mpr fun ⟨k, b⟩ ↦ ?_
  have hF_diff : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦ (dkfWithTransition op p.2).F (k.val + 1)) pt :=
    show DifferentiableAt ℝ ((fun d' ↦ (dkfWithTransition op d').F (k.val + 1)) ∘ Prod.snd) pt from
      (differentiableAt_dkfWithTransition_F op (k.val + 1) d).comp pt differentiableAt_snd
  have hyPrev_diff : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦
        prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k) pt := by
    rcases k with ⟨_ | m, hm⟩
    · exact differentiableAt_const (dkfAugStateEquiv nx (x₀, P₀))
    · refine differentiableAt_pi.mpr fun bi ↦ ?_
      change DifferentiableAt ℝ (fun p : (I → ℝ) × (D → ℝ) ↦
        p.1 (⟨m, Nat.lt_of_succ_lt hm⟩, bi)) pt
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
        (⟨m, Nat.lt_of_succ_lt hm⟩, bi)).comp
        (ContinuousLinearMap.fst ℝ (I → ℝ) (D → ℝ))).differentiableAt
  have hxPrev_diff : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦
        ((dkfAugStateEquiv nx).symm
          (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).1) pt := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simpa only [dkfAugStateEquiv_symm_fst] using differentiableAt_pi.mp hyPrev_diff (Sum.inl i)
  have hPPrev_diff : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦
        ((dkfAugStateEquiv nx).symm
          (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2) pt := by
    have heq : (fun p : (I → ℝ) × (D → ℝ) ↦
        ((dkfAugStateEquiv nx).symm
          (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2) =
        fun p ↦ augProjInrCLM
          (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k) := by
      ext p i j; simp [dkfAugStateEquiv_symm_snd, augProjInrCLM, augProjInrVecCLM]
    rw [heq]; exact augProjInrCLM.differentiableAt.comp pt hyPrev_diff
  have hyCurr_diff : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦
        (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k) pt :=
    differentiableAt_pi.mpr fun bi ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (k, bi)).comp
        (ContinuousLinearMap.fst ℝ (I → ℝ) (D → ℝ))).differentiableAt
  have hxCurr_diff : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦
        ((dkfAugStateEquiv nx).symm
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).1) pt := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simpa only [dkfAugStateEquiv_symm_fst] using differentiableAt_pi.mp hyCurr_diff (Sum.inl i)
  have hPCurr_diff : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦
        ((dkfAugStateEquiv nx).symm
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).2) pt := by
    have heq : (fun p : (I → ℝ) × (D → ℝ) ↦
        ((dkfAugStateEquiv nx).symm
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).2) =
        fun p ↦ augProjInrCLM ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k) := by
      ext p i j; simp [dkfAugStateEquiv_symm_snd, augProjInrCLM, augProjInrVecCLM]
    rw [heq]; exact augProjInrCLM.differentiableAt.comp pt hyCurr_diff
  have hPPred := (hasFDerivAt_matrix_mul
    (hasFDerivAt_matrix_mul hF_diff.hasFDerivAt hPPrev_diff.hasFDerivAt)
    (hasFDerivAt_matrix_transpose hF_diff.hasFDerivAt)).add_const (op.Q (k.val + 1))
  have hPPrev_val : ((dkfAugStateEquiv nx).symm
      (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
        ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm pt.1) k)).2 =
      dkfFilteredCov (dkfWithTransition op d) P₀ k.val := by
    have hsymm : (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm pt.1 =
        dkfFilteredAugTrajectory (dkfWithTransition op d) x₀ P₀ z :=
      (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm_apply_apply _
    rw [hsymm, prevStepVal_dkfFilteredAugTrajectory]
  have hCov_d : IsWellPosedStateSpaceCov P₀
      (fun j ↦ (dkfWithTransition op d).Q (j + 1))
      (fun j ↦ (dkfWithTransition op d).R (j + 1)) := hCov
  have hS : IsUnit (op.H (k.val + 1) *
      ((dkfWithTransition op pt.2).F (k.val + 1) *
        ((dkfAugStateEquiv nx).symm
          (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm pt.1) k)).2 *
        ((dkfWithTransition op pt.2).F (k.val + 1))ᵀ + op.Q (k.val + 1)) *
      (op.H (k.val + 1))ᵀ + op.R (k.val + 1)) := by
    rw [hPPrev_val]
    simpa [dkfInnovCov_apply, dkfPredictedCov_apply, pt] using isUnit_dkfInnovCov hCov_d k.val
  have hK := (hasFDerivAt_kalmanFilterGain (op.H (k.val + 1)) (op.R (k.val + 1)) hS).comp pt hPPred
  have h1KH := ((mulRightCLM nx nz nx (op.H (k.val + 1))).hasFDerivAt.comp pt hK).const_sub
    (1 : Matrix nx nx ℝ)
  have hxPred := ((hasFDerivAt_matrix_mulVec hF_diff.hasFDerivAt hxPrev_diff.hasFDerivAt).add_const
    (op.B (k.val + 1) *ᵥ op.u (k.val + 1))).add_const (op.f (k.val + 1))
  have hState : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦
        kalmanStateStepResidual ((dkfWithTransition op p.2).F (k.val + 1)) (op.B (k.val + 1))
          (op.H (k.val + 1)) (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1))
          (op.R (k.val + 1)) (z (k.val + 1))
          ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).1
          ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2
          ((dkfAugStateEquiv nx).symm
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).1) pt := by
    have heqS : (fun p : (I → ℝ) × (D → ℝ) ↦
        kalmanStateStepResidual ((dkfWithTransition op p.2).F (k.val + 1)) (op.B (k.val + 1))
          (op.H (k.val + 1)) (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1))
          (op.R (k.val + 1)) (z (k.val + 1))
          ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).1
          ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2
          ((dkfAugStateEquiv nx).symm
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).1) =
        fun p ↦ (((dkfAugStateEquiv nx).symm
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).1 -
          (1 - kalmanStepGain ((dkfWithTransition op p.2).F (k.val + 1)) (op.H (k.val + 1))
            (op.Q (k.val + 1)) (op.R (k.val + 1))
            ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
              ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2 * op.H (k.val + 1)) *ᵥ
            ((dkfWithTransition op p.2).F (k.val + 1) *ᵥ
              ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
                ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).1 +
              op.B (k.val + 1) *ᵥ op.u (k.val + 1) + op.f (k.val + 1))) -
          kalmanStepGain ((dkfWithTransition op p.2).F (k.val + 1)) (op.H (k.val + 1))
            (op.Q (k.val + 1)) (op.R (k.val + 1))
            ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
              ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2 *ᵥ z (k.val + 1) :=
      funext fun _ ↦ kalmanStateStepResidual_def _ _ _ _ _ _ _ _ _ _ _
    rw [heqS]
    exact ((hxCurr_diff.hasFDerivAt.sub (hasFDerivAt_matrix_mulVec h1KH hxPred)).sub
      ((mulVecRightCLM nx nz (z (k.val + 1))).hasFDerivAt.comp pt hK)).differentiableAt
  have hCovVec : DifferentiableAt ℝ
      (fun p : (I → ℝ) × (D → ℝ) ↦
        (kalmanCovStepResidual ((dkfWithTransition op p.2).F (k.val + 1)) (op.H (k.val + 1))
          (op.Q (k.val + 1)) (op.R (k.val + 1))
          ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2
          ((dkfAugStateEquiv nx).symm
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).2).vec) pt := by
    have heqC : (fun p : (I → ℝ) × (D → ℝ) ↦
        (kalmanCovStepResidual ((dkfWithTransition op p.2).F (k.val + 1)) (op.H (k.val + 1))
          (op.Q (k.val + 1)) (op.R (k.val + 1))
          ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2
          ((dkfAugStateEquiv nx).symm
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).2).vec) =
        fun p ↦ (((dkfAugStateEquiv nx).symm
            ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1 k)).2 -
          (1 - kalmanStepGain ((dkfWithTransition op p.2).F (k.val + 1)) (op.H (k.val + 1))
            (op.Q (k.val + 1)) (op.R (k.val + 1))
            ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
              ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2 * op.H (k.val + 1)) *
            ((dkfWithTransition op p.2).F (k.val + 1) *
              ((dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
                ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm p.1) k)).2 *
              ((dkfWithTransition op p.2).F (k.val + 1))ᵀ + op.Q (k.val + 1))).vec :=
      funext fun _ ↦ congr_arg Matrix.vec (kalmanCovStepResidual_def _ _ _ _ _ _)
    rw [heqC]
    exact (hasFDerivAt_matrix_vec
      (hPCurr_diff.hasFDerivAt.sub (hasFDerivAt_matrix_mul h1KH hPPred))).differentiableAt
  rcases b with i | ij
  · refine (differentiableAt_pi.mp hState i).congr_of_eventuallyEq (Eventually.of_forall ?_)
    rintro ⟨y_flat, d'⟩
    simp only [Function.uncurry_apply_pair, blockFlattenEquiv_apply, dkfAugGlobalResidual_apply,
      dkfAugStepResidual_inl, dkfWithTransition_B, dkfWithTransition_H, dkfWithTransition_u,
      dkfWithTransition_f, dkfWithTransition_Q, dkfWithTransition_R]
  · refine (differentiableAt_pi.mp hCovVec ij).congr_of_eventuallyEq (Eventually.of_forall ?_)
    rintro ⟨y_flat, d'⟩
    simp only [Function.uncurry_apply_pair, blockFlattenEquiv_apply, dkfAugGlobalResidual_apply,
      dkfAugStepResidual_inr, dkfWithTransition_H, dkfWithTransition_Q, dkfWithTransition_R]

/-- Flattened global augmented Kalman residual parameterized by the stacked transition-matrix
design vector `d = [vec(F̂_1), …, vec(F̂_{n_t})]`. -/
noncomputable def dkfTransitionGlobalResidual {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (yFlat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ)
    (d : Fin n_t × (nx × nx) → ℝ) : Fin n_t × (nx ⊕ (nx × nx)) → ℝ :=
  blockFlattenEquiv n_t (nx ⊕ (nx × nx))
    (dkfAugGlobalResidual (dkfWithTransition op d) x₀ P₀ z
      ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm yFlat))

lemma dkfTransitionGlobalResidual_def {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) :
    dkfTransitionGlobalResidual op x₀ P₀ z = fun yFlat d ↦
      blockFlattenEquiv n_t (nx ⊕ (nx × nx))
        (dkfAugGlobalResidual (dkfWithTransition op d) x₀ P₀ z
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm yFlat)) := by rfl

@[simp, grind =] lemma dkfTransitionGlobalResidual_apply {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (yFlat : Fin n_t × (nx ⊕ (nx × nx)) → ℝ)
    (d : Fin n_t × (nx × nx) → ℝ) (kb : Fin n_t × (nx ⊕ (nx × nx))) :
    dkfTransitionGlobalResidual op x₀ P₀ z yFlat d kb =
      blockFlattenEquiv n_t (nx ⊕ (nx × nx))
        (dkfAugGlobalResidual (dkfWithTransition op d) x₀ P₀ z
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm yFlat)) kb := by rfl

/-- Flattened coupled state-covariance adjoint vector `ψ` solving `(∂r/∂y)ᵀ ψ = (∂f/∂y)ᵀ`
along `dkfFilteredAugTrajectory (dkfWithTransition op d) x₀ P₀ z`. -/
noncomputable def dkfTransitionAdjointVec {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (d : Fin n_t × (nx × nx) → ℝ) : Fin n_t × (nx ⊕ (nx × nx)) → ℝ :=
  let yBlk := dkfFilteredAugTrajectory (dkfWithTransition op d) x₀ P₀ z
  let yFlat := blockFlattenEquiv n_t (nx ⊕ (nx × nx)) yBlk
  let rhsBlk := (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm
    (coordGrad (dkfAugSqLoss (dkfWithTransition op d) z) yFlat)
  blockFlattenEquiv n_t (nx ⊕ (nx × nx))
    (dkfAdjointSweep (dkfWithTransition op d) x₀ P₀ z yBlk rhsBlk)

lemma dkfTransitionAdjointVec_def {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (d : Fin n_t × (nx × nx) → ℝ) :
    dkfTransitionAdjointVec op x₀ P₀ z d =
      let yBlk := dkfFilteredAugTrajectory (dkfWithTransition op d) x₀ P₀ z
      let yFlat := blockFlattenEquiv n_t (nx ⊕ (nx × nx)) yBlk
      let rhsBlk := (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm
        (coordGrad (dkfAugSqLoss (dkfWithTransition op d) z) yFlat)
      blockFlattenEquiv n_t (nx ⊕ (nx × nx))
        (dkfAdjointSweep (dkfWithTransition op d) x₀ P₀ z yBlk rhsBlk) := by rfl

/-- **Concrete DKF Transition-Matrix Field-Inversion Gradient (Squared Loss, Column Form)**:
For any well-posed state-space covariance triple `(P₀, Q, R)`, the total coordinate gradient of
the unrolled Kalman field-inversion squared residual objective with respect to the stacked
transition-matrix parameters `d = [vec(F̂_1), …, vec(F̂_{n_t})]` is given, assuming only
`IsWellPosedStateSpaceCov`, by the coupled backward adjoint sweep `dkfAdjointSweep`:
`df/dd = -(∂r/∂d)ᵀ ψ`. -/
theorem coordGrad_dkfTransitionFieldInversionSqLoss {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)))
    (d : Fin n_t × (nx × nx) → ℝ) :
    coordGrad (fun d' ↦ dkfFieldInversionSqLoss (dkfWithTransition op d') z
      (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))) d =
      -((partialJacU (dkfTransitionGlobalResidual op x₀ P₀ z)
        (blockFlattenEquiv n_t (nx ⊕ (nx × nx))
          (dkfFilteredAugTrajectory (dkfWithTransition op d) x₀ P₀ z)) d)ᵀ *ᵥ
        dkfTransitionAdjointVec op x₀ P₀ z d) := by
  rw [dkfTransitionGlobalResidual_def, dkfTransitionAdjointVec_def]
  let yMap : (Fin n_t × (nx × nx) → ℝ) → (Fin n_t × (nx ⊕ (nx × nx)) → ℝ) := fun d' ↦
    blockFlattenEquiv n_t (nx ⊕ (nx × nx))
      (dkfFilteredAugTrajectory (dkfWithTransition op d') x₀ P₀ z)
  have hres_ev : ∀ᶠ d' in 𝓝 d,
      blockFlattenEquiv n_t (nx ⊕ (nx × nx))
        (dkfAugGlobalResidual (dkfWithTransition op d') x₀ P₀ z
          ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (yMap d'))) = 0 := by
    refine Eventually.of_forall fun d' ↦ ?_
    rw [(blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm_apply_apply]
    have hzero : dkfAugGlobalResidual (dkfWithTransition op d') x₀ P₀ z
        (dkfFilteredAugTrajectory (n_t := n_t) (dkfWithTransition op d') x₀ P₀ z) = 0 :=
      (dkfAugGlobalResidual_eq_zero_iff _ _ _ _ _).mpr fun _ ↦ rfl
    rw [hzero, map_zero]
  have hy : DifferentiableAt ℝ yMap d := by
    refine differentiableAt_pi.mpr fun ⟨k, b⟩ ↦ ?_
    rcases differentiableAt_dkfFiltered_of_wellPosed op x₀ P₀ z hCov d (k.val + 1) with ⟨hx, hP⟩
    rcases b with i | ⟨j, l⟩
    · have heq : (fun d' ↦ yMap d' (k, Sum.inl i)) =
          fun d' ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1) i := by
        ext d'; simp [yMap]
      rw [heq]; exact differentiableAt_pi.mp hx i
    · have heq : (fun d' ↦ yMap d' (k, Sum.inr (j, l))) =
          fun d' ↦ dkfFilteredCov (dkfWithTransition op d') P₀ (k.val + 1) l j := by
        ext d'; simp [yMap, Matrix.vec]
      rw [heq]; exact differentiableAt_pi.mp (differentiableAt_pi.mp hP l) j
  have hS : ∀ k : Fin n_t, 0 < k.val →
      IsUnit ((dkfWithTransition op d).H (k.val + 1) *
        ((dkfWithTransition op d).F (k.val + 1) *
          ((dkfAugStateEquiv nx).symm
            (prevStepVal (dkfAugStateEquiv nx (x₀, P₀))
              ((blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm (yMap d)) k)).2 *
          ((dkfWithTransition op d).F (k.val + 1))ᵀ + (dkfWithTransition op d).Q (k.val + 1)) *
        ((dkfWithTransition op d).H (k.val + 1))ᵀ + (dkfWithTransition op d).R (k.val + 1)) := by
    intro k _
    rw [(blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm_apply_apply,
      prevStepVal_dkfFilteredAugTrajectory]
    have hCov_d : IsWellPosedStateSpaceCov P₀
        (fun j ↦ (dkfWithTransition op d).Q (j + 1))
        (fun j ↦ (dkfWithTransition op d).R (j + 1)) := hCov
    simpa [dkfInnovCov_apply, dkfPredictedCov_apply] using isUnit_dkfInnovCov hCov_d k.val
  have hdesign := coordGrad_dkfDesignSqLoss (dkfWithTransition op) op.H (fun _ _ ↦ rfl) x₀ P₀ z
    hres_ev (differentiableAt_uncurry_transition_res op x₀ P₀ z hCov d) hy hS
  have hfn : (fun d' ↦ dkfFieldInversionSqLoss (dkfWithTransition op d') z
      (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))) =
      fun d' ↦ dkfAugSqLoss (dkfWithTransition op d') z (yMap d') := by
    ext d'; rw [dkfAugSqLoss_def]
    congr 1; ext k i; simp [yMap]
  rw [hfn]
  simpa [yMap, (blockFlattenEquiv n_t (nx ⊕ (nx × nx))).symm_apply_apply] using hdesign

/-- **Concrete DKF Transition-Matrix Field-Inversion Gradient (`1 × n_d` Row Form,
`\label{eq:adjoint}`)**: `df/dd = -ψᵀ (∂r/∂d)` on `dkfFilteredState` / `dkfFilteredCov`. -/
theorem rowGrad_dkfTransitionFieldInversionSqLoss {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)))
    (d : Fin n_t × (nx × nx) → ℝ) :
    Matrix.of (fun (_ : Unit) j ↦
      coordGrad (fun d' ↦ dkfFieldInversionSqLoss (dkfWithTransition op d') z
        (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))) d j) =
      -(Matrix.of (fun (_ : Unit) i ↦ dkfTransitionAdjointVec op x₀ P₀ z d i) *
        partialJacU (dkfTransitionGlobalResidual op x₀ P₀ z)
          (blockFlattenEquiv n_t (nx ⊕ (nx × nx))
            (dkfFilteredAugTrajectory (dkfWithTransition op d) x₀ P₀ z)) d) := by
  have hcol := coordGrad_dkfTransitionFieldInversionSqLoss op x₀ P₀ z hCov d
  ext ⟨⟩ j
  have hj := congr_fun hcol j
  simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply, Pi.neg_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply] at hj ⊢
  rw [hj]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Concrete DKF Transition-Matrix Field-Inversion Gradient (`ℓ²`-Norm Objective,
`\label{eq:opt}`)**: total gradient of `‖e(d)‖₂` at any `d` where the observation mismatch is
nonzero (`dkfFieldInversionNormLoss ... ≠ 0`). -/
theorem coordGrad_dkfTransitionFieldInversionNormLoss {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)))
    {d : Fin n_t × (nx × nx) → ℝ}
    (hne : dkfFieldInversionNormLoss (dkfWithTransition op d) z
      (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d) x₀ P₀ z (k.val + 1)) ≠ 0) :
    let eNorm := dkfFieldInversionNormLoss (dkfWithTransition op d) z
      (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d) x₀ P₀ z (k.val + 1))
    coordGrad (fun d' ↦ dkfFieldInversionNormLoss (dkfWithTransition op d') z
      (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))) d =
      -((2 * eNorm)⁻¹ • ((partialJacU (dkfTransitionGlobalResidual op x₀ P₀ z)
        (blockFlattenEquiv n_t (nx ⊕ (nx × nx))
          (dkfFilteredAugTrajectory (dkfWithTransition op d) x₀ P₀ z)) d)ᵀ *ᵥ
        dkfTransitionAdjointVec op x₀ P₀ z d)) := by
  dsimp only
  let sqFn := fun d' : Fin n_t × (nx × nx) → ℝ ↦
    dkfFieldInversionSqLoss (dkfWithTransition op d') z
      (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))
  have hsq_diff : DifferentiableAt ℝ sqFn d := by
    have heq : sqFn = fun d' ↦ ∑ k : Fin n_t, ∑ r : nz,
        ((∑ j : nx, op.H (k.val + 1) r j *
          dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1) j) -
          z (k.val + 1) r) ^ 2 := by
      ext d'; simp [sqFn, dkfFieldInversionSqLoss_eq_sum_sq, dkfObsResidual_apply,
        Matrix.mulVec, dotProduct]
    rw [heq]
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun r _ ↦ ?_
    refine (DifferentiableAt.sub ?_ (differentiableAt_const _)).pow 2
    refine DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.const_mul ?_ _
    exact differentiableAt_pi.mp
      (differentiableAt_dkfFiltered_of_wellPosed op x₀ P₀ z hCov d (k.val + 1)).1 j
  have hsq_ne : sqFn d ≠ 0 := fun h0 ↦ hne (by
    rw [dkfFieldInversionNormLoss_def, show dkfFieldInversionSqLoss _ _ _ = sqFn d from rfl,
      h0, Real.sqrt_zero])
  have hsqrt := hsq_diff.hasFDerivAt.sqrt hsq_ne
  have heq_norm : (fun d' ↦ dkfFieldInversionNormLoss (dkfWithTransition op d') z
      (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))) =
      fun d' ↦ Real.sqrt (sqFn d') := by
    ext d'; rw [dkfFieldInversionNormLoss_def]
  rw [heq_norm]
  have hcol := coordGrad_dkfTransitionFieldInversionSqLoss op x₀ P₀ z hCov d
  ext j
  have hj := congr_fun hcol j
  rw [coordGrad_apply] at hj ⊢
  rw [hsqrt.fderiv, smul_apply, smul_eq_mul, ← hsq_diff.hasFDerivAt.fderiv]
  change 1 / (2 * Real.sqrt (sqFn d)) * (fderiv ℝ sqFn d) (Pi.single j 1) = _
  rw [hj]
  have hrt : Real.sqrt (sqFn d) = dkfFieldInversionNormLoss (dkfWithTransition op d) z
      (fun k : Fin n_t ↦ dkfFilteredState (dkfWithTransition op d) x₀ P₀ z (k.val + 1)) := by
    rw [dkfFieldInversionNormLoss_def]
  rw [hrt]
  simp [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]

end TransitionFieldInversionSensitivity

/-! ### 2. Intended-Domain `Fin 2` Witnesses and Errata Counterexamples -/

section WitnessesAndErrata

private def sensF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
private def sensH : Matrix (Fin 2) (Fin 2) ℝ := 1
private def sensP0 : Matrix (Fin 2) (Fin 2) ℝ := 1
private def sensQ : Matrix (Fin 2) (Fin 2) ℝ := 1
private def sensR : Matrix (Fin 2) (Fin 2) ℝ := 1

private def sensOp : LinearStateSpaceOperators (Fin 2) (Fin 2) (Fin 2) where
  F := fun _ ↦ sensF
  B := fun _ ↦ 0
  H := fun _ ↦ sensH
  u := fun _ ↦ 0
  f := fun _ ↦ 0
  Q := fun _ ↦ sensQ
  R := fun _ ↦ sensR

private lemma sensPPred_eq :
    sensF * sensP0 * sensFᵀ + sensQ = Matrix.of ![![3, 1], ![1, 2]] := by
  ext i j
  simp only [sensP0, sensQ, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, sensF, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma sensS_eq :
    sensH * (sensF * sensP0 * sensFᵀ + sensQ) * sensHᵀ + sensR =
      Matrix.of ![![4, 1], ![1, 3]] := by
  rw [sensPPred_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [sensH, sensR] <;> norm_num

private noncomputable def sensSInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ) / 11, (-1 : ℝ) / 11], ![(-1 : ℝ) / 11, (4 : ℝ) / 11]]

private lemma sensS_isUnit :
    IsUnit (sensH * (sensF * sensP0 * sensFᵀ + sensQ) * sensHᵀ + sensR) := by
  rw [sensS_eq, Matrix.isUnit_iff_isUnit_det]
  have hdet : (Matrix.of ![![(4 : ℝ), 1], ![1, 3]]).det = 11 := by
    simp [Matrix.det_fin_two]; norm_num
  rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma sensS_inv_eq :
    (sensH * (sensF * sensP0 * sensFᵀ + sensQ) * sensHᵀ + sensR)⁻¹ = sensSInv := by
  refine Matrix.inv_eq_right_inv ?_; rw [sensS_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sensSInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma sensOneSubKH_eq :
    1 - kalmanStepGain sensF sensH sensQ sensR sensP0 * sensH = sensSInv := by
  rw [kalmanStepGain_eq, sensS_inv_eq, sensPPred_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sensH, sensSInv] <;> norm_num

private lemma sensS_isSymm :
    (sensH * (sensF * sensP0 * sensFᵀ + sensQ) * sensHᵀ + sensR).IsSymm := by
  rw [sensS_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma sensPPred_isSymm : (sensF * sensP0 * sensFᵀ + sensQ).IsSymm := by
  rw [sensPPred_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma sens_isWellPosedStateSpaceCov :
    IsWellPosedStateSpaceCov sensP0 (fun k ↦ sensOp.Q (k + 1)) (fun k ↦ sensOp.R (k + 1)) := by
  rw [isWellPosedStateSpaceCov_iff]
  exact ⟨Matrix.PosDef.one.posSemidef, fun _ ↦ Matrix.PosDef.one.posSemidef,
    fun _ ↦ Matrix.PosDef.one⟩

/-- Intended-domain `Fin 2` witness jointly verifying well-posed covariances, all 8 analytic
Jacobian blocks (`A_{k, k}` and `A_{k, k-1}`), symmetry/invertibility of `S` and `PPred`, and the
coupled `n_t = 2` backward adjoint sweep with nontrivial state-covariance cross-coupling (`ψ 0 ≠
rhs 0` and `ψ 0 (Sum.inr (0, 0)) ≠ 0` even when `rhs_P = 0`). -/
theorem exists_dkf_jacobian_and_adjoint_sweep_fin_two :
    ∃ (op : LinearStateSpaceOperators (Fin 2) (Fin 2) (Fin 2))
      (xPrev xCurr : Fin 2 → ℝ) (PPrev PCurr : Matrix (Fin 2) (Fin 2) ℝ)
      (z : ℕ → Fin 2 → ℝ)
      (y rhs ψ : Fin 2 → (Fin 2 ⊕ (Fin 2 × Fin 2) → ℝ)),
      let F := op.F 1; let B := op.B 1; let H := op.H 1
      let u := op.u 1; let f := op.f 1; let Q := op.Q 1; let R := op.R 1
      let xPred := F *ᵥ xPrev + B *ᵥ u + f
      let PPred := F * PPrev * Fᵀ + Q
      let S := H * PPred * Hᵀ + R
      let K := kalmanStepGain F H Q R PPrev
      IsWellPosedStateSpaceCov PPrev (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) ∧
      F ≠ 1 ∧ IsUnit S ∧ S.IsSymm ∧ PPred.IsSymm ∧
      coordJacobian (fun x' ↦ kalmanStateStepResidual F B H u f Q R (z 1) xPrev PPrev x')
        xCurr = 1 ∧
      matrixVecActionJac (fun _ : Matrix (Fin 2) (Fin 2) ℝ ↦
        kalmanStateStepResidual F B H u f Q R (z 1) xPrev PPrev xCurr) PCurr = 0 ∧
      coordJacobian (fun _ : Fin 2 → ℝ ↦
        (kalmanCovStepResidual F H Q R PPrev PCurr).vec) xCurr = 0 ∧
      matrixCoordJac (fun P' ↦ kalmanCovStepResidual F H Q R PPrev P') PCurr = 1 ∧
      coordJacobian (fun x' ↦ kalmanStateStepResidual F B H u f Q R (z 1) x' PPrev xCurr)
        xPrev = -((1 - K * H) * F) ∧
      coordJacobian (fun _ : Fin 2 → ℝ ↦
        (kalmanCovStepResidual F H Q R PPrev PCurr).vec) xPrev = 0 ∧
      matrixVecActionJac (fun P' ↦ kalmanStateStepResidual F B H u f Q R (z 1) xPrev P' xCurr)
        PPrev = -(Matrix.rowVecKronecker ((Hᵀ * S⁻¹) *ᵥ (z 1 - H *ᵥ xPred)) (1 - K * H) *
          (F ⊗ₖ F)) ∧
      matrixCoordJac (fun P' ↦ kalmanCovStepResidual F H Q R P' PCurr) PPrev =
        ((PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F) ∧
      blockVecMulVec 2
        (blockTransposeVec 2 (Matrix.blockBidiag 2 (dkfAdjointSubdiagSeq op xPrev PPrev z y)))
        ψ = rhs ∧
      ψ = dkfAdjointSweep op xPrev PPrev z y rhs ∧
      ψ 0 ≠ rhs 0 ∧ (∀ ij, rhs 0 (Sum.inr ij) = 0) ∧ ψ 0 (Sum.inr (0, 0)) ≠ 0 := by
  let xPrev : Fin 2 → ℝ := ![0, 1]
  let xCurr : Fin 2 → ℝ := ![1, 1]
  let z : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let y : Fin 2 → (Fin 2 ⊕ (Fin 2 × Fin 2) → ℝ) :=
    fun _ ↦ dkfAugStateEquiv (Fin 2) (xPrev, sensP0)
  let rhs : Fin 2 → (Fin 2 ⊕ (Fin 2 × Fin 2) → ℝ) := fun _ ↦ Sum.elim ![1, 0] 0
  let ψ := dkfAdjointSweep sensOp xPrev sensP0 z y rhs
  have hFne : sensOp.F 1 ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; simp [sensOp, sensF] at h01
  have hψcov0 : ψ 0 (Sum.inr (0, 0)) ≠ 0 := by
    have hp0 : (0 : Fin 2).val + 1 < 2 := by decide
    have hcov := congr_fun (dkfAdjointSweep_step_cov sensOp xPrev sensP0 z y rhs hp0) (0, 0)
    have hlast : dkfAdjointSweep sensOp xPrev sensP0 z y rhs ⟨(0 : Fin 2).val + 1, hp0⟩ =
        rhs ⟨(0 : Fin 2).val + 1, hp0⟩ :=
      dkfAdjointSweep_last sensOp xPrev sensP0 z y rhs rfl
    change ψ 0 (Sum.inr (0, 0)) = _ at hcov
    rw [hlast] at hcov
    have hval : ψ 0 (Sum.inr (0, 0)) = (-9 : ℝ) / 121 := by
      rw [hcov]
      dsimp only [sensOp, y, rhs, xPrev, z]
      simp only [dkfAugStateEquiv_symm_fst, dkfAugStateEquiv_symm_snd,
        dkfAugStateEquiv_apply_inl, dkfAugStateEquiv_apply_inr, Matrix.vecLinearEquiv_symm_vec,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.sub_apply, Matrix.mulVec_zero,
        zero_sub]
      rw [sensS_inv_eq, sensOneSubKH_eq]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.neg_apply,
        Matrix.mul_apply, Matrix.rowVecKronecker_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, sensF, sensH, sensSInv, Matrix.of_apply,
        Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue, Pi.sub_apply]
      norm_num
    rw [hval]; norm_num
  have hψne : ψ 0 ≠ rhs 0 := fun h ↦ hψcov0 (by rw [h]; simp [rhs])
  refine ⟨sensOp, xPrev, xCurr, sensP0, sensP0, z, y, rhs, ψ, sens_isWellPosedStateSpaceCov,
    hFne, sensS_isUnit, sensS_isSymm, sensPPred_isSymm,
    coordJacobian_kalmanStateStepResidual_curr _ _ _ _ _ _ _ _ _ _ _,
    matrixVecActionJac_kalmanStateStepResidual_curr _ _ _ _ _ _ _ _ _ _ _ _,
    coordJacobian_kalmanCovStepResidual_curr _ _ _ _ _ _ _,
    matrixCoordJac_kalmanCovStepResidual_curr _ _ _ _ _ _,
    coordJacobian_kalmanStateStepResidual_prev _ _ _ _ _ _ _ _ _ _ _,
    coordJacobian_kalmanCovStepResidual_prev_state _ _ _ _ _ _ _,
    matrixVecActionJac_kalmanStateStepResidual_prev _ _ _ _ _ _ _ _ _ _ sensS_isUnit,
    matrixCoordJac_kalmanCovStepResidual_prev _ _ _ _ _ sensS_isUnit,
    (dkfAdjointSystem_eq_iff sensOp xPrev sensP0 z y ψ rhs).mpr rfl,
    rfl, hψne, fun _ ↦ rfl, hψcov0⟩

/-- Intended-domain `Fin 2` (`n_t = 2`) witness jointly instantiating the end-to-end
transition-matrix sensitivity theorems (`coordGrad_dkfTransitionFieldInversionSqLoss`,
`rowGrad_dkfTransitionFieldInversionSqLoss`, and `coordGrad_dkfTransitionFieldInversionNormLoss`)
with non-identity transition matrix and strictly positive observation mismatch (`eNorm ≠ 0`). -/
theorem exists_dkf_transition_sensitivity_fin_two :
    ∃ (op : LinearStateSpaceOperators (Fin 2) (Fin 2) (Fin 2))
      (x₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (z : ℕ → Fin 2 → ℝ)
      (d : Fin 2 × (Fin 2 × Fin 2) → ℝ),
      let yFlat := blockFlattenEquiv 2 (Fin 2 ⊕ (Fin 2 × Fin 2))
        (dkfFilteredAugTrajectory (dkfWithTransition op d) x₀ P₀ z)
      let ψ := dkfTransitionAdjointVec op x₀ P₀ z d
      let eNorm := dkfFieldInversionNormLoss (dkfWithTransition op d) z
        (fun k : Fin 2 ↦ dkfFilteredState (dkfWithTransition op d) x₀ P₀ z (k.val + 1))
      IsWellPosedStateSpaceCov P₀ (fun k ↦ op.Q (k + 1)) (fun k ↦ op.R (k + 1)) ∧
      (dkfWithTransition op d).F 1 ≠ 1 ∧
      eNorm ≠ 0 ∧
      coordGrad (fun d' ↦ dkfFieldInversionSqLoss (dkfWithTransition op d') z
        (fun k : Fin 2 ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))) d =
        -((partialJacU (dkfTransitionGlobalResidual op x₀ P₀ z) yFlat d)ᵀ *ᵥ ψ) ∧
      Matrix.of (fun (_ : Unit) j ↦
        coordGrad (fun d' ↦ dkfFieldInversionSqLoss (dkfWithTransition op d') z
          (fun k : Fin 2 ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))) d j) =
        -(Matrix.of (fun (_ : Unit) i ↦ ψ i) *
          partialJacU (dkfTransitionGlobalResidual op x₀ P₀ z) yFlat d) ∧
      coordGrad (fun d' ↦ dkfFieldInversionNormLoss (dkfWithTransition op d') z
        (fun k : Fin 2 ↦ dkfFilteredState (dkfWithTransition op d') x₀ P₀ z (k.val + 1))) d =
        -((2 * eNorm)⁻¹ •
          ((partialJacU (dkfTransitionGlobalResidual op x₀ P₀ z) yFlat d)ᵀ *ᵥ ψ)) := by
  let x₀ : Fin 2 → ℝ := ![0, 1]
  let z : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let d : Fin 2 × (Fin 2 × Fin 2) → ℝ := fun ⟨_, ij⟩ ↦ sensF.vec ij
  have hF1 : (dkfWithTransition sensOp d).F 1 = sensF := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, dkfWithTransition_F_succ_of_lt sensOp d (by decide)]
    exact Matrix.vecLinearEquiv_symm_vec sensF
  have hFne : (dkfWithTransition sensOp d).F 1 ≠ 1 := by
    rw [hF1]; intro h; have h01 := congr_fun (congr_fun h 0) 1; simp [sensF] at h01
  have hne : dkfFieldInversionNormLoss (dkfWithTransition sensOp d) z
      (fun k : Fin 2 ↦ dkfFilteredState (dkfWithTransition sensOp d) x₀ sensP0 z (k.val + 1)) ≠
      0 := by
    rw [ne_eq, dkfFieldInversionNormLoss_eq_zero_iff]
    intro hall
    have h0 := congr_fun (hall 0) 0
    rw [dkfWithTransition_H, dkfFilteredState_succ, dkfPredictedState_apply, dkfInnovation_apply,
      dkfPredictedState_apply, dkfGain_apply, dkfInnovCov_apply, dkfPredictedCov_apply] at h0
    simp only [Fin.val_zero, Nat.zero_add, dkfFilteredState_zero, dkfFilteredCov_zero, hF1,
      dkfWithTransition_B, dkfWithTransition_H, dkfWithTransition_u, dkfWithTransition_f,
      dkfWithTransition_Q, dkfWithTransition_R] at h0
    dsimp only [sensOp, x₀, z] at h0
    rw [sensS_inv_eq, sensPPred_eq] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, sensF, sensH, sensSInv, Matrix.of_apply, Matrix.one_apply,
      Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨sensOp, x₀, sensP0, z, d, sens_isWellPosedStateSpaceCov, hFne, hne,
    coordGrad_dkfTransitionFieldInversionSqLoss sensOp x₀ sensP0 z sens_isWellPosedStateSpaceCov d,
    rowGrad_dkfTransitionFieldInversionSqLoss sensOp x₀ sensP0 z sens_isWellPosedStateSpaceCov d,
    coordGrad_dkfTransitionFieldInversionNormLoss sensOp x₀ sensP0 z sens_isWellPosedStateSpaceCov
      hne⟩

/-- **Errata Counterexample (a) on `Fin 2`**: replacing `z - H *ᵥ xPred` by `z - H *ᵥ xPrev`
in `A_{k, k-1, x, P}` fails whenever `xPred ≠ xPrev` (`\label{eq:sensitivity}`,
`\label{eq:Akk-1xP}`). -/
theorem exists_dkf_errata_counterexample_xP_fin_two :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (u f : Fin 2 → ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (z xPrev xCurr : Fin 2 → ℝ)
      (PPrev : Matrix (Fin 2) (Fin 2) ℝ),
      let xPred := F *ᵥ xPrev + B *ᵥ u + f
      let PPred := F * PPrev * Fᵀ + Q
      let S := H * PPred * Hᵀ + R
      let K := kalmanStepGain F H Q R PPrev
      PPrev.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      IsUnit S ∧ S.IsSymm ∧ PPred.IsSymm ∧ xPred ≠ xPrev ∧
      matrixVecActionJac
        (fun P' ↦ kalmanStateStepResidual F B H u f Q R z xPrev P' xCurr) PPrev ≠
        -(Matrix.rowVecKronecker ((Hᵀ * S⁻¹) *ᵥ (z - H *ᵥ xPrev)) (1 - K * H) * (F ⊗ₖ F)) := by
  let xPrev : Fin 2 → ℝ := ![0, 1]
  let z : Fin 2 → ℝ := ![0, 1]
  refine ⟨sensF, 0, sensH, 0, 0, sensQ, sensR, z, xPrev, 0, sensP0,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    sensS_isUnit, sensS_isSymm, sensPPred_isSymm, ?_, ?_⟩
  · intro heq
    have h0 := congr_fun heq 0
    simp [sensF, xPrev] at h0
  · rw [matrixVecActionJac_kalmanStateStepResidual_prev sensF 0 sensH 0 0 sensQ sensR z xPrev 0
      sensS_isUnit]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) (0, 0)
    rw [sensS_inv_eq, sensOneSubKH_eq] at h00
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.rowVecKronecker_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, sensF, sensH, sensSInv, xPrev, z, Matrix.of_apply,
      Matrix.one_apply, Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h00
    norm_num at h00

/-- **Errata Counterexample (b) on `Fin 2`**: replacing `PPredᵀ` by `PPrevᵀ` in
`A_{k, k-1, P, P}` fails under positive definite `PPrev, Q, R` and `F ≠ 1`
(`\label{eq:sensitivity}`, `\label{eq:Akk-1PP}`). -/
theorem exists_dkf_errata_counterexample_PP_fin_two :
    ∃ (F H Q R PPrev PCurr : Matrix (Fin 2) (Fin 2) ℝ),
      let PPred := F * PPrev * Fᵀ + Q
      let S := H * PPred * Hᵀ + R
      let K := kalmanStepGain F H Q R PPrev
      PPrev.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      F ≠ 1 ∧ Q ≠ 0 ∧ IsUnit S ∧ S.IsSymm ∧ PPred.IsSymm ∧
      matrixCoordJac (fun P' ↦ kalmanCovStepResidual F H Q R P' PCurr) PPrev ≠
        ((PPrevᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F) := by
  refine ⟨sensF, sensH, sensQ, sensR, sensP0, 0,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    ?_, ?_, sensS_isUnit, sensS_isSymm, sensPPred_isSymm, ?_⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1; simp [sensF] at h01
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; simp [sensQ] at h00
  · rw [matrixCoordJac_kalmanCovStepResidual_prev sensF sensH sensQ sensR 0 sensS_isUnit]
    intro heq
    have h00 := congr_fun (congr_fun heq (0, 0)) (0, 0)
    rw [sensS_inv_eq, sensOneSubKH_eq, sensPPred_eq] at h00
    simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, sensF, sensH, sensP0, sensSInv, Matrix.of_apply,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h00
    norm_num at h00

end WitnessesAndErrata

end Papers.arxiv_2509_07474
