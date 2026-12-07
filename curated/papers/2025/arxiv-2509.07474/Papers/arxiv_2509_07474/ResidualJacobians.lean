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

public import PaperLib.Analysis.Calculus.AdjointSensitivity.MatrixVec
public import Papers.arxiv_2509_07474.RocketModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Augmented State-Covariance Residuals and Analytic Block Jacobians

Formalization of the augmented state-covariance coordinates (`\label{eq:yk_def}`, lines 486–515),
analytic block Jacobians of the Kalman step residual (`\label{eq:Akk}`, `\label{eq:Akk-1}`,
`\label{eq:sensitivity}`, lines 460–535; Appendix B `\label{sec:Sensitivity}`,
`\label{eq:Akk-1xx}`–`\label{eq:AkkPP}`, lines 1365–1500), and central finite-difference
consistency across all residual Jacobian blocks (Appendix C
`\label{sec:Verification of sensitivity}`, lines 1505–1578) of Yuan Wu and Sicheng He,
*DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning*
(`arXiv:2509.07474v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- **Augmented coordinates & residual** (`\label{eq:yk_def}`): `dkfAugStateEquiv`,
  `dkfAugStepResidual`, `dkfAugGlobalResidual`, `dkfAugGlobalResidual_eq_kalmanGlobalResidual`,
  `dkfAugGlobalResidual_eq_zero_iff`.
- **Analytic residual Jacobian blocks** (`\label{eq:Akk}`, `\label{eq:Akk-1}`,
  `\label{eq:sensitivity}`, `\label{eq:Akk-1xx}`–`\label{eq:AkkPP}`):
  `coordJacobian_kalmanStateStepResidual_curr`, `matrixVecActionJac_kalmanStateStepResidual_curr`,
  `coordJacobian_kalmanCovStepResidual_curr`, `matrixCoordJac_kalmanCovStepResidual_curr`,
  `hasFDerivAt_kalmanFilterGain`, `matrixCoordJac_kalmanFilterGain`,
  `matrixCoordJac_kalmanFilterGain_of_isSymm`,
  `matrixCoordJac_predictedCov_prev`, `matrixCoordJac_kalmanStepGain`,
  `coordJacobian_kalmanStateStepResidual_prev`, `coordJacobian_kalmanCovStepResidual_prev_state`,
  `matrixVecActionJac_kalmanStateStepResidual_prev`,
  `matrixVecActionJac_kalmanStateStepResidual_prev_eq_chain`,
  `matrixVecActionJac_kalmanStateStepResidual_prev_unit`,
  `matrixCoordJac_kalmanCovStepResidual_prev`,
  `matrixCoordJac_kalmanCovStepResidual_prev_of_isSymm`.
- **Central finite-difference consistency** (`\label{sec:Verification of sensitivity}`,
  `\label{fig:jacobian_error_all}`): `tendsto_centralDiffJacobian_coordJacobian`,
  `centralDiffJacobian_kalmanCovStepResidual_curr`,
  `tendsto_centralDiffJacobian_kalmanStateStepResidual_prev_cov`,
  `tendsto_centralDiffJacobian_kalmanCovStepResidual_prev`.

## Source correspondence

- `\label{eq:yk_def}` (lines 486–515): `dkfAugStateEquiv`, `dkfAugStepResidual`,
  `dkfAugGlobalResidual`, `dkfAugGlobalResidual_eq_kalmanGlobalResidual`,
  `dkfAugGlobalResidual_eq_zero_iff`.
- `\label{eq:Akk}`, `\label{eq:Akk-1}`, `\label{eq:sensitivity}` (lines 460–535) and Appendix B
  `\label{sec:Sensitivity}`, `\label{eq:Akk-1xx}`–`\label{eq:AkkPP}` (lines 1365–1500):
  `coordJacobian_kalmanStateStepResidual_curr`, `matrixVecActionJac_kalmanStateStepResidual_curr`,
  `coordJacobian_kalmanCovStepResidual_curr`, `matrixCoordJac_kalmanCovStepResidual_curr`,
  `matrixCoordJac_kalmanFilterGain`, `matrixCoordJac_predictedCov_prev`,
  `matrixCoordJac_kalmanStepGain`, `coordJacobian_kalmanStateStepResidual_prev`,
  `coordJacobian_kalmanCovStepResidual_prev_state`,
  `matrixVecActionJac_kalmanStateStepResidual_prev`,
  `matrixCoordJac_kalmanCovStepResidual_prev`,
  `matrixCoordJac_kalmanCovStepResidual_prev_of_isSymm`.
- `\label{sec:Verification of sensitivity}`, `\label{fig:jacobian_error_all}` (lines 1505–1578):
  `tendsto_centralDiffJacobian_coordJacobian`, `centralDiffJacobian_kalmanCovStepResidual_curr`,
  `tendsto_centralDiffJacobian_kalmanStateStepResidual_prev_cov`,
  `tendsto_centralDiffJacobian_kalmanCovStepResidual_prev`.
-/

public section

namespace Papers.arxiv_2509_07474

open AdjointSensitivity Filter Matrix Set Topology
open ProbabilityTheory (kalmanFilterGain kalmanFilterGain_def)
open scoped Kronecker Matrix

/-! ### 1. Augmented State `y_k = [x_k; vec(P_k)]` and Coupled Residual -/

section AugmentedResidual

/-- Linear equivalence `y_k = [x_k; vec(P_k)]` stacking `x : nx → ℝ` on `Sum.inl` and
column-major vectorized covariance `P.vec : nx × nx → ℝ` on `Sum.inr`. -/
def dkfAugStateEquiv (nx : Type*) :
    ((nx → ℝ) × Matrix nx nx ℝ) ≃ₗ[ℝ] (nx ⊕ (nx × nx) → ℝ) where
  toFun p := Sum.elim p.1 p.2.vec
  invFun y := (fun i ↦ y (Sum.inl i),
    (Matrix.vecLinearEquiv ℝ nx nx).symm (fun jk ↦ y (Sum.inr jk)))
  map_add' _ _ := by ext (_ | _) <;> simp [Matrix.vec_add]
  map_smul' _ _ := by ext (_ | _) <;> simp [Matrix.vec_smul]
  left_inv p := by
    rcases p with ⟨x, P⟩
    exact Prod.ext rfl (Matrix.vecLinearEquiv_symm_vec P)
  right_inv y := by
    ext (i | ⟨j, k⟩)
    · rfl
    · exact Matrix.vecLinearEquiv_symm_apply (fun jk ↦ y (Sum.inr jk)) k j

lemma dkfAugStateEquiv_def (nx : Type*) (p : (nx → ℝ) × Matrix nx nx ℝ) :
    dkfAugStateEquiv nx p = Sum.elim p.1 p.2.vec := by rfl
@[simp, grind =] lemma dkfAugStateEquiv_apply_inl {nx : Type*}
    (x : nx → ℝ) (P : Matrix nx nx ℝ) (i : nx) :
    dkfAugStateEquiv nx (x, P) (Sum.inl i) = x i := by rfl
@[simp, grind =] lemma dkfAugStateEquiv_apply_inr {nx : Type*}
    (x : nx → ℝ) (P : Matrix nx nx ℝ) (jk : nx × nx) :
    dkfAugStateEquiv nx (x, P) (Sum.inr jk) = P.vec jk := by rfl
@[simp, grind =] lemma dkfAugStateEquiv_symm_fst {nx : Type*} (y : nx ⊕ (nx × nx) → ℝ) :
    ((dkfAugStateEquiv nx).symm y).1 = fun i ↦ y (Sum.inl i) := by rfl
@[simp, grind =] lemma dkfAugStateEquiv_symm_snd {nx : Type*} (y : nx ⊕ (nx × nx) → ℝ) :
    ((dkfAugStateEquiv nx).symm y).2 =
      (Matrix.vecLinearEquiv ℝ nx nx).symm (fun jk ↦ y (Sum.inr jk)) := by rfl

/-- Vectorizing the covariance component of `(dkfAugStateEquiv nx).symm y` recovers `y ∘ Sum.inr`.
-/
lemma vec_dkfAugStateEquiv_symm_snd {nx : Type*} (y : nx ⊕ (nx × nx) → ℝ) :
    ((dkfAugStateEquiv nx).symm y).2.vec = fun jk ↦ y (Sum.inr jk) := by
  ext ⟨j, k⟩
  exact Matrix.vecLinearEquiv_symm_apply (fun jk ↦ y (Sum.inr jk)) k j

variable {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- Single-step coupled Kalman residual in augmented coordinates `y = [x; vec(P)]`. -/
noncomputable def dkfAugStepResidual (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (z : nz → ℝ) (yPrev yCurr : nx ⊕ (nx × nx) → ℝ) : nx ⊕ (nx × nx) → ℝ :=
  let prev := (dkfAugStateEquiv nx).symm yPrev
  let curr := (dkfAugStateEquiv nx).symm yCurr
  dkfAugStateEquiv nx
    (kalmanStateStepResidual F B H u f Q R z prev.1 prev.2 curr.1,
     kalmanCovStepResidual F H Q R prev.2 curr.2)

lemma dkfAugStepResidual_def (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (z : nz → ℝ) (yPrev yCurr : nx ⊕ (nx × nx) → ℝ) :
    dkfAugStepResidual F B H u f Q R z yPrev yCurr =
      dkfAugStateEquiv nx
        (kalmanStateStepResidual F B H u f Q R z
          ((dkfAugStateEquiv nx).symm yPrev).1 ((dkfAugStateEquiv nx).symm yPrev).2
          ((dkfAugStateEquiv nx).symm yCurr).1,
         kalmanCovStepResidual F H Q R
          ((dkfAugStateEquiv nx).symm yPrev).2 ((dkfAugStateEquiv nx).symm yCurr).2) := by rfl

@[simp, grind =] lemma dkfAugStepResidual_inl (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (z : nz → ℝ) (yPrev yCurr : nx ⊕ (nx × nx) → ℝ) (i : nx) :
    dkfAugStepResidual F B H u f Q R z yPrev yCurr (Sum.inl i) =
      kalmanStateStepResidual F B H u f Q R z
        ((dkfAugStateEquiv nx).symm yPrev).1 ((dkfAugStateEquiv nx).symm yPrev).2
        ((dkfAugStateEquiv nx).symm yCurr).1 i := by rfl

@[simp, grind =] lemma dkfAugStepResidual_inr (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (z : nz → ℝ) (yPrev yCurr : nx ⊕ (nx × nx) → ℝ) (jk : nx × nx) :
    dkfAugStepResidual F B H u f Q R z yPrev yCurr (Sum.inr jk) =
      (kalmanCovStepResidual F H Q R
        ((dkfAugStateEquiv nx).symm yPrev).2 ((dkfAugStateEquiv nx).symm yCurr).2).vec jk := by rfl

/-- Global stacked augmented residual over `Fin n_t → (nx ⊕ (nx × nx) → ℝ)`. -/
noncomputable def dkfAugGlobalResidual {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) :
    Fin n_t → (nx ⊕ (nx × nx) → ℝ) := fun k ↦
  dkfAugStepResidual (op.F (k.val + 1)) (op.B (k.val + 1)) (op.H (k.val + 1))
    (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1)) (op.R (k.val + 1)) (z (k.val + 1))
    (prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y k) (y k)

lemma dkfAugGlobalResidual_def {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) :
    dkfAugGlobalResidual op x₀ P₀ z y = fun k ↦
      dkfAugStepResidual (op.F (k.val + 1)) (op.B (k.val + 1)) (op.H (k.val + 1))
        (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1)) (op.R (k.val + 1))
        (z (k.val + 1)) (prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y k) (y k) := by rfl

@[simp, grind =] lemma dkfAugGlobalResidual_apply {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) (k : Fin n_t) :
    dkfAugGlobalResidual op x₀ P₀ z y k =
      dkfAugStepResidual (op.F (k.val + 1)) (op.B (k.val + 1)) (op.H (k.val + 1))
        (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1)) (op.R (k.val + 1))
        (z (k.val + 1)) (prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y k) (y k) := by rfl

private lemma prevStepVal_map {α β : Type*} {n_t : ℕ} (g : α → β) (a₀ : α)
    (a : Fin n_t → α) (k : Fin n_t) :
    prevStepVal (g a₀) (fun j ↦ g (a j)) k = g (prevStepVal a₀ a k) := by
  rcases k with ⟨_ | m, hm⟩ <;> rfl

/-- Stepwise correspondence between `dkfAugGlobalResidual` and `kalmanGlobalResidual`. -/
theorem dkfAugGlobalResidual_eq_kalmanGlobalResidual {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) (k : Fin n_t) :
    dkfAugGlobalResidual op x₀ P₀ z y k =
      dkfAugStateEquiv nx (kalmanGlobalResidual op x₀ P₀ z
        (fun j ↦ ((dkfAugStateEquiv nx).symm (y j)).1)
        (fun j ↦ ((dkfAugStateEquiv nx).symm (y j)).2) k) := by
  have hprev : (dkfAugStateEquiv nx).symm (prevStepVal (dkfAugStateEquiv nx (x₀, P₀)) y k) =
      (prevStepVal x₀ (fun j ↦ ((dkfAugStateEquiv nx).symm (y j)).1) k,
       prevStepVal P₀ (fun j ↦ ((dkfAugStateEquiv nx).symm (y j)).2) k) := by
    have hm := prevStepVal_map (dkfAugStateEquiv nx).symm (dkfAugStateEquiv nx (x₀, P₀)) y k
    rw [(dkfAugStateEquiv nx).symm_apply_apply] at hm
    rw [← hm]
    exact Prod.ext (prevStepVal_map Prod.fst (x₀, P₀) _ k).symm
      (prevStepVal_map Prod.snd (x₀, P₀) _ k).symm
  rw [dkfAugGlobalResidual_apply, dkfAugStepResidual_def, hprev, kalmanGlobalResidual_apply]

/-- Vanishing of `dkfAugGlobalResidual` iff every `y k` matches the stacked filtered pair. -/
theorem dkfAugGlobalResidual_eq_zero_iff {n_t : ℕ}
    (op : LinearStateSpaceOperators nx nu nz) (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (z : ℕ → nz → ℝ) (y : Fin n_t → (nx ⊕ (nx × nx) → ℝ)) :
    dkfAugGlobalResidual op x₀ P₀ z y = 0 ↔
      ∀ k : Fin n_t, y k = dkfAugStateEquiv nx
        (dkfFilteredState op x₀ P₀ z (k.val + 1), dkfFilteredCov op P₀ (k.val + 1)) := by
  let xSeq : Fin n_t → nx → ℝ := fun j ↦ ((dkfAugStateEquiv nx).symm (y j)).1
  let PSeq : Fin n_t → Matrix nx nx ℝ := fun j ↦ ((dkfAugStateEquiv nx).symm (y j)).2
  have hbridge : dkfAugGlobalResidual op x₀ P₀ z y = 0 ↔
      kalmanGlobalResidual op x₀ P₀ z xSeq PSeq = 0 := by
    rw [funext_iff (f := dkfAugGlobalResidual op x₀ P₀ z y) (g := 0),
      funext_iff (f := kalmanGlobalResidual op x₀ P₀ z xSeq PSeq) (g := 0)]
    refine forall_congr' fun k ↦ ?_
    rw [Pi.zero_apply, Pi.zero_apply, dkfAugGlobalResidual_eq_kalmanGlobalResidual]
    exact map_eq_zero_iff (dkfAugStateEquiv nx) (dkfAugStateEquiv nx).injective
  rw [hbridge, kalmanGlobalResidual_eq_zero_iff]
  refine forall_congr' fun k ↦ ⟨fun ⟨hx, hP⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hpair : (dkfAugStateEquiv nx).symm (y k) =
        (dkfFilteredState op x₀ P₀ z (k.val + 1), dkfFilteredCov op P₀ (k.val + 1)) :=
      Prod.ext hx hP
    simpa [hpair] using ((dkfAugStateEquiv nx).apply_symm_apply (y k)).symm
  · have hpair : (dkfAugStateEquiv nx).symm (y k) =
        (dkfFilteredState op x₀ P₀ z (k.val + 1), dkfFilteredCov op P₀ (k.val + 1)) := by
      rw [hy, (dkfAugStateEquiv nx).symm_apply_apply]
    exact ⟨congr_arg Prod.fst hpair, congr_arg Prod.snd hpair⟩

end AugmentedResidual

/-! ### 2. Analytic Jacobian Blocks of the Kalman Residual -/

section AnalyticJacobianBlocks

private lemma coordJacobian_affine_add {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (c : κ → ℝ) (x : ι → ℝ) :
    coordJacobian (fun x' : ι → ℝ ↦ M *ᵥ x' + c) x = M := by
  let p : ι → (ι → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k
  ext i j
  have hmulVec : HasFDerivAt (fun x' : ι → ℝ ↦ (M *ᵥ x') i) (∑ k : ι, M i k • p k) x := by
    change HasFDerivAt (fun x' : ι → ℝ ↦ ∑ k : ι, M i k * x' k) (∑ k : ι, M i k • p k) x
    exact HasFDerivAt.fun_sum fun k _ ↦ (p k).hasFDerivAt.const_mul (M i k)
  rw [coordJacobian_apply]
  change fderiv ℝ (fun x' : ι → ℝ ↦ (M *ᵥ x') i + c i) x (Pi.single j 1) = M i j
  rw [(hmulVec.add_const (c i)).fderiv]
  simp [p, Pi.single_apply]

section DiagonalBlocks

variable {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- Diagonal state-state Jacobian block `A_{k, k, x, x} = I`. -/
theorem coordJacobian_kalmanStateStepResidual_curr
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (xCurr : nx → ℝ) :
    coordJacobian
      (fun xCurr' ↦ kalmanStateStepResidual F B H u f Q R z xPrev PPrev xCurr') xCurr = 1 := by
  let K := kalmanStepGain F H Q R PPrev
  let c : nx → ℝ := -((1 - K * H) *ᵥ (F *ᵥ xPrev + B *ᵥ u + f)) - K *ᵥ z
  have heq : (fun xCurr' ↦ kalmanStateStepResidual F B H u f Q R z xPrev PPrev xCurr') =
      fun xCurr' ↦ (1 : Matrix nx nx ℝ) *ᵥ xCurr' + c := by
    ext xCurr' i; rw [kalmanStateStepResidual_def, Matrix.one_mulVec]; dsimp [c, K]; ring
  rw [heq, coordJacobian_affine_add]

/-- Diagonal state-covariance Jacobian block `A_{k, k, x, P} = 0`. -/
theorem matrixVecActionJac_kalmanStateStepResidual_curr
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (xCurr : nx → ℝ) (PCurr : Matrix nx nx ℝ) :
    matrixVecActionJac
      (fun _ : Matrix nx nx ℝ ↦ kalmanStateStepResidual F B H u f Q R z xPrev PPrev xCurr)
      PCurr = 0 := by
  rw [matrixVecActionJac_def, coordJacobian_const]

/-- Diagonal covariance-state Jacobian block `A_{k, k, P, x} = 0`. -/
theorem coordJacobian_kalmanCovStepResidual_curr
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (PPrev PCurr : Matrix nx nx ℝ) (xCurr : nx → ℝ) :
    coordJacobian
      (fun _ : nx → ℝ ↦ (kalmanCovStepResidual F H Q R PPrev PCurr).vec) xCurr = 0 :=
  coordJacobian_const _ _

/-- Diagonal covariance-covariance Jacobian block `A_{k, k, P, P} = I`. -/
theorem matrixCoordJac_kalmanCovStepResidual_curr
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (PPrev PCurr : Matrix nx nx ℝ) :
    matrixCoordJac (fun PCurr' ↦ kalmanCovStepResidual F H Q R PPrev PCurr') PCurr = 1 := by
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  let C : Matrix nx nx ℝ := -((1 - kalmanStepGain F H Q R PPrev * H) * (F * PPrev * Fᵀ + Q))
  have hf : HasFDerivAt (fun PCurr' ↦ kalmanCovStepResidual F H Q R PPrev PCurr')
      (ContinuousLinearMap.id ℝ (Matrix nx nx ℝ)) PCurr := by
    have heq : (fun PCurr' ↦ kalmanCovStepResidual F H Q R PPrev PCurr') =
        fun PCurr' ↦ PCurr' + C := by
      ext PCurr' i j; rw [kalmanCovStepResidual_def]; simp [C, sub_eq_add_neg]
    rw [heq]
    exact (ContinuousLinearMap.id ℝ (Matrix nx nx ℝ)).hasFDerivAt.add_const C
  rw [matrixCoordJac_of_hasFDerivAt hf (1 : Matrix nx nx ℝ) (1 : Matrix nx nx ℝ)
    (fun _ ↦ by simp)]
  simp

end DiagonalBlocks

section IntermediateJacobians

private def innovCovDerivCLM {nx nz : Type*} [Fintype nx] (H : Matrix nz nx ℝ) :
    Matrix nx nx ℝ →L[ℝ] Matrix nz nz ℝ :=
  (mulRightCLM nz nx nz Hᵀ).comp (mulLeftCLM nz nx nx H)

private lemma hasFDerivAt_kalmanInnovCov {nx nz : Type*} [Fintype nx] [Finite nz]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (PPred : Matrix nx nx ℝ) :
    HasFDerivAt (fun P : Matrix nx nx ℝ ↦ H * P * Hᵀ + R) (innovCovDerivCLM H) PPred := by
  cases nonempty_fintype nz
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  let _ : NormedAddCommGroup (Matrix nz nz ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nz nz ℝ) := Matrix.normedSpace
  exact ((innovCovDerivCLM H).hasFDerivAt (x := PPred)).add_const R

variable {nx nz : Type*} [Fintype nx] [Fintype nz]

/-- Fréchet derivative of `kalmanFilterGain H R` at `PPred` when `S = H * PPred * Hᵀ + R` is
invertible: `dP ↦ (1 - K * H) * dP * (Hᵀ * S⁻¹)` where `K = kalmanFilterGain H R PPred`. -/
theorem hasFDerivAt_kalmanFilterGain [DecidableEq nx] [DecidableEq nz]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    {PPred : Matrix nx nx ℝ} (hS : IsUnit (H * PPred * Hᵀ + R)) :
    HasFDerivAt (kalmanFilterGain H R)
      ((mulRightCLM nx nx nz (Hᵀ * (H * PPred * Hᵀ + R)⁻¹)).comp
        (mulLeftCLM nx nx nx (1 - kalmanFilterGain H R PPred * H))) PPred := by
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  let S := H * PPred * Hᵀ + R
  let K := kalmanFilterGain H R PPred
  have h1 : HasFDerivAt (fun P : Matrix nx nx ℝ ↦ P * Hᵀ)
      (mulRightCLM nx nx nz Hᵀ) PPred :=
    (mulRightCLM nx nx nz Hᵀ).hasFDerivAt
  have h2 : HasFDerivAt (fun P : Matrix nx nx ℝ ↦ (H * P * Hᵀ + R)⁻¹)
      (-(mulLeftRightCLM nz S⁻¹ S⁻¹).comp (innovCovDerivCLM H)) PPred :=
    hasFDerivAt_comp_matrix_inv (hasFDerivAt_kalmanInnovCov H R PPred) hS
  have hprod := hasFDerivAt_matrix_mul h1 h2
  have heq : (fun P ↦ P * Hᵀ * (H * P * Hᵀ + R)⁻¹) = kalmanFilterGain H R :=
    funext fun P ↦ (kalmanFilterGain_def H R P).symm
  rw [heq] at hprod
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun dP ↦ ?_)
  change PPred * Hᵀ * (-(S⁻¹ * (H * dP * Hᵀ) * S⁻¹)) + dP * Hᵀ * S⁻¹ =
    (1 - K * H) * dP * (Hᵀ * S⁻¹)
  have hK : PPred * Hᵀ * S⁻¹ = K := (kalmanFilterGain_def H R PPred).symm
  calc
    PPred * Hᵀ * (-(S⁻¹ * (H * dP * Hᵀ) * S⁻¹)) + dP * Hᵀ * S⁻¹
        = dP * (Hᵀ * S⁻¹) - ((PPred * Hᵀ * S⁻¹) * H) * dP * (Hᵀ * S⁻¹) := by
      simp only [Matrix.mul_neg, Matrix.mul_assoc]; abel
    _ = 1 * dP * (Hᵀ * S⁻¹) - (K * H) * dP * (Hᵀ * S⁻¹) := by
      rw [hK, Matrix.one_mul]
    _ = (1 - K * H) * dP * (Hᵀ * S⁻¹) := by
      rw [Matrix.sub_mul, Matrix.sub_mul]

/-- Vectorized coordinate Jacobian of `P_pred ↦ kalmanFilterGain H R P_pred`:
`matrixCoordJac (kalmanFilterGain H R) PPred = ((S⁻¹)ᵀ * H) ⊗ₖ (1 - K * H)`. -/
theorem matrixCoordJac_kalmanFilterGain [DecidableEq nx] [DecidableEq nz]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    {PPred : Matrix nx nx ℝ} (hS : IsUnit (H * PPred * Hᵀ + R)) :
    matrixCoordJac (kalmanFilterGain H R) PPred =
      (((H * PPred * Hᵀ + R)⁻¹)ᵀ * H) ⊗ₖ (1 - kalmanFilterGain H R PPred * H) := by
  have hf := hasFDerivAt_kalmanFilterGain H R hS
  have hjac := matrixCoordJac_of_hasFDerivAt hf
    (1 - kalmanFilterGain H R PPred * H) (Hᵀ * (H * PPred * Hᵀ + R)⁻¹) (fun _ ↦ rfl)
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hjac

/-- Under symmetry of `S = H * PPred * Hᵀ + R`, `(S⁻¹)ᵀ = S⁻¹` simplifies
`matrixCoordJac (kalmanFilterGain H R) PPred` to `(S⁻¹ * H) ⊗ₖ (1 - K * H)`. -/
theorem matrixCoordJac_kalmanFilterGain_of_isSymm [DecidableEq nx] [DecidableEq nz]
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    {PPred : Matrix nx nx ℝ} (hS : IsUnit (H * PPred * Hᵀ + R))
    (hSSymm : (H * PPred * Hᵀ + R).IsSymm) :
    matrixCoordJac (kalmanFilterGain H R) PPred =
      ((H * PPred * Hᵀ + R)⁻¹ * H) ⊗ₖ (1 - kalmanFilterGain H R PPred * H) := by
  rw [matrixCoordJac_kalmanFilterGain H R hS, Matrix.transpose_nonsing_inv, hSSymm.eq]

/-- Fréchet derivative of the prior covariance map `PPrev ↦ F * PPrev * Fᵀ + Q`. -/
theorem hasFDerivAt_predictedCov_prev (F Q PPrev : Matrix nx nx ℝ) :
    HasFDerivAt (fun P : Matrix nx nx ℝ ↦ F * P * Fᵀ + Q)
      ((mulRightCLM nx nx nx Fᵀ).comp (mulLeftCLM nx nx nx F)) PPrev := by
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  exact (((mulRightCLM nx nx nx Fᵀ).comp
    (mulLeftCLM nx nx nx F)).hasFDerivAt (x := PPrev)).add_const Q

/-- Vectorized coordinate Jacobian of `PPrev ↦ F * PPrev * Fᵀ + Q` equals `F ⊗ₖ F`. -/
theorem matrixCoordJac_predictedCov_prev [DecidableEq nx] (F Q PPrev : Matrix nx nx ℝ) :
    matrixCoordJac (fun P : Matrix nx nx ℝ ↦ F * P * Fᵀ + Q) PPrev = F ⊗ₖ F := by
  have hf := hasFDerivAt_predictedCov_prev F Q PPrev
  simpa [Matrix.transpose_transpose] using matrixCoordJac_of_hasFDerivAt hf F Fᵀ (fun _ ↦ rfl)

/-- Fréchet derivative of `kalmanStepGain F H Q R` at `PPrev` under `IsUnit S`. -/
theorem hasFDerivAt_kalmanStepGain [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    {PPrev : Matrix nx nx ℝ} (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    HasFDerivAt (kalmanStepGain F H Q R)
      (((mulRightCLM nx nx nz (Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹)).comp
        (mulLeftCLM nx nx nx (1 - kalmanStepGain F H Q R PPrev * H))).comp
        ((mulRightCLM nx nx nx Fᵀ).comp (mulLeftCLM nx nx nx F))) PPrev := by
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  exact HasFDerivAt.comp (g := kalmanFilterGain H R) (f := fun P ↦ F * P * Fᵀ + Q) PPrev
    (hasFDerivAt_kalmanFilterGain H R hS) (hasFDerivAt_predictedCov_prev F Q PPrev)

/-- Vectorized coordinate Jacobian of the composite step gain `kalmanStepGain F H Q R` at `PPrev`
equals `(((S⁻¹)ᵀ * H) ⊗ₖ (1 - K * H)) * (F ⊗ₖ F)`. -/
theorem matrixCoordJac_kalmanStepGain [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    {PPrev : Matrix nx nx ℝ} (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    matrixCoordJac (kalmanStepGain F H Q R) PPrev =
      ((((H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹)ᵀ * H) ⊗ₖ
        (1 - kalmanStepGain F H Q R PPrev * H)) * (F ⊗ₖ F) := by
  have hjac := matrixCoordJac_of_hasFDerivAt (hasFDerivAt_kalmanStepGain F H Q R hS)
    ((1 - kalmanStepGain F H Q R PPrev * H) * F)
    (Fᵀ * (Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹))
    (fun dP ↦ by
      simp only [ContinuousLinearMap.comp_apply, mulLeftCLM_apply, mulRightCLM_apply]
      simp only [Matrix.mul_assoc])
  rw [hjac, ← Matrix.mul_kronecker_mul]
  simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

end IntermediateJacobians

section SubdiagonalBlocks

variable {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- Subdiagonal state-state Jacobian block `A_{k, k-1, x, x} = -(I - K_k H_k) F_k`. -/
theorem coordJacobian_kalmanStateStepResidual_prev
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (xCurr : nx → ℝ) :
    coordJacobian
      (fun xPrev' ↦ kalmanStateStepResidual F B H u f Q R z xPrev' PPrev xCurr) xPrev =
      -((1 - kalmanStepGain F H Q R PPrev * H) * F) := by
  let K := kalmanStepGain F H Q R PPrev
  let c : nx → ℝ := xCurr - (1 - K * H) *ᵥ (B *ᵥ u + f) - K *ᵥ z
  have heq : (fun xPrev' ↦ kalmanStateStepResidual F B H u f Q R z xPrev' PPrev xCurr) =
      fun xPrev' ↦ (-((1 - K * H) * F)) *ᵥ xPrev' + c := by
    ext xPrev' i
    rw [kalmanStateStepResidual_def]; dsimp [c, K]
    simp only [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Pi.add_apply,
      Pi.neg_apply]; ring
  rw [heq, coordJacobian_affine_add]

/-- Subdiagonal covariance-state Jacobian block `A_{k, k-1, P, x} = 0`. -/
theorem coordJacobian_kalmanCovStepResidual_prev_state
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    (PPrev PCurr : Matrix nx nx ℝ) (xPrev : nx → ℝ) :
    coordJacobian
      (fun _ : nx → ℝ ↦ (kalmanCovStepResidual F H Q R PPrev PCurr).vec) xPrev = 0 :=
  coordJacobian_const _ _

private lemma rowVecKronecker_mul_kronecker {l m n p q : Type*} [Fintype m] [Fintype n]
    (u : n → ℝ) (P : Matrix l m ℝ) (A : Matrix n p ℝ) (B : Matrix m q ℝ) :
    Matrix.rowVecKronecker u P * (A ⊗ₖ B) = Matrix.rowVecKronecker (Aᵀ *ᵥ u) (P * B) := by
  ext i ⟨r, s⟩
  simp only [Matrix.mul_apply, Matrix.rowVecKronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasFDerivAt_kalmanStateStepResidual_prev_cov
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) {PPrev : Matrix nx nx ℝ} (xCurr : nx → ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    HasFDerivAt
      (fun PPrev' ↦ kalmanStateStepResidual F B H u f Q R z xPrev PPrev' xCurr)
      (-((mulVecRightCLM nx nz (z - H *ᵥ (F *ᵥ xPrev + B *ᵥ u + f))).comp
        (((mulRightCLM nx nx nz (Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹)).comp
          (mulLeftCLM nx nx nx (1 - kalmanStepGain F H Q R PPrev * H))).comp
          ((mulRightCLM nx nx nx Fᵀ).comp (mulLeftCLM nx nx nx F))))) PPrev := by
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  let _ : NormedAddCommGroup (Matrix nx nz ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nz ℝ) := Matrix.normedSpace
  let xPred : nx → ℝ := F *ᵥ xPrev + B *ᵥ u + f
  let v : nz → ℝ := z - H *ᵥ xPred
  have hrewrite : (fun PPrev' ↦ kalmanStateStepResidual F B H u f Q R z xPrev PPrev' xCurr) =
      fun PPrev' ↦ -(kalmanStepGain F H Q R PPrev' *ᵥ v) + (xCurr - xPred) := by
    ext PPrev' i
    rw [kalmanStateStepResidual_def]
    have hvec : (1 - kalmanStepGain F H Q R PPrev' * H) *ᵥ xPred =
        xPred - kalmanStepGain F H Q R PPrev' *ᵥ (H *ᵥ xPred) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hkv : kalmanStepGain F H Q R PPrev' *ᵥ v =
        kalmanStepGain F H Q R PPrev' *ᵥ z - kalmanStepGain F H Q R PPrev' *ᵥ (H *ᵥ xPred) :=
      Matrix.mulVec_sub _ _ _
    change ((xCurr - (1 - kalmanStepGain F H Q R PPrev' * H) *ᵥ xPred -
      kalmanStepGain F H Q R PPrev' *ᵥ z : nx → ℝ) i) =
      (-(kalmanStepGain F H Q R PPrev' *ᵥ v) + (xCurr - xPred)) i
    rw [hvec, hkv]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  rw [hrewrite]
  have hmv := (mulVecRightCLM nx nz v).hasFDerivAt.comp PPrev
    (hasFDerivAt_kalmanStepGain F H Q R hS)
  exact hmv.neg.add_const (xCurr - xPred)

/-- Exact subdiagonal state-covariance Jacobian block `A_{k, k-1, x, P}`:
`matrixVecActionJac (fun PPrev' ↦ kalmanStateStepResidual ... PPrev' xCurr) PPrev` equals
`-(Matrix.rowVecKronecker ((Hᵀ * S⁻¹) *ᵥ (z - H *ᵥ xPred)) (1 - K * H) * (F ⊗ₖ F))`. -/
theorem matrixVecActionJac_kalmanStateStepResidual_prev
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) {PPrev : Matrix nx nx ℝ} (xCurr : nx → ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    let xPred := F *ᵥ xPrev + B *ᵥ u + f
    let S := H * (F * PPrev * Fᵀ + Q) * Hᵀ + R
    let K := kalmanStepGain F H Q R PPrev
    matrixVecActionJac
      (fun PPrev' ↦ kalmanStateStepResidual F B H u f Q R z xPrev PPrev' xCurr) PPrev =
      -(Matrix.rowVecKronecker ((Hᵀ * S⁻¹) *ᵥ (z - H *ᵥ xPred)) (1 - K * H) * (F ⊗ₖ F)) := by
  dsimp only
  have hact := hasFDerivAt_kalmanStateStepResidual_prev_cov F B H u f Q R z xPrev xCurr hS
  have hjac := matrixVecActionJac_of_hasFDerivAt hact
    (-((1 - kalmanStepGain F H Q R PPrev * H) * F))
    (Fᵀ * (Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹))
    (z - H *ᵥ (F *ᵥ xPrev + B *ᵥ u + f))
    (fun dP ↦ by
      simp only [neg_apply, ContinuousLinearMap.comp_apply, mulVecRightCLM_apply,
        mulLeftCLM_apply, mulRightCLM_apply]
      simp only [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mul_assoc])
  rw [hjac, rowVecKronecker_mul_kronecker, Matrix.rowVecKronecker_neg_right, Matrix.mulVec_mulVec]

/-- Chain-rule factorization of `A_{k, k-1, x, P}` through `matrixCoordJac (kalmanStepGain ...)`. -/
theorem matrixVecActionJac_kalmanStateStepResidual_prev_eq_chain
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) {PPrev : Matrix nx nx ℝ} (xCurr : nx → ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    matrixVecActionJac
      (fun PPrev' ↦ kalmanStateStepResidual F B H u f Q R z xPrev PPrev' xCurr) PPrev =
      -(Matrix.rowVecKronecker (z - H *ᵥ (F *ᵥ xPrev + B *ᵥ u + f)) (1 : Matrix nx nx ℝ) *
        (((((H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹)ᵀ * H) ⊗ₖ
          (1 - kalmanStepGain F H Q R PPrev * H)) * (F ⊗ₖ F))) := by
  rw [matrixVecActionJac_kalmanStateStepResidual_prev F B H u f Q R z xPrev xCurr hS,
    ← Matrix.mul_assoc]
  congr 2
  rw [rowVecKronecker_mul_kronecker, Matrix.one_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private lemma hasFDerivAt_kalmanCovStepResidual_prev
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    {PPrev : Matrix nx nx ℝ} (PCurr : Matrix nx nx ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    let PPred := F * PPrev * Fᵀ + Q
    let S := H * PPred * Hᵀ + R
    let K := kalmanStepGain F H Q R PPrev
    HasFDerivAt (fun PPrev' ↦ kalmanCovStepResidual F H Q R PPrev' PCurr)
      (-(((mulLeftCLM nx nx nx (1 - K * H)).comp
          ((mulRightCLM nx nx nx Fᵀ).comp (mulLeftCLM nx nx nx F))) +
        (mulRightCLM nx nx nx PPred).comp
          (-((mulRightCLM nx nz nx H).comp
            (((mulRightCLM nx nx nz (Hᵀ * S⁻¹)).comp
              (mulLeftCLM nx nx nx (1 - K * H))).comp
              ((mulRightCLM nx nx nx Fᵀ).comp (mulLeftCLM nx nx nx F)))))))
      PPrev := by
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  let _ : NormedAddCommGroup (Matrix nx nz ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nz ℝ) := Matrix.normedSpace
  dsimp only
  have hK := hasFDerivAt_kalmanStepGain F H Q R hS
  have hKH : HasFDerivAt (fun PPrev' ↦ kalmanStepGain F H Q R PPrev' * H)
      ((mulRightCLM nx nz nx H).comp
        (((mulRightCLM nx nx nz (Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹)).comp
          (mulLeftCLM nx nx nx (1 - kalmanStepGain F H Q R PPrev * H))).comp
          ((mulRightCLM nx nx nx Fᵀ).comp (mulLeftCLM nx nx nx F)))) PPrev :=
    (mulRightCLM nx nz nx H).hasFDerivAt.comp PPrev hK
  have h1MH := hKH.const_sub (1 : Matrix nx nx ℝ)
  have hprod := hasFDerivAt_matrix_mul h1MH (hasFDerivAt_predictedCov_prev F Q PPrev)
  have heq : (fun PPrev' ↦ kalmanCovStepResidual F H Q R PPrev' PCurr) =
      fun PPrev' ↦ PCurr - (1 - kalmanStepGain F H Q R PPrev' * H) * (F * PPrev' * Fᵀ + Q) :=
    funext fun PPrev' ↦ kalmanCovStepResidual_def F H Q R PPrev' PCurr
  rw [heq]
  exact hprod.const_sub PCurr

/-- Exact subdiagonal covariance-covariance Jacobian block `A_{k, k-1, P, P}`:
`((PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F)`. -/
theorem matrixCoordJac_kalmanCovStepResidual_prev
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    {PPrev : Matrix nx nx ℝ} (PCurr : Matrix nx nx ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    let PPred := F * PPrev * Fᵀ + Q
    let S := H * PPred * Hᵀ + R
    let K := kalmanStepGain F H Q R PPrev
    matrixCoordJac (fun PPrev' ↦ kalmanCovStepResidual F H Q R PPrev' PCurr) PPrev =
      ((PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F) := by
  dsimp only
  let PPred := F * PPrev * Fᵀ + Q
  let S := H * PPred * Hᵀ + R
  let K := kalmanStepGain F H Q R PPrev
  have hres := hasFDerivAt_kalmanCovStepResidual_prev F H Q R PCurr hS
  have hjac := matrixCoordJac_of_hasFDerivAt hres
    ((1 - K * H) * F) (Fᵀ * (Hᵀ * S⁻¹ * H * PPred - 1))
    (fun dP ↦ by
      simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
        mulLeftCLM_apply, mulRightCLM_apply]
      calc
        -(((1 - K * H) * (F * dP * Fᵀ)) +
            (-((1 - K * H) * (F * dP * Fᵀ) * (Hᵀ * S⁻¹) * H)) * PPred)
            = ((1 - K * H) * F * dP) * (Fᵀ * (Hᵀ * S⁻¹ * H * PPred)) -
                ((1 - K * H) * F * dP) * (Fᵀ * 1) := by
          simp only [Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
        _ = (1 - K * H) * F * dP * (Fᵀ * (Hᵀ * S⁻¹ * H * PPred - 1)) := by
          rw [← Matrix.mul_sub, ← Matrix.mul_sub])
  have hQtrans : (Fᵀ * (Hᵀ * S⁻¹ * H * PPred - 1))ᵀ =
      (PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F := by
    simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hjac, hQtrans]

/-- Symmetric Joseph-envelope simplification of `A_{k, k-1, P, P}`: when `S` and `PPred` are
symmetric and `S` is invertible, `A_{k, k-1, P, P} = -(((1 - K * H) * F) ⊗ₖ ((1 - K * H) * F))`.
-/
theorem matrixCoordJac_kalmanCovStepResidual_prev_of_isSymm
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    {PPrev : Matrix nx nx ℝ} (PCurr : Matrix nx nx ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R))
    (hSSymm : (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R).IsSymm)
    (hPSymm : (F * PPrev * Fᵀ + Q).IsSymm) :
    let K := kalmanStepGain F H Q R PPrev
    matrixCoordJac (fun PPrev' ↦ kalmanCovStepResidual F H Q R PPrev' PCurr) PPrev =
      -(((1 - K * H) * F) ⊗ₖ ((1 - K * H) * F)) := by
  dsimp only
  rw [matrixCoordJac_kalmanCovStepResidual_prev F H Q R PCurr hS,
    Matrix.transpose_nonsing_inv, hSSymm.eq, hPSymm.eq]
  have hKH : (F * PPrev * Fᵀ + Q) * Hᵀ * (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹ * H - 1 =
      -(1 - kalmanStepGain F H Q R PPrev * H) := by rw [kalmanStepGain_eq]; abel
  rw [hKH, Matrix.neg_mul]
  ext ⟨i, k⟩ ⟨j, l⟩; simp

end SubdiagonalBlocks

/-- Scalar-state (`nx = Unit`, `nz = Unit`) Kronecker product identity for `A_{k, k-1, x, P}`. -/
theorem matrixVecActionJac_kalmanStateStepResidual_prev_unit {nu : Type*} [Fintype nu]
    (F : Matrix Unit Unit ℝ) (B : Matrix Unit nu ℝ) (H : Matrix Unit Unit ℝ)
    (u : nu → ℝ) (f : Unit → ℝ) (Q R : Matrix Unit Unit ℝ) (z xPrev xCurr : Unit → ℝ)
    {PPrev : Matrix Unit Unit ℝ}
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    matrixVecActionJac
      (fun PPrev' ↦ kalmanStateStepResidual F B H u f Q R z xPrev PPrev' xCurr) PPrev =
      -(z () - (H *ᵥ (F *ᵥ xPrev + B *ᵥ u + f)) ()) •
        ((((((H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)⁻¹)ᵀ * H) ⊗ₖ
          (1 - kalmanStepGain F H Q R PPrev * H)) * (F ⊗ₖ F)).submatrix (fun u ↦ (u, u)) id) := by
  rw [matrixVecActionJac_kalmanStateStepResidual_prev_eq_chain F B H u f Q R z xPrev xCurr hS]
  ext ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.submatrix_apply, id_eq, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.rowVecKronecker_apply,
    Matrix.one_apply_eq, mul_one, Pi.sub_apply]
  ring

end AnalyticJacobianBlocks

/-! ### 3. Central Finite-Difference Consistency for All Residual Jacobian Blocks (Appendix C) -/

section CentralFiniteDifferenceConsistency

/-- General central finite-difference consistency: for any map `G : (ι → ℝ) → (κ → ℝ)` that is
Fréchet differentiable at `x` over finite coordinate spaces, `centralDiffJacobian G h x` converges
to `coordJacobian G x` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_centralDiffJacobian_coordJacobian {ι κ : Type*} [Finite ι] [Finite κ]
    [DecidableEq ι] {G : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ} (hG : DifferentiableAt ℝ G x) :
    Tendsto (fun h : ℝ ↦ centralDiffJacobian G h x) (𝓝[≠] 0) (𝓝 (coordJacobian G x)) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hi : HasFDerivAt (fun y ↦ G y i) (fderiv ℝ (fun y ↦ G y i) x) x :=
    (differentiableAt_pi.mp hG i).hasFDerivAt
  let d : ℝ := fderiv ℝ (fun y ↦ G y i) x (Pi.single j 1)
  have hline_pos : HasDerivAt (fun t : ℝ ↦ x + t • (Pi.single j 1 : ι → ℝ)) (Pi.single j 1) 0 := by
    simpa [add_comm] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : ι → ℝ)).add_const x
  have hi_pos : HasFDerivAt (fun y ↦ G y i) (fderiv ℝ (fun y ↦ G y i) x)
      (x + (0 : ℝ) • (Pi.single j 1 : ι → ℝ)) := by simpa using hi
  have hpos := hi_pos.comp_hasDerivAt (0 : ℝ) hline_pos
  have hline_neg :
      HasDerivAt (fun t : ℝ ↦ x - t • (Pi.single j 1 : ι → ℝ)) (-Pi.single j 1) 0 := by
    simpa [sub_eq_add_neg, add_comm] using
      ((hasDerivAt_id (0 : ℝ)).neg.smul_const (Pi.single j 1 : ι → ℝ)).add_const x
  have hi_neg : HasFDerivAt (fun y ↦ G y i) (fderiv ℝ (fun y ↦ G y i) x)
      (x - (0 : ℝ) • (Pi.single j 1 : ι → ℝ)) := by simpa using hi
  have hneg := hi_neg.comp_hasDerivAt (0 : ℝ) hline_neg
  have ht_pos : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (x + t • Pi.single j 1) i - G x i))
      (𝓝[≠] 0) (𝓝 d) := by
    simpa [Function.comp_apply, zero_add, smul_eq_mul, d] using
      hasDerivAt_iff_tendsto_slope_zero.mp hpos
  have ht_neg : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (x - t • Pi.single j 1) i - G x i))
      (𝓝[≠] 0) (𝓝 (-d)) := by
    simpa [Function.comp_apply, zero_add, smul_eq_mul, d] using
      hasDerivAt_iff_tendsto_slope_zero.mp hneg
  have hcomb := (ht_pos.sub ht_neg).div_const 2
  have hd : (d - (-d)) / 2 = coordJacobian G x i j := by
    rw [coordJacobian_apply]; dsimp [d]; ring
  rw [← hd]
  refine hcomb.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t (_ : t ≠ 0) ↦ ?_))
  simp only [centralDiffJacobian_apply]
  ring

/-- Exact central finite-difference consistency for `A_{k, k, P, P} = I` (`\label{eq:AkkPP}`). -/
theorem centralDiffJacobian_kalmanCovStepResidual_curr {nx nz : Type*} [Fintype nx] [Fintype nz]
    [DecidableEq nx] [DecidableEq nz] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (PPrev PCurr : Matrix nx nx ℝ) {h : ℝ} (hh : h ≠ 0) :
    let G : (nx × nx → ℝ) → (nx × nx → ℝ) := fun v ↦
      (kalmanCovStepResidual F H Q R PPrev ((Matrix.vecLinearEquiv ℝ nx nx).symm v)).vec
    centralDiffJacobian G h PCurr.vec =
      matrixCoordJac (fun PCurr' ↦ kalmanCovStepResidual F H Q R PPrev PCurr') PCurr ∧
      centralDiffJacobian G h PCurr.vec = 1 := by
  intro G
  let c := (-((1 - kalmanStepGain F H Q R PPrev * H) * (F * PPrev * Fᵀ + Q))).vec
  have hG : G = fun v ↦ v + c := by
    ext v ⟨j, i⟩
    change (kalmanCovStepResidual F H Q R PPrev
      ((Matrix.vecLinearEquiv ℝ nx nx).symm v)).vec (j, i) = (v + c) (j, i)
    rw [kalmanCovStepResidual_def]; simp [c, Matrix.vec, Matrix.vecLinearEquiv_symm_apply,
      sub_eq_add_neg]
  have hfd : centralDiffJacobian G h PCurr.vec = 1 := by
    rw [hG]; ext ij kl; rw [centralDiffJacobian_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Matrix.one_apply]
    by_cases hkl : kl = ij
    · subst hkl; simp; ring_nf; exact mul_inv_cancel₀ hh
    · simp [Ne.symm hkl]
  exact ⟨hfd.trans (matrixCoordJac_kalmanCovStepResidual_curr F H Q R PPrev PCurr).symm, hfd⟩

/-- Central finite-difference convergence (`h → 0`, `h ≠ 0`) to `A_{k, k-1, x, P}`
(`\label{eq:Akk-1xP}`). -/
theorem tendsto_centralDiffJacobian_kalmanStateStepResidual_prev_cov
    {nx nu nz : Type*} [Fintype nx] [Fintype nu] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) {PPrev : Matrix nx nx ℝ} (xCurr : nx → ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    let xPred := F *ᵥ xPrev + B *ᵥ u + f
    let S := H * (F * PPrev * Fᵀ + Q) * Hᵀ + R
    let K := kalmanStepGain F H Q R PPrev
    Tendsto (fun h : ℝ ↦ centralDiffJacobian (fun v ↦ kalmanStateStepResidual F B H u f Q R z
      xPrev ((Matrix.vecLinearEquiv ℝ nx nx).symm v) xCurr) h PPrev.vec) (𝓝[≠] 0)
      (𝓝 (-(Matrix.rowVecKronecker ((Hᵀ * S⁻¹) *ᵥ (z - H *ᵥ xPred)) (1 - K * H) * (F ⊗ₖ F)))) := by
  dsimp only
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  have hsymm : vecSymmCLM nx nx PPrev.vec = PPrev := Matrix.vecLinearEquiv_symm_vec PPrev
  have hf := (hasFDerivAt_kalmanStateStepResidual_prev_cov F B H u f Q R z xPrev xCurr
    hS).differentiableAt
  rw [← hsymm] at hf
  rw [← matrixVecActionJac_kalmanStateStepResidual_prev F B H u f Q R z xPrev xCurr hS,
    matrixVecActionJac_def]
  exact tendsto_centralDiffJacobian_coordJacobian
    (hf.comp PPrev.vec (vecSymmCLM nx nx).differentiableAt)

/-- Central finite-difference convergence (`h → 0`, `h ≠ 0`) to `A_{k, k-1, P, P}`
(`\label{eq:Akk-1PP}`). -/
theorem tendsto_centralDiffJacobian_kalmanCovStepResidual_prev
    {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ)
    {PPrev : Matrix nx nx ℝ} (PCurr : Matrix nx nx ℝ)
    (hS : IsUnit (H * (F * PPrev * Fᵀ + Q) * Hᵀ + R)) :
    let PPred := F * PPrev * Fᵀ + Q
    let S := H * PPred * Hᵀ + R
    let K := kalmanStepGain F H Q R PPrev
    Tendsto (fun h : ℝ ↦ centralDiffJacobian (fun v ↦ (kalmanCovStepResidual F H Q R
      ((Matrix.vecLinearEquiv ℝ nx nx).symm v) PCurr).vec) h PPrev.vec) (𝓝[≠] 0)
      (𝓝 (((PPredᵀ * Hᵀ * (S⁻¹)ᵀ * H - 1) * F) ⊗ₖ ((1 - K * H) * F))) := by
  dsimp only
  let _ : NormedAddCommGroup (Matrix nx nx ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix nx nx ℝ) := Matrix.normedSpace
  have hsymm : vecSymmCLM nx nx PPrev.vec = PPrev := Matrix.vecLinearEquiv_symm_vec PPrev
  have hf := (hasFDerivAt_matrix_vec
    (hasFDerivAt_kalmanCovStepResidual_prev F H Q R PCurr hS)).differentiableAt
  rw [← hsymm] at hf
  rw [← matrixCoordJac_kalmanCovStepResidual_prev F H Q R PCurr hS, matrixCoordJac_def]
  exact tendsto_centralDiffJacobian_coordJacobian
    (hf.comp PPrev.vec (vecSymmCLM nx nx).differentiableAt)

end CentralFiniteDifferenceConsistency

end Papers.arxiv_2509_07474
