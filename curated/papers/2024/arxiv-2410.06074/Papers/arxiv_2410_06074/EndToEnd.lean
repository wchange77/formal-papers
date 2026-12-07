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

public import Papers.arxiv_2410_06074.BackwardPassGradients
public import Papers.arxiv_2410_06074.LinearSystem
public import Papers.arxiv_2410_06074.NormalEquations
public import Papers.arxiv_2410_06074.OriginalMNN
public import Papers.arxiv_2410_06074.StandaloneODEs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# End-to-End S-MNN Differentiability, Training Pipeline, and Cross-Section Bridges

Connects the linear-system assembly (`LinearSystem`), normal-equation solver (`NormalEquations`),
analytic backward-pass gradients and training/testing pipeline (`BackwardPassGradients`), original
MNN infeasibility (`OriginalMNN`), and polynomial smoothness (`StandaloneODEs`):

1. **Differentiability of `(c, d, u, s) ↦ (M, N, β)` and `y(c, d, u, s)`** (`Section 3.1`,
   `Appendix A.2`):
   `smnnAssemble`, `differentiable_smnnAssemble`, `differentiableAt_smnnSolve`, and
   `differentiableAt_smnnSolve_of_injective`.
2. **End-to-end training & testing specialization (`Algorithms 5–6`)**:
   `smnnBatchEval_smnnAssemble`, `smnnTrainStep_smnnAssemble_solves_and_differentiates`, and a
   non-degenerate concrete ODE witness `smnnTrainStep_ode_witness`.
3. **Cross-section complements**:
   `exists_infeasible_rhs_of_card_lt`, `exists_infeasible_rhs_mnn` (`Appendix C`), and
   `smnnA_mulVec_polyJet_sf`, `smnnA_mulVec_polyJet_sb` (`Section 3.1`, `Appendix B.1`).

## Main declarations

* `smnnAssemble`, `differentiable_smnnAssemble`, `differentiableAt_smnnSolve`,
  `differentiableAt_smnnSolve_of_injective`.
* `smnnBatchEval_smnnAssemble`, `smnnTrainStep_smnnAssemble_solves_and_differentiates`,
  `smnnTrainStep_ode_witness`.
* `exists_infeasible_rhs_of_card_lt`, `exists_infeasible_rhs_mnn`.
* `smnnA_mulVec_polyJet_sf`, `smnnA_mulVec_polyJet_sb`.

## Source correspondence

Corresponds to `arXiv:2410.06074v1` (`main.tex`):
* Section 3.1 (`line 176`): `differentiableAt_smnnSolve`, `differentiableAt_smnnSolve_of_injective`.
* Appendix A.2 & A.4: `smnnAssemble`, `differentiable_smnnAssemble`,
  `smnnBatchEval_smnnAssemble`, `smnnTrainStep_smnnAssemble_solves_and_differentiates`,
  `smnnTrainStep_ode_witness`.
* Appendix C (`line 1112`): `exists_infeasible_rhs_of_card_lt`, `exists_infeasible_rhs_mnn`.
* Section 3.1:
  `smnnA_mulVec_polyJet_sf`, `smnnA_mulVec_polyJet_sb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_06074

open Matrix Polynomial
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Differentiability of S-MNN Block Assembly and Solver Output `y(c, d, u, s)` -/

section AssemblyDiff

/-- Assembled block-tridiagonal system `(M_{1:T}, N_{1:T-1}, β_{1:T})` as a function of the
semi-symbolic ODE representation `(c, d, u, s)` (`Appendix A.2`, `Algorithms 5–6`). -/
@[expose] noncomputable def smnnAssemble (T V Q R T_init R_init : ℕ)
    (w_gov w_init w_smooth : ℝ)
    (p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
      (Fin T → Fin Q → ℝ) ×
      (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
      (Fin (T - 1) → ℝ)) :
    (Fin T → Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ) ×
      (Fin (T - 1) → Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ) ×
      (Fin T × Fin (V * (R + 1)) → ℝ) :=
  (smnnMBlock T_init R_init p.1 p.2.2.2 w_gov w_init w_smooth,
   smnnNBlock V p.2.2.2 w_smooth,
   smnnBetaVec p.1 p.2.1 p.2.2.1 w_gov w_init)

/-- Definitional formula for `smnnAssemble`. -/
theorem smnnAssemble_def (T V Q R T_init R_init : ℕ)
    (w_gov w_init w_smooth : ℝ) :
    smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth = fun p ↦
      (smnnMBlock T_init R_init p.1 p.2.2.2 w_gov w_init w_smooth,
       smnnNBlock V p.2.2.2 w_smooth,
       smnnBetaVec p.1 p.2.1 p.2.2.1 w_gov w_init) :=
  rfl

/-- Diagonal blocks `M_{1:T}` returned by `smnnAssemble`. -/
@[simp]
theorem smnnAssemble_fst (T V Q R T_init R_init : ℕ)
    (w_gov w_init w_smooth : ℝ)
    (p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
      (Fin T → Fin Q → ℝ) ×
      (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
      (Fin (T - 1) → ℝ)) :
    (smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth p).1 =
      smnnMBlock T_init R_init p.1 p.2.2.2 w_gov w_init w_smooth :=
  rfl

/-- Subdiagonal blocks `N_{1:T-1}` returned by `smnnAssemble`. -/
@[simp]
theorem smnnAssemble_snd_fst (T V Q R T_init R_init : ℕ)
    (w_gov w_init w_smooth : ℝ)
    (p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
      (Fin T → Fin Q → ℝ) ×
      (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
      (Fin (T - 1) → ℝ)) :
    (smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth p).2.1 =
      smnnNBlock V p.2.2.2 w_smooth :=
  rfl

/-- Right-hand side vector `β` returned by `smnnAssemble`. -/
@[simp]
theorem smnnAssemble_snd_snd (T V Q R T_init R_init : ℕ)
    (w_gov w_init w_smooth : ℝ)
    (p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
      (Fin T → Fin Q → ℝ) ×
      (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
      (Fin (T - 1) → ℝ)) :
    (smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth p).2.2 =
      smnnBetaVec p.1 p.2.1 p.2.2.1 w_gov w_init :=
  rfl

private lemma differentiable_matrix_of_entries {E m n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite m] [Finite n]
    (f : E → Matrix m n ℝ)
    (hf : ∀ i j, Differentiable ℝ (fun x ↦ f x i j)) :
    Differentiable ℝ f := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  classical
  let toMat : (m → n → ℝ) →L[ℝ] Matrix m n ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hcomp : f = toMat ∘ (fun x i j ↦ f x i j) := by
    ext x i j; rfl
  rw [hcomp]
  exact toMat.differentiable.comp
    (differentiable_pi.mpr fun i ↦ differentiable_pi.mpr fun j ↦ hf i j)

private lemma differentiable_stepDiagPos_entry (R : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) (hg : Differentiable ℝ g)
    (i j : Fin (R + 1)) :
    Differentiable ℝ (fun x ↦ stepDiagPos R (g x) i j) := by
  simp only [stepDiagPos_apply]
  split_ifs
  · exact hg.pow i.1
  · exact differentiable_const 0

private lemma differentiable_stepDiagNeg_entry (R : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) (hg : Differentiable ℝ g)
    (i j : Fin (R + 1)) :
    Differentiable ℝ (fun x ↦ stepDiagNeg R (g x) i j) := by
  simp only [stepDiagNeg_apply]
  split_ifs
  · exact hg.neg.pow i.1
  · exact differentiable_const 0

private lemma differentiable_stepDiagSq_entry (R : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) (hg : Differentiable ℝ g)
    (i j : Fin (R + 1)) :
    Differentiable ℝ (fun x ↦ stepDiagSq R (g x) i j) := by
  simp only [stepDiagSq_apply]
  split_ifs
  · exact hg.pow (2 * i.1)
  · exact differentiable_const 0

private lemma differentiable_mat_mul_entries {E m n k : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n]
    (A : E → Matrix m n ℝ) (B : E → Matrix n k ℝ)
    (hA : ∀ i l, Differentiable ℝ (fun x ↦ A x i l))
    (hB : ∀ l j, Differentiable ℝ (fun x ↦ B x l j)) :
    ∀ i j, Differentiable ℝ (fun x ↦ (A x * B x) i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun l _ ↦ (hA i l).mul (hB l j)

private lemma differentiable_smoothDiagBlock_entry (T R : ℕ) (t : Fin T)
    (i j : Fin (R + 1)) :
    Differentiable ℝ (fun s : Fin (T - 1) → ℝ ↦ smoothDiagBlock T R s t i j) := by
  simp only [smoothDiagBlock_def, Matrix.add_apply]
  refine Differentiable.add ?_ ?_
  · split_ifs with ht
    · simp only [Matrix.add_apply]
      have hcoord : Differentiable ℝ (fun s : Fin (T - 1) → ℝ ↦ s ⟨t.1, by omega⟩) :=
        differentiable_apply _
      refine Differentiable.add ?_ (differentiable_stepDiagSq_entry R _ hcoord i j)
      have h1 : ∀ a b, Differentiable ℝ
          (fun s : Fin (T - 1) → ℝ ↦ (stepDiagPos R (s ⟨t.1, by omega⟩))ᵀ a b) :=
        fun a b ↦ differentiable_stepDiagPos_entry R _ hcoord b a
      have h2 : ∀ a b, Differentiable ℝ
          (fun s : Fin (T - 1) → ℝ ↦
            ((stepDiagPos R (s ⟨t.1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ) a b) :=
        differentiable_mat_mul_entries _ _ h1 (fun _ _ ↦ differentiable_const _)
      have h3 : ∀ a b, Differentiable ℝ
          (fun s : Fin (T - 1) → ℝ ↦
            ((stepDiagPos R (s ⟨t.1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ *
              factorialUpperMat R) a b) :=
        differentiable_mat_mul_entries _ _ h2 (fun _ _ ↦ differentiable_const _)
      exact differentiable_mat_mul_entries _ _ h3
        (fun a b ↦ differentiable_stepDiagPos_entry R _ hcoord a b) i j
    · exact differentiable_const 0
  · split_ifs with ht0
    · simp only [Matrix.add_apply]
      have hcoord : Differentiable ℝ (fun s : Fin (T - 1) → ℝ ↦ s ⟨t.1 - 1, by omega⟩) :=
        differentiable_apply _
      refine Differentiable.add ?_ (differentiable_stepDiagSq_entry R _ hcoord i j)
      have h1 : ∀ a b, Differentiable ℝ
          (fun s : Fin (T - 1) → ℝ ↦ (stepDiagNeg R (s ⟨t.1 - 1, by omega⟩))ᵀ a b) :=
        fun a b ↦ differentiable_stepDiagNeg_entry R _ hcoord b a
      have h2 : ∀ a b, Differentiable ℝ
          (fun s : Fin (T - 1) → ℝ ↦
            ((stepDiagNeg R (s ⟨t.1 - 1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ) a b) :=
        differentiable_mat_mul_entries _ _ h1 (fun _ _ ↦ differentiable_const _)
      have h3 : ∀ a b, Differentiable ℝ
          (fun s : Fin (T - 1) → ℝ ↦
            ((stepDiagNeg R (s ⟨t.1 - 1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ *
              factorialUpperMat R) a b) :=
        differentiable_mat_mul_entries _ _ h2 (fun _ _ ↦ differentiable_const _)
      exact differentiable_mat_mul_entries _ _ h3
        (fun a b ↦ differentiable_stepDiagNeg_entry R _ hcoord a b) i j
    · exact differentiable_const 0

private lemma differentiable_smoothOffDiagBlock_entry (R : ℕ) (i j : Fin (R + 1)) :
    Differentiable ℝ (fun s_t : ℝ ↦ smoothOffDiagBlock R s_t i j) := by
  simp only [smoothOffDiagBlock_def, Matrix.sub_apply, Matrix.neg_apply]
  have hid : Differentiable ℝ (fun s_t : ℝ ↦ s_t) := differentiable_id
  refine Differentiable.sub (Differentiable.neg ?_) ?_
  · have h1 : ∀ a b, Differentiable ℝ (fun s_t : ℝ ↦ (stepDiagPos R s_t)ᵀ a b) :=
      fun a b ↦ differentiable_stepDiagPos_entry R _ hid b a
    have h2 : ∀ a b, Differentiable ℝ
        (fun s_t : ℝ ↦ ((stepDiagPos R s_t)ᵀ * factorialUpperMat R) a b) :=
      differentiable_mat_mul_entries _ _ h1 (fun _ _ ↦ differentiable_const _)
    exact differentiable_mat_mul_entries _ _ h2
      (fun a b ↦ differentiable_stepDiagPos_entry R _ hid a b) i j
  · have h1 : ∀ a b, Differentiable ℝ (fun s_t : ℝ ↦ (stepDiagNeg R s_t)ᵀ a b) :=
      fun a b ↦ differentiable_stepDiagNeg_entry R _ hid b a
    have h2 : ∀ a b, Differentiable ℝ
        (fun s_t : ℝ ↦ ((stepDiagNeg R s_t)ᵀ * (factorialUpperMat R)ᵀ) a b) :=
      differentiable_mat_mul_entries _ _ h1 (fun _ _ ↦ differentiable_const _)
    exact differentiable_mat_mul_entries _ _ h2
      (fun a b ↦ differentiable_stepDiagNeg_entry R _ hid a b) i j

/-- The diagonal blocks `M_{1:T}` are everywhere Fréchet differentiable with respect to
`(c, d, u, s)`. -/
theorem differentiable_smnnMBlock (T V Q R T_init R_init : ℕ)
    (w_gov w_init w_smooth : ℝ) :
    Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
        (Fin T → Fin Q → ℝ) ×
        (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
        (Fin (T - 1) → ℝ) ↦
      smnnMBlock T_init R_init p.1 p.2.2.2 w_gov w_init w_smooth) := by
  refine differentiable_pi.mpr fun t ↦ differentiable_matrix_of_entries _ fun i j ↦ ?_
  simp only [smnnMBlock_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (Differentiable.add ?_ (differentiable_const _)).add ?_
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, blockC_def, Matrix.of_apply]
    refine Differentiable.const_mul (Differentiable.fun_sum fun q _ ↦ ?_) (w_gov ^ 2)
    have hf : Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
        (Fin T → Fin Q → ℝ) ×
        (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
        (Fin (T - 1) → ℝ) ↦ p.1) := differentiable_fst
    have ht := (differentiable_apply t).fun_comp hf
    have hq := (differentiable_apply q).fun_comp ht
    have hv1 := (differentiable_apply (finProdFinEquiv.symm i).1).fun_comp hq
    have h1 := (differentiable_apply (finProdFinEquiv.symm i).2).fun_comp hv1
    have hv2 := (differentiable_apply (finProdFinEquiv.symm j).1).fun_comp hq
    have h2 := (differentiable_apply (finProdFinEquiv.symm j).2).fun_comp hv2
    exact h1.mul h2
  · simp only [smoothBlockDiag_def, blockRepeatDiag_def, Matrix.of_apply]
    have hs : Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
        (Fin T → Fin Q → ℝ) ×
        (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
        (Fin (T - 1) → ℝ) ↦ p.2.2.2) :=
      differentiable_snd.comp (differentiable_snd.comp differentiable_snd)
    split_ifs
    · exact ((differentiable_smoothDiagBlock_entry T R t _ _).comp hs).const_mul (w_smooth ^ 2)
    · exact (differentiable_const (0 : ℝ)).const_mul (w_smooth ^ 2)

/-- The subdiagonal blocks `N_{1:T-1}` are everywhere Fréchet differentiable with respect to
`(c, d, u, s)`. -/
theorem differentiable_smnnNBlock (T V Q R T_init R_init : ℕ) (w_smooth : ℝ) :
    Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
        (Fin T → Fin Q → ℝ) ×
        (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
        (Fin (T - 1) → ℝ) ↦
      smnnNBlock V (R := R) p.2.2.2 w_smooth) := by
  refine differentiable_pi.mpr fun t ↦ differentiable_matrix_of_entries _ fun i j ↦ ?_
  simp only [smnnNBlock_def, blockRepeatDiag_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hs : Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
      (Fin T → Fin Q → ℝ) ×
      (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
      (Fin (T - 1) → ℝ) ↦ p.2.2.2) :=
    differentiable_snd.comp (differentiable_snd.comp differentiable_snd)
  have hst := (differentiable_apply t).fun_comp hs
  split_ifs
  · exact ((differentiable_smoothOffDiagBlock_entry R _ _).comp hst).const_mul (w_smooth ^ 2)
  · exact (differentiable_const (0 : ℝ)).const_mul (w_smooth ^ 2)

/-- The right-hand side vector `β_{1:T}` is everywhere Fréchet differentiable with respect to
`(c, d, u, s)`. -/
theorem differentiable_smnnBetaVec (T V Q R T_init R_init : ℕ) (w_gov w_init : ℝ) :
    Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
        (Fin T → Fin Q → ℝ) ×
        (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
        (Fin (T - 1) → ℝ) ↦
      smnnBetaVec p.1 p.2.1 p.2.2.1 w_gov w_init) := by
  refine differentiable_pi.mpr fun ⟨t, i⟩ ↦ ?_
  simp only [smnnBetaVec_apply, smnnBetaBlock_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, blockC_def, Matrix.of_apply, vecD_apply,
    vecU_def]
  refine Differentiable.add ?_ ?_
  · refine Differentiable.const_mul (Differentiable.fun_sum fun q _ ↦ ?_) (w_gov ^ 2)
    have hf1 : Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
        (Fin T → Fin Q → ℝ) ×
        (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
        (Fin (T - 1) → ℝ) ↦ p.1) := differentiable_fst
    have hc1 := (differentiable_apply q).fun_comp ((differentiable_apply t).fun_comp hf1)
    have hc2 := (differentiable_apply (finProdFinEquiv.symm i).1).fun_comp hc1
    have hc := (differentiable_apply (finProdFinEquiv.symm i).2).fun_comp hc2
    have hf2 : Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
        (Fin T → Fin Q → ℝ) ×
        (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
        (Fin (T - 1) → ℝ) ↦ p.2.1) :=
      differentiable_fst.comp differentiable_snd
    have hd := (differentiable_apply q).fun_comp ((differentiable_apply t).fun_comp hf2)
    exact hc.mul hd
  · split_ifs with ht hr
    · have hf221 : Differentiable ℝ (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
          (Fin T → Fin Q → ℝ) ×
          (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
          (Fin (T - 1) → ℝ) ↦ p.2.2.1) :=
        differentiable_fst.comp (differentiable_snd.comp differentiable_snd)
      have hu1 := (differentiable_apply (⟨t.1, ht⟩ : Fin T_init)).fun_comp hf221
      have hu2 := (differentiable_apply (finProdFinEquiv.symm i).1).fun_comp hu1
      have hu := (differentiable_apply ⟨(finProdFinEquiv.symm i).2.1, hr⟩).fun_comp hu2
      exact hu.const_mul (w_init ^ 2)
    · exact (differentiable_const (0 : ℝ)).const_mul (w_init ^ 2)
    · exact (differentiable_const (0 : ℝ)).const_mul (w_init ^ 2)

/-- The assembled block-tridiagonal system `smnnAssemble` (`M_{1:T}, N_{1:T-1}, β_{1:T}`) is
everywhere Fréchet differentiable with respect to `(c, d, u, s)` (`Appendix A.2`). -/
theorem differentiable_smnnAssemble (T V Q R T_init R_init : ℕ)
    (w_gov w_init w_smooth : ℝ) :
    Differentiable ℝ (smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth) :=
  (differentiable_smnnMBlock T V Q R T_init R_init w_gov w_init w_smooth).prodMk
    ((differentiable_smnnNBlock T V Q R T_init R_init w_smooth).prodMk
      (differentiable_smnnBetaVec T V Q R T_init R_init w_gov w_init))

private lemma posDef_of_posSemidef_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hpsd : M.PosSemidef) (hunit : IsUnit M) : M.PosDef := by
  rw [hpsd.posDef_iff_mulVec_injective]
  intro x y hxy
  rcases hunit with ⟨u, rfl⟩
  have h1 := congrArg (fun v ↦ (↑u⁻¹ : Matrix n n ℝ) *ᵥ v) hxy
  simpa [Matrix.mulVec_mulVec] using h1

private lemma hasFDerivAt_blockTridiag_inv_mulVec_full {T d : ℕ}
    (sys : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
      (Fin T × Fin d → ℝ))
    (hM : IsUnit (blockTridiag sys.1 sys.2.1)) :
    DifferentiableAt ℝ
      (fun q : (Fin T → Matrix (Fin d) (Fin d) ℝ) ×
          (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
          (Fin T × Fin d → ℝ) ↦
        (blockTridiag q.1 q.2.1)⁻¹ *ᵥ q.2.2) sys := by
  let btCLM :
      ((Fin T → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin T × Fin d → ℝ)) →L[ℝ]
        Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ blockTridiag q.1 q.2.1
        map_add' := fun q₁ q₂ ↦ by
          ext ⟨i, a⟩ ⟨j, b⟩
          simp only [blockTridiag_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply]
          split_ifs <;> simp
        map_smul' := fun c q ↦ by
          ext ⟨i, a⟩ ⟨j, b⟩
          simp only [blockTridiag_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
          split_ifs <;> simp }
  let rhsCLM :
      ((Fin T → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) ×
        (Fin T × Fin d → ℝ)) →L[ℝ] (Fin T × Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ q.2.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let mulVecBilin : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ →L[ℝ]
      ((Fin T × Fin d → ℝ) →L[ℝ] (Fin T × Fin d → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
        map_add' := fun A₁ A₂ ↦ by ext v j; exact congrFun (Matrix.add_mulVec A₁ A₂ v) j
        map_smul' := fun c A ↦ by ext v j; exact congrFun (Matrix.smul_mulVec c A v) j }
  rcases hM with ⟨u, hu⟩
  have hinv0 : HasFDerivAt
      (Ring.inverse : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ → _)
      (-ContinuousLinearMap.mulLeftRight ℝ
        (Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ) (↑u⁻¹) (↑u⁻¹))
      (blockTridiag sys.1 sys.2.1) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  have hinv1 : DifferentiableAt ℝ
      (fun X : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ ↦ X⁻¹)
      (blockTridiag sys.1 sys.2.1) := by
    have hfun : (Ring.inverse : Matrix (Fin T × Fin d) (Fin T × Fin d) ℝ → _) =
        fun X ↦ X⁻¹ := by
      funext X; exact (Matrix.nonsing_inv_eq_ringInverse X).symm
    rw [← hfun]; exact hinv0.differentiableAt
  have hInv := hinv1.comp sys btCLM.differentiableAt
  exact (mulVecBilin.differentiableAt.comp sys hInv).clm_apply rhsCLM.differentiableAt

/-- **Differentiability of `y(c, d, u, s)`** (`Section 3.1`, `line 176`): at any `(c, d, u, s)`
for which the block-tridiagonal system `M = blockTridiag smnnMBlock smnnNBlock` is positive
definite, `smnnSolve` is Fréchet differentiable with respect to `(c, d, u, s)`. -/
theorem differentiableAt_smnnSolve {T V Q R T_init R_init : ℕ}
    (w_gov w_init w_smooth : ℝ)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ)
    (hM : (blockTridiag
      (smnnMBlock T_init R_init c s w_gov w_init w_smooth)
      (smnnNBlock V s w_smooth)).PosDef) :
    DifferentiableAt ℝ
      (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
          (Fin T → Fin Q → ℝ) ×
          (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
          (Fin (T - 1) → ℝ) ↦
        smnnSolve p.1 p.2.1 p.2.2.1 p.2.2.2 w_gov w_init w_smooth)
      (c, d, u, s) := by
  let btMap :
      ((Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
        (Fin T → Fin Q → ℝ) ×
        (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
        (Fin (T - 1) → ℝ)) →
        Matrix (Fin T × Fin (V * (R + 1))) (Fin T × Fin (V * (R + 1))) ℝ :=
    fun p ↦ blockTridiag
      (smnnMBlock T_init R_init p.1 p.2.2.2 w_gov w_init w_smooth)
      (smnnNBlock V p.2.2.2 w_smooth)
  let btCLM :
      ((Fin T → Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ) ×
        (Fin (T - 1) → Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ)) →L[ℝ]
        Matrix (Fin T × Fin (V * (R + 1))) (Fin T × Fin (V * (R + 1))) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ blockTridiag q.1 q.2
        map_add' := fun q₁ q₂ ↦ by
          ext ⟨i, a⟩ ⟨j, b⟩
          simp only [blockTridiag_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply]
          split_ifs <;> simp
        map_smul' := fun k q ↦ by
          ext ⟨i, a⟩ ⟨j, b⟩
          simp only [blockTridiag_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
          split_ifs <;> simp }
  have hbt_cont : Continuous btMap :=
    btCLM.continuous.comp
      ((differentiable_smnnMBlock T V Q R T_init R_init w_gov w_init w_smooth).continuous.prodMk
        (differentiable_smnnNBlock T V Q R T_init R_init w_smooth).continuous)
  have hopen : IsOpen {p | IsUnit (btMap p)} :=
    isOpen_isUnit_matrix.preimage hbt_cont
  have hmem : (c, d, u, s) ∈ {p | IsUnit (btMap p)} := hM.isUnit
  have hev : ∀ᶠ p in nhds (c, d, u, s),
      smnnSolve p.1 p.2.1 p.2.2.1 p.2.2.2 w_gov w_init w_smooth =
        fun col ↦ ((btMap p)⁻¹ *ᵥ smnnBetaVec p.1 p.2.1 p.2.2.1 w_gov w_init)
          (smnnColEquiv T V R col) := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hpd : (btMap p).PosDef :=
      posDef_of_posSemidef_of_isUnit
        (smnnBlockTridiag_posSemidef p.1 p.2.2.2 w_gov w_init w_smooth) hp
    ext col
    rw [smnnSolve_def, solverForwardPass_eq_inv_mulVec hpd]
  let pullCLM : (Fin T × Fin (V * (R + 1)) → ℝ) →L[ℝ] (SmnnCol T V R → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v col ↦ v (smnnColEquiv T V R col)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hdiff_inv : DifferentiableAt ℝ
      (fun p ↦ pullCLM ((btMap p)⁻¹ *ᵥ smnnBetaVec p.1 p.2.1 p.2.2.1 w_gov w_init))
      (c, d, u, s) := by
    have hbase := hasFDerivAt_blockTridiag_inv_mulVec_full
      (smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth (c, d, u, s)) hM.isUnit
    exact pullCLM.differentiableAt.comp (c, d, u, s)
      (hbase.comp (c, d, u, s)
        ((differentiable_smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth) (c, d, u, s)))
  exact hdiff_inv.congr_of_eventuallyEq hev

/-- Differentiability of `y(c, d, u, s)` under nonzero weights, nonzero time steps `s`, and
injective `smnnA.mulVec`. -/
theorem differentiableAt_smnnSolve_of_injective {T V Q R T_init R_init : ℕ}
    (w_gov w_init w_smooth : ℝ)
    (hw_gov : w_gov ≠ 0) (hw_init : w_init ≠ 0) (hw_smooth : w_smooth ≠ 0)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ)
    (hs : ∀ t : Fin (T - 1), s t ≠ 0)
    (hA : Function.Injective (smnnA T_init R_init c s).mulVec) :
    DifferentiableAt ℝ
      (fun p : (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
          (Fin T → Fin Q → ℝ) ×
          (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
          (Fin (T - 1) → ℝ) ↦
        smnnSolve p.1 p.2.1 p.2.2.1 p.2.2.2 w_gov w_init w_smooth)
      (c, d, u, s) :=
  differentiableAt_smnnSolve w_gov w_init w_smooth c d u s
    (smnnBlockTridiag_posDef c s w_gov w_init w_smooth hw_gov hw_init hw_smooth hs hA)

end AssemblyDiff

/-! ### 2. End-to-End Training/Testing Pipeline with `smnnAssemble` and ODE Witness -/

section TrainingPipeline

/-- Specialization of `smnnBatchEval` (`Algorithm 6`) to `smnnAssemble`, showing that the solved
trajectory agrees with `smnnSolve` precomposed with `smnnColEquiv`. -/
theorem smnnBatchEval_smnnAssemble {T V Q R T_init R_init : ℕ}
    {Θ_enc Θ_dec B Z : Type*}
    (w_gov w_init w_smooth : ℝ)
    (enc : Θ_enc → B →
      (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
      (Fin T → Fin Q → ℝ) ×
      (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
      (Fin (T - 1) → ℝ))
    (dec : Θ_dec → (Fin T × Fin (V * (R + 1)) → ℝ) → Z)
    (loss : Z → ℝ)
    (θ_enc : Θ_enc) (θ_dec : Θ_dec) (x : B) :
    let p := enc θ_enc x
    let y_sol : Fin T × Fin (V * (R + 1)) → ℝ :=
      fun idx ↦ smnnSolve p.1 p.2.1 p.2.2.1 p.2.2.2 w_gov w_init w_smooth
        ((smnnColEquiv T V R).symm idx)
    smnnBatchEval enc (smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth)
        dec loss θ_enc θ_dec x =
      (dec θ_dec y_sol, loss (dec θ_dec y_sol)) := by
  intro p y_sol
  have hy : y_sol = solverForwardPass
      (smnnMBlock T_init R_init p.1 p.2.2.2 w_gov w_init w_smooth)
      (smnnNBlock V p.2.2.2 w_smooth)
      (smnnBetaVec p.1 p.2.1 p.2.2.1 w_gov w_init) := by
    ext idx
    simp only [y_sol, smnnSolve_def, Equiv.apply_symm_apply]
  rw [hy]
  rfl

/-- **End-to-end S-MNN training step theorem (`Algorithms 5–6`, `Appendix A.2–A.4`)**:
connecting `enc θ_enc x = (c, d, u, s)` directly through `smnnAssemble`, `solverForwardPass`,
`solverBackwardPass`, and `systemAdjointCLM`, the forward output equals `smnnBatchEval` and the
analytic gradient `gradThetaEnc` equals the exact Fréchet derivative of
`θ' ↦ loss (dec θ_dec (M(θ')⁻¹ *ᵥ β(θ')))`. -/
theorem smnnTrainStep_smnnAssemble_solves_and_differentiates
    {T V Q R T_init R_init : ℕ} {Θ_enc Θ_dec B Z : Type*}
    [NormedAddCommGroup Θ_enc] [NormedSpace ℝ Θ_enc]
    [NormedAddCommGroup Θ_dec] [NormedSpace ℝ Θ_dec]
    (w_gov w_init w_smooth : ℝ)
    (enc : Θ_enc → B →
      (Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) ×
      (Fin T → Fin Q → ℝ) ×
      (Fin T_init → Fin V → Fin (R_init + 1) → ℝ) ×
      (Fin (T - 1) → ℝ))
    (dec : Θ_dec → (Fin T × Fin (V * (R + 1)) → ℝ) → Z)
    (loss : Z → ℝ)
    (updateEnc : Θ_enc → (Θ_enc →L[ℝ] ℝ) → Θ_enc)
    (updateDec : Θ_dec → (Θ_dec →L[ℝ] ℝ) → Θ_dec)
    (θ_enc : Θ_enc) (θ_dec : Θ_dec) (x : B)
    (hM : (blockTridiag
      (smnnMBlock T_init R_init (enc θ_enc x).1 (enc θ_enc x).2.2.2 w_gov w_init w_smooth)
      (smnnNBlock V (enc θ_enc x).2.2.2 w_smooth)).PosDef)
    (hdec_loss : DifferentiableAt ℝ (fun y' ↦ loss (dec θ_dec y'))
      (solverForwardPass
        (smnnMBlock T_init R_init (enc θ_enc x).1 (enc θ_enc x).2.2.2 w_gov w_init w_smooth)
        (smnnNBlock V (enc θ_enc x).2.2.2 w_smooth)
        (smnnBetaVec (enc θ_enc x).1 (enc θ_enc x).2.1 (enc θ_enc x).2.2.1 w_gov w_init)))
    (henc : DifferentiableAt ℝ (fun θ' ↦ enc θ' x) θ_enc) :
    let assemble := smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth
    let sys := assemble (enc θ_enc x)
    let M := blockTridiag sys.1 sys.2.1
    let y := solverForwardPass sys.1 sys.2.1 sys.2.2
    let gradY : Fin T × Fin (V * (R + 1)) → ℝ := fun idx ↦
      fderiv ℝ (fun y' ↦ loss (dec θ_dec y')) y (Pi.single idx 1)
    let step := smnnTrainStep enc assemble dec loss updateEnc updateDec θ_enc θ_dec x
    step.2.1 = smnnBatchEval enc assemble dec loss θ_enc θ_dec x ∧
      M *ᵥ y = sys.2.2 ∧
      y = M⁻¹ *ᵥ sys.2.2 ∧
      (solverBackwardPass (decomposeCholeskyBlocks sys.1 sys.2.1)
        (decomposeLowerBlocks sys.1 sys.2.1) y gradY).2.2 = M⁻¹ *ᵥ gradY ∧
      ∀ dθ : Θ_enc,
        step.2.2.1 dθ =
          fderiv ℝ (fun θ' ↦ loss (dec θ_dec
            ((blockTridiag (assemble (enc θ' x)).1 (assemble (enc θ' x)).2.1)⁻¹ *ᵥ
              (assemble (enc θ' x)).2.2))) θ_enc dθ := by
  intro assemble sys M y gradY step
  have henc_sys : DifferentiableAt ℝ (fun θ' ↦ assemble (enc θ' x)) θ_enc :=
    DifferentiableAt.comp (g := assemble) θ_enc
      ((differentiable_smnnAssemble T V Q R T_init R_init w_gov w_init w_smooth) (enc θ_enc x))
      henc
  have hmain := smnnTrainStep_solves_and_differentiates enc assemble dec loss updateEnc updateDec
    θ_enc θ_dec x hM hdec_loss henc_sys
  exact ⟨smnnTrainStep_forward_eq_test enc assemble dec loss updateEnc updateDec θ_enc θ_dec x,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-- Concrete non-degenerate end-to-end ODE training witness (`T = 2, V = 1, R = 1, Q = 1,
T_init = 1, R_init = 0` for `y' - y = θ_enc` with `y(0) = 1`), jointly verifying
`differentiableAt_smnnSolve`, `smnnTrainStep_smnnAssemble_solves_and_differentiates`,
and exact gradient differentiation through `smnnTrainStep` with identity decoder and
squared-norm loss. -/
theorem smnnTrainStep_ode_witness (θ_enc : ℝ) :
    let enc : ℝ → Unit →
        (Fin 2 → Fin 1 → Fin 1 → Fin 2 → ℝ) ×
        (Fin 2 → Fin 1 → ℝ) ×
        (Fin 1 → Fin 1 → Fin 1 → ℝ) ×
        (Fin 1 → ℝ) :=
      fun θ _ ↦
        (fun _ _ _ r ↦ if r = 0 then -1 else 1,
         fun _ _ ↦ θ,
         fun _ _ _ ↦ 1,
         fun _ ↦ 1)
    let dec : Unit → (Fin 2 × Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) := fun _ y ↦ y
    let loss : (Fin 2 × Fin 2 → ℝ) → ℝ := fun y ↦ ∑ idx : Fin 2 × Fin 2, y idx ^ 2
    let assemble := smnnAssemble 2 1 1 1 1 0 1 1 1
    let step := smnnTrainStep enc assemble dec loss (fun θ _ ↦ θ) (fun u _ ↦ u) θ_enc () ()
    DifferentiableAt ℝ
        (fun p : (Fin 2 → Fin 1 → Fin 1 → Fin 2 → ℝ) ×
            (Fin 2 → Fin 1 → ℝ) ×
            (Fin 1 → Fin 1 → Fin 1 → ℝ) ×
            (Fin 1 → ℝ) ↦
          smnnSolve p.1 p.2.1 p.2.2.1 p.2.2.2 1 1 1)
        (enc θ_enc ()) ∧
      step.2.1 = smnnBatchEval enc assemble dec loss θ_enc () () ∧
      ∀ dθ : ℝ,
        step.2.2.1 dθ =
          fderiv ℝ (fun θ' ↦ loss (dec ()
            ((blockTridiag (assemble (enc θ' ())).1 (assemble (enc θ' ())).2.1)⁻¹ *ᵥ
              (assemble (enc θ' ())).2.2))) θ_enc dθ := by
  intro enc dec loss assemble step
  have hA_inj : Function.Injective (smnnA 1 0 (enc θ_enc ()).1 (enc θ_enc ()).2.2.2).mulVec := by
    intro y₁ y₂ hy
    have h0_init := congrFun hy (Sum.inr (Sum.inl (0, (0, 0))))
    have h0_gov := congrFun hy (Sum.inl (0, 0))
    have h0_sf0 := congrFun hy (Sum.inr (Sum.inr (Sum.inl (0, (0, 0)))))
    have h0_sf1 := congrFun hy (Sum.inr (Sum.inr (Sum.inl (0, (0, 1)))))
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
      smnnA_apply_init, smnnA_apply_gov, smnnA_apply_sf, enc] at h0_init h0_gov h0_sf0 h0_sf1
    norm_num at h0_init h0_gov h0_sf0 h0_sf1
    ext ⟨t, v, r⟩
    fin_cases t <;> fin_cases v <;> fin_cases r <;> dsimp <;> linarith
  have hM : (blockTridiag
      (smnnMBlock 1 0 (enc θ_enc ()).1 (enc θ_enc ()).2.2.2 1 1 1)
      (smnnNBlock 1 (enc θ_enc ()).2.2.2 1)).PosDef :=
    smnnBlockTridiag_posDef _ _ 1 1 1 one_ne_zero one_ne_zero one_ne_zero
      (fun _ ↦ one_ne_zero) hA_inj
  have hloss_diff : Differentiable ℝ (fun y' : Fin 2 × Fin 2 → ℝ ↦ loss (dec () y')) := by
    refine Differentiable.fun_sum fun idx _ ↦ ?_
    exact (differentiable_apply idx).pow 2
  have henc_diff : Differentiable ℝ (fun θ' : ℝ ↦ enc θ' ()) := by
    refine (differentiable_const _).prodMk ?_
    refine (differentiable_pi.mpr fun _ ↦ differentiable_pi.mpr fun _ ↦ differentiable_id).prodMk
      ((differentiable_const _).prodMk (differentiable_const _))
  have hsolve_diff := differentiableAt_smnnSolve 1 1 1
    (enc θ_enc ()).1 (enc θ_enc ()).2.1 (enc θ_enc ()).2.2.1 (enc θ_enc ()).2.2.2 hM
  have htrain := smnnTrainStep_smnnAssemble_solves_and_differentiates
    1 1 1 enc dec loss (fun θ _ ↦ θ) (fun u _ ↦ u) θ_enc () () hM (hloss_diff _) (henc_diff θ_enc)
  exact ⟨hsolve_diff, htrain.1, htrain.2.2.2.2⟩

end TrainingPipeline

/-! ### 3. Cross-Section Complements (`Appendix C` Infeasibility & `Section 3.1` Taylor Jets) -/

section Complements

/-- Whenever `Fintype.card κ < Fintype.card ι`, an overdetermined system `A' *ᵥ y' = b'` is
infeasible for at least one right-hand side `b'` (`Appendix C`, `line 1112`). -/
theorem exists_infeasible_rhs_of_card_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card κ < Fintype.card ι) (A' : Matrix ι κ ℝ) :
    ∃ b' : ι → ℝ, ∀ y' : κ → ℝ, A' *ᵥ y' ≠ b' := by
  have hdim_dom : Module.finrank ℝ (κ → ℝ) = Fintype.card κ :=
    Module.finrank_fintype_fun_eq_card ℝ
  have hdim_cod : Module.finrank ℝ (ι → ℝ) = Fintype.card ι :=
    Module.finrank_fintype_fun_eq_card ℝ
  have hle : Module.finrank ℝ (LinearMap.range A'.mulVecLin) ≤ Fintype.card κ := by
    have h := LinearMap.finrank_range_add_finrank_ker A'.mulVecLin
    omega
  have hne_top : LinearMap.range A'.mulVecLin ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, hdim_cod] at hle
    omega
  have hex : ∃ b' : ι → ℝ, b' ∉ LinearMap.range A'.mulVecLin := by
    by_contra hall
    push Not at hall
    exact hne_top (eq_top_iff.mpr fun b' _ ↦ hall b')
  rcases hex with ⟨b', hb'⟩
  refine ⟨b', fun y' hy' ↦ hb' ⟨y', hy'⟩⟩

/-- Whenever `3 ≤ T` and positive system dimensions hold (`1 ≤ V, Q, R, T_init`), the original
MNN linear system `A' *ᵥ y' = b'` is infeasible for some `b'` (`Appendix C`, `line 1112`). -/
theorem exists_infeasible_rhs_mnn {T V Q R T_init R_init : ℕ}
    (hT : 3 ≤ T) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hTi : 1 ≤ T_init) (hTinit : T_init ≤ T) (hRinit : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ) :
    ∃ b' : MnnRow T V Q R T_init R_init → ℝ,
      ∀ y' : MnnCol T V R → ℝ, mnnConstraintMatrix hR hTinit hRinit c s *ᵥ y' ≠ b' := by
  have hcard : Fintype.card (MnnCol T V R) < Fintype.card (MnnRow T V Q R T_init R_init) := by
    rw [card_mnnCol, card_mnnRow]
    exact mnnConstraintCount_gt_of_ge_three hT hV hQ hR hTi
  exact exists_infeasible_rhs_of_card_lt hcard (mnnConstraintMatrix hR hTinit hRinit c s)

/-- Exact vanishing of the S-MNN forward smoothness rows (`smnnA_mulVec_sf`) on polynomial
derivative jets of degree at most `R` sampled along `tGrid (t + 1) = tGrid t + s t`. -/
theorem smnnA_mulVec_polyJet_sf (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (tGrid : Fin T → ℝ)
    (hgrid : ∀ t : Fin (T - 1), tGrid ⟨t.1 + 1, by omega⟩ = tGrid ⟨t.1, by omega⟩ + s t)
    (p : Fin V → ℝ[X]) (hp : ∀ v, (p v).natDegree ≤ R)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)) :
    let y : Fin T → Fin V → Fin (R + 1) → ℝ := fun ti vi ri ↦
      iteratedDeriv ri.1 (fun x ↦ (p vi).eval x) (tGrid ti)
    (smnnA T_init R_init c s *ᵥ smnnY y) (Sum.inr (Sum.inr (Sum.inl (t, (v, r))))) = 0 := by
  intro y
  rw [smnnA_mulVec_sf]
  have hpoly := poly_forward_smoothness (hp v) (Nat.lt_succ_iff.mp r.isLt)
    (tGrid ⟨t.1, by omega⟩) (s t)
  rw [← hgrid t] at hpoly
  have hsum :
      (∑ r' ∈ Finset.Ici r,
          s t ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ) *
            iteratedDeriv r'.1 (fun x ↦ (p v).eval x) (tGrid ⟨t.1, by omega⟩)) =
        ∑ r' ∈ Finset.Icc r.1 R,
          s t ^ (r' - r.1) / ((r' - r.1).factorial : ℝ) *
            iteratedDeriv r' (fun x ↦ (p v).eval x) (tGrid ⟨t.1, by omega⟩) := by
    refine Finset.sum_bij (fun r' _ ↦ r'.1)
      (fun r' hr' ↦ Finset.mem_Icc.mpr
        ⟨Fin.le_def.mp (Finset.mem_Ici.mp hr'), Nat.lt_succ_iff.mp r'.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩,
        Finset.mem_Ici.mpr (Fin.le_def.mpr (Finset.mem_Icc.mp hk).1), rfl⟩)
      (fun _ _ ↦ rfl)
  dsimp only [y]
  rw [hsum, ← hpoly, sub_self]

/-- Exact vanishing of the S-MNN backward smoothness rows (`smnnA_mulVec_sb`) on polynomial
derivative jets of degree at most `R` sampled along `tGrid (t + 1) = tGrid t + s t`. -/
theorem smnnA_mulVec_polyJet_sb (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (tGrid : Fin T → ℝ)
    (hgrid : ∀ t : Fin (T - 1), tGrid ⟨t.1 + 1, by omega⟩ = tGrid ⟨t.1, by omega⟩ + s t)
    (p : Fin V → ℝ[X]) (hp : ∀ v, (p v).natDegree ≤ R)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)) :
    let y : Fin T → Fin V → Fin (R + 1) → ℝ := fun ti vi ri ↦
      iteratedDeriv ri.1 (fun x ↦ (p vi).eval x) (tGrid ti)
    (smnnA T_init R_init c s *ᵥ smnnY y) (Sum.inr (Sum.inr (Sum.inr (t, (v, r))))) = 0 := by
  intro y
  rw [smnnA_mulVec_sb]
  have hpoly := poly_backward_smoothness (hp v) (Nat.lt_succ_iff.mp r.isLt)
    (tGrid ⟨t.1, by omega⟩) (s t)
  rw [← hgrid t] at hpoly
  have hsum :
      (∑ r' ∈ Finset.Ici r,
          (-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ) *
            iteratedDeriv r'.1 (fun x ↦ (p v).eval x) (tGrid ⟨t.1 + 1, by omega⟩)) =
        ∑ r' ∈ Finset.Icc r.1 R,
          (-s t) ^ (r' - r.1) / ((r' - r.1).factorial : ℝ) *
            iteratedDeriv r' (fun x ↦ (p v).eval x) (tGrid ⟨t.1 + 1, by omega⟩) := by
    refine Finset.sum_bij (fun r' _ ↦ r'.1)
      (fun r' hr' ↦ Finset.mem_Icc.mpr
        ⟨Fin.le_def.mp (Finset.mem_Ici.mp hr'), Nat.lt_succ_iff.mp r'.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩,
        Finset.mem_Ici.mpr (Fin.le_def.mpr (Finset.mem_Icc.mp hk).1), rfl⟩)
      (fun _ _ ↦ rfl)
  dsimp only [y]
  rw [hsum, ← hpoly, sub_self]

end Complements

end Papers.arxiv_2410_06074

end
