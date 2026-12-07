module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Hu, Xiaoming Yuan, "SPAP: Structured
   Pruning via Alternating Optimization and Penalty Methods", arXiv:2505.03373 (v1),
   https://arxiv.org/abs/2505.03373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.GluLeastSquares
public import Papers.arxiv_2505_03373.PenaltyMethod

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Alternating Minimization for Up, Gate, and Down Projections (SPAP Section 3.3)

This module formalizes Section 3.3 (*"Updating the Up and Gate Projections"*,
`\eqref{eq:update-up-gate}` and `\eqref{algo:SPAP-alternating}`) of Hanyu Hu and Xiaoming Yuan,
*"SPAP: Structured Pruning via Alternating Optimization and Penalty Methods"*
(`arXiv:2505.03373v1`), covering:

1. **Unconstrained joint reconstruction objective (`\eqref{eq:update-up-gate}`) and pruning
   correspondence**: `jointUpdateObj`, exact preservation under structured column-and-row
   submatrix compression (`jointUpdateObj_pruneCols_pruneRows`), joint $C^\infty$ smoothness
   (`contDiff_jointUpdateObj`), exact partial and joint Fr\'echet derivatives
   (`hasFDerivAt_jointUpdateObj_{up,gate,down}`, `hasFDerivAt_jointUpdateObj`), and
   characterization of joint first-order stationary points (`fderiv_jointUpdateObj_eq_zero_iff`).
2. **Closed-form down-projection optimality and vectorized up-projection least squares**:
   global optimality, uniqueness under `PosDef`, and exact quadratic excess
   `‖(Wdown - Wdown^*) * Z‖_F^2` for `downSubproblemSol` and `downSubproblemPinv` (`Eq. (12)`),
   plus the Kronecker/vectorized Euclidean least-squares equivalence `jointUpdateUpDesign`
   (`isMinOn_jointUpdateObj_up_iff_leastSquares`) explaining why gradient steps are used for
   `Wup`.
3. **Alternating minimization update (`\eqref{algo:SPAP-alternating}`)**: `alternatingStep`,
   `alternatingSeq`, exact quadratic descent in the `Wdown` subproblem
   (`alternatingStep_down_descent`), bidirectional fixed-point equivalence with joint first-order
   stationarity (`alternatingStep_eq_self_of_stationary`, `stationary_of_alternatingStep_eq_self`),
   and strict objective descent for small positive learning rates whenever
   `(jointUpdateGradUp, jointUpdateGradGate) ≠ (0, 0)`
   (`alternatingStep_strict_descent_of_nonstationary`).
4. **Source erratum and end-to-end pruning-recovery witnesses**: compiling counterexample
   `alternating_eq13c_swap_counterexample` to the swapped `Wup`/`Wgate` formula in Eq. (13c)
   (`SPAP.tex` line 368), together with an end-to-end $3 \to 2$ structured pruning and
   alternating weight-recovery witness (`spap_end_to_end_pruning_recovery_witness`).

## Main declarations

- **Joint objective, gradients, and Fr\'echet derivatives**:
  `Papers.arxiv_2505_03373.jointUpdateObj`,
  `Papers.arxiv_2505_03373.jointUpdateObj_pruneCols_pruneRows`,
  `Papers.arxiv_2505_03373.contDiff_jointUpdateObj`,
  `Papers.arxiv_2505_03373.jointUpdateGradUp`,
  `Papers.arxiv_2505_03373.jointUpdateGradGate`,
  `Papers.arxiv_2505_03373.jointUpdateGradDown`,
  `Papers.arxiv_2505_03373.hasFDerivAt_jointUpdateObj`,
  `Papers.arxiv_2505_03373.fderiv_jointUpdateObj_eq_zero_iff`.
- **Down-projection closed form and up-projection least squares**:
  `Papers.arxiv_2505_03373.downSubproblemSol`,
  `Papers.arxiv_2505_03373.downSubproblemPinv`,
  `Papers.arxiv_2505_03373.isMinOn_downSubproblemSol`,
  `Papers.arxiv_2505_03373.isMinOn_downSubproblemPinv`,
  `Papers.arxiv_2505_03373.eq_downSubproblemSol_of_obj_eq`,
  `Papers.arxiv_2505_03373.jointUpdateObj_sub_downSubproblemPinv`,
  `Papers.arxiv_2505_03373.jointUpdateUpDesign`,
  `Papers.arxiv_2505_03373.isMinOn_jointUpdateObj_up_iff_leastSquares`.
- **Alternating minimization algorithm, stationarity, and descent**:
  `Papers.arxiv_2505_03373.GluLayerWeights`,
  `Papers.arxiv_2505_03373.alternatingStep`,
  `Papers.arxiv_2505_03373.alternatingSeq`,
  `Papers.arxiv_2505_03373.alternatingStep_down_descent`,
  `Papers.arxiv_2505_03373.IsJointStationary`,
  `Papers.arxiv_2505_03373.alternatingStep_eq_self_of_stationary`,
  `Papers.arxiv_2505_03373.stationary_of_alternatingStep_eq_self`,
  `Papers.arxiv_2505_03373.alternatingStep_strict_descent_of_nonstationary`.
- **Erratum counterexample and end-to-end witness**:
  `Papers.arxiv_2505_03373.alternatingStepEq13cBuggy`,
  `Papers.arxiv_2505_03373.alternating_eq13c_swap_counterexample`,
  `Papers.arxiv_2505_03373.spap_end_to_end_pruning_recovery_witness`.

## Source correspondence

From `SPAP.tex` (`arXiv:2505.03373v1`):
- Section 3.3 `\eqref{eq:update-up-gate}`: `jointUpdateObj`, `contDiff_jointUpdateObj`,
  `jointUpdateGradUp`, `jointUpdateGradGate`, `jointUpdateGradDown`,
  `hasFDerivAt_jointUpdateObj`, `fderiv_jointUpdateObj_eq_zero_iff`.
- Section 3.3 Eq. (12) & vectorized least-squares remark: `downSubproblemSol`,
  `downSubproblemPinv`, `isMinOn_downSubproblemSol`, `isMinOn_downSubproblemPinv`,
  `eq_downSubproblemSol_of_obj_eq`, `jointUpdateObj_sub_downSubproblemPinv`,
  `jointUpdateUpDesign`, `isMinOn_jointUpdateObj_up_iff_leastSquares`.
- Section 3.3 `\eqref{algo:SPAP-alternating}`: `GluLayerWeights`, `alternatingStep`,
  `alternatingSeq`, `alternatingStep_down_descent`, `IsJointStationary`,
  `alternatingStep_eq_self_of_stationary`, `stationary_of_alternatingStep_eq_self`,
  `alternatingStep_strict_descent_of_nonstationary`.

## Formalization Notes

1. **`SPAP.tex` line 368 (Eq. (13c) in `\eqref{algo:SPAP-alternating}`)**: The hidden-state update
   writes `Z^{(k+1)} = W_gate^{(k+1)} X ⊙ σ(W_up^{(k+1)} X)` with `W_gate^{(k+1)}` and
   `W_up^{(k+1)}` swapped relative to `\eqref{eq:update-up-gate}` (`W_up X ⊙ σ(W_gate X)`).
   Because Hadamard multiplication with Swish is asymmetric, starting from a strict global
   minimum and stationary point of `\eqref{eq:update-up-gate}` where `jointUpdateObj = 0` and
   `Z Zᵀ ≻ 0`, one step of literal Eq. (13a)–(13d) (`alternatingStepEq13cBuggy`) strictly
   increases `jointUpdateObj` to a positive value (`alternating_eq13c_swap_counterexample`).
   Using `Z^{(k+1)} = W_up^{(k+1)} X ⊙ σ(W_gate^{(k+1)} X)` (`alternatingStep`) restores
   exact fixed points at stationary points, non-increasing `Wdown` updates, and strict descent
   at non-stationary points.
-/

@[expose] public section

namespace Papers.arxiv_2505_03373

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open PaperLib

section JointUpdateObjAndSubproblems

/-- Unconstrained joint Swish-GLU reconstruction objective (`\eqref{eq:update-up-gate}`):
`f(Wdown, Wup, Wgate) = ‖Wdown * ((Wup * X) ⊙ swish(Wgate * X)) - Y‖_F^2`. -/
noncomputable def jointUpdateObj {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) : ℝ :=
  NeuralNetwork.swishGluLoss X Y Wdown Wup Wgate

/-- Unfolded definition of `Papers.arxiv_2505_03373.jointUpdateObj`. -/
theorem jointUpdateObj_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    jointUpdateObj X Y Wdown Wup Wgate =
      NeuralNetwork.swishGluLoss X Y Wdown Wup Wgate := rfl

/-- Squared Frobenius norm expression for `Papers.arxiv_2505_03373.jointUpdateObj`. -/
theorem jointUpdateObj_eq_norm_sq {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    jointUpdateObj X Y Wdown Wup Wgate =
      ‖NeuralNetwork.swishGluForward Wdown Wup Wgate X - Y‖ ^ 2 :=
  NeuralNetwork.swishGluLoss_def X Y Wdown Wup Wgate

/-- Nonnegativity of `Papers.arxiv_2505_03373.jointUpdateObj`. -/
theorem jointUpdateObj_nonneg {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    0 ≤ jointUpdateObj X Y Wdown Wup Wgate :=
  NeuralNetwork.swishGluLoss_nonneg X Y Wdown Wup Wgate

/-- **Structured pruning-to-recovery bridge**: extracting compressed submatrices
`gluPruneCols Wdown ι`, `gluPruneRows Wup ι`, `gluPruneRows Wgate ι` along an injection
`ι : r → n` whose complement has zero columns in `Wdown` preserves `jointUpdateObj`
identically. -/
theorem jointUpdateObj_pruneCols_pruneRows {m n r p : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m n ℝ) (Wup Wgate : Matrix n m ℝ)
    {ι : r → n} (hι : Function.Injective ι)
    (hzero : ∀ j : n, j ∉ Set.range ι → ∀ a : m, Wdown a j = 0) :
    jointUpdateObj X Y
        (NeuralNetwork.gluPruneCols Wdown ι)
        (NeuralNetwork.gluPruneRows Wup ι)
        (NeuralNetwork.gluPruneRows Wgate ι) =
      jointUpdateObj X Y Wdown Wup Wgate := by
  rw [jointUpdateObj_eq_norm_sq, jointUpdateObj_eq_norm_sq,
    swishGluCompressionInvariance Wdown Wup Wgate X hι hzero]

/-- **Zero reconstruction error on exact pruned subnetworks**: when target outputs
`Y = NeuralNetwork.swishGluForward Wdown₀ Wup₀ Wgate₀ X` come from a dense network whose
columns outside `Set.range ι` vanish in `Wdown₀`, the compressed weights
`(gluPruneCols Wdown₀ ι, gluPruneRows Wup₀ ι, gluPruneRows Wgate₀ ι)` achieve `jointUpdateObj = 0`
and globally minimize `\eqref{eq:update-up-gate}`. -/
theorem jointUpdateObj_eq_zero_of_pruneCols_pruneRows {m n r p : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Fintype p]
    (X : Matrix m p ℝ) (Wdown₀ : Matrix m n ℝ) (Wup₀ Wgate₀ : Matrix n m ℝ)
    {ι : r → n} (hι : Function.Injective ι)
    (hzero : ∀ j : n, j ∉ Set.range ι → ∀ a : m, Wdown₀ a j = 0) :
    let Y := NeuralNetwork.swishGluForward Wdown₀ Wup₀ Wgate₀ X
    jointUpdateObj X Y
        (NeuralNetwork.gluPruneCols Wdown₀ ι)
        (NeuralNetwork.gluPruneRows Wup₀ ι)
        (NeuralNetwork.gluPruneRows Wgate₀ ι) = 0 := by
  intro Y
  rw [jointUpdateObj_eq_norm_sq,
    swishGluCompressionInvariance Wdown₀ Wup₀ Wgate₀ X hι hzero, sub_self, norm_zero]
  norm_num

/-- Joint $C^k$ smoothness of `jointUpdateObj` in `(Wdown, Wup, Wgate)` for every regularity
order `k : WithTop ℕ∞`. -/
theorem contDiff_jointUpdateObj {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    {k : WithTop ℕ∞} (X Y : Matrix m p ℝ) :
    ContDiff ℝ k
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
        jointUpdateObj X Y θ.1 θ.2.1 θ.2.2) :=
  NeuralNetwork.contDiff_swishGluLoss X Y

/-- Partial Frobenius gradient `∂f / ∂Wup` of `jointUpdateObj` (`\eqref{algo:SPAP-alternating}`). -/
noncomputable def jointUpdateGradUp {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix r m ℝ :=
  NeuralNetwork.swishGluGradUp X Y Wdown Wup Wgate

/-- Unfolded definition of `Papers.arxiv_2505_03373.jointUpdateGradUp`. -/
theorem jointUpdateGradUp_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    jointUpdateGradUp X Y Wdown Wup Wgate =
      NeuralNetwork.swishGluGradUp X Y Wdown Wup Wgate := rfl

/-- Partial Frobenius gradient `∂f / ∂Wgate` of `jointUpdateObj`
(`\eqref{algo:SPAP-alternating}`). -/
noncomputable def jointUpdateGradGate {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix r m ℝ :=
  NeuralNetwork.swishGluGradGate X Y Wdown Wup Wgate

/-- Unfolded definition of `Papers.arxiv_2505_03373.jointUpdateGradGate`. -/
theorem jointUpdateGradGate_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    jointUpdateGradGate X Y Wdown Wup Wgate =
      NeuralNetwork.swishGluGradGate X Y Wdown Wup Wgate := rfl

/-- Partial Frobenius gradient `∂f / ∂Wdown` of `jointUpdateObj`. -/
noncomputable def jointUpdateGradDown {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix m r ℝ :=
  NeuralNetwork.swishGluGradDown X Y Wdown Wup Wgate

/-- Unfolded definition of `Papers.arxiv_2505_03373.jointUpdateGradDown`. -/
theorem jointUpdateGradDown_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    jointUpdateGradDown X Y Wdown Wup Wgate =
      NeuralNetwork.swishGluGradDown X Y Wdown Wup Wgate := rfl

/-- Exact partial Fr\'echet derivative of `jointUpdateObj` with respect to `Wup`. -/
theorem hasFDerivAt_jointUpdateObj_up {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    HasFDerivAt (fun Wup' : Matrix r m ℝ ↦ jointUpdateObj X Y Wdown Wup' Wgate)
      (Optimization.frobeniusDualCLM (jointUpdateGradUp X Y Wdown Wup Wgate)) Wup :=
  NeuralNetwork.hasFDerivAt_swishGluLoss_up X Y Wdown Wup Wgate

/-- Exact partial Fr\'echet derivative of `jointUpdateObj` with respect to `Wgate`. -/
theorem hasFDerivAt_jointUpdateObj_gate {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    HasFDerivAt (fun Wgate' : Matrix r m ℝ ↦ jointUpdateObj X Y Wdown Wup Wgate')
      (Optimization.frobeniusDualCLM (jointUpdateGradGate X Y Wdown Wup Wgate)) Wgate :=
  NeuralNetwork.hasFDerivAt_swishGluLoss_gate X Y Wdown Wup Wgate

/-- Exact partial Fr\'echet derivative of `jointUpdateObj` with respect to `Wdown`. -/
theorem hasFDerivAt_jointUpdateObj_down {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    HasFDerivAt (fun Wdown' : Matrix m r ℝ ↦ jointUpdateObj X Y Wdown' Wup Wgate)
      (Optimization.frobeniusDualCLM (jointUpdateGradDown X Y Wdown Wup Wgate)) Wdown :=
  NeuralNetwork.hasFDerivAt_swishGluLoss_down X Y Wdown Wup Wgate

/-- **Exact joint Fr\'echet derivative of `jointUpdateObj`**: on the product space
`Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ`, the Fr\'echet derivative at `(Wdown, Wup, Wgate)`
along `(Hdown, Hup, Hgate)` equals
`⟪jointUpdateGradDown, Hdown⟫_ℝ + ⟪jointUpdateGradUp, Hup⟫_ℝ + ⟪jointUpdateGradGate, Hgate⟫_ℝ`. -/
theorem hasFDerivAt_jointUpdateObj {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    HasFDerivAt
      (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
        jointUpdateObj X Y θ.1 θ.2.1 θ.2.2)
      ((Optimization.frobeniusDualCLM (jointUpdateGradDown X Y Wdown Wup Wgate)).coprod
        ((Optimization.frobeniusDualCLM (jointUpdateGradUp X Y Wdown Wup Wgate)).coprod
          (Optimization.frobeniusDualCLM (jointUpdateGradGate X Y Wdown Wup Wgate))))
      (Wdown, Wup, Wgate) := by
  set f : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ → ℝ :=
    fun θ ↦ jointUpdateObj X Y θ.1 θ.2.1 θ.2.2
  have hdiff : DifferentiableAt ℝ f (Wdown, Wup, Wgate) :=
    (contDiff_jointUpdateObj (k := 1) X Y).differentiable one_ne_zero (Wdown, Wup, Wgate)
  set L := fderiv ℝ f (Wdown, Wup, Wgate)
  have hL : HasFDerivAt f L (Wdown, Wup, Wgate) := hdiff.hasFDerivAt
  have hDown : ∀ K : Matrix m r ℝ,
      L (K, 0, 0) = Optimization.frobeniusDualCLM (jointUpdateGradDown X Y Wdown Wup Wgate) K := by
    intro K
    have hid : HasFDerivAt (fun Wdown' : Matrix m r ℝ ↦ Wdown')
        (ContinuousLinearMap.id ℝ (Matrix m r ℝ)) Wdown :=
      hasFDerivAt_id (𝕜 := ℝ) Wdown
    have hconst : HasFDerivAt (fun _ : Matrix m r ℝ ↦ (Wup, Wgate))
        (0 : Matrix m r ℝ →L[ℝ] Matrix r m ℝ × Matrix r m ℝ) Wdown :=
      hasFDerivAt_const (𝕜 := ℝ) (Wup, Wgate) Wdown
    have hcomp : HasFDerivAt (fun Wdown' : Matrix m r ℝ ↦ f (Wdown', Wup, Wgate))
        (L.comp (ContinuousLinearMap.inl ℝ (Matrix m r ℝ) (Matrix r m ℝ × Matrix r m ℝ)))
        Wdown := by
      refine (hL.comp Wdown (hid.prodMk hconst)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun _ ↦ rfl
    have heq := hcomp.unique (hasFDerivAt_jointUpdateObj_down X Y Wdown Wup Wgate)
    simpa [Prod.zero_eq_mk] using DFunLike.congr_fun heq K
  have hUp : ∀ H : Matrix r m ℝ,
      L (0, H, 0) = Optimization.frobeniusDualCLM (jointUpdateGradUp X Y Wdown Wup Wgate) H := by
    intro H
    have hconst1 : HasFDerivAt (fun _ : Matrix r m ℝ ↦ Wdown)
        (0 : Matrix r m ℝ →L[ℝ] Matrix m r ℝ) Wup :=
      hasFDerivAt_const (𝕜 := ℝ) Wdown Wup
    have hid : HasFDerivAt (fun Wup' : Matrix r m ℝ ↦ Wup')
        (ContinuousLinearMap.id ℝ (Matrix r m ℝ)) Wup :=
      hasFDerivAt_id (𝕜 := ℝ) Wup
    have hconst2 : HasFDerivAt (fun _ : Matrix r m ℝ ↦ Wgate)
        (0 : Matrix r m ℝ →L[ℝ] Matrix r m ℝ) Wup :=
      hasFDerivAt_const (𝕜 := ℝ) Wgate Wup
    have hcomp : HasFDerivAt (fun Wup' : Matrix r m ℝ ↦ f (Wdown, Wup', Wgate))
        (L.comp ((ContinuousLinearMap.inr ℝ (Matrix m r ℝ) (Matrix r m ℝ × Matrix r m ℝ)).comp
          (ContinuousLinearMap.inl ℝ (Matrix r m ℝ) (Matrix r m ℝ))))
        Wup := by
      refine (hL.comp Wup (hconst1.prodMk (hid.prodMk hconst2))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun _ ↦ rfl
    have heq := hcomp.unique (hasFDerivAt_jointUpdateObj_up X Y Wdown Wup Wgate)
    simpa using DFunLike.congr_fun heq H
  have hGate : ∀ H : Matrix r m ℝ,
      L (0, 0, H) =
        Optimization.frobeniusDualCLM (jointUpdateGradGate X Y Wdown Wup Wgate) H := by
    intro H
    have hconst1 : HasFDerivAt (fun _ : Matrix r m ℝ ↦ Wdown)
        (0 : Matrix r m ℝ →L[ℝ] Matrix m r ℝ) Wgate :=
      hasFDerivAt_const (𝕜 := ℝ) Wdown Wgate
    have hconst2 : HasFDerivAt (fun _ : Matrix r m ℝ ↦ Wup)
        (0 : Matrix r m ℝ →L[ℝ] Matrix r m ℝ) Wgate :=
      hasFDerivAt_const (𝕜 := ℝ) Wup Wgate
    have hid : HasFDerivAt (fun Wgate' : Matrix r m ℝ ↦ Wgate')
        (ContinuousLinearMap.id ℝ (Matrix r m ℝ)) Wgate :=
      hasFDerivAt_id (𝕜 := ℝ) Wgate
    have hcomp : HasFDerivAt (fun Wgate' : Matrix r m ℝ ↦ f (Wdown, Wup, Wgate'))
        (L.comp ((ContinuousLinearMap.inr ℝ (Matrix m r ℝ) (Matrix r m ℝ × Matrix r m ℝ)).comp
          (ContinuousLinearMap.inr ℝ (Matrix r m ℝ) (Matrix r m ℝ))))
        Wgate := by
      refine (hL.comp Wgate (hconst1.prodMk (hconst2.prodMk hid))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun _ ↦ rfl
    have heq := hcomp.unique (hasFDerivAt_jointUpdateObj_gate X Y Wdown Wup Wgate)
    simpa using DFunLike.congr_fun heq H
  convert hL using 1
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hLsplit : L x = L (x.1, 0, 0) + L (0, x.2.1, 0) + L (0, 0, x.2.2) := by
    have hsplit : x =
        ((x.1, 0, 0) : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ) +
          (0, x.2.1, 0) + (0, 0, x.2.2) := by
      ext <;> simp
    conv_lhs => rw [hsplit, map_add, map_add]
  rw [hLsplit, hDown x.1, hUp x.2.1, hGate x.2.2]
  simp [add_assoc]

/-- First-order criticality of the full joint Fr\'echet derivative holds if and only if all three
partial Frobenius gradients vanish simultaneously. -/
theorem fderiv_jointUpdateObj_eq_zero_iff {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    fderiv ℝ
        (fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
          jointUpdateObj X Y θ.1 θ.2.1 θ.2.2)
        (Wdown, Wup, Wgate) = 0 ↔
      jointUpdateGradDown X Y Wdown Wup Wgate = 0 ∧
      jointUpdateGradUp X Y Wdown Wup Wgate = 0 ∧
      jointUpdateGradGate X Y Wdown Wup Wgate = 0 := by
  rw [(hasFDerivAt_jointUpdateObj X Y Wdown Wup Wgate).fderiv]
  set Gd := jointUpdateGradDown X Y Wdown Wup Wgate
  set Gu := jointUpdateGradUp X Y Wdown Wup Wgate
  set Gg := jointUpdateGradGate X Y Wdown Wup Wgate
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hself := DFunLike.congr_fun h (Gd, 0, 0)
      simp only [ContinuousLinearMap.coprod_apply, Optimization.frobeniusDualCLM_apply,
        inner_zero_right, add_zero, zero_apply,
        real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
      exact hself
    · have hself := DFunLike.congr_fun h (0, Gu, 0)
      simp only [ContinuousLinearMap.coprod_apply, Optimization.frobeniusDualCLM_apply,
        inner_zero_right, zero_add, add_zero, zero_apply,
        real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
      exact hself
    · have hself := DFunLike.congr_fun h (0, 0, Gg)
      simp only [ContinuousLinearMap.coprod_apply, Optimization.frobeniusDualCLM_apply,
        inner_zero_right, zero_add, zero_apply,
        real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
      exact hself
  · rintro ⟨hd, hu, hg⟩
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [hd, hu, hg]

/-- Closed-form down-projection estimator `Wdown^* = Y Zᵀ (Z Zᵀ)⁻¹` (`SPAP.tex` Eq. (12))
where `Z = swishGluHidden Wup Wgate X`. -/
noncomputable def downSubproblemSol {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix m r ℝ :=
  NeuralNetwork.swishGluDownOpt X Y Wup Wgate

/-- Unfolded definition of `Papers.arxiv_2505_03373.downSubproblemSol`. -/
theorem downSubproblemSol_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    downSubproblemSol X Y Wup Wgate =
      Y * (NeuralNetwork.swishGluHidden Wup Wgate X)ᵀ *
        (NeuralNetwork.swishGluHidden Wup Wgate X *
          (NeuralNetwork.swishGluHidden Wup Wgate X)ᵀ)⁻¹ :=
  NeuralNetwork.swishGluDownOpt_def X Y Wup Wgate

/-- Moore--Penrose pseudoinverse down-projection estimator `Wdown^+ = Y Zᵀ (Z Zᵀ)⁺`
where `Z = swishGluHidden Wup Wgate X`. -/
noncomputable def downSubproblemPinv {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) : Matrix m r ℝ :=
  NeuralNetwork.swishGluDownPinv X Y Wup Wgate

/-- Unfolded definition of `Papers.arxiv_2505_03373.downSubproblemPinv`. -/
theorem downSubproblemPinv_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    downSubproblemPinv X Y Wup Wgate =
      Y * (NeuralNetwork.swishGluHidden Wup Wgate X)ᵀ *
        (NeuralNetwork.swishGluHidden Wup Wgate X *
          (NeuralNetwork.swishGluHidden Wup Wgate X)ᵀ).pinv :=
  NeuralNetwork.swishGluDownPinv_def X Y Wup Wgate

/-- When `Z * Zᵀ` is invertible, `downSubproblemPinv` equals `downSubproblemSol`. -/
theorem downSubproblemPinv_eq_sol {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : IsUnit (NeuralNetwork.swishGluHidden Wup Wgate X *
      (NeuralNetwork.swishGluHidden Wup Wgate X)ᵀ))
    (Y : Matrix m p ℝ) :
    downSubproblemPinv X Y Wup Wgate = downSubproblemSol X Y Wup Wgate :=
  NeuralNetwork.swishGluDownPinv_eq_swishGluDownOpt hZ Y

/-- **Global optimality of the closed-form down-projection update (`SPAP.tex` Eq. (12))**:
whenever `Z * Zᵀ` is invertible, `downSubproblemSol X Y Wup Wgate` globally minimizes
`Wdown ↦ jointUpdateObj X Y Wdown Wup Wgate` over `Matrix m r ℝ`. -/
theorem isMinOn_downSubproblemSol {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : IsUnit (NeuralNetwork.swishGluHidden Wup Wgate X *
      (NeuralNetwork.swishGluHidden Wup Wgate X)ᵀ))
    (Y : Matrix m p ℝ) :
    IsMinOn (fun Wdown : Matrix m r ℝ ↦ jointUpdateObj X Y Wdown Wup Wgate) Set.univ
      (downSubproblemSol X Y Wup Wgate) :=
  NeuralNetwork.isMinOn_swishGluDownOpt hZ Y

/-- **Unconditional global optimality of `downSubproblemPinv`**: even without invertibility of
`Z * Zᵀ`, `downSubproblemPinv X Y Wup Wgate` globally minimizes
`Wdown ↦ jointUpdateObj X Y Wdown Wup Wgate` over `Matrix m r ℝ`. -/
theorem isMinOn_downSubproblemPinv {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) :
    IsMinOn (fun Wdown : Matrix m r ℝ ↦ jointUpdateObj X Y Wdown Wup Wgate) Set.univ
      (downSubproblemPinv X Y Wup Wgate) :=
  NeuralNetwork.isMinOn_swishGluDownPinv X Y Wup Wgate

/-- **Uniqueness of `downSubproblemSol`**: when `Z * Zᵀ` is strictly positive definite,
`downSubproblemSol X Y Wup Wgate` is the unique global minimizer of `jointUpdateObj` in
`Wdown`. -/
theorem eq_downSubproblemSol_of_obj_eq {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : (NeuralNetwork.swishGluHidden Wup Wgate X *
      (NeuralNetwork.swishGluHidden Wup Wgate X)ᵀ).PosDef)
    (Y : Matrix m p ℝ) {Wdown : Matrix m r ℝ}
    (hW : jointUpdateObj X Y Wdown Wup Wgate =
      jointUpdateObj X Y (downSubproblemSol X Y Wup Wgate) Wup Wgate) :
    Wdown = downSubproblemSol X Y Wup Wgate :=
  NeuralNetwork.eq_swishGluDownOpt_of_swishGluLoss_eq hZ Y hW

/-- **Exact quadratic excess for the closed-form down-projection update**:
`jointUpdateObj X Y Wdown Wup Wgate -`
`jointUpdateObj X Y (downSubproblemSol X Y Wup Wgate) Wup Wgate =`
`‖(Wdown - downSubproblemSol X Y Wup Wgate) * swishGluHidden Wup Wgate X‖_F^2`. -/
theorem jointUpdateObj_sub_downSubproblemSol {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] {X : Matrix m p ℝ} {Wup Wgate : Matrix r m ℝ}
    (hZ : IsUnit (NeuralNetwork.swishGluHidden Wup Wgate X *
      (NeuralNetwork.swishGluHidden Wup Wgate X)ᵀ))
    (Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) :
    jointUpdateObj X Y Wdown Wup Wgate -
        jointUpdateObj X Y (downSubproblemSol X Y Wup Wgate) Wup Wgate =
      ‖(Wdown - downSubproblemSol X Y Wup Wgate) *
        NeuralNetwork.swishGluHidden Wup Wgate X‖ ^ 2 :=
  NeuralNetwork.swishGluLoss_sub_eq_of_normal_eq
    (NeuralNetwork.swishGluDownOpt_mul hZ Y) Wdown

/-- **Unconditional exact quadratic excess for `downSubproblemPinv`**:
`jointUpdateObj X Y Wdown Wup Wgate -`
`jointUpdateObj X Y (downSubproblemPinv X Y Wup Wgate) Wup Wgate =`
`‖(Wdown - downSubproblemPinv X Y Wup Wgate) * swishGluHidden Wup Wgate X‖_F^2`. -/
theorem jointUpdateObj_sub_downSubproblemPinv {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wup Wgate : Matrix r m ℝ) (Wdown : Matrix m r ℝ) :
    jointUpdateObj X Y Wdown Wup Wgate -
        jointUpdateObj X Y (downSubproblemPinv X Y Wup Wgate) Wup Wgate =
      ‖(Wdown - downSubproblemPinv X Y Wup Wgate) *
        NeuralNetwork.swishGluHidden Wup Wgate X‖ ^ 2 :=
  NeuralNetwork.swishGluLoss_sub_eq_of_normal_eq
    (NeuralNetwork.swishGluDownPinv_mul X Y Wup Wgate) Wdown

/-- Vectorized Kronecker design matrix `M_up ∈ ℝ^{(m × p) × (r × m)}` for the `Wup`
subproblem (`SPAP.tex` line 372). -/
noncomputable def jointUpdateUpDesign {m r p : Type*} [Fintype m]
    (Wdown : Matrix m r ℝ) (Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) :
    Matrix (m × p) (r × m) ℝ :=
  NeuralNetwork.swishGluUpDesign Wdown Wgate X

/-- Unfolded definition of `Papers.arxiv_2505_03373.jointUpdateUpDesign`. -/
theorem jointUpdateUpDesign_def {m r p : Type*} [Fintype m]
    (Wdown : Matrix m r ℝ) (Wgate : Matrix r m ℝ) (X : Matrix m p ℝ) :
    jointUpdateUpDesign Wdown Wgate X =
      NeuralNetwork.swishGluUpDesign Wdown Wgate X := rfl

/-- **Kronecker/vectorized least-squares equivalence for `Wup`** (`SPAP.tex` line 372):
for fixed `(Wdown, Wgate)`, `Wup` globally minimizes `Wup' ↦ jointUpdateObj X Y Wdown Wup' Wgate`
if and only if `vec(Wup) : r × m → ℝ` solves the `(m × p) × (r × m)` linear least-squares
problem `jointUpdateUpDesign Wdown Wgate X *ᵥ u ≈ vec(Y)`. -/
theorem isMinOn_jointUpdateObj_up_iff_leastSquares {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (Wdown : Matrix m r ℝ) (Wup Wgate : Matrix r m ℝ) :
    IsMinOn (fun Wup' : Matrix r m ℝ ↦ jointUpdateObj X Y Wdown Wup' Wgate) Set.univ Wup ↔
      IsMinOn
        (fun u : r × m → ℝ ↦
          ∑ ik : m × p, ((jointUpdateUpDesign Wdown Wgate X *ᵥ u) ik - Y ik.1 ik.2) ^ 2)
        Set.univ (fun ab : r × m ↦ Wup ab.1 ab.2) :=
  NeuralNetwork.isMinOn_swishGluLoss_up_iff_leastSquares X Y Wdown Wup Wgate

end JointUpdateObjAndSubproblems

section AlternatingMinimizationAlgorithm

/-- Triple `(wDown, wUp, wGate)` of compressed Swish-GLU layer projection matrices
`Wdown ∈ ℝ^{m × r}` and `Wup, Wgate ∈ ℝ^{r × m}` in `\eqref{eq:update-up-gate}`. -/
@[ext]
structure GluLayerWeights (m r : Type*) where
  /-- Down-projection weight matrix `Wdown ∈ ℝ^{m × r}`. -/
  wDown : Matrix m r ℝ
  /-- Up-projection weight matrix `Wup ∈ ℝ^{r × m}`. -/
  wUp : Matrix r m ℝ
  /-- Gate-projection weight matrix `Wgate ∈ ℝ^{r × m}`. -/
  wGate : Matrix r m ℝ

/-- Single iteration of the SPAP alternating minimization algorithm
(`\eqref{algo:SPAP-alternating}`): gradient steps on `wUp` and `wGate` with learning rate `η`,
followed by exact closed-form down-projection minimization at
`Z^{(k+1)} = Wup^{(k+1)} X ⊙ swish(Wgate^{(k+1)} X)`. -/
noncomputable def alternatingStep {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (η : ℝ) (θ : GluLayerWeights m r) : GluLayerWeights m r :=
  let wUpNext := θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate
  let wGateNext := θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate
  let wDownNext := downSubproblemPinv X Y wUpNext wGateNext
  ⟨wDownNext, wUpNext, wGateNext⟩

/-- Unfolded definition of `Papers.arxiv_2505_03373.alternatingStep`. -/
theorem alternatingStep_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (η : ℝ) (θ : GluLayerWeights m r) :
    alternatingStep X Y η θ =
      ⟨downSubproblemPinv X Y
          (θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate)
          (θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate),
        θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate,
        θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate⟩ := rfl

/-- Nonsingular matrix-inverse variant of `alternatingStep` (`Eq. (13d)`). -/
noncomputable def alternatingStepInv {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] (X Y : Matrix m p ℝ) (η : ℝ) (θ : GluLayerWeights m r) :
    GluLayerWeights m r :=
  let wUpNext := θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate
  let wGateNext := θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate
  let wDownNext := downSubproblemSol X Y wUpNext wGateNext
  ⟨wDownNext, wUpNext, wGateNext⟩

/-- Unfolded definition of `Papers.arxiv_2505_03373.alternatingStepInv`. -/
theorem alternatingStepInv_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] (X Y : Matrix m p ℝ) (η : ℝ) (θ : GluLayerWeights m r) :
    alternatingStepInv X Y η θ =
      ⟨downSubproblemSol X Y
          (θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate)
          (θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate),
        θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate,
        θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate⟩ := rfl

/-- Whenever `Z^{(k+1)} * (Z^{(k+1)})ᵀ` is invertible, `alternatingStepInv` coincides with
`alternatingStep`. -/
theorem alternatingStepInv_eq_alternatingStep {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p] [DecidableEq r]
    (X Y : Matrix m p ℝ) (η : ℝ) (θ : GluLayerWeights m r)
    (hZ : IsUnit
      (NeuralNetwork.swishGluHidden
        (θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate)
        (θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate) X *
      (NeuralNetwork.swishGluHidden
        (θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate)
        (θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate) X)ᵀ)) :
    alternatingStepInv X Y η θ = alternatingStep X Y η θ := by
  ext <;> simp [alternatingStepInv, alternatingStep, downSubproblemPinv_eq_sol hZ Y]

/-- Sequence of iterates `θ^{(k)} = (Wdown^{(k)}, Wup^{(k)}, Wgate^{(k)})` generated by
`\eqref{algo:SPAP-alternating}` starting from `θ₀` with step size `η`. -/
noncomputable def alternatingSeq {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (η : ℝ) (θ₀ : GluLayerWeights m r) : ℕ → GluLayerWeights m r
  | 0 => θ₀
  | k + 1 => alternatingStep X Y η (alternatingSeq X Y η θ₀ k)

/-- Initial iterate of `Papers.arxiv_2505_03373.alternatingSeq`. -/
@[simp]
theorem alternatingSeq_zero {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (η : ℝ) (θ₀ : GluLayerWeights m r) :
    alternatingSeq X Y η θ₀ 0 = θ₀ := rfl

/-- Recurrence relation for `Papers.arxiv_2505_03373.alternatingSeq`. -/
@[simp]
theorem alternatingSeq_succ {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (η : ℝ) (θ₀ : GluLayerWeights m r) (k : ℕ) :
    alternatingSeq X Y η θ₀ (k + 1) =
      alternatingStep X Y η (alternatingSeq X Y η θ₀ k) := rfl

/-- Exact quadratic descent identity for the closed-form down-projection update in
`alternatingStep`: updating `wDown` after updating `(wUp, wGate)` decreases `jointUpdateObj` by
`‖(θ.wDown - θNext.wDown) * Znext‖_F^2`. -/
theorem alternatingStep_down_descent {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (η : ℝ) (θ : GluLayerWeights m r) :
    let θNext := alternatingStep X Y η θ
    let Znext := NeuralNetwork.swishGluHidden θNext.wUp θNext.wGate X
    jointUpdateObj X Y θNext.wDown θNext.wUp θNext.wGate +
        ‖(θ.wDown - θNext.wDown) * Znext‖ ^ 2 =
      jointUpdateObj X Y θ.wDown θNext.wUp θNext.wGate ∧
    jointUpdateObj X Y θNext.wDown θNext.wUp θNext.wGate ≤
      jointUpdateObj X Y θ.wDown θNext.wUp θNext.wGate := by
  intro θNext Znext
  have hexcess := jointUpdateObj_sub_downSubproblemPinv X Y θNext.wUp θNext.wGate θ.wDown
  have hwDown : θNext.wDown = downSubproblemPinv X Y θNext.wUp θNext.wGate := rfl
  rw [← hwDown] at hexcess
  have h1 : jointUpdateObj X Y θNext.wDown θNext.wUp θNext.wGate +
      ‖(θ.wDown - θNext.wDown) * Znext‖ ^ 2 =
      jointUpdateObj X Y θ.wDown θNext.wUp θNext.wGate := by
    linarith
  have h2 : jointUpdateObj X Y θNext.wDown θNext.wUp θNext.wGate ≤
      jointUpdateObj X Y θ.wDown θNext.wUp θNext.wGate :=
    isMinOn_downSubproblemPinv X Y θNext.wUp θNext.wGate (Set.mem_univ θ.wDown)
  exact ⟨h1, h2⟩

/-- Joint first-order stationarity predicate for `\eqref{eq:update-up-gate}`:
all three partial Frobenius gradients `(∇_{Wdown} f, ∇_{Wup} f, ∇_{Wgate} f)` vanish. -/
def IsJointStationary {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (θ : GluLayerWeights m r) : Prop :=
  jointUpdateGradDown X Y θ.wDown θ.wUp θ.wGate = 0 ∧
  jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate = 0 ∧
  jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate = 0

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsJointStationary`. -/
theorem isJointStationary_iff {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (θ : GluLayerWeights m r) :
    IsJointStationary X Y θ ↔
      jointUpdateGradDown X Y θ.wDown θ.wUp θ.wGate = 0 ∧
      jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate = 0 ∧
      jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate = 0 := Iff.rfl

/-- Equivalence between `IsJointStationary` and vanishing of the full product Fr\'echet
derivative of `jointUpdateObj`. -/
theorem isJointStationary_iff_fderiv_eq_zero {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    (X Y : Matrix m p ℝ) (θ : GluLayerWeights m r) :
    IsJointStationary X Y θ ↔
      fderiv ℝ
          (fun w : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
            jointUpdateObj X Y w.1 w.2.1 w.2.2)
          (θ.wDown, θ.wUp, θ.wGate) = 0 :=
  (fderiv_jointUpdateObj_eq_zero_iff X Y θ.wDown θ.wUp θ.wGate).symm

/-- **Fixed-point property at stationary points**: if `IsJointStationary X Y θ` and
`Z * Zᵀ` is strictly positive definite (`Z = swishGluHidden θ.wUp θ.wGate X`), then
`alternatingStep X Y η θ = θ` for every learning rate `η : ℝ`. -/
theorem alternatingStep_eq_self_of_stationary {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p]
    {X Y : Matrix m p ℝ} {θ : GluLayerWeights m r}
    (hstat : IsJointStationary X Y θ)
    (hZ : (NeuralNetwork.swishGluHidden θ.wUp θ.wGate X *
      (NeuralNetwork.swishGluHidden θ.wUp θ.wGate X)ᵀ).PosDef)
    (η : ℝ) :
    alternatingStep X Y η θ = θ := by
  classical
  obtain ⟨hgd, hgu, hgg⟩ := hstat
  have hwUp : θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate = θ.wUp := by
    simp [hgu]
  have hwGate : θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate = θ.wGate := by
    simp [hgg]
  have hwDown : downSubproblemPinv X Y θ.wUp θ.wGate = θ.wDown := by
    rw [downSubproblemPinv_eq_sol hZ.isUnit Y]
    refine (eq_downSubproblemSol_of_obj_eq hZ Y ?_).symm
    refine le_antisymm ?_ (isMinOn_downSubproblemSol hZ.isUnit Y (Set.mem_univ θ.wDown))
    have hstat_down : θ.wDown *
        (NeuralNetwork.swishGluHidden θ.wUp θ.wGate X *
          (NeuralNetwork.swishGluHidden θ.wUp θ.wGate X)ᵀ) =
        Y * (NeuralNetwork.swishGluHidden θ.wUp θ.wGate X)ᵀ := by
      have h0 : jointUpdateGradDown X Y θ.wDown θ.wUp θ.wGate = 0 := hgd
      rw [jointUpdateGradDown_def, NeuralNetwork.swishGluGradDown_def,
        NeuralNetwork.swishGluForward_eq_mul_swishGluHidden, smul_eq_zero] at h0
      rcases h0 with h2 | hmul
      · norm_num at h2
      · rw [Matrix.sub_mul, Matrix.mul_assoc, sub_eq_zero] at hmul
        exact hmul
    have hexcess_self := NeuralNetwork.swishGluLoss_sub_eq_of_normal_eq hstat_down
      (downSubproblemSol X Y θ.wUp θ.wGate)
    rw [← jointUpdateObj_def, ← jointUpdateObj_def] at hexcess_self
    have hsq0 : 0 ≤ ‖(downSubproblemSol X Y θ.wUp θ.wGate - θ.wDown) *
        NeuralNetwork.swishGluHidden θ.wUp θ.wGate X‖ ^ 2 := sq_nonneg _
    change jointUpdateObj X Y θ.wDown θ.wUp θ.wGate ≤
      jointUpdateObj X Y (downSubproblemSol X Y θ.wUp θ.wGate) θ.wUp θ.wGate
    linarith
  ext <;> simp [alternatingStep_def, hwUp, hwGate, hwDown]

/-- **Converse stationarity from fixed points**: for any nonzero step size `η ≠ 0`, every fixed
point `alternatingStep X Y η θ = θ` satisfies `IsJointStationary X Y θ` (and hence has zero
joint Fr\'echet derivative), without requiring invertibility of `Z * Zᵀ`. -/
theorem stationary_of_alternatingStep_eq_self {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p]
    {X Y : Matrix m p ℝ} {η : ℝ} (hη : η ≠ 0) {θ : GluLayerWeights m r}
    (hfix : alternatingStep X Y η θ = θ) :
    IsJointStationary X Y θ := by
  have hwUp_eq : θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate = θ.wUp :=
    congrArg GluLayerWeights.wUp hfix
  have hwGate_eq : θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate = θ.wGate :=
    congrArg GluLayerWeights.wGate hfix
  have hwDown_eq :
      downSubproblemPinv X Y
          (θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate)
          (θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate) =
        θ.wDown :=
    congrArg GluLayerWeights.wDown hfix
  have hgu : jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate = 0 := by
    have hsmul : η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate = 0 := sub_eq_self.mp hwUp_eq
    exact (smul_eq_zero.mp hsmul).resolve_left hη
  have hgg : jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate = 0 := by
    have hsmul : η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate = 0 := sub_eq_self.mp hwGate_eq
    exact (smul_eq_zero.mp hsmul).resolve_left hη
  have hwDown_pinv : θ.wDown = downSubproblemPinv X Y θ.wUp θ.wGate := by
    rw [hwUp_eq, hwGate_eq] at hwDown_eq
    exact hwDown_eq.symm
  have hgd : jointUpdateGradDown X Y θ.wDown θ.wUp θ.wGate = 0 := by
    have hmul : θ.wDown *
        (NeuralNetwork.swishGluHidden θ.wUp θ.wGate X *
          (NeuralNetwork.swishGluHidden θ.wUp θ.wGate X)ᵀ) =
        Y * (NeuralNetwork.swishGluHidden θ.wUp θ.wGate X)ᵀ := by
      rw [hwDown_pinv]
      exact NeuralNetwork.swishGluDownPinv_mul X Y θ.wUp θ.wGate
    rw [jointUpdateGradDown_def, NeuralNetwork.swishGluGradDown_def,
      NeuralNetwork.swishGluForward_eq_mul_swishGluHidden, Matrix.sub_mul, Matrix.mul_assoc,
      hmul, sub_self, smul_zero]
  exact ⟨hgd, hgu, hgg⟩

/-- **Strict objective descent at non-stationary points**: whenever
`jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate ≠ 0` or
`jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate ≠ 0`, there exists `η₀ > 0` such that for every
`η ∈ Set.Ioo 0 η₀`, `alternatingStep X Y η θ` strictly decreases `jointUpdateObj`. -/
theorem alternatingStep_strict_descent_of_nonstationary {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p]
    {X Y : Matrix m p ℝ} {θ : GluLayerWeights m r}
    (hne : jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate ≠ 0 ∨
      jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate ≠ 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, η ∈ Set.Ioo 0 η₀ →
      jointUpdateObj X Y (alternatingStep X Y η θ).wDown (alternatingStep X Y η θ).wUp
          (alternatingStep X Y η θ).wGate <
        jointUpdateObj X Y θ.wDown θ.wUp θ.wGate := by
  set Gu := jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate
  set Gg := jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate
  let g : ℝ → ℝ := fun η ↦ jointUpdateObj X Y θ.wDown (θ.wUp - η • Gu) (θ.wGate - η • Gg)
  let γ₁ : ℝ → Matrix r m ℝ := fun η ↦ θ.wUp + η • (-Gu)
  let γ₂ : ℝ → Matrix r m ℝ := fun η ↦ θ.wGate + η • (-Gg)
  let γ : ℝ → Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ :=
    fun η ↦ (θ.wDown, γ₁ η, γ₂ η)
  have hγ₁ : HasDerivAt γ₁ (-Gu) 0 := by
    have hL1 : HasFDerivAt (fun η : ℝ ↦ η • (-Gu))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (-Gu)) 0 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (-Gu)).hasFDerivAt
    exact (hL1.const_add θ.wUp).hasDerivAt.congr_deriv (one_smul ℝ (-Gu))
  have hγ₂ : HasDerivAt γ₂ (-Gg) 0 := by
    have hL2 : HasFDerivAt (fun η : ℝ ↦ η • (-Gg))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (-Gg)) 0 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (-Gg)).hasFDerivAt
    exact (hL2.const_add θ.wGate).hasDerivAt.congr_deriv (one_smul ℝ (-Gg))
  have hγ : HasDerivAt γ (0, -Gu, -Gg) 0 :=
    (hasDerivAt_const (0 : ℝ) θ.wDown).prodMk (hγ₁.prodMk hγ₂)
  have hf := hasFDerivAt_jointUpdateObj X Y θ.wDown θ.wUp θ.wGate
  have hγ0 : γ 0 = (θ.wDown, θ.wUp, θ.wGate) := by
    simp [γ, γ₁, γ₂]
  rw [← hγ0] at hf
  have hg_deriv : HasDerivAt g (-(‖Gu‖ ^ 2 + ‖Gg‖ ^ 2)) 0 := by
    have hcomp := hf.comp_hasDerivAt 0 hγ
    have hval :
        ((Optimization.frobeniusDualCLM (jointUpdateGradDown X Y θ.wDown θ.wUp θ.wGate)).coprod
          ((Optimization.frobeniusDualCLM (jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate)).coprod
            (Optimization.frobeniusDualCLM (jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate))))
          (0, -Gu, -Gg) =
          -(‖Gu‖ ^ 2 + ‖Gg‖ ^ 2) := by
      simp only [ContinuousLinearMap.coprod_apply, Optimization.frobeniusDualCLM_apply,
        inner_zero_right, zero_add, inner_neg_right]
      dsimp only [Gu, Gg]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hcomp' := hcomp.congr_deriv hval
    have hgeq :
        ((fun θ : Matrix m r ℝ × Matrix r m ℝ × Matrix r m ℝ ↦
          jointUpdateObj X Y θ.1 θ.2.1 θ.2.2) ∘ γ) = g := by
      ext η
      simp [g, γ, γ₁, γ₂, sub_eq_add_neg]
    rwa [hgeq] at hcomp'
  have hslope_neg : -(‖Gu‖ ^ 2 + ‖Gg‖ ^ 2) < 0 := by
    rcases hne with hu | hg
    · have hu_pos : 0 < ‖Gu‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      linarith [sq_nonneg ‖Gg‖]
    · have hg_pos : 0 < ‖Gg‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
      linarith [sq_nonneg ‖Gu‖]
  rw [hasDerivAt_iff_tendsto_slope] at hg_deriv
  have htend : Filter.Tendsto (fun η : ℝ ↦ (g η - g 0) / η) (nhdsWithin 0 {0}ᶜ)
      (nhds (-(‖Gu‖ ^ 2 + ‖Gg‖ ^ 2))) := by
    refine hg_deriv.congr' (Filter.Eventually.of_forall fun η ↦ ?_)
    simp [slope_def_field]
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨η₀, hη₀, hball⟩ := htend ((‖Gu‖ ^ 2 + ‖Gg‖ ^ 2) / 2) (by linarith)
  refine ⟨η₀, hη₀, fun η hη ↦ ?_⟩
  have hη_mem : η ∈ ({0}ᶜ : Set ℝ) := ne_of_gt hη.1
  have hη_dist : dist η 0 < η₀ := by
    simpa [Real.dist_eq, abs_of_pos hη.1] using hη.2
  have hdiff := hball hη_mem hη_dist
  rw [Real.dist_eq, abs_lt] at hdiff
  have hquot_neg : (g η - g 0) / η < 0 := by linarith
  have hg_lt : g η < g 0 := by
    have hmul := mul_lt_mul_of_pos_right hquot_neg hη.1
    rw [div_mul_cancel₀ _ (ne_of_gt hη.1), zero_mul] at hmul
    linarith
  have hg0 : g 0 = jointUpdateObj X Y θ.wDown θ.wUp θ.wGate := by
    simp [g]
  have hdown := (alternatingStep_down_descent X Y η θ).2
  change jointUpdateObj X Y (alternatingStep X Y η θ).wDown (alternatingStep X Y η θ).wUp
      (alternatingStep X Y η θ).wGate ≤ g η at hdown
  linarith

end AlternatingMinimizationAlgorithm

section ErrataAndEndToEndWitness

/-- Literal Eq. (13a)–(13d) update from `SPAP.tex` line 368 (`\eqref{algo:SPAP-alternating}`),
where `Z_swap^{(k+1)} = Wgate^{(k+1)} * X ⊙ swish(Wup^{(k+1)} * X)` swaps `Wup^{(k+1)}` and
`Wgate^{(k+1)}`. -/
noncomputable def alternatingStepEq13cBuggy {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] (X Y : Matrix m p ℝ) (η : ℝ) (θ : GluLayerWeights m r) :
    GluLayerWeights m r :=
  let wUpNext := θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate
  let wGateNext := θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate
  let Zswap := NeuralNetwork.swishGluHidden wGateNext wUpNext X
  let wDownNext := Y * Zswapᵀ * (Zswap * Zswapᵀ)⁻¹
  ⟨wDownNext, wUpNext, wGateNext⟩

/-- Unfolded definition of `Papers.arxiv_2505_03373.alternatingStepEq13cBuggy`. -/
theorem alternatingStepEq13cBuggy_def {m r p : Type*} [Fintype m] [Fintype r] [Fintype p]
    [DecidableEq r] (X Y : Matrix m p ℝ) (η : ℝ) (θ : GluLayerWeights m r) :
    alternatingStepEq13cBuggy X Y η θ =
      ⟨Y * (NeuralNetwork.swishGluHidden
          (θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate)
          (θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate) X)ᵀ *
        (NeuralNetwork.swishGluHidden
          (θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate)
          (θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate) X *
          (NeuralNetwork.swishGluHidden
            (θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate)
            (θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate) X)ᵀ)⁻¹,
        θ.wUp - η • jointUpdateGradUp X Y θ.wDown θ.wUp θ.wGate,
        θ.wGate - η • jointUpdateGradGate X Y θ.wDown θ.wUp θ.wGate⟩ := rfl

/-- **Compiling counterexample to `SPAP.tex` line 368 (swapped `Wup`/`Wgate` in Eq. (13c))**:
on `(m, r, p) = (2, 2, 2)` with `X = 1`, `Wup₀ = 1`, `Wgate₀ = diag(1, -1)`, `Wdown₀ = 1`,
and `Y = diag(swish 1, swish (-1))`:
1. `θ₀ = ⟨Wdown₀, Wup₀, Wgate₀⟩` is an exact global minimizer (`jointUpdateObj = 0`) and joint
   first-order stationary point (`IsJointStationary X Y θ₀` and `fderiv = 0`), with strictly
   positive definite (hence invertible) hidden Gram matrix `Z₀ * Z₀ᵀ`.
2. For **every** step size `η : ℝ`, the swapped hidden matrix `Zswap * Zswapᵀ` is also invertible
   (`IsUnit`), yet literal Eq. (13c)–(13d) (`alternatingStepEq13cBuggy X Y η θ₀`) strictly
   **increases** `jointUpdateObj` from `0` to a positive value, whereas `alternatingStep X Y η θ₀`
   preserves `θ₀` and `jointUpdateObj = 0`. -/
theorem alternating_eq13c_swap_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Wup₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Wgate₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let Wdown₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![NeuralNetwork.swish 1, NeuralNetwork.swish (-1)]
    let θ₀ : GluLayerWeights (Fin 2) (Fin 2) := ⟨Wdown₀, Wup₀, Wgate₀⟩
    jointUpdateObj X Y θ₀.wDown θ₀.wUp θ₀.wGate = 0 ∧
    IsJointStationary X Y θ₀ ∧
    (NeuralNetwork.swishGluHidden θ₀.wUp θ₀.wGate X *
      (NeuralNetwork.swishGluHidden θ₀.wUp θ₀.wGate X)ᵀ).PosDef ∧
    ∀ η : ℝ,
      let θBug := alternatingStepEq13cBuggy X Y η θ₀
      let Zswap := NeuralNetwork.swishGluHidden θBug.wGate θBug.wUp X
      IsUnit (Zswap * Zswapᵀ) ∧
      0 < jointUpdateObj X Y θBug.wDown θBug.wUp θBug.wGate ∧
      alternatingStep X Y η θ₀ = θ₀ := by
  intro X Wup₀ Wgate₀ Wdown₀ Y θ₀
  set a : ℝ := NeuralNetwork.swish 1
  set b : ℝ := NeuralNetwork.swish (-1)
  have ha_pos : 0 < a := (NeuralNetwork.swish_pos_iff 1).mpr one_pos
  have hb_neg : b < 0 := (NeuralNetwork.swish_neg_iff (-1)).mpr (by norm_num)
  have hab_pos : 0 < a + b := by
    have hsub : a - b = 1 := NeuralNetwork.swish_sub_swish_neg 1
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have ha_gt : (1 / 2 : ℝ) < a := by
      have ha_eq : a = (1 + Real.exp (-1))⁻¹ := by
        simp [a, NeuralNetwork.swish_def, Real.sigmoid_def]
      rw [ha_eq]
      have hden_pos : 0 < 1 + Real.exp (-1) := by positivity
      rw [one_div, inv_lt_inv₀ (by norm_num) hden_pos]
      linarith
    linarith
  have hZ₀ : NeuralNetwork.swishGluHidden Wup₀ Wgate₀ X = Matrix.diagonal ![a, b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Wup₀, Wgate₀, X, a, b, Fin.sum_univ_two]
  have hfwd₀ : NeuralNetwork.swishGluForward Wdown₀ Wup₀ Wgate₀ X = Y := by
    rw [NeuralNetwork.swishGluForward_eq_mul_swishGluHidden, hZ₀]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Wdown₀, Y, a, b, Matrix.mul_apply, Fin.sum_univ_two]
  have hobj₀ : jointUpdateObj X Y θ₀.wDown θ₀.wUp θ₀.wGate = 0 := by
    rw [jointUpdateObj_eq_norm_sq]
    change ‖NeuralNetwork.swishGluForward Wdown₀ Wup₀ Wgate₀ X - Y‖ ^ 2 = 0
    rw [hfwd₀, sub_self, norm_zero]
    norm_num
  have hstat₀ : IsJointStationary X Y θ₀ := by
    refine ⟨?_, ?_, ?_⟩
    · simp [jointUpdateGradDown_def, NeuralNetwork.swishGluGradDown_def, θ₀, hfwd₀]
    · simp [jointUpdateGradUp_def, NeuralNetwork.swishGluGradUp_def, θ₀, hfwd₀]
    · simp [jointUpdateGradGate_def, NeuralNetwork.swishGluGradGate_def, θ₀, hfwd₀]
  have hPD₀ :
      (NeuralNetwork.swishGluHidden θ₀.wUp θ₀.wGate X *
        (NeuralNetwork.swishGluHidden θ₀.wUp θ₀.wGate X)ᵀ).PosDef := by
    have hdiag :
        NeuralNetwork.swishGluHidden θ₀.wUp θ₀.wGate X *
          (NeuralNetwork.swishGluHidden θ₀.wUp θ₀.wGate X)ᵀ =
        Matrix.diagonal ![a ^ 2, b ^ 2] := by
      change NeuralNetwork.swishGluHidden Wup₀ Wgate₀ X *
        (NeuralNetwork.swishGluHidden Wup₀ Wgate₀ X)ᵀ = Matrix.diagonal ![a ^ 2, b ^ 2]
      rw [hZ₀]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [hdiag]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact sq_pos_of_pos ha_pos
    · exact sq_pos_of_ne_zero (ne_of_lt hb_neg)
  refine ⟨hobj₀, hstat₀, hPD₀, fun η ↦ ?_⟩
  intro θBug Zswap
  have hwUp_bug : θBug.wUp = Wup₀ := by
    simp [θBug, alternatingStepEq13cBuggy_def, θ₀, hstat₀.2.1]
  have hwGate_bug : θBug.wGate = Wgate₀ := by
    simp [θBug, alternatingStepEq13cBuggy_def, θ₀, hstat₀.2.2]
  have hZswap_eq : Zswap = Matrix.diagonal ![a, -a] := by
    dsimp only [Zswap]
    rw [hwUp_bug, hwGate_bug]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Wup₀, Wgate₀, X, a, Fin.sum_univ_two]
  have hZZ_eq : Zswap * Zswapᵀ = Matrix.diagonal ![a ^ 2, a ^ 2] := by
    rw [hZswap_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hZZ_PD : (Zswap * Zswapᵀ).PosDef := by
    rw [hZZ_eq]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> exact sq_pos_of_pos ha_pos
  have hZZ_unit : IsUnit (Zswap * Zswapᵀ) := hZZ_PD.isUnit
  have hZZ_inv : (Zswap * Zswapᵀ)⁻¹ = Matrix.diagonal ![1 / a ^ 2, 1 / a ^ 2] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hZZ_eq]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha_ne]
  have hwDown_bug : θBug.wDown = Matrix.diagonal ![1, -b / a] := by
    have hdef : θBug.wDown = Y * Zswapᵀ * (Zswap * Zswapᵀ)⁻¹ := rfl
    rw [hdef, hZZ_inv, hZswap_eq]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      rfl
    · simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      rfl
  have hobj_pos : 0 < jointUpdateObj X Y θBug.wDown θBug.wUp θBug.wGate := by
    rw [jointUpdateObj_eq_norm_sq, NeuralNetwork.swishGluForward_eq_mul_swishGluHidden,
      hwUp_bug, hwGate_bug, hwDown_bug, hZ₀]
    have hres_11 :
        ((Matrix.diagonal ![1, -b / a] * Matrix.diagonal ![a, b] - Y) (1 : Fin 2) (1 : Fin 2)) =
          (-b / a) * (a + b) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      simp [Y]
      field_simp
      ring
    have hres_11_pos :
        0 <
          (Matrix.diagonal ![1, -b / a] * Matrix.diagonal ![a, b] - Y) (1 : Fin 2) (1 : Fin 2) := by
      rw [hres_11]
      exact mul_pos (div_pos (neg_pos.mpr hb_neg) ha_pos) hab_pos
    have hnorm_pos : 0 < ‖Matrix.diagonal ![1, -b / a] * Matrix.diagonal ![a, b] - Y‖ := by
      have hle := Matrix.norm_apply_le_frobenius_norm
        (Matrix.diagonal ![1, -b / a] * Matrix.diagonal ![a, b] - Y) (1 : Fin 2) (1 : Fin 2)
      rw [Real.norm_of_nonneg hres_11_pos.le] at hle
      linarith
    exact sq_pos_of_pos hnorm_pos
  exact ⟨hZZ_unit, hobj_pos, alternatingStep_eq_self_of_stationary hstat₀ hPD₀ η⟩

/-- **End-to-end $3 \to 2$ structured pruning and alternating weight-recovery witness**:
on a $3$-neuron Swish-GLU layer `(Wdown₀, Wup₀, Wgate₀)` with redundant middle neuron `1 : Fin 3`,
1. Section 3.1 exact relaxation (`structured_relaxation`) and submatrix compression along
   `ι = Fin.succAbove 1 : Fin 2 → Fin 3` produce compressed $2$-neuron weights achieving
   `jointUpdateObj = 0` (`jointUpdateObj_pruneCols_pruneRows`).
2. Perturbing the compressed weights (`θPert`) yields nonzero gradients where `alternatingStep`
   strictly reduces `jointUpdateObj` for small positive learning rates, while the compressed
   weights `θComp` form a stationary fixed point of `alternatingStep` with zero reconstruction
   error. -/
theorem spap_end_to_end_pruning_recovery_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Wdown₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 1]]
    let Wup₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, -5], ![0, 1]]
    let Wgate₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-3, 4], ![0, -1]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := NeuralNetwork.swishGluForward Wdown₀ Wup₀ Wgate₀ X
    let ι : Fin 2 → Fin 3 := Fin.succAbove 1
    let θComp : GluLayerWeights (Fin 2) (Fin 2) :=
      ⟨NeuralNetwork.gluPruneCols Wdown₀ ι,
       NeuralNetwork.gluPruneRows Wup₀ ι,
       NeuralNetwork.gluPruneRows Wgate₀ ι⟩
    let θPert : GluLayerWeights (Fin 2) (Fin 2) := ⟨1, 1, 0⟩
    jointUpdateObj X Y θComp.wDown θComp.wUp θComp.wGate = 0 ∧
    IsJointStationary X Y θComp ∧
    (∀ η : ℝ, alternatingStep X Y η θComp = θComp) ∧
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioo 0 η₀,
      jointUpdateObj X Y (alternatingStep X Y η θPert).wDown (alternatingStep X Y η θPert).wUp
          (alternatingStep X Y η θPert).wGate <
        jointUpdateObj X Y θPert.wDown θPert.wUp θPert.wGate) := by
  intro X Wdown₀ Wup₀ Wgate₀ Y ι θComp θPert
  have hzero1 : ∀ j : Fin 3, j ∉ Set.range ι → ∀ a : Fin 2, Wdown₀ a j = 0 := by
    intro j hj a
    fin_cases j
    · exact absurd ⟨0, rfl⟩ hj
    · fin_cases a <;> rfl
    · exact absurd ⟨1, rfl⟩ hj
  have hcomp_eq :
      NeuralNetwork.swishGluForward θComp.wDown θComp.wUp θComp.wGate X = Y :=
    swishGluCompressionInvariance Wdown₀ Wup₀ Wgate₀ X Fin.succAbove_right_injective hzero1
  have hobj_comp : jointUpdateObj X Y θComp.wDown θComp.wUp θComp.wGate = 0 := by
    rw [jointUpdateObj_eq_norm_sq, hcomp_eq, sub_self, norm_zero]
    norm_num
  have hstat_comp : IsJointStationary X Y θComp := by
    refine ⟨?_, ?_, ?_⟩
    · simp [jointUpdateGradDown_def, NeuralNetwork.swishGluGradDown_def, hcomp_eq]
    · simp [jointUpdateGradUp_def, NeuralNetwork.swishGluGradUp_def, hcomp_eq]
    · simp [jointUpdateGradGate_def, NeuralNetwork.swishGluGradGate_def, hcomp_eq]
  have hY_diag :
      Y = Matrix.diagonal ![NeuralNetwork.swish 1, NeuralNetwork.swish (-1)] := by
    rw [← hcomp_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [θComp, NeuralNetwork.gluPruneCols_def, NeuralNetwork.gluPruneRows_def,
        Wdown₀, Wup₀, Wgate₀, ι, X, Fin.sum_univ_two]
  have hPD_comp :
      (NeuralNetwork.swishGluHidden θComp.wUp θComp.wGate X *
        (NeuralNetwork.swishGluHidden θComp.wUp θComp.wGate X)ᵀ).PosDef := by
    have hZ :
        NeuralNetwork.swishGluHidden θComp.wUp θComp.wGate X =
          Matrix.diagonal ![NeuralNetwork.swish 1, NeuralNetwork.swish (-1)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [θComp, NeuralNetwork.gluPruneRows_def, Wup₀, Wgate₀, ι, X, Fin.sum_univ_two]
    have hdiag :
        NeuralNetwork.swishGluHidden θComp.wUp θComp.wGate X *
          (NeuralNetwork.swishGluHidden θComp.wUp θComp.wGate X)ᵀ =
        Matrix.diagonal ![NeuralNetwork.swish 1 ^ 2, NeuralNetwork.swish (-1) ^ 2] := by
      rw [hZ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [hdiag]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact sq_pos_of_pos ((NeuralNetwork.swish_pos_iff 1).mpr one_pos)
    · exact sq_pos_of_ne_zero (ne_of_lt ((NeuralNetwork.swish_neg_iff (-1)).mpr (by norm_num)))
  have hpert_ne : jointUpdateGradGate X Y θPert.wDown θPert.wUp θPert.wGate ≠ 0 := by
    intro h0
    have h00 : jointUpdateGradGate X Y θPert.wDown θPert.wUp θPert.wGate 0 0 = 0 := by
      simp [h0]
    have hval :
        jointUpdateGradGate X Y θPert.wDown θPert.wUp θPert.wGate 0 0 =
          -NeuralNetwork.swish 1 := by
      rw [hY_diag]
      simp [jointUpdateGradGate_def, NeuralNetwork.swishGluGradGate_def, θPert, X,
        NeuralNetwork.swishDeriv_def, NeuralNetwork.swishGluForward_def,
        NeuralNetwork.gluForward_def]
      ring
    rw [hval] at h00
    have ha_pos : 0 < NeuralNetwork.swish 1 := (NeuralNetwork.swish_pos_iff 1).mpr one_pos
    linarith
  exact ⟨hobj_comp, hstat_comp, fun η ↦ alternatingStep_eq_self_of_stationary hstat_comp hPD_comp η,
    alternatingStep_strict_descent_of_nonstationary (Or.inr hpert_ne)⟩

end ErrataAndEndToEndWitness

end Papers.arxiv_2505_03373
