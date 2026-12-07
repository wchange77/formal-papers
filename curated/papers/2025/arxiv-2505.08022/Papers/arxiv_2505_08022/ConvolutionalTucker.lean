module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, H. Lexie Yang, Stefan
   Schnake, "Dynamical Low-Rank Compression of Neural Networks with Robustness under Adversarial
   Attacks", arXiv:2505.08022 (v1), https://arxiv.org/abs/2505.08022. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import Papers.arxiv_2505_08022.Regularizer

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Convolutional Neural Network Tucker Extension

This module formalizes Section 5.1 (`\label{sec_tensor_extension}`,
`\label{eqn:convolution_contraction}`, `\label{eqn:tucker_factorization}`,
`\label{eqn:convolution_low-rank}`, `output.tex:427-461`) of Schotthöfer, Yang, and Schnake
(`arXiv:2505.08022v1`):

- **2D convolutional contraction and feature-mode Tucker decomposition**: full 2D convolution
  contraction `convContract2D`, feature-mode Tucker kernel `tuckerConvKernel`, bundled canonical
  `Matrix.TuckerDecomp` representation `convTuckerDecomp` (preserving `IsOrthogonal` when `U_O` and
  `U_I` have orthonormal columns), and exact agreement with `Matrix.multilinearContract`.
- **Exact 3-step low-rank convolution equivalence**:
  `convContract2D_tucker_eq_prolong_latent_retract` proves that convolving with the Tucker kernel
  equals input channel retraction (`convRetractX`), reduced latent convolution (`convContract2D`),
  and output channel prolongation (`convProlongY`).
- **Mode-1 matricization and convolutional robustness regularizer**: `mode1Mat` (identified with
  `Matrix.modeUnfold 0`), matrix-vector convolution identity `convContract2D_eq_mode1Mat_mulVec`,
  and `convRobustnessRegularizer` ($\mathcal{R}(\mathrm{Mat}(S)^\top)$ via the $r_O \times r_O$ Gram
  matrix $\mathrm{Mat}(S)\mathrm{Mat}(S)^\top$, agreeing with `robustnessRegularizer Mᵀ` on
  $1 \times 1$ kernels).

## Main declarations

- `Papers.«arxiv-2505.08022».convContract2D`
- `Papers.«arxiv-2505.08022».tuckerConvKernel`,
  `Papers.«arxiv-2505.08022».convTuckerDecomp`,
  `Papers.«arxiv-2505.08022».isOrthogonal_convTuckerDecomp`,
  `Papers.«arxiv-2505.08022».tuckerConvKernel_eq_convTuckerDecomp_eval`,
  `Papers.«arxiv-2505.08022».tuckerConvKernel_eq_multilinearContract`
- `Papers.«arxiv-2505.08022».convRetractX`,
  `Papers.«arxiv-2505.08022».convProlongY`,
  `Papers.«arxiv-2505.08022».convContract2D_tucker_eq_prolong_latent_retract`
- `Papers.«arxiv-2505.08022».mode1Mat`,
  `Papers.«arxiv-2505.08022».mode1Mat_eq_modeUnfold`,
  `Papers.«arxiv-2505.08022».convContract2D_eq_mode1Mat_mulVec`,
  `Papers.«arxiv-2505.08022».convRobustnessRegularizer`,
  `Papers.«arxiv-2505.08022».convRobustnessRegularizer_sq_oneByOne`

## Source correspondence

- `output.tex` (`arXiv:2505.08022v1`):
  - Section 5.1, Equation (9) (`\label{eqn:convolution_contraction}`, lines 429–436):
    `convContract2D`.
  - Section 5.1, Equation (10) (`\label{eqn:tucker_factorization}`, lines 437–442):
    `tuckerConvKernel`, `convTuckerDecomp`, `isOrthogonal_convTuckerDecomp`,
    `tuckerConvKernel_eq_convTuckerDecomp_eval`, `tuckerConvKernel_eq_multilinearContract`.
  - Section 5.1, Equations (11a)–(11c) (`\label{eqn:convolution_low-rank}`, lines 443–454):
    `convRetractX`, `convProlongY`, `convContract2D_tucker_eq_prolong_latent_retract`.
  - Section 5.1, Convolutional regularization (lines 456–461):
    `mode1Mat`, `mode1Mat_eq_modeUnfold`, `convContract2D_eq_mode1Mat_mulVec`,
    `convRobustnessRegularizer`, `convRobustnessRegularizer_sq_oneByOne`.
-/

public section

namespace Papers.arxiv_2505_08022

open scoped Matrix Matrix.Norms.Frobenius

section ConvTuckerExtension

/-- Full 2D convolutional contraction: for kernel `C : Fin nO → Fin nI → ιW → ιH → ℝ` and feature
tensor `X : Fin nI → ιX → ιY → ℝ` with window shift maps `shiftW : ιX → ιW → ιX` and
`shiftH : ιY → ιH → ιY`,
`convContract2D shiftW shiftH C X o w h =
  ∑ c, ∑ sw, ∑ sh, C o c sw sh * X c (shiftW w sw) (shiftH h sh)`. -/
def convContract2D {nO nI : ℕ} {ιW ιH ιX ιY : Type*}
    [Fintype ιW] [Fintype ιH]
    (shiftW : ιX → ιW → ιX) (shiftH : ιY → ιH → ιY)
    (C : Fin nO → Fin nI → ιW → ιH → ℝ)
    (X : Fin nI → ιX → ιY → ℝ)
    (o : Fin nO) (w : ιX) (h : ιY) : ℝ :=
  ∑ c : Fin nI, ∑ sw : ιW, ∑ sh : ιH, C o c sw sh * X c (shiftW w sw) (shiftH h sh)

theorem convContract2D_def {nO nI : ℕ} {ιW ιH ιX ιY : Type*}
    [Fintype ιW] [Fintype ιH]
    (shiftW : ιX → ιW → ιX) (shiftH : ιY → ιH → ιY)
    (C : Fin nO → Fin nI → ιW → ιH → ℝ)
    (X : Fin nI → ιX → ιY → ℝ)
    (o : Fin nO) (w : ιX) (h : ιY) :
    convContract2D shiftW shiftH C X o w h =
      ∑ c : Fin nI, ∑ sw : ιW, ∑ sh : ιH, C o c sw sh * X c (shiftW w sw) (shiftH h sh) := by rfl

/-- Feature-mode Tucker factorization of a 4D convolutional kernel:
`C(o, i, sw, sh) = ∑ qO, ∑ qI, U_O o qO * U_I i qI * S qO qI sw sh`. -/
def tuckerConvKernel {nO nI rO rI : ℕ} {ιW ιH : Type*}
    (U_O : Matrix (Fin nO) (Fin rO) ℝ)
    (U_I : Matrix (Fin nI) (Fin rI) ℝ)
    (S : Fin rO → Fin rI → ιW → ιH → ℝ) :
    Fin nO → Fin nI → ιW → ιH → ℝ :=
  fun o i sw sh ↦ ∑ qO : Fin rO, ∑ qI : Fin rI, U_O o qO * U_I i qI * S qO qI sw sh

theorem tuckerConvKernel_def {nO nI rO rI : ℕ} {ιW ιH : Type*}
    (U_O : Matrix (Fin nO) (Fin rO) ℝ)
    (U_I : Matrix (Fin nI) (Fin rI) ℝ)
    (S : Fin rO → Fin rI → ιW → ιH → ℝ) :
    tuckerConvKernel U_O U_I S =
      fun o i sw sh ↦ ∑ qO : Fin rO, ∑ qI : Fin rI, U_O o qO * U_I i qI * S qO qI sw sh := by rfl

/-- Core mode dimensions `(rO, rI, sW, sH)` for the 4-mode Tucker kernel contraction. -/
@[expose, reducible] def convModeCoreDim (rO rI sW sH : ℕ) : Fin 4 → ℕ
  | 0 => rO
  | 1 => rI
  | 2 => sW
  | 3 => sH

/-- Output mode dimensions `(nO, nI, sW, sH)` for the 4-mode Tucker kernel contraction. -/
@[expose, reducible] def convModeOutDim (nO nI sW sH : ℕ) : Fin 4 → ℕ
  | 0 => nO
  | 1 => nI
  | 2 => sW
  | 3 => sH

/-- Bundled 4-mode `Matrix.TuckerDecomp` for a convolutional kernel with feature bases `U_O`, `U_I`
and identity factors on the spatial window modes `sW`, `sH`. -/
def convTuckerDecomp {nO nI rO rI sW sH : ℕ}
    (U_O : Matrix (Fin nO) (Fin rO) ℝ)
    (U_I : Matrix (Fin nI) (Fin rI) ℝ)
    (S : Fin rO → Fin rI → Fin sW → Fin sH → ℝ) :
    Matrix.TuckerDecomp 4 (convModeOutDim nO nI sW sH) (convModeCoreDim rO rI sW sH) ℝ where
  core := fun θ ↦ S (θ 0) (θ 1) (θ 2) (θ 3)
  factors := fun k ↦ match k with
    | ⟨0, _⟩ => U_O
    | ⟨1, _⟩ => U_I
    | ⟨2, _⟩ => (1 : Matrix (Fin sW) (Fin sW) ℝ)
    | ⟨3, _⟩ => (1 : Matrix (Fin sH) (Fin sH) ℝ)

/-- When `U_O` and `U_I` have orthonormal columns, `convTuckerDecomp U_O U_I S` is an orthogonal
4-mode Tucker decomposition (`Matrix.TuckerDecomp.IsOrthogonal`). -/
theorem isOrthogonal_convTuckerDecomp {nO nI rO rI sW sH : ℕ}
    {U_O : Matrix (Fin nO) (Fin rO) ℝ} {U_I : Matrix (Fin nI) (Fin rI) ℝ}
    (hUO : U_O.IsOrthonormalCols) (hUI : U_I.IsOrthonormalCols)
    (S : Fin rO → Fin rI → Fin sW → Fin sH → ℝ) :
    (convTuckerDecomp U_O U_I S).IsOrthogonal := by
  intro k
  fin_cases k
  · exact hUO
  · exact hUI
  · exact Matrix.isOrthonormalCols_one
  · exact Matrix.isOrthonormalCols_one

/-- Consistency of `tuckerConvKernel` with `Matrix.multilinearContract` on the 4-mode kernel
tensor with identity factors on the spatial window modes. -/
theorem tuckerConvKernel_eq_multilinearContract {nO nI rO rI sW sH : ℕ}
    (U_O : Matrix (Fin nO) (Fin rO) ℝ)
    (U_I : Matrix (Fin nI) (Fin rI) ℝ)
    (S : Fin rO → Fin rI → Fin sW → Fin sH → ℝ)
    (o : Fin nO) (i : Fin nI) (sw : Fin sW) (sh : Fin sH) :
    tuckerConvKernel U_O U_I S o i sw sh =
      Matrix.multilinearContract
        (ι := Fin 4)
        (Ω := fun k ↦ Fin (convModeOutDim nO nI sW sH k))
        (Θ := fun k ↦ Fin (convModeCoreDim rO rI sW sH k))
        (fun k ↦ match k with
          | ⟨0, _⟩ => U_O
          | ⟨1, _⟩ => U_I
          | ⟨2, _⟩ => (1 : Matrix (Fin sW) (Fin sW) ℝ)
          | ⟨3, _⟩ => (1 : Matrix (Fin sH) (Fin sH) ℝ))
        (fun θ ↦ S (θ 0) (θ 1) (θ 2) (θ 3))
        (fun k ↦ match k with
          | ⟨0, _⟩ => o
          | ⟨1, _⟩ => i
          | ⟨2, _⟩ => sw
          | ⟨3, _⟩ => sh) := by
  classical
  rw [tuckerConvKernel_def, Matrix.multilinearContract_apply]
  let e : ((k : Fin 4) → Fin (convModeCoreDim rO rI sW sH k)) ≃
      Fin rO × Fin rI × Fin sW × Fin sH :=
    { toFun := fun θ ↦ (θ 0, θ 1, θ 2, θ 3)
      invFun := fun p k ↦ match k with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2.1
        | ⟨3, _⟩ => p.2.2.2
      left_inv := fun θ ↦ by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp]
  simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_four]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun qO _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun qI _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single sw (fun a _ ha ↦ by simp [ha.symm]) (by simp),
    Finset.sum_eq_single sh (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
  simp only [↓reduceIte]

/-- Evaluation of the bundled `Matrix.TuckerDecomp` `convTuckerDecomp U_O U_I S` equals
`tuckerConvKernel U_O U_I S`. -/
theorem tuckerConvKernel_eq_convTuckerDecomp_eval {nO nI rO rI sW sH : ℕ}
    (U_O : Matrix (Fin nO) (Fin rO) ℝ)
    (U_I : Matrix (Fin nI) (Fin rI) ℝ)
    (S : Fin rO → Fin rI → Fin sW → Fin sH → ℝ)
    (o : Fin nO) (i : Fin nI) (sw : Fin sW) (sh : Fin sH) :
    tuckerConvKernel U_O U_I S o i sw sh =
      (convTuckerDecomp U_O U_I S).eval (fun k ↦ match k with
        | ⟨0, _⟩ => o
        | ⟨1, _⟩ => i
        | ⟨2, _⟩ => sw
        | ⟨3, _⟩ => sh) :=
  tuckerConvKernel_eq_multilinearContract U_O U_I S o i sw sh

/-- Input feature channel retraction `X_tilde(qI, w, h) = ∑ c, U_I c qI * X c w h` in low-rank 2D
convolution. -/
def convRetractX {nI rI : ℕ} {ιX ιY : Type*}
    (U_I : Matrix (Fin nI) (Fin rI) ℝ)
    (X : Fin nI → ιX → ιY → ℝ) :
    Fin rI → ιX → ιY → ℝ :=
  fun qI w h ↦ ∑ c : Fin nI, U_I c qI * X c w h

theorem convRetractX_def {nI rI : ℕ} {ιX ιY : Type*}
    (U_I : Matrix (Fin nI) (Fin rI) ℝ) (X : Fin nI → ιX → ιY → ℝ) :
    convRetractX U_I X = fun qI w h ↦ ∑ c : Fin nI, U_I c qI * X c w h := by rfl

/-- Output feature channel prolongation `Y(o, w, h) = ∑ qO, U_O o qO * Y_tilde qO w h` in low-rank
2D convolution. -/
def convProlongY {nO rO : ℕ} {ιX ιY : Type*}
    (U_O : Matrix (Fin nO) (Fin rO) ℝ)
    (Y_tilde : Fin rO → ιX → ιY → ℝ) :
    Fin nO → ιX → ιY → ℝ :=
  fun o w h ↦ ∑ qO : Fin rO, U_O o qO * Y_tilde qO w h

theorem convProlongY_def {nO rO : ℕ} {ιX ιY : Type*}
    (U_O : Matrix (Fin nO) (Fin rO) ℝ) (Y_tilde : Fin rO → ιX → ιY → ℝ) :
    convProlongY U_O Y_tilde = fun o w h ↦ ∑ qO : Fin rO, U_O o qO * Y_tilde qO w h := by rfl

/-- **Exact 3-step Tucker low-rank 2D convolution equivalence**: applying `convContract2D` with
the Tucker kernel `tuckerConvKernel U_O U_I S` agrees entrywise with input retraction
`convRetractX U_I X`, reduced latent convolution `convContract2D shiftW shiftH S`, and output
prolongation `convProlongY U_O`. -/
theorem convContract2D_tucker_eq_prolong_latent_retract {nO nI rO rI : ℕ} {ιW ιH ιX ιY : Type*}
    [Fintype ιW] [Fintype ιH]
    (shiftW : ιX → ιW → ιX) (shiftH : ιY → ιH → ιY)
    (U_O : Matrix (Fin nO) (Fin rO) ℝ)
    (U_I : Matrix (Fin nI) (Fin rI) ℝ)
    (S : Fin rO → Fin rI → ιW → ιH → ℝ)
    (X : Fin nI → ιX → ιY → ℝ)
    (o : Fin nO) (w : ιX) (h : ιY) :
    convContract2D shiftW shiftH (tuckerConvKernel U_O U_I S) X o w h =
      convProlongY U_O (convContract2D shiftW shiftH S (convRetractX U_I X)) o w h := by
  simp only [convContract2D_def, tuckerConvKernel_def, convProlongY_def, convRetractX_def]
  have h1 :
      (∑ c : Fin nI, ∑ sw : ιW, ∑ sh : ιH,
          (∑ qO : Fin rO, ∑ qI : Fin rI, U_O o qO * U_I c qI * S qO qI sw sh) *
            X c (shiftW w sw) (shiftH h sh)) =
        ∑ qO : Fin rO, ∑ qI : Fin rI, ∑ sw : ιW, ∑ sh : ιH, ∑ c : Fin nI,
          U_O o qO * (S qO qI sw sh * (U_I c qI * X c (shiftW w sw) (shiftH h sh))) := by
    let f : Fin nI → ιW → ιH → Fin rO → Fin rI → ℝ := fun c sw sh qO qI ↦
      U_O o qO * (S qO qI sw sh * (U_I c qI * X c (shiftW w sw) (shiftH h sh)))
    calc
      ∑ c : Fin nI, ∑ sw : ιW, ∑ sh : ιH,
          (∑ qO : Fin rO, ∑ qI : Fin rI, U_O o qO * U_I c qI * S qO qI sw sh) *
            X c (shiftW w sw) (shiftH h sh)
        = ∑ c : Fin nI, ∑ sw : ιW, ∑ sh : ιH, ∑ qO : Fin rO, ∑ qI : Fin rI,
            f c sw sh qO qI := by
          refine Finset.sum_congr rfl fun c _ ↦
            Finset.sum_congr rfl fun sw _ ↦ Finset.sum_congr rfl fun sh _ ↦ ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun qO _ ↦ Finset.sum_congr rfl fun qI _ ↦ ?_
          dsimp [f]; ring
      _ = ∑ c : Fin nI, ∑ sw : ιW, ∑ qO : Fin rO, ∑ sh : ιH, ∑ qI : Fin rI,
            f c sw sh qO qI :=
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun sw _ ↦ Finset.sum_comm
      _ = ∑ c : Fin nI, ∑ qO : Fin rO, ∑ sw : ιW, ∑ sh : ιH, ∑ qI : Fin rI,
            f c sw sh qO qI :=
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
      _ = ∑ qO : Fin rO, ∑ c : Fin nI, ∑ sw : ιW, ∑ sh : ιH, ∑ qI : Fin rI,
            f c sw sh qO qI := Finset.sum_comm
      _ = ∑ qO : Fin rO, ∑ c : Fin nI, ∑ sw : ιW, ∑ qI : Fin rI, ∑ sh : ιH,
            f c sw sh qO qI :=
          Finset.sum_congr rfl fun qO _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun sw _ ↦ Finset.sum_comm
      _ = ∑ qO : Fin rO, ∑ c : Fin nI, ∑ qI : Fin rI, ∑ sw : ιW, ∑ sh : ιH,
            f c sw sh qO qI :=
          Finset.sum_congr rfl fun qO _ ↦ Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
      _ = ∑ qO : Fin rO, ∑ qI : Fin rI, ∑ c : Fin nI, ∑ sw : ιW, ∑ sh : ιH,
            f c sw sh qO qI :=
          Finset.sum_congr rfl fun qO _ ↦ Finset.sum_comm
      _ = ∑ qO : Fin rO, ∑ qI : Fin rI, ∑ sw : ιW, ∑ c : Fin nI, ∑ sh : ιH,
            f c sw sh qO qI :=
          Finset.sum_congr rfl fun qO _ ↦ Finset.sum_congr rfl fun qI _ ↦ Finset.sum_comm
      _ = ∑ qO : Fin rO, ∑ qI : Fin rI, ∑ sw : ιW, ∑ sh : ιH, ∑ c : Fin nI,
            f c sw sh qO qI :=
          Finset.sum_congr rfl fun qO _ ↦ Finset.sum_congr rfl fun qI _ ↦
            Finset.sum_congr rfl fun sw _ ↦ Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun qO _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun qI _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun sw _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun sh _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- Mode-1 matricization `Mat(K) : Matrix (Fin rO) (Fin rI × ιW × ιH) ℝ` of a 4-way
convolutional tensor `K : Fin rO → Fin rI → ιW → ιH → ℝ`. -/
def mode1Mat {rO rI : ℕ} {ιW ιH : Type*}
    (K : Fin rO → Fin rI → ιW → ιH → ℝ) :
    Matrix (Fin rO) (Fin rI × ιW × ιH) ℝ :=
  Matrix.of fun qO p ↦ K qO p.1 p.2.1 p.2.2

theorem mode1Mat_def {rO rI : ℕ} {ιW ιH : Type*}
    (K : Fin rO → Fin rI → ιW → ιH → ℝ) :
    mode1Mat K = Matrix.of fun qO p ↦ K qO p.1 p.2.1 p.2.2 := by rfl

@[simp]
theorem mode1Mat_apply {rO rI : ℕ} {ιW ιH : Type*}
    (K : Fin rO → Fin rI → ιW → ιH → ℝ)
    (qO : Fin rO) (p : Fin rI × ιW × ιH) :
    mode1Mat K qO p = K qO p.1 p.2.1 p.2.2 := by rfl

/-- On finite spatial window types `Fin sW`, `Fin sH`, `mode1Mat K` matches `Matrix.modeUnfold 0`
up to the canonical complementary multi-index equivalence. -/
theorem mode1Mat_eq_modeUnfold {rO rI sW sH : ℕ}
    (K : Fin rO → Fin rI → Fin sW → Fin sH → ℝ)
    (qO : Fin rO) (p : Fin rI × Fin sW × Fin sH) :
    mode1Mat K qO p =
      Matrix.modeUnfold (d := 4) (n := convModeCoreDim rO rI sW sH) (0 : Fin 4)
        (fun θ ↦ K (θ 0) (θ 1) (θ 2) (θ 3))
        qO
        (fun j ↦ match j with
          | ⟨⟨1, _⟩, _⟩ => p.1
          | ⟨⟨2, _⟩, _⟩ => p.2.1
          | ⟨⟨3, _⟩, _⟩ => p.2.2
          | ⟨⟨0, _⟩, hj⟩ => absurd rfl hj) := by
  rw [mode1Mat_apply, Matrix.modeUnfold_apply]
  rfl

/-- Matrix-vector representation of `convContract2D` via mode-1 matricization:
`(convContract2D shiftW shiftH K X) o w h = (mode1Mat K *ᵥ patchVec) o`. -/
theorem convContract2D_eq_mode1Mat_mulVec {nO nI : ℕ} {ιW ιH ιX ιY : Type*}
    [Fintype ιW] [Fintype ιH]
    (shiftW : ιX → ιW → ιX) (shiftH : ιY → ιH → ιY)
    (K : Fin nO → Fin nI → ιW → ιH → ℝ)
    (X : Fin nI → ιX → ιY → ℝ)
    (o : Fin nO) (w : ιX) (h : ιY) :
    convContract2D shiftW shiftH K X o w h =
      (mode1Mat K *ᵥ fun p : Fin nI × ιW × ιH ↦ X p.1 (shiftW w p.2.1) (shiftH h p.2.2)) o := by
  rw [convContract2D_def, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- Robustness regularizer for a low-rank 2D convolutional core `S`, defined as
`‖Mat(S) * Mat(S)ᵀ - (1 / rO) ‖Mat(S)‖_F² I_{rO}‖_F` via the `rO × rO` Gram matrix
`Mat(S) * Mat(S)ᵀ`. -/
noncomputable def convRobustnessRegularizer {rO rI : ℕ} {ιW ιH : Type*}
    [Fintype ιW] [Fintype ιH]
    (S : Fin rO → Fin rI → ιW → ιH → ℝ) : ℝ :=
  ‖mode1Mat S * (mode1Mat S)ᵀ -
      ((1 / (rO : ℝ)) * ‖mode1Mat S‖ ^ 2) • (1 : Matrix (Fin rO) (Fin rO) ℝ)‖

theorem convRobustnessRegularizer_def {rO rI : ℕ} {ιW ιH : Type*}
    [Fintype ιW] [Fintype ιH]
    (S : Fin rO → Fin rI → ιW → ιH → ℝ) :
    convRobustnessRegularizer S =
      ‖mode1Mat S * (mode1Mat S)ᵀ -
        ((1 / (rO : ℝ)) * ‖mode1Mat S‖ ^ 2) • (1 : Matrix (Fin rO) (Fin rO) ℝ)‖ := by rfl

/-- When the spatial window is `1 × 1` and `rO = rI = r`, `convRobustnessRegularizer S` agrees
with `robustnessRegularizer Mᵀ` where `M qO qI = S qO qI 0 0`. -/
theorem convRobustnessRegularizer_sq_oneByOne {r : ℕ}
    (S : Fin r → Fin r → Fin 1 → Fin 1 → ℝ) :
    convRobustnessRegularizer S =
      robustnessRegularizer (Matrix.of fun qI qO : Fin r ↦ S qO qI 0 0) := by
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun qO qI : Fin r ↦ S qO qI 0 0
  have hMt : (Matrix.of fun qI qO : Fin r ↦ S qO qI 0 0) = Mᵀ := by
    ext qI qO; rfl
  have hgram : mode1Mat S * (mode1Mat S)ᵀ = Mᵀᵀ * Mᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mode1Mat_apply, M, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fintype.sum_prod_type]
  have hnorm_sq : ‖mode1Mat S‖ ^ 2 = ‖Mᵀ‖ ^ 2 := by
    have hs1 :
        ‖mode1Mat S‖ ^ 2 = ∑ qO : Fin r, ∑ p : Fin r × Fin 1 × Fin 1, (mode1Mat S qO p) ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hs2 : ‖Mᵀ‖ ^ 2 = ∑ qI : Fin r, ∑ qO : Fin r, (Mᵀ qI qO) ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hsc : (∑ qI : Fin r, ∑ qO : Fin r, (Mᵀ qI qO) ^ 2) =
        ∑ qO : Fin r, ∑ qI : Fin r, (Mᵀ qI qO) ^ 2 := Finset.sum_comm
    rw [hs1, hs2, hsc]
    refine Finset.sum_congr rfl fun qO _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun qI _ ↦ ?_
    simp [Fintype.sum_prod_type, M]
  rw [hMt, convRobustnessRegularizer_def, robustnessRegularizer_def, residualMatrix_def,
    alphaSq_def, hgram, hnorm_sq]

end ConvTuckerExtension

end Papers.arxiv_2505_08022
