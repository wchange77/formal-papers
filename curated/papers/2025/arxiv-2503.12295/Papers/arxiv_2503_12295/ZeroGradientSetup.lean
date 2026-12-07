module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2503_12295.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.RCLike.Basic

/-!
# Zero-Gradient Setup: Column-Truncated BaseConv, Partial Derivatives, and Symmetric Moments

Formalizes the column-truncated single-layer `BaseConv` parameterization, coordinate partial
derivatives, and moment-symmetric input distribution orthogonality lemmas from
`arXiv:2503.12295v1`, proved under standard Lean axioms.

## Source correspondence

* `appendix/theorems/dervis/notation.tex` (`eq:gradient-notation-BC-layer`, `assume-D-assignment`).
* `appendix/theorems/dervis/statements.tex` (`lem: entries-of-layer`,
  `lem: zero-derivatives-when-no-matching-cols`, `lem: partial-div-Zij`, `cor: zero-weights`,
  `lem: exact-partial-derivs`).
-/

public section

namespace Papers.arxiv_2503_12295

open MeasureTheory Matrix
open scoped ENNReal

/-! ### 1. Layer Weights, Column-Truncated BaseConv, and Coordinate Updates -/

/-- Zero parameter tuple `(0, 0, 0, 0)` for `BaseConvLayer N d`. -/
instance instZeroBaseConvLayer {N d : ℕ} : Zero (BaseConvLayer N d) := ⟨⟨0, 0, 0, 0⟩⟩

@[simp, grind =] theorem BaseConvLayer.zero_W {N d : ℕ} : (0 : BaseConvLayer N d).W = 0 := by rfl
@[simp, grind =] theorem BaseConvLayer.zero_B₁ {N d : ℕ} : (0 : BaseConvLayer N d).B₁ = 0 := by rfl
@[simp, grind =] theorem BaseConvLayer.zero_H {N d : ℕ} : (0 : BaseConvLayer N d).H = 0 := by rfl
@[simp, grind =] theorem BaseConvLayer.zero_B₂ {N d : ℕ} : (0 : BaseConvLayer N d).B₂ = 0 := by rfl

/-- Reduced `BaseConv` weight tuple `(W, K, B₂)` with zero first-branch bias `B₁ = 0`. -/
@[ext]
structure BaseConvReducedWeights (N d : ℕ) where
  /-- Linear projection matrix `W ∈ ℝ^{d × d}` on the gating branch. -/
  W : Matrix (Fin d) (Fin d) ℝ
  /-- Columnwise causal convolution kernel `K ∈ ℝ^{N × d}`. -/
  K : Matrix (Fin N) (Fin d) ℝ
  /-- Additive bias `B₂ ∈ ℝ^{N × d}` on the convolution branch. -/
  B₂ : Matrix (Fin N) (Fin d) ℝ

/-- Embeds `BaseConvReducedWeights N d` into `BaseConvLayer N d` by setting `B₁ = 0`. -/
def BaseConvReducedWeights.toLayer {N d : ℕ} (θ : BaseConvReducedWeights N d) : BaseConvLayer N d :=
  { W := θ.W, B₁ := 0, H := θ.K, B₂ := θ.B₂ }

theorem BaseConvReducedWeights.toLayer_def {N d : ℕ} (θ : BaseConvReducedWeights N d) :
    θ.toLayer = { W := θ.W, B₁ := 0, H := θ.K, B₂ := θ.B₂ } := by rfl

@[simp, grind =] theorem BaseConvReducedWeights.toLayer_W {N d : ℕ}
    (θ : BaseConvReducedWeights N d) : θ.toLayer.W = θ.W := by rfl
@[simp, grind =] theorem BaseConvReducedWeights.toLayer_B₁ {N d : ℕ}
    (θ : BaseConvReducedWeights N d) : θ.toLayer.B₁ = 0 := by rfl
@[simp, grind =] theorem BaseConvReducedWeights.toLayer_H {N d : ℕ}
    (θ : BaseConvReducedWeights N d) : θ.toLayer.H = θ.K := by rfl
@[simp, grind =] theorem BaseConvReducedWeights.toLayer_B₂ {N d : ℕ}
    (θ : BaseConvReducedWeights N d) : θ.toLayer.B₂ = θ.B₂ := by rfl

/-- Shifted column index `j + c` in `Fin d` for `j : Fin dOut` when `c + dOut ≤ d`. -/
abbrev colShift {d : ℕ} (c : ℕ) {dOut : ℕ} (hc : c + dOut ≤ d) (j : Fin dOut) : Fin d :=
  ⟨j.1 + c, Nat.lt_of_lt_of_le (by omega) hc⟩

/-- Gating branch entry `(u W + B₁)_{i, j'} = (∑_ℓ u_{i, ℓ} W_{ℓ, j'}) + B₁_{i, j'}`. -/
def gateBranch {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j' : Fin d) : ℝ := (∑ ℓ : Fin d, u i ℓ * θ.W ℓ j') + θ.B₁ i j'

theorem gateBranch_def {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j' : Fin d) :
    gateBranch θ u i j' = (∑ ℓ : Fin d, u i ℓ * θ.W ℓ j') + θ.B₁ i j' := by rfl

/-- Convolution branch entry `(K * u + B₂)_{i, j'} = acyclicConv K u i j' + B₂_{i, j'}`. -/
def convBranch {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j' : Fin d) : ℝ := acyclicConv θ.H u i j' + θ.B₂ i j'

theorem convBranch_def {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j' : Fin d) : convBranch θ u i j' = acyclicConv θ.H u i j' + θ.B₂ i j' := by rfl

/-- Explicit causal summation formula for `convBranch`. -/
theorem convBranch_eq_sum {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j' : Fin d) :
    convBranch θ u i j' =
      (∑ k : Fin (i.1 + 1),
        θ.H ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ j' *
          u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ j') + θ.B₂ i j' := by
  rw [convBranch_def, acyclicConv_apply, acyclicVecConv_apply]

/-- Column-truncated `BaseConv` output `Z = BaseConv(θ, u)[:, c : c + dOut]`. -/
def bcTruncZ {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) : Matrix (Fin N) (Fin dOut) ℝ :=
  sliceMat 0 c N dOut (Nat.zero_add N).le hc (θ.eval u)

theorem bcTruncZ_def {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) :
    bcTruncZ θ u c dOut hc = sliceMat 0 c N dOut (Nat.zero_add N).le hc (θ.eval u) := by rfl

@[simp, grind =] theorem bcTruncZ_apply {N d : ℕ} (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    bcTruncZ θ u c dOut hc i j = θ.eval u i (colShift c hc j) := by
  rw [bcTruncZ_def, sliceMat_apply]; congr 1
  · ext; simp
  · ext; exact Nat.add_comm c j.1

/-- Product decomposition `Z_{i, j} = gateBranch(i, j + c) * convBranch(i, j + c)`. -/
theorem bcTruncZ_eq_gateBranch_mul_convBranch {N d : ℕ} (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    bcTruncZ θ u c dOut hc i j =
      gateBranch θ u i (colShift c hc j) * convBranch θ u i (colShift c hc j) := by
  rw [bcTruncZ_apply, BaseConvLayer.eval_apply, Matrix.mul_apply, gateBranch_def, convBranch_def]

/-- Entrywise expansion of the column-truncated `BaseConv` layer output `Z_{i, j}`. -/
theorem bcTruncZ_apply_eq {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    bcTruncZ θ u c dOut hc i j =
      ((∑ ℓ : Fin d, u i ℓ * θ.W ℓ (colShift c hc j)) + θ.B₁ i (colShift c hc j)) *
        ((∑ k : Fin (i.1 + 1),
          θ.H ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ (colShift c hc j) *
            u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ (colShift c hc j)) +
          θ.B₂ i (colShift c hc j)) := by
  rw [bcTruncZ_eq_gateBranch_mul_convBranch, gateBranch_def, convBranch_eq_sum]

/-- Updates entry `(ℓ, j')` of `θ.W` to `t`, leaving all other parameters unchanged. -/
def updateW {N d : ℕ} (θ : BaseConvLayer N d) (ℓ j' : Fin d) (t : ℝ) : BaseConvLayer N d :=
  { θ with W := Matrix.of fun r s ↦ if r = ℓ ∧ s = j' then t else θ.W r s }

theorem updateW_def {N d : ℕ} (θ : BaseConvLayer N d) (ℓ j' : Fin d) (t : ℝ) :
    updateW θ ℓ j' t =
      { θ with W := Matrix.of fun r s ↦ if r = ℓ ∧ s = j' then t else θ.W r s } := by rfl

@[simp, grind =] theorem updateW_W_apply {N d : ℕ} (θ : BaseConvLayer N d) (ℓ j' r s : Fin d)
    (t : ℝ) : (updateW θ ℓ j' t).W r s = if r = ℓ ∧ s = j' then t else θ.W r s := by rfl
@[simp, grind =] theorem updateW_B₁ {N d : ℕ} (θ : BaseConvLayer N d) (ℓ j' : Fin d) (t : ℝ) :
    (updateW θ ℓ j' t).B₁ = θ.B₁ := by rfl
@[simp, grind =] theorem updateW_H {N d : ℕ} (θ : BaseConvLayer N d) (ℓ j' : Fin d) (t : ℝ) :
    (updateW θ ℓ j' t).H = θ.H := by rfl
@[simp, grind =] theorem updateW_B₂ {N d : ℕ} (θ : BaseConvLayer N d) (ℓ j' : Fin d) (t : ℝ) :
    (updateW θ ℓ j' t).B₂ = θ.B₂ := by rfl

@[simp, grind =] theorem updateW_self {N d : ℕ} (θ : BaseConvLayer N d) (ℓ j' : Fin d) :
    updateW θ ℓ j' (θ.W ℓ j') = θ := by
  ext r s <;> simp only [updateW_W_apply, updateW_B₁, updateW_H, updateW_B₂]
  split_ifs with h <;> [rw [h.1, h.2]; rfl]

/-- Updates entry `(k, j')` of the convolution kernel `θ.H` (`K`) to `t`. -/
def updateK {N d : ℕ} (θ : BaseConvLayer N d) (k : Fin N) (j' : Fin d) (t : ℝ) :
    BaseConvLayer N d :=
  { θ with H := Matrix.of fun r s ↦ if r = k ∧ s = j' then t else θ.H r s }

theorem updateK_def {N d : ℕ} (θ : BaseConvLayer N d) (k : Fin N) (j' : Fin d) (t : ℝ) :
    updateK θ k j' t =
      { θ with H := Matrix.of fun r s ↦ if r = k ∧ s = j' then t else θ.H r s } := by rfl

@[simp, grind =] theorem updateK_W {N d : ℕ} (θ : BaseConvLayer N d) (k : Fin N) (j' : Fin d)
    (t : ℝ) : (updateK θ k j' t).W = θ.W := by rfl
@[simp, grind =] theorem updateK_B₁ {N d : ℕ} (θ : BaseConvLayer N d) (k : Fin N) (j' : Fin d)
    (t : ℝ) : (updateK θ k j' t).B₁ = θ.B₁ := by rfl
@[simp, grind =] theorem updateK_H_apply {N d : ℕ} (θ : BaseConvLayer N d) (k r : Fin N)
    (j' s : Fin d) (t : ℝ) :
    (updateK θ k j' t).H r s = if r = k ∧ s = j' then t else θ.H r s := by rfl
@[simp, grind =] theorem updateK_B₂ {N d : ℕ} (θ : BaseConvLayer N d) (k : Fin N) (j' : Fin d)
    (t : ℝ) : (updateK θ k j' t).B₂ = θ.B₂ := by rfl

@[simp, grind =] theorem updateK_self {N d : ℕ} (θ : BaseConvLayer N d) (k : Fin N) (j' : Fin d) :
    updateK θ k j' (θ.H k j') = θ := by
  ext r s <;> simp only [updateK_W, updateK_B₁, updateK_H_apply, updateK_B₂]
  split_ifs with h <;> [rw [h.1, h.2]; rfl]

/-- Updates entry `(i', j')` of `θ.B₁` to `t`, leaving all other parameters unchanged. -/
def updateB₁ {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d) (t : ℝ) :
    BaseConvLayer N d :=
  { θ with B₁ := Matrix.of fun r s ↦ if r = i' ∧ s = j' then t else θ.B₁ r s }

theorem updateB₁_def {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d) (t : ℝ) :
    updateB₁ θ i' j' t =
      { θ with B₁ := Matrix.of fun r s ↦ if r = i' ∧ s = j' then t else θ.B₁ r s } := by rfl

@[simp, grind =] theorem updateB₁_W {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d)
    (t : ℝ) : (updateB₁ θ i' j' t).W = θ.W := by rfl
@[simp, grind =] theorem updateB₁_B₁_apply {N d : ℕ} (θ : BaseConvLayer N d) (i' r : Fin N)
    (j' s : Fin d) (t : ℝ) :
    (updateB₁ θ i' j' t).B₁ r s = if r = i' ∧ s = j' then t else θ.B₁ r s := by rfl
@[simp, grind =] theorem updateB₁_H {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d)
    (t : ℝ) : (updateB₁ θ i' j' t).H = θ.H := by rfl
@[simp, grind =] theorem updateB₁_B₂ {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d)
    (t : ℝ) : (updateB₁ θ i' j' t).B₂ = θ.B₂ := by rfl

@[simp, grind =] theorem updateB₁_self {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d) :
    updateB₁ θ i' j' (θ.B₁ i' j') = θ := by
  ext r s <;> simp only [updateB₁_W, updateB₁_B₁_apply, updateB₁_H, updateB₁_B₂]
  split_ifs with h <;> [rw [h.1, h.2]; rfl]

/-- Updates entry `(i', j')` of `θ.B₂` to `t`, leaving all other parameters unchanged. -/
def updateB₂ {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d) (t : ℝ) :
    BaseConvLayer N d :=
  { θ with B₂ := Matrix.of fun r s ↦ if r = i' ∧ s = j' then t else θ.B₂ r s }

theorem updateB₂_def {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d) (t : ℝ) :
    updateB₂ θ i' j' t =
      { θ with B₂ := Matrix.of fun r s ↦ if r = i' ∧ s = j' then t else θ.B₂ r s } := by rfl

@[simp, grind =] theorem updateB₂_W {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d)
    (t : ℝ) : (updateB₂ θ i' j' t).W = θ.W := by rfl
@[simp, grind =] theorem updateB₂_B₁ {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d)
    (t : ℝ) : (updateB₂ θ i' j' t).B₁ = θ.B₁ := by rfl
@[simp, grind =] theorem updateB₂_H {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d)
    (t : ℝ) : (updateB₂ θ i' j' t).H = θ.H := by rfl
@[simp, grind =] theorem updateB₂_B₂_apply {N d : ℕ} (θ : BaseConvLayer N d) (i' r : Fin N)
    (j' s : Fin d) (t : ℝ) :
    (updateB₂ θ i' j' t).B₂ r s = if r = i' ∧ s = j' then t else θ.B₂ r s := by rfl

@[simp, grind =] theorem updateB₂_self {N d : ℕ} (θ : BaseConvLayer N d) (i' : Fin N) (j' : Fin d) :
    updateB₂ θ i' j' (θ.B₂ i' j') = θ := by
  ext r s <;> simp only [updateB₂_W, updateB₂_B₁, updateB₂_H, updateB₂_B₂_apply]
  split_ifs with h <;> [rw [h.1, h.2]; rfl]

/-- Coordinate index into one of the four parameter blocks `(W, K, B₁, B₂)` of `BaseConvLayer`. -/
inductive LayerCoord (N d : ℕ) where
  /-- Coordinate `(ℓ, j')` in the gating projection `W`. -/
  | weight (ℓ j' : Fin d)
  /-- Coordinate `(k, j')` in the convolution kernel `H` (`K`). -/
  | kernel (k : Fin N) (j' : Fin d)
  /-- Coordinate `(i', j')` in the gating bias `B₁`. -/
  | bias₁ (i' : Fin N) (j' : Fin d)
  /-- Coordinate `(i', j')` in the convolution bias `B₂`. -/
  | bias₂ (i' : Fin N) (j' : Fin d)

/-- Reads the scalar parameter value of `θ` at coordinate `x`. -/
def LayerCoord.get {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d) : ℝ :=
  match x with
  | .weight ℓ j' => θ.W ℓ j'
  | .kernel k j' => θ.H k j'
  | .bias₁ i' j' => θ.B₁ i' j'
  | .bias₂ i' j' => θ.B₂ i' j'

@[simp, grind =] theorem LayerCoord.get_weight {N d : ℕ} (ℓ j' : Fin d)
    (θ : BaseConvLayer N d) : (LayerCoord.weight ℓ j').get θ = θ.W ℓ j' := by rfl
@[simp, grind =] theorem LayerCoord.get_kernel {N d : ℕ} (k : Fin N) (j' : Fin d)
    (θ : BaseConvLayer N d) : (LayerCoord.kernel k j').get θ = θ.H k j' := by rfl
@[simp, grind =] theorem LayerCoord.get_bias₁ {N d : ℕ} (i' : Fin N) (j' : Fin d)
    (θ : BaseConvLayer N d) : (LayerCoord.bias₁ i' j').get θ = θ.B₁ i' j' := by rfl
@[simp, grind =] theorem LayerCoord.get_bias₂ {N d : ℕ} (i' : Fin N) (j' : Fin d)
    (θ : BaseConvLayer N d) : (LayerCoord.bias₂ i' j').get θ = θ.B₂ i' j' := by rfl

/-- Updates coordinate `x` of `θ` to `t`. -/
def LayerCoord.update {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d) (t : ℝ) :
    BaseConvLayer N d :=
  match x with
  | .weight ℓ j' => updateW θ ℓ j' t
  | .kernel k j' => updateK θ k j' t
  | .bias₁ i' j' => updateB₁ θ i' j' t
  | .bias₂ i' j' => updateB₂ θ i' j' t

@[simp, grind =] theorem LayerCoord.update_weight {N d : ℕ} (ℓ j' : Fin d) (θ : BaseConvLayer N d)
    (t : ℝ) : (LayerCoord.weight ℓ j').update θ t = updateW θ ℓ j' t := by rfl
@[simp, grind =] theorem LayerCoord.update_kernel {N d : ℕ} (k : Fin N) (j' : Fin d)
    (θ : BaseConvLayer N d) (t : ℝ) :
    (LayerCoord.kernel k j').update θ t = updateK θ k j' t := by rfl
@[simp, grind =] theorem LayerCoord.update_bias₁ {N d : ℕ} (i' : Fin N) (j' : Fin d)
    (θ : BaseConvLayer N d) (t : ℝ) :
    (LayerCoord.bias₁ i' j').update θ t = updateB₁ θ i' j' t := by rfl
@[simp, grind =] theorem LayerCoord.update_bias₂ {N d : ℕ} (i' : Fin N) (j' : Fin d)
    (θ : BaseConvLayer N d) (t : ℝ) :
    (LayerCoord.bias₂ i' j').update θ t = updateB₂ θ i' j' t := by rfl

@[simp, grind =] theorem LayerCoord.update_self {N d : ℕ} (x : LayerCoord N d)
    (θ : BaseConvLayer N d) : x.update θ (x.get θ) = θ := by cases x <;> simp

/-- Partial derivative `∂Z_{i, j} / ∂x` of `bcTruncZ` with respect to parameter coordinate `x`. -/
noncomputable def partialZ {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) : ℝ :=
  deriv (fun t ↦ bcTruncZ (x.update θ t) u c dOut hc i j) (x.get θ)

theorem partialZ_def {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) :
    partialZ x θ u c dOut hc i j =
      deriv (fun t ↦ bcTruncZ (x.update θ t) u c dOut hc i j) (x.get θ) := by rfl

/-! ### 2. Branch Partial Derivatives and Column-Mismatch Vanishing -/

private theorem gateBranch_updateW_eq {N d : ℕ} (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (ℓ j' s : Fin d) (t : ℝ) :
    gateBranch (updateW θ ℓ j' t) u i s =
      gateBranch θ u i s + (if s = j' then u i ℓ else 0) * (t - θ.W ℓ j') := by
  simp only [gateBranch_def, updateW_W_apply, updateW_B₁]
  have hterm (r : Fin d) : u i r * (if r = ℓ ∧ s = j' then t else θ.W r s) =
      u i r * θ.W r s +
        if r = ℓ then (if s = j' then u i ℓ * (t - θ.W ℓ j') else 0) else 0 := by
    by_cases hr : r = ℓ <;> by_cases hs : s = j' <;> simp [hr, hs]; ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring

private theorem gateBranch_updateB₁_eq {N d : ℕ} (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (i i' : Fin N) (j' s : Fin d) (t : ℝ) :
    gateBranch (updateB₁ θ i' j' t) u i s =
      gateBranch θ u i s + (if i = i' ∧ s = j' then 1 else 0) * (t - θ.B₁ i' j') := by
  simp only [gateBranch_def, updateB₁_W, updateB₁_B₁_apply]
  split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> ring

private theorem convBranch_updateB₂_eq {N d : ℕ} (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (i i' : Fin N) (j' s : Fin d) (t : ℝ) :
    convBranch (updateB₂ θ i' j' t) u i s =
      convBranch θ u i s + (if i = i' ∧ s = j' then 1 else 0) * (t - θ.B₂ i' j') := by
  simp only [convBranch_def, updateB₂_H, updateB₂_B₂_apply]
  split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> ring

private theorem convBranch_updateK_eq {N d : ℕ} (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (i k : Fin N) (j' s : Fin d) (t : ℝ) :
    convBranch (updateK θ k j' t) u i s =
      convBranch θ u i s +
        (if s = j' ∧ k.1 ≤ i.1 then
          u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ s else 0) *
        (t - θ.H k j') := by
  rw [convBranch_eq_sum, convBranch_eq_sum]; simp only [updateK_H_apply, updateK_B₂]
  let kf (r : Fin (i.1 + 1)) : Fin N :=
    ⟨r.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp r.isLt) i.isLt⟩
  let ik (r : Fin (i.1 + 1)) : Fin N := ⟨i.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  have hterm (r : Fin (i.1 + 1)) : (if kf r = k ∧ s = j' then t else θ.H (kf r) s) * u (ik r) s =
      θ.H (kf r) s * u (ik r) s + if kf r = k ∧ s = j' then u (ik r) s * (t - θ.H k j') else 0 := by
    split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib]
  by_cases hc : s = j' ∧ k.1 ≤ i.1
  · rcases hc with ⟨rfl, hk⟩
    let kFin : Fin (i.1 + 1) := ⟨k.1, Nat.lt_succ_of_le hk⟩
    have hsum : (∑ r : Fin (i.1 + 1),
        if kf r = k ∧ s = s then u (ik r) s * (t - θ.H k s) else 0) =
        u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ s * (t - θ.H k s) := by
      rw [Finset.sum_eq_single kFin]
      · have hk1 : kf kFin = k := Fin.ext rfl
        simp [hk1, ik, kFin]
      · intro r _ hr
        have hne : kf r ≠ k := fun h ↦ hr (Fin.ext (by simpa [kf, kFin] using congrArg Fin.val h))
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsum, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hk⟩)]; ring
  · have hsum : (∑ r : Fin (i.1 + 1),
        if kf r = k ∧ s = j' then u (ik r) s * (t - θ.H k j') else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hrk, hs⟩ ↦
        False.elim (hc ⟨hs, by rw [← hrk]; exact Nat.lt_succ_iff.mp r.isLt⟩)
    rw [hsum, ite_eq_right_iff.mpr fun h ↦ False.elim (hc h)]; ring

private theorem hasDerivAt_affine_centered (b a t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ b + a * (t - t₀)) a t₀ := by
  simpa using ((hasDerivAt_id t₀).sub_const t₀ |>.const_mul a).const_add b

private theorem deriv_affine_centered (b a t₀ : ℝ) :
    deriv (fun t : ℝ ↦ b + a * (t - t₀)) t₀ = a :=
  (hasDerivAt_affine_centered b a t₀).deriv

/-- Exact partial derivative of `(u W + B₁)_{i, j'}` with respect to `W_{ℓ, j'}`. -/
theorem deriv_gateBranch_W {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (ℓ j' : Fin d) :
    deriv (fun t ↦ gateBranch (updateW θ ℓ j' t) u i j') (θ.W ℓ j') = u i ℓ := by
  have hfn : (fun t ↦ gateBranch (updateW θ ℓ j' t) u i j') =
      fun t ↦ gateBranch θ u i j' + u i ℓ * (t - θ.W ℓ j') := by
    funext t; rw [gateBranch_updateW_eq]; simp
  rw [hfn]; exact deriv_affine_centered _ _ _

/-- Exact partial derivative of `(u W + B₁)_{i, j'}` with respect to `B₁_{i, j'}`. -/
theorem deriv_gateBranch_B₁ {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j' : Fin d) :
    deriv (fun t ↦ gateBranch (updateB₁ θ i j' t) u i j') (θ.B₁ i j') = 1 := by
  have hfn : (fun t ↦ gateBranch (updateB₁ θ i j' t) u i j') =
      fun t ↦ gateBranch θ u i j' + 1 * (t - θ.B₁ i j') := by
    funext t; rw [gateBranch_updateB₁_eq]; simp
  rw [hfn]; exact deriv_affine_centered _ _ _

/-- Exact partial derivative of `(K * u + B₂)_{i, j'}` with respect to `B₂_{i, j'}`. -/
theorem deriv_convBranch_B₂ {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j' : Fin d) :
    deriv (fun t ↦ convBranch (updateB₂ θ i j' t) u i j') (θ.B₂ i j') = 1 := by
  have hfn : (fun t ↦ convBranch (updateB₂ θ i j' t) u i j') =
      fun t ↦ convBranch θ u i j' + 1 * (t - θ.B₂ i j') := by
    funext t; rw [convBranch_updateB₂_eq]; simp
  rw [hfn]; exact deriv_affine_centered _ _ _

/-- Exact partial derivative of `(K * u + B₂)_{i, j'}` with respect to `K_{k, j'}` for `k ≤ i`. -/
theorem deriv_convBranch_K_of_le {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i k : Fin N) (j' : Fin d) (hk : k.1 ≤ i.1) :
    deriv (fun t ↦ convBranch (updateK θ k j' t) u i j') (θ.H k j') =
      u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ j' := by
  have hfn : (fun t ↦ convBranch (updateK θ k j' t) u i j') =
      fun t ↦ convBranch θ u i j' +
        u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ j' * (t - θ.H k j') := by
    funext t; rw [convBranch_updateK_eq]; simp [hk]
  rw [hfn]; exact deriv_affine_centered _ _ _

/-- Exact partial derivative of `(K * u + B₂)_{i, j'}` with respect to `K_{k, j'}` for `k > i`. -/
theorem deriv_convBranch_K_of_gt {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (i k : Fin N) (j' : Fin d) (hk : i.1 < k.1) :
    deriv (fun t ↦ convBranch (updateK θ k j' t) u i j') (θ.H k j') = 0 := by
  have hfn : (fun t ↦ convBranch (updateK θ k j' t) u i j') =
      fun t ↦ convBranch θ u i j' + 0 * (t - θ.H k j') := by
    funext t; rw [convBranch_updateK_eq]; simp [Nat.not_le.mpr hk]
  rw [hfn]; exact deriv_affine_centered _ _ _

private def partialZFormula {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) : ℝ :=
  let jc := colShift c hc j
  match x with
  | .weight ℓ j' => if jc = j' then convBranch θ u i jc * u i ℓ else 0
  | .kernel k j' =>
      if jc = j' ∧ k.1 ≤ i.1 then
        gateBranch θ u i jc * u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ jc
      else 0
  | .bias₁ i' j' => if i = i' ∧ jc = j' then convBranch θ u i jc else 0
  | .bias₂ i' j' => if i = i' ∧ jc = j' then gateBranch θ u i jc else 0

private theorem bcTruncZ_update_eq_formula {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) (t : ℝ) :
    bcTruncZ (x.update θ t) u c dOut hc i j =
      bcTruncZ θ u c dOut hc i j + partialZFormula x θ u c dOut hc i j * (t - x.get θ) := by
  rw [bcTruncZ_eq_gateBranch_mul_convBranch, bcTruncZ_eq_gateBranch_mul_convBranch]
  cases x with
  | weight ℓ j' =>
      simp only [LayerCoord.update_weight, LayerCoord.get_weight, partialZFormula,
        gateBranch_updateW_eq, convBranch_def, updateW_H, updateW_B₂]; split_ifs <;> ring
  | kernel k j' =>
      simp only [LayerCoord.update_kernel, LayerCoord.get_kernel, partialZFormula,
        convBranch_updateK_eq, gateBranch_def, updateK_W, updateK_B₁]; split_ifs <;> ring
  | bias₁ i' j' =>
      simp only [LayerCoord.update_bias₁, LayerCoord.get_bias₁, partialZFormula,
        gateBranch_updateB₁_eq, convBranch_def, updateB₁_H, updateB₁_B₂]; split_ifs <;> ring
  | bias₂ i' j' =>
      simp only [LayerCoord.update_bias₂, LayerCoord.get_bias₂, partialZFormula,
        convBranch_updateB₂_eq, gateBranch_def, updateB₂_W, updateB₂_B₁]; split_ifs <;> ring

private theorem partialZ_eq_formula {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) :
    partialZ x θ u c dOut hc i j = partialZFormula x θ u c dOut hc i j := by
  rw [partialZ_def]; simp_rw [bcTruncZ_update_eq_formula]; exact deriv_affine_centered _ _ _

/-- Centered affine expansion of `bcTruncZ (x.update θ t)` for any parameter coordinate `x`. -/
theorem bcTruncZ_update_eq_affine {N d : ℕ} (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) (t : ℝ) :
    bcTruncZ (x.update θ t) u c dOut hc i j =
      bcTruncZ θ u c dOut hc i j + partialZ x θ u c dOut hc i j * (t - x.get θ) := by
  rw [bcTruncZ_update_eq_formula, partialZ_eq_formula]

/-- Partial derivative `∂Z_{i, j} / ∂W_{ℓ, j'}` vanishes whenever `j' ≠ j + c`. -/
theorem deriv_bcTruncZ_W_of_ne {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) (ℓ j' : Fin d)
    (hne : j' ≠ colShift c hc j) :
    deriv (fun t ↦ bcTruncZ (updateW θ ℓ j' t) u c dOut hc i j) (θ.W ℓ j') = 0 := by
  simpa [partialZ_def, partialZFormula, hne.symm] using
    partialZ_eq_formula (.weight ℓ j') θ u c dOut hc i j

/-- Partial derivative `∂Z_{i, j} / ∂K_{k, j'}` vanishes whenever `j' ≠ j + c`. -/
theorem deriv_bcTruncZ_K_of_ne {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i k : Fin N) (j : Fin dOut) (j' : Fin d)
    (hne : j' ≠ colShift c hc j) :
    deriv (fun t ↦ bcTruncZ (updateK θ k j' t) u c dOut hc i j) (θ.H k j') = 0 := by
  rw [show deriv (fun t ↦ bcTruncZ (updateK θ k j' t) u c dOut hc i j) (θ.H k j') =
      partialZ (.kernel k j') θ u c dOut hc i j from rfl, partialZ_eq_formula]
  simp [partialZFormula, hne.symm]

/-- Partial derivative `∂Z_{i, j} / ∂B₁_{i', j'}` vanishes whenever `(i, j + c) ≠ (i', j')`. -/
theorem deriv_bcTruncZ_B₁_of_ne {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i i' : Fin N) (j : Fin dOut) (j' : Fin d)
    (hne : (i, colShift c hc j) ≠ (i', j')) :
    deriv (fun t ↦ bcTruncZ (updateB₁ θ i' j' t) u c dOut hc i j) (θ.B₁ i' j') = 0 := by
  have hf : ¬ (i = i' ∧ colShift c hc j = j') := fun h ↦ hne (Prod.ext h.1 h.2)
  rw [show deriv (fun t ↦ bcTruncZ (updateB₁ θ i' j' t) u c dOut hc i j) (θ.B₁ i' j') =
      partialZ (.bias₁ i' j') θ u c dOut hc i j from rfl, partialZ_eq_formula]
  simp [partialZFormula, hf]

/-- Partial derivative `∂Z_{i, j} / ∂B₂_{i', j'}` vanishes whenever `(i, j + c) ≠ (i', j')`. -/
theorem deriv_bcTruncZ_B₂_of_ne {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i i' : Fin N) (j : Fin dOut) (j' : Fin d)
    (hne : (i, colShift c hc j) ≠ (i', j')) :
    deriv (fun t ↦ bcTruncZ (updateB₂ θ i' j' t) u c dOut hc i j) (θ.B₂ i' j') = 0 := by
  have hf : ¬ (i = i' ∧ colShift c hc j = j') := fun h ↦ hne (Prod.ext h.1 h.2)
  rw [show deriv (fun t ↦ bcTruncZ (updateB₂ θ i' j' t) u c dOut hc i j) (θ.B₂ i' j') =
      partialZ (.bias₂ i' j') θ u c dOut hc i j from rfl, partialZ_eq_formula]
  simp [partialZFormula, hf]

/-- Product-rule factorization of `∂Z_{i, j} / ∂W_{ℓ, j + c}`. -/
theorem deriv_bcTruncZ_W_eq {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) (ℓ : Fin d) :
    deriv (fun t ↦ bcTruncZ (updateW θ ℓ (colShift c hc j) t) u c dOut hc i j)
        (θ.W ℓ (colShift c hc j)) =
      convBranch θ u i (colShift c hc j) *
        deriv (fun t ↦ gateBranch (updateW θ ℓ (colShift c hc j) t) u i (colShift c hc j))
          (θ.W ℓ (colShift c hc j)) := by
  rw [deriv_gateBranch_W]
  simpa [partialZ_def, partialZFormula] using
    partialZ_eq_formula (.weight ℓ (colShift c hc j)) θ u c dOut hc i j

/-- Product-rule factorization of `∂Z_{i, j} / ∂B₁_{i, j + c}`. -/
theorem deriv_bcTruncZ_B₁_eq {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    deriv (fun t ↦ bcTruncZ (updateB₁ θ i (colShift c hc j) t) u c dOut hc i j)
        (θ.B₁ i (colShift c hc j)) =
      convBranch θ u i (colShift c hc j) *
        deriv (fun t ↦ gateBranch (updateB₁ θ i (colShift c hc j) t) u i (colShift c hc j))
          (θ.B₁ i (colShift c hc j)) := by
  rw [deriv_gateBranch_B₁, mul_one]
  simpa [partialZ_def, partialZFormula] using
    partialZ_eq_formula (.bias₁ i (colShift c hc j)) θ u c dOut hc i j

/-- Product-rule factorization of `∂Z_{i, j} / ∂K_{k, j + c}`. -/
theorem deriv_bcTruncZ_K_eq {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i k : Fin N) (j : Fin dOut) :
    deriv (fun t ↦ bcTruncZ (updateK θ k (colShift c hc j) t) u c dOut hc i j)
        (θ.H k (colShift c hc j)) =
      gateBranch θ u i (colShift c hc j) *
        deriv (fun t ↦ convBranch (updateK θ k (colShift c hc j) t) u i (colShift c hc j))
          (θ.H k (colShift c hc j)) := by
  have hp := partialZ_eq_formula (.kernel k (colShift c hc j)) θ u c dOut hc i j
  by_cases hk : k.1 ≤ i.1
  · rw [deriv_convBranch_K_of_le _ _ _ _ _ hk]; simpa [partialZ_def, partialZFormula, hk] using hp
  · rw [deriv_convBranch_K_of_gt _ _ _ _ _ (Nat.lt_of_not_ge hk), mul_zero]
    simpa [partialZ_def, partialZFormula, hk] using hp

/-- Product-rule factorization of `∂Z_{i, j} / ∂B₂_{i, j + c}`. -/
theorem deriv_bcTruncZ_B₂_eq {N d : ℕ} (θ : BaseConvLayer N d) (u : Matrix (Fin N) (Fin d) ℝ)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    deriv (fun t ↦ bcTruncZ (updateB₂ θ i (colShift c hc j) t) u c dOut hc i j)
        (θ.B₂ i (colShift c hc j)) =
      gateBranch θ u i (colShift c hc j) *
        deriv (fun t ↦ convBranch (updateB₂ θ i (colShift c hc j) t) u i (colShift c hc j))
          (θ.B₂ i (colShift c hc j)) := by
  rw [deriv_convBranch_B₂, mul_one]
  simpa [partialZ_def, partialZFormula] using
    partialZ_eq_formula (.bias₂ i (colShift c hc j)) θ u c dOut hc i j

/-- Along any single-coordinate line through `θ = 0`, `bcTruncZ` vanishes identically. -/
theorem bcTruncZ_update_zero {N d : ℕ} (x : LayerCoord N d) (t : ℝ)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    bcTruncZ (x.update (0 : BaseConvLayer N d) t) u c dOut hc i j = 0 := by
  rw [bcTruncZ_eq_gateBranch_mul_convBranch]; cases x <;> simp [gateBranch_def, convBranch_def]

/-- At zero weights `θ = 0`, every partial derivative `∂Z_{i, j} / ∂x` vanishes identically. -/
theorem cor_zero_weights_deriv_Z {N d : ℕ} (x : LayerCoord N d)
    (u : Matrix (Fin N) (Fin d) ℝ) (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    partialZ x (0 : BaseConvLayer N d) u c dOut hc i j = 0 := by
  rw [partialZ_def]; simp_rw [bcTruncZ_update_zero]; exact deriv_const _ 0

/-! ### 3. Moment-Symmetric Input Distributions and Orthogonality Lemmas -/

private theorem memLp_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f g : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g p μ) : MemLp (fun x ↦ f x + g x) p μ :=
  hf.add hg

private theorem memLp_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simpa [Finset.sum_insert ha] using memLp_add_fun (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private theorem integrable_sub_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private theorem integrable_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simpa [Finset.sum_insert ha] using integrable_add_fun (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := integral_add hf hg

private theorem integral_sub_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x - g x) ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ := integral_sub hf hg

private theorem integral_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add_fun h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_sum_eq_zero_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ)
    (hz : ∀ i ∈ s, (∫ x, f i x ∂μ) = 0) : (∫ x, (∑ i ∈ s, f i x) ∂μ) = 0 := by
  rw [integral_sum_fun s hf]; exact Finset.sum_eq_zero hz

private theorem integral_sum_eq_single_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (i₀ : ι) {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hz : ∀ i, i ≠ i₀ → (∫ x, f i x ∂μ) = 0) :
    (∫ x, (∑ i : ι, f i x) ∂μ) = ∫ x, f i₀ x ∂μ := by
  rw [integral_sum_fun _ fun i _ ↦ hf i]
  exact Finset.sum_eq_single i₀ (fun i _ hne ↦ hz i hne) fun hm ↦
    False.elim (hm (Finset.mem_univ _))

/-- Training distribution predicate on `ℝ^{N × d}`: probability measure with integrable monomials,
vanishing odd-exponent monomial expectations, and strictly positive even-exponent expectations. -/
def IsMomentSymmetricPos {N d : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ)) : Prop :=
  IsProbabilityMeasure μU ∧
    (∀ m : Matrix (Fin N) (Fin d) ℕ,
      Integrable (fun u ↦ ∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) μU) ∧
    (∀ m : Matrix (Fin N) (Fin d) ℕ, (∃ i j, Odd (m i j)) →
      (∫ u, (∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) ∂μU) = 0) ∧
    (∀ m : Matrix (Fin N) (Fin d) ℕ, (∀ i j, Even (m i j)) →
      0 < ∫ u, (∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) ∂μU)

theorem isMomentSymmetricPos_def {N d : ℕ} (μU : Measure (Matrix (Fin N) (Fin d) ℝ)) :
    IsMomentSymmetricPos μU =
      (IsProbabilityMeasure μU ∧
        (∀ m : Matrix (Fin N) (Fin d) ℕ,
          Integrable (fun u ↦ ∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) μU) ∧
        (∀ m : Matrix (Fin N) (Fin d) ℕ, (∃ i j, Odd (m i j)) →
          (∫ u, (∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) ∂μU) = 0) ∧
        (∀ m : Matrix (Fin N) (Fin d) ℕ, (∀ i j, Even (m i j)) →
          0 < ∫ u, (∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) ∂μU)) := by rfl

@[simp, grind =] theorem isMomentSymmetricPos_iff {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} :
    IsMomentSymmetricPos μU ↔
      IsProbabilityMeasure μU ∧
        (∀ m : Matrix (Fin N) (Fin d) ℕ,
          Integrable (fun u ↦ ∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) μU) ∧
        (∀ m : Matrix (Fin N) (Fin d) ℕ, (∃ i j, Odd (m i j)) →
          (∫ u, (∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) ∂μU) = 0) ∧
        (∀ m : Matrix (Fin N) (Fin d) ℕ, (∀ i j, Even (m i j)) →
          0 < ∫ u, (∏ i : Fin N, ∏ j : Fin d, u i j ^ m i j) ∂μU) := by rfl

private def expGrid {N d : ℕ} : List (Fin N × Fin d) → Fin N → Fin d → ℕ
  | [] => fun _ _ ↦ 0
  | (r, c) :: tail => fun i j ↦ expGrid tail i j + if i = r ∧ j = c then 1 else 0

private theorem prod_pow_expGrid {N d : ℕ} (u : Matrix (Fin N) (Fin d) ℝ)
    (L : List (Fin N × Fin d)) :
    (∏ i : Fin N, ∏ j : Fin d, u i j ^ (Matrix.of (expGrid L)) i j) =
      (L.map fun p ↦ u p.1 p.2).prod := by
  change (∏ i : Fin N, ∏ j : Fin d, u i j ^ expGrid L i j) = (L.map fun p ↦ u p.1 p.2).prod
  induction L with
  | nil => simp [expGrid]
  | cons p tail ih =>
      rcases p with ⟨r, c⟩
      have hstep (i : Fin N) (j : Fin d) : u i j ^ expGrid ((r, c) :: tail) i j =
          u i j ^ expGrid tail i j * if i = r ∧ j = c then u r c else 1 := by
        simp only [expGrid]; split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [pow_succ]
        · rw [add_zero, mul_one]
      simp_rw [hstep, Finset.prod_mul_distrib]
      have hsingle : (∏ i : Fin N, ∏ j : Fin d, if i = r ∧ j = c then u r c else 1) = u r c := by
        have hrow (i : Fin N) : (∏ j : Fin d, if i = r ∧ j = c then u r c else 1) =
            if i = r then u r c else 1 := by by_cases hi : i = r <;> simp [hi]
        simp_rw [hrow]; simp
      rw [hsingle, ih, List.map_cons, List.prod_cons, mul_comm]

private theorem sum_expGrid {N d : ℕ} (L : List (Fin N × Fin d)) :
    (∑ i : Fin N, ∑ j : Fin d, expGrid L i j) = L.length := by
  induction L with
  | nil => simp [expGrid]
  | cons p tail ih =>
      rcases p with ⟨r, c⟩; simp only [expGrid, Finset.sum_add_distrib]
      have hsingle : (∑ i : Fin N, ∑ j : Fin d, if i = r ∧ j = c then 1 else 0) = 1 := by
        have hrow (i : Fin N) : (∑ j : Fin d, if i = r ∧ j = c then 1 else 0) =
            if i = r then 1 else 0 := by by_cases hi : i = r <;> simp [hi]
        simp_rw [hrow]; simp
      rw [ih, hsingle, List.length_cons]

private theorem integrable_listProd {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (L : List (Fin N × Fin d)) :
    Integrable (fun u ↦ (L.map fun p ↦ u p.1 p.2).prod) μU := by
  simp_rw [← prod_pow_expGrid]; exact hU.2.1 (Matrix.of (expGrid L))

private theorem integral_listProd_eq_zero_of_odd_len {N d : ℕ}
    {μU : Measure (Matrix (Fin N) (Fin d) ℝ)} (hU : IsMomentSymmetricPos μU)
    (L : List (Fin N × Fin d)) (hOdd : Odd L.length) :
    (∫ u, (L.map fun p ↦ u p.1 p.2).prod ∂μU) = 0 := by
  simp_rw [← prod_pow_expGrid]; apply hU.2.2.1 (Matrix.of (expGrid L))
  by_contra hno; push Not at hno
  have heven : Even (∑ i : Fin N, ∑ j : Fin d, expGrid L i j) :=
    Finset.even_sum _ fun i _ ↦ Finset.even_sum _ fun j _ ↦ hno i j
  rw [sum_expGrid] at heven; exact (Nat.not_even_iff_odd.mpr hOdd) heven

namespace IsMomentSymmetricPos

/-- `IsMomentSymmetricPos μU` implies `μU` is a probability measure. -/
theorem isProbabilityMeasure {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) : IsProbabilityMeasure μU := hU.1

/-- Every single matrix entry `u ↦ u i j` is integrable under `μU`. -/
theorem integrable_entry {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (j : Fin d) : Integrable (fun u ↦ u i j) μU := by
  simpa using integrable_listProd hU [(i, j)]

/-- Every product of two matrix entries `u ↦ u i₁ j₁ * u i₂ j₂` is integrable under `μU`. -/
theorem integrable_mul₂ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i₁ i₂ : Fin N) (j₁ j₂ : Fin d) :
    Integrable (fun u ↦ u i₁ j₁ * u i₂ j₂) μU := by
  simpa using integrable_listProd hU [(i₁, j₁), (i₂, j₂)]

/-- Every squared entry `u ↦ (u i j) ^ 2` is integrable under `μU`. -/
theorem integrable_sq {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (j : Fin d) :
    Integrable (fun u ↦ (u i j) ^ 2) μU := by simpa [sq] using hU.integrable_mul₂ i i j j

/-- Every product of three matrix entries is integrable under `μU`. -/
theorem integrable_mul₃ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i₁ i₂ i₃ : Fin N) (j₁ j₂ j₃ : Fin d) :
    Integrable (fun u ↦ u i₁ j₁ * u i₂ j₂ * u i₃ j₃) μU := by
  simpa [mul_assoc] using integrable_listProd hU [(i₁, j₁), (i₂, j₂), (i₃, j₃)]

/-- Every product of four matrix entries is integrable under `μU`. -/
theorem integrable_mul₄ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i₁ i₂ i₃ i₄ : Fin N) (j₁ j₂ j₃ j₄ : Fin d) :
    Integrable (fun u ↦ u i₁ j₁ * u i₂ j₂ * u i₃ j₃ * u i₄ j₄) μU := by
  simpa [mul_assoc] using integrable_listProd hU [(i₁, j₁), (i₂, j₂), (i₃, j₃), (i₄, j₄)]

/-- Every product of two squared entries `u ↦ (u i₁ j₁)^2 * (u i₂ j₂)^2` is integrable. -/
theorem integrable_sq_mul_sq {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i₁ i₂ : Fin N) (j₁ j₂ : Fin d) :
    Integrable (fun u ↦ (u i₁ j₁) ^ 2 * (u i₂ j₂) ^ 2) μU :=
  (hU.integrable_mul₄ i₁ i₁ i₂ i₂ j₁ j₁ j₂ j₂).congr (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Every fourth power `u ↦ (u i j)^4` is integrable under `μU`. -/
theorem integrable_pow_four {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (j : Fin d) :
    Integrable (fun u ↦ (u i j) ^ 4) μU :=
  (hU.integrable_sq_mul_sq i i j j).congr (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- First moments vanish: `∫ u, u i j ∂μU = 0`. -/
theorem integral_entry_eq_zero {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (j : Fin d) : (∫ u, u i j ∂μU) = 0 := by
  simpa using integral_listProd_eq_zero_of_odd_len hU [(i, j)] ⟨0, rfl⟩

/-- Third-degree products of entries have zero expectation. -/
theorem integral_mul₃_eq_zero {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i₁ i₂ i₃ : Fin N) (j₁ j₂ j₃ : Fin d) :
    (∫ u, u i₁ j₁ * u i₂ j₂ * u i₃ j₃ ∂μU) = 0 := by
  simpa [mul_assoc] using
    integral_listProd_eq_zero_of_odd_len hU [(i₁, j₁), (i₂, j₂), (i₃, j₃)] ⟨1, rfl⟩

/-- Every squared entry has strictly positive second moment: `0 < ∫ u, (u i ℓ)^2 ∂μU`. -/
theorem integral_sq_pos {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (ℓ : Fin d) : 0 < ∫ u, (u i ℓ) ^ 2 ∂μU := by
  have heq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ (u i ℓ) ^ 2) =
      fun u ↦ ∏ r : Fin N, ∏ c : Fin d, u r c ^ (Matrix.of (expGrid [(i, ℓ), (i, ℓ)])) r c := by
    funext u; rw [prod_pow_expGrid]; simp [sq]
  rw [heq]; apply hU.2.2.2; intro r c; change Even (expGrid [(i, ℓ), (i, ℓ)] r c)
  simp only [expGrid, zero_add]; split_ifs <;> decide

/-- Product of any two squared entries has strictly positive expectation. -/
theorem integral_sq_mul_sq_pos {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i₁ i₂ : Fin N) (j₁ j₂ : Fin d) :
    0 < ∫ u, (u i₁ j₁) ^ 2 * (u i₂ j₂) ^ 2 ∂μU := by
  let L : List (Fin N × Fin d) := [(i₁, j₁), (i₁, j₁), (i₂, j₂), (i₂, j₂)]
  have heq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ (u i₁ j₁) ^ 2 * (u i₂ j₂) ^ 2) =
      fun u ↦ ∏ r : Fin N, ∏ c : Fin d, u r c ^ (Matrix.of (expGrid L)) r c := by
    funext u; rw [prod_pow_expGrid]
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  rw [heq]; apply hU.2.2.2; intro r c; change Even (expGrid L r c)
  simp only [L, expGrid, zero_add]; split_ifs <;> decide

/-- Fourth moment of any entry is strictly positive: `0 < ∫ u, (u i j)^4 ∂μU`. -/
theorem integral_pow_four_pos {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (j : Fin d) : 0 < ∫ u, (u i j) ^ 4 ∂μU := by
  have heq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ (u i j) ^ 4) =
      fun u ↦ (u i j) ^ 2 * (u i j) ^ 2 := by funext u; ring
  rw [heq]; exact hU.integral_sq_mul_sq_pos i i j j

/-- Two-factor entrywise orthogonality under `IsMomentSymmetricPos`. -/
theorem integral_mul₂_eq {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i₁ i₂ : Fin N) (j₁ j₂ : Fin d) :
    (∫ u, u i₁ j₁ * u i₂ j₂ ∂μU) =
      if i₁ = i₂ ∧ j₁ = j₂ then ∫ u, (u i₁ j₁) ^ 2 ∂μU else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp_rw [sq]
  · have heq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦ u i₁ j₁ * u i₂ j₂) =
        fun u ↦ ∏ r : Fin N, ∏ c : Fin d, u r c ^ (Matrix.of (expGrid [(i₁, j₁), (i₂, j₂)])) r c :=
      by funext u; rw [prod_pow_expGrid]; simp
    rw [heq]; apply hU.2.2.1; refine ⟨i₁, j₁, ?_⟩
    change Odd (expGrid [(i₁, j₁), (i₂, j₂)] i₁ j₁)
    simp only [expGrid, zero_add, and_self, ↓reduceIte, h]; exact ⟨0, rfl⟩

/-- Same-row two-factor orthogonality under `IsMomentSymmetricPos`. -/
theorem integral_mul₂_same_row {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (ℓ₁ ℓ₂ : Fin d) :
    (∫ u, u i ℓ₁ * u i ℓ₂ ∂μU) = if ℓ₁ = ℓ₂ then ∫ u, (u i ℓ₁) ^ 2 ∂μU else 0 := by
  rw [hU.integral_mul₂_eq]; simp

/-- Four-factor orthogonality: if `(p₁, p₂, p₃, p₄)` cannot be partitioned into two equal pairs,
their four-fold product has zero expectation. -/
theorem integral_mul₄_eq_zero {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (p₁ p₂ p₃ p₄ : Fin N × Fin d)
    (hnot : ¬ ((p₁ = p₂ ∧ p₃ = p₄) ∨ (p₁ = p₃ ∧ p₂ = p₄) ∨ (p₁ = p₄ ∧ p₂ = p₃))) :
    (∫ u, u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2 * u p₄.1 p₄.2 ∂μU) = 0 := by
  let L : List (Fin N × Fin d) := [p₁, p₂, p₃, p₄]
  have heq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦
        u p₁.1 p₁.2 * u p₂.1 p₂.2 * u p₃.1 p₃.2 * u p₄.1 p₄.2) =
      fun u ↦ ∏ r : Fin N, ∏ c : Fin d, u r c ^ (Matrix.of (expGrid L)) r c := by
    funext u; rw [prod_pow_expGrid]
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  rw [heq]; apply hU.2.2.1
  have hcount (q : Fin N × Fin d) : expGrid L q.1 q.2 =
      (if q = p₄ then 1 else 0) + (if q = p₃ then 1 else 0) +
        (if q = p₂ then 1 else 0) + (if q = p₁ then 1 else 0) := by
    simp only [L, expGrid, zero_add, Prod.ext_iff]
  by_cases h12 : p₁ = p₂
  · have h34 : p₃ ≠ p₄ := fun h ↦ hnot (Or.inl ⟨h12, h⟩)
    by_cases h31 : p₃ = p₁
    · subst h12; subst h31; refine ⟨p₃.1, p₃.2, ?_⟩; change Odd (expGrid L p₃.1 p₃.2)
      rw [hcount p₃]; simp only [h34, ↓reduceIte]; decide
    · have h32 : p₃ ≠ p₂ := fun h ↦ h31 (h.trans h12.symm)
      refine ⟨p₃.1, p₃.2, ?_⟩; change Odd (expGrid L p₃.1 p₃.2)
      rw [hcount p₃]; simp [h34, h32, h31]
  · by_cases h13 : p₁ = p₃
    · have h24 : p₂ ≠ p₄ := fun h ↦ hnot (Or.inr (Or.inl ⟨h13, h⟩))
      by_cases h41 : p₄ = p₁
      · subst h13; subst h41; refine ⟨p₄.1, p₄.2, ?_⟩; change Odd (expGrid L p₄.1 p₄.2)
        rw [hcount p₄]; simp only [h12, ↓reduceIte, Nat.reduceAdd]; decide
      · have h23 : p₂ ≠ p₃ := fun h ↦ h12 (h13.trans h.symm)
        refine ⟨p₂.1, p₂.2, ?_⟩; change Odd (expGrid L p₂.1 p₂.2)
        rw [hcount p₂]; simp [h24, h23, Ne.symm h12]
    · by_cases h14 : p₁ = p₄
      · have h23 : p₂ ≠ p₃ := fun h ↦ hnot (Or.inr (Or.inr ⟨h14, h⟩))
        have h24 : p₂ ≠ p₄ := fun h ↦ h12 (h14.trans h.symm)
        refine ⟨p₂.1, p₂.2, ?_⟩; change Odd (expGrid L p₂.1 p₂.2)
        rw [hcount p₂]; simp [h24, h23, Ne.symm h12]
      · refine ⟨p₁.1, p₁.2, ?_⟩; change Odd (expGrid L p₁.1 p₁.2)
        rw [hcount p₁]; simp [h14, h13, h12]

/-- Two-factor orthogonality weighted by a squared entry. -/
theorem integral_mul₂_mul_sq_eq {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (p₁ p₂ q : Fin N × Fin d) :
    (∫ u, u p₁.1 p₁.2 * u p₂.1 p₂.2 * (u q.1 q.2) ^ 2 ∂μU) =
      if p₁ = p₂ then ∫ u, (u p₁.1 p₁.2) ^ 2 * (u q.1 q.2) ^ 2 ∂μU else 0 := by
  split_ifs with hp
  · subst hp; simp_rw [sq]
  · have heq : (fun u : Matrix (Fin N) (Fin d) ℝ ↦
          u p₁.1 p₁.2 * u p₂.1 p₂.2 * (u q.1 q.2) ^ 2) =
        fun u ↦ u p₁.1 p₁.2 * u p₂.1 p₂.2 * u q.1 q.2 * u q.1 q.2 := by funext u; ring
    rw [heq]; apply hU.integral_mul₄_eq_zero p₁ p₂ q q
    rintro (⟨h, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hp h
    · exact hp (h1.trans h2.symm)
    · exact hp (h1.trans h2.symm)

/-- Every matrix entry lies in `L^2(μU)` under `IsMomentSymmetricPos μU`. -/
theorem memLp_entry {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (j : Fin d) : MemLp (fun u ↦ u i j) 2 μU :=
  (memLp_two_iff_integrable_sq Matrix.measurable_apply.aestronglyMeasurable).mpr
    (hU.integrable_sq i j)

/-- Every product of two matrix entries lies in `L^2(μU)` under `IsMomentSymmetricPos μU`. -/
theorem memLp_mul₂ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i₁ i₂ : Fin N) (j₁ j₂ : Fin d) :
    MemLp (fun u ↦ u i₁ j₁ * u i₂ j₂) 2 μU := by
  refine (memLp_two_iff_integrable_sq
    (Matrix.measurable_apply.mul Matrix.measurable_apply).aestronglyMeasurable).mpr ?_
  exact (hU.integrable_sq_mul_sq i₁ i₂ j₁ j₂).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)

/-- `linearPrim` outputs lie in `L^2(μU)` entrywise under `IsMomentSymmetricPos μU`. -/
theorem memLp_linearPrim {N d dOut : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (WBar : Matrix (Fin d) (Fin dOut) ℝ)
    (i : Fin N) (j : Fin dOut) : MemLp (fun u ↦ linearPrim WBar u i j) 2 μU := by
  simp_rw [linearPrim_apply, Matrix.mul_apply]
  exact memLp_sum_fun _ fun ℓ _ ↦ (hU.memLp_entry i ℓ).mul_const (WBar ℓ j)

/-- `multiplyPrim` outputs lie in `L^2(μU)` entrywise under `IsMomentSymmetricPos μU`. -/
theorem memLp_multiplyPrim {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (a b dOut : ℕ) (ha : a + dOut ≤ d) (hb : b + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) : MemLp (fun u ↦ multiplyPrim a b dOut ha hb u i j) 2 μU := by
  simp_rw [multiplyPrim_apply]; exact hU.memLp_mul₂ i i _ _

/-- `squarePrim` outputs lie in `L^2(μU)` entrywise under `IsMomentSymmetricPos μU`. -/
theorem memLp_squarePrim {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (i : Fin N) (j : Fin d) :
    MemLp (fun u ↦ squarePrim u i j) 2 μU := by
  simp_rw [squarePrim_apply]; exact hU.memLp_mul₂ i i j j

end IsMomentSymmetricPos


/-- `gateBranch` is square-integrable under any moment-symmetric measure. -/
theorem memLp_gateBranch {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (θ : BaseConvLayer N d) (i : Fin N) (s : Fin d) :
    MemLp (fun u ↦ gateBranch θ u i s) 2 μU := by
  have := hU.1; simp_rw [gateBranch_def]
  exact memLp_add_fun (memLp_sum_fun _ fun ℓ _ ↦ (hU.memLp_entry i ℓ).mul_const (θ.W ℓ s))
    (memLp_const (θ.B₁ i s))

/-- `convBranch` is square-integrable under any moment-symmetric measure. -/
theorem memLp_convBranch {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (θ : BaseConvLayer N d) (i : Fin N) (s : Fin d) :
    MemLp (fun u ↦ convBranch θ u i s) 2 μU := by
  have := hU.1; simp_rw [convBranch_eq_sum]
  exact memLp_add_fun (memLp_sum_fun _ fun _ _ ↦ (hU.memLp_entry _ s).const_mul _)
    (memLp_const (θ.B₂ i s))

/-- `bcTruncZ` is square-integrable under any moment-symmetric measure. -/
theorem memLp_bcTruncZ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (θ : BaseConvLayer N d) (c dOut : ℕ) (hc : c + dOut ≤ d)
    (i : Fin N) (j : Fin dOut) : MemLp (fun u ↦ bcTruncZ θ u c dOut hc i j) 2 μU := by
  have := hU.1; let jc := colShift c hc j
  have heq : (fun u ↦ bcTruncZ θ u c dOut hc i j) = fun u ↦
      ((∑ ℓ : Fin d, ∑ k : Fin (i.1 + 1),
        (θ.W ℓ jc * θ.H ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ jc) *
          (u i ℓ * u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ jc)) +
        (∑ ℓ : Fin d, u i ℓ * θ.W ℓ jc) * θ.B₂ i jc) + θ.B₁ i jc * convBranch θ u i jc := by
    funext u; rw [bcTruncZ_apply_eq, convBranch_eq_sum]
    set G := ∑ ℓ : Fin d, u i ℓ * θ.W ℓ jc
    set C := ∑ k : Fin (i.1 + 1),
      θ.H ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ jc *
        u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ jc
    have halg : (G + θ.B₁ i jc) * (C + θ.B₂ i jc) =
        (G * C + G * θ.B₂ i jc) + θ.B₁ i jc * (C + θ.B₂ i jc) := by ring
    change (G + θ.B₁ i jc) * (C + θ.B₂ i jc) = _; rw [halg]; congr 2
    simp only [G, C, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  refine memLp_add_fun (memLp_add_fun ?_ ?_) ((memLp_convBranch hU θ i jc).const_mul _)
  · exact memLp_sum_fun _ fun ℓ _ ↦ memLp_sum_fun _ fun _ _ ↦
      (hU.memLp_mul₂ i _ ℓ jc).const_mul _
  · exact (memLp_sum_fun _ fun ℓ _ ↦ (hU.memLp_entry i ℓ).mul_const _).mul_const _

/-- Coordinate partial derivative `partialZ` is square-integrable under `IsMomentSymmetricPos`. -/
theorem memLp_partialZ {N d : ℕ} {μU : Measure (Matrix (Fin N) (Fin d) ℝ)}
    (hU : IsMomentSymmetricPos μU) (x : LayerCoord N d) (θ : BaseConvLayer N d)
    (c dOut : ℕ) (hc : c + dOut ≤ d) (i : Fin N) (j : Fin dOut) :
    MemLp (fun u ↦ partialZ x θ u c dOut hc i j) 2 μU := by
  have := hU.1; simp_rw [partialZ_eq_formula]
  cases x with
  | weight ℓ j' =>
      by_cases h : colShift c hc j = j'
      · have hfn : (fun u ↦ partialZFormula (.weight ℓ j') θ u c dOut hc i j) = fun u ↦
            (∑ k : Fin (i.1 + 1),
              θ.H ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ (colShift c hc j) *
                (u ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ (colShift c hc j) *
                  u i ℓ)) + θ.B₂ i (colShift c hc j) * u i ℓ := by
          funext u; dsimp only [partialZFormula]
          rw [ite_eq_left_iff.mpr fun hc' ↦ (hc' h).elim, convBranch_eq_sum, add_mul,
            Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfn]
        exact memLp_add_fun (memLp_sum_fun _ fun _ _ ↦
          (hU.memLp_mul₂ _ i (colShift c hc j) ℓ).const_mul _) ((hU.memLp_entry i ℓ).const_mul _)
      · have hfn : (fun u ↦ partialZFormula (.weight ℓ j') θ u c dOut hc i j) = fun _ ↦ 0 :=
          funext fun _ ↦ by
            dsimp only [partialZFormula]; exact ite_eq_right_iff.mpr fun hc' ↦ (h hc').elim
        rw [hfn]; exact memLp_const 0
  | kernel k j' =>
      by_cases h : colShift c hc j = j' ∧ k.1 ≤ i.1
      · let ik : Fin N := ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hfn : (fun u ↦ partialZFormula (.kernel k j') θ u c dOut hc i j) = fun u ↦
            (∑ ℓ : Fin d, θ.W ℓ (colShift c hc j) * (u i ℓ * u ik (colShift c hc j))) +
              θ.B₁ i (colShift c hc j) * u ik (colShift c hc j) := by
          funext u; dsimp only [partialZFormula]
          rw [ite_eq_left_iff.mpr fun hc' ↦ (hc' h).elim, gateBranch_def, add_mul, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfn]
        exact memLp_add_fun (memLp_sum_fun _ fun ℓ _ ↦
          (hU.memLp_mul₂ i ik ℓ (colShift c hc j)).const_mul _)
          ((hU.memLp_entry ik (colShift c hc j)).const_mul _)
      · have hfn : (fun u ↦ partialZFormula (.kernel k j') θ u c dOut hc i j) = fun _ ↦ 0 :=
          funext fun _ ↦ by
            dsimp only [partialZFormula]; exact ite_eq_right_iff.mpr fun hc' ↦ (h hc').elim
        rw [hfn]; exact memLp_const 0
  | bias₁ i' j' =>
      by_cases h : i = i' ∧ colShift c hc j = j'
      · have hfn : (fun u ↦ partialZFormula (.bias₁ i' j') θ u c dOut hc i j) =
            fun u ↦ convBranch θ u i (colShift c hc j) :=
          funext fun _ ↦ by
            dsimp only [partialZFormula]; exact ite_eq_left_iff.mpr fun hc' ↦ (hc' h).elim
        rw [hfn]; exact memLp_convBranch hU θ i (colShift c hc j)
      · have hfn : (fun u ↦ partialZFormula (.bias₁ i' j') θ u c dOut hc i j) = fun _ ↦ 0 :=
          funext fun _ ↦ by
            dsimp only [partialZFormula]; exact ite_eq_right_iff.mpr fun hc' ↦ (h hc').elim
        rw [hfn]; exact memLp_const 0
  | bias₂ i' j' =>
      by_cases h : i = i' ∧ colShift c hc j = j'
      · have hfn : (fun u ↦ partialZFormula (.bias₂ i' j') θ u c dOut hc i j) =
            fun u ↦ gateBranch θ u i (colShift c hc j) :=
          funext fun _ ↦ by
            dsimp only [partialZFormula]; exact ite_eq_left_iff.mpr fun hc' ↦ (hc' h).elim
        rw [hfn]; exact memLp_gateBranch hU θ i (colShift c hc j)
      · have hfn : (fun u ↦ partialZFormula (.bias₂ i' j') θ u c dOut hc i j) = fun _ ↦ 0 :=
          funext fun _ ↦ by
            dsimp only [partialZFormula]; exact ite_eq_right_iff.mpr fun hc' ↦ (h hc').elim
        rw [hfn]; exact memLp_const 0


end Papers.arxiv_2503_12295
