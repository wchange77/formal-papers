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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2503_12295.Defs

/-!
# Sequence Shifting, Remembering, and BaseConv Parameter/Runtime Bounds

Formalizes the `BaseConv` shift-down kernel (`prop:shift_down_kernel`), 1-layer and multi-layer
`remember` constructions (`prop: prim-remember`, `cor:remember:extended`), and Kaleidoscope
parameter/runtime bounds (`prop: single-baseconv`, `arXiv:2503.12295v1`), under standard Lean
axioms. Single-layer linear algebra primitive realizations and algorithm compositions are in
`Papers.«arxiv-2503.12295».PrimitiveAlgorithms`.
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Shift-Down Convolution Kernel -/

/-- The `2N × D` convolution kernel with all-ones at row `N` and zeros elsewhere. -/
def shiftDownKernel (N D : ℕ) : Matrix (Fin (2 * N)) (Fin D) ℝ :=
  Matrix.of fun k _ ↦ if k.1 = N then 1 else 0
theorem shiftDownKernel_def (N D : ℕ) :
    shiftDownKernel N D = Matrix.of fun k _ ↦ if k.1 = N then 1 else 0 := by rfl
@[simp, grind =] theorem shiftDownKernel_apply (N D : ℕ) (k : Fin (2 * N)) (j : Fin D) :
    shiftDownKernel N D k j = if k.1 = N then 1 else 0 := by rfl

/-- Vertically stacks an `N₁ × D` matrix above an `N₂ × D` matrix. -/
def stackVertical {N₁ N₂ D : ℕ} (u₁ : Matrix (Fin N₁) (Fin D) ℝ)
    (u₂ : Matrix (Fin N₂) (Fin D) ℝ) : Matrix (Fin (N₁ + N₂)) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < N₁ then u₁ ⟨i.1, hi⟩ j else u₂ ⟨i.1 - N₁, by have := i.isLt; omega⟩ j
theorem stackVertical_def {N₁ N₂ D : ℕ} (u₁ : Matrix (Fin N₁) (Fin D) ℝ)
    (u₂ : Matrix (Fin N₂) (Fin D) ℝ) : stackVertical u₁ u₂ = Matrix.of fun i j ↦
      if hi : i.1 < N₁ then u₁ ⟨i.1, hi⟩ j else u₂ ⟨i.1 - N₁, by have := i.isLt; omega⟩ j :=
  by rfl
@[simp, grind =] theorem stackVertical_apply {N₁ N₂ D : ℕ} (u₁ : Matrix (Fin N₁) (Fin D) ℝ)
    (u₂ : Matrix (Fin N₂) (Fin D) ℝ) (i : Fin (N₁ + N₂)) (j : Fin D) : stackVertical u₁ u₂ i j =
      if hi : i.1 < N₁ then u₁ ⟨i.1, hi⟩ j else u₂ ⟨i.1 - N₁, by have := i.isLt; omega⟩ j :=
  by rfl

/-- Vertically stacks two `N × D` matrices into a `2N × D` matrix `[u₁; u₂]`. -/
def stackEqual {N D : ℕ} (u₁ u₂ : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin (2 * N)) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < N then u₁ ⟨i.1, hi⟩ j else u₂ ⟨i.1 - N, by have := i.isLt; omega⟩ j
theorem stackEqual_def {N D : ℕ} (u₁ u₂ : Matrix (Fin N) (Fin D) ℝ) : stackEqual u₁ u₂ =
    Matrix.of fun i j ↦
      if hi : i.1 < N then u₁ ⟨i.1, hi⟩ j else u₂ ⟨i.1 - N, by have := i.isLt; omega⟩ j := by rfl
@[simp, grind =] theorem stackEqual_apply {N D : ℕ} (u₁ u₂ : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin (2 * N)) (j : Fin D) : stackEqual u₁ u₂ i j =
      if hi : i.1 < N then u₁ ⟨i.1, hi⟩ j else u₂ ⟨i.1 - N, by have := i.isLt; omega⟩ j := by rfl

/-- Convolving a `2N × D` matrix with `shiftDownKernel N D` shifts rows down by `N`. -/
theorem acyclicConv_shiftDownKernel {N D : ℕ} (u : Matrix (Fin (2 * N)) (Fin D) ℝ) :
    acyclicConv (shiftDownKernel N D) u = shiftDown N u := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i; exact Fin.elim0 i
  · have hvp : vecToPoly (fun k : Fin (2 * N) ↦ if k.1 = N then (1 : ℝ) else 0) =
        Polynomial.X ^ N := by
      ext m; rw [coeff_vecToPoly, coeff_X_pow]
      by_cases hm : m < 2 * N
      · simp [hm, eq_comm]
      · simp [hm, show m ≠ N by omega]
    ext i j; rw [acyclicConv_apply, shiftDown_apply]; simp only [shiftDownKernel_apply]
    have hmod := congrFun (acyclicVecConv_eq_polyToVec_mod
      (fun k : Fin (2 * N) ↦ if k.1 = N then (1 : ℝ) else 0) (fun k : Fin (2 * N) ↦ u k j)) i
    rw [hmod, hvp, polyToVec_apply]
    have hdiv := congrArg (fun p : Polynomial ℝ ↦ p.coeff i.1) (Polynomial.modByMonic_add_div
      (Polynomial.X ^ N * vecToPoly (fun k : Fin (2 * N) ↦ u k j)) (Polynomial.X ^ (2 * N)))
    rw [coeff_add, coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun hle ↦ (Nat.not_le.mpr i.isLt hle).elim), add_zero] at hdiv
    rw [hdiv, coeff_X_pow_mul']; split_ifs with hle
    · simp [coeff_vecToPoly, show i.1 - N < 2 * N by have := i.isLt; omega]
    · rfl

/-- Block form of `acyclicConv_shiftDownKernel`: maps `stackEqual u₁ u₂` to `stackEqual 0 u₁`. -/
@[simp, grind =] theorem acyclicConv_shiftDownKernel_stackEqual {N D : ℕ}
    (u₁ u₂ : Matrix (Fin N) (Fin D) ℝ) :
    acyclicConv (shiftDownKernel N D) (stackEqual u₁ u₂) = stackEqual 0 u₁ := by
  rw [acyclicConv_shiftDownKernel]; ext i j; have := i.isLt
  simp only [shiftDown_apply, stackEqual_apply, Matrix.zero_apply]
  by_cases hi : i.1 < N <;> simp [hi, show (N ≤ i.1 ↔ ¬ i.1 < N) by omega,
    show ¬ i.1 < N → i.1 - N < N by omega]

/-! ### 2. The Remembering Primitive and Multi-Layer Generalization -/

/-- Pads an `n × d'` bias matrix on the bottom with `s` rows of ones to form `[b₁; 1^{s × d'}]`. -/
def stackPadTopOne {n s d' : ℕ} (b₁ : Matrix (Fin n) (Fin d') ℝ) :
    Matrix (Fin (n + s)) (Fin d') ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < n then b₁ ⟨i.1, hi⟩ j else 1
theorem stackPadTopOne_def {n s d' : ℕ} (b₁ : Matrix (Fin n) (Fin d') ℝ) :
    stackPadTopOne (s := s) b₁ =
      Matrix.of fun i j ↦ if hi : i.1 < n then b₁ ⟨i.1, hi⟩ j else 1 := by rfl
@[simp, grind =] theorem stackPadTopOne_apply {n s d' : ℕ} (b₁ : Matrix (Fin n) (Fin d') ℝ)
    (i : Fin (n + s)) (j : Fin d') :
    stackPadTopOne (s := s) b₁ i j = if hi : i.1 < n then b₁ ⟨i.1, hi⟩ j else 1 := by rfl

/-- One-layer padded `BaseConv` map `([u W; 0] + [b₁; 1]) ⊙ (h * [u; 0] + [b₂; 0])`. -/
def rememberOneLayerFn {n s d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (h : Matrix (Fin (n + s)) (Fin d') ℝ) (b₁ b₂ : Matrix (Fin n) (Fin d') ℝ)
    (u : Matrix (Fin n) (Fin d') ℝ) : Matrix (Fin (n + s)) (Fin d') ℝ :=
  Matrix.hadamard (zeroPadMat (u * W) + stackPadTopOne b₁)
    (acyclicConv h (zeroPadMat u) + zeroPadMat b₂)
theorem rememberOneLayerFn_def {n s d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (h : Matrix (Fin (n + s)) (Fin d') ℝ) (b₁ b₂ : Matrix (Fin n) (Fin d') ℝ)
    (u : Matrix (Fin n) (Fin d') ℝ) : rememberOneLayerFn W h b₁ b₂ u =
      Matrix.hadamard (zeroPadMat (u * W) + stackPadTopOne b₁)
        (acyclicConv h (zeroPadMat u) + zeroPadMat b₂) := by rfl
@[simp, grind =] theorem rememberOneLayerFn_apply {n s d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (h : Matrix (Fin (n + s)) (Fin d') ℝ) (b₁ b₂ : Matrix (Fin n) (Fin d') ℝ)
    (u : Matrix (Fin n) (Fin d') ℝ) (i : Fin (n + s)) (j : Fin d') :
    rememberOneLayerFn W h b₁ b₂ u i j =
      (zeroPadMat (u * W) i j + stackPadTopOne b₁ i j) *
        (acyclicConv h (zeroPadMat u) i j + zeroPadMat b₂ i j) := by rfl

/-- Evaluates `ℓ` inner `BaseConvLayer N' d'` layers followed by `shiftUp rowOff`. -/
def evalShiftedLayerSeq {N' d' ℓ : ℕ} (rowOff : ℕ) (ls : Fin ℓ → BaseConvLayer N' d')
    (y : Matrix (Fin N') (Fin d') ℝ) : Matrix (Fin N') (Fin d') ℝ :=
  shiftUp rowOff (evalLayerSeq ls y)
theorem evalShiftedLayerSeq_def {N' d' ℓ : ℕ} (rowOff : ℕ) (ls : Fin ℓ → BaseConvLayer N' d')
    (y : Matrix (Fin N') (Fin d') ℝ) :
    evalShiftedLayerSeq rowOff ls y = shiftUp rowOff (evalLayerSeq ls y) := by rfl
@[simp, grind =] theorem evalShiftedLayerSeq_apply {N' d' ℓ : ℕ} (rowOff : ℕ)
    (ls : Fin ℓ → BaseConvLayer N' d') (y : Matrix (Fin N') (Fin d') ℝ)
    (i : Fin N') (j : Fin d') :
    evalShiftedLayerSeq rowOff ls y i j = shiftUp rowOff (evalLayerSeq ls y) i j := by rfl

private def rowIndicatorKernel (N D s : ℕ) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun k _ ↦ if k.1 = s then 1 else 0

private theorem acyclicConv_rowIndicatorKernel {N D s : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    acyclicConv (rowIndicatorKernel N D s) u = shiftDown s u := by
  ext i j; rw [acyclicConv_apply, acyclicVecConv_apply, shiftDown_apply]
  by_cases hle : s ≤ i.1
  · rw [ite_eq_left hle, Finset.sum_eq_single ⟨s, by omega⟩]
    · simp [rowIndicatorKernel]
    · intro k _ hk; simp [rowIndicatorKernel, show k.1 ≠ s from fun h ↦ hk (Fin.ext h)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right hle]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [rowIndicatorKernel, show k.1 ≠ s by omega]

private def identityBaseConvLayer (N D : ℕ) : BaseConvLayer N D where
  W := 1; B₁ := 0; H := 0; B₂ := Matrix.of fun _ _ ↦ 1

private theorem evalLayerSeq_identity {N D m : ℕ} (u : Matrix (Fin N) (Fin D) ℝ) :
    evalLayerSeq (fun _ : Fin m ↦ identityBaseConvLayer N D) u = u := by
  have h1 : ∀ v, (identityBaseConvLayer N D).eval v = v := fun v ↦ by
    ext i j; simp [identityBaseConvLayer]
  induction m with
  | zero => rw [evalLayerSeq_zero]
  | succ m ih => rw [evalLayerSeq_succ, h1, ih]

private def onesMat (N D : ℕ) : Matrix (Fin N) (Fin D) ℝ := Matrix.of fun _ _ ↦ 1
private def placeBlock {M d' : ℕ} (off N' : ℕ) (u : Matrix (Fin M) (Fin d') ℝ) :
    Matrix (Fin N') (Fin d') ℝ :=
  Matrix.of fun i j ↦ if h : off ≤ i.1 ∧ i.1 < off + M then u ⟨i.1 - off, by omega⟩ j else 0

private theorem pb_in {M d' off N' : ℕ} (u : Matrix (Fin M) (Fin d') ℝ) {i : Fin N'}
    {j : Fin d'} (h1 : off ≤ i.1) (h2 : i.1 < off + M) :
    placeBlock off N' u i j = u ⟨i.1 - off, by omega⟩ j := by simp [placeBlock, h1, h2]
private theorem pb_out {M d' off N' : ℕ} {u : Matrix (Fin M) (Fin d') ℝ} {i : Fin N'}
    {j : Fin d'} (h : i.1 < off ∨ off + M ≤ i.1) : placeBlock off N' u i j = 0 := by
  simp only [placeBlock, Matrix.of_apply]; rw [dite_eq_right (by omega)]
private theorem placeBlock_add {M d' : ℕ} (off N' : ℕ) (u v : Matrix (Fin M) (Fin d') ℝ) :
    placeBlock off N' (u + v) = placeBlock off N' u + placeBlock off N' v := by
  ext i j; simp only [placeBlock, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
private theorem placeBlock_mul {M d₁ d₂ : ℕ} (off N' : ℕ) (u : Matrix (Fin M) (Fin d₁) ℝ)
    (W : Matrix (Fin d₁) (Fin d₂) ℝ) : placeBlock off N' u * W = placeBlock off N' (u * W) := by
  ext i j; simp only [Matrix.mul_apply, placeBlock, Matrix.of_apply]
  by_cases h : off ≤ i.1 ∧ i.1 < off + M <;> simp [h]

private theorem shiftDown_placeBlock {M d' : ℕ} (S off N' : ℕ) (u : Matrix (Fin M) (Fin d') ℝ) :
    shiftDown S (placeBlock off N' u) = placeBlock (S + off) N' u := by
  ext i j; simp only [shiftDown_apply, placeBlock, Matrix.of_apply]
  by_cases hs : S ≤ i.1
  · rw [ite_eq_left hs]; by_cases hm : off ≤ i.1 - S ∧ i.1 - S < off + M
    · rw [dite_eq_left hm, dite_eq_left ⟨by omega, by omega⟩]; congr 2; omega
    · rw [dite_eq_right hm, dite_eq_right (by omega)]
  · rw [ite_eq_right hs, dite_eq_right (by omega)]

private theorem hadamard_ones_left {M d' : ℕ} (a : Matrix (Fin M) (Fin d') ℝ) :
    Matrix.hadamard (onesMat M d') a = a := by ext i j; simp [onesMat]
private theorem hadamard_ones_right {M d' : ℕ} (a : Matrix (Fin M) (Fin d') ℝ) :
    Matrix.hadamard a (onesMat M d') = a := by ext i j; simp [onesMat]
private theorem hadamard_placeBlock_ones_left {M d' : ℕ} (off N' : ℕ)
    (a : Matrix (Fin M) (Fin d') ℝ) :
    Matrix.hadamard (placeBlock off N' (onesMat M d')) (placeBlock off N' a) =
      placeBlock off N' a := by
  ext i j; simp only [Matrix.hadamard_apply, placeBlock, Matrix.of_apply, onesMat]
  split_ifs <;> ring

private theorem hadamard_placeBlock_disj {M₁ M₂ d' : ℕ} {off₁ off₂ N' : ℕ}
    (hdisj : off₁ + M₁ ≤ off₂ ∨ off₂ + M₂ ≤ off₁)
    (a : Matrix (Fin M₁) (Fin d') ℝ) (b : Matrix (Fin M₂) (Fin d') ℝ) :
    Matrix.hadamard (placeBlock off₁ N' a) (placeBlock off₂ N' b) = 0 := by
  ext i j; simp only [Matrix.hadamard_apply, placeBlock, Matrix.of_apply, Matrix.zero_apply]
  by_cases h1 : off₁ ≤ i.1 ∧ i.1 < off₁ + M₁
  · rw [dite_eq_left h1, dite_eq_right (by omega), mul_zero]
  · rw [dite_eq_right h1, zero_mul]

private theorem hadamard_3disj {d' N' M₁ M₂ M₃ o₁ o₂ o₃ : ℕ}
    (h12 : o₁ + M₁ ≤ o₂) (h23 : o₂ + M₂ ≤ o₃)
    (a₁ : Matrix (Fin M₁) (Fin d') ℝ) (a₂ : Matrix (Fin M₂) (Fin d') ℝ)
    (a₃ : Matrix (Fin M₃) (Fin d') ℝ) (b₁ : Matrix (Fin M₁) (Fin d') ℝ)
    (b₂ : Matrix (Fin M₂) (Fin d') ℝ) (b₃ : Matrix (Fin M₃) (Fin d') ℝ) :
    Matrix.hadamard (placeBlock o₁ N' a₁ + placeBlock o₂ N' a₂ + placeBlock o₃ N' a₃)
        (placeBlock o₁ N' b₁ + placeBlock o₂ N' b₂ + placeBlock o₃ N' b₃) =
      placeBlock o₁ N' (Matrix.hadamard a₁ b₁) + placeBlock o₂ N' (Matrix.hadamard a₂ b₂) +
        placeBlock o₃ N' (Matrix.hadamard a₃ b₃) := by
  ext i j; simp only [Matrix.hadamard_apply, Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : o₁ ≤ i.1 ∧ i.1 < o₁ + M₁
  · simp [h1, show ¬ (o₂ ≤ i.1 ∧ i.1 < o₂ + M₂) by omega,
      show ¬ (o₃ ≤ i.1 ∧ i.1 < o₃ + M₃) by omega]
  · by_cases h2 : o₂ ≤ i.1 ∧ i.1 < o₂ + M₂
    · simp [h1, h2, show ¬ (o₃ ≤ i.1 ∧ i.1 < o₃ + M₃) by omega]
    · by_cases h3 : o₃ ≤ i.1 ∧ i.1 < o₃ + M₃ <;> simp [h1, h2, h3]

private theorem hadamard_4disj {d' N' M₁ M₂ M₃ M₄ o₁ o₂ o₃ o₄ : ℕ}
    (h12 : o₁ + M₁ ≤ o₂) (h23 : o₂ + M₂ ≤ o₃) (h34 : o₃ + M₃ ≤ o₄)
    (a₁ : Matrix (Fin M₁) (Fin d') ℝ) (a₂ : Matrix (Fin M₂) (Fin d') ℝ)
    (a₃ : Matrix (Fin M₃) (Fin d') ℝ) (a₄ : Matrix (Fin M₄) (Fin d') ℝ)
    (b₁ : Matrix (Fin M₁) (Fin d') ℝ) (b₂ : Matrix (Fin M₂) (Fin d') ℝ)
    (b₃ : Matrix (Fin M₃) (Fin d') ℝ) (b₄ : Matrix (Fin M₄) (Fin d') ℝ) :
    Matrix.hadamard (placeBlock o₁ N' a₁ + placeBlock o₂ N' a₂ + placeBlock o₃ N' a₃ +
          placeBlock o₄ N' a₄)
        (placeBlock o₁ N' b₁ + placeBlock o₂ N' b₂ + placeBlock o₃ N' b₃ +
          placeBlock o₄ N' b₄) =
      placeBlock o₁ N' (Matrix.hadamard a₁ b₁) + placeBlock o₂ N' (Matrix.hadamard a₂ b₂) +
        placeBlock o₃ N' (Matrix.hadamard a₃ b₃) + placeBlock o₄ N' (Matrix.hadamard a₄ b₄) := by
  ext i j; simp only [Matrix.hadamard_apply, Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : o₁ ≤ i.1 ∧ i.1 < o₁ + M₁
  · simp [h1, show ¬ (o₂ ≤ i.1 ∧ i.1 < o₂ + M₂) by omega,
      show ¬ (o₃ ≤ i.1 ∧ i.1 < o₃ + M₃) by omega,
      show ¬ (o₄ ≤ i.1 ∧ i.1 < o₄ + M₄) by omega]
  · by_cases h2 : o₂ ≤ i.1 ∧ i.1 < o₂ + M₂
    · simp [h1, h2, show ¬ (o₃ ≤ i.1 ∧ i.1 < o₃ + M₃) by omega,
        show ¬ (o₄ ≤ i.1 ∧ i.1 < o₄ + M₄) by omega]
    · by_cases h3 : o₃ ≤ i.1 ∧ i.1 < o₃ + M₃
      · simp [h1, h2, h3, show ¬ (o₄ ≤ i.1 ∧ i.1 < o₄ + M₄) by omega]
      · by_cases h4 : o₄ ≤ i.1 ∧ i.1 < o₄ + M₄ <;> simp [h1, h2, h3, h4]

private theorem shiftDown_add_distrib {N D : ℕ} (s : ℕ) (a b : Matrix (Fin N) (Fin D) ℝ) :
    shiftDown s (a + b) = shiftDown s a + shiftDown s b := by
  ext i j; simp only [shiftDown_apply, Matrix.add_apply]; split_ifs <;> ring
private theorem shiftUp_add_distrib {N D : ℕ} (s : ℕ) (a b : Matrix (Fin N) (Fin D) ℝ) :
    shiftUp s (a + b) = shiftUp s a + shiftUp s b := by
  ext i j; simp only [shiftUp_apply, Matrix.add_apply]; split_ifs <;> ring

private theorem shiftUp_placeBlock_of_le {M d' : ℕ} {S off N' : ℕ} (hfit : off + M ≤ N')
    (hle : S ≤ off) (u : Matrix (Fin M) (Fin d') ℝ) :
    shiftUp S (placeBlock off N' u) = placeBlock (off - S) N' u := by
  ext i j; simp only [shiftUp_apply, placeBlock, Matrix.of_apply]
  by_cases hi : i.1 + S < N'
  · rw [dite_eq_left hi]; by_cases h1 : off ≤ i.1 + S ∧ i.1 + S < off + M
    · rw [dite_eq_left h1, dite_eq_left ⟨by omega, by omega⟩]; congr 2; omega
    · rw [dite_eq_right h1, dite_eq_right (by omega)]
  · rw [dite_eq_right hi, dite_eq_right (by omega)]

private theorem packRememberInput_eq_placeBlock {r n m₂ d' : ℕ} (s N' : ℕ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) : packRememberInput s N' v₁ x v₂ =
      placeBlock 0 N' v₁ + placeBlock r N' x + placeBlock (r + n + s) N' v₂ := by
  ext i j; simp only [packRememberInput_apply, Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : i.1 < r
  · rw [dite_eq_left h1, dite_eq_left ⟨Nat.zero_le _, by omega⟩, dite_eq_right (by omega),
      dite_eq_right (by omega)]; simp
  · by_cases h2 : i.1 < r + n
    · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right (by omega), dite_eq_left ⟨by omega, h2⟩,
        dite_eq_right (by omega), zero_add, add_zero]
    · by_cases h3 : i.1 < r + n + s
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega)]; ring
      · by_cases h4 : i.1 < r + n + s + m₂
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨by omega, h4⟩,
            zero_add, zero_add]
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; ring

private theorem packRememberOutput_eq_placeBlock {r M m₂ d' : ℕ} (N' : ℕ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (fx : Matrix (Fin M) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) : packRememberOutput N' v₁ fx v₂ =
      placeBlock 0 N' v₁ + placeBlock r N' fx + placeBlock (r + M) N' v₂ := by
  rw [← Nat.add_zero (r + M), ← packRememberInput_eq_placeBlock 0 N' v₁ fx v₂]
  ext i j; simp only [packRememberOutput_apply, packRememberInput_apply, Nat.add_zero]
  split_ifs <;> rfl

private theorem placeBlock_zeroPad_add_stackPadTopOne {n s d' : ℕ} (off N' : ℕ)
    (u b₁ : Matrix (Fin n) (Fin d') ℝ) :
    placeBlock off N' (u + b₁) + placeBlock (off + n) N' (onesMat s d') =
      placeBlock off N' (zeroPadMat (N' := n + s) (D' := d') u + stackPadTopOne (s := s) b₁) := by
  ext i j; simp only [Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : off ≤ i.1 ∧ i.1 < off + n
  · simp [h1, show ¬ (off + n ≤ i.1 ∧ i.1 < off + n + s) by omega,
      show off ≤ i.1 ∧ i.1 < off + (n + s) by omega, show i.1 - off < n by omega]
  · by_cases h2 : off + n ≤ i.1 ∧ i.1 < off + n + s
    · simp [h2, show off ≤ i.1 ∧ i.1 < off + (n + s) by omega,
        show ¬ (i.1 - off < n) by omega, onesMat]
    · simp [h1, h2, show ¬ (off ≤ i.1 ∧ i.1 < off + (n + s)) by omega]

private def pack3Mat {r n m₂ d' : ℕ} (v₁ : Matrix (Fin r) (Fin d') ℝ)
    (x : Matrix (Fin n) (Fin d') ℝ) (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    Matrix (Fin (r + n + m₂)) (Fin d') ℝ :=
  Matrix.of fun i j ↦ if h1 : i.1 < r then v₁ ⟨i.1, h1⟩ j
    else if h2 : i.1 < r + n then x ⟨i.1 - r, by omega⟩ j else v₂ ⟨i.1 - (r + n), by omega⟩ j

private theorem placeBlock_pack3Mat {r n m₂ d' off N' : ℕ}
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) : placeBlock off N' (pack3Mat v₁ x v₂) =
      placeBlock off N' v₁ + placeBlock (off + r) N' x + placeBlock (off + r + n) N' v₂ := by
  ext i j; simp only [Matrix.add_apply, placeBlock, Matrix.of_apply]
  by_cases h1 : off ≤ i.1 ∧ i.1 < off + r
  · rw [dite_eq_left ⟨h1.1, by omega⟩, dite_eq_left h1, dite_eq_right (by omega),
      dite_eq_right (by omega), add_zero, add_zero]
    simp [pack3Mat, show i.1 - off < r by omega]
  · by_cases h2 : off + r ≤ i.1 ∧ i.1 < off + r + n
    · rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_right h1, dite_eq_left h2,
        dite_eq_right (by omega), zero_add, add_zero]
      simp [pack3Mat, show ¬ i.1 - off < r by omega, show i.1 - off < r + n by omega]
      congr 2; omega
    · by_cases h3 : off + r + n ≤ i.1 ∧ i.1 < off + r + n + m₂
      · rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_right h1, dite_eq_right h2,
          dite_eq_left h3, zero_add, zero_add]
        simp [pack3Mat, show ¬ i.1 - off < r by omega, show ¬ i.1 - off < r + n by omega]
        congr 2; omega
      · rw [dite_eq_right (by omega), dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]; ring

private theorem acyclicConv_pb_in {n s d' S₁ S₂ N' : ℕ}
    (h : Matrix (Fin (n + s)) (Fin d') ℝ) (u : Matrix (Fin n) (Fin d') ℝ)
    {i : Fin N'} (j : Fin d') (hi1 : S₁ + S₂ ≤ i.1) (hi2 : i.1 < S₁ + S₂ + (n + s)) :
    acyclicConv (placeBlock S₁ N' h) (placeBlock S₂ N' u) i j =
      acyclicConv h (zeroPadMat (N' := n + s) (D' := d') u)
        ⟨i.1 - (S₁ + S₂), by omega⟩ j := by
  let w : Fin (n + s) := ⟨i.1 - (S₁ + S₂), by omega⟩
  have hw : w.1 = i.1 - (S₁ + S₂) := rfl
  let emb : Fin (w.1 + 1) → Fin (i.1 + 1) := fun m ↦ ⟨S₁ + m.1, by have := m.isLt; omega⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [emb] at this; omega)
  rw [acyclicConv_apply, acyclicVecConv_apply, acyclicConv_apply, acyclicVecConv_apply]
  have hsub : (∑ k : Fin (i.1 + 1),
      placeBlock S₁ N' h ⟨k.1, by have := k.isLt; omega⟩ j *
        placeBlock S₂ N' u ⟨i.1 - k.1, by have := k.isLt; omega⟩ j) =
      ∑ k ∈ Finset.univ.image emb,
        placeBlock S₁ N' h ⟨k.1, by have := k.isLt; omega⟩ j *
          placeBlock S₂ N' u ⟨i.1 - k.1, by have := k.isLt; omega⟩ j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp only [placeBlock, Matrix.of_apply]
    by_cases h1 : S₁ ≤ k.1 ∧ k.1 < S₁ + (n + s)
    · by_cases h2 : S₂ ≤ i.1 - k.1 ∧ i.1 - k.1 < S₂ + n
      · exact (hk (Finset.mem_image.mpr ⟨⟨k.1 - S₁, by omega⟩,
          Finset.mem_univ _, Fin.ext (by dsimp [emb]; omega)⟩)).elim
      · rw [dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, zero_mul]
  rw [hsub, Finset.sum_image (fun a _ b _ h ↦ hemb h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : m.1 ≤ w.1 := Nat.lt_succ_iff.mp m.isLt
  have he : (emb m).1 = S₁ + m.1 := rfl
  rw [pb_in h (by rw [he]; omega) (by rw [he]; omega),
    show h ⟨(emb m).1 - S₁, by rw [he]; omega⟩ j = h ⟨m.1, by omega⟩ j from
      congrArg (fun idx ↦ h idx j) (Fin.ext (by simp [he])), zeroPadMat_apply]
  by_cases h2 : w.1 - m.1 < n
  · rw [pb_in u (by dsimp; omega) (by dsimp; omega), dite_eq_left h2, dite_eq_left j.isLt]
    congr 1; exact congrArg₂ u (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
  · rw [pb_out (by dsimp; omega), dite_eq_right h2, mul_zero]

private theorem acyclicConv_placeBlock_zeroPad {n s d' : ℕ} {S₁ S₂ N' : ℕ}
    (h : Matrix (Fin (n + s)) (Fin d') ℝ)
    (hh : ∀ (k : Fin (n + s)) (j : Fin d'), s < k.1 → h k j = 0)
    (u : Matrix (Fin n) (Fin d') ℝ) :
    acyclicConv (placeBlock S₁ N' h) (placeBlock S₂ N' u) =
      placeBlock (S₁ + S₂) N' (acyclicConv h (zeroPadMat (N' := n + s) (D' := d') u)) := by
  ext i j; by_cases hi : S₁ + S₂ ≤ i.1 ∧ i.1 < S₁ + S₂ + (n + s)
  · rw [pb_in _ hi.1 hi.2]; exact acyclicConv_pb_in h u j hi.1 hi.2
  · rw [pb_out (by omega), acyclicConv_apply, acyclicVecConv_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [placeBlock, Matrix.of_apply]
    by_cases h1 : S₁ ≤ k.1 ∧ k.1 < S₁ + (n + s)
    · by_cases h2 : S₂ ≤ i.1 - k.1 ∧ i.1 - k.1 < S₂ + n
      · rw [dite_eq_left h1, hh ⟨k.1 - S₁, by omega⟩ j
          (by dsimp; have := k.isLt; have := i.isLt; omega), zero_mul]
      · rw [dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, zero_mul]

private theorem acyclicConv_pb0 {M₁ M₂ d' S₁ S₂ N' : ℕ}
    (h : Matrix (Fin M₁) (Fin d') ℝ) (u : Matrix (Fin M₂) (Fin d') ℝ)
    (i : Fin N') (j : Fin d') (hi : i.1 < S₁ + S₂ ∨ S₁ + M₁ + S₂ + M₂ ≤ i.1) :
    acyclicConv (placeBlock S₁ N' h) (placeBlock S₂ N' u) i j = 0 := by
  rw [acyclicConv_apply, acyclicVecConv_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [placeBlock, Matrix.of_apply]; split_ifs with h1 h2 <;> simp_all; omega

private theorem acyclicConv_placeBlock_eq {n d' S₁ S₂ N' : ℕ}
    (h x : Matrix (Fin n) (Fin d') ℝ) (i : Fin N') (j : Fin d')
    (hi1 : S₁ + S₂ ≤ i.1) (hi2 : i.1 < S₁ + S₂ + n) :
    acyclicConv (placeBlock S₁ N' h) (placeBlock S₂ N' x) i j =
      acyclicConv h x ⟨i.1 - (S₁ + S₂), by omega⟩ j := by
  have hzp : zeroPadMat (N' := n + 0) (D' := d') x = x := by
    ext a b; simp [zeroPadMat_apply, b.isLt]
  have h1 := acyclicConv_pb_in (s := 0) h x j hi1 hi2; rwa [hzp] at h1

private theorem evalLayerSeq_cast {N D ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂)
    (ls : Fin ℓ₂ → BaseConvLayer N D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalLayerSeq (fun i ↦ ls (Fin.cast h i)) u = evalLayerSeq ls u := by subst h; rfl

/-- Eight-layer `BaseConv` implementation of the 1-layer `remember` primitive when the filter `h`
has lag at most `s ≤ t` and `3 n + 3 (r + m₂) + 2 s + 2 t ≤ N'`. -/
theorem exists_baseConv_remember_oneLayer {r n m₂ s t N' d' : ℕ}
    (W : Matrix (Fin d') (Fin d') ℝ) (h : Matrix (Fin (n + s)) (Fin d') ℝ)
    (hh : ∀ (k : Fin (n + s)) (j : Fin d'), s < k.1 → h k j = 0)
    (b₁ b₂ : Matrix (Fin n) (Fin d') ℝ) (_hst : s ≤ t)
    (hN' : 3 * n + 3 * (r + m₂) + 2 * s + 2 * t ≤ N') :
    ∃ (ls : Fin 8 → BaseConvLayer N' d'),
      ∀ (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
        (v₂ : Matrix (Fin m₂) (Fin d') ℝ),
        shiftUp (2 * n + 2 * (r + m₂) + 3 * s)
          (evalLayerSeq ls (packRememberInput s N' v₁ x v₂)) =
          rememberMap N' (rememberOneLayerFn W h b₁ b₂) v₁ x v₂ := by
  let M₀ := r + n + s + m₂; let B₁ := M₀ + s; let B₂ := 2 * n + 2 * (r + m₂) + 3 * s
  have hM₀_eq : M₀ = r + n + s + m₂ := rfl
  have hB₁_eq : B₁ = M₀ + s := rfl
  have hB₂_eq : B₂ = 2 * M₀ + s := by dsimp [B₂, M₀]; ring
  let L₀ : BaseConvLayer N' d' := {
    W := W
    B₁ := placeBlock r N' b₁ + placeBlock (r + n) N' (onesMat s d') +
      placeBlock (B₁ + r) N' (onesMat n d') + placeBlock B₂ N' (onesMat r d') +
      placeBlock (B₂ + r + n + s) N' (onesMat m₂ d')
    H := rowIndicatorKernel N' d' B₁ + rowIndicatorKernel N' d' B₂
    B₂ := placeBlock r N' (onesMat (n + s) d') }
  let L₁ : BaseConvLayer N' d' := {
    W := 1, B₁ := placeBlock (B₂ + r) N' (onesMat (n + s) d'), H := placeBlock M₀ N' h
    B₂ := placeBlock r N' (onesMat (n + s) d') + placeBlock B₂ N' (onesMat r d') +
      placeBlock (B₂ + r + n + s) N' (onesMat m₂ d') +
      placeBlock (B₂ + r) N' (zeroPadMat (N' := n + s) (D' := d') b₂) }
  let L₂ : BaseConvLayer N' d' := {
    W := 1, B₁ := 0, H := rowIndicatorKernel N' d' B₂
    B₂ := placeBlock B₂ N' (onesMat r d') + placeBlock (B₂ + r + n + s) N' (onesMat m₂ d') }
  refine ⟨Fin.append ![L₀, L₁, L₂] (fun _ : Fin 5 ↦ identityBaseConvLayer N' d'), fun v₁ x v₂ ↦ ?_⟩
  rw [evalLayerSeq_append, evalLayerSeq_identity]
  let y₀ := packRememberInput s N' v₁ x v₂
  let g := zeroPadMat (N' := n + s) (D' := d') (x * W) + stackPadTopOne (s := s) b₁
  let z := acyclicConv h (zeroPadMat x) + zeroPadMat b₂
  let y₁ := L₀.eval y₀
  have hy₀_blk : y₀ = placeBlock 0 N' v₁ + placeBlock r N' x + placeBlock (r + n + s) N' v₂ :=
    packRememberInput_eq_placeBlock s N' v₁ x v₂
  have hy₁ : y₁ = placeBlock r N' g + placeBlock (B₁ + r) N' x +
      placeBlock B₂ N' v₁ + placeBlock (B₂ + r + n + s) N' v₂ := by
    let A₁ := placeBlock 0 N' (v₁ * W) + placeBlock (r + n + s) N' (v₂ * W)
    let A₂ := placeBlock r N' g + placeBlock (B₁ + r) N' (onesMat n d') +
      placeBlock B₂ N' (onesMat r d') + placeBlock (B₂ + r + n + s) N' (onesMat m₂ d')
    let B_d := placeBlock B₁ N' v₁ + placeBlock (B₁ + r + n + s) N' v₂ + placeBlock (B₂ + r) N' x
    let B_l := placeBlock r N' (onesMat (n + s) d') + placeBlock (B₁ + r) N' x +
      placeBlock B₂ N' v₁ + placeBlock (B₂ + r + n + s) N' v₂
    have hL₀W : y₀ * L₀.W + L₀.B₁ = A₁ + A₂ := by
      dsimp only [L₀, A₁, A₂, g]
      rw [hy₀_blk, Matrix.add_mul, Matrix.add_mul, placeBlock_mul, placeBlock_mul, placeBlock_mul,
        ← placeBlock_zeroPad_add_stackPadTopOne r N' (x * W) b₁, placeBlock_add]; ac_rfl
    have hL₀H : acyclicConv L₀.H y₀ + L₀.B₂ = B_d + B_l := by
      dsimp only [L₀, B_d, B_l]
      rw [acyclicConv_add_left, acyclicConv_rowIndicatorKernel, acyclicConv_rowIndicatorKernel,
        hy₀_blk, shiftDown_add_distrib, shiftDown_add_distrib, shiftDown_add_distrib,
        shiftDown_add_distrib, shiftDown_placeBlock, shiftDown_placeBlock, shiftDown_placeBlock,
        shiftDown_placeBlock, shiftDown_placeBlock, shiftDown_placeBlock, Nat.add_zero,
        Nat.add_zero, show B₁ + (r + n + s) = B₁ + r + n + s by omega,
        show B₂ + (r + n + s) = B₂ + r + n + s by omega]; ac_rfl
    have h1 : Matrix.hadamard A₁ (B_d + B_l) = 0 := by
      dsimp only [A₁, B_d, B_l]
      simp only [Matrix.add_hadamard, Matrix.hadamard_add]
      repeat rw [hadamard_placeBlock_disj (by omega)]
      simp
    have h2 : Matrix.hadamard A₂ B_d = 0 := by
      dsimp only [A₂, B_d]
      simp only [Matrix.add_hadamard, Matrix.hadamard_add]
      repeat rw [hadamard_placeBlock_disj (by omega)]
      simp
    dsimp only [y₁]; rw [BaseConvLayer.eval_def, hL₀W, hL₀H, Matrix.add_hadamard, h1, zero_add,
      Matrix.hadamard_add, h2, zero_add]
    rw [hadamard_4disj (by omega) (by omega) (by omega), hadamard_ones_right, hadamard_ones_left,
      hadamard_ones_left, hadamard_ones_left]
  let y₂ := L₁.eval y₁
  have hy₂_lt_M₀ : ∀ (i : Fin N') (j : Fin d'), i.1 < M₀ → y₂ i j = placeBlock r N' g i j := by
    intro i j hi
    have hconv0 : acyclicConv L₁.H y₁ i j = 0 := by
      rw [show L₁.H = placeBlock M₀ N' h from rfl, acyclicConv_apply, acyclicVecConv_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        change placeBlock M₀ N' h ⟨k.1, by have := k.isLt; omega⟩ j * _ = 0
        rw [pb_out (i := ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩)
          (.inl (by dsimp; omega)), zero_mul]
    dsimp only [y₂]; rw [BaseConvLayer.eval_apply, hconv0, zero_add]
    dsimp only [L₁]; rw [Matrix.mul_one, hy₁]
    simp only [Matrix.add_apply]
    simp only [pb_out (i := i) (M := n) (off := B₁ + r) (by omega),
      pb_out (i := i) (M := r) (off := B₂) (by omega),
      pb_out (i := i) (M := m₂) (off := B₂ + r + n + s) (by omega),
      pb_out (i := i) (M := n + s) (off := B₂ + r) (by omega), add_zero]
    by_cases h1 : r ≤ i.1 ∧ i.1 < r + (n + s)
    · rw [pb_in g h1.1 h1.2, pb_in (onesMat (n + s) d') h1.1 h1.2, onesMat,
        Matrix.of_apply, mul_one]
    · rw [pb_out (i := i) (M := n + s) (off := r) (by omega), zero_mul]
  have hy₂_mid : ∀ (i : Fin N') (j : Fin d'), B₂ ≤ i.1 → i.1 < B₂ + M₀ → y₂ i j =
      (placeBlock B₂ N' v₁ + placeBlock (B₂ + r) N' z +
        placeBlock (B₂ + r + n + s) N' v₂) i j := by
    intro i j hi1 hi2
    have hconv_g : acyclicConv (placeBlock M₀ N' h) (placeBlock r N' g) i j = 0 := by
      rw [acyclicConv_apply, acyclicVecConv_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      change placeBlock M₀ N' h
          ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩ j *
        placeBlock r N' g ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ j = 0
      by_cases h1 : M₀ ≤ k.1 ∧ k.1 < M₀ + (n + s)
      · by_cases h2 : r ≤ i.1 - k.1 ∧ i.1 - k.1 < r + (n + s)
        · rw [pb_in (i := ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩)
            h h1.1 h1.2, hh ⟨k.1 - M₀, by omega⟩ j (by dsimp; omega), zero_mul]
        · rw [pb_out (i := ⟨i.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) (u := g)
            (by dsimp; omega), mul_zero]
      · rw [pb_out (i := ⟨k.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩) (u := h)
          (by dsimp; omega), zero_mul]
    have hconv_x : acyclicConv (placeBlock M₀ N' h) (placeBlock (B₁ + r) N' x) i j =
        placeBlock (B₂ + r) N' (acyclicConv h (zeroPadMat x)) i j := by
      rw [acyclicConv_placeBlock_zeroPad h hh x, show M₀ + (B₁ + r) = B₂ + r by omega]
    dsimp only [y₂, L₁]
    rw [BaseConvLayer.eval_def, Matrix.hadamard_apply, Matrix.mul_one, hy₁, acyclicConv_add_right,
      acyclicConv_add_right, acyclicConv_add_right]
    simp only [Matrix.add_apply]; rw [hconv_g, hconv_x, acyclicConv_pb0 h v₁ i j (by omega),
      acyclicConv_pb0 h v₂ i j (by omega)]
    simp only [pb_out (i := i) (M := n + s) (off := r) (by omega),
      pb_out (i := i) (M := n) (off := B₁ + r) (by omega), zero_add, add_zero]
    by_cases hc : B₂ ≤ i.1 ∧ i.1 < B₂ + r
    · simp only [pb_in v₁ hc.1 hc.2, pb_in (onesMat r d') hc.1 hc.2,
        pb_out (i := i) (M := n + s) (off := B₂ + r) (by omega),
        pb_out (i := i) (M := m₂) (off := B₂ + r + n + s) (by omega)]
      simp [onesMat]
    · by_cases hd : B₂ + r ≤ i.1 ∧ i.1 < B₂ + r + (n + s)
      · simp only [pb_out (i := i) (M := r) (off := B₂) (by omega),
          pb_out (i := i) (M := m₂) (off := B₂ + r + n + s) (by omega),
          pb_in (onesMat (n + s) d') hd.1 hd.2,
          pb_in (acyclicConv h (zeroPadMat x)) hd.1 hd.2,
          pb_in (zeroPadMat (N' := n + s) (D' := d') b₂) hd.1 hd.2,
          pb_in z hd.1 hd.2]
        simp [onesMat, z, Matrix.add_apply]
      · by_cases he : B₂ + r + n + s ≤ i.1 ∧ i.1 < B₂ + r + n + s + m₂
        · simp only [pb_in v₂ he.1 he.2, pb_in (onesMat m₂ d') he.1 he.2,
            pb_out (i := i) (M := r) (off := B₂) (by omega),
            pb_out (i := i) (M := n + s) (off := B₂ + r) (by omega)]
          simp [onesMat]
        · exfalso; omega
  have hy₂_ge : ∀ (i : Fin N') (j : Fin d'), B₂ + M₀ ≤ i.1 → y₂ i j = 0 := by
    intro i j hi; dsimp only [y₂, L₁]
    rw [BaseConvLayer.eval_def, Matrix.hadamard_apply, Matrix.mul_one, hy₁]
    simp only [Matrix.add_apply]
    rw [pb_out (i := i) (M := n + s) (off := r) (by omega),
      pb_out (i := i) (M := n) (off := B₁ + r) (by omega),
      pb_out (i := i) (M := r) (off := B₂) (by omega),
      pb_out (i := i) (M := m₂) (off := B₂ + r + n + s) (by omega),
      pb_out (i := i) (M := n + s) (off := B₂ + r) (by omega)]
    ring
  rw [show evalLayerSeq ![L₀, L₁, L₂] (packRememberInput s N' v₁ x v₂) = L₂.eval y₂ from by
    rw [evalLayerSeq_succ, evalLayerSeq_succ, evalLayerSeq_succ, evalLayerSeq_zero]; rfl]
  ext i j; rw [shiftUp_apply, rememberMap_apply, packRememberOutput_apply]
  by_cases hlt : i.1 + B₂ < N'
  · rw [dite_eq_left hlt]; let i' : Fin N' := ⟨i.1 + B₂, hlt⟩; have hi' : i'.1 = i.1 + B₂ := rfl
    change L₂.eval y₂ i' j = _; dsimp only [L₂]
    rw [BaseConvLayer.eval_def, Matrix.hadamard_apply, Matrix.mul_one, add_zero]
    dsimp only; rw [acyclicConv_rowIndicatorKernel, Matrix.add_apply, Matrix.add_apply,
      shiftDown_apply, ite_eq_left (by omega : B₂ ≤ i'.1),
      show (⟨i'.1 - B₂, by omega⟩ : Fin N') = i from Fin.ext (by simp [hi'])]
    by_cases h1 : i.1 < r
    · rw [hy₂_mid i' j (by omega) (by omega), hy₂_lt_M₀ i j (by omega), dite_eq_left h1]
      simp only [Matrix.add_apply]
      rw [pb_in v₁ (by dsimp [i']; omega) (by dsimp [i']; omega),
        pb_out (i := i') (M := n + s) (off := B₂ + r) (by dsimp [i']; omega),
        pb_out (i := i') (M := m₂) (off := B₂ + r + n + s) (by dsimp [i']; omega),
        pb_out (i := i) (M := n + s) (off := r) (by omega),
        pb_in (onesMat r d') (by dsimp [i']; omega) (by dsimp [i']; omega),
        pb_out (i := i') (M := m₂) (off := B₂ + r + n + s) (by dsimp [i']; omega), onesMat,
        Matrix.of_apply]
      simp [hi']
    · by_cases h2 : i.1 < r + (n + s)
      · rw [hy₂_mid i' j (by omega) (by omega),
          hy₂_lt_M₀ i j (by omega),
          dite_eq_right h1, dite_eq_left h2, rememberOneLayerFn_apply]
        simp only [Matrix.add_apply]
        rw [pb_out (i := i') (M := r) (off := B₂) (by dsimp [i']; omega),
          pb_in z (by dsimp [i']; omega) (by dsimp [i']; omega),
          pb_out (i := i') (M := m₂) (off := B₂ + r + n + s) (by dsimp [i']; omega),
          pb_in g (by omega) (by omega),
          pb_out (i := i') (M := r) (by dsimp [i']; omega),
          pb_out (i := i') (M := m₂) (off := B₂ + r + n + s) (by dsimp [i']; omega),
          show (⟨i'.1 - (B₂ + r), by omega⟩ : Fin (n + s)) = ⟨i.1 - r, by omega⟩ from
            Fin.ext (by dsimp [i']; omega)]
        dsimp only [g, z]; simp only [Matrix.add_apply]; ring
      · by_cases h3 : i.1 < r + (n + s) + m₂
        · rw [hy₂_mid i' j (by omega) (by omega),
            hy₂_lt_M₀ i j (by omega),
            dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
          simp only [Matrix.add_apply]
          rw [pb_out (i := i') (M := r) (off := B₂) (by dsimp [i']; omega),
            pb_out (i := i') (M := n + s) (off := B₂ + r) (by dsimp [i']; omega),
            pb_in v₂ (by dsimp [i']; omega) (by dsimp [i']; omega),
            pb_out (i := i) (M := n + s) (off := r) (by omega),
            pb_out (i := i') (M := r) (off := B₂) (by dsimp [i']; omega),
            pb_in (onesMat m₂ d') (by dsimp [i']; omega) (by dsimp [i']; omega),
            show (⟨i'.1 - (B₂ + r + n + s), by omega⟩ : Fin m₂) =
              ⟨i.1 - (r + (n + s)), by omega⟩ from Fin.ext (by dsimp [i']; omega)]
          simp [onesMat]
        · rw [hy₂_ge i' j (by dsimp [i']; omega), zero_mul, dite_eq_right h1, dite_eq_right h2,
            dite_eq_right h3]
  · rw [dite_eq_right hlt, dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]

private def remL0 (r n m₂ N' d' P : ℕ) (L : BaseConvLayer n d') : BaseConvLayer N' d' :=
  let M₀ := r + n + m₂; let B₁ := M₀ + n; let S_H := 2 * M₀ + n; let B₂ := S_H + B₁
  { W := L.W
    B₁ := placeBlock (P + r) N' L.B₁ + placeBlock (P + B₁ + r) N' (onesMat n d') +
      placeBlock (P + B₂) N' (onesMat r d') +
      placeBlock (P + B₂ + M₀ + r + n) N' (onesMat m₂ d')
    H := rowIndicatorKernel N' d' B₁ + rowIndicatorKernel N' d' B₂ +
      rowIndicatorKernel N' d' (B₂ + M₀)
    B₂ := placeBlock (P + r) N' (onesMat n d') }

private def remL1 (r n m₂ N' d' P : ℕ) (L : BaseConvLayer n d') : BaseConvLayer N' d' :=
  let M₀ := r + n + m₂; let B₁ := M₀ + n; let S_H := 2 * M₀ + n; let B₂ := S_H + B₁
  { W := 1, B₁ := placeBlock (P + B₂ + r) N' (onesMat n d'), H := placeBlock S_H N' L.H
    B₂ := placeBlock (P + r) N' (onesMat n d') + placeBlock (P + B₂) N' (onesMat r d') +
      placeBlock (P + B₂ + M₀ + r + n) N' (onesMat m₂ d') + placeBlock (P + B₂ + r) N' L.B₂ }

private def remL2 (r n m₂ N' d' P : ℕ) : BaseConvLayer N' d' :=
  let M₀ := r + n + m₂; let B₁ := M₀ + n; let S_H := 2 * M₀ + n; let B₂ := S_H + B₁
  { W := 1, B₁ := 0, H := rowIndicatorKernel N' d' B₂
    B₂ := placeBlock (P + B₂) N' (onesMat r d') +
      placeBlock (P + B₂ + M₀ + r + n) N' (onesMat m₂ d') }

private def remL3 (r n m₂ N' d' P : ℕ) : BaseConvLayer N' d' :=
  let M₀ := r + n + m₂; let B₁ := M₀ + n; let S_H := 2 * M₀ + n; let B₂ := S_H + B₁
  { W := 0, B₁ := placeBlock (P + (B₂ + 2 * M₀)) N' (onesMat M₀ d')
    H := rowIndicatorKernel N' d' (2 * M₀) + rowIndicatorKernel N' d' M₀, B₂ := 0 }

private def rememberStepLayers (r : ℕ) {n : ℕ} (m₂ N' : ℕ) {d' : ℕ} (P : ℕ)
    (L : BaseConvLayer n d') : Fin 4 → BaseConvLayer N' d'
  | ⟨0, _⟩ => remL0 r n m₂ N' d' P L
  | ⟨1, _⟩ => remL1 r n m₂ N' d' P L
  | ⟨2, _⟩ => remL2 r n m₂ N' d' P
  | ⟨3, _⟩ => remL3 r n m₂ N' d' P

private theorem rememberStep_L0_eval {r n m₂ N' d' : ℕ} (P : ℕ) (L : BaseConvLayer n d')
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂; let B₁ := M₀ + n; let S_H := 2 * M₀ + n; let B₂ := S_H + B₁
    (remL0 r n m₂ N' d' P L).eval
        (placeBlock P N' v₁ + placeBlock (P + r) N' x + placeBlock (P + r + n) N' v₂) =
      placeBlock (P + r) N' (x * L.W + L.B₁) + placeBlock (P + B₁ + r) N' x +
        placeBlock (P + B₂) N' v₁ + placeBlock (P + B₂ + M₀ + r + n) N' v₂ := by
  intro M₀ B₁ S_H B₂
  have hM₀ : M₀ = r + n + m₂ := rfl; have hB₁ : B₁ = M₀ + n := rfl
  have hS_H : S_H = 2 * M₀ + n := rfl; have hB₂ : B₂ = S_H + B₁ := rfl
  let y₀ := placeBlock P N' v₁ + placeBlock (P + r) N' x + placeBlock (P + r + n) N' v₂
  let g := x * L.W + L.B₁
  let A₁ := placeBlock P N' (v₁ * L.W) + placeBlock (P + r + n) N' (v₂ * L.W)
  let A₂ := placeBlock (P + r) N' g + placeBlock (P + B₁ + r) N' (onesMat n d') +
    placeBlock (P + B₂) N' (onesMat r d') + placeBlock (P + B₂ + M₀ + r + n) N' (onesMat m₂ d')
  let B_d := placeBlock (P + B₁) N' v₁ + placeBlock (P + B₁ + r + n) N' v₂ +
    placeBlock (P + B₂ + r) N' x + placeBlock (P + B₂ + r + n) N' v₂ +
    placeBlock (P + B₂ + M₀) N' v₁ + placeBlock (P + B₂ + M₀ + r) N' x
  let B_l := placeBlock (P + r) N' (onesMat n d') + placeBlock (P + B₁ + r) N' x +
    placeBlock (P + B₂) N' v₁ + placeBlock (P + B₂ + M₀ + r + n) N' v₂
  have hW : y₀ * L.W + (remL0 r n m₂ N' d' P L).B₁ = A₁ + A₂ := by
    rw [show (remL0 r n m₂ N' d' P L).B₁ =
        placeBlock (P + r) N' L.B₁ + placeBlock (P + B₁ + r) N' (onesMat n d') +
          placeBlock (P + B₂) N' (onesMat r d') +
          placeBlock (P + B₂ + M₀ + r + n) N' (onesMat m₂ d') from rfl]
    dsimp only [y₀, g, A₁, A₂]
    rw [Matrix.add_mul, Matrix.add_mul, placeBlock_mul, placeBlock_mul, placeBlock_mul,
      placeBlock_add]; ac_rfl
  have hH : acyclicConv (remL0 r n m₂ N' d' P L).H y₀ + (remL0 r n m₂ N' d' P L).B₂ =
      B_d + B_l := by
    dsimp only [remL0, B_d, B_l]
    rw [acyclicConv_add_left, acyclicConv_add_left, acyclicConv_rowIndicatorKernel,
      acyclicConv_rowIndicatorKernel, acyclicConv_rowIndicatorKernel,
      show y₀ = placeBlock P N' (pack3Mat v₁ x v₂) from (placeBlock_pack3Mat v₁ x v₂).symm,
      shiftDown_placeBlock, shiftDown_placeBlock, shiftDown_placeBlock,
      show B₁ + P = P + B₁ by ring, show B₂ + P = P + B₂ by ring,
      show B₂ + M₀ + P = P + B₂ + M₀ by ring, placeBlock_pack3Mat, placeBlock_pack3Mat,
      placeBlock_pack3Mat]; ac_rfl
  have h1 : Matrix.hadamard A₁ (B_d + B_l) = 0 := by
    dsimp only [A₁, B_d, B_l]
    simp only [Matrix.add_hadamard, Matrix.hadamard_add]
    repeat rw [hadamard_placeBlock_disj (by omega)]
    simp
  have h2 : Matrix.hadamard A₂ B_d = 0 := by
    dsimp only [A₂, B_d]
    simp only [Matrix.add_hadamard, Matrix.hadamard_add]
    repeat rw [hadamard_placeBlock_disj (by omega)]
    simp
  rw [BaseConvLayer.eval_def, show (remL0 r n m₂ N' d' P L).W = L.W from rfl, hW, hH,
    Matrix.add_hadamard, h1, zero_add, Matrix.hadamard_add, h2, zero_add]
  rw [hadamard_4disj (by omega) (by omega) (by omega), hadamard_ones_right, hadamard_ones_left,
    hadamard_ones_left, hadamard_ones_left]

private theorem rememberStep_L1_eval {r n m₂ N' d' : ℕ} (P : ℕ) (L : BaseConvLayer n d')
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (g x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂; let B₁ := M₀ + n; let S_H := 2 * M₀ + n; let B₂ := S_H + B₁
    (remL1 r n m₂ N' d' P L).eval
        (placeBlock (P + r) N' g + placeBlock (P + B₁ + r) N' x +
          placeBlock (P + B₂) N' v₁ + placeBlock (P + B₂ + M₀ + r + n) N' v₂) =
      placeBlock (P + r) N' g + placeBlock (P + B₂) N' v₁ +
        placeBlock (P + B₂ + r) N' (acyclicConv L.H x + L.B₂) +
        placeBlock (P + B₂ + M₀ + r + n) N' v₂ := by
  intro M₀ B₁ S_H B₂
  have hM₀ : M₀ = r + n + m₂ := rfl; have hB₁ : B₁ = M₀ + n := rfl
  have hS_H : S_H = 2 * M₀ + n := rfl; have hB₂ : B₂ = S_H + B₁ := rfl
  have hW_eq : (remL1 r n m₂ N' d' P L).W = 1 := rfl
  have hB1_eq : (remL1 r n m₂ N' d' P L).B₁ = placeBlock (P + B₂ + r) N' (onesMat n d') := rfl
  have hH_eq : (remL1 r n m₂ N' d' P L).H = placeBlock S_H N' L.H := rfl
  have hB2_eq : (remL1 r n m₂ N' d' P L).B₂ =
      placeBlock (P + r) N' (onesMat n d') + placeBlock (P + B₂) N' (onesMat r d') +
        placeBlock (P + B₂ + M₀ + r + n) N' (onesMat m₂ d') +
        placeBlock (P + B₂ + r) N' L.B₂ := rfl
  ext i j
  rw [BaseConvLayer.eval_def, Matrix.hadamard_apply, hW_eq, hB1_eq, hH_eq, hB2_eq, Matrix.mul_one,
    acyclicConv_add_right, acyclicConv_add_right, acyclicConv_add_right]
  simp only [Matrix.add_apply]; have hS_x : S_H + (P + B₁ + r) = P + B₂ + r := by omega
  by_cases h3 : P + B₂ + r ≤ i.1 ∧ i.1 < P + B₂ + r + n
  · rw [acyclicConv_pb0 L.H g i j (by omega),
      acyclicConv_placeBlock_eq L.H x i j (by rw [hS_x]; exact h3.1) (by rw [hS_x]; exact h3.2),
      acyclicConv_pb0 L.H v₁ i j (by omega), acyclicConv_pb0 L.H v₂ i j (by omega)]
    simp only [pb_out (i := i) (M := n) (off := P + r) (by omega),
      pb_out (i := i) (M := n) (off := P + B₁ + r) (by omega),
      pb_out (i := i) (M := r) (off := P + B₂) (by omega),
      pb_out (i := i) (M := m₂) (off := P + B₂ + M₀ + r + n) (by omega),
      pb_in (onesMat n d') h3.1 h3.2, pb_in L.B₂ h3.1 h3.2,
      pb_in (acyclicConv L.H x + L.B₂) h3.1 h3.2]
    simp [onesMat, hS_x]
  · by_cases h1 : P + r ≤ i.1 ∧ i.1 < P + r + n
    · rw [acyclicConv_pb0 L.H g i j (by omega), acyclicConv_pb0 L.H x i j (by rw [hS_x]; omega),
        acyclicConv_pb0 L.H v₁ i j (by omega), acyclicConv_pb0 L.H v₂ i j (by omega)]
      simp only [pb_in g h1.1 h1.2, pb_in (onesMat n d') h1.1 h1.2,
        pb_out (i := i) (M := n) (off := P + B₁ + r) (by omega),
        pb_out (i := i) (M := r) (off := P + B₂) (by omega),
        pb_out (i := i) (M := m₂) (off := P + B₂ + M₀ + r + n) (by omega),
        pb_out (i := i) (M := n) (off := P + B₂ + r) (by omega)]
      simp [onesMat]
    · by_cases h2 : P + B₂ ≤ i.1 ∧ i.1 < P + B₂ + r
      · rw [acyclicConv_pb0 L.H g i j (by omega), acyclicConv_pb0 L.H x i j (by rw [hS_x]; omega),
          acyclicConv_pb0 L.H v₁ i j (by omega), acyclicConv_pb0 L.H v₂ i j (by omega)]
        simp only [pb_in v₁ h2.1 h2.2, pb_in (onesMat r d') h2.1 h2.2,
          pb_out (i := i) (M := n) (off := P + r) (by omega),
          pb_out (i := i) (M := n) (off := P + B₁ + r) (by omega),
          pb_out (i := i) (M := m₂) (off := P + B₂ + M₀ + r + n) (by omega),
          pb_out (i := i) (M := n) (off := P + B₂ + r) (by omega)]
        simp [onesMat]
      · by_cases h4 : P + B₂ + M₀ + r + n ≤ i.1 ∧ i.1 < P + B₂ + M₀ + r + n + m₂
        · rw [acyclicConv_pb0 L.H g i j (by omega),
            acyclicConv_pb0 L.H x i j (by rw [hS_x]; omega),
            acyclicConv_pb0 L.H v₁ i j (by omega), acyclicConv_pb0 L.H v₂ i j (by omega)]
          simp only [pb_in v₂ h4.1 h4.2, pb_in (onesMat m₂ d') h4.1 h4.2,
            pb_out (i := i) (M := n) (off := P + r) (by omega),
            pb_out (i := i) (M := n) (off := P + B₁ + r) (by omega),
            pb_out (i := i) (M := r) (off := P + B₂) (by omega),
            pb_out (i := i) (M := n) (off := P + B₂ + r) (by omega)]
          simp [onesMat]
        · simp only [pb_out (i := i) (M := n) (off := P + r) (by omega),
            pb_out (i := i) (M := r) (off := P + B₂) (by omega),
            pb_out (i := i) (M := m₂) (off := P + B₂ + M₀ + r + n) (by omega),
            pb_out (i := i) (M := n) (off := P + B₂ + r) (by omega), zero_add, add_zero]
          by_cases hx : P + B₁ + r ≤ i.1 ∧ i.1 < P + B₁ + r + n
          · rw [acyclicConv_pb0 L.H g i j (by omega),
              acyclicConv_pb0 L.H x i j (by rw [hS_x]; omega),
              acyclicConv_pb0 L.H v₁ i j (by omega), acyclicConv_pb0 L.H v₂ i j (by omega)]
            ring
          · rw [pb_out (i := i) (M := n) (off := P + B₁ + r) (by omega)]; ring

private theorem rememberStep_L2_eval {r n m₂ N' d' : ℕ} (P : ℕ) (L : BaseConvLayer n d')
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂; let B₁ := M₀ + n; let S_H := 2 * M₀ + n; let B₂ := S_H + B₁
    let g := x * L.W + L.B₁; let z := acyclicConv L.H x + L.B₂
    (remL2 r n m₂ N' d' P).eval
        (placeBlock (P + r) N' g + placeBlock (P + B₂) N' v₁ +
          placeBlock (P + B₂ + r) N' z + placeBlock (P + B₂ + M₀ + r + n) N' v₂) =
      placeBlock (P + B₂) N' v₁ + placeBlock (P + B₂ + r) N' (L.eval x) +
        placeBlock (P + B₂ + M₀ + r + n) N' v₂ := by
  intro M₀ B₁ S_H B₂ g z
  let A_d := placeBlock (P + r) N' g
  let A_l := placeBlock (P + B₂) N' v₁ + placeBlock (P + B₂ + r) N' z +
    placeBlock (P + B₂ + M₀ + r + n) N' v₂
  let B_d := placeBlock (P + B₂ + B₂) N' v₁ + placeBlock (P + B₂ + B₂ + r) N' z +
    placeBlock (P + B₂ + B₂ + M₀ + r + n) N' v₂
  let B_l := placeBlock (P + B₂) N' (onesMat r d') + placeBlock (P + B₂ + r) N' g +
    placeBlock (P + B₂ + M₀ + r + n) N' (onesMat m₂ d')
  have h1 : Matrix.hadamard A_d (B_d + B_l) = 0 := by
    rw [Matrix.hadamard_add, Matrix.hadamard_add, Matrix.hadamard_add, Matrix.hadamard_add,
      Matrix.hadamard_add, hadamard_placeBlock_disj (Or.inl (by omega)),
      hadamard_placeBlock_disj (Or.inl (by omega)), hadamard_placeBlock_disj (Or.inl (by omega)),
      hadamard_placeBlock_disj (Or.inl (by omega)), hadamard_placeBlock_disj (Or.inl (by omega)),
      hadamard_placeBlock_disj (Or.inl (by omega))]; simp
  have h2 : Matrix.hadamard A_l B_d = 0 := by
    rw [Matrix.add_hadamard, Matrix.add_hadamard, Matrix.hadamard_add, Matrix.hadamard_add,
      Matrix.hadamard_add, Matrix.hadamard_add, Matrix.hadamard_add, Matrix.hadamard_add,
      hadamard_placeBlock_disj (Or.inl (by omega)), hadamard_placeBlock_disj (Or.inl (by omega)),
      hadamard_placeBlock_disj (Or.inl (by omega)), hadamard_placeBlock_disj (Or.inl (by omega)),
      hadamard_placeBlock_disj (Or.inl (by omega)), hadamard_placeBlock_disj (Or.inl (by omega)),
      hadamard_placeBlock_disj (Or.inl (by omega)), hadamard_placeBlock_disj (Or.inl (by omega)),
      hadamard_placeBlock_disj (Or.inl (by omega))]; simp
  rw [BaseConvLayer.eval_def]; dsimp only [remL2]
  rw [Matrix.mul_one, add_zero, acyclicConv_rowIndicatorKernel, shiftDown_add_distrib,
    shiftDown_add_distrib, shiftDown_add_distrib, shiftDown_placeBlock, shiftDown_placeBlock,
    shiftDown_placeBlock, shiftDown_placeBlock, show B₂ + (P + r) = P + B₂ + r by ring,
    show B₂ + (P + B₂) = P + B₂ + B₂ by ring, show B₂ + (P + B₂ + r) = P + B₂ + B₂ + r by ring,
    show B₂ + (P + B₂ + M₀ + r + n) = P + B₂ + B₂ + M₀ + r + n by ring,
    show placeBlock (P + r) N' g + placeBlock (P + B₂) N' v₁ + placeBlock (P + B₂ + r) N' z +
      placeBlock (P + B₂ + M₀ + r + n) N' v₂ = A_d + A_l by dsimp only [A_d, A_l]; ac_rfl,
    show placeBlock (P + B₂ + r) N' g + placeBlock (P + B₂ + B₂) N' v₁ +
      placeBlock (P + B₂ + B₂ + r) N' z + placeBlock (P + B₂ + B₂ + M₀ + r + n) N' v₂ +
      (placeBlock (P + B₂) N' (onesMat r d') +
        placeBlock (P + B₂ + M₀ + r + n) N' (onesMat m₂ d')) = B_d + B_l by
      dsimp only [B_d, B_l]; ac_rfl,
    Matrix.add_hadamard, h1, zero_add, Matrix.hadamard_add, h2, zero_add,
    hadamard_3disj (by omega) (by omega), hadamard_ones_right, hadamard_ones_right]
  congr 1; congr 1; rw [show Matrix.hadamard z g = L.eval x by
    rw [BaseConvLayer.eval_def]; dsimp only [g, z]; exact Matrix.hadamard_comm _ _]

private theorem rememberStep_L3_eval {r n m₂ N' d' : ℕ} (P : ℕ)
    (v₁ : Matrix (Fin r) (Fin d') ℝ) (fx : Matrix (Fin n) (Fin d') ℝ)
    (v₂ : Matrix (Fin m₂) (Fin d') ℝ) :
    let M₀ := r + n + m₂; let B₁ := M₀ + n; let S_H := 2 * M₀ + n; let B₂ := S_H + B₁
    let stride := 5 * (r + n + m₂) + 2 * n
    (remL3 r n m₂ N' d' P).eval
        (placeBlock (P + B₂) N' v₁ + placeBlock (P + B₂ + r) N' fx +
          placeBlock (P + B₂ + M₀ + r + n) N' v₂) =
      placeBlock (P + stride) N' v₁ + placeBlock (P + stride + r) N' fx +
        placeBlock (P + stride + r + n) N' v₂ := by
  intro M₀ B₁ S_H B₂ stride
  let P' := B₂ + 2 * M₀; have hP'_eq : P' = stride := by dsimp [P', B₂, S_H, B₁, M₀, stride]; ring
  rw [BaseConvLayer.eval_def]; dsimp only [remL3]
  rw [Matrix.mul_zero, zero_add, add_zero, acyclicConv_add_left,
    acyclicConv_rowIndicatorKernel, acyclicConv_rowIndicatorKernel, shiftDown_add_distrib,
    shiftDown_add_distrib, shiftDown_add_distrib, shiftDown_add_distrib, shiftDown_placeBlock,
    shiftDown_placeBlock, shiftDown_placeBlock, shiftDown_placeBlock, shiftDown_placeBlock,
    shiftDown_placeBlock, show 2 * M₀ + (P + B₂) = P + P' by dsimp [P', B₂, S_H, B₁]; ring,
    show 2 * M₀ + (P + B₂ + r) = P + P' + r by dsimp [P', B₂, S_H, B₁]; ring,
    show 2 * M₀ + (P + B₂ + M₀ + r + n) = P + P' + M₀ + r + n by dsimp [P', B₂, S_H, B₁]; ring,
    show M₀ + (P + B₂) = P + B₂ + M₀ by ring, show M₀ + (P + B₂ + r) = P + B₂ + M₀ + r by ring,
    show M₀ + (P + B₂ + M₀ + r + n) = P + P' + r + n by dsimp [P', B₂, S_H, B₁]; ring,
    show placeBlock (P + P') N' v₁ + placeBlock (P + P' + r) N' fx +
      placeBlock (P + P' + M₀ + r + n) N' v₂ +
      (placeBlock (P + B₂ + M₀) N' v₁ + placeBlock (P + B₂ + M₀ + r) N' fx +
        placeBlock (P + P' + r + n) N' v₂) =
      placeBlock (P + P') N' (pack3Mat v₁ fx v₂) + (placeBlock (P + P' + M₀ + r + n) N' v₂ +
        placeBlock (P + B₂ + M₀) N' v₁ + placeBlock (P + B₂ + M₀ + r) N' fx) by
      rw [placeBlock_pack3Mat]; abel,
    Matrix.hadamard_add, Matrix.hadamard_add, Matrix.hadamard_add, hadamard_placeBlock_ones_left,
    hadamard_placeBlock_disj (Or.inl (by dsimp [M₀]; omega)),
    hadamard_placeBlock_disj (Or.inr (by dsimp [P', B₂, S_H, B₁, M₀]; omega)),
    hadamard_placeBlock_disj (Or.inr (by dsimp [P', B₂, S_H, B₁, M₀]; omega)),
    add_zero, add_zero, add_zero,
    show P + (2 * (r + n + m₂) + n + (r + n + m₂ + n) + 2 * (r + n + m₂)) = P + stride by
      dsimp [stride]; ring,
    placeBlock_pack3Mat]

private theorem exists_baseConv_remember_extended_aux {r n m₂ N' d' : ℕ} :
    ∀ (L P : ℕ) (fs : Fin L → BaseConvLayer n d'),
      ∃ (ls : Fin (4 * L) → BaseConvLayer N' d'),
        ∀ (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
          (v₂ : Matrix (Fin m₂) (Fin d') ℝ),
          evalLayerSeq ls
              (placeBlock P N' v₁ + placeBlock (P + r) N' x + placeBlock (P + r + n) N' v₂) =
            placeBlock (P + (5 * (r + n + m₂) + 2 * n) * L) N' v₁ +
              placeBlock (P + (5 * (r + n + m₂) + 2 * n) * L + r) N' (evalLayerSeq fs x) +
              placeBlock (P + (5 * (r + n + m₂) + 2 * n) * L + r + n) N' v₂
  | 0, P, fs => ⟨Fin.elim0, fun v₁ x v₂ ↦ by simp [evalLayerSeq_zero]⟩
  | L + 1, P, fs => by
      let stride := 5 * (r + n + m₂) + 2 * n
      obtain ⟨ls_tail, hls_tail⟩ := exists_baseConv_remember_extended_aux
        (r := r) (m₂ := m₂) (N' := N') L (P + stride) (fun i ↦ fs i.succ)
      let step := rememberStepLayers r m₂ N' P (fs 0)
      refine ⟨fun i ↦ Fin.append step ls_tail (Fin.cast (by ring) i), fun v₁ x v₂ ↦ ?_⟩
      have hstep : evalLayerSeq step
          (placeBlock P N' v₁ + placeBlock (P + r) N' x + placeBlock (P + r + n) N' v₂) =
          placeBlock (P + stride) N' v₁ + placeBlock (P + stride + r) N' ((fs 0).eval x) +
            placeBlock (P + stride + r + n) N' v₂ := by
        rw [evalLayerSeq_succ, evalLayerSeq_succ, evalLayerSeq_succ, evalLayerSeq_succ,
          evalLayerSeq_zero]
        change (remL3 r n m₂ N' d' P).eval ((remL2 r n m₂ N' d' P).eval
          ((remL1 r n m₂ N' d' P (fs 0)).eval ((remL0 r n m₂ N' d' P (fs 0)).eval _))) = _
        rw [rememberStep_L0_eval, rememberStep_L1_eval, rememberStep_L2_eval, rememberStep_L3_eval]
      rw [evalLayerSeq_cast (by ring), evalLayerSeq_append, hstep,
        hls_tail v₁ ((fs 0).eval x) v₂, ← evalLayerSeq_succ,
        show P + stride + stride * L = P + stride * (L + 1) by ring]

/-- `4 * L`-layer `BaseConv` implementation of the extended `remember` primitive for an `L`-layer
`BaseConv` subnetwork `evalLayerSeq fs` (`cor:remember:extended`). -/
theorem exists_baseConv_remember_extended {r n m₂ L N' d' : ℕ}
    (fs : Fin L → BaseConvLayer n d')
    (hN' : (5 * (r + n + m₂) + 2 * n) * L + (r + n + m₂) ≤ N') :
    ∃ (ls : Fin (4 * L) → BaseConvLayer N' d'),
      ∀ (v₁ : Matrix (Fin r) (Fin d') ℝ) (x : Matrix (Fin n) (Fin d') ℝ)
        (v₂ : Matrix (Fin m₂) (Fin d') ℝ),
        shiftUp ((5 * (r + n + m₂) + 2 * n) * L)
          (evalLayerSeq ls (packRememberInput 0 N' v₁ x v₂)) =
          rememberMap N' (s := 0) (evalLayerSeq fs) v₁ x v₂ := by
  let stride := 5 * (r + n + m₂) + 2 * n
  obtain ⟨ls, hls⟩ := exists_baseConv_remember_extended_aux (r := r) (m₂ := m₂) L 0 fs
  refine ⟨ls, fun v₁ x v₂ ↦ ?_⟩
  rw [packRememberInput_eq_placeBlock, Nat.add_zero]
  have h1 := hls v₁ x v₂; simp only [Nat.zero_add] at h1
  rw [h1, shiftUp_add_distrib, shiftUp_add_distrib,
    shiftUp_placeBlock_of_le (by omega) le_rfl, shiftUp_placeBlock_of_le (by omega) (by omega),
    shiftUp_placeBlock_of_le (by omega) (by omega), Nat.sub_self, Nat.add_sub_cancel_left,
    show stride * L + r + n - stride * L = r + n by omega, rememberMap_def,
    packRememberOutput_eq_placeBlock]; rfl

/-! ### 3. Single-Layer BaseConv Parameter and Runtime Bounds -/

private theorem two_pow_succ_eq (r : ℕ) : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
private theorem sum_fin_eq_of_val {n : ℕ} (k₀ : ℕ) (hk : k₀ < n) (f : Fin n → ℝ)
    (h0 : ∀ k : Fin n, k.1 ≠ k₀ → f k = 0) : (∑ k : Fin n, f k) = f ⟨k₀, hk⟩ :=
  Finset.sum_eq_single ⟨k₀, hk⟩ (fun k _ hne ↦ h0 k fun h ↦ hne (Fin.ext h))
    fun hm ↦ (hm (Finset.mem_univ _)).elim

/-- Recursive butterfly decomposition of a `2^r × 2^r` butterfly matrix (`def:bmatrix`). -/
inductive ButterflyDecomp : ℕ → Type where
  | base (c : ℝ) : ButterflyDecomp 0
  | step {r : ℕ} (d₁ d₂ d₃ d₄ : Fin (2 ^ r) → ℝ) (left right : ButterflyDecomp r) :
      ButterflyDecomp (r + 1)

/-- The `2^r × 2^r` matrix represented by a `ButterflyDecomp r`. -/
def ButterflyDecomp.toMatrix : {r : ℕ} → ButterflyDecomp r →
    Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ
  | 0, .base c => Matrix.of fun _ _ ↦ c
  | _ + 1, .step d₁ d₂ d₃ d₄ left right =>
      dyadicButterflyFactor d₁ d₂ d₃ d₄ * dyadicBlockDiag left.toMatrix right.toMatrix

/-- Number of scalar parameters stored in a `ButterflyDecomp r`. -/
def ButterflyDecomp.paramCount : {r : ℕ} → ButterflyDecomp r → ℕ
  | 0, .base _ => 1
  | r + 1, .step _ _ _ _ left right => 4 * 2 ^ r + left.paramCount + right.paramCount

/-- Exact parameter count `(2 * r + 1) * 2 ^ r` for any `ButterflyDecomp r`. -/
theorem ButterflyDecomp.paramCount_eq {r : ℕ} (T : ButterflyDecomp r) :
    T.paramCount = (2 * r + 1) * 2 ^ r := by
  induction T with
  | base _ => norm_num [paramCount]
  | step _ _ _ _ _ _ ihL ihR => simp only [paramCount, ihL, ihR, pow_succ]; ring

private def joinHalves {r : ℕ} (v₁ v₂ : Fin (2 ^ r) → ℝ) : Fin (2 ^ (r + 1)) → ℝ :=
  fun i ↦ if hi : i.1 < 2 ^ r then v₁ ⟨i.1, hi⟩ else v₂ ⟨i.1 - 2 ^ r,
    Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (Nat.lt_of_lt_of_eq i.isLt (two_pow_succ_eq r))⟩
private def halfLo {r : ℕ} (v : Fin (2 ^ (r + 1)) → ℝ) : Fin (2 ^ r) → ℝ := fun i ↦ v ⟨i.1,
  Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)) (two_pow_succ_eq r).symm⟩
private def halfHi {r : ℕ} (v : Fin (2 ^ (r + 1)) → ℝ) : Fin (2 ^ r) → ℝ := fun i ↦ v ⟨i.1 + 2 ^ r,
  Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt (2 ^ r)) (two_pow_succ_eq r).symm⟩

/-- Fast butterfly matrix-vector product `T.toMatrix *ᵥ v` in `O(r 2^r)` operations. -/
def ButterflyDecomp.mulVec : {r : ℕ} → ButterflyDecomp r → (Fin (2 ^ r) → ℝ) → (Fin (2 ^ r) → ℝ)
  | 0, .base c, v => fun _ ↦ c * v 0
  | _ + 1, .step d₁ d₂ d₃ d₄ left right, v =>
      let wL := left.mulVec (halfLo v); let wR := right.mulVec (halfHi v)
      joinHalves (fun i ↦ d₁ i * wL i + d₂ i * wR i) (fun i ↦ d₃ i * wL i + d₄ i * wR i)

/-- Fast butterfly transpose matrix-vector product `T.toMatrixᵀ *ᵥ v` in `O(r 2^r)` ops. -/
def ButterflyDecomp.mulVecT : {r : ℕ} → ButterflyDecomp r → (Fin (2 ^ r) → ℝ) → (Fin (2 ^ r) → ℝ)
  | 0, .base c, v => fun _ ↦ c * v 0
  | _ + 1, .step d₁ d₂ d₃ d₄ left right, v =>
      let vL := halfLo v; let vR := halfHi v
      joinHalves (left.mulVecT fun i ↦ d₁ i * vL i + d₃ i * vR i)
        (right.mulVecT fun i ↦ d₂ i * vL i + d₄ i * vR i)

/-- Number of scalar arithmetic operations executed by `ButterflyDecomp.mulVec` / `mulVecT`. -/
def ButterflyDecomp.mulVecOps : {r : ℕ} → ButterflyDecomp r → ℕ
  | 0, .base _ => 1
  | r + 1, .step _ _ _ _ left right => 6 * 2 ^ r + left.mulVecOps + right.mulVecOps

/-- Exact operation count `(3 * r + 1) * 2 ^ r` for any `ButterflyDecomp r`. -/
theorem ButterflyDecomp.mulVecOps_eq {r : ℕ} (T : ButterflyDecomp r) :
    T.mulVecOps = (3 * r + 1) * 2 ^ r := by
  induction T with
  | base _ => norm_num [mulVecOps]
  | step _ _ _ _ _ _ ihL ihR => simp only [mulVecOps, ihL, ihR, pow_succ]; ring

private theorem sum_fin_pow_succ {r : ℕ} (f : Fin (2 ^ (r + 1)) → ℝ) :
    (∑ k : Fin (2 ^ (r + 1)), f k) =
      (∑ k : Fin (2 ^ r), f ⟨k.1, Nat.lt_of_lt_of_eq
        (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)) (two_pow_succ_eq r).symm⟩) +
      (∑ k : Fin (2 ^ r), f ⟨k.1 + 2 ^ r,
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_right k.isLt (2 ^ r)) (two_pow_succ_eq r).symm⟩) := by
  let e : Fin (2 ^ r + 2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
    (Fin.castOrderIso (two_pow_succ_eq r).symm).toEquiv
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ext; simp [e]

private theorem dyadicBlockDiag_mulVec {r : ℕ}
    (A₁ A₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) (v : Fin (2 ^ (r + 1)) → ℝ) :
    dyadicBlockDiag A₁ A₂ *ᵥ v = joinHalves (A₁ *ᵥ halfLo v) (A₂ *ᵥ halfHi v) := by
  ext i; simp only [Matrix.mulVec, dotProduct, joinHalves]; rw [sum_fin_pow_succ]
  by_cases hi : i.1 < 2 ^ r
  · rw [dite_eq_left hi, add_comm,
      Finset.sum_eq_zero (fun k _ ↦ by simp [dyadicBlockDiag_apply, hi]), zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [dyadicBlockDiag_apply, hi, k.isLt, halfLo]
  · rw [dite_eq_right hi, Finset.sum_eq_zero (fun k _ ↦ by
      simp [dyadicBlockDiag_apply, hi, k.isLt]), zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ¬ k.1 + 2 ^ r < 2 ^ r := Nat.not_lt.mpr (Nat.le_add_left _ _)
    simp only [dyadicBlockDiag_apply, dite_eq_right hi, dite_eq_right hk, ite_eq_right hk,
      halfHi, Nat.add_sub_cancel]

private theorem dyadicBlockDiag_transpose {r : ℕ} (A₁ A₂ : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) :
    (dyadicBlockDiag A₁ A₂)ᵀ = dyadicBlockDiag A₁ᵀ A₂ᵀ := by
  ext i j; by_cases hi : i.1 < 2 ^ r <;> by_cases hj : j.1 < 2 ^ r <;>
    simp [Matrix.transpose_apply, dyadicBlockDiag_apply, hi, hj]

private theorem dyadicButterflyFactor_mulVec {r : ℕ} (d₁ d₂ d₃ d₄ : Fin (2 ^ r) → ℝ)
    (u : Fin (2 ^ (r + 1)) → ℝ) : dyadicButterflyFactor d₁ d₂ d₃ d₄ *ᵥ u =
      joinHalves (fun i ↦ d₁ i * halfLo u i + d₂ i * halfHi u i)
        (fun i ↦ d₃ i * halfLo u i + d₄ i * halfHi u i) := by
  ext i; simp only [Matrix.mulVec, dotProduct, joinHalves]; rw [sum_fin_pow_succ]
  by_cases hi : i.1 < 2 ^ r
  · have hno : ¬ i.1 + 2 ^ r < 2 ^ r := Nat.not_lt.mpr (Nat.le_add_left _ _)
    rw [dite_eq_left hi, sum_fin_eq_of_val i.1 hi _ (fun k hk ↦ by
        simp [dyadicButterflyFactor_apply, hi, k.isLt, hk.symm]), add_comm,
      sum_fin_eq_of_val i.1 hi _ (fun k hk ↦ by
        simp [dyadicButterflyFactor_apply, hi, show ¬ k.1 + 2 ^ r < 2 ^ r by omega, hk.symm])]
    simp [dyadicButterflyFactor_apply, hi, hno, halfLo, halfHi, add_comm]
  · have hmlt : i.1 - 2 ^ r < 2 ^ r := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi)
      (Nat.lt_of_lt_of_eq i.isLt (two_pow_succ_eq r))
    have hm : i.1 - 2 ^ r + 2 ^ r = i.1 := by omega
    rw [dite_eq_right hi, sum_fin_eq_of_val (i.1 - 2 ^ r) hmlt _ (fun k hk ↦ by
        simp [dyadicButterflyFactor_apply, hi, k.isLt, show i.1 ≠ k.1 + 2 ^ r by omega]), add_comm,
      sum_fin_eq_of_val (i.1 - 2 ^ r) hmlt _ (fun k hk ↦ by
        simp [dyadicButterflyFactor_apply, hi, show ¬ k.1 + 2 ^ r < 2 ^ r by omega,
          show i.1 ≠ k.1 + 2 ^ r by omega])]
    simp [dyadicButterflyFactor_apply, hi, hmlt, hm, halfLo, halfHi]; ring

private theorem dyadicButterflyFactor_transpose {r : ℕ} (d₁ d₂ d₃ d₄ : Fin (2 ^ r) → ℝ) :
    (dyadicButterflyFactor d₁ d₂ d₃ d₄)ᵀ = dyadicButterflyFactor d₁ d₃ d₂ d₄ := by
  ext i j; by_cases hi : i.1 < 2 ^ r <;> by_cases hj : j.1 < 2 ^ r <;>
    simp [Matrix.transpose_apply, dyadicButterflyFactor_apply, hi, hj, eq_comm]
  · split_ifs with hij <;> simp [hij]
  · split_ifs with hij <;> simp [hij]

/-- Correctness of fast butterfly multiplication: `T.mulVec v = T.toMatrix *ᵥ v`. -/
theorem ButterflyDecomp.mulVec_eq {r : ℕ} (T : ButterflyDecomp r) (v : Fin (2 ^ r) → ℝ) :
    T.mulVec v = T.toMatrix *ᵥ v := by
  induction T with
  | base c => ext i; fin_cases i; simp [mulVec, toMatrix, Matrix.mulVec, dotProduct]
  | step d₁ d₂ d₃ d₄ left right ihL ihR =>
      rw [mulVec, ihL, ihR, toMatrix, ← Matrix.mulVec_mulVec, dyadicBlockDiag_mulVec,
        dyadicButterflyFactor_mulVec]; simp [halfLo, halfHi, joinHalves]

/-- Correctness of fast butterfly transpose multiplication: `T.mulVecT v = T.toMatrixᵀ *ᵥ v`. -/
theorem ButterflyDecomp.mulVecT_eq {r : ℕ} (T : ButterflyDecomp r) (v : Fin (2 ^ r) → ℝ) :
    T.mulVecT v = T.toMatrixᵀ *ᵥ v := by
  induction T with
  | base c => ext i; fin_cases i; simp [mulVecT, toMatrix, Matrix.mulVec, dotProduct]
  | step d₁ d₂ d₃ d₄ left right ihL ihR =>
      rename_i r'
      rw [mulVecT, ihL, ihR, toMatrix, Matrix.transpose_mul, dyadicBlockDiag_transpose,
        dyadicButterflyFactor_transpose, ← Matrix.mulVec_mulVec, dyadicButterflyFactor_mulVec,
        dyadicBlockDiag_mulVec]
      congr 1 <;> congr 1 <;> funext i <;>
        simp [halfLo, halfHi, joinHalves, i.isLt, Nat.not_lt.mpr (Nat.le_add_left (2 ^ r') i.1)]

/-- Every `IsButterflyMat r B` admits a concrete `ButterflyDecomp r`. -/
theorem exists_butterflyDecomp_of_isButterflyMat {r : ℕ}
    {B : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ} (hB : IsButterflyMat r B) :
    ∃ T : ButterflyDecomp r, T.toMatrix = B := by
  induction r with
  | zero => refine ⟨.base (B 0 0), by ext i j; fin_cases i; fin_cases j; rfl⟩
  | succ r ih =>
      obtain ⟨F, B₁, B₂, hF, hB₁, hB₂, rfl⟩ := (isButterflyMat_succ r B).mp hB
      obtain ⟨d₁, d₂, d₃, d₄, rfl⟩ := (isButterflyFactorMat_succ_self r F).mp hF
      obtain ⟨T₁, rfl⟩ := ih hB₁; obtain ⟨T₂, rfl⟩ := ih hB₂
      exact ⟨.step d₁ d₂ d₃ d₄ T₁ T₂, rfl⟩

/-- Factorization of an `n × n` matrix in `(BB^*)^w_e` into `w` pairs of `2^r × 2^r` butterfly
decompositions (`def: kaleidoscope`). -/
@[ext]
structure KaleidoscopeFactorization (n r w : ℕ) where
  /-- Ambient dyadic dimension bound `n ≤ 2 ^ r`. -/
  hn : n ≤ 2 ^ r
  /-- Sequence of `w` butterfly factor pairs `(B_k, B_k')`. -/
  factors : Fin w → ButterflyDecomp r × ButterflyDecomp r

/-- The expanded `2^r × 2^r` matrix product of a `KaleidoscopeFactorization`. -/
def KaleidoscopeFactorization.fullMatrix {n r w : ℕ} (K : KaleidoscopeFactorization n r w) :
    Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ :=
  (List.ofFn fun k ↦ (K.factors k).1.toMatrix * (K.factors k).2.toMatrixᵀ).prod

/-- The `n × n` upper-left submatrix represented by a `KaleidoscopeFactorization`. -/
def KaleidoscopeFactorization.toMatrix {n r w : ℕ} (K : KaleidoscopeFactorization n r w) :
    Matrix (Fin n) (Fin n) ℝ :=
  sliceMat 0 0 n n (by simpa using K.hn) (by simpa using K.hn) K.fullMatrix

/-- Total stored butterfly parameters `2 * w * (2 * r + 1) * 2 ^ r`. -/
def KaleidoscopeFactorization.paramCount {n r w : ℕ} (K : KaleidoscopeFactorization n r w) : ℕ :=
  ∑ k : Fin w, ((K.factors k).1.paramCount + (K.factors k).2.paramCount)
theorem KaleidoscopeFactorization.paramCount_eq {n r w : ℕ}
    (K : KaleidoscopeFactorization n r w) : K.paramCount = 2 * w * (2 * r + 1) * 2 ^ r := by
  simp only [paramCount, ButterflyDecomp.paramCount_eq, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]; ring

/-- Fast Kaleidoscope matrix-vector multiplication `K.toMatrix *ᵥ v`. -/
def KaleidoscopeFactorization.mulVec {n r w : ℕ} (K : KaleidoscopeFactorization n r w)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  let v₀ : Fin (2 ^ r) → ℝ := fun i ↦ if hi : i.1 < n then v ⟨i.1, hi⟩ else 0
  let y := Fin.foldr w (fun k acc ↦ (K.factors k).1.mulVec ((K.factors k).2.mulVecT acc)) v₀
  fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.isLt K.hn⟩

/-- Total scalar arithmetic operations executed by `KaleidoscopeFactorization.mulVec`. -/
def KaleidoscopeFactorization.matVecOps {n r w : ℕ} (K : KaleidoscopeFactorization n r w) : ℕ :=
  ∑ k : Fin w, ((K.factors k).1.mulVecOps + (K.factors k).2.mulVecOps)
theorem KaleidoscopeFactorization.matVecOps_eq {n r w : ℕ}
    (K : KaleidoscopeFactorization n r w) : K.matVecOps = 2 * w * (3 * r + 1) * 2 ^ r := by
  simp only [matVecOps, ButterflyDecomp.mulVecOps_eq, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]; ring

private theorem foldr_butterfly_eq_prod {r w : ℕ}
    (fs : Fin w → ButterflyDecomp r × ButterflyDecomp r) (v : Fin (2 ^ r) → ℝ) :
    Fin.foldr w (fun k acc ↦ (fs k).1.mulVec ((fs k).2.mulVecT acc)) v =
      (List.ofFn fun k ↦ (fs k).1.toMatrix * (fs k).2.toMatrixᵀ).prod *ᵥ v := by
  induction w with
  | zero => simp [Fin.foldr_zero, Matrix.one_mulVec]
  | succ w ih =>
      rw [Fin.foldr_succ, ih (fun k ↦ fs k.succ), ButterflyDecomp.mulVec_eq,
        ButterflyDecomp.mulVecT_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, List.ofFn_succ,
        List.prod_cons]

/-- Correctness of `KaleidoscopeFactorization.mulVec`: `K.mulVec v = K.toMatrix *ᵥ v`. -/
theorem KaleidoscopeFactorization.mulVec_eq {n r w : ℕ} (K : KaleidoscopeFactorization n r w)
    (v : Fin n → ℝ) : K.mulVec v = K.toMatrix *ᵥ v := by
  ext i; simp only [mulVec, toMatrix, foldr_butterfly_eq_prod, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 ^ r)))
    (fun j ↦ j.1 < n)]
  have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ r) ↦ ¬ j.1 < n),
      K.fullMatrix ⟨i.1, Nat.lt_of_lt_of_le i.isLt K.hn⟩ j *
        (if hi : j.1 < n then v ⟨j.1, hi⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  simp only [fullMatrix] at hzero; rw [hzero, add_zero]; symm
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1, Nat.lt_of_lt_of_le j.isLt K.hn⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ by simp [sliceMat_apply, j.isLt, fullMatrix])

private theorem exists_prod_bbstar_of_inKaleidoscopePow {r : ℕ} :
    ∀ {w : ℕ} {E : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ}, InKaleidoscopePow w E →
      ∃ fs : Fin w → ButterflyDecomp r × ButterflyDecomp r,
        E = (List.ofFn fun k ↦ (fs k).1.toMatrix * (fs k).2.toMatrixᵀ).prod
  | 0, E, hE => ⟨Fin.elim0, by simpa using hE⟩
  | w + 1, E, hE => by
      obtain ⟨A, B, hA, hB, rfl⟩ := (inKaleidoscopePow_succ w E).mp hE
      obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := inKaleidoscopeBBStar_iff.mp hB
      obtain ⟨T₁, rfl⟩ := exists_butterflyDecomp_of_isButterflyMat hB₁
      obtain ⟨T₂, rfl⟩ := exists_butterflyDecomp_of_isButterflyMat hB₂
      obtain ⟨fs, rfl⟩ := exists_prod_bbstar_of_inKaleidoscopePow hA
      exact ⟨Fin.cons (T₁, T₂) fs, by simp [List.ofFn_succ]⟩

/-- Every matrix in `(BB^*)^w_e` admits a `KaleidoscopeFactorization` with
`2^r ≤ max 1 (e D)`. -/
theorem exists_kaleidoscopeFactorization {D w e : ℕ} {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : InKaleidoscope w e W) :
    ∃ (r : ℕ) (K : KaleidoscopeFactorization D r w), 2 ^ r ≤ max 1 (e * D) ∧ K.toMatrix = W := by
  rw [inKaleidoscope_def] at hW; obtain ⟨r, hn, hbd, E, hpow, hE⟩ := hW
  obtain ⟨fs, rfl⟩ := exists_prod_bbstar_of_inKaleidoscopePow hpow
  refine ⟨r, ⟨hn, fs⟩, hbd, ?_⟩
  ext i j; simp [KaleidoscopeFactorization.toMatrix, KaleidoscopeFactorization.fullMatrix, hE i j]

/-- Parameterization of a `BaseConvLayer N D` with Kaleidoscope projection `W`. -/
@[ext]
structure BaseConvFactorization (N D r w : ℕ) where
  /-- Kaleidoscope factorization of the linear projection matrix `W`. -/
  kaleidoscope : KaleidoscopeFactorization D r w
  /-- First-branch bias matrix `B₁ ∈ ℝ^{N × D}`. -/
  B₁ : Matrix (Fin N) (Fin D) ℝ
  /-- Causal convolution kernel `H ∈ ℝ^{N × D}`. -/
  H : Matrix (Fin N) (Fin D) ℝ
  /-- Second-branch bias matrix `B₂ ∈ ℝ^{N × D}`. -/
  B₂ : Matrix (Fin N) (Fin D) ℝ

/-- Underlying `BaseConvLayer N D` determined by a `BaseConvFactorization`. -/
def BaseConvFactorization.toLayer {N D r w : ℕ} (F : BaseConvFactorization N D r w) :
    BaseConvLayer N D where
  W := F.kaleidoscope.toMatrix; B₁ := F.B₁; H := F.H; B₂ := F.B₂

/-- Radix-2 FFT convolution arithmetic operation count with padding `2^(Nat.log 2 N + 2)`. -/
def fftConvOpCount (N : ℕ) : ℕ :=
  let m := Nat.log 2 N + 2; 3 * (3 * m + 1) * 2 ^ m + 2 ^ m

/-- Upper bound `4 * N * (9 * Nat.log 2 N + 22)` on `fftConvOpCount N` for `1 ≤ N`. -/
theorem fftConvOpCount_le {N : ℕ} (hN : 1 ≤ N) :
    fftConvOpCount N ≤ 4 * N * (9 * Nat.log 2 N + 22) := by
  have hpow : 2 ^ (Nat.log 2 N + 2) ≤ 4 * N := by
    have hlog := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    rw [show Nat.log 2 N + 2 = Nat.log 2 N + 1 + 1 from rfl, pow_succ, pow_succ]; omega
  dsimp only [fftConvOpCount]
  calc 3 * (3 * (Nat.log 2 N + 2) + 1) * 2 ^ (Nat.log 2 N + 2) + 2 ^ (Nat.log 2 N + 2)
      = (9 * Nat.log 2 N + 22) * 2 ^ (Nat.log 2 N + 2) := by ring
    _ ≤ (9 * Nat.log 2 N + 22) * (4 * N) := Nat.mul_le_mul_left _ hpow
    _ = 4 * N * (9 * Nat.log 2 N + 22) := by ring

/-- Total stored scalar parameters of a `BaseConvFactorization`. -/
def BaseConvFactorization.paramCount {N D r w : ℕ} (F : BaseConvFactorization N D r w) : ℕ :=
  F.kaleidoscope.paramCount + 3 * (N * D)

/-- Total scalar arithmetic operations to evaluate `F.toLayer` on an `N × D` sequence. -/
def BaseConvFactorization.opCount {N D r w : ℕ} (F : BaseConvFactorization N D r w) : ℕ :=
  N * F.kaleidoscope.matVecOps + D * fftConvOpCount N + 3 * (N * D)

/-- Parameter and runtime complexity bounds for a single `BaseConv(N, 1, D, N, D)` layer with
`W ∈ (BB^*)^w_e` (`prop: single-baseconv`). -/
theorem exists_baseConvFactorization_le {N D w e : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D) (he : 1 ≤ e)
    (L : BaseConvLayer N D) (hW : InKaleidoscope w e L.W) :
    ∃ (r : ℕ) (F : BaseConvFactorization N D r w), F.toLayer = L ∧ 2 ^ r ≤ e * D ∧
      F.paramCount ≤ 2 * w * e * D * (2 * Nat.log 2 (e * D) + 1) + 3 * (N * D) ∧
      F.opCount ≤ 2 * w * e * N * D * (3 * Nat.log 2 (e * D) + 1) +
        4 * N * D * (9 * Nat.log 2 N + 22) + 3 * (N * D) := by
  obtain ⟨r, K, hbd, hK⟩ := exists_kaleidoscopeFactorization hW
  have hbd' : 2 ^ r ≤ e * D := by simpa [Nat.max_eq_right (Nat.mul_pos he hD)] using hbd
  have hr : r ≤ Nat.log 2 (e * D) := Nat.le_log_of_pow_le (by omega) hbd'
  refine ⟨r, ⟨K, L.B₁, L.H, L.B₂⟩, by ext <;> simp [BaseConvFactorization.toLayer, hK], hbd',
    ?_, ?_⟩
  · simp only [BaseConvFactorization.paramCount, K.paramCount_eq]
    have hk : 2 * w * (2 * r + 1) * 2 ^ r ≤ 2 * w * (2 * Nat.log 2 (e * D) + 1) * (e * D) := by
      gcongr
    linarith
  · simp only [BaseConvFactorization.opCount, K.matVecOps_eq]
    have hk : N * (2 * w * (3 * r + 1) * 2 ^ r) ≤
        N * (2 * w * (3 * Nat.log 2 (e * D) + 1) * (e * D)) := by gcongr
    have hf : D * fftConvOpCount N ≤ D * (4 * N * (9 * Nat.log 2 N + 22)) :=
      Nat.mul_le_mul_left D (fftConvOpCount_le hN)
    linarith

end Papers.arxiv_2503_12295
