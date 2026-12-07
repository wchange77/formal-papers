module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Periodic 2D Finite-Difference Operators and Discrete Divergence Identities

Formalization under standard Lean axioms of the 2D periodic forward/backward difference kernels,
discrete gradient, divergence, Hessian, and second-order divergence operators, discrete integration
by parts, the periodic operator-square identity `(∇²)ᵀ ∇² = (-div ∇)²`, and the Section 3.2
statement discrepancy counterexamples from Baoli Shi, Zhi-Feng Pang, and Jing Xu, *Image
segmentation based on the hybrid total variation model and the K-means clustering strategy*
(`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.dxPos`, `Papers.arxiv_1605_09116.dyPos`,
  `Papers.arxiv_1605_09116.dxNeg`, `Papers.arxiv_1605_09116.dyNeg`,
  `Papers.arxiv_1605_09116.discreteGrad`, `Papers.arxiv_1605_09116.discreteDiv`,
  `Papers.arxiv_1605_09116.discreteHess`, `Papers.arxiv_1605_09116.discreteDiv2`: periodic 2D
  discrete differential operators.
- `Papers.arxiv_1605_09116.sum_neg_discreteDiv_mul_eq_inner_discreteGrad`,
  `Papers.arxiv_1605_09116.sum_discreteDiv2_mul_eq_inner_discreteHess`,
  `Papers.arxiv_1605_09116.biharmonicMat_eq_laplacianMat_sq`: discrete divergence theorems and
  biharmonic-Laplacian square identity.
- `Papers.arxiv_1605_09116.exists_discreteDiv2_formula_discrepancy`,
  `Papers.arxiv_1605_09116.exists_nonzero_const_mem_ker_grad_hess`: counterexamples for the
  Section 3.2 coordinate and Remark 3.1 injectivity discrepancies.

## Source correspondence

Anchored to `arXiv:1605.09116v1`: Section 3.2 (lines 247–295 and Remark 3.1 lines 457–459).

## Formalization notes

- Section 3.2, lines 293–294: swaps $x$- and $y$-difference operators in the coordinate expansion
  of $\mathrm{div}^2 \mathbf{p}$ relative to $\mathrm{div}^2 \mathbf{p} \cdot u = \mathbf{p} \cdot
  \nabla^2 u$ on line 287 (`exists_discreteDiv2_formula_discrepancy`).
- Section 3.2, Remark 3.1 (line 458): periodic $\nabla$ and $\nabla^2$ annihilate nonzero constant
  images (`exists_nonzero_const_mem_ker_grad_hess`).
-/

public section

namespace Papers.arxiv_1605_09116

open scoped BigOperators InnerProductSpace Matrix

section DiffKernels

private lemma bccb2D_mul_comm {m n : ℕ} {R : Type*} [CommSemiring R] (k₁ k₂ : Fin m × Fin n → R) :
    Matrix.bccb2D k₁ * Matrix.bccb2D k₂ = Matrix.bccb2D k₂ * Matrix.bccb2D k₁ := by
  rw [Matrix.bccb2D_mul, Matrix.circConv2D_comm, ← Matrix.bccb2D_mul]

private lemma transpose_bccb2D {m n : ℕ} {R : Type*} (k : Fin m × Fin n → R) :
    (Matrix.bccb2D k)ᵀ = Matrix.bccb2D (Matrix.reflect2D k) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; have : NeZero m := ⟨p1.pos.ne'⟩; have : NeZero n := ⟨p2.pos.ne'⟩
  simp [Matrix.bccb2D_apply, Matrix.reflect2D_apply]

private lemma bccb2D_diff_mulVec {m n : ℕ} (s₁ s₂ : Fin m × Fin n) (u : Fin m × Fin n → ℝ)
    (p : Fin m × Fin n) :
    (Matrix.bccb2D (fun q ↦ (if q = s₁ then (1 : ℝ) else 0) - (if q = s₂ then 1 else 0)) *ᵥ u) p =
      u (p.1 - s₁.1, p.2 - s₁.2) - u (p.1 - s₂.1, p.2 - s₂.2) := by
  rw [Matrix.bccb2D_mulVec, Matrix.circConv2D_apply]
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- 2D circular convolution kernel on `Fin m × Fin n` for `(D⁺_x u)_{i,j} = u_{i+1,j} - u_{i,j}`. -/
def dxPosKernel (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) : ℝ :=
  (if p = (-1, 0) then 1 else 0) - (if p = (0, 0) then 1 else 0)

lemma dxPosKernel_def (m n : ℕ) [NeZero m] [NeZero n] : dxPosKernel m n =
    fun p ↦ (if p = (-1, 0) then 1 else 0) - (if p = (0, 0) then 1 else 0) := by rfl

@[grind =] lemma dxPosKernel_apply (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) :
    dxPosKernel m n p = (if p = (-1, 0) then 1 else 0) - (if p = (0, 0) then 1 else 0) := by rfl

/-- 2D circular convolution kernel on `Fin m × Fin n` for `(D⁺_y u)_{i,j} = u_{i,j+1} - u_{i,j}`. -/
def dyPosKernel (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) : ℝ :=
  (if p = (0, -1) then 1 else 0) - (if p = (0, 0) then 1 else 0)

lemma dyPosKernel_def (m n : ℕ) [NeZero m] [NeZero n] : dyPosKernel m n =
    fun p ↦ (if p = (0, -1) then 1 else 0) - (if p = (0, 0) then 1 else 0) := by rfl

@[grind =] lemma dyPosKernel_apply (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) :
    dyPosKernel m n p = (if p = (0, -1) then 1 else 0) - (if p = (0, 0) then 1 else 0) := by rfl

/-- 2D circular convolution kernel on `Fin m × Fin n` for `(D⁻_x u)_{i,j} = u_{i,j} - u_{i-1,j}`. -/
def dxNegKernel (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) : ℝ :=
  (if p = (0, 0) then 1 else 0) - (if p = (1, 0) then 1 else 0)

lemma dxNegKernel_def (m n : ℕ) [NeZero m] [NeZero n] : dxNegKernel m n =
    fun p ↦ (if p = (0, 0) then 1 else 0) - (if p = (1, 0) then 1 else 0) := by rfl

@[grind =] lemma dxNegKernel_apply (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) :
    dxNegKernel m n p = (if p = (0, 0) then 1 else 0) - (if p = (1, 0) then 1 else 0) := by rfl

/-- 2D circular convolution kernel on `Fin m × Fin n` for `(D⁻_y u)_{i,j} = u_{i,j} - u_{i,j-1}`. -/
def dyNegKernel (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) : ℝ :=
  (if p = (0, 0) then 1 else 0) - (if p = (0, 1) then 1 else 0)

lemma dyNegKernel_def (m n : ℕ) [NeZero m] [NeZero n] : dyNegKernel m n =
    fun p ↦ (if p = (0, 0) then 1 else 0) - (if p = (0, 1) then 1 else 0) := by rfl

@[grind =] lemma dyNegKernel_apply (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) :
    dyNegKernel m n p = (if p = (0, 0) then 1 else 0) - (if p = (0, 1) then 1 else 0) := by rfl

/-- Discrete periodic gradient component matrices `(D⁺_x, D⁺_y)`. -/
def gradCompMat (m n : ℕ) [NeZero m] [NeZero n] : Fin 2 → Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ
  | 0 => Matrix.bccb2D (dxPosKernel m n)
  | 1 => Matrix.bccb2D (dyPosKernel m n)

@[simp] lemma gradCompMat_zero (m n : ℕ) [NeZero m] [NeZero n] :
    gradCompMat m n 0 = Matrix.bccb2D (dxPosKernel m n) := by rfl

@[simp] lemma gradCompMat_one (m n : ℕ) [NeZero m] [NeZero n] :
    gradCompMat m n 1 = Matrix.bccb2D (dyPosKernel m n) := by rfl

/-- Discrete periodic Hessian component matrices `(D⁻_x D⁺_x, D⁻_x D⁺_y, D⁺_y D⁻_x, D⁺_y D⁻_y)`. -/
def hessCompMat (m n : ℕ) [NeZero m] [NeZero n] : Fin 4 → Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ
  | 0 => Matrix.bccb2D (dxNegKernel m n) * Matrix.bccb2D (dxPosKernel m n)
  | 1 => Matrix.bccb2D (dxNegKernel m n) * Matrix.bccb2D (dyPosKernel m n)
  | 2 => Matrix.bccb2D (dyPosKernel m n) * Matrix.bccb2D (dxNegKernel m n)
  | 3 => Matrix.bccb2D (dyPosKernel m n) * Matrix.bccb2D (dyNegKernel m n)

@[simp] lemma hessCompMat_zero (m n : ℕ) [NeZero m] [NeZero n] :
    hessCompMat m n 0 = Matrix.bccb2D (dxNegKernel m n) * Matrix.bccb2D (dxPosKernel m n) := by rfl

@[simp] lemma hessCompMat_one (m n : ℕ) [NeZero m] [NeZero n] :
    hessCompMat m n 1 = Matrix.bccb2D (dxNegKernel m n) * Matrix.bccb2D (dyPosKernel m n) := by rfl

@[simp] lemma hessCompMat_two (m n : ℕ) [NeZero m] [NeZero n] :
    hessCompMat m n 2 = Matrix.bccb2D (dyPosKernel m n) * Matrix.bccb2D (dxNegKernel m n) := by rfl

@[simp] lemma hessCompMat_three (m n : ℕ) [NeZero m] [NeZero n] :
    hessCompMat m n 3 = Matrix.bccb2D (dyPosKernel m n) * Matrix.bccb2D (dyNegKernel m n) := by rfl

/-- First-order periodic negative Laplacian matrix `(D⁺_x)ᵀ D⁺_x + (D⁺_y)ᵀ D⁺_y = -div ∇`. -/
def laplacianMat (m n : ℕ) [NeZero m] [NeZero n] : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (Matrix.bccb2D (dxPosKernel m n))ᵀ * Matrix.bccb2D (dxPosKernel m n) +
    (Matrix.bccb2D (dyPosKernel m n))ᵀ * Matrix.bccb2D (dyPosKernel m n)

lemma laplacianMat_def (m n : ℕ) [NeZero m] [NeZero n] :
    laplacianMat m n = (Matrix.bccb2D (dxPosKernel m n))ᵀ * Matrix.bccb2D (dxPosKernel m n) +
      (Matrix.bccb2D (dyPosKernel m n))ᵀ * Matrix.bccb2D (dyPosKernel m n) := by rfl

/-- Second-order periodic Hessian normal matrix `∑_{l=1}^4 (H_l)ᵀ H_l = (∇²)ᵀ ∇²`. -/
def biharmonicMat (m n : ℕ) [NeZero m] [NeZero n] : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  ∑ l : Fin 4, (hessCompMat m n l)ᵀ * hessCompMat m n l

lemma biharmonicMat_def (m n : ℕ) [NeZero m] [NeZero n] :
    biharmonicMat m n = ∑ l : Fin 4, (hessCompMat m n l)ᵀ * hessCompMat m n l := by rfl

end DiffKernels

section DiscreteOperators

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Action of `Matrix.bccb2D (dxPosKernel m n)` implements the periodic forward `x`-difference. -/
@[simp] theorem bccb2D_dxPosKernel_mulVec (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    (Matrix.bccb2D (dxPosKernel m n) *ᵥ u) p = u (p.1 + 1, p.2) - u p := by
  simpa [dxPosKernel_def] using bccb2D_diff_mulVec (-1, 0) (0, 0) u p

/-- Action of `Matrix.bccb2D (dyPosKernel m n)` implements the periodic forward `y`-difference. -/
@[simp] theorem bccb2D_dyPosKernel_mulVec (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    (Matrix.bccb2D (dyPosKernel m n) *ᵥ u) p = u (p.1, p.2 + 1) - u p := by
  simpa [dyPosKernel_def] using bccb2D_diff_mulVec (0, -1) (0, 0) u p

/-- Action of `Matrix.bccb2D (dxNegKernel m n)` implements the periodic backward `x`-difference. -/
@[simp] theorem bccb2D_dxNegKernel_mulVec (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    (Matrix.bccb2D (dxNegKernel m n) *ᵥ u) p = u p - u (p.1 - 1, p.2) := by
  simpa [dxNegKernel_def] using bccb2D_diff_mulVec (0, 0) (1, 0) u p

/-- Action of `Matrix.bccb2D (dyNegKernel m n)` implements the periodic backward `y`-difference. -/
@[simp] theorem bccb2D_dyNegKernel_mulVec (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    (Matrix.bccb2D (dyNegKernel m n) *ᵥ u) p = u p - u (p.1, p.2 - 1) := by
  simpa [dyNegKernel_def] using bccb2D_diff_mulVec (0, 0) (0, 1) u p

/-- Periodic forward `x`-difference operator `D⁺_x`. -/
def dxPos (u : Fin m × Fin n → ℝ) : Fin m × Fin n → ℝ := Matrix.bccb2D (dxPosKernel m n) *ᵥ u

lemma dxPos_def (u : Fin m × Fin n → ℝ) : dxPos u = Matrix.bccb2D (dxPosKernel m n) *ᵥ u := by rfl

@[simp, grind =] lemma dxPos_apply (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    dxPos u p = u (p.1 + 1, p.2) - u p := by rw [dxPos_def, bccb2D_dxPosKernel_mulVec]

/-- Periodic forward `y`-difference operator `D⁺_y`. -/
def dyPos (u : Fin m × Fin n → ℝ) : Fin m × Fin n → ℝ := Matrix.bccb2D (dyPosKernel m n) *ᵥ u

lemma dyPos_def (u : Fin m × Fin n → ℝ) : dyPos u = Matrix.bccb2D (dyPosKernel m n) *ᵥ u := by rfl

@[simp, grind =] lemma dyPos_apply (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    dyPos u p = u (p.1, p.2 + 1) - u p := by rw [dyPos_def, bccb2D_dyPosKernel_mulVec]

/-- Periodic backward `x`-difference operator `D⁻_x`. -/
def dxNeg (u : Fin m × Fin n → ℝ) : Fin m × Fin n → ℝ := Matrix.bccb2D (dxNegKernel m n) *ᵥ u

lemma dxNeg_def (u : Fin m × Fin n → ℝ) : dxNeg u = Matrix.bccb2D (dxNegKernel m n) *ᵥ u := by rfl

@[simp, grind =] lemma dxNeg_apply (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    dxNeg u p = u p - u (p.1 - 1, p.2) := by rw [dxNeg_def, bccb2D_dxNegKernel_mulVec]

/-- Periodic backward `y`-difference operator `D⁻_y`. -/
def dyNeg (u : Fin m × Fin n → ℝ) : Fin m × Fin n → ℝ := Matrix.bccb2D (dyNegKernel m n) *ᵥ u

lemma dyNeg_def (u : Fin m × Fin n → ℝ) : dyNeg u = Matrix.bccb2D (dyNegKernel m n) *ᵥ u := by rfl

@[simp, grind =] lemma dyNeg_apply (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    dyNeg u p = u p - u (p.1, p.2 - 1) := by rw [dyNeg_def, bccb2D_dyNegKernel_mulVec]

private lemma transpose_bccb2D_diff (s : Fin m × Fin n) :
    (Matrix.bccb2D (fun p ↦ (if p = (-s.1, -s.2) then (1 : ℝ) else 0) -
      (if p = (0, 0) then 1 else 0)))ᵀ =
      -Matrix.bccb2D (fun p ↦ (if p = (0, 0) then (1 : ℝ) else 0) - (if p = s then 1 else 0)) := by
  ext p q; rw [transpose_bccb2D, Matrix.bccb2D_apply, Matrix.neg_apply, Matrix.bccb2D_apply,
    Matrix.reflect2D_apply]
  set r : Fin m × Fin n := (p.1 - q.1, p.2 - q.2); have hs : (-r.1, -r.2) = (-s.1, -s.2) ↔ r = s :=
    ⟨fun h ↦ Prod.ext (neg_inj.mp (congrArg Prod.fst h)) (neg_inj.mp (congrArg Prod.snd h)),
      fun h ↦ by rw [h]⟩
  have h0 : (-r.1, -r.2) = ((0 : Fin m), (0 : Fin n)) ↔ r = (0, 0) :=
    ⟨fun h ↦ Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h)),
      fun h ↦ by rw [h]; simp⟩
  rw [if_congr hs rfl rfl, if_congr h0 rfl rfl]; ring

/-- Periodic discrete integration by parts in `x`: `(D⁺_x)ᵀ = -D⁻_x`. -/
theorem transpose_bccb2D_dxPosKernel :
    (Matrix.bccb2D (dxPosKernel m n))ᵀ = -Matrix.bccb2D (dxNegKernel m n) := by
  simpa [dxPosKernel_def, dxNegKernel_def] using transpose_bccb2D_diff ((1 : Fin m), (0 : Fin n))

/-- Periodic discrete integration by parts in `y`: `(D⁺_y)ᵀ = -D⁻_y`. -/
theorem transpose_bccb2D_dyPosKernel :
    (Matrix.bccb2D (dyPosKernel m n))ᵀ = -Matrix.bccb2D (dyNegKernel m n) := by
  simpa [dyPosKernel_def, dyNegKernel_def] using transpose_bccb2D_diff ((0 : Fin m), (1 : Fin n))

/-- Transpose of the periodic backward `x`-difference: `(D⁻_x)ᵀ = -D⁺_x`. -/
theorem transpose_bccb2D_dxNegKernel :
    (Matrix.bccb2D (dxNegKernel m n))ᵀ = -Matrix.bccb2D (dxPosKernel m n) := by
  have h := congrArg Matrix.transpose (transpose_bccb2D_dxPosKernel (m := m) (n := n))
  rw [Matrix.transpose_transpose, Matrix.transpose_neg] at h; exact neg_eq_iff_eq_neg.mp h.symm

/-- Transpose of the periodic backward `y`-difference: `(D⁻_y)ᵀ = -D⁺_y`. -/
theorem transpose_bccb2D_dyNegKernel :
    (Matrix.bccb2D (dyNegKernel m n))ᵀ = -Matrix.bccb2D (dyPosKernel m n) := by
  have h := congrArg Matrix.transpose (transpose_bccb2D_dyPosKernel (m := m) (n := n))
  rw [Matrix.transpose_transpose, Matrix.transpose_neg] at h; exact neg_eq_iff_eq_neg.mp h.symm

/-- Discrete periodic gradient `∇ u_{i,j} = (D⁺_x u_{i,j}, D⁺_y u_{i,j})`. -/
def discreteGrad (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun l ↦ (gradCompMat m n l *ᵥ u) p

lemma discreteGrad_def (u : Fin m × Fin n → ℝ) :
    discreteGrad u = fun p ↦ WithLp.toLp 2 fun l ↦ (gradCompMat m n l *ᵥ u) p := by rfl

@[simp, grind =] lemma discreteGrad_apply (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) (l : Fin 2) :
    discreteGrad u p l = (gradCompMat m n l *ᵥ u) p := by rfl

/-- Discrete periodic divergence `div ρ_{i,j} = D⁻_x ρ^{(1)}_{i,j} + D⁻_y ρ^{(2)}_{i,j}`. -/
def discreteDiv (ρ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (p : Fin m × Fin n) : ℝ :=
  dxNeg (fun q ↦ ρ q 0) p + dyNeg (fun q ↦ ρ q 1) p

lemma discreteDiv_def (ρ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) :
    discreteDiv ρ = fun p ↦ dxNeg (fun q ↦ ρ q 0) p + dyNeg (fun q ↦ ρ q 1) p := by rfl

@[simp, grind =] lemma discreteDiv_apply (ρ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2))
    (p : Fin m × Fin n) :
    discreteDiv ρ p = dxNeg (fun q ↦ ρ q 0) p + dyNeg (fun q ↦ ρ q 1) p := by rfl

/-- Matrix-transpose form of `-discreteDiv ρ`: `-div ρ = ∑_{l=0}^1 (gradCompMat_l)ᵀ ρ_l`. -/
theorem neg_discreteDiv_eq_sum_transpose (ρ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) :
    -discreteDiv ρ = ∑ l : Fin 2, (gradCompMat m n l)ᵀ *ᵥ (fun p ↦ ρ p l) := by
  ext p
  rw [Fin.sum_univ_two, Pi.neg_apply, discreteDiv_apply, Pi.add_apply, gradCompMat_zero,
    gradCompMat_one, transpose_bccb2D_dxPosKernel, transpose_bccb2D_dyPosKernel,
    Matrix.neg_mulVec, Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, ← dxNeg_def, ← dyNeg_def]
  ring

/-- Discrete first-order divergence theorem (`-div ρ · u = ρ · ∇ u`, Section 3.2 line 287). -/
theorem sum_neg_discreteDiv_mul_eq_inner_discreteGrad
    (ρ : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (u : Fin m × Fin n → ℝ) :
    ∑ p : Fin m × Fin n, -discreteDiv ρ p * u p =
      ∑ p : Fin m × Fin n, ⟪ρ p, discreteGrad u p⟫_ℝ := by
  have hneg : ∀ p, -discreteDiv ρ p =
      ∑ l : Fin 2, ((gradCompMat m n l)ᵀ *ᵥ (fun q ↦ ρ q l)) p := fun p ↦ by
    simpa only [Pi.neg_apply, Finset.sum_apply] using
      congrFun (neg_discreteDiv_eq_sum_transpose ρ) p
  simp_rw [hneg, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    discreteGrad_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 2)))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Discrete periodic Hessian `∇² u_{i,j} = (D⁻_x D⁺_x u, D⁻_x D⁺_y u, D⁺_y D⁻_x u, D⁺_y D⁻_y u)`
(Section 3.2 line 283). -/
def discreteHess (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun l ↦ (hessCompMat m n l *ᵥ u) p

lemma discreteHess_def (u : Fin m × Fin n → ℝ) :
    discreteHess u = fun p ↦ WithLp.toLp 2 fun l ↦ (hessCompMat m n l *ᵥ u) p := by rfl

@[simp, grind =] lemma discreteHess_apply (u : Fin m × Fin n → ℝ) (p : Fin m × Fin n) (l : Fin 4) :
    discreteHess u p l = (hessCompMat m n l *ᵥ u) p := by rfl

/-- Adjoint second-order divergence `div² w = (∇²)ᵀ w` (Section 3.2 line 287). -/
def discreteDiv2 (w : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) : Fin m × Fin n → ℝ :=
  ∑ l : Fin 4, (hessCompMat m n l)ᵀ *ᵥ (fun p ↦ w p l)

lemma discreteDiv2_def (w : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) :
    discreteDiv2 w = ∑ l : Fin 4, (hessCompMat m n l)ᵀ *ᵥ (fun p ↦ w p l) := by rfl

/-- Repaired coordinate expansion of `discreteDiv2`:
`div² w = D⁻_x D⁺_x w₀ + D⁻_y D⁺_x w₁ + D⁺_x D⁻_y w₂ + D⁺_y D⁻_y w₃`. -/
theorem discreteDiv2_eq_coords (w : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) :
    discreteDiv2 w = dxNeg (dxPos (fun p ↦ w p 0)) + dyNeg (dxPos (fun p ↦ w p 1)) +
      dxPos (dyNeg (fun p ↦ w p 2)) + dyPos (dyNeg (fun p ↦ w p 3)) := by
  rw [discreteDiv2_def, Fin.sum_univ_four]
  simp only [hessCompMat_zero, hessCompMat_one, hessCompMat_two, hessCompMat_three,
    Matrix.transpose_mul, transpose_bccb2D_dxPosKernel, transpose_bccb2D_dyPosKernel,
    transpose_bccb2D_dxNegKernel, transpose_bccb2D_dyNegKernel, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, ← Matrix.mulVec_mulVec, ← dxPos_def, ← dyPos_def, ← dxNeg_def, ← dyNeg_def, add_assoc]

/-- Discrete second-order divergence theorem (`div² w · u = w · ∇² u`, Section 3.2 line 287). -/
theorem sum_discreteDiv2_mul_eq_inner_discreteHess
    (w : Fin m × Fin n → EuclideanSpace ℝ (Fin 4)) (u : Fin m × Fin n → ℝ) :
    ∑ p : Fin m × Fin n, discreteDiv2 w p * u p =
      ∑ p : Fin m × Fin n, ⟪w p, discreteHess u p⟫_ℝ := by
  simp only [discreteDiv2_def, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    discreteHess_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Operator identity `-div (∇ u) = laplacianMat m n *ᵥ u`. -/
theorem neg_discreteDiv_discreteGrad (u : Fin m × Fin n → ℝ) :
    -discreteDiv (discreteGrad u) = laplacianMat m n *ᵥ u := by
  rw [neg_discreteDiv_eq_sum_transpose, Fin.sum_univ_two, laplacianMat_def, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

/-- Operator identity `div² (∇² u) = biharmonicMat m n *ᵥ u`. -/
theorem discreteDiv2_discreteHess (u : Fin m × Fin n → ℝ) :
    discreteDiv2 (discreteHess u) = biharmonicMat m n *ᵥ u := by
  rw [discreteDiv2_def, biharmonicMat_def, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Matrix.mulVec_mulVec]; rfl

@[simp] theorem transpose_laplacianMat : (laplacianMat m n)ᵀ = laplacianMat m n := by
  simp [laplacianMat_def, Matrix.transpose_add, Matrix.transpose_mul]

@[simp] theorem transpose_biharmonicMat : (biharmonicMat m n)ᵀ = biharmonicMat m n := by
  simp [biharmonicMat_def, Matrix.transpose_sum, Matrix.transpose_mul]

/-- Exact operator-square identity on the 2D periodic torus: `(∇²)ᵀ ∇² = (-div ∇)²`. -/
theorem biharmonicMat_eq_laplacianMat_sq :
    biharmonicMat m n = laplacianMat m n * laplacianMat m n := by
  rw [biharmonicMat_def, Fin.sum_univ_four, laplacianMat_def]; dsimp only [hessCompMat]
  set Dx := Matrix.bccb2D (dxPosKernel m n); set Dy := Matrix.bccb2D (dyPosKernel m n)
  set DxN := Matrix.bccb2D (dxNegKernel m n); set DyN := Matrix.bccb2D (dyNegKernel m n)
  set Lx := Dxᵀ * Dx; set Ly := Dyᵀ * Dy
  have hDxN : DxN = -Dxᵀ := by rw [transpose_bccb2D_dxPosKernel, neg_neg]
  have hDyN : DyN = -Dyᵀ := by rw [transpose_bccb2D_dyPosKernel, neg_neg]
  have hLx_comm_DyT : Dyᵀ * Lx = Lx * Dyᵀ := by
    dsimp [Lx]; rw [transpose_bccb2D, transpose_bccb2D, Matrix.bccb2D_mul, bccb2D_mul_comm]
  have hLx_comm_Ly : Ly * Lx = Lx * Ly := by
    dsimp [Lx, Ly]; rw [transpose_bccb2D, transpose_bccb2D, Matrix.bccb2D_mul, Matrix.bccb2D_mul,
      bccb2D_mul_comm]
  have ht1 : (DxN * Dx)ᵀ * (DxN * Dx) = Lx * Lx := by
    rw [show DxN * Dx = -Lx by rw [hDxN, Matrix.neg_mul], Matrix.transpose_neg,
      show Lxᵀ = Lx by simp [Lx, Matrix.transpose_mul], Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have ht2 : (DxN * Dy)ᵀ * (DxN * Dy) = Lx * Ly := by
    have hN : DxNᵀ * DxN = Lx := by
      rw [transpose_bccb2D_dxNegKernel, hDxN, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      dsimp [Lx]; rw [transpose_bccb2D, bccb2D_mul_comm]
    calc (DxN * Dy)ᵀ * (DxN * Dy)
        = Dyᵀ * (DxNᵀ * DxN) * Dy := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Lx * Ly := by rw [hN, hLx_comm_DyT, Matrix.mul_assoc]
  have ht3 : (Dy * DxN)ᵀ * (Dy * DxN) = Ly * Lx := by
    rw [show Dy * DxN = DxN * Dy from bccb2D_mul_comm _ _, ht2, hLx_comm_Ly]
  have ht4 : (Dy * DyN)ᵀ * (Dy * DyN) = Ly * Ly := by
    rw [show Dy * DyN = -Ly by rw [show Dy * DyN = DyN * Dy from bccb2D_mul_comm _ _, hDyN,
      Matrix.neg_mul], Matrix.transpose_neg, show Lyᵀ = Ly by simp [Ly, Matrix.transpose_mul],
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [ht1, ht2, ht3, ht4, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel

/-- Counterexample for Erratum 1 (`arXiv:1605.09116v1`, Section 3.2 line 293 vs. line 287): on
`Fin 3 × Fin 3`, the printed line-293 expression fails the adjointness identity against `∇²`,
whereas `discreteDiv2` satisfies it identically. -/
theorem exists_discreteDiv2_formula_discrepancy :
    let printedDiv2 : (Fin 3 × Fin 3 → EuclideanSpace ℝ (Fin 4)) → Fin 3 × Fin 3 → ℝ := fun w ↦
      dxNeg (dxPos (fun p ↦ w p 0)) + dxNeg (dyPos (fun p ↦ w p 1)) +
        dxPos (dxNeg (fun p ↦ w p 2)) + dyNeg (dyPos (fun p ↦ w p 3))
    ∃ (w : Fin 3 × Fin 3 → EuclideanSpace ℝ (Fin 4)) (u : Fin 3 × Fin 3 → ℝ),
      (∑ p : Fin 3 × Fin 3, printedDiv2 w p * u p) ≠
        (∑ p : Fin 3 × Fin 3, ⟪w p, discreteHess u p⟫_ℝ) ∧
      (∑ p : Fin 3 × Fin 3, discreteDiv2 w p * u p) =
        (∑ p : Fin 3 × Fin 3, ⟪w p, discreteHess u p⟫_ℝ) := by
  dsimp only
  let u : Fin 3 × Fin 3 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  let w : Fin 3 × Fin 3 → EuclideanSpace ℝ (Fin 4) :=
    fun p ↦ WithLp.toLp 2 fun l ↦ if l = 2 then u p else 0
  refine ⟨w, u, ?_, sum_discreteDiv2_mul_eq_inner_discreteHess w u⟩
  have hw0 : (fun q ↦ w q 0) = 0 := by ext q; simp [w]
  have hw1 : (fun q ↦ w q 1) = 0 := by ext q; simp [w]
  have hw2 : (fun q ↦ w q 2) = u := by ext q; simp [w]
  have hw3 : (fun q ↦ w q 3) = 0 := by ext q; simp [w]
  have h10 : ((1 : Fin 3), (0 : Fin 3)) ≠ (0, 0) := by decide
  have hlhs : (∑ p : Fin 3 × Fin 3,
      (dxNeg (dxPos (fun q ↦ w q 0)) + dxNeg (dyPos (fun q ↦ w q 1)) +
        dxPos (dxNeg (fun q ↦ w q 2)) + dyNeg (dyPos (fun q ↦ w q 3))) p * u p) = -2 := by
    rw [hw0, hw1, hw2, hw3]
    simp only [u, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.add_apply, dxPos_apply, dyPos_apply, dxNeg_apply, dyNeg_apply, Pi.zero_apply, sub_zero,
      add_sub_cancel_right]
    simp [h10]
    norm_num
  have hrhs : (∑ p : Fin 3 × Fin 3, ⟪w p, discreteHess u p⟫_ℝ) = -1 := by
    rw [← sum_discreteDiv2_mul_eq_inner_discreteHess, discreteDiv2_eq_coords, hw0, hw1, hw2, hw3]
    simp only [u, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.add_apply, dxPos_apply, dyPos_apply, dxNeg_apply, dyNeg_apply, Pi.zero_apply, sub_zero]
    simp [h10]
  rw [hlhs, hrhs]; norm_num

/-- Counterexample for Erratum 2 (`arXiv:1605.09116v1`, Remark 3.1 line 458): on any periodic
`Fin m × Fin n` grid, nonzero constant images lie in `ker(∇) ∩ ker(∇²)`, so neither `discreteGrad`
nor `discreteHess` is injective. -/
theorem exists_nonzero_const_mem_ker_grad_hess :
    (∃ u : Fin m × Fin n → ℝ, u ≠ 0 ∧ discreteGrad u = 0 ∧ discreteHess u = 0) ∧
      ¬ Function.Injective (discreteGrad (m := m) (n := n)) ∧
      ¬ Function.Injective (discreteHess (m := m) (n := n)) := by
  let u : Fin m × Fin n → ℝ := fun _ ↦ 1
  have hu_ne : u ≠ 0 := fun h ↦ by simpa [u] using congrFun h (0, 0)
  have hgrad : discreteGrad u = 0 := by
    ext p l; fin_cases l <;> simp [discreteGrad_apply, u]
  have hhess : discreteHess u = 0 := by
    ext p l; fin_cases l <;> simp [discreteHess_apply, ← Matrix.mulVec_mulVec, u]
  have hgrad0 : discreteGrad (0 : Fin m × Fin n → ℝ) = 0 := by
    ext p l; simp [discreteGrad_apply]
  have hhess0 : discreteHess (0 : Fin m × Fin n → ℝ) = 0 := by
    ext p l; simp [discreteHess_apply]
  exact ⟨⟨u, hu_ne, hgrad, hhess⟩,
    fun hinj ↦ hu_ne (hinj (hgrad.trans hgrad0.symm)),
    fun hinj ↦ hu_ne (hinj (hhess.trans hhess0.symm))⟩

end DiscreteOperators

end Papers.arxiv_1605_09116
