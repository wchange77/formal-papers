module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisha Dayag, Kevin Bui, Fredrick Park,
   Jack Xin, "An Image Segmentation Model with Transformed Total Variation", arXiv:2406.00571
   (v1), https://arxiv.org/abs/2406.00571v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import PaperLib.Analysis.Fourier.CircularConvolution2D

/-!
# Discrete Image Spaces, Finite Difference Operators, and 2D DFT

Formalizes the discrete Euclidean image space `X := ℝ^{m × n}`, discrete gradient space
`Y := X × X`, periodic forward finite difference operators `∇_x`, `∇_y`, discrete gradient `∇`,
discrete gradient adjoint `∇^⊤`, discrete Laplacian `Δ = -∇^⊤ ∇`, coercivity, self-adjointness,
and invertibility of the Helmholtz operator `β₁ I - β₂ Δ`, and the unitary 2D discrete Fourier
transform `ℱ` (via `Matrix.unitaryDFT2D`) with exact inversion and spectral diagonalization of
`Δ` and `β₁ I - β₂ Δ`.

## Main declarations

* `ImageSpace`, `GradSpace`, `mkImage`, `mkGrad`, `mkImage_apply`, `mkGrad_fst`, `mkGrad_snd`,
  `inner_imageSpace_eq_sum`, `norm_sq_imageSpace_eq_sum`, `inner_gradSpace_eq_sum`,
  `norm_sq_gradSpace_eq_sum`
* `diffX`, `diffX_apply`, `diffY`, `diffY_apply`, `discreteGrad`, `discreteGrad_fst`,
  `discreteGrad_snd`, `discreteGradAdjoint`, `discreteGradAdjoint_apply`, `discreteLaplacian`,
  `discreteLaplacian_apply`, `inner_diffX_eq`, `inner_diffY_eq`,
  `inner_discreteGrad_eq_inner_discreteGradAdjoint`, `discreteLaplacian_eq_neg_adjoint_grad`,
  `inner_neg_discreteLaplacian_eq`, `inner_neg_discreteLaplacian_self_nonneg`, `helmholtzOp`,
  `helmholtzOp_def`, `helmholtzOp_apply`, `inner_helmholtzOp_eq_comm`,
  `inner_helmholtzOp_self_ge`, `helmholtzOp_injective`, `helmholtzOpEquiv`
* `dft2D`, `dft2D_def`, `dft2D_apply`, `idft2D`, `idft2D_def`, `idft2D_apply`, `idft2D_dft2D`,
  `dft2D_idft2D`, `dft2D_shiftX`, `dft2D_shiftY`, `laplacianMultiplier`,
  `laplacianMultiplier_def`, `laplacianMultiplier_nonpos`, `helmholtzMultiplier_pos`,
  `dft2D_discreteLaplacian`, `helmholtzFourierSolve`, `helmholtzFourierSolve_def`,
  `helmholtzFourierSolve_apply`, `helmholtzOp_helmholtzFourierSolve`,
  `helmholtzFourierSolve_helmholtzOp`, `helmholtzFourierSolve_eq_symm`

## Source correspondence

`arXiv:2406.00571v1` (`conference_101719.tex`):

* Section 2 (discrete spaces `X`, `Y`, and gradient `∇`): `ImageSpace`, `GradSpace`, `diffX`,
  `diffY`, `discreteGrad`.
* Section 2 (Helmholtz subproblem `(β₁ I - β₂ Δ) v_k = r` and periodic DFT solution):
  `discreteGradAdjoint`, `discreteLaplacian`, `helmholtzOp`, `helmholtzOpEquiv`, `dft2D`,
  `idft2D`, `laplacianMultiplier`, `dft2D_discreteLaplacian`, `helmholtzFourierSolve`,
  `helmholtzOp_helmholtzFourierSolve`, `helmholtzFourierSolve_eq_symm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00571

open scoped InnerProductSpace Matrix

/-! ### 1. Discrete image and gradient spaces -/

/-- The discrete `m × n` real image space `ℝ^{m × n}` with the Euclidean `L²` inner product. -/
abbrev ImageSpace (m n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m × Fin n)

/-- The discrete gradient space `X × X` equipped with the `L²` product inner product. -/
abbrev GradSpace (m n : ℕ) : Type :=
  WithLp 2 (ImageSpace m n × ImageSpace m n)

/-- Constructs an element of `ImageSpace m n` from a two-index array `Fin m → Fin n → ℝ`. -/
def mkImage {m n : ℕ} (f : Fin m → Fin n → ℝ) : ImageSpace m n :=
  WithLp.toLp 2 (fun p ↦ f p.1 p.2)

/-- Unfolding identity for `mkImage`. -/
theorem mkImage_def {m n : ℕ} (f : Fin m → Fin n → ℝ) :
    mkImage f = WithLp.toLp 2 (fun p ↦ f p.1 p.2) :=
  rfl

/-- Constructs an element of `GradSpace m n` from horizontal and vertical components. -/
def mkGrad {m n : ℕ} (p₁ p₂ : ImageSpace m n) : GradSpace m n :=
  WithLp.toLp 2 (p₁, p₂)

/-- Unfolding identity for `mkGrad`. -/
theorem mkGrad_def {m n : ℕ} (p₁ p₂ : ImageSpace m n) :
    mkGrad p₁ p₂ = WithLp.toLp 2 (p₁, p₂) :=
  rfl

/-- Pixel evaluation of `mkImage f`. -/
@[simp]
theorem mkImage_apply {m n : ℕ} (f : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    mkImage f (i, j) = f i j :=
  rfl

/-- First (horizontal) component of `mkGrad p₁ p₂`. -/
@[simp]
theorem mkGrad_fst {m n : ℕ} (p₁ p₂ : ImageSpace m n) :
    (mkGrad p₁ p₂).fst = p₁ :=
  rfl

/-- Second (vertical) component of `mkGrad p₁ p₂`. -/
@[simp]
theorem mkGrad_snd {m n : ℕ} (p₁ p₂ : ImageSpace m n) :
    (mkGrad p₁ p₂).snd = p₂ :=
  rfl

/-- The inner product on `ImageSpace m n` equals the double sum of pointwise products. -/
theorem inner_imageSpace_eq_sum {m n : ℕ} (u v : ImageSpace m n) :
    ⟪u, v⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n, u (i, j) * v (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The squared norm on `ImageSpace m n` equals the double sum of squared pixel entries. -/
theorem norm_sq_imageSpace_eq_sum {m n : ℕ} (u : ImageSpace m n) :
    ‖u‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, u (i, j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

/-- The inner product on `GradSpace m n` decomposes into horizontal and vertical inner products. -/
theorem inner_gradSpace_eq_sum {m n : ℕ} (p q : GradSpace m n) :
    ⟪p, q⟫_ℝ = ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ :=
  rfl

/-- The squared norm on `GradSpace m n` equals the sum of squared component norms. -/
theorem norm_sq_gradSpace_eq_sum {m n : ℕ} (p : GradSpace m n) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p

/-! ### 2. Periodic finite difference operators and Helmholtz invertibility -/

private lemma sum_fin_mul_add_one_sub {k : ℕ} [NeZero k] (f g : Fin k → ℝ) :
    ∑ i : Fin k, f i * (g (i + 1) - g i) =
      ∑ i : Fin k, (f (i - 1) - f i) * g i := by
  have hshift : ∑ i : Fin k, f i * g (i + 1) = ∑ i : Fin k, f (i - 1) * g i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin k))
      (fun i ↦ f i * g (i + 1)) (fun i ↦ f (i - 1) * g i)
      fun i ↦ by simp [add_sub_cancel_right]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hshift, sub_mul]
  rw [Finset.sum_sub_distrib]

/-- Horizontal periodic forward difference operator `(∇_x u)_{i,j} = u_{i+1,j} - u_{i,j}`. -/
def diffX {m n : ℕ} [NeZero m] : ImageSpace m n →ₗ[ℝ] ImageSpace m n where
  toFun u := mkImage fun i j ↦ u (i + 1, j) - u (i, j)
  map_add' u v := by ext ⟨i, j⟩; simp; ring
  map_smul' c u := by ext ⟨i, j⟩; simp; ring

/-- Pixel evaluation of `diffX u`. -/
@[simp]
theorem diffX_apply {m n : ℕ} [NeZero m] (u : ImageSpace m n) (i : Fin m) (j : Fin n) :
    diffX u (i, j) = u (i + 1, j) - u (i, j) :=
  rfl

/-- Summation by parts for the horizontal periodic difference operator `diffX`. -/
theorem inner_diffX_eq {m n : ℕ} [NeZero m] (w v : ImageSpace m n) :
    ⟪w, diffX v⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n, (w (i - 1, j) - w (i, j)) * v (i, j) := by
  rw [inner_imageSpace_eq_sum]
  simp_rw [diffX_apply]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ ↦
    sum_fin_mul_add_one_sub (fun i ↦ w (i, j)) (fun i ↦ v (i, j))).trans ?_
  exact Finset.sum_comm

/-- Vertical periodic forward difference operator `(∇_y u)_{i,j} = u_{i,j+1} - u_{i,j}`. -/
def diffY {m n : ℕ} [NeZero n] : ImageSpace m n →ₗ[ℝ] ImageSpace m n where
  toFun u := mkImage fun i j ↦ u (i, j + 1) - u (i, j)
  map_add' u v := by ext ⟨i, j⟩; simp; ring
  map_smul' c u := by ext ⟨i, j⟩; simp; ring

/-- Pixel evaluation of `diffY u`. -/
@[simp]
theorem diffY_apply {m n : ℕ} [NeZero n] (u : ImageSpace m n) (i : Fin m) (j : Fin n) :
    diffY u (i, j) = u (i, j + 1) - u (i, j) :=
  rfl

/-- Summation by parts for the vertical periodic difference operator `diffY`. -/
theorem inner_diffY_eq {m n : ℕ} [NeZero n] (w v : ImageSpace m n) :
    ⟪w, diffY v⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n, (w (i, j - 1) - w (i, j)) * v (i, j) := by
  rw [inner_imageSpace_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [diffY_apply] using
    sum_fin_mul_add_one_sub (fun j ↦ w (i, j)) (fun j ↦ v (i, j))

section FiniteDifference

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Discrete gradient operator `∇ u = (∇_x u, ∇_y u)`. -/
def discreteGrad : ImageSpace m n →ₗ[ℝ] GradSpace m n where
  toFun u := mkGrad (diffX u) (diffY u)
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  map_smul' c u := by
    apply WithLp.ofLp_injective 2
    ext <;> simp

/-- Horizontal component of `discreteGrad u`. -/
@[simp]
theorem discreteGrad_fst (u : ImageSpace m n) :
    (discreteGrad u).fst = diffX u :=
  rfl

/-- Vertical component of `discreteGrad u`. -/
@[simp]
theorem discreteGrad_snd (u : ImageSpace m n) :
    (discreteGrad u).snd = diffY u :=
  rfl

/-- Discrete gradient transpose (Hilbert adjoint) operator `∇^⊤ : GradSpace m n →ₗ[ℝ]
ImageSpace m n` satisfying `⟪p, ∇ v⟫ = ⟪∇^⊤ p, v⟫`. -/
def discreteGradAdjoint : GradSpace m n →ₗ[ℝ] ImageSpace m n where
  toFun p := mkImage fun i j ↦
    (p.fst (i - 1, j) - p.fst (i, j)) + (p.snd (i, j - 1) - p.snd (i, j))
  map_add' p q := by ext ⟨i, j⟩; simp; ring
  map_smul' c p := by ext ⟨i, j⟩; simp; ring

/-- Pixel evaluation of `discreteGradAdjoint p`. -/
@[simp]
theorem discreteGradAdjoint_apply (p : GradSpace m n) (i : Fin m) (j : Fin n) :
    discreteGradAdjoint p (i, j) =
      (p.fst (i - 1, j) - p.fst (i, j)) + (p.snd (i, j - 1) - p.snd (i, j)) :=
  rfl

/-- Discrete periodic five-point Laplacian `Δ = -∇^⊤ ∇`. -/
def discreteLaplacian : ImageSpace m n →ₗ[ℝ] ImageSpace m n where
  toFun u := mkImage fun i j ↦
    (u (i + 1, j) - 2 * u (i, j) + u (i - 1, j)) +
      (u (i, j + 1) - 2 * u (i, j) + u (i, j - 1))
  map_add' u v := by ext ⟨i, j⟩; simp; ring
  map_smul' c u := by ext ⟨i, j⟩; simp; ring

/-- Pixel evaluation of `discreteLaplacian u`. -/
@[simp]
theorem discreteLaplacian_apply (u : ImageSpace m n) (i : Fin m) (j : Fin n) :
    discreteLaplacian u (i, j) =
      (u (i + 1, j) - 2 * u (i, j) + u (i - 1, j)) +
        (u (i, j + 1) - 2 * u (i, j) + u (i, j - 1)) :=
  rfl

/-- Adjoint identity `⟪p, ∇ v⟫ = ⟪∇^⊤ p, v⟫` between `discreteGrad` and `discreteGradAdjoint`. -/
theorem inner_discreteGrad_eq_inner_discreteGradAdjoint
    (p : GradSpace m n) (v : ImageSpace m n) :
    ⟪p, discreteGrad v⟫_ℝ = ⟪discreteGradAdjoint p, v⟫_ℝ := by
  rw [inner_gradSpace_eq_sum, discreteGrad_fst, discreteGrad_snd,
    inner_diffX_eq, inner_diffY_eq, inner_imageSpace_eq_sum]
  simp_rw [discreteGradAdjoint_apply, add_mul, Finset.sum_add_distrib]

/-- Factorization `Δ v = -∇^⊤ (∇ v)` of the discrete Laplacian. -/
theorem discreteLaplacian_eq_neg_adjoint_grad (v : ImageSpace m n) :
    discreteLaplacian v = - discreteGradAdjoint (discreteGrad v) := by
  ext ⟨i, j⟩
  simp [sub_add_cancel]
  ring

/-- Weak form `⟪-Δ v, w⟫ = ⟪∇ v, ∇ w⟫` of the negative discrete Laplacian. -/
theorem inner_neg_discreteLaplacian_eq (v w : ImageSpace m n) :
    ⟪- discreteLaplacian v, w⟫_ℝ = ⟪discreteGrad v, discreteGrad w⟫_ℝ := by
  rw [discreteLaplacian_eq_neg_adjoint_grad, neg_neg,
    ← inner_discreteGrad_eq_inner_discreteGradAdjoint]

/-- Positive semidefiniteness `0 ≤ ⟪-Δ v, v⟫` of the negative discrete Laplacian. -/
theorem inner_neg_discreteLaplacian_self_nonneg (v : ImageSpace m n) :
    0 ≤ ⟪- discreteLaplacian v, v⟫_ℝ := by
  rw [inner_neg_discreteLaplacian_eq]
  exact real_inner_self_nonneg

/-- The Helmholtz linear operator `β₁ I - β₂ Δ` arising in the quadratic `v`-subproblem. -/
def helmholtzOp (β₁ β₂ : ℝ) : ImageSpace m n →ₗ[ℝ] ImageSpace m n :=
  β₁ • LinearMap.id - β₂ • discreteLaplacian

/-- Definitional expression `helmholtzOp β₁ β₂ = β₁ • id - β₂ • Δ`. -/
theorem helmholtzOp_def (β₁ β₂ : ℝ) :
    helmholtzOp (m := m) (n := n) β₁ β₂ = β₁ • LinearMap.id - β₂ • discreteLaplacian :=
  rfl

/-- Pointwise evaluation of `(β₁ I - β₂ Δ) u` at pixel `(i, j)`. -/
theorem helmholtzOp_apply (β₁ β₂ : ℝ) (u : ImageSpace m n) (i : Fin m) (j : Fin n) :
    helmholtzOp β₁ β₂ u (i, j) = β₁ * u (i, j) - β₂ * discreteLaplacian u (i, j) := by
  simp [helmholtzOp]

/-- Self-adjointness `⟪(β₁ I - β₂ Δ) u, v⟫ = ⟪u, (β₁ I - β₂ Δ) v⟫` of `helmholtzOp`. -/
theorem inner_helmholtzOp_eq_comm (β₁ β₂ : ℝ) (u v : ImageSpace m n) :
    ⟪helmholtzOp β₁ β₂ u, v⟫_ℝ = ⟪u, helmholtzOp β₁ β₂ v⟫_ℝ := by
  have hlap : ⟪-discreteLaplacian u, v⟫_ℝ = ⟪u, -discreteLaplacian v⟫_ℝ := by
    rw [inner_neg_discreteLaplacian_eq u v, real_inner_comm (-discreteLaplacian v) u,
      inner_neg_discreteLaplacian_eq v u, real_inner_comm (discreteGrad v) (discreteGrad u)]
  rw [helmholtzOp_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smul_apply, sub_eq_add_neg, ← smul_neg, inner_add_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, hlap,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
    sub_eq_add_neg, ← smul_neg, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_comm v u]

/-- Lower bound `β₁ ‖v‖² ≤ ⟪(β₁ I - β₂ Δ) v, v⟫` for any `β₁ : ℝ` and `0 ≤ β₂`. -/
theorem inner_helmholtzOp_self_ge (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (v : ImageSpace m n) :
    β₁ * ‖v‖ ^ 2 ≤ ⟪helmholtzOp β₁ β₂ v, v⟫_ℝ := by
  have h1 : ⟪helmholtzOp β₁ β₂ v, v⟫_ℝ =
      β₁ * ‖v‖ ^ 2 + β₂ * ⟪- discreteLaplacian v, v⟫_ℝ := by
    rw [helmholtzOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smul_apply, sub_eq_add_neg, ← smul_neg, inner_add_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have h2 : 0 ≤ β₂ * ⟪- discreteLaplacian v, v⟫_ℝ :=
    mul_nonneg hβ₂ (inner_neg_discreteLaplacian_self_nonneg v)
  linarith

/-- Injectivity of `β₁ I - β₂ Δ` for `0 < β₁` and `0 ≤ β₂`. -/
theorem helmholtzOp_injective {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) :
    Function.Injective (helmholtzOp (m := m) (n := n) β₁ β₂) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hle : β₁ * ‖v‖ ^ 2 ≤ 0 := by
    have h := inner_helmholtzOp_self_ge β₁ hβ₂ v
    rw [hv, inner_zero_left] at h
    exact h
  have hsq : ‖v‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hβ₁) (sq_nonneg ‖v‖)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Linear equivalence `ImageSpace m n ≃ₗ[ℝ] ImageSpace m n` induced by `β₁ I - β₂ Δ`
for `0 < β₁` and `0 ≤ β₂`. -/
noncomputable def helmholtzOpEquiv (β₁ β₂ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) :
    ImageSpace m n ≃ₗ[ℝ] ImageSpace m n :=
  LinearEquiv.ofInjectiveEndo (helmholtzOp β₁ β₂) (helmholtzOp_injective hβ₁ hβ₂)

end FiniteDifference

/-! ### 3. 2D Discrete Fourier Transform and spectral Helmholtz solver -/

section Fourier

/-- Unitary 2D Discrete Fourier Transform `ℱ` on `Fin m × Fin n → ℂ`, backed by the canonical
matrix `Matrix.unitaryDFT2D m n`. -/
noncomputable def dft2D {m n : ℕ} :
    (Fin m × Fin n → ℂ) →ₗ[ℂ] (Fin m × Fin n → ℂ) :=
  Matrix.mulVecLin (Matrix.unitaryDFT2D m n)

/-- Unfolding identity for `dft2D`. -/
theorem dft2D_def {m n : ℕ} :
    dft2D (m := m) (n := n) = Matrix.mulVecLin (Matrix.unitaryDFT2D m n) :=
  rfl

/-- Pointwise evaluation of the 2D Discrete Fourier Transform `dft2D`. -/
theorem dft2D_apply {m n : ℕ} (u : Fin m × Fin n → ℂ) (ξ : Fin m × Fin n) :
    dft2D u ξ =
      (1 / Real.sqrt (m * n) : ℂ) *
        ∑ i : Fin m, ∑ j : Fin n,
          u (i, j) * Complex.exp (-2 * Real.pi * Complex.I *
            (((ξ.1 : ℕ) * (i : ℕ) : ℝ) / m + ((ξ.2 : ℕ) * (j : ℕ) : ℝ) / n)) := by
  rw [dft2D_def, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply, Matrix.unitaryDFT1D_apply]
  have hsqrt : (1 / Real.sqrt (m * n) : ℂ) = (Real.sqrt m : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ := by
    rw [one_div, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul, mul_inv, mul_comm]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I *
        (((ξ.1 : ℕ) * (i : ℕ) : ℝ) / m + ((ξ.2 : ℕ) * (j : ℕ) : ℝ) / n)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ.1.val : ℂ) * (i.val : ℂ) / (m : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ.2.val : ℂ) * (j.val : ℂ) / (n : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsqrt, hexp]
  ring

/-- Unitary 2D Inverse Discrete Fourier Transform `ℱ⁻¹` on `Fin m × Fin n → ℂ`, backed by
`(Matrix.unitaryDFT2D m n)ᴴ`. -/
noncomputable def idft2D {m n : ℕ} :
    (Fin m × Fin n → ℂ) →ₗ[ℂ] (Fin m × Fin n → ℂ) :=
  Matrix.mulVecLin (Matrix.unitaryDFT2D m n)ᴴ

/-- Unfolding identity for `idft2D`. -/
theorem idft2D_def {m n : ℕ} :
    idft2D (m := m) (n := n) = Matrix.mulVecLin (Matrix.unitaryDFT2D m n)ᴴ :=
  rfl

/-- Pointwise evaluation of the 2D Inverse Discrete Fourier Transform `idft2D`. -/
theorem idft2D_apply {m n : ℕ} (uHat : Fin m × Fin n → ℂ) (p : Fin m × Fin n) :
    idft2D uHat p =
      (1 / Real.sqrt (m * n) : ℂ) *
        ∑ ξ₁ : Fin m, ∑ ξ₂ : Fin n,
          uHat (ξ₁, ξ₂) * Complex.exp (2 * Real.pi * Complex.I *
            (((ξ₁ : ℕ) * (p.1 : ℕ) : ℝ) / m + ((ξ₂ : ℕ) * (p.2 : ℕ) : ℝ) / n)) := by
  rw [idft2D_def, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ₂ _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply,
    Matrix.unitaryDFT1D_apply]
  simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  have hsqrt : (1 / Real.sqrt (m * n) : ℂ) = (Real.sqrt m : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ := by
    rw [one_div, Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul, mul_inv, mul_comm]
  have hc₁ : starRingEnd ℂ
      (-(2 * Real.pi * Complex.I * (ξ₁.val : ℂ) * (p.1.val : ℂ) / (m : ℂ))) =
      2 * Real.pi * Complex.I * (ξ₁.val : ℂ) * (p.1.val : ℂ) / (m : ℂ) := by
    simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    ring
  have hc₂ : starRingEnd ℂ
      (-(2 * Real.pi * Complex.I * (ξ₂.val : ℂ) * (p.2.val : ℂ) / (n : ℂ))) =
      2 * Real.pi * Complex.I * (ξ₂.val : ℂ) * (p.2.val : ℂ) / (n : ℂ) := by
    simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast]
    ring
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I *
        (((ξ₁ : ℕ) * (p.1 : ℕ) : ℝ) / m + ((ξ₂ : ℕ) * (p.2 : ℕ) : ℝ) / n)) =
        Complex.exp (2 * Real.pi * Complex.I * (ξ₁.val : ℂ) * (p.1.val : ℂ) / (m : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ₂.val : ℂ) * (p.2.val : ℂ) / (n : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hc₁, hc₂, hsqrt, hexp]
  ring

/-- Exact inversion `ℱ⁻¹ (ℱ u) = u` for the 2D Discrete Fourier Transform. -/
theorem idft2D_dft2D {m n : ℕ} [NeZero m] [NeZero n] (u : Fin m × Fin n → ℂ) :
    idft2D (dft2D u) = u := by
  rw [idft2D_def, dft2D_def, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  exact Matrix.unitaryDFT2D_conjTranspose_mulVec_self m n u

/-- Exact inversion `ℱ (ℱ⁻¹ uHat) = uHat` for the 2D Discrete Fourier Transform. -/
theorem dft2D_idft2D {m n : ℕ} [NeZero m] [NeZero n] (uHat : Fin m × Fin n → ℂ) :
    dft2D (idft2D uHat) = uHat := by
  rw [dft2D_def, idft2D_def, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  exact Matrix.unitaryDFT2D_mulVec_conjTranspose_self m n uHat

private lemma exp_neg_two_pi_I_mul_neg_one_fin {k : ℕ} [NeZero k] (ξ : Fin k) :
    Complex.exp (-(2 * Real.pi * Complex.I * (ξ.val : ℂ) * ((-1 : Fin k).val : ℂ) / (k : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℕ) : ℝ) / k) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rcases eq_or_ne k 1 with rfl | hk1
  · have hξ : ξ = 0 := Fin.eq_zero ξ
    subst hξ
    simp
  · have hk_gt : 1 < k := Nat.lt_of_le_of_ne (NeZero.pos k) hk1.symm
    have h1 : ((1 : Fin k).val : ℕ) = 1 := Nat.mod_eq_of_lt hk_gt
    have h1ne : (1 : Fin k) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      rw [h1, Fin.val_zero] at this
      exact one_ne_zero this
    have hneg1 : ((-1 : Fin k).val : ℕ) = k - 1 := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h h1ne), h1]
    have hneg1C : ((-1 : Fin k).val : ℂ) = (k : ℂ) - 1 := by
      rw [hneg1, Nat.cast_sub (NeZero.pos k), Nat.cast_one]
    have harg :
        -(2 * Real.pi * Complex.I * (ξ.val : ℂ) * ((-1 : Fin k).val : ℂ) / (k : ℂ)) =
          2 * Real.pi * Complex.I * ((ξ : ℕ) : ℝ) / k +
            ((-(ξ.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hneg1C]
      push_cast
      field_simp [hkC]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Horizontal periodic Fourier shift property:
`ℱ(u(· + 1, ·))(ξ₁, ξ₂) = exp(2πi ξ₁ / m) (ℱ u)(ξ₁, ξ₂)`. -/
theorem dft2D_shiftX {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m × Fin n → ℂ) (ξ : Fin m × Fin n) :
    dft2D (fun p ↦ u (p.1 + 1, p.2)) ξ =
      Complex.exp (2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m) * dft2D u ξ := by
  have hshift : (fun p : Fin m × Fin n ↦ u (p.1 + 1, p.2)) =
      Matrix.circShift2D ((-1 : Fin m), (0 : Fin n)) u := by
    ext ⟨i, j⟩
    simp [Matrix.circShift2D_apply, sub_neg_eq_add]
  rw [hshift, dft2D_def, Matrix.mulVecLin_apply,
    Matrix.unitaryDFT2D_mulVec_circShift2D ((-1 : Fin m), (0 : Fin n)) u ξ]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  rw [exp_neg_two_pi_I_mul_neg_one_fin ξ.1, Matrix.mulVecLin_apply]

/-- Vertical periodic Fourier shift property:
`ℱ(u(·, · + 1))(ξ₁, ξ₂) = exp(2πi ξ₂ / n) (ℱ u)(ξ₁, ξ₂)`. -/
theorem dft2D_shiftY {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m × Fin n → ℂ) (ξ : Fin m × Fin n) :
    dft2D (fun p ↦ u (p.1, p.2 + 1)) ξ =
      Complex.exp (2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n) * dft2D u ξ := by
  have hshift : (fun p : Fin m × Fin n ↦ u (p.1, p.2 + 1)) =
      Matrix.circShift2D ((0 : Fin m), (-1 : Fin n)) u := by
    ext ⟨i, j⟩
    simp [Matrix.circShift2D_apply, sub_neg_eq_add]
  rw [hshift, dft2D_def, Matrix.mulVecLin_apply,
    Matrix.unitaryDFT2D_mulVec_circShift2D ((0 : Fin m), (-1 : Fin n)) u ξ]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, neg_zero, zero_sub]
  rw [exp_neg_two_pi_I_mul_neg_one_fin ξ.2, Matrix.mulVecLin_apply]

private lemma dft2D_shiftX_neg {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m × Fin n → ℂ) (ξ : Fin m × Fin n) :
    dft2D (fun p ↦ u (p.1 - 1, p.2)) ξ =
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m) * dft2D u ξ := by
  let v : Fin m × Fin n → ℂ := fun p ↦ u (p.1 - 1, p.2)
  have hv : (fun p ↦ v (p.1 + 1, p.2)) = u := by
    ext ⟨i, j⟩
    simp [v, add_sub_cancel_right]
  have hshift := dft2D_shiftX v ξ
  rw [hv] at hshift
  rw [hshift, ← mul_assoc, ← Complex.exp_add]
  have hzero : (-2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m +
      2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

private lemma dft2D_shiftY_neg {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin m × Fin n → ℂ) (ξ : Fin m × Fin n) :
    dft2D (fun p ↦ u (p.1, p.2 - 1)) ξ =
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n) * dft2D u ξ := by
  let v : Fin m × Fin n → ℂ := fun p ↦ u (p.1, p.2 - 1)
  have hv : (fun p ↦ v (p.1, p.2 + 1)) = u := by
    ext ⟨i, j⟩
    simp [v, add_sub_cancel_right]
  have hshift := dft2D_shiftY v ξ
  rw [hv] at hshift
  rw [hshift, ← mul_assoc, ← Complex.exp_add]
  have hzero : (-2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n +
      2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

/-- Spectral symbol (eigenvalue multiplier) of the periodic discrete Laplacian `Δ`
at frequency `ξ = (ξ₁, ξ₂)`: `-4 (sin²(π ξ₁ / m) + sin²(π ξ₂ / n))`. -/
noncomputable def laplacianMultiplier (m n : ℕ) (ξ : Fin m × Fin n) : ℝ :=
  -4 * (Real.sin (Real.pi * (ξ.1 : ℕ) / m) ^ 2 + Real.sin (Real.pi * (ξ.2 : ℕ) / n) ^ 2)

/-- Definitional formula for `laplacianMultiplier`. -/
theorem laplacianMultiplier_def (m n : ℕ) (ξ : Fin m × Fin n) :
    laplacianMultiplier m n ξ =
      -4 * (Real.sin (Real.pi * (ξ.1 : ℕ) / m) ^ 2 +
        Real.sin (Real.pi * (ξ.2 : ℕ) / n) ^ 2) :=
  rfl

/-- Nonpositivity of the discrete Laplacian Fourier multiplier. -/
theorem laplacianMultiplier_nonpos {m n : ℕ} (ξ : Fin m × Fin n) :
    laplacianMultiplier m n ξ ≤ 0 := by
  rw [laplacianMultiplier]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Strict positivity of the Helmholtz Fourier denominator `β₁ - β₂ λ(ξ)`
when `0 < β₁` and `0 ≤ β₂`. -/
theorem helmholtzMultiplier_pos {m n : ℕ} (ξ : Fin m × Fin n) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) :
    0 < β₁ - β₂ * laplacianMultiplier m n ξ := by
  have hmul : β₂ * laplacianMultiplier m n ξ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβ₂ (laplacianMultiplier_nonpos ξ)
  linarith

private lemma exp_sub_two_add_exp_neg_eq_neg_four_sin_sq (α : ℝ) :
    Complex.exp (2 * α * Complex.I) - 2 + Complex.exp (-2 * α * Complex.I) =
      ((-4 * Real.sin α ^ 2 : ℝ) : ℂ) := by
  have hsin : (2 * Complex.sin (α : ℂ)) ^ 2 =
      -((Complex.exp (-α * Complex.I) - Complex.exp (α * Complex.I)) ^ 2) := by
    rw [Complex.two_sin, mul_pow, Complex.I_sq]
    ring
  have h1 : Complex.exp (-α * Complex.I) ^ 2 = Complex.exp (-2 * α * Complex.I) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (α * Complex.I) ^ 2 = Complex.exp (2 * α * Complex.I) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have h3 : Complex.exp (-α * Complex.I) * Complex.exp (α * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_sin]
  calc
    Complex.exp (2 * α * Complex.I) - 2 + Complex.exp (-2 * α * Complex.I) =
        (Complex.exp (-α * Complex.I) - Complex.exp (α * Complex.I)) ^ 2 := by
      linear_combination -h1 - h2 + 2 * h3
    _ = -((2 * Complex.sin (α : ℂ)) ^ 2) := by rw [hsin, neg_neg]
    _ = -4 * Complex.sin (α : ℂ) ^ 2 := by ring

/-- Fourier diagonalization of the periodic discrete Laplacian:
`ℱ(Δ u)(ξ) = λ(ξ) (ℱ u)(ξ)`. -/
theorem dft2D_discreteLaplacian {m n : ℕ} [NeZero m] [NeZero n]
    (u : ImageSpace m n) (ξ : Fin m × Fin n) :
    dft2D (fun p ↦ (discreteLaplacian u p : ℂ)) ξ =
      (laplacianMultiplier m n ξ : ℂ) * dft2D (fun p ↦ (u p : ℂ)) ξ := by
  let uC : Fin m × Fin n → ℂ := fun p ↦ (u p : ℂ)
  have hdecomp : (fun p ↦ (discreteLaplacian u p : ℂ)) =
      ((fun p ↦ uC (p.1 + 1, p.2)) - (2 : ℂ) • uC + (fun p ↦ uC (p.1 - 1, p.2))) +
        ((fun p ↦ uC (p.1, p.2 + 1)) - (2 : ℂ) • uC + (fun p ↦ uC (p.1, p.2 - 1))) := by
    ext ⟨i, j⟩
    simp [uC]
  rw [hdecomp, map_add, map_add, map_sub, map_smul, map_add, map_sub, map_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dft2D_shiftX, dft2D_shiftX_neg, dft2D_shiftY, dft2D_shiftY_neg]
  have hx1 : (2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m : ℂ) =
      2 * ((Real.pi * (ξ.1 : ℕ) / m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hx2 : (-2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m : ℂ) =
      -2 * ((Real.pi * (ξ.1 : ℕ) / m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hy1 : (2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n : ℂ) =
      2 * ((Real.pi * (ξ.2 : ℕ) / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hy2 : (-2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n : ℂ) =
      -2 * ((Real.pi * (ξ.2 : ℕ) / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hx : Complex.exp (2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m) - 2 +
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m) =
      ((-4 * Real.sin (Real.pi * (ξ.1 : ℕ) / m) ^ 2 : ℝ) : ℂ) := by
    rw [hx1, hx2, exp_sub_two_add_exp_neg_eq_neg_four_sin_sq]
  have hy : Complex.exp (2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n) - 2 +
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n) =
      ((-4 * Real.sin (Real.pi * (ξ.2 : ℕ) / n) ^ 2 : ℝ) : ℂ) := by
    rw [hy1, hy2, exp_sub_two_add_exp_neg_eq_neg_four_sin_sq]
  have hmul :
      (Complex.exp (2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m) * dft2D uC ξ -
          2 * dft2D uC ξ +
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m) * dft2D uC ξ) +
        (Complex.exp (2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n) * dft2D uC ξ -
          2 * dft2D uC ξ +
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n) * dft2D uC ξ) =
        ((Complex.exp (2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m) - 2 +
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ.1 : ℕ) : ℝ) / m)) +
          (Complex.exp (2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n) - 2 +
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ.2 : ℕ) : ℝ) / n))) *
          dft2D uC ξ := by
    ring
  rw [hmul, hx, hy, ← Complex.ofReal_add]
  congr 2
  rw [laplacianMultiplier]
  ring

/-- Closed-form 2D DFT solver for `(β₁ I - β₂ Δ) v = r`:
`v = Re(ℱ⁻¹ (ℱ(r) / (β₁ - β₂ λ)))`. -/
noncomputable def helmholtzFourierSolve {m n : ℕ} (β₁ β₂ : ℝ) (r : ImageSpace m n) :
    ImageSpace m n :=
  WithLp.toLp 2 (fun p ↦ (idft2D (fun ξ ↦ dft2D (fun q ↦ (r q : ℂ)) ξ /
    ((β₁ - β₂ * laplacianMultiplier m n ξ : ℝ) : ℂ)) p).re)

/-- Unfolding identity for `helmholtzFourierSolve`. -/
theorem helmholtzFourierSolve_def {m n : ℕ} (β₁ β₂ : ℝ) (r : ImageSpace m n) :
    helmholtzFourierSolve β₁ β₂ r =
      WithLp.toLp 2 (fun p ↦ (idft2D (fun ξ ↦ dft2D (fun q ↦ (r q : ℂ)) ξ /
        ((β₁ - β₂ * laplacianMultiplier m n ξ : ℝ) : ℂ)) p).re) :=
  rfl

/-- Pixelwise evaluation of `helmholtzFourierSolve β₁ β₂ r` at `(i, j)`. -/
theorem helmholtzFourierSolve_apply {m n : ℕ} (β₁ β₂ : ℝ) (r : ImageSpace m n)
    (i : Fin m) (j : Fin n) :
    helmholtzFourierSolve β₁ β₂ r (i, j) =
      (idft2D (fun ξ ↦ dft2D (fun q ↦ (r q : ℂ)) ξ /
        ((β₁ - β₂ * laplacianMultiplier m n ξ : ℝ) : ℂ)) (i, j)).re :=
  rfl

/-- Left-inversion identity: the Fourier Helmholtz solver recovers `v` from `(β₁ I - β₂ Δ) v`
for `0 < β₁` and `0 ≤ β₂`. -/
theorem helmholtzFourierSolve_helmholtzOp {m n : ℕ} [NeZero m] [NeZero n]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (v : ImageSpace m n) :
    helmholtzFourierSolve β₁ β₂ (helmholtzOp β₁ β₂ v) = v := by
  have hdft : ∀ ξ : Fin m × Fin n,
      dft2D (fun q ↦ (helmholtzOp β₁ β₂ v q : ℂ)) ξ =
        ((β₁ - β₂ * laplacianMultiplier m n ξ : ℝ) : ℂ) *
          dft2D (fun q ↦ (v q : ℂ)) ξ := by
    intro ξ
    have hfun : (fun q ↦ (helmholtzOp β₁ β₂ v q : ℂ)) =
        (β₁ : ℂ) • (fun q ↦ (v q : ℂ)) -
          (β₂ : ℂ) • (fun q ↦ (discreteLaplacian v q : ℂ)) := by
      ext ⟨i, j⟩
      simp [helmholtzOp]
      ring
    rw [hfun, map_sub, map_smul, map_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dft2D_discreteLaplacian,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hdiv : (fun ξ ↦ dft2D (fun q ↦ (helmholtzOp β₁ β₂ v q : ℂ)) ξ /
      ((β₁ - β₂ * laplacianMultiplier m n ξ : ℝ) : ℂ)) =
      dft2D (fun q ↦ (v q : ℂ)) := by
    ext ξ
    rw [hdft ξ]
    have hne : ((β₁ - β₂ * laplacianMultiplier m n ξ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (helmholtzMultiplier_pos ξ hβ₁ hβ₂).ne'
    exact mul_div_cancel_left₀ _ hne
  ext ⟨i, j⟩
  simp only [helmholtzFourierSolve, hdiv, idft2D_dft2D, Complex.ofReal_re]

/-- Agreement of the closed-form 2D DFT Helmholtz solver with
`(helmholtzOpEquiv β₁ β₂ hβ₁ hβ₂).symm` for `0 < β₁` and `0 ≤ β₂`. -/
theorem helmholtzFourierSolve_eq_symm {m n : ℕ} [NeZero m] [NeZero n]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (r : ImageSpace m n) :
    helmholtzFourierSolve β₁ β₂ r = (helmholtzOpEquiv β₁ β₂ hβ₁ hβ₂).symm r := by
  let e : ImageSpace m n ≃ₗ[ℝ] ImageSpace m n := helmholtzOpEquiv β₁ β₂ hβ₁ hβ₂
  have he : helmholtzOp β₁ β₂ (e.symm r) = r := by
    change e (e.symm r) = r
    exact e.apply_symm_apply r
  conv_lhs => rw [← he]
  exact helmholtzFourierSolve_helmholtzOp hβ₁ hβ₂ (e.symm r)

/-- Right-inversion identity: `helmholtzFourierSolve β₁ β₂ r` solves `(β₁ I - β₂ Δ) v = r`
for `0 < β₁` and `0 ≤ β₂`. -/
theorem helmholtzOp_helmholtzFourierSolve {m n : ℕ} [NeZero m] [NeZero n]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (r : ImageSpace m n) :
    helmholtzOp β₁ β₂ (helmholtzFourierSolve β₁ β₂ r) = r := by
  rw [helmholtzFourierSolve_eq_symm hβ₁ hβ₂ r]
  exact (helmholtzOpEquiv β₁ β₂ hβ₁ hβ₂).apply_symm_apply r

end Fourier

end Papers.arxiv_2406_00571
