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

public import Papers.arxiv_1605_09116.PeriodicOperators

/-!
# Closed-Form 2D Periodic FFT Solver for the Split Bregman Normal System

Formalization under standard Lean axioms of the 2D BCCB spectral diagonalization and exact
real-valued 2D FFT normal-equation solver (Eq. `(3.21)`) for the Split Bregman $g$-subproblem
(Eq. `(3.15a)`), together with global quadratic optimality, uniqueness, and the factor-of-2
normalization discrepancy witness from Baoli Shi, Zhi-Feng Pang, and Jing Xu, *Image segmentation
based on the hybrid total variation model and the K-means clustering strategy*
(`arXiv:1605.09116v1`).

## Main declarations

- `Papers.arxiv_1605_09116.hybridNormalMat`, `Papers.arxiv_1605_09116.isBCCB2D_hybridNormalMat`,
  `Papers.arxiv_1605_09116.hybridNormalSymbol`,
  `Papers.arxiv_1605_09116.hybridNormalSymbol_pos`,
  `Papers.arxiv_1605_09116.hybridNormalMat_eq_dft_diag`: 2D BCCB normal matrix and unitary 2D DFT
  spectral diagonalization.
- `Papers.arxiv_1605_09116.fftNormalSolve`, `Papers.arxiv_1605_09116.fftNormalSolve_im_eq_zero`,
  `Papers.arxiv_1605_09116.hybridNormalMat_mulVec_fftNormalSolve`,
  `Papers.arxiv_1605_09116.fftNormalSolve_unique`,
  `Papers.arxiv_1605_09116.isMinOn_fftNormalSolve_subprobG`,
  `Papers.arxiv_1605_09116.fftNormalSolve_subprobG_unique`,
  `Papers.arxiv_1605_09116.exists_factor_two_discrepancy_eq37`: closed-form 2D FFT solver
  (Eq. `(3.21)`) and normalization discrepancy witness.

## Source correspondence

Anchored to `arXiv:1605.09116v1`: Section 3.2 (Eqs. `(3.15a)`, `(3.21)`, lines 466–482).

## Formalization notes

- Section 3.2, Eq. `(3.15a)` vs. Eq. `(3.21)`: Eq. `(3.15a)` writes `‖f - A g‖₂²` without `1/2`
  (`α = 2`), whereas Eq. `(3.21)` omits `2` (`α = 1`); unified via `α` and witnessed in
  `exists_factor_two_discrepancy_eq37`.
-/

public section

namespace Papers.arxiv_1605_09116

open scoped BigOperators InnerProductSpace Matrix

section PeriodicFFTSubproblem

private noncomputable def dftDiag {m n : ℕ} (d : Fin m × Fin n → ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  (Matrix.unitaryDFT2D m n)ᴴ * Matrix.diagonal d * Matrix.unitaryDFT2D m n

private lemma dftDiag_add {m n : ℕ} (d₁ d₂ : Fin m × Fin n → ℂ) :
    dftDiag d₁ + dftDiag d₂ = dftDiag (fun ξ ↦ d₁ ξ + d₂ ξ) := by
  simp only [dftDiag, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]

private lemma dftDiag_smul {m n : ℕ} (c : ℂ) (d : Fin m × Fin n → ℂ) :
    c • dftDiag d = dftDiag (fun ξ ↦ c * d ξ) := by
  ext p q; simp only [dftDiag, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Complex 2D Fourier eigenvalue symbol `√(m n) (F_{m,n} k)_ξ` of `Matrix.bccb2D k`. -/
noncomputable def bccbFourierSymbol {m' n' : ℕ} (k : Fin m' × Fin n' → ℝ)
    (ξ : Fin m' × Fin n') : ℂ :=
  (Real.sqrt ((m' * n' : ℕ) : ℝ) : ℂ) * (Matrix.unitaryDFT2D m' n' *ᵥ (fun p ↦ (k p : ℂ))) ξ

lemma bccbFourierSymbol_def {m' n' : ℕ} (k : Fin m' × Fin n' → ℝ) : bccbFourierSymbol k =
    fun ξ ↦ (Real.sqrt ((m' * n' : ℕ) : ℝ) : ℂ) *
      (Matrix.unitaryDFT2D m' n' *ᵥ (fun p ↦ (k p : ℂ))) ξ := by rfl

@[simp, grind =] lemma bccbFourierSymbol_apply {m' n' : ℕ} (k : Fin m' × Fin n' → ℝ)
    (ξ : Fin m' × Fin n') : bccbFourierSymbol k ξ = (Real.sqrt ((m' * n' : ℕ) : ℝ) : ℂ) *
      (Matrix.unitaryDFT2D m' n' *ᵥ (fun p ↦ (k p : ℂ))) ξ := by rfl

/-- Nonnegative real Fourier symbol `|λ_{D⁺_x}(ξ)|² + |λ_{D⁺_y}(ξ)|²` of `laplacianMat m n`. -/
noncomputable def laplacianFourierSymbol (m' n' : ℕ) [NeZero m'] [NeZero n']
    (ξ : Fin m' × Fin n') : ℝ :=
  ‖bccbFourierSymbol (dxPosKernel m' n') ξ‖ ^ 2 + ‖bccbFourierSymbol (dyPosKernel m' n') ξ‖ ^ 2

lemma laplacianFourierSymbol_def (m' n' : ℕ) [NeZero m'] [NeZero n'] :
    laplacianFourierSymbol m' n' =
      fun ξ ↦ ‖bccbFourierSymbol (dxPosKernel m' n') ξ‖ ^ 2 +
        ‖bccbFourierSymbol (dyPosKernel m' n') ξ‖ ^ 2 := by rfl

@[simp, grind =] lemma laplacianFourierSymbol_apply (m' n' : ℕ) [NeZero m'] [NeZero n']
    (ξ : Fin m' × Fin n') : laplacianFourierSymbol m' n' ξ =
      ‖bccbFourierSymbol (dxPosKernel m' n') ξ‖ ^ 2 +
        ‖bccbFourierSymbol (dyPosKernel m' n') ξ‖ ^ 2 := by rfl

/-- Normal matrix `α Aᵀ A + μ₁ (∇²)ᵀ ∇² + μ₂ (-div ∇) + μ₃ I` for the periodic `g`-subproblem. -/
def hybridNormalMat (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  α • ((Matrix.bccb2D kA)ᵀ * Matrix.bccb2D kA) + μ₁ • biharmonicMat m n +
    μ₂ • laplacianMat m n + μ₃ • 1

lemma hybridNormalMat_def (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    hybridNormalMat kA α μ₁ μ₂ μ₃ = α • ((Matrix.bccb2D kA)ᵀ * Matrix.bccb2D kA) +
      μ₁ • biharmonicMat m n + μ₂ • laplacianMat m n + μ₃ • 1 := by rfl

@[simp] theorem transpose_hybridNormalMat (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    (hybridNormalMat kA α μ₁ μ₂ μ₃)ᵀ = hybridNormalMat kA α μ₁ μ₂ μ₃ := by
  simp [hybridNormalMat_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- `laplacianMat m n` is a 2D BCCB matrix. -/
theorem isBCCB2D_laplacianMat : Matrix.IsBCCB2D (laplacianMat m n) := by
  rw [laplacianMat_def]
  exact ((Matrix.isBCCB2D_bccb2D _).transpose.mul (Matrix.isBCCB2D_bccb2D _)).add
    ((Matrix.isBCCB2D_bccb2D _).transpose.mul (Matrix.isBCCB2D_bccb2D _))

/-- `biharmonicMat m n` is a 2D BCCB matrix. -/
theorem isBCCB2D_biharmonicMat : Matrix.IsBCCB2D (biharmonicMat m n) := by
  rw [biharmonicMat_eq_laplacianMat_sq]; exact isBCCB2D_laplacianMat.mul isBCCB2D_laplacianMat

/-- The normal matrix `hybridNormalMat kA α μ₁ μ₂ μ₃` is a 2D BCCB matrix for any kernel `kA`. -/
theorem isBCCB2D_hybridNormalMat (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    Matrix.IsBCCB2D (hybridNormalMat kA α μ₁ μ₂ μ₃) :=
  ((((Matrix.isBCCB2D_bccb2D kA).transpose.mul (Matrix.isBCCB2D_bccb2D kA)).smul α).add
    (isBCCB2D_biharmonicMat.smul μ₁)).add (isBCCB2D_laplacianMat.smul μ₂) |>.add
    (Matrix.isBCCB2D_one.smul μ₃)

/-- Nonnegativity of `laplacianFourierSymbol`. -/
theorem laplacianFourierSymbol_nonneg (ξ : Fin m × Fin n) : 0 ≤ laplacianFourierSymbol m n ξ := by
  rw [laplacianFourierSymbol_apply]; positivity

/-- Real Fourier symbol `D(ξ) = α |λ_A(ξ)|² + μ₁ λ_Δ(ξ)² + μ₂ λ_Δ(ξ) + μ₃` of `hybridNormalMat`. -/
noncomputable def hybridNormalSymbol (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (ξ : Fin m × Fin n) : ℝ :=
  α * ‖bccbFourierSymbol kA ξ‖ ^ 2 + μ₁ * laplacianFourierSymbol m n ξ ^ 2 +
    μ₂ * laplacianFourierSymbol m n ξ + μ₃

lemma hybridNormalSymbol_def (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    hybridNormalSymbol kA α μ₁ μ₂ μ₃ = fun ξ ↦ α * ‖bccbFourierSymbol kA ξ‖ ^ 2 +
      μ₁ * laplacianFourierSymbol m n ξ ^ 2 + μ₂ * laplacianFourierSymbol m n ξ + μ₃ := by rfl

@[simp, grind =] lemma hybridNormalSymbol_apply (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (ξ : Fin m × Fin n) : hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ = α * ‖bccbFourierSymbol kA ξ‖ ^ 2 +
      μ₁ * laplacianFourierSymbol m n ξ ^ 2 + μ₂ * laplacianFourierSymbol m n ξ + μ₃ := by rfl

/-- Uniform lower bound `μ₃ ≤ hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ` across all 2D frequencies. -/
theorem le_hybridNormalSymbol (kA : Fin m × Fin n → ℝ) {α μ₁ μ₂ : ℝ} (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁)
    (hμ₂ : 0 ≤ μ₂) (μ₃ : ℝ) (ξ : Fin m × Fin n) : μ₃ ≤ hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ := by
  rw [hybridNormalSymbol_apply]; have h1 : 0 ≤ α * ‖bccbFourierSymbol kA ξ‖ ^ 2 := by positivity
  have h2 : 0 ≤ μ₁ * laplacianFourierSymbol m n ξ ^ 2 := by positivity
  linarith [mul_nonneg hμ₂ (laplacianFourierSymbol_nonneg ξ)]

/-- Strict positivity `0 < hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ` when `0 ≤ α, μ₁, μ₂` and `0 < μ₃`. -/
theorem hybridNormalSymbol_pos (kA : Fin m × Fin n → ℝ) {α μ₁ μ₂ μ₃ : ℝ} (hα : 0 ≤ α)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (ξ : Fin m × Fin n) :
    0 < hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ :=
  lt_of_lt_of_le hμ₃ (le_hybridNormalSymbol kA hα hμ₁ hμ₂ μ₃ ξ)

private lemma norm_bccbFourierSymbol_neg (k : Fin m × Fin n → ℝ) (ξ : Fin m × Fin n) :
    ‖bccbFourierSymbol k (-ξ.1, -ξ.2)‖ = ‖bccbFourierSymbol k ξ‖ := by
  have hstar : star (bccbFourierSymbol k ξ) = bccbFourierSymbol k (-ξ.1, -ξ.2) := by
    rw [bccbFourierSymbol_apply, bccbFourierSymbol_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, Matrix.star_unitaryDFT2D_mulVec_real, mul_comm]
  rw [← hstar, norm_star]

/-- Evenness of `hybridNormalSymbol` under 2D frequency negation `ξ ↦ (-ξ₁, -ξ₂)`. -/
theorem hybridNormalSymbol_neg (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) (ξ : Fin m × Fin n) :
    hybridNormalSymbol kA α μ₁ μ₂ μ₃ (-ξ.1, -ξ.2) = hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ := by
  simp only [hybridNormalSymbol_apply, laplacianFourierSymbol_apply, norm_bccbFourierSymbol_neg]

private lemma dftDiag_mul (d₁ d₂ : Fin m × Fin n → ℂ) :
    dftDiag d₁ * dftDiag d₂ = dftDiag (fun ξ ↦ d₁ ξ * d₂ ξ) := by
  calc dftDiag d₁ * dftDiag d₂ = (Matrix.unitaryDFT2D m n)ᴴ * Matrix.diagonal d₁ *
          (Matrix.unitaryDFT2D m n * (Matrix.unitaryDFT2D m n)ᴴ) *
          Matrix.diagonal d₂ * Matrix.unitaryDFT2D m n := by simp only [dftDiag, Matrix.mul_assoc]
    _ = (Matrix.unitaryDFT2D m n)ᴴ * (Matrix.diagonal d₁ * Matrix.diagonal d₂) *
          Matrix.unitaryDFT2D m n := by
          rw [Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = dftDiag (fun ξ ↦ d₁ ξ * d₂ ξ) := by rw [Matrix.diagonal_mul_diagonal]; rfl

private lemma map_ofReal_transpose_mul_bccb2D (k : Fin m × Fin n → ℝ) :
    ((Matrix.bccb2D k)ᵀ * Matrix.bccb2D k).map Complex.ofReal =
      dftDiag (fun ξ ↦ ((‖bccbFourierSymbol k ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have hmul : ((Matrix.bccb2D k)ᵀ * Matrix.bccb2D k).map Complex.ofReal =
      ((Matrix.bccb2D k).map Complex.ofReal)ᴴ * (Matrix.bccb2D k).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hB : (Matrix.bccb2D k).map Complex.ofReal = dftDiag (bccbFourierSymbol k) := by
    rw [show (Matrix.bccb2D k).map Complex.ofReal = Matrix.bccb2D (fun p ↦ (k p : ℂ)) by
      ext p q; simp [Matrix.bccb2D_apply],
      Matrix.bccb2D_eq_conjTranspose_mul_diagonal_mul_unitaryDFT2D]
    simp only [dftDiag, Complex.real_smul, bccbFourierSymbol_def]
  have hBT : ((Matrix.bccb2D k).map Complex.ofReal)ᴴ =
      dftDiag (fun ξ ↦ star (bccbFourierSymbol k ξ)) := by
    rw [hB, dftDiag, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]; rfl
  rw [hmul, hBT, hB, dftDiag_mul]; exact congrArg dftDiag (funext fun ξ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow])

/-- Exact unitary 2D DFT spectral diagonalization of `hybridNormalMat kA α μ₁ μ₂ μ₃`. -/
theorem hybridNormalMat_eq_dft_diag (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) :
    (hybridNormalMat kA α μ₁ μ₂ μ₃).map Complex.ofReal = (Matrix.unitaryDFT2D m n)ᴴ *
      Matrix.diagonal (fun ξ ↦ (hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ : ℂ)) *
      Matrix.unitaryDFT2D m n := by
  change (hybridNormalMat kA α μ₁ μ₂ μ₃).map Complex.ofReal =
    dftDiag (fun ξ ↦ (hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ : ℂ))
  have hlap : (laplacianMat m n).map Complex.ofReal =
      dftDiag (fun ξ ↦ (laplacianFourierSymbol m n ξ : ℂ)) := by
    rw [show (laplacianMat m n).map Complex.ofReal =
      ((Matrix.bccb2D (dxPosKernel m n))ᵀ * Matrix.bccb2D (dxPosKernel m n)).map Complex.ofReal +
      ((Matrix.bccb2D (dyPosKernel m n))ᵀ * Matrix.bccb2D (dyPosKernel m n)).map Complex.ofReal by
      ext p q; simp [laplacianMat_def],
      map_ofReal_transpose_mul_bccb2D, map_ofReal_transpose_mul_bccb2D, dftDiag_add]
    exact congrArg dftDiag (funext fun ξ ↦ by simp [laplacianFourierSymbol_apply])
  have hbih : (biharmonicMat m n).map Complex.ofReal =
      dftDiag (fun ξ ↦ ((laplacianFourierSymbol m n ξ ^ 2 : ℝ) : ℂ)) := by
    rw [biharmonicMat_eq_laplacianMat_sq, show (laplacianMat m n * laplacianMat m n).map
      Complex.ofReal = (laplacianMat m n).map Complex.ofReal * (laplacianMat m n).map Complex.ofReal
      by ext i j; simp [Matrix.mul_apply], hlap, dftDiag_mul]
    exact congrArg dftDiag (funext fun ξ ↦ by push_cast; ring)
  have hdecomp : (hybridNormalMat kA α μ₁ μ₂ μ₃).map Complex.ofReal =
      (α : ℂ) • ((Matrix.bccb2D kA)ᵀ * Matrix.bccb2D kA).map Complex.ofReal +
        (μ₁ : ℂ) • (biharmonicMat m n).map Complex.ofReal +
        (μ₂ : ℂ) • (laplacianMat m n).map Complex.ofReal +
        (μ₃ : ℂ) • dftDiag (fun _ ↦ (1 : ℂ)) := by
    rw [← show (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ).map Complex.ofReal =
      dftDiag (fun _ ↦ (1 : ℂ)) by
      rw [show (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ).map Complex.ofReal = 1 by
        ext p q; simp [Matrix.one_apply, apply_ite Complex.ofReal],
        dftDiag, Matrix.diagonal_one, Matrix.mul_one, Matrix.conjTranspose_mul_unitaryDFT2D]]
    ext p q; simp [hybridNormalMat_def, Matrix.one_apply, apply_ite Complex.ofReal]
  rw [hdecomp, map_ofReal_transpose_mul_bccb2D, hbih, hlap,
    dftDiag_smul, dftDiag_smul, dftDiag_smul, dftDiag_smul, dftDiag_add, dftDiag_add, dftDiag_add]
  exact congrArg dftDiag (funext fun ξ ↦ by simp [hybridNormalSymbol_apply])

/-- Complex inverse-DFT vector `F_{m,n}ᴴ ((F_{m,n} rhs) / D)` prior to extracting real parts. -/
noncomputable def fftNormalSolveComplex (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (rhs : Fin m × Fin n → ℝ) : Fin m × Fin n → ℂ :=
  (Matrix.unitaryDFT2D m n)ᴴ *ᵥ fun ξ ↦
    (Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ (rhs p : ℂ))) ξ / (hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ : ℂ)

/-- Closed-form 2D FFT solver `g = Re(F_{m,n}ᴴ ((F_{m,n} rhs) / D))` for the normal equation. -/
noncomputable def fftNormalSolve (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (rhs : Fin m × Fin n → ℝ) (p : Fin m × Fin n) : ℝ :=
  (fftNormalSolveComplex kA α μ₁ μ₂ μ₃ rhs p).re

lemma fftNormalSolve_def (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) (rhs : Fin m × Fin n → ℝ) :
    fftNormalSolve kA α μ₁ μ₂ μ₃ rhs =
      fun p ↦ (fftNormalSolveComplex kA α μ₁ μ₂ μ₃ rhs p).re := by rfl

@[simp, grind =] lemma fftNormalSolve_apply (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (rhs : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    fftNormalSolve kA α μ₁ μ₂ μ₃ rhs p = (fftNormalSolveComplex kA α μ₁ μ₂ μ₃ rhs p).re := by rfl

private lemma star_unitaryDFT2D_entry (ξ p : Fin m × Fin n) :
    star (Matrix.unitaryDFT2D m n ξ p) = Matrix.unitaryDFT2D m n (-ξ.1, -ξ.2) p := by
  let δ : Fin m × Fin n → ℝ := fun q ↦ if q = p then 1 else 0
  have hsingle : ∀ η : Fin m × Fin n,
      (Matrix.unitaryDFT2D m n *ᵥ (fun q ↦ (δ q : ℂ))) η = Matrix.unitaryDFT2D m n η p := fun η ↦ by
    simp only [δ, Matrix.mulVec, dotProduct, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  simpa only [hsingle] using Matrix.star_unitaryDFT2D_mulVec_real m n δ ξ

/-- For real `rhs`, the inverse-DFT vector `fftNormalSolveComplex` has zero imaginary part. -/
theorem fftNormalSolve_im_eq_zero (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (rhs : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    (fftNormalSolveComplex kA α μ₁ μ₂ μ₃ rhs p).im = 0 := by
  suffices hconj : star (fftNormalSolveComplex kA α μ₁ μ₂ μ₃ rhs p) =
      fftNormalSolveComplex kA α μ₁ μ₂ μ₃ rhs p from Complex.conj_eq_iff_im.mp hconj
  set w : Fin m × Fin n → ℂ := fun ξ ↦
    (Matrix.unitaryDFT2D m n *ᵥ (fun q ↦ (rhs q : ℂ))) ξ / (hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ : ℂ)
  have hw : ∀ ξ : Fin m × Fin n, star (w ξ) = w (-ξ.1, -ξ.2) := fun ξ ↦ by
    dsimp only [w]; rw [star_div₀, Matrix.star_unitaryDFT2D_mulVec_real, Complex.star_def,
      Complex.conj_ofReal, hybridNormalSymbol_neg]
  change star (((Matrix.unitaryDFT2D m n)ᴴ *ᵥ w) p) = ((Matrix.unitaryDFT2D m n)ᴴ *ᵥ w) p
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star, hw]
  refine (Fintype.sum_equiv (Equiv.neg (Fin m × Fin n)) _ _ fun ξ ↦ ?_).symm
  rw [Equiv.neg_apply, show -(ξ : Fin m × Fin n) = (-ξ.1, -ξ.2) from rfl, neg_neg, neg_neg,
    star_unitaryDFT2D_entry]

private lemma dft_mulVec_hybridNormalMat (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (g : Fin m × Fin n → ℝ) :
    Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ ((hybridNormalMat kA α μ₁ μ₂ μ₃ *ᵥ g) p : ℂ)) =
      fun ξ ↦ (hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ : ℂ) *
        (Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ (g p : ℂ))) ξ := by
  rw [show (fun p ↦ ((hybridNormalMat kA α μ₁ μ₂ μ₃ *ᵥ g) p : ℂ)) =
      (hybridNormalMat kA α μ₁ μ₂ μ₃).map Complex.ofReal *ᵥ (fun p ↦ (g p : ℂ)) by
      ext p; simp [Matrix.mulVec, dotProduct],
    hybridNormalMat_eq_dft_diag, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.one_mul, ← Matrix.mulVec_mulVec]
  ext ξ; rw [Matrix.mulVec_diagonal]

/-- Exact solution identity: `fftNormalSolve` solves `hybridNormalMat kA α μ₁ μ₂ μ₃ *ᵥ g = rhs`. -/
theorem hybridNormalMat_mulVec_fftNormalSolve (kA : Fin m × Fin n → ℝ) {α μ₁ μ₂ μ₃ : ℝ}
    (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (rhs : Fin m × Fin n → ℝ) :
    hybridNormalMat kA α μ₁ μ₂ μ₃ *ᵥ fftNormalSolve kA α μ₁ μ₂ μ₃ rhs = rhs := by
  set g := fftNormalSolve kA α μ₁ μ₂ μ₃ rhs
  have hofR : (fun p ↦ (g p : ℂ)) = fftNormalSolveComplex kA α μ₁ μ₂ μ₃ rhs :=
    funext fun p ↦ Complex.ext rfl (fftNormalSolve_im_eq_zero kA α μ₁ μ₂ μ₃ rhs p).symm
  have hfreq : Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ ((hybridNormalMat kA α μ₁ μ₂ μ₃ *ᵥ g) p : ℂ)) =
      Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ (rhs p : ℂ)) := by
    rw [dft_mulVec_hybridNormalMat, hofR, fftNormalSolveComplex,
      Matrix.unitaryDFT2D_mulVec_conjTranspose_self]
    ext ξ; exact mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (hybridNormalSymbol_pos kA hα hμ₁ hμ₂ hμ₃ ξ).ne')
  have hinv := congrArg ((Matrix.unitaryDFT2D m n)ᴴ *ᵥ ·) hfreq
  rw [Matrix.unitaryDFT2D_conjTranspose_mulVec_self,
    Matrix.unitaryDFT2D_conjTranspose_mulVec_self] at hinv
  ext p; exact Complex.ofReal_injective (congrFun hinv p)

/-- Uniqueness of the normal-system solution `hybridNormalMat *ᵥ g = rhs`. -/
theorem fftNormalSolve_unique (kA : Fin m × Fin n → ℝ) {α μ₁ μ₂ μ₃ : ℝ} (hα : 0 ≤ α)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (rhs g : Fin m × Fin n → ℝ) :
    hybridNormalMat kA α μ₁ μ₂ μ₃ *ᵥ g = rhs ↔ g = fftNormalSolve kA α μ₁ μ₂ μ₃ rhs := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ hybridNormalMat_mulVec_fftNormalSolve kA hα hμ₁ hμ₂ hμ₃ rhs⟩
  have hF : Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ ((hybridNormalMat kA α μ₁ μ₂ μ₃ *ᵥ g) p : ℂ)) =
      Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ (rhs p : ℂ)) := by rw [hg]
  rw [dft_mulVec_hybridNormalMat] at hF
  have hfreq : Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ (g p : ℂ)) =
      fun ξ ↦ (Matrix.unitaryDFT2D m n *ᵥ (fun p ↦ (rhs p : ℂ))) ξ /
        (hybridNormalSymbol kA α μ₁ μ₂ μ₃ ξ : ℂ) := funext fun ξ ↦ eq_div_of_mul_eq
    (Complex.ofReal_ne_zero.mpr (hybridNormalSymbol_pos kA hα hμ₁ hμ₂ hμ₃ ξ).ne')
    (by rw [mul_comm]; exact congrFun hF ξ)
  have hinv := congrArg ((Matrix.unitaryDFT2D m n)ᴴ *ᵥ ·) hfreq
  rw [Matrix.unitaryDFT2D_conjTranspose_mulVec_self] at hinv; ext p
  simpa [fftNormalSolve_apply, fftNormalSolveComplex] using congrArg Complex.re (congrFun hinv p)

/-- Right-hand side `α Aᵀ f - μ₁ div²(b - q) + μ₂ div(c - v) - μ₃(d - z)` of the normal system. -/
def hybridSubprobGRHS (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) (f : Fin m × Fin n → ℝ)
    (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ) :
    Fin m × Fin n → ℝ :=
  α • ((Matrix.bccb2D kA)ᵀ *ᵥ f) -
    μ₁ • (∑ l : Fin 4, (hessCompMat m n l)ᵀ *ᵥ (fun p ↦ b p l - q p l)) -
    μ₂ • (∑ l : Fin 2, (gradCompMat m n l)ᵀ *ᵥ (fun p ↦ c p l - v p l)) - μ₃ • (d - z)

lemma hybridSubprobGRHS_def (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ) (f : Fin m × Fin n → ℝ)
    (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ) :
    hybridSubprobGRHS kA α μ₁ μ₂ μ₃ f b q c v d z =
      α • ((Matrix.bccb2D kA)ᵀ *ᵥ f) - μ₁ • discreteDiv2 (b - q) +
        μ₂ • discreteDiv (c - v) - μ₃ • (d - z) := by
  have hdiv : -(∑ l : Fin 2, (gradCompMat m n l)ᵀ *ᵥ (fun p ↦ (c - v) p l)) =
      discreteDiv (c - v) := by rw [← neg_discreteDiv_eq_sum_transpose, neg_neg]
  simp only [hybridSubprobGRHS, discreteDiv2_def, Pi.sub_apply, PiLp.sub_apply]
  ext p
  have hp := congrFun hdiv p
  simp only [Pi.neg_apply, Pi.sub_apply, PiLp.sub_apply] at hp
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hp]; ring

/-- Quadratic `g`-subproblem objective matching Eq. `(3.15a)` at `α = 2` and Eq. `(3.21)` at
`α = 1`. -/
noncomputable def hybridSubprobGObj (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z g : Fin m × Fin n → ℝ) : ℝ :=
  (α / 2) * ∑ p : Fin m × Fin n, (f p - (Matrix.bccb2D kA *ᵥ g) p) ^ 2 +
    (μ₁ / 2) * ∑ l : Fin 4, ∑ p, (b p l + (hessCompMat m n l *ᵥ g) p - q p l) ^ 2 +
    (μ₂ / 2) * ∑ l : Fin 2, ∑ p, (c p l + (gradCompMat m n l *ᵥ g) p - v p l) ^ 2 +
    (μ₃ / 2) * ∑ p : Fin m × Fin n, (d p + g p - z p) ^ 2

lemma hybridSubprobGObj_def (kA : Fin m × Fin n → ℝ) (α μ₁ μ₂ μ₃ : ℝ)
    (f : Fin m × Fin n → ℝ) (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z g : Fin m × Fin n → ℝ) :
    hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z g =
      (α / 2) * ∑ p : Fin m × Fin n, (f p - (Matrix.bccb2D kA *ᵥ g) p) ^ 2 +
        (μ₁ / 2) * ∑ p, ‖b p + discreteHess g p - q p‖ ^ 2 +
        (μ₂ / 2) * ∑ p, ‖c p + discreteGrad g p - v p‖ ^ 2 +
        (μ₃ / 2) * ∑ p : Fin m × Fin n, (d p + g p - z p) ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4))),
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 2)))]
  simp only [hybridSubprobGObj, PiLp.sub_apply, PiLp.add_apply, discreteHess_apply,
    discreteGrad_apply]

private lemma sum_sq_affine_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (r g₀ h : ι → ℝ) :
    ∑ p : ι, (r p + (M *ᵥ (g₀ + h)) p) ^ 2 = ∑ p : ι, (r p + (M *ᵥ g₀) p) ^ 2 +
      2 * dotProduct h ((Mᵀ * M) *ᵥ g₀ + Mᵀ *ᵥ r) + ∑ p : ι, ((M *ᵥ h) p) ^ 2 := by
  simp_rw [show ∀ p : ι, (r p + (M *ᵥ (g₀ + h)) p) ^ 2 = (r p + (M *ᵥ g₀) p) ^ 2 +
    2 * ((M *ᵥ h) p * (r p + (M *ᵥ g₀) p)) + ((M *ᵥ h) p) ^ 2 from fun p ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot : (∑ p : ι, (M *ᵥ h) p * (r p + (M *ᵥ g₀) p)) =
      dotProduct h ((Mᵀ * M) *ᵥ g₀ + Mᵀ *ᵥ r) := by
    change dotProduct (M *ᵥ h) (r + M *ᵥ g₀) = _
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
      ← Matrix.transpose_transpose M, Matrix.vecMul_transpose, Matrix.transpose_transpose,
      add_comm r, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [hdot]

private lemma sum_sq_add_sub_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (a b g₀ h : ι → ℝ) :
    ∑ p : ι, (a p + (M *ᵥ (g₀ + h)) p - b p) ^ 2 = ∑ p : ι, (a p + (M *ᵥ g₀) p - b p) ^ 2 +
      2 * dotProduct h ((Mᵀ * M) *ᵥ g₀ + Mᵀ *ᵥ (fun p ↦ a p - b p)) +
        ∑ p : ι, ((M *ᵥ h) p) ^ 2 := by
  simp_rw [show ∀ (u : ι → ℝ) (p : ι), a p + (M *ᵥ u) p - b p = (a p - b p) + (M *ᵥ u) p
    from fun _ _ ↦ by ring]
  exact sum_sq_affine_mulVec M (fun p ↦ a p - b p) g₀ h

private lemma hybridSubprobGObj_strongConvex (kA : Fin m × Fin n → ℝ) {α μ₁ μ₂ μ₃ : ℝ}
    (hα : 0 ≤ α) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (f : Fin m × Fin n → ℝ)
    (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z g : Fin m × Fin n → ℝ) :
    let g₀ := fftNormalSolve kA α μ₁ μ₂ μ₃ (hybridSubprobGRHS kA α μ₁ μ₂ μ₃ f b q c v d z)
    hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z g₀ + (μ₃ / 2) * ∑ p, ((g - g₀) p) ^ 2 ≤
      hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z g := by
  intro g₀; set rhs := hybridSubprobGRHS kA α μ₁ μ₂ μ₃ f b q c v d z; set h := g - g₀
  have hA : (α / 2) * ∑ p, (f p - (Matrix.bccb2D kA *ᵥ g₀) p) ^ 2 +
      α * dotProduct h (((Matrix.bccb2D kA)ᵀ * Matrix.bccb2D kA) *ᵥ g₀ - (Matrix.bccb2D kA)ᵀ *ᵥ f) ≤
      (α / 2) * ∑ p, (f p - (Matrix.bccb2D kA *ᵥ (g₀ + h)) p) ^ 2 := by
    have h1 := sum_sq_affine_mulVec (-Matrix.bccb2D kA) f g₀ h
    simp only [Matrix.neg_mulVec, Pi.neg_apply, ← sub_eq_add_neg, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h1
    have hnn : 0 ≤ (α / 2) * ∑ p, (-(Matrix.bccb2D kA *ᵥ h) p) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [congrArg ((α / 2) * ·) h1]
  have hH : (μ₁ / 2) * ∑ l : Fin 4, ∑ p, (b p l + (hessCompMat m n l *ᵥ g₀) p - q p l) ^ 2 +
      μ₁ * dotProduct h (biharmonicMat m n *ᵥ g₀ +
        ∑ l : Fin 4, (hessCompMat m n l)ᵀ *ᵥ (fun p ↦ b p l - q p l)) ≤
      (μ₁ / 2) * ∑ l : Fin 4, ∑ p, (b p l + (hessCompMat m n l *ᵥ (g₀ + h)) p - q p l) ^ 2 := by
    simp_rw [sum_sq_add_sub_mulVec (hessCompMat m n _) _ _ g₀ h, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← dotProduct_sum, Finset.sum_add_distrib, ← Matrix.sum_mulVec,
      ← biharmonicMat_def]
    have hnn : 0 ≤ (μ₁ / 2) * ∑ l : Fin 4, ∑ p, ((hessCompMat m n l *ᵥ h) p) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hG : (μ₂ / 2) * ∑ l : Fin 2, ∑ p, (c p l + (gradCompMat m n l *ᵥ g₀) p - v p l) ^ 2 +
      μ₂ * dotProduct h (laplacianMat m n *ᵥ g₀ +
        ∑ l : Fin 2, (gradCompMat m n l)ᵀ *ᵥ (fun p ↦ c p l - v p l)) ≤
      (μ₂ / 2) * ∑ l : Fin 2, ∑ p, (c p l + (gradCompMat m n l *ᵥ (g₀ + h)) p - v p l) ^ 2 := by
    have hlap : (∑ l : Fin 2, ((gradCompMat m n l)ᵀ * gradCompMat m n l) *ᵥ g₀) =
        laplacianMat m n *ᵥ g₀ := by
      rw [Fin.sum_univ_two, laplacianMat_def]; simp [Matrix.add_mulVec]
    simp_rw [sum_sq_add_sub_mulVec (gradCompMat m n _) _ _ g₀ h, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← dotProduct_sum, Finset.sum_add_distrib, hlap]
    have hnn : 0 ≤ (μ₂ / 2) * ∑ l : Fin 2, ∑ p, ((gradCompMat m n l *ᵥ h) p) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hI : (μ₃ / 2) * ∑ p, (d p + g₀ p - z p) ^ 2 + μ₃ * dotProduct h (g₀ + (d - z)) +
      (μ₃ / 2) * ∑ p, (h p) ^ 2 = (μ₃ / 2) * ∑ p, (d p + (g₀ + h) p - z p) ^ 2 := by
    have h1 := sum_sq_add_sub_mulVec (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) d z g₀ h
    simp only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.mul_one] at h1
    change ∑ p, (d p + (g₀ + h) p - z p) ^ 2 =
      ∑ p, (d p + g₀ p - z p) ^ 2 + 2 * dotProduct h (g₀ + (d - z)) + ∑ p, (h p) ^ 2 at h1
    rw [h1]; ring
  have hlin : α * dotProduct h (((Matrix.bccb2D kA)ᵀ * Matrix.bccb2D kA) *ᵥ g₀ -
        (Matrix.bccb2D kA)ᵀ *ᵥ f) +
      μ₁ * dotProduct h (biharmonicMat m n *ᵥ g₀ +
        ∑ l : Fin 4, (hessCompMat m n l)ᵀ *ᵥ (fun p ↦ b p l - q p l)) +
      μ₂ * dotProduct h (laplacianMat m n *ᵥ g₀ +
        ∑ l : Fin 2, (gradCompMat m n l)ᵀ *ᵥ (fun p ↦ c p l - v p l)) +
      μ₃ * dotProduct h (g₀ + (d - z)) = 0 := by
    have h0 : dotProduct h (hybridNormalMat kA α μ₁ μ₂ μ₃ *ᵥ g₀ - rhs) = 0 := by
      rw [hybridNormalMat_mulVec_fftNormalSolve kA hα hμ₁ hμ₂ hμ₃ rhs, sub_self, dotProduct_zero]
    rw [← h0]; simp only [rhs, dotProduct_add, dotProduct_sub, hybridNormalMat_def,
      hybridSubprobGRHS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]; ring
  rw [show g = g₀ + h from (add_sub_cancel g₀ g).symm]; unfold hybridSubprobGObj; linarith

/-- Global optimality of `fftNormalSolve` for the quadratic `g`-subproblem. -/
theorem isMinOn_fftNormalSolve_subprobG (kA : Fin m × Fin n → ℝ) {α μ₁ μ₂ μ₃ : ℝ} (hα : 0 ≤ α)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (f : Fin m × Fin n → ℝ)
    (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z : Fin m × Fin n → ℝ) :
    let rhs := hybridSubprobGRHS kA α μ₁ μ₂ μ₃ f b q c v d z
    IsMinOn (hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z) Set.univ
      (fftNormalSolve kA α μ₁ μ₂ μ₃ rhs) := by
  intro rhs g _; set g₀ := fftNormalSolve kA α μ₁ μ₂ μ₃ rhs
  change hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z g₀ ≤
    hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z g
  have hb := hybridSubprobGObj_strongConvex kA hα hμ₁ hμ₂ hμ₃ f b q c v d z g; dsimp only at hb
  linarith [mul_nonneg (by linarith : 0 ≤ μ₃ / 2)
    (Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ sq_nonneg ((g - g₀) p))]

/-- Strict uniqueness of `fftNormalSolve` as the global minimizer of `hybridSubprobGObj`. -/
theorem fftNormalSolve_subprobG_unique (kA : Fin m × Fin n → ℝ) {α μ₁ μ₂ μ₃ : ℝ} (hα : 0 ≤ α)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (f : Fin m × Fin n → ℝ)
    (b q : Fin m × Fin n → EuclideanSpace ℝ (Fin 4))
    (c v : Fin m × Fin n → EuclideanSpace ℝ (Fin 2)) (d z g : Fin m × Fin n → ℝ) :
    let rhs := hybridSubprobGRHS kA α μ₁ μ₂ μ₃ f b q c v d z
    let g₀ := fftNormalSolve kA α μ₁ μ₂ μ₃ rhs
    hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z g ≤
      hybridSubprobGObj kA α μ₁ μ₂ μ₃ f b q c v d z g₀ ↔ g = g₀ := by
  intro rhs g₀; refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hb := hybridSubprobGObj_strongConvex kA hα hμ₁ hμ₂ hμ₃ f b q c v d z g; dsimp only at hb
  have hmul0 : (μ₃ / 2) * ∑ p : Fin m × Fin n, ((g - g₀) p) ^ 2 ≤ 0 := by linarith
  have hsum_eq : ∑ p : Fin m × Fin n, ((g - g₀) p) ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ sq_nonneg ((g - g₀) p))).mp hsum_eq
  ext p; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall p (Finset.mem_univ p)))

/-- The delta kernel at `(0, 0)` generates the identity 2D BCCB matrix. -/
theorem bccb2D_delta_eq_one :
    Matrix.bccb2D (fun p : Fin m × Fin n ↦ if p = (0, 0) then (1 : ℝ) else 0) = 1 := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  have hiff : (p1 - q1, p2 - q2) = ((0 : Fin m), (0 : Fin n)) ↔ (p1, p2) = (q1, q2) :=
    ⟨fun h ↦ Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
      (sub_eq_zero.mp (congrArg Prod.snd h)), fun h ↦ by cases h; simp⟩
  simp [Matrix.bccb2D_apply, Matrix.one_apply, hiff]

private lemma laplacianMat_mulVec_const (c : ℝ) : laplacianMat m n *ᵥ (fun _ ↦ c) = 0 := by
  rw [laplacianMat_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hx : Matrix.bccb2D (dxPosKernel m n) *ᵥ (fun _ : Fin m × Fin n ↦ c) = 0 := by ext p; simp
  have hy : Matrix.bccb2D (dyPosKernel m n) *ᵥ (fun _ : Fin m × Fin n ↦ c) = 0 := by ext p; simp
  rw [hx, hy, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- Action of `hybridNormalMat` with identity blurring kernel on constant images. -/
theorem hybridNormalMat_delta_mulVec_const (α μ₁ μ₂ μ₃ c : ℝ) :
    hybridNormalMat (fun p : Fin m × Fin n ↦ if p = (0, 0) then 1 else 0) α μ₁ μ₂ μ₃ *ᵥ
      (fun _ ↦ c) = fun _ ↦ (α + μ₃) * c := by
  have hbih : biharmonicMat m n *ᵥ (fun _ ↦ c) = 0 := by
    rw [biharmonicMat_eq_laplacianMat_sq, ← Matrix.mulVec_mulVec, laplacianMat_mulVec_const,
      Matrix.mulVec_zero]
  simp only [hybridNormalMat_def, bccb2D_delta_eq_one, Matrix.transpose_one, Matrix.mul_one,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, laplacianMat_mulVec_const, hbih,
    smul_zero, add_zero]; ext p; simp [add_mul]

/-- Action of `hybridSubprobGRHS` with identity blurring kernel and zero auxiliaries. -/
theorem hybridSubprobGRHS_delta_zero (α μ₁ μ₂ μ₃ : ℝ) (f : Fin m × Fin n → ℝ) :
    hybridSubprobGRHS (fun p : Fin m × Fin n ↦ if p = (0, 0) then 1 else 0) α μ₁ μ₂ μ₃
      f 0 0 0 0 0 0 = fun p ↦ α * f p := by
  have hzero_vec : (fun _ : Fin m × Fin n ↦ (0 : ℝ)) = 0 := rfl
  simp only [hybridSubprobGRHS, bccb2D_delta_eq_one, Matrix.transpose_one, Matrix.one_mulVec,
    Pi.zero_apply, sub_self, hzero_vec, Matrix.mulVec_zero, Finset.sum_const_zero, smul_zero,
    sub_zero]; ext p; simp

end PeriodicFFTSubproblem

/-- Explicit witness on `Fin 2 × Fin 2` (`A = I`, `f = 1`, zero auxiliaries, unit penalties): the
unique minimizer of Eq. `(3.15a)` (`α = 2`) is `2 / 3`, whereas Eq. `(3.21)` (`α = 1`) yields
`1 / 2`. -/
theorem exists_factor_two_discrepancy_eq37 :
    let kA : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    let f : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let g36a := fftNormalSolve kA 2 1 1 1 (hybridSubprobGRHS kA 2 1 1 1 f 0 0 0 0 0 0)
    let g37 := fftNormalSolve kA 1 1 1 1 (hybridSubprobGRHS kA 1 1 1 1 f 0 0 0 0 0 0)
    Matrix.bccb2D kA = 1 ∧ g36a = (fun _ ↦ 2 / 3) ∧ g37 = (fun _ ↦ 1 / 2) ∧ g36a ≠ g37 ∧
      hybridSubprobGObj kA 2 1 1 1 f 0 0 0 0 0 0 g36a <
        hybridSubprobGObj kA 2 1 1 1 f 0 0 0 0 0 0 g37 := by
  dsimp only; set kA : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  set f : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
  set g36a := fftNormalSolve kA 2 1 1 1 (hybridSubprobGRHS kA 2 1 1 1 f 0 0 0 0 0 0)
  set g37 := fftNormalSolve kA 1 1 1 1 (hybridSubprobGRHS kA 1 1 1 1 f 0 0 0 0 0 0)
  have hsol (α : ℝ) (hα : 0 ≤ α) :
      fftNormalSolve kA α 1 1 1 (hybridSubprobGRHS kA α 1 1 1 f 0 0 0 0 0 0) =
        fun _ ↦ α / (α + 1) := by
    symm; rw [← fftNormalSolve_unique kA hα (by norm_num) (by norm_num) (by norm_num),
      hybridSubprobGRHS_delta_zero, hybridNormalMat_delta_mulVec_const]
    ext p; simp [f]; field_simp [show α + 1 ≠ 0 by linarith]
  have hg36 : g36a = fun _ ↦ 2 / 3 := by dsimp [g36a]; rw [hsol 2 (by norm_num)]; norm_num
  have hg37 : g37 = fun _ ↦ 1 / 2 := by dsimp [g37]; rw [hsol 1 (by norm_num)]; norm_num
  have hne' : g36a ≠ g37 := by
    rw [hg36, hg37]; intro h; have := congrFun h (0, 0); norm_num at this
  refine ⟨bccb2D_delta_eq_one, hg36, hg37, hne', lt_of_le_of_ne
    (isMinOn_fftNormalSolve_subprobG kA (α := 2) (μ₁ := 1) (μ₂ := 1) (μ₃ := 1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) f 0 0 0 0 0 0 (Set.mem_univ g37)) fun heq ↦ hne' ?_⟩
  exact ((fftNormalSolve_subprobG_unique kA (α := 2) (μ₁ := 1) (μ₂ := 1) (μ₃ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) f 0 0 0 0 0 0 g37).mp heq.symm.le).symm

end Papers.arxiv_1605_09116
