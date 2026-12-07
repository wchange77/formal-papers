module

/- Source paper attribution (adapted work):
Title: Graph Laplacian for image deblurring
Authors: Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
Source: arXiv:2102.10327 (v1), https://arxiv.org/abs/2102.10327
Copyright: Copyright (c) 2021 Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2102_10327.FourierTV
public import Papers.arxiv_2102_10327.GraphLaplacian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral Tikhonov Preconditioning, GCV Closed Forms, and Algorithm 1

Formalization of the Tikhonov-TV normal equations and spectral closed form (``),
the Generalized Cross Validation (GCV) functional (``), Algorithm 1
(``), and unnormalized DFT counterexamples from Section 2 (``)
of Bianchi, Buccini, Donatelli, and Randazzo, *Graph Laplacian for image deblurring*
(`arXiv:2102.10327v1`).

## Main declarations

- **Tikhonov preconditioning**: `Papers.arxiv_2102_10327.tikhonovNormalMatrix`,
  `Papers.arxiv_2102_10327.tikhonovTVObj`, `Papers.arxiv_2102_10327.tikhonovTVSol`,
  `Papers.arxiv_2102_10327.posDef_tikhonovNormalMatrix`,
  `Papers.arxiv_2102_10327.tikhonovTVSol_mulVec_eq`,
  `Papers.arxiv_2102_10327.tikhonovTVObj_sub_tikhonovTVSol`,
  `Papers.arxiv_2102_10327.tikhonovTVSol_isUniqueMin`,
  `Papers.arxiv_2102_10327.tikhonovDenom`, `Papers.arxiv_2102_10327.tikhonovDenom_eq_real`,
  `Papers.arxiv_2102_10327.tikhonovDenom_re_pos`,
  `Papers.arxiv_2102_10327.spectralTikhonovSol`,
  `Papers.arxiv_2102_10327.spectralTikhonovSol_eq_tikhonovTVSol`.
- **GCV closed forms, continuity & minimizers**: `Papers.arxiv_2102_10327.gcvResidual`,
  `Papers.arxiv_2102_10327.gcvTrace`, `Papers.arxiv_2102_10327.gcvFun`,
  `Papers.arxiv_2102_10327.gcvResidual_eq_spectral`,
  `Papers.arxiv_2102_10327.gcvTrace_eq_spectral`, `Papers.arxiv_2102_10327.gcvTrace_pos`,
  `Papers.arxiv_2102_10327.gcvFun_eq_spectral_ratio`, `Papers.arxiv_2102_10327.gcvFun_nonneg`,
  `Papers.arxiv_2102_10327.continuousOn_gcvFun`,
  `Papers.arxiv_2102_10327.exists_gcvFun_minOn_Icc`.
- **Algorithm 1 soundness & BCCB witness**: `Papers.arxiv_2102_10327.algo1GraphLaplacian`,
  `Papers.arxiv_2102_10327.algo1GraphLaplacian_eq_pixelGraphLaplacianFlat`,
  `Papers.arxiv_2102_10327.isSymm_algo1GraphLaplacian`,
  `Papers.arxiv_2102_10327.posSemidef_algo1GraphLaplacian`,
  `Papers.arxiv_2102_10327.algo1GraphLaplacian_ne_zero`,
  `Papers.arxiv_2102_10327.algo1GraphLaplacian_mulVec_eq_zero_iff`,
  `Papers.arxiv_2102_10327.exists_nontrivial_bccb_algo1_witness`.
- **Unnormalized DFT normalization disproofs**: `Papers.arxiv_2102_10327.rawPosDFT1D`,
  `Papers.arxiv_2102_10327.rawPosDFT2D`, `Papers.arxiv_2102_10327.rawPosDFT2DFlat`,
  `Papers.arxiv_2102_10327.rawPosDFT2DFlat_eq_smul_posDFT2DFlat`,
  `Papers.arxiv_2102_10327.erratum2_rawPosDFT2DFlat_spectral_disproof`,
  `Papers.arxiv_2102_10327.erratum2_rawPosDFT2DFlat_tikhonov_disproof`.

## Source correspondence

`final_arxiv.tex` (`arXiv:2102.10327v1`, ``):
L371–383 (``: `tikhonovTVSol_isUniqueMin`,
`spectralTikhonovSol_eq_tikhonovTVSol`), L384–410 (``: `gcvResidual_eq_spectral`,
`gcvTrace_eq_spectral`, `gcvTrace_pos`, `gcvFun_eq_spectral_ratio`), and L415–444
(``: `algo1GraphLaplacian` and kernel/positivity/nondegeneracy theorems).

## Formalization Notes

1. L359–380 and L423–432: unnormalized `rawPosDFT2D` breaks `A = F^* Σ F` and the Tikhonov
   solution `x_μ` by factor `N = n^2` (`4` on `n = 2`, `A = 1`, `b^δ = 1`), proved in
   `erratum2_rawPosDFT2DFlat_spectral_disproof` and
   `erratum2_rawPosDFT2DFlat_tikhonov_disproof`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10327

open scoped BigOperators Kronecker Matrix

/-! ### 1. Tikhonov Regularization, GCV Closed Forms, and Algorithm 1 -/

section TikhonovAndGCV

/-- Tikhonov normal equations matrix `Aᵀ * A + μ • (L_{TV}ᵀ * L_{TV})`. -/
noncomputable def tikhonovNormalMatrix {n : ℕ} [NeZero n]
    (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) (μ : ℝ) :
    Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  Aᵀ * A + μ • ((tvOperator n)ᵀ * tvOperator n)

/-- Tikhonov-TV objective `‖A x - b^δ‖_2^2 + μ ‖L_{TV} x‖_2^2`. -/
def tikhonovTVObj {n : ℕ} [NeZero n] (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (bDelta : Fin (n * n) → ℝ) (μ : ℝ) (x : Fin (n * n) → ℝ) : ℝ :=
  dotProduct (A *ᵥ x - bDelta) (A *ᵥ x - bDelta) +
    μ * dotProduct (tvOperator n *ᵥ x) (tvOperator n *ᵥ x)

/-- Closed-form normal-equation solution `(Aᵀ A + μ L_{TV}ᵀ L_{TV})⁻¹ Aᵀ b^δ`. -/
noncomputable def tikhonovTVSol {n : ℕ} [NeZero n] (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (bDelta : Fin (n * n) → ℝ) (μ : ℝ) : Fin (n * n) → ℝ :=
  (tikhonovNormalMatrix A μ)⁻¹ *ᵥ (Aᵀ *ᵥ bDelta)

/-- Under `ker(A) ∩ ker(L_{TV}) = {0}` and `μ > 0`, `Aᵀ A + μ L_{TV}ᵀ L_{TV}` is positive
definite. -/
theorem posDef_tikhonovNormalMatrix {n : ℕ} [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    {μ : ℝ} (hμ : 0 < μ) : (tikhonovNormalMatrix A μ).PosDef := by
  have h1 : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have h2 : ((tvOperator n)ᵀ * tvOperator n).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (tvOperator n)
  have hpsd : (tikhonovNormalMatrix A μ).PosSemidef := h1.add (h2.smul hμ.le)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hquad : ∀ {m : Type} [Fintype m] (M : Matrix m (Fin (n * n)) ℝ),
      dotProduct x ((Mᵀ * M) *ᵥ x) = dotProduct (M *ᵥ x) (M *ᵥ x) := fun M ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hsum : dotProduct x (tikhonovNormalMatrix A μ *ᵥ x) =
      dotProduct (A *ᵥ x) (A *ᵥ x) + μ * dotProduct (tvOperator n *ᵥ x) (tvOperator n *ᵥ x) := by
    rw [tikhonovNormalMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hquad A, hquad (tvOperator n)]
  rw [star_trivial, hsum]
  have hA_nn : 0 ≤ dotProduct (A *ᵥ x) (A *ᵥ x) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hL_nn : 0 ≤ dotProduct (tvOperator n *ᵥ x) (tvOperator n *ᵥ x) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine lt_of_le_of_ne (add_nonneg hA_nn (mul_nonneg hμ.le hL_nn)) fun hzero ↦ hx ?_
  have hA0 : dotProduct (A *ᵥ x) (A *ᵥ x) = 0 := by linarith [mul_nonneg hμ.le hL_nn]
  have hL0 : dotProduct (tvOperator n *ᵥ x) (tvOperator n *ᵥ x) = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hμ.ne'
  refine hker x (funext fun i ↦ mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ mul_self_nonneg _).mp hA0 i (Finset.mem_univ i)))
    (funext fun j ↦ mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ mul_self_nonneg _).mp hL0 j (Finset.mem_univ j)))

/-- The normal equation holds for `tikhonovTVSol`. -/
theorem tikhonovTVSol_mulVec_eq {n : ℕ} [NeZero n] {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    tikhonovNormalMatrix A μ *ᵥ tikhonovTVSol A bDelta μ = Aᵀ *ᵥ bDelta := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_tikhonovNormalMatrix hker hμ).isUnit
  rw [tikhonovTVSol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Exact quadratic expansion around `tikhonovTVSol`. -/
theorem tikhonovTVObj_sub_tikhonovTVSol {n : ℕ} [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) {μ : ℝ} (hμ : 0 < μ) (x : Fin (n * n) → ℝ) :
    tikhonovTVObj A bDelta μ x - tikhonovTVObj A bDelta μ (tikhonovTVSol A bDelta μ) =
      dotProduct (x - tikhonovTVSol A bDelta μ)
        (tikhonovNormalMatrix A μ *ᵥ (x - tikhonovTVSol A bDelta μ)) := by
  set x0 := tikhonovTVSol A bDelta μ
  set d := x - x0
  have hx : x = x0 + d := (add_sub_cancel x0 x).symm
  have hnormeq := tikhonovTVSol_mulVec_eq hker bDelta hμ
  have h1 : dotProduct (A *ᵥ x - bDelta) (A *ᵥ x - bDelta) -
      dotProduct (A *ᵥ x0 - bDelta) (A *ᵥ x0 - bDelta) =
      dotProduct d ((Aᵀ * A) *ᵥ d) + 2 * (dotProduct d ((Aᵀ * A) *ᵥ x0) -
        dotProduct d (Aᵀ *ᵥ bDelta)) := by
    rw [hx, Matrix.mulVec_add, add_sub_right_comm]
    simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
      dotProduct_comm (A *ᵥ x0 - bDelta) (A *ᵥ d), ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec d Aᵀ, Matrix.vecMul_transpose]; ring
  have h2 : μ * dotProduct (tvOperator n *ᵥ x) (tvOperator n *ᵥ x) -
      μ * dotProduct (tvOperator n *ᵥ x0) (tvOperator n *ᵥ x0) =
      μ * dotProduct d (((tvOperator n)ᵀ * tvOperator n) *ᵥ d) +
        2 * μ * dotProduct d (((tvOperator n)ᵀ * tvOperator n) *ᵥ x0) := by
    rw [hx, Matrix.mulVec_add]
    simp only [dotProduct_add, add_dotProduct,
      dotProduct_comm (tvOperator n *ᵥ x0) (tvOperator n *ᵥ d), ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec d (tvOperator n)ᵀ, Matrix.vecMul_transpose]; ring
  have hnorm2 : dotProduct d ((Aᵀ * A) *ᵥ x0) +
      μ * dotProduct d (((tvOperator n)ᵀ * tvOperator n) *ᵥ x0) = dotProduct d (Aᵀ *ᵥ bDelta) := by
    rw [← hnormeq, tikhonovNormalMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  rw [tikhonovTVObj, tikhonovTVObj]
  calc dotProduct (A *ᵥ x - bDelta) (A *ᵥ x - bDelta) +
        μ * dotProduct (tvOperator n *ᵥ x) (tvOperator n *ᵥ x) -
        (dotProduct (A *ᵥ x0 - bDelta) (A *ᵥ x0 - bDelta) +
          μ * dotProduct (tvOperator n *ᵥ x0) (tvOperator n *ᵥ x0))
      = (dotProduct (A *ᵥ x - bDelta) (A *ᵥ x - bDelta) -
          dotProduct (A *ᵥ x0 - bDelta) (A *ᵥ x0 - bDelta)) +
        (μ * dotProduct (tvOperator n *ᵥ x) (tvOperator n *ᵥ x) -
          μ * dotProduct (tvOperator n *ᵥ x0) (tvOperator n *ᵥ x0)) := by ring
    _ = dotProduct d ((Aᵀ * A) *ᵥ d) + μ * dotProduct d (((tvOperator n)ᵀ * tvOperator n) *ᵥ d) +
          2 * (dotProduct d ((Aᵀ * A) *ᵥ x0) +
            μ * dotProduct d (((tvOperator n)ᵀ * tvOperator n) *ᵥ x0) -
            dotProduct d (Aᵀ *ᵥ bDelta)) := by rw [h1, h2]; ring
    _ = dotProduct d (tikhonovNormalMatrix A μ *ᵥ d) := by
        rw [hnorm2, sub_self, mul_zero, add_zero, tikhonovNormalMatrix, Matrix.add_mulVec,
          Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- `tikhonovTVSol A bDelta μ` is the unique global minimizer of `tikhonovTVObj A bDelta μ`. -/
theorem tikhonovTVSol_isUniqueMin {n : ℕ} [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) {μ : ℝ} (hμ : 0 < μ) (x : Fin (n * n) → ℝ) :
    tikhonovTVObj A bDelta μ (tikhonovTVSol A bDelta μ) ≤ tikhonovTVObj A bDelta μ x ∧
      (tikhonovTVObj A bDelta μ x ≤ tikhonovTVObj A bDelta μ (tikhonovTVSol A bDelta μ) →
        x = tikhonovTVSol A bDelta μ) := by
  have hpd := posDef_tikhonovNormalMatrix hker hμ
  have hdiff := tikhonovTVObj_sub_tikhonovTVSol hker bDelta hμ x
  refine ⟨?_, fun hle ↦ ?_⟩
  · have hnn := hpd.posSemidef.dotProduct_mulVec_nonneg (x - tikhonovTVSol A bDelta μ)
    rw [star_trivial] at hnn; linarith
  · by_contra hne
    have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial, ← hdiff] at hpos; linarith

/-- Spectral denominator diagonal entries `|σ_k|² + μ (|λ_{x,k}|² + |λ_{y,k}|²)`. -/
noncomputable def tikhonovDenom {n : ℕ} [NeZero n] (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (μ : ℝ) (k : Fin (n * n)) : ℂ :=
  star (bccbEigFlat n (A.map Complex.ofReal) k) * bccbEigFlat n (A.map Complex.ofReal) k +
    (μ : ℂ) * (star (bccbEigFlat n ((tvBlockYFin n).map Complex.ofReal) k) *
        bccbEigFlat n ((tvBlockYFin n).map Complex.ofReal) k +
      star (bccbEigFlat n ((tvBlockXFin n).map Complex.ofReal) k) *
        bccbEigFlat n ((tvBlockXFin n).map Complex.ofReal) k)

/-- Real-valued expression for `tikhonovDenom A μ k`. -/
theorem tikhonovDenom_eq_real {n : ℕ} [NeZero n] (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (μ : ℝ) (k : Fin (n * n)) :
    tikhonovDenom A μ k =
      ((‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 +
        μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k) : ℝ) : ℂ) := by
  rw [tikhonovDenom, bccbEigFlat_tvBlock_sq_sum, Complex.star_def, mul_comm,
    Complex.mul_conj', Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma matrix_map_ofReal_mul {l m p : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma real_bccb_transpose_mul_spectral {n : ℕ} [NeZero n]
    {B : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hB : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm B)) :
    let F := posDFT2DFlat n
    let lam := bccbEigFlat n (B.map Complex.ofReal)
    B.map Complex.ofReal = Fᴴ * Matrix.diagonal lam * F ∧
      (Bᵀ).map Complex.ofReal = Fᴴ * (Matrix.diagonal lam)ᴴ * F ∧
      (Bᵀ * B).map Complex.ofReal = Fᴴ * Matrix.diagonal (fun k ↦ star (lam k) * lam k) * F := by
  intro F lam
  have hBc : B.map Complex.ofReal = Fᴴ * Matrix.diagonal lam * F :=
    isBCCB2D_eq_conjTranspose_mul_diagonal_posDFT2DFlat (hB.map Complex.ofReal)
  have hBt : (Bᵀ).map Complex.ofReal = (B.map Complex.ofReal)ᴴ := by ext i j; simp
  have hBtc : (Bᵀ).map Complex.ofReal = Fᴴ * (Matrix.diagonal lam)ᴴ * F := by
    rw [hBt, hBc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨hBc, hBtc, ?_⟩
  rw [matrix_map_ofReal_mul, hBtc, hBc, Matrix.diagonal_conjTranspose]
  calc Fᴴ * (Matrix.diagonal (star ∘ lam)) * F * (Fᴴ * Matrix.diagonal lam * F)
      = Fᴴ * Matrix.diagonal (star ∘ lam) * (F * Fᴴ) * Matrix.diagonal lam * F := by
        simp only [Matrix.mul_assoc]
    _ = Fᴴ * (Matrix.diagonal (star ∘ lam) * Matrix.diagonal lam) * F := by
        rw [posDFT2DFlat_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]; rfl

private lemma tikhonovNormalMatrix_spectral (n : ℕ) [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A)) (μ : ℝ) :
    (tikhonovNormalMatrix A μ).map Complex.ofReal =
      (posDFT2DFlat n)ᴴ * Matrix.diagonal (tikhonovDenom A μ) * posDFT2DFlat n := by
  have hAt := (real_bccb_transpose_mul_spectral hA).2.2
  obtain ⟨hY, hX⟩ := isBCCB2D_tvBlockFin n
  have hYt := (real_bccb_transpose_mul_spectral hY).2.2
  have hXt := (real_bccb_transpose_mul_spectral hX).2.2
  have hTV : ((tvOperator n)ᵀ * tvOperator n).map Complex.ofReal =
      (posDFT2DFlat n)ᴴ * Matrix.diagonal (fun k ↦
        star (bccbEigFlat n ((tvBlockYFin n).map Complex.ofReal) k) *
          bccbEigFlat n ((tvBlockYFin n).map Complex.ofReal) k +
        star (bccbEigFlat n ((tvBlockXFin n).map Complex.ofReal) k) *
          bccbEigFlat n ((tvBlockXFin n).map Complex.ofReal) k) * posDFT2DFlat n := by
    rw [tvOperator_transpose_mul_eq, Matrix.map_add _ Complex.ofReal_add, hYt, hXt,
      ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have hadd : (tikhonovNormalMatrix A μ).map Complex.ofReal = (Aᵀ * A).map Complex.ofReal +
      (μ : ℂ) • ((tvOperator n)ᵀ * tvOperator n).map Complex.ofReal := by
    ext i j; simp [tikhonovNormalMatrix]
  have hsm : ∀ (d : Fin (n * n) → ℂ), (μ : ℂ) • ((posDFT2DFlat n)ᴴ * Matrix.diagonal d *
      posDFT2DFlat n) = (posDFT2DFlat n)ᴴ * Matrix.diagonal ((μ : ℂ) • d) * posDFT2DFlat n :=
    fun d ↦ by rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.diagonal_smul]
  rw [hadd, hAt, hTV, hsm, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  rfl

open scoped ComplexOrder in
private lemma posDef_map_ofReal {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) : (M.map Complex.ofReal).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  have hH : (M.map Complex.ofReal).IsHermitian := by
    ext i j
    have hsym : M i j = M j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun₂ hM.isHermitian.eq j i
    simp [hsym]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
  let u : ι → ℝ := fun i ↦ (z i).re
  let v : ι → ℝ := fun i ↦ (z i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h
    exact hz (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hre : (star z ⬝ᵥ M.map Complex.ofReal *ᵥ z).re =
      dotProduct u (M *ᵥ u) + dotProduct v (M *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply,
      Matrix.map_apply]
    simp_rw [show ∀ i j : ι, (star (z i) * ((M i j : ℂ) * z j)).re =
      u i * (M i j * u j) + v i * (M i j * v j) from fun i j ↦ by
      simp [u, v, Complex.mul_re], Finset.sum_add_distrib]
  have hpos : 0 < dotProduct u (M *ᵥ u) + dotProduct v (M *ᵥ v) := by
    rcases huv with hu | hv
    · have h1 := hM.dotProduct_mulVec_pos hu
      have h2 := hM.posSemidef.dotProduct_mulVec_nonneg v
      simp only [star_trivial] at h1 h2; linarith
    · have h1 := hM.posSemidef.dotProduct_mulVec_nonneg u
      have h2 := hM.dotProduct_mulVec_pos hv
      simp only [star_trivial] at h1 h2; linarith
  exact RCLike.pos_iff.mpr ⟨by
    change 0 < (star z ⬝ᵥ M.map Complex.ofReal *ᵥ z).re; rw [hre]; exact hpos,
    hH.im_star_dotProduct_mulVec_self z⟩

open scoped ComplexOrder in
/-- Strict positivity of every spectral denominator entry `tikhonovDenom A μ k`. -/
theorem tikhonovDenom_re_pos {n : ℕ} [NeZero n] {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    {μ : ℝ} (hμ : 0 < μ) (k : Fin (n * n)) : 0 < (tikhonovDenom A μ k).re := by
  have hpdC := posDef_map_ofReal (posDef_tikhonovNormalMatrix hker hμ)
  rw [tikhonovNormalMatrix_spectral n hA μ] at hpdC
  have hu : IsUnit (posDFT2DFlat n) := (Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_exists_inv.mpr ⟨((posDFT2DFlat n)ᴴ).det, by
      rw [← Matrix.det_mul, posDFT2DFlat_mul_conjTranspose, Matrix.det_one]⟩
  have hdiag : (Matrix.diagonal (tikhonovDenom A μ)).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mp hpdC
  exact (RCLike.pos_iff.mp ((Matrix.posDef_diagonal_iff.mp hdiag) k)).1

/-- Spectral Tikhonov-TV reconstruction from Eq. (2.6) / Algorithm 1 line 432:
`F^* (Σ^* Σ + μ(Λ_x^* Λ_x + Λ_y^* Λ_y))⁻¹ Σ^* F b^δ`. -/
noncomputable def spectralTikhonovSol {n : ℕ} [NeZero n]
    (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) (bDelta : Fin (n * n) → ℝ) (μ : ℝ) :
    Fin (n * n) → ℂ :=
  (posDFT2DFlat n)ᴴ *ᵥ
    (Matrix.diagonal (fun k ↦ (tikhonovDenom A μ k)⁻¹) *ᵥ
      ((Matrix.diagonal (bccbEigFlat n (A.map Complex.ofReal)))ᴴ *ᵥ
        (posDFT2DFlat n *ᵥ fun i ↦ (bDelta i : ℂ))))

private lemma tikhonovDenom_diag_mul_inv (n : ℕ) [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    {μ : ℝ} (hμ : 0 < μ) :
    Matrix.diagonal (tikhonovDenom A μ) * Matrix.diagonal (fun k ↦ (tikhonovDenom A μ k)⁻¹) =
      1 := by
  have hne : ∀ k, tikhonovDenom A μ k ≠ 0 := fun k hk ↦
    (tikhonovDenom_re_pos hA hker hμ k).ne' (by rw [hk]; rfl)
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact mul_inv_cancel₀ (hne i)
  · rfl

open scoped ComplexOrder in
/-- Exact equivalence between `spectralTikhonovSol` and `tikhonovTVSol` for real BCCB `A` with
`ker(A) ∩ ker(L_{TV}) = {0}` and `μ > 0`. -/
theorem spectralTikhonovSol_eq_tikhonovTVSol {n : ℕ} [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    spectralTikhonovSol A bDelta μ = fun i ↦ (tikhonovTVSol A bDelta μ i : ℂ) := by
  let F := posDFT2DFlat n
  have hF1 : F * Fᴴ = 1 := posDFT2DFlat_mul_conjTranspose n
  let Hc := (tikhonovNormalMatrix A μ).map Complex.ofReal
  apply (posDef_map_ofReal (posDef_tikhonovNormalMatrix hker hμ)).mulVec_injective
  have hAt := (real_bccb_transpose_mul_spectral hA).2.1
  have hspec_mul : Hc *ᵥ spectralTikhonovSol A bDelta μ =
      (Aᵀ).map Complex.ofReal *ᵥ fun i ↦ (bDelta i : ℂ) := by
    let rhsVec : Fin (n * n) → ℂ :=
      (Matrix.diagonal (bccbEigFlat n (A.map Complex.ofReal)))ᴴ *ᵥ
        (F *ᵥ fun i ↦ (bDelta i : ℂ))
    change (tikhonovNormalMatrix A μ).map Complex.ofReal *ᵥ
      (Fᴴ *ᵥ (Matrix.diagonal (fun k ↦ (tikhonovDenom A μ k)⁻¹) *ᵥ rhsVec)) = _
    rw [tikhonovNormalMatrix_spectral n hA μ]
    have hassoc : (Fᴴ * Matrix.diagonal (tikhonovDenom A μ) * F) *ᵥ
        (Fᴴ *ᵥ (Matrix.diagonal (fun k ↦ (tikhonovDenom A μ k)⁻¹) *ᵥ rhsVec)) =
        Fᴴ *ᵥ ((Matrix.diagonal (tikhonovDenom A μ) *
          Matrix.diagonal (fun k ↦ (tikhonovDenom A μ k)⁻¹)) *ᵥ rhsVec) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      congr 1; rw [← Matrix.mul_assoc F Fᴴ, hF1, Matrix.one_mul]
    rw [hassoc, tikhonovDenom_diag_mul_inv n hA hker hμ, Matrix.one_mulVec, hAt]
    simp only [rhsVec, F, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hreal_mul : Hc *ᵥ (fun i ↦ (tikhonovTVSol A bDelta μ i : ℂ)) =
      (Aᵀ).map Complex.ofReal *ᵥ fun i ↦ (bDelta i : ℂ) := by
    have hreal := tikhonovTVSol_mulVec_eq hker bDelta hμ
    ext i; simpa [Hc, Matrix.mulVec, dotProduct] using
      congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hreal i)
  exact hspec_mul.trans hreal_mul.symm

/-- GCV residual norm `r_μ = ‖A x_μ - b^δ‖_2`. -/
noncomputable def gcvResidual {n : ℕ} [NeZero n] (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (bDelta : Fin (n * n) → ℝ) (μ : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin (n * n), (A *ᵥ tikhonovTVSol A bDelta μ - bDelta) i ^ 2)

/-- GCV trace term `t_μ = trace(I - A (Aᵀ A + μ L_{TV}ᵀ L_{TV})⁻¹ Aᵀ)`. -/
noncomputable def gcvTrace {n : ℕ} [NeZero n] (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (μ : ℝ) : ℝ :=
  (1 - A * (tikhonovNormalMatrix A μ)⁻¹ * Aᵀ).trace

/-- Generalized Cross Validation (GCV) functional `G(μ) = r_μ^2 / t_μ^2`. -/
noncomputable def gcvFun {n : ℕ} [NeZero n] (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (bDelta : Fin (n * n) → ℝ) (μ : ℝ) : ℝ :=
  (gcvResidual A bDelta μ) ^ 2 / (gcvTrace A μ) ^ 2

/-- Spectral closed form for `gcvResidual A bDelta μ` via `posDFT2DFlat n` (L398). -/
theorem gcvResidual_eq_spectral {n : ℕ} [NeZero n] {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    let F := posDFT2DFlat n
    let S := Matrix.diagonal (bccbEigFlat n (A.map Complex.ofReal))
    let Dinv := Matrix.diagonal (fun k ↦ (tikhonovDenom A μ k)⁻¹)
    gcvResidual A bDelta μ =
      Real.sqrt (∑ k : Fin (n * n),
        ‖((S * Sᴴ * Dinv - 1) *ᵥ (F *ᵥ fun i ↦ (bDelta i : ℂ))) k‖ ^ 2) := by
  intro F S Dinv
  have hF1 : F * Fᴴ = 1 := posDFT2DFlat_mul_conjTranspose n
  have hAc := (real_bccb_transpose_mul_spectral hA).1
  have hsol := spectralTikhonovSol_eq_tikhonovTVSol hA hker bDelta hμ
  let resC : Fin (n * n) → ℂ := fun i ↦ ((A *ᵥ tikhonovTVSol A bDelta μ - bDelta) i : ℂ)
  have hres_norm : ∑ i : Fin (n * n), (A *ᵥ tikhonovTVSol A bDelta μ - bDelta) i ^ 2 =
      ∑ i : Fin (n * n), ‖resC i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [resC]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hFres : F *ᵥ resC = (S * Sᴴ * Dinv - 1) *ᵥ (F *ᵥ fun i ↦ (bDelta i : ℂ)) := by
    have hres_vec : resC = A.map Complex.ofReal *ᵥ spectralTikhonovSol A bDelta μ -
        fun i ↦ (bDelta i : ℂ) := by
      ext i; rw [hsol]; simp [resC, Matrix.mulVec, dotProduct]
    rw [hres_vec, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, hAc,
      spectralTikhonovSol]
    congr 1
    change F *ᵥ ((Fᴴ * S * F) *ᵥ (Fᴴ *ᵥ (Dinv *ᵥ (Sᴴ *ᵥ (F *ᵥ fun i ↦ (bDelta i : ℂ)))))) =
      (S * Sᴴ * Dinv) *ᵥ (F *ᵥ fun i ↦ (bDelta i : ℂ))
    simp only [Matrix.mulVec_mulVec]; congr 1
    have hmul : F * (Fᴴ * S * F * (Fᴴ * (Dinv * (Sᴴ * F)))) =
        (F * Fᴴ) * S * (F * Fᴴ) * (Dinv * Sᴴ) * F := by simp only [Matrix.mul_assoc]
    rw [hmul, hF1, Matrix.one_mul, Matrix.mul_one]
    have hcomm : Dinv * Sᴴ = Sᴴ * Dinv := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp [mul_comm]
    rw [hcomm, ← Matrix.mul_assoc]
  rw [gcvResidual, hres_norm, ← sum_norm_sq_posDFT2DFlat_mulVec n resC, hFres]

/-- Spectral closed form for `gcvTrace A μ` (L404) and its real positive-sum formula. -/
theorem gcvTrace_eq_spectral {n : ℕ} [NeZero n] {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    {μ : ℝ} (hμ : 0 < μ) :
    let S := Matrix.diagonal (bccbEigFlat n (A.map Complex.ofReal))
    let Dinv := Matrix.diagonal (fun k ↦ (tikhonovDenom A μ k)⁻¹)
    (gcvTrace A μ : ℂ) = (1 - S * Sᴴ * Dinv).trace ∧
      gcvTrace A μ = ∑ k : Fin (n * n),
        (μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k)) /
          (‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 +
            μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k)) := by
  intro S Dinv
  let F := posDFT2DFlat n
  have hF1 : F * Fᴴ = 1 := posDFT2DFlat_mul_conjTranspose n
  have hF2 : Fᴴ * F = 1 := conjTranspose_mul_posDFT2DFlat n
  obtain ⟨hAc, hAt, _⟩ := real_bccb_transpose_mul_spectral hA
  have hHinv : ((tikhonovNormalMatrix A μ)⁻¹).map Complex.ofReal = Fᴴ * Dinv * F := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_tikhonovNormalMatrix hker hμ).isUnit
    have hprod : (tikhonovNormalMatrix A μ).map Complex.ofReal *
        ((tikhonovNormalMatrix A μ)⁻¹).map Complex.ofReal = 1 := by
      rw [← matrix_map_ofReal_mul, Matrix.mul_nonsing_inv _ hu]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hspec : (tikhonovNormalMatrix A μ).map Complex.ofReal * (Fᴴ * Dinv * F) = 1 := by
      rw [tikhonovNormalMatrix_spectral n hA μ]
      calc Fᴴ * Matrix.diagonal (tikhonovDenom A μ) * F * (Fᴴ * Dinv * F)
          = Fᴴ * Matrix.diagonal (tikhonovDenom A μ) * (F * Fᴴ) * Dinv * F := by
            simp only [Matrix.mul_assoc]
        _ = Fᴴ * (Matrix.diagonal (tikhonovDenom A μ) * Dinv) * F := by
            rw [hF1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [tikhonovDenom_diag_mul_inv n hA hker hμ, Matrix.mul_one, hF2]
    exact (Matrix.inv_eq_right_inv hprod).symm.trans (Matrix.inv_eq_right_inv hspec)
  have htr_C : (gcvTrace A μ : ℂ) = (1 - S * Sᴴ * Dinv).trace := by
    rw [gcvTrace]
    have hmap : ((1 - A * (tikhonovNormalMatrix A μ)⁻¹ * Aᵀ).trace : ℂ) =
        ((1 - A * (tikhonovNormalMatrix A μ)⁻¹ * Aᵀ).map Complex.ofReal).trace := by
      simp [Matrix.trace]
    have hsub : (1 - A * (tikhonovNormalMatrix A μ)⁻¹ * Aᵀ).map Complex.ofReal =
        1 - (A * (tikhonovNormalMatrix A μ)⁻¹ * Aᵀ).map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, hsub, matrix_map_ofReal_mul, matrix_map_ofReal_mul, hAc, hHinv, hAt,
      Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    have hsimp : (Fᴴ * S * F) * (Fᴴ * Dinv * F) * (Fᴴ * Sᴴ * F) = Fᴴ * (S * Dinv * Sᴴ) * F := by
      calc (Fᴴ * S * F) * (Fᴴ * Dinv * F) * (Fᴴ * Sᴴ * F)
          = Fᴴ * S * (F * Fᴴ) * Dinv * (F * Fᴴ) * Sᴴ * F := by simp only [Matrix.mul_assoc]
        _ = Fᴴ * (S * Dinv * Sᴴ) * F := by rw [hF1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hsimp, Matrix.trace_mul_cycle, hF1, Matrix.one_mul]; congr 1
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; ring
  refine ⟨htr_C, ?_⟩
  have hsum_C : (gcvTrace A μ : ℂ) = ∑ k : Fin (n * n),
      (((μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k)) /
        (‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 +
          μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k)) : ℝ) : ℂ) := by
    rw [htr_C, Matrix.trace]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      S, Dinv]
    have hden : 0 < ‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 +
        μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k) := by
      have hre := tikhonovDenom_re_pos hA hker hμ k
      rwa [tikhonovDenom_eq_real, Complex.ofReal_re] at hre
    have hmul : bccbEigFlat n (A.map Complex.ofReal) k *
        star (bccbEigFlat n (A.map Complex.ofReal) k) =
        ((‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star (bccbEigFlat n (A.map Complex.ofReal) k) =
        starRingEnd ℂ (bccbEigFlat n (A.map Complex.ofReal) k) from rfl,
        Complex.mul_conj', Complex.ofReal_pow]
    have hdenC : ((‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 +
        μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden.ne'
    rw [tikhonovDenom_eq_real]
    erw [hmul]
    push_cast at hdenC ⊢
    field_simp [hdenC]
    ring
  simpa only [← Complex.ofReal_sum, Complex.ofReal_inj] using hsum_C

/-- Strict positivity of the GCV trace denominator `0 < gcvTrace A μ` for `2 ≤ n`, BCCB `A`
with `ker(A) ∩ ker(L_{TV}) = {0}`, and `0 < μ`. -/
theorem gcvTrace_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    {μ : ℝ} (hμ : 0 < μ) : 0 < gcvTrace A μ := by
  rw [(gcvTrace_eq_spectral hA hker hμ).2]
  have hden : ∀ k, 0 < ‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 +
      μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k) := fun k ↦ by
    have hre := tikhonovDenom_re_pos hA hker hμ k
    rwa [tikhonovDenom_eq_real, Complex.ofReal_re] at hre
  have hnn : ∀ k : Fin (n * n),
      0 ≤ (μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k)) /
        (‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 +
          μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k)) := fun k ↦
    div_nonneg (mul_nonneg hμ.le (Matrix.periodicLaplacian2DEig_nonneg n _)) (hden k).le
  let ξ₀ : ZMod n × ZMod n := ((1 : ZMod n), (0 : ZMod n))
  have hξ₀ : ξ₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg ZMod.val (congrArg Prod.fst h0)
    change (1 : ZMod n).val = (0 : ZMod n).val at hval
    have : Fact (1 < n) := ⟨by omega⟩
    rw [ZMod.val_zero, ZMod.val_one] at hval; omega
  let k₀ : Fin (n * n) := zmodProdEquivFlat n ξ₀
  have hpos_term : 0 < (μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k₀)) /
      (‖bccbEigFlat n (A.map Complex.ofReal) k₀‖ ^ 2 +
        μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k₀)) :=
    div_pos (mul_pos hμ (by simpa [k₀] using Matrix.periodicLaplacian2DEig_pos hξ₀)) (hden k₀)
  exact lt_of_lt_of_le hpos_term (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ k₀))

/-- Spectral ratio representation of `gcvFun A bDelta μ` with strictly positive denominator. -/
theorem gcvFun_eq_spectral_ratio {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    let F := posDFT2DFlat n
    let S := Matrix.diagonal (bccbEigFlat n (A.map Complex.ofReal))
    let Dinv := Matrix.diagonal (fun k ↦ (tikhonovDenom A μ k)⁻¹)
    0 < gcvTrace A μ ^ 2 ∧
      gcvFun A bDelta μ =
        (∑ k : Fin (n * n), ‖((S * Sᴴ * Dinv - 1) *ᵥ (F *ᵥ fun i ↦ (bDelta i : ℂ))) k‖ ^ 2) /
        (∑ k : Fin (n * n),
          (μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k)) /
            (‖bccbEigFlat n (A.map Complex.ofReal) k‖ ^ 2 +
              μ * Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k))) ^ 2 := by
  refine ⟨pow_pos (gcvTrace_pos hn hA hker hμ) 2, ?_⟩
  rw [gcvFun, gcvResidual_eq_spectral hA hker bDelta hμ,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), (gcvTrace_eq_spectral hA hker hμ).2]

/-- Algorithm 1 graph Laplacian `L_ω` constructed from the spectral Tikhonov reconstruction
`x^* = Re(spectralTikhonovSol A bDelta μ)`. -/
noncomputable def algo1GraphLaplacian {n : ℕ} [NeZero n]
    (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) (bDelta : Fin (n * n) → ℝ)
    (μ σ : ℝ) (R : ℕ) : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  pixelGraphLaplacianFlat (fun i ↦ (spectralTikhonovSol A bDelta μ i).re) σ R

/-- When `A` is BCCB with `ker(A) ∩ ker(L_{TV}) = {0}` and `μ > 0`, `algo1GraphLaplacian` uses
the exact global Tikhonov minimizer `tikhonovTVSol A bDelta μ`. -/
theorem algo1GraphLaplacian_eq_pixelGraphLaplacianFlat {n : ℕ} [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) {μ : ℝ} (hμ : 0 < μ) (σ : ℝ) (R : ℕ) :
    algo1GraphLaplacian A bDelta μ σ R =
      pixelGraphLaplacianFlat (tikhonovTVSol A bDelta μ) σ R := by
  rw [algo1GraphLaplacian, spectralTikhonovSol_eq_tikhonovTVSol hA hker bDelta hμ]; rfl

/-- Symmetry of the Algorithm 1 graph Laplacian. -/
theorem isSymm_algo1GraphLaplacian {n : ℕ} [NeZero n]
    (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) (bDelta : Fin (n * n) → ℝ)
    (μ σ : ℝ) (R : ℕ) : (algo1GraphLaplacian A bDelta μ σ R).IsSymm :=
  isSymm_pixelGraphLaplacianFlat _ σ R

/-- Positive semidefiniteness of the Algorithm 1 graph Laplacian. -/
theorem posSemidef_algo1GraphLaplacian {n : ℕ} [NeZero n]
    (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) (bDelta : Fin (n * n) → ℝ)
    (μ σ : ℝ) (R : ℕ) : (algo1GraphLaplacian A bDelta μ σ R).PosSemidef :=
  posSemidef_pixelGraphLaplacianFlat _ σ R

/-- Nondegeneracy of the Algorithm 1 graph Laplacian for `2 ≤ n` and `1 ≤ R`. -/
theorem algo1GraphLaplacian_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) (bDelta : Fin (n * n) → ℝ)
    (μ σ : ℝ) {R : ℕ} (hR : 1 ≤ R) : algo1GraphLaplacian A bDelta μ σ R ≠ 0 :=
  pixelGraphLaplacianFlat_ne_zero hn _ σ hR

/-- Constant-kernel characterization of the Algorithm 1 graph Laplacian for `1 ≤ R`. -/
theorem algo1GraphLaplacian_mulVec_eq_zero_iff {n : ℕ} [NeZero n]
    (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) (bDelta : Fin (n * n) → ℝ)
    (μ σ : ℝ) {R : ℕ} (hR : 1 ≤ R) (x : Fin (n * n) → ℝ) :
    algo1GraphLaplacian A bDelta μ σ R *ᵥ x = 0 ↔ ∀ i j : Fin (n * n), x i = x j :=
  pixelGraphLaplacianFlat_mulVec_eq_zero_iff _ σ hR x

/-- Nonnegativity of the Generalized Cross Validation functional `G(μ) ≥ 0`. -/
theorem gcvFun_nonneg {n : ℕ} [NeZero n] (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ)
    (bDelta : Fin (n * n) → ℝ) (μ : ℝ) : 0 ≤ gcvFun A bDelta μ :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Continuity of the Generalized Cross Validation functional `G(μ)` on `(0, ∞)`. -/
theorem continuousOn_gcvFun {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) :
    ContinuousOn (gcvFun A bDelta) (Set.Ioi 0) := by
  let F := posDFT2DFlat n
  let σ : Fin (n * n) → ℂ := bccbEigFlat n (A.map Complex.ofReal)
  let lam : Fin (n * n) → ℝ := fun k ↦
    Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k)
  let y : Fin (n * n) → ℂ := F *ᵥ fun i ↦ (bDelta i : ℂ)
  let den : ℝ → Fin (n * n) → ℝ := fun μ k ↦ ‖σ k‖ ^ 2 + μ * lam k
  let numFn : ℝ → ℝ := fun μ ↦
    ∑ k : Fin (n * n), ‖(σ k * star (σ k) * ((den μ k : ℝ) : ℂ)⁻¹ - 1) * y k‖ ^ 2
  let trFn : ℝ → ℝ := fun μ ↦ ∑ k : Fin (n * n), (μ * lam k) / den μ k
  have hden_pos : ∀ μ ∈ Set.Ioi (0 : ℝ), ∀ k : Fin (n * n), 0 < den μ k := fun μ hμ k ↦ by
    have hre := tikhonovDenom_re_pos hA hker hμ k
    rwa [tikhonovDenom_eq_real, Complex.ofReal_re] at hre
  have hden_cont : ∀ k : Fin (n * n), ContinuousOn (fun μ ↦ den μ k) (Set.Ioi 0) := fun k ↦
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hsum_cont : ∀ (f : Fin (n * n) → ℝ → ℝ),
      (∀ k, ContinuousOn (f k) (Set.Ioi 0)) →
      ContinuousOn (fun μ ↦ ∑ k : Fin (n * n), f k μ) (Set.Ioi 0) := fun f hf ↦ by
    have hgen : ∀ s : Finset (Fin (n * n)),
        ContinuousOn (fun μ ↦ ∑ k ∈ s, f k μ) (Set.Ioi 0) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousOn_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a).add ih
    exact hgen Finset.univ
  have hnum_cont : ContinuousOn numFn (Set.Ioi 0) := by
    refine hsum_cont _ fun k ↦ ?_
    have hdenC : ContinuousOn (fun μ ↦ ((den μ k : ℝ) : ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn (hden_cont k)
    have hinv : ContinuousOn (fun μ ↦ ((den μ k : ℝ) : ℂ)⁻¹) (Set.Ioi 0) :=
      hdenC.inv₀ fun μ hμ ↦ Complex.ofReal_ne_zero.mpr (hden_pos μ hμ k).ne'
    have hterm : ContinuousOn
        (fun μ ↦ (σ k * star (σ k) * ((den μ k : ℝ) : ℂ)⁻¹ - 1) * y k) (Set.Ioi 0) :=
      ((continuousOn_const.mul hinv).sub continuousOn_const).mul continuousOn_const
    exact hterm.norm.pow 2
  have htr_cont : ContinuousOn trFn (Set.Ioi 0) := by
    refine hsum_cont _ fun k ↦ ?_
    exact (continuousOn_id.mul continuousOn_const).div (hden_cont k)
      fun μ hμ ↦ (hden_pos μ hμ k).ne'
  have htr_ne : ∀ μ ∈ Set.Ioi (0 : ℝ), trFn μ ^ 2 ≠ 0 := fun μ hμ ↦ by
    have htr_eq : gcvTrace A μ = trFn μ := (gcvTrace_eq_spectral hA hker hμ).2
    rw [← htr_eq]
    exact (pow_pos (gcvTrace_pos hn hA hker hμ) 2).ne'
  have hrat_cont : ContinuousOn (fun μ ↦ numFn μ / trFn μ ^ 2) (Set.Ioi 0) :=
    hnum_cont.div (htr_cont.pow 2) htr_ne
  refine hrat_cont.congr fun μ hμ ↦ ?_
  have hratio := (gcvFun_eq_spectral_ratio hn hA hker bDelta hμ).2
  rw [hratio]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
  simp only [tikhonovDenom_eq_real]
  change σ k * star (σ k) * ((den μ k : ℝ) : ℂ)⁻¹ * y k - y k =
    (σ k * star (σ k) * ((den μ k : ℝ) : ℂ)⁻¹ - 1) * y k
  ring

/-- Existence of a minimizer of the GCV functional `G(μ)` on every compact positive interval
`[a, b] ⊆ (0, ∞)`. -/
theorem exists_gcvFun_minOn_Icc {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hker : ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0)
    (bDelta : Fin (n * n) → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ μStar ∈ Set.Icc a b, ∀ μ ∈ Set.Icc a b, gcvFun A bDelta μStar ≤ gcvFun A bDelta μ := by
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hcont : ContinuousOn (gcvFun A bDelta) (Set.Icc a b) :=
    (continuousOn_gcvFun hn hA hker bDelta).mono hsub
  obtain ⟨μStar, hmem, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  exact ⟨μStar, hmem, fun μ hμ ↦ hmin hμ⟩

/-- Concrete, unconditional, non-degenerate `2 × 2` (`N = 4`) BCCB witness satisfying all
standing hypotheses for Tikhonov preconditioning, GCV positivity, and Algorithm 1. -/
theorem exists_nontrivial_bccb_algo1_witness :
    ∃ (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (bDelta : Fin (2 * 2) → ℝ),
      A ≠ 0 ∧ (∀ c : ℝ, A ≠ c • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ)) ∧
        bDelta ≠ 0 ∧
        Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A) ∧
        (∑ j : Fin (2 * 2), A j 0 ≠ 0) ∧
        (∀ x : Fin (2 * 2) → ℝ, A *ᵥ x = 0 → tvOperator 2 *ᵥ x = 0 → x = 0) ∧
        0 < gcvTrace A 1 ∧ algo1GraphLaplacian A bDelta 1 1 1 ≠ 0 := by
  let k : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p = (0, 0) then 1 / 2 else if p = (0, 1) ∨ p = (1, 0) then 1 / 4 else 0
  let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
    Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.bccb2D k)
  let bDelta : Fin (2 * 2) → ℝ := Pi.single 0 1
  have hre : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A = Matrix.bccb2D k := by
    ext p q; simp [A]
  have hA_bccb : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A) := by
    rw [hre]; exact Matrix.isBCCB2D_bccb2D k
  have hA00 : A 0 0 = 1 / 2 := by
    have h0 : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := rfl
    simp [A, h0, Matrix.bccb2D_apply, k]
  have hA_ne0 : A ≠ 0 := fun h ↦ by
    have h00 := congrFun₂ h 0 0
    rw [hA00, Matrix.zero_apply] at h00
    norm_num at h00
  have hA01 : A 0 1 = 1 / 4 := by
    have h0 : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := rfl
    have h1 : finProdFinEquiv.symm (1 : Fin (2 * 2)) = (0, 1) := rfl
    have hneg : (-1 : Fin 2) = 1 := rfl
    simp [A, h0, h1, Matrix.bccb2D_apply, hneg, k]
  have hA_ne_smul : ∀ c : ℝ, A ≠ c • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) := fun c hc ↦ by
    have h01 := congrFun₂ hc 0 1
    rw [hA01, Matrix.smul_apply, Matrix.one_apply_ne (by decide)] at h01
    norm_num at h01
  have hb_ne0 : bDelta ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [bDelta] at h0
  have hsum : ∑ j : Fin (2 * 2), A j 0 ≠ 0 := by
    have h0 : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := rfl
    have hval : ∑ j : Fin (2 * 2), A j 0 = 1 := by
      rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
      simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, h0,
        Matrix.bccb2D_col_zero, Fin.sum_univ_two, k]
      norm_num
    rw [hval]; exact one_ne_zero
  have hker : ∀ x : Fin (2 * 2) → ℝ, A *ᵥ x = 0 → tvOperator 2 *ᵥ x = 0 → x = 0 :=
    ker_inter_ker_tvOperator_eq_zero_of_isBCCB2D_colSum_ne_zero 2 hA_bccb hsum
  exact ⟨A, bDelta, hA_ne0, hA_ne_smul, hb_ne0, hA_bccb, hsum, hker,
    gcvTrace_pos (by decide) hA_bccb hker zero_lt_one,
    algo1GraphLaplacian_ne_zero (by decide) A bDelta 1 1 (by decide)⟩

end TikhonovAndGCV

/-! ### 2. Unnormalized DFT Normalization Disproofs (`n = 2`, `N = 4`) -/

section UnnormalizedDFTDisproof

/-- Literal unnormalized 1D DFT matrix `(F₁)_{j,k} = exp(2π i j k / n)`. -/
noncomputable def rawPosDFT1D (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ))

/-- Literal unnormalized 2D DFT matrix `rawPosDFT1D n ⊗ₖ rawPosDFT1D n`. -/
noncomputable def rawPosDFT2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  rawPosDFT1D n ⊗ₖ rawPosDFT1D n

/-- Flattened literal unnormalized 2D DFT matrix on `Fin (n * n)`. -/
noncomputable def rawPosDFT2DFlat (n : ℕ) : Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (rawPosDFT2D n)

/-- `rawPosDFT2DFlat n = (n : ℂ) • posDFT2DFlat n`. -/
theorem rawPosDFT2DFlat_eq_smul_posDFT2DFlat (n : ℕ) [NeZero n] :
    rawPosDFT2DFlat n = (n : ℂ) • posDFT2DFlat n := by
  have h1D : rawPosDFT1D n = (Real.sqrt n : ℂ) • posDFT1D n := by
    have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
    ext j k; rw [Matrix.smul_apply, smul_eq_mul, rawPosDFT1D, Matrix.of_apply, posDFT1D_apply,
      ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have h2D : rawPosDFT2D n = (n : ℂ) • posDFT2D n := by
    ext p q
    simp only [rawPosDFT2D, Matrix.kroneckerMap_apply, posDFT2D_apply, Matrix.smul_apply,
      smul_eq_mul, h1D]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  ext i j
  simp only [rawPosDFT2DFlat, Matrix.reindex_apply, Matrix.submatrix_apply, h2D,
    Matrix.smul_apply, smul_eq_mul, posDFT2DFlat_apply]

private lemma rawPosDFT2DFlat_two_mulVec_e0 :
    (rawPosDFT2DFlat 2 *ᵥ fun i : Fin (2 * 2) ↦
      ((1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) i 0 : ℂ)) = fun _ ↦ 1 := by
  ext k; simp only [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [Finset.sum_eq_single 0]
  · simp [rawPosDFT2DFlat, rawPosDFT2D, rawPosDFT1D,
      show finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) from rfl]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Disproof on `n = 2` (`N = 4`): for `A = 1`, the literal unnormalized spectral decomposition
`F_rawᴴ * diag(F_raw *ᵥ A.col 0) * F_raw` equals `4 • 1 ≠ 1`. -/
theorem erratum2_rawPosDFT2DFlat_spectral_disproof :
    let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := 1
    let Fraw := rawPosDFT2DFlat 2
    let Sraw := Matrix.diagonal (Fraw *ᵥ fun i ↦ (A i 0 : ℂ))
    Frawᴴ * Sraw * Fraw = (4 : ℂ) • A.map Complex.ofReal ∧
      Frawᴴ * Sraw * Fraw ≠ A.map Complex.ofReal := by
  intro A Fraw Sraw
  have hS : Sraw = 1 := by simp only [Sraw, A]; rw [rawPosDFT2DFlat_two_mulVec_e0]; simp
  have hF : Fraw = (2 : ℂ) • posDFT2DFlat 2 := by
    simpa using rawPosDFT2DFlat_eq_smul_posDFT2DFlat 2
  have hprod : Frawᴴ * Sraw * Fraw = (4 : ℂ) • A.map Complex.ofReal := by
    rw [hS, Matrix.mul_one, hF, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      conjTranspose_mul_posDFT2DFlat, smul_smul, show star (2 : ℂ) * (2 : ℂ) = 4 by norm_num]
    ext i j; simp [A, Matrix.one_apply]
  refine ⟨hprod, fun heq ↦ ?_⟩
  rw [hprod] at heq; have h00 := congrFun₂ heq 0 0; simp [A] at h00

/-- Disproof on `n = 2` (`N = 4`): for `A = 1`, `b^δ = fun _ ↦ 1`, and any `μ > 0`, the literal
unnormalized Eq. (2.6) / Algorithm 1 formula produces `4 • x_μ ≠ x_μ`. -/
theorem erratum2_rawPosDFT2DFlat_tikhonov_disproof {μ : ℝ} (hμ : 0 < μ) :
    let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := 1
    let bDelta : Fin (2 * 2) → ℝ := fun _ ↦ 1
    let Fraw := rawPosDFT2DFlat 2
    let Sraw := Matrix.diagonal (Fraw *ᵥ fun i ↦ (A i 0 : ℂ))
    let ΛxRaw := Matrix.diagonal (Fraw *ᵥ fun i ↦ (tvBlockYFin 2 i 0 : ℂ))
    let ΛyRaw := Matrix.diagonal (Fraw *ᵥ fun i ↦ (tvBlockXFin 2 i 0 : ℂ))
    let Draw := Srawᴴ * Sraw + (μ : ℂ) • (ΛxRawᴴ * ΛxRaw + ΛyRawᴴ * ΛyRaw)
    let xRaw := Frawᴴ *ᵥ (Draw⁻¹ *ᵥ (Srawᴴ *ᵥ (Fraw *ᵥ fun i ↦ (bDelta i : ℂ))))
    xRaw = (4 : ℂ) • (fun i ↦ (tikhonovTVSol A bDelta μ i : ℂ)) ∧
      xRaw ≠ (fun i ↦ (tikhonovTVSol A bDelta μ i : ℂ)) := by
  intro A bDelta Fraw Sraw ΛxRaw ΛyRaw Draw xRaw
  have hker : ∀ x : Fin (2 * 2) → ℝ, A *ᵥ x = 0 → tvOperator 2 *ᵥ x = 0 → x = 0 :=
    fun x hAx _ ↦ by simpa [A] using hAx
  have hsol : tikhonovTVSol A bDelta μ = fun _ ↦ 1 := by
    have hunique := (tikhonovTVSol_isUniqueMin hker bDelta hμ (fun _ ↦ 1)).2
    have hobj0 : tikhonovTVObj A bDelta μ (fun _ ↦ 1) = 0 := by
      simp [tikhonovTVObj, A, bDelta, tvOperator_mulVec_const 2 1]
    have hobj_nn : 0 ≤ tikhonovTVObj A bDelta μ (tikhonovTVSol A bDelta μ) := by
      rw [tikhonovTVObj]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    exact (hunique (by linarith)).symm
  have hS : Sraw = 1 := by simp only [Sraw, A]; rw [rawPosDFT2DFlat_two_mulVec_e0]; simp
  have hF : Fraw = (2 : ℂ) • posDFT2DFlat 2 := by
    simpa using rawPosDFT2DFlat_eq_smul_posDFT2DFlat 2
  have hFb : Fraw *ᵥ (fun _ ↦ (1 : ℂ)) = (4 : ℂ) • Pi.single 0 1 := by
    ext k
    have hhalf : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hrow0 : ∀ j : Fin (2 * 2), posDFT2DFlat 2 0 j = (1 / 2 : ℂ) := fun j ↦ by
      rw [posDFT2DFlat_apply, posDFT2D_apply]
      fin_cases j <;> simp [posDFT1D_apply, finProdFinEquiv, hhalf]
    have hsum1 : (posDFT2DFlat 2 *ᵥ (fun _ ↦ (1 : ℂ))) k =
        (2 : ℂ) * (posDFT2DFlat 2 * (posDFT2DFlat 2)ᴴ) k 0 := by
      rw [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, hrow0 j, show star (1 / 2 : ℂ) = 1 / 2 by norm_num]; ring
    rw [hF, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hsum1,
      posDFT2DFlat_mul_conjTranspose, Matrix.one_apply]
    fin_cases k
    · simp; norm_num
    · simp
    · simp
    · simp
  have hLam0 : ∀ (B : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ),
      (∑ i : Fin (2 * 2), B i 0 = 0) → (Fraw *ᵥ fun i ↦ (B i 0 : ℂ)) 0 = 0 := by
    intro B hsumB
    simp only [Matrix.mulVec, dotProduct, Fraw, rawPosDFT2DFlat, rawPosDFT2D,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    have h1 : ∀ j : Fin (2 * 2), ((rawPosDFT1D 2 ⊗ₖ rawPosDFT1D 2)
        (finProdFinEquiv.symm 0) (finProdFinEquiv.symm j)) = 1 := fun j ↦ by
      rw [show finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) from rfl, Matrix.kronecker_apply]
      simp [rawPosDFT1D]
    simp_rw [h1, one_mul, ← Complex.ofReal_sum, hsumB, Complex.ofReal_zero]
  have hY0 : (Fraw *ᵥ fun i ↦ (tvBlockYFin 2 i 0 : ℂ)) 0 = 0 :=
    hLam0 (tvBlockYFin 2) (tvBlock_col0_sum 2).1
  have hX0 : (Fraw *ᵥ fun i ↦ (tvBlockXFin 2 i 0 : ℂ)) 0 = 0 :=
    hLam0 (tvBlockXFin 2) (tvBlock_col0_sum 2).2
  let d : Fin (2 * 2) → ℂ := fun k ↦
    1 + (μ : ℂ) * (star ((Fraw *ᵥ fun i ↦ (tvBlockYFin 2 i 0 : ℂ)) k) *
        (Fraw *ᵥ fun i ↦ (tvBlockYFin 2 i 0 : ℂ)) k +
      star ((Fraw *ᵥ fun i ↦ (tvBlockXFin 2 i 0 : ℂ)) k) *
        (Fraw *ᵥ fun i ↦ (tvBlockXFin 2 i 0 : ℂ)) k)
  have hDraw : Draw = Matrix.diagonal d := by
    rw [show Draw = Srawᴴ * Sraw + (μ : ℂ) • (ΛxRawᴴ * ΛxRaw + ΛyRawᴴ * ΛyRaw) from rfl, hS,
      Matrix.conjTranspose_one, Matrix.mul_one]
    simp only [ΛxRaw, ΛyRaw, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_add, ← Matrix.diagonal_one]
    ext i j; by_cases hij : i = j
    · subst hij; simp [d]; ring
    · simp [hij]
  have hd_re : ∀ k, 1 ≤ (d k).re := fun k ↦ by
    have hsq : ∀ z : ℂ, 0 ≤ (star z * z).re := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    rw [show (d k).re = 1 + μ * ((star ((Fraw *ᵥ fun i ↦ (tvBlockYFin 2 i 0 : ℂ)) k) *
        (Fraw *ᵥ fun i ↦ (tvBlockYFin 2 i 0 : ℂ)) k).re +
        (star ((Fraw *ᵥ fun i ↦ (tvBlockXFin 2 i 0 : ℂ)) k) *
        (Fraw *ᵥ fun i ↦ (tvBlockXFin 2 i 0 : ℂ)) k).re) from by simp [d]]
    linarith [mul_nonneg hμ.le (add_nonneg
      (hsq ((Fraw *ᵥ fun i ↦ (tvBlockYFin 2 i 0 : ℂ)) k))
      (hsq ((Fraw *ᵥ fun i ↦ (tvBlockXFin 2 i 0 : ℂ)) k)))]
  have hDraw_unit : IsUnit Draw.det := by
    rw [hDraw, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ hk ↦ by
      have := hd_re k; rw [hk, Complex.zero_re] at this; linarith)
  have hxRaw : xRaw = fun _ ↦ (4 : ℂ) := by
    have hDmul : Draw *ᵥ ((4 : ℂ) • Pi.single (0 : Fin (2 * 2)) 1) =
        (4 : ℂ) • Pi.single 0 1 := by
      rw [hDraw]; ext k
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hk : k = 0
      · subst hk; have hd0 : d 0 = 1 := by dsimp only [d]; rw [hY0, hX0]; simp
        rw [hd0]; simp
      · simp [hk]
    have hDinv : Draw⁻¹ *ᵥ ((4 : ℂ) • Pi.single (0 : Fin (2 * 2)) 1) =
        (4 : ℂ) • Pi.single 0 1 := by
      conv_lhs => rw [← hDmul]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDraw_unit, Matrix.one_mulVec]
    change Frawᴴ *ᵥ (Draw⁻¹ *ᵥ (Srawᴴ *ᵥ (Fraw *ᵥ fun _ ↦ (1 : ℂ)))) = fun _ ↦ 4
    rw [hS, Matrix.conjTranspose_one, Matrix.one_mulVec, hFb, hDinv]
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single 0]
    · simp [Fraw, rawPosDFT2DFlat, rawPosDFT2D, rawPosDFT1D,
        show finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) from rfl]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hxtrue : (fun i ↦ (tikhonovTVSol A bDelta μ i : ℂ)) = fun _ ↦ (1 : ℂ) := by
    rw [hsol]; rfl
  refine ⟨by rw [hxRaw, hxtrue]; ext i; simp, ?_⟩
  rw [hxRaw, hxtrue]; intro heq; have h0 := congrFun heq 0; norm_num at h0

end UnnormalizedDFTDisproof

end Papers.arxiv_2102_10327
