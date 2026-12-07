module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Lindenbaum, Amir Sagiv, Gal Mishne,
   Ronen Talmon, "Kernel-based parameter estimation of dynamical systems with unknown
   observation functions", arXiv:2009.04142 (v1), https://arxiv.org/abs/2009.04142v1, DOI:
   https://doi.org/10.1063/5.0044529. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Nonlinear Feature Kernels, HSIC, Gaussian Kernel Scores, and Bandwidth Properties

Formalizes the feature-map centering identities, empirical Hilbert–Schmidt Independence Criterion
(HSIC), Gaussian kernel Gram matrices, normalized kernel score vs. doubly-centered kernel
alignment (CKA), Pythagorean norm comparison, max-min bandwidth scaling invariance, uniform grid
expected discretization error, and reparametrization non-convexity.

## Main declarations

- `Papers.arxiv_2009_04142.centeredFeature`: centered feature vectors in an arbitrary real inner
  product space.
- `Papers.arxiv_2009_04142.sum_norm_sq_centeredFeature_eq_trace_gram_mul_consensus`,
  `Papers.arxiv_2009_04142.frobenius_norm_sq_mul_consensus_eq_trace`: trace identity
  `‖Φ * H‖_F^2 = Tr(K * H)` for Gram matrix `K = Φᵀ * Φ`.
- `Papers.arxiv_2009_04142.hsic`,
  `Papers.arxiv_2009_04142.frobenius_norm_sq_crossCovariance_eq_hsic`: empirical HSIC and its
  cross-covariance Frobenius identity.
- `Papers.arxiv_2009_04142.gaussianGram`, `Papers.arxiv_2009_04142.kernelScore`,
  `Papers.arxiv_2009_04142.ckaScore`: Gaussian Gram matrices, paper score, and doubly-centered
  kernel alignment score.
- `Papers.arxiv_2009_04142.hsic_eq_inner_doublyCentered`,
  `Papers.arxiv_2009_04142.frobenius_norm_sq_mul_consensus_decomp`,
  `Papers.arxiv_2009_04142.abs_kernelScore_le_abs_ckaScore`,
  `Papers.arxiv_2009_04142.abs_ckaScore_le_one`: Pythagorean norm gap and Cauchy–Schwarz
  bounds.
- `Papers.arxiv_2009_04142.maxMinBandwidth`,
  `Papers.arxiv_2009_04142.gaussianGram_maxMinBandwidth_smul`,
  `Papers.arxiv_2009_04142.expected_grid_dist_eq_quarter`,
  `Papers.arxiv_2009_04142.not_convexOn_reparametrized_strictConvex`: max-min scale
  invariance, `Δω / 4` grid error, and reparametrization non-convexity.

## Source correspondence

Formalizes Section 3.2 (`sec:nl`, Eqs. `eq:ml_nl_raw`, `eq:phi2ker`, `eq:gram`, `eq:w_ml`),
Appendix A (`ap:phi2ker`), Section 4.1 (`sec:method`, Eqs. `eq:kernely`, `eq:kernelx`,
`eq:score`, `eq:MaxMin`), and Section 4.2 (`eq:opt_prob`) of
`main.tex` (`arXiv:2009.04142v1`).

## Formalization Notes

In Eqs. `eq:omega_mid` and `eq:w_ml` (`main.tex:301, 310`), `‖Φ̄‖_F^2 = Tr(K^y H)` is conflated
with `‖K^y H‖_F^2`, and Eq. `eq:score` (`main.tex:340`) normalizes by `‖K^x H‖_F ‖K^y H‖_F`
rather than the doubly-centered norms `‖H K^x H‖_F ‖H K^y H‖_F`. Both the literal expressions
and their corrected identities are formalized here (`not_trace_mul_H_eq_frobenius_norm_sq`,
`frobenius_norm_sq_mul_consensus_decomp`, `ckaScore`). All results hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_04142

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Centered Feature Maps and Empirical HSIC (Section 3.2 & Appendix A) -/

section FeatureCentering

/-- Centered feature family `φ̄ j = φ j - N⁻¹ ∑ i, φ i` in a real inner product space. -/
def centeredFeature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (φ : Fin N → E) (j : Fin N) : E :=
  φ j - (N : ℝ)⁻¹ • ∑ i : Fin N, φ i

/-- Definitional formula for `centeredFeature`. -/
theorem centeredFeature_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (φ : Fin N → E) :
    centeredFeature φ = fun j ↦ φ j - (N : ℝ)⁻¹ • ∑ i : Fin N, φ i := by rfl

@[simp]
theorem centeredFeature_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (φ : Fin N → E) (j : Fin N) :
    centeredFeature φ j = φ j - (N : ℝ)⁻¹ • ∑ i : Fin N, φ i := by rfl

/-- Inner product of two centered feature vectors expanded in terms of `Matrix.gram ℝ φ`. -/
theorem inner_centeredFeature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (φ : Fin N → E) (i j : Fin N) :
    ⟪centeredFeature φ i, centeredFeature φ j⟫_ℝ =
      (Matrix.consensusProjMatrix (Fin N) * Matrix.gram ℝ φ *
        Matrix.consensusProjMatrix (Fin N)) i j := by
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 i
  · let H := Matrix.consensusProjMatrix (Fin N)
    have hvec (a : Fin N) : centeredFeature φ a = ∑ k : Fin N, H a k • φ k := by
      simp only [H, Matrix.consensusProjMatrix_apply, sub_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.smul_sum, centeredFeature_apply, Fintype.card_fin]
    rw [hvec i, hvec j, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsym : H j l = H l j := by
      simp only [H, Matrix.consensusProjMatrix_apply, eq_comm]
    rw [Matrix.gram_apply, hsym]
    ring

/-- Appendix A identity: the sum of squared norms of centered features equals
`Tr(K * H)` where `K = Matrix.gram ℝ φ` and `H = Matrix.consensusProjMatrix (Fin N)`. -/
theorem sum_norm_sq_centeredFeature_eq_trace_gram_mul_consensus {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ} (φ : Fin N → E) :
    ∑ j : Fin N, ‖centeredFeature φ j‖ ^ 2 =
      (Matrix.gram ℝ φ * Matrix.consensusProjMatrix (Fin N)).trace := by
  have hdiag : ∀ j : Fin N, ‖centeredFeature φ j‖ ^ 2 =
      (Matrix.consensusProjMatrix (Fin N) * Matrix.gram ℝ φ *
        Matrix.consensusProjMatrix (Fin N)) j j := fun j ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_centeredFeature]
  simp_rw [hdiag]
  change (Matrix.consensusProjMatrix (Fin N) * Matrix.gram ℝ φ *
    Matrix.consensusProjMatrix (Fin N)).trace =
    (Matrix.gram ℝ φ * Matrix.consensusProjMatrix (Fin N)).trace
  rw [Matrix.trace_mul_cycle, Matrix.consensusProjMatrix_mul_self, Matrix.trace_mul_comm]

/-- Matrix form of Appendix A: for `Φ : Matrix (Fin p) (Fin N) ℝ`,
`‖Φ * H‖ ^ 2 = ((Φᵀ * Φ) * H).trace`. -/
theorem frobenius_norm_sq_mul_consensus_eq_trace {p N : ℕ} (Φ : Matrix (Fin p) (Fin N) ℝ) :
    ‖Φ * Matrix.consensusProjMatrix (Fin N)‖ ^ 2 =
      ((Φᵀ * Φ) * Matrix.consensusProjMatrix (Fin N)).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_consensusProjMatrix]
  set H := Matrix.consensusProjMatrix (Fin N)
  calc
    (H * Φᵀ * (Φ * H)).trace = ((H * (Φᵀ * Φ)) * H).trace := by
      simp only [Matrix.mul_assoc]
    _ = (H * H * (Φᵀ * Φ)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (H * (Φᵀ * Φ)).trace := by
      rw [Matrix.consensusProjMatrix_mul_self]
    _ = ((Φᵀ * Φ) * H).trace := Matrix.trace_mul_comm _ _

/-- Empirical HSIC score numerator `Tr(Kx * H * Ky * H)` with `H = Matrix.consensusProjMatrix`. -/
def hsic {N : ℕ} (Kx Ky : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (Kx * Matrix.consensusProjMatrix (Fin N) * Ky * Matrix.consensusProjMatrix (Fin N)).trace

/-- Definitional formula for `hsic`. -/
theorem hsic_def {N : ℕ} (Kx Ky : Matrix (Fin N) (Fin N) ℝ) :
    hsic Kx Ky =
      (Kx * Matrix.consensusProjMatrix (Fin N) * Ky *
        Matrix.consensusProjMatrix (Fin N)).trace := by rfl

/-- Symmetry of `hsic` in its two kernel arguments. -/
theorem hsic_comm {N : ℕ} {Kx Ky : Matrix (Fin N) (Fin N) ℝ} :
    hsic Kx Ky = hsic Ky Kx := by
  simp only [hsic_def]
  set H := Matrix.consensusProjMatrix (Fin N)
  calc
    (Kx * H * Ky * H).trace
      = (H * (Kx * H) * Ky).trace := Matrix.trace_mul_cycle (Kx * H) Ky H
    _ = (Ky * (H * (Kx * H))).trace := (Matrix.trace_mul_comm Ky (H * (Kx * H))).symm
    _ = (Ky * H * Kx * H).trace := by simp only [Matrix.mul_assoc]

/-- Cross-covariance Frobenius norm identity (`sec:nl`): for `Cxy = (Ψ * H) * (Φ * H)ᵀ`,
`‖Cxy‖ ^ 2 = hsic (Ψᵀ * Ψ) (Φᵀ * Φ)`. -/
theorem frobenius_norm_sq_crossCovariance_eq_hsic {p q N : ℕ}
    (Ψ : Matrix (Fin q) (Fin N) ℝ) (Φ : Matrix (Fin p) (Fin N) ℝ) :
    ‖(Ψ * Matrix.consensusProjMatrix (Fin N)) *
      (Φ * Matrix.consensusProjMatrix (Fin N))ᵀ‖ ^ 2 =
      hsic (Ψᵀ * Ψ) (Φᵀ * Φ) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp_rw [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_consensusProjMatrix]
  rw [hsic_def]
  set H := Matrix.consensusProjMatrix (Fin N)
  have hH : H * H = H := Matrix.consensusProjMatrix_mul_self
  calc
    (Φ * H * (H * Ψᵀ) * (Ψ * H * (H * Φᵀ))).trace
      = (Φ * ((H * H) * Ψᵀ * Ψ * (H * H) * Φᵀ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Φ * (H * (Ψᵀ * Ψ) * H * Φᵀ)).trace := by
        simp only [hH, Matrix.mul_assoc]
    _ = (H * (Ψᵀ * Ψ) * H * (Φᵀ * Φ)).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = ((Ψᵀ * Ψ) * H * (Φᵀ * Φ) * H).trace := by
        have hassoc : H * (Ψᵀ * Ψ) * H * (Φᵀ * Φ) =
            H * ((Ψᵀ * Ψ) * H * (Φᵀ * Φ)) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, Matrix.trace_mul_comm]

/-- Inner-product-space HSIC identity: `hsic (gram ℝ ψ) (gram ℝ φ)` equals the sum of products
of centered feature inner products. -/
theorem sum_inner_centeredFeature_mul_eq_hsic {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {N : ℕ} (ψ : Fin N → E₁) (φ : Fin N → E₂) :
    ∑ i : Fin N, ∑ j : Fin N,
        ⟪centeredFeature ψ i, centeredFeature ψ j⟫_ℝ *
          ⟪centeredFeature φ i, centeredFeature φ j⟫_ℝ =
      hsic (Matrix.gram ℝ ψ) (Matrix.gram ℝ φ) := by
  rw [hsic_def]
  set H := Matrix.consensusProjMatrix (Fin N)
  have hH : H * H = H := Matrix.consensusProjMatrix_mul_self
  have hHT : Hᵀ = H := Matrix.transpose_consensusProjMatrix
  have h1 : ∀ i j, ⟪centeredFeature ψ i, centeredFeature ψ j⟫_ℝ =
      (H * Matrix.gram ℝ ψ * H) i j := fun i j ↦ inner_centeredFeature ψ i j
  have h2 : ∀ i j, ⟪centeredFeature φ i, centeredFeature φ j⟫_ℝ =
      (H * Matrix.gram ℝ φ * H) i j := fun i j ↦ inner_centeredFeature φ i j
  simp_rw [h1, h2]
  have hg : (Matrix.gram ℝ ψ)ᵀ = Matrix.gram ℝ ψ := by
    ext a b; exact real_inner_comm _ _
  have hsymm : (H * Matrix.gram ℝ ψ * H)ᵀ = H * Matrix.gram ℝ ψ * H := by
    simp only [Matrix.transpose_mul, hHT, hg, Matrix.mul_assoc]
  have htr : ∑ i : Fin N, ∑ j : Fin N,
      (H * Matrix.gram ℝ ψ * H) i j * (H * Matrix.gram ℝ φ * H) i j =
      ((H * Matrix.gram ℝ ψ * H) * (H * Matrix.gram ℝ φ * H)).trace := by
    rw [← Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hsymm]
  rw [htr]
  calc
    ((H * Matrix.gram ℝ ψ * H) * (H * Matrix.gram ℝ φ * H)).trace
      = (H * (Matrix.gram ℝ ψ * H * Matrix.gram ℝ φ) * H).trace := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc H H (Matrix.gram ℝ φ * H), hH]
    _ = ((H * H) * (Matrix.gram ℝ ψ * H * Matrix.gram ℝ φ)).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (H * (Matrix.gram ℝ ψ * H * Matrix.gram ℝ φ)).trace := by rw [hH]
    _ = (Matrix.gram ℝ ψ * H * Matrix.gram ℝ φ * H).trace := Matrix.trace_mul_comm _ _

/-- Identity connecting `‖K * H‖ ^ 2` to `(K * H * K).trace` when `Kᵀ = K` (correcting the
conflation with `(K * H).trace` in Eqs. `eq:omega_mid` and `eq:w_ml`). -/
theorem frobenius_norm_sq_mul_consensus_eq_trace_square {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsSymm) :
    ‖K * Matrix.consensusProjMatrix (Fin N)‖ ^ 2 =
      (K * Matrix.consensusProjMatrix (Fin N) * K).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_consensusProjMatrix, hK.eq]
  set H := Matrix.consensusProjMatrix (Fin N)
  calc
    (H * K * (K * H)).trace = ((H * (K * K)) * H).trace := by simp only [Matrix.mul_assoc]
    _ = (H * H * (K * K)).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (H * (K * K)).trace := by rw [Matrix.consensusProjMatrix_mul_self]
    _ = (K * K * H).trace := Matrix.trace_mul_comm _ _
    _ = (K * H * K).trace := (Matrix.trace_mul_cycle K H K).symm

/-- Concrete `Fin 2` counterexample showing `(K * H).trace ≠ ‖K * H‖ ^ 2` in general
(disproving the intermediate equality `‖Φ̄‖_F^2 = ‖K H‖_F^2` of Eqs. `eq:omega_mid`/`eq:w_ml`). -/
theorem not_trace_mul_H_eq_frobenius_norm_sq :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ), K.IsSymm ∧
      (K * Matrix.consensusProjMatrix (Fin 2)).trace ≠
        ‖K * Matrix.consensusProjMatrix (Fin 2)‖ ^ 2 := by
  refine ⟨Matrix.of ![![1, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 1]], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.consensusProjMatrix_apply, Matrix.of_apply, Fin.isValue]
    norm_num

end FeatureCentering

/-! ### 2. Gaussian Kernels, Kernel Score, Doubly-Centered CKA, and Norm Gap (Section 4.1) -/

section GaussianKernelAndScore

/-- Gaussian kernel Gram matrix `K_{ij} = exp (-dist (v i) (v j) ^ 2 / ε)`. -/
def gaussianGram {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (v : Fin N → E) (ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-dist (v i) (v j) ^ 2 / ε)

/-- Definitional formula for `gaussianGram`. -/
theorem gaussianGram_def {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (v : Fin N → E) (ε : ℝ) :
    gaussianGram v ε = Matrix.of fun i j ↦ Real.exp (-dist (v i) (v j) ^ 2 / ε) := by rfl

@[simp]
theorem gaussianGram_apply {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (v : Fin N → E) (ε : ℝ) (i j : Fin N) :
    gaussianGram v ε i j = Real.exp (-dist (v i) (v j) ^ 2 / ε) := by rfl

/-- Every Gaussian kernel Gram matrix is symmetric. -/
theorem isSymm_gaussianGram {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (v : Fin N → E) (ε : ℝ) : (gaussianGram v ε).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gaussianGram_apply, dist_comm]

/-- Diagonal entries of `gaussianGram` are identically `1`. -/
theorem gaussianGram_diag {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (v : Fin N → E) (ε : ℝ) (i : Fin N) :
    gaussianGram v ε i i = 1 := by
  simp [gaussianGram_apply]

/-- Every entry of `gaussianGram` is strictly positive. -/
theorem gaussianGram_pos {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (v : Fin N → E) (ε : ℝ) (i j : Fin N) :
    0 < gaussianGram v ε i j :=
  Real.exp_pos _

/-- Every entry of `gaussianGram` is at most `1` when `0 < ε`. -/
theorem gaussianGram_le_one {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (v : Fin N → E) {ε : ℝ} (hε : 0 < ε) (i j : Fin N) :
    gaussianGram v ε i j ≤ 1 := by
  rw [gaussianGram_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hε.le

/-- On a metric space with `0 < ε`, `gaussianGram v ε i j = 1` iff `v i = v j`. -/
theorem gaussianGram_eq_one_iff {E : Type*} [MetricSpace E] {N : ℕ}
    (v : Fin N → E) {ε : ℝ} (hε : 0 < ε) (i j : Fin N) :
    gaussianGram v ε i j = 1 ↔ v i = v j := by
  rw [gaussianGram_apply, Real.exp_eq_one_iff, div_eq_zero_iff]
  simp [hε.ne', dist_eq_zero]

/-- An isometry `G` leaves the Gaussian Gram matrix invariant. -/
theorem gaussianGram_comp_isometry {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {N : ℕ} {G : E₁ → E₂} (hG : Isometry G)
    (v : Fin N → E₁) (ε : ℝ) :
    gaussianGram (G ∘ v) ε = gaussianGram v ε := by
  ext i j
  simp only [gaussianGram_apply, Function.comp_apply, hG.dist_eq]

/-- Paper's normalized HSIC score `Tr(Kx * H * Ky * H) / (‖Kx * H‖ * ‖Ky * H‖)` (`eq:score`). -/
def kernelScore {N : ℕ} (Kx Ky : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  hsic Kx Ky /
    (‖Kx * Matrix.consensusProjMatrix (Fin N)‖ * ‖Ky * Matrix.consensusProjMatrix (Fin N)‖)

/-- Definitional formula for `kernelScore`. -/
theorem kernelScore_def {N : ℕ} (Kx Ky : Matrix (Fin N) (Fin N) ℝ) :
    kernelScore Kx Ky =
      hsic Kx Ky /
        (‖Kx * Matrix.consensusProjMatrix (Fin N)‖ *
          ‖Ky * Matrix.consensusProjMatrix (Fin N)‖) := by rfl

/-- Doubly-centered kernel alignment (CKA) score
`Tr(Kx * H * Ky * H) / (‖H * Kx * H‖ * ‖H * Ky * H‖)`. -/
def ckaScore {N : ℕ} (Kx Ky : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  hsic Kx Ky /
    (‖Matrix.consensusProjMatrix (Fin N) * Kx * Matrix.consensusProjMatrix (Fin N)‖ *
      ‖Matrix.consensusProjMatrix (Fin N) * Ky * Matrix.consensusProjMatrix (Fin N)‖)

/-- Definitional formula for `ckaScore`. -/
theorem ckaScore_def {N : ℕ} (Kx Ky : Matrix (Fin N) (Fin N) ℝ) :
    ckaScore Kx Ky =
      hsic Kx Ky /
        (‖Matrix.consensusProjMatrix (Fin N) * Kx * Matrix.consensusProjMatrix (Fin N)‖ *
          ‖Matrix.consensusProjMatrix (Fin N) * Ky * Matrix.consensusProjMatrix (Fin N)‖) := by rfl

/-- Fundamental inner-product identity: for symmetric `Kx`, `hsic Kx Ky` equals the Frobenius
inner product `⟪H * Kx * H, H * Ky * H⟫_ℝ` of the doubly-centered kernels. -/
theorem hsic_eq_inner_doublyCentered {N : ℕ} {Kx Ky : Matrix (Fin N) (Fin N) ℝ}
    (hKx : Kx.IsSymm) :
    hsic Kx Ky =
      ⟪Matrix.consensusProjMatrix (Fin N) * Kx * Matrix.consensusProjMatrix (Fin N),
        Matrix.consensusProjMatrix (Fin N) * Ky * Matrix.consensusProjMatrix (Fin N)⟫_ℝ := by
  rw [hsic_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp_rw [Matrix.transpose_mul, Matrix.transpose_consensusProjMatrix]
  rw [hKx.eq]
  set H := Matrix.consensusProjMatrix (Fin N)
  have hH : H * H = H := Matrix.consensusProjMatrix_mul_self
  calc
    (Kx * H * Ky * H).trace = (H * (Kx * H * Ky)).trace := Matrix.trace_mul_comm _ _
    _ = (H * H * (Kx * H * Ky)).trace := by rw [hH]
    _ = (H * (Kx * H * Ky) * H).trace := (Matrix.trace_mul_cycle _ _ _).symm
    _ = (H * (Kx * H) * (H * Ky * H)).trace := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc H H (Ky * H), hH]

/-- Pythagorean decomposition of `K * H`:
`‖K * H‖ ^ 2 = ‖H * K * H‖ ^ 2 + ‖(1 - H) * K * H‖ ^ 2` where `H = consensusProjMatrix`. -/
theorem frobenius_norm_sq_mul_consensus_decomp {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    ‖K * Matrix.consensusProjMatrix (Fin N)‖ ^ 2 =
      ‖Matrix.consensusProjMatrix (Fin N) * K * Matrix.consensusProjMatrix (Fin N)‖ ^ 2 +
        ‖(1 - Matrix.consensusProjMatrix (Fin N)) * K *
          Matrix.consensusProjMatrix (Fin N)‖ ^ 2 := by
  let H := Matrix.consensusProjMatrix (Fin N)
  have hH : H * H = H := Matrix.consensusProjMatrix_mul_self
  have hHT : Hᵀ = H := Matrix.transpose_consensusProjMatrix
  have hsplit : K * H = H * K * H + (1 - H) * K * H := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have horth : ⟪H * K * H, (1 - H) * K * H⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, hHT]
    have hH1 : H * (1 - H) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hH, sub_self]
    simp only [Matrix.mul_assoc]
    have hkill : H * (Kᵀ * (H * ((1 - H) * (K * H)))) = 0 := by
      rw [← Matrix.mul_assoc H (1 - H) (K * H), hH1, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_zero]
    rw [hkill, Matrix.trace_zero]
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- Norm comparison between doubly-centered and right-centered matrices: `‖H * K * H‖ ≤ ‖K * H‖`. -/
theorem frobenius_norm_doublyCentered_le {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    ‖Matrix.consensusProjMatrix (Fin N) * K * Matrix.consensusProjMatrix (Fin N)‖ ≤
      ‖K * Matrix.consensusProjMatrix (Fin N)‖ := by
  have hd := frobenius_norm_sq_mul_consensus_decomp K
  have hsq : ‖Matrix.consensusProjMatrix (Fin N) * K * Matrix.consensusProjMatrix (Fin N)‖ ^ 2 ≤
      ‖K * Matrix.consensusProjMatrix (Fin N)‖ ^ 2 := by
    linarith [hd, sq_nonneg ‖(1 - Matrix.consensusProjMatrix (Fin N)) * K *
      Matrix.consensusProjMatrix (Fin N)‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Equality `‖H * K * H‖ = ‖K * H‖` holds iff `(1 - H) * K * H = 0`. -/
theorem frobenius_norm_doublyCentered_eq_iff {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    ‖Matrix.consensusProjMatrix (Fin N) * K * Matrix.consensusProjMatrix (Fin N)‖ =
      ‖K * Matrix.consensusProjMatrix (Fin N)‖ ↔
      (1 - Matrix.consensusProjMatrix (Fin N)) * K * Matrix.consensusProjMatrix (Fin N) = 0 := by
  constructor
  · intro h
    have hsq : ‖(1 - Matrix.consensusProjMatrix (Fin N)) * K *
        Matrix.consensusProjMatrix (Fin N)‖ ^ 2 = 0 := by
      have hd := frobenius_norm_sq_mul_consensus_decomp K
      rw [h] at hd
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    have hd := frobenius_norm_sq_mul_consensus_decomp K
    rw [h, norm_zero, zero_pow two_ne_zero, add_zero] at hd
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hd.symm

/-- For a symmetric matrix `K`, `(1 - H) * K * H = 0` iff all row sums of `K` are equal. -/
theorem one_sub_H_mul_symm_mul_H_eq_zero_iff_const_rowSum {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsSymm) :
    (1 - Matrix.consensusProjMatrix (Fin N)) * K * Matrix.consensusProjMatrix (Fin N) = 0 ↔
      ∀ i j : Fin N, ∑ k : Fin N, K i k = ∑ k : Fin N, K j k := by
  let H := Matrix.consensusProjMatrix (Fin N)
  have h1H : ∀ a b : Fin N, (1 - H) a b = (N : ℝ)⁻¹ := fun a b ↦ by
    simp [H, Matrix.one_apply, Matrix.consensusProjMatrix_apply]
  have hentry : ∀ i j : Fin N, ((1 - H) * K * H) i j =
      (N : ℝ)⁻¹ * (H *ᵥ fun b ↦ ∑ k, K b k) j := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [h1H i _]
    rw [← Finset.mul_sum]
    congr 1
    rw [Matrix.mulVec]
    simp only [Matrix.mul_apply, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsym : K a b = K b a := congrFun (congrFun hK.eq b) a
    have hHsym : H b j = H j b := by
      simp only [H, Matrix.consensusProjMatrix_apply, eq_comm]
    rw [hsym, hHsym, mul_comm]
  by_cases hN : N = 0
  · subst hN
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; ext i; exact Fin.elim0 i
  · have hNinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN)
    constructor
    · intro h i j
      have h0 : ∀ b : Fin N, ((1 - H) * K * H) ⟨0, Nat.pos_of_ne_zero hN⟩ b = 0 :=
        fun b ↦ congrFun (congrFun h _) b
      have hv : H *ᵥ (fun b ↦ ∑ k, K b k) = 0 := by
        ext b
        have hb := h0 b
        rw [hentry] at hb
        exact (mul_eq_zero.mp hb).resolve_left hNinv
      obtain ⟨c, hc⟩ := (Matrix.consensusProjMatrix_mulVec_eq_zero_iff _).mp hv
      have hci := congrFun hc i
      have hcj := congrFun hc j
      rw [hci, hcj]
    · intro hconst
      ext i j
      rw [hentry, Matrix.zero_apply]
      have hc : (fun b ↦ ∑ k, K b k) = fun _ ↦ ∑ k, K ⟨0, Nat.pos_of_ne_zero hN⟩ k :=
        funext fun b ↦ hconst b _
      rw [hc, Matrix.consensusProjMatrix_mulVec_const, Pi.zero_apply, mul_zero]

/-- Universal bound `|ckaScore Kx Ky| ≤ 1` for symmetric matrices `Kx, Ky`. -/
theorem abs_ckaScore_le_one {N : ℕ} {Kx Ky : Matrix (Fin N) (Fin N) ℝ} (hKx : Kx.IsSymm) :
    |ckaScore Kx Ky| ≤ 1 := by
  rw [ckaScore_def, hsic_eq_inner_doublyCentered hKx, abs_div]
  by_cases hden :
      ‖Matrix.consensusProjMatrix (Fin N) * Kx * Matrix.consensusProjMatrix (Fin N)‖ *
        ‖Matrix.consensusProjMatrix (Fin N) * Ky * Matrix.consensusProjMatrix (Fin N)‖ = 0
  · rcases mul_eq_zero.mp hden with h1 | h1
    · simp [norm_eq_zero.mp h1]
    · simp [norm_eq_zero.mp h1]
  · have hpos : 0 < |‖Matrix.consensusProjMatrix (Fin N) * Kx *
        Matrix.consensusProjMatrix (Fin N)‖ *
        ‖Matrix.consensusProjMatrix (Fin N) * Ky * Matrix.consensusProjMatrix (Fin N)‖| :=
      abs_pos.mpr hden
    rw [div_le_one hpos, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _

/-- Universal bound `ckaScore Kx Ky ≤ 1` for symmetric matrices `Kx, Ky`. -/
theorem ckaScore_le_one {N : ℕ} {Kx Ky : Matrix (Fin N) (Fin N) ℝ} (hKx : Kx.IsSymm) :
    ckaScore Kx Ky ≤ 1 :=
  (le_abs_self _).trans (abs_ckaScore_le_one hKx)

/-- The paper's literal `kernelScore` is bounded in magnitude by `|ckaScore|`. -/
theorem abs_kernelScore_le_abs_ckaScore {N : ℕ} (Kx Ky : Matrix (Fin N) (Fin N) ℝ)
    (hHKx : Matrix.consensusProjMatrix (Fin N) * Kx * Matrix.consensusProjMatrix (Fin N) ≠ 0)
    (hHKy : Matrix.consensusProjMatrix (Fin N) * Ky * Matrix.consensusProjMatrix (Fin N) ≠ 0) :
    |kernelScore Kx Ky| ≤ |ckaScore Kx Ky| := by
  rw [kernelScore_def, ckaScore_def, abs_div, abs_div]
  have h1 : 0 < ‖Matrix.consensusProjMatrix (Fin N) * Kx *
      Matrix.consensusProjMatrix (Fin N)‖ := norm_pos_iff.mpr hHKx
  have h2 : 0 < ‖Matrix.consensusProjMatrix (Fin N) * Ky *
      Matrix.consensusProjMatrix (Fin N)‖ := norm_pos_iff.mpr hHKy
  have hden_pos : 0 < |‖Matrix.consensusProjMatrix (Fin N) * Kx *
      Matrix.consensusProjMatrix (Fin N)‖ *
      ‖Matrix.consensusProjMatrix (Fin N) * Ky *
      Matrix.consensusProjMatrix (Fin N)‖| :=
    abs_pos.mpr (mul_pos h1 h2).ne'
  have hle : |‖Matrix.consensusProjMatrix (Fin N) * Kx *
      Matrix.consensusProjMatrix (Fin N)‖ *
      ‖Matrix.consensusProjMatrix (Fin N) * Ky *
      Matrix.consensusProjMatrix (Fin N)‖| ≤
      |‖Kx * Matrix.consensusProjMatrix (Fin N)‖ *
        ‖Ky * Matrix.consensusProjMatrix (Fin N)‖| := by
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (frobenius_norm_doublyCentered_le Kx) (frobenius_norm_doublyCentered_le Ky)
      (norm_nonneg _) (norm_nonneg _)
  exact div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hle

/-- Universal bound `|kernelScore Kx Ky| ≤ 1` for symmetric matrices `Kx, Ky`. -/
theorem abs_kernelScore_le_one {N : ℕ} {Kx Ky : Matrix (Fin N) (Fin N) ℝ} (hKx : Kx.IsSymm) :
    |kernelScore Kx Ky| ≤ 1 := by
  by_cases h1 : Matrix.consensusProjMatrix (Fin N) * Kx * Matrix.consensusProjMatrix (Fin N) = 0
  · simp [kernelScore_def, hsic_eq_inner_doublyCentered hKx, h1]
  · by_cases h2 : Matrix.consensusProjMatrix (Fin N) * Ky * Matrix.consensusProjMatrix (Fin N) = 0
    · simp [kernelScore_def, hsic_eq_inner_doublyCentered hKx, h2]
    · exact (abs_kernelScore_le_abs_ckaScore Kx Ky h1 h2).trans (abs_ckaScore_le_one hKx)

end GaussianKernelAndScore

/-! ### 3. Max-Min Bandwidth, Grid Error Integral, and Non-Convexity (Sections 4.1–4.2) -/

section BandwidthGridAndConvexity

/-- Max-min Gaussian bandwidth `max_j min_{i ≠ j} dist (v i) (v j) ^ 2` (`eq:MaxMin`),
defined as `0` when `N ≤ 1`. -/
def maxMinBandwidth {E : Type*} [PseudoMetricSpace E] {N : ℕ} (v : Fin N → E) : ℝ :=
  if h : 1 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, Nat.zero_lt_of_lt h⟩, Finset.mem_univ _⟩
      fun j ↦ (Finset.univ.erase j).inf'
        (by
          have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by simpa using h
          have h2 : 0 < (Finset.univ.erase j).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
            omega
          exact Finset.card_pos.mp h2)
        fun i ↦ dist (v i) (v j) ^ 2
  else 0

/-- Definitional formula for `maxMinBandwidth`. -/
theorem maxMinBandwidth_def {E : Type*} [PseudoMetricSpace E] {N : ℕ} (v : Fin N → E) :
    maxMinBandwidth v =
      if h : 1 < N then
        (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, Nat.zero_lt_of_lt h⟩, Finset.mem_univ _⟩
          fun j ↦ (Finset.univ.erase j).inf'
            (by
              have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by simpa using h
              have h2 : 0 < (Finset.univ.erase j).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
                omega
              exact Finset.card_pos.mp h2)
            fun i ↦ dist (v i) (v j) ^ 2
      else 0 := by rfl

/-- Scaling homogeneity: `maxMinBandwidth (fun i ↦ c • v i) = c ^ 2 * maxMinBandwidth v`. -/
theorem maxMinBandwidth_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (c : ℝ) (v : Fin N → E) :
    maxMinBandwidth (fun i ↦ c • v i) = c ^ 2 * maxMinBandwidth v := by
  rw [maxMinBandwidth_def, maxMinBandwidth_def]
  split_ifs with h
  · have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have hdist (i j : Fin N) : dist (c • v i) (c • v j) ^ 2 = c ^ 2 * dist (v i) (v j) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hdist]
    have hsup (s : Finset (Fin N)) (hs : s.Nonempty) (f : Fin N → ℝ) :
        s.sup' hs (fun i ↦ c ^ 2 * f i) = c ^ 2 * s.sup' hs f := by
      induction s using Finset.induction with
      | empty => exact False.elim (Finset.not_nonempty_empty hs)
      | insert a t ha ih =>
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simp
        · rw [Finset.sup'_insert (H := ht), Finset.sup'_insert (H := ht), ih ht]
          exact ((monotone_mul_left_of_nonneg hc2).map_sup (f a) (t.sup' ht f)).symm
    have hinf (s : Finset (Fin N)) (hs : s.Nonempty) (f : Fin N → ℝ) :
        s.inf' hs (fun i ↦ c ^ 2 * f i) = c ^ 2 * s.inf' hs f := by
      induction s using Finset.induction with
      | empty => exact False.elim (Finset.not_nonempty_empty hs)
      | insert a t ha ih =>
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simp
        · rw [Finset.inf'_insert (H := ht), Finset.inf'_insert (H := ht), ih ht]
          exact ((monotone_mul_left_of_nonneg hc2).map_inf (f a) (t.inf' ht f)).symm
    have hne (j : Fin N) : (Finset.univ.erase j).Nonempty := by
      have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by simpa using h
      have h2 : 0 < (Finset.univ.erase j).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
        omega
      exact Finset.card_pos.mp h2
    have hinner : ∀ j : Fin N,
        ((Finset.univ.erase j).inf' (hne j) fun i ↦ c ^ 2 * dist (v i) (v j) ^ 2) =
          c ^ 2 * ((Finset.univ.erase j).inf' (hne j) fun i ↦ dist (v i) (v j) ^ 2) :=
      fun j ↦ hinf _ (hne j) _
    simp_rw [hinner]
    exact hsup _ _ _
  · ring

/-- Scaling invariance of the Gaussian kernel under max-min bandwidth (`eq:MaxMin`). -/
theorem gaussianGram_maxMinBandwidth_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {c : ℝ} (hc : c ≠ 0) (v : Fin N → E) (hv : 0 < maxMinBandwidth v) :
    gaussianGram (fun i ↦ c • v i) (maxMinBandwidth (fun i ↦ c • v i)) =
      gaussianGram v (maxMinBandwidth v) := by
  ext i j
  simp only [gaussianGram_apply, maxMinBandwidth_smul]
  have hdist : dist (c • v i) (c • v j) ^ 2 = c ^ 2 * dist (v i) (v j) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hdist]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hbw : maxMinBandwidth v ≠ 0 := hv.ne'
  congr 1
  field_simp [hc2, hbw]

/-- Nearest-neighbor affinity lower bound under max-min bandwidth: for every sample `j`,
some `i ≠ j` satisfies `exp (-1) ≤ K_{ij}`. -/
theorem exists_ne_exp_neg_one_le_gaussianGram_maxMin {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    (hN : 1 < N) (v : Fin N → E) (hv : 0 < maxMinBandwidth v) (j : Fin N) :
    ∃ i : Fin N, i ≠ j ∧ Real.exp (-1) ≤ gaussianGram v (maxMinBandwidth v) i j := by
  have hcard : 0 < (Finset.univ.erase j).card := by
    have hcu : (Finset.univ : Finset (Fin N)).card = N := by simp
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), hcu]
    omega
  have hne : (Finset.univ.erase j).Nonempty := Finset.card_pos.mp hcard
  obtain ⟨i, hi_mem, hi_min⟩ :=
    Finset.exists_mem_eq_inf' hne (fun i ↦ dist (v i) (v j) ^ 2)
  refine ⟨i, (Finset.mem_erase.mp hi_mem).1, ?_⟩
  rw [gaussianGram_apply, Real.exp_le_exp, neg_div, neg_le_neg_iff, div_le_one hv]
  have hle_sup : (Finset.univ.erase j).inf' hne (fun k ↦ dist (v k) (v j) ^ 2) ≤
      maxMinBandwidth v := by
    simp only [maxMinBandwidth_def, hN, ↓reduceDIte]
    exact Finset.le_sup' (fun k ↦ (Finset.univ.erase k).inf' _ fun l ↦ dist (v l) (v k) ^ 2)
      (Finset.mem_univ j)
  linarith [hi_min, hle_sup]

/-- Expected grid distance over `[0, Δω]` (`sec:method` item 1):
`(Δω)⁻¹ * (∫ w in 0..Δω/2, w + ∫ w in Δω/2..Δω, (Δω - w)) = Δω / 4`. -/
theorem expected_grid_dist_eq_quarter {Δω : ℝ} (hΔ : 0 < Δω) :
    Δω⁻¹ * ((∫ w in (0 : ℝ)..(Δω / 2), w) +
      (∫ w in (Δω / 2)..Δω, (Δω - w))) = Δω / 4 := by
  have hint1 : ∫ w in (0 : ℝ)..(Δω / 2), w = Δω ^ 2 / 8 := by
    rw [integral_id]
    ring
  have hint2 : ∫ w in (Δω / 2)..Δω, (Δω - w) = Δω ^ 2 / 8 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [hint1, hint2]
  have hne : Δω ≠ 0 := hΔ.ne'
  field_simp [hne]
  ring

/-- Reparametrization non-convexity (`sec:method` subsection 4.2): a strictly convex quadratic
objective composed with a smooth strictly monotone bijective parameter reparametrization
can fail to be convex. -/
theorem not_convexOn_reparametrized_strictConvex :
    let sTilde : ℝ → ℝ := fun ω ↦ (ω - 1) ^ 2
    let φ : ℝ → ℝ := fun θ ↦ θ ^ 3
    StrictConvexOn ℝ Set.univ sTilde ∧ Function.Bijective φ ∧
      ¬ ConvexOn ℝ Set.univ (sTilde ∘ φ) := by
  intro sTilde φ
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, ?_, ?_⟩
  · have hsub : (x - y) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hmul : 0 < a * b * (x - y) ^ 2 := mul_pos (mul_pos ha hb) hsub
    have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
        a * b * (x - y) ^ 2 := by
      obtain rfl : b = 1 - a := by linarith
      ring
    simp only [sTilde, smul_eq_mul]
    linarith
  · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · exact (Odd.strictMono_pow (by decide : Odd 3)).injective hxy
    · exact ⟨if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ)), by
        dsimp only [φ]
        split_ifs with hy
        · rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
          norm_num
        · push Not at hy
          have hnn : 0 ≤ -y := le_of_lt (neg_pos.mpr hy)
          rw [neg_pow, show ((-1 : ℝ) ^ 3) = -1 by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul hnn]
          norm_num⟩
  · intro hconv
    have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [Function.comp_apply, sTilde, φ, smul_eq_mul] at hineq
    norm_num at hineq

end BandwidthGridAndConvexity

end Papers.arxiv_2009_04142
