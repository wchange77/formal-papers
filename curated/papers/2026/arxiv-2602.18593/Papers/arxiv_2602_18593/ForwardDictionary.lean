module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo,
Antti Aarnio, Mikko Kettunen, Ekaterina Paasonen, Olli Gröhn, and Ville
Kolehmainen, "Sparse Dictionary-Based Solution of Dynamic Inverse Problems",
arXiv:2602.18593 (v1, 2026-02-20), https://arxiv.org/abs/2602.18593v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.TraceInverse
public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Dynamic Forward Operator, Noise Whitening, and Spatiotemporal Kronecker Dictionary

Formalization in Lean with standard axioms of the dynamic linear forward model, stationary Gaussian
noise whitening, spatiotemporal Kronecker dictionary representation, matrix-free forward and
adjoint operator evaluations, and first-order temporal finite-difference and cumulative-sum
dictionaries from Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo, Antti Aarnio, Mikko
Kettunen, Ekaterina Paasonen, Olli Gröhn, and Ville Kolehmainen, *Sparse Dictionary-Based Solution
of Dynamic Inverse Problems* (`arXiv:2602.18593v1`).

## Main declarations

- `Papers.arxiv_2602_18593.dynamicForwardMatrix`,
  `Papers.arxiv_2602_18593.dynamicForwardMatrix_const`,
  `Papers.arxiv_2602_18593.perFrame_forward_iff_vec_eq`: time-indexed block-diagonal forward
  matrix on column-stacked state and data vectors, constant-frame Kronecker reduction `1 ⊗ₖ F₀`, and
  exact equivalence between per-frame observation equations and the vectorized linear system.
- `Papers.arxiv_2602_18593.posDef_one_kronecker`, `Papers.arxiv_2602_18593.inv_one_kronecker`,
  `Papers.arxiv_2602_18593.hermitianInvSqrt`, `Papers.arxiv_2602_18593.whitenOperator`,
  `Papers.arxiv_2602_18593.det_whitenOperator_mul_self`,
  `Papers.arxiv_2602_18593.mahalanobis_kronecker_eq_whitenOperator_norm_sq`,
  `Papers.arxiv_2602_18593.isWhiteningMatrix_one_kronecker_posDefInvSqrt`,
  `Papers.arxiv_2602_18593.multivariateGaussianPDFReal_one_kronecker_whitening`,
  `Papers.arxiv_2602_18593.dictionary_likelihood_norm_sq_eq`: positive definiteness and inversion
  of stationary Kronecker noise covariances `1 ⊗ₖ Γ`, spectral Hermitian inverse square root via
  `Matrix.IsHermitian.invSqrt`, determinant and Mahalanobis-to-Euclidean whitening identities, real
  `Matrix.IsWhiteningMatrix` and `TauCeti.Probability.multivariateGaussianPDFReal` whitening
  bridges, and dictionary likelihood substitution.
- `Papers.arxiv_2602_18593.spatiotemporalDict`,
  `Papers.arxiv_2602_18593.spatiotemporal_ansatz_reconcile`,
  `Papers.arxiv_2602_18593.vec_mul_mul_transpose_eq_spatiotemporalDict_mulVec`,
  `Papers.arxiv_2602_18593.spatiotemporalDict_mulVec`,
  `Papers.arxiv_2602_18593.transpose_spatiotemporalDict_mulVec`,
  `Papers.arxiv_2602_18593.conjTranspose_spatiotemporalDict_mulVec`: spatiotemporal Kronecker
  dictionary `E ⊗ₖ S`, reconciliation of spatial and temporal priors, and matrix-free evaluations
  via `Matrix.vecLinearEquiv`.
- `Papers.arxiv_2602_18593.iasWeightedForwardMatrix`, `Papers.arxiv_2602_18593.algForwardOp`,
  `Papers.arxiv_2602_18593.algAdjointOp`, `Papers.arxiv_2602_18593.algForwardOp_eq_mulVec`,
  `Papers.arxiv_2602_18593.algAdjointOp_eq_conjTranspose_mulVec`,
  `Papers.arxiv_2602_18593.inner_algForwardOp_eq_algAdjointOp`: matrix-free forward and
  conjugate-adjoint algorithms for the variance-weighted operator `F (E ⊗ₖ S) diag(√θ)` and their
  exact `ℓ₂` adjointness on `EuclideanSpace ℂ`.
- `Papers.arxiv_2602_18593.temporalDiffMatrix`, `Papers.arxiv_2602_18593.temporalCumsumMatrix`,
  `Papers.arxiv_2602_18593.temporalDiffMatrix_mul_temporalCumsumMatrix`,
  `Papers.arxiv_2602_18593.temporalCumsumMatrix_mul_temporalDiffMatrix`,
  `Papers.arxiv_2602_18593.inv_temporalDiffMatrix`,
  `Papers.arxiv_2602_18593.temporalDiffMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2602_18593.initial_frame_eq_of_temporalCumsumMatrix`,
  `Papers.arxiv_2602_18593.one_kronecker_mulVec_vec`: first-order temporal finite-difference
  matrix `L`, cumulative-sum inverse `E = L⁻¹`, zero-past initial-frame identity
  `X i 0 = (S * Z) i 0`, and Kronecker spatial-transform vectorization `(1 ⊗ₖ S) *ᵥ Θ.vec`.

## Source correspondence

Corresponds to `Spotlight_Arxiv.tex` (`arXiv:2602.18593v1`):
- `\label{sec:problemDefinition}`,
  `\label{eqn:ForwardModel}`: `Papers.arxiv_2602_18593.dynamicForwardMatrix`,
  `Papers.arxiv_2602_18593.dynamicForwardMatrix_def`,
  `Papers.arxiv_2602_18593.dynamicForwardMatrix_apply`,
  `Papers.arxiv_2602_18593.dynamicForwardMatrix_apply_eq`,
  `Papers.arxiv_2602_18593.dynamicForwardMatrix_apply_ne`,
  `Papers.arxiv_2602_18593.transpose_dynamicForwardMatrix`,
  `Papers.arxiv_2602_18593.conjTranspose_dynamicForwardMatrix`,
  `Papers.arxiv_2602_18593.dynamicForwardMatrix_mulVec`,
  `Papers.arxiv_2602_18593.dynamicForwardMatrix_const`,
  `Papers.arxiv_2602_18593.perFrame_forward_iff_vec_eq`.
- `\label{eq:Likelihood}` and stationary noise whitening:
  `Papers.arxiv_2602_18593.posDef_one_kronecker`, `Papers.arxiv_2602_18593.inv_one_kronecker`,
  `Papers.arxiv_2602_18593.hermitianInvSqrt`, `Papers.arxiv_2602_18593.hermitianInvSqrt_def`,
  `Papers.arxiv_2602_18593.hermitianInvSqrt_eq_eigenvectorUnitary`,
  `Papers.arxiv_2602_18593.isHermitian_hermitianInvSqrt`,
  `Papers.arxiv_2602_18593.posDef_hermitianInvSqrt`,
  `Papers.arxiv_2602_18593.hermitianInvSqrt_mul_self_mul_hermitianInvSqrt`,
  `Papers.arxiv_2602_18593.hermitianInvSqrt_mul_hermitianInvSqrt`,
  `Papers.arxiv_2602_18593.conjTranspose_hermitianInvSqrt_mul_self`,
  `Papers.arxiv_2602_18593.isWhiteningMatrix_one_kronecker_posDefInvSqrt`,
  `Papers.arxiv_2602_18593.whitenOperator`, `Papers.arxiv_2602_18593.whitenOperator_def`,
  `Papers.arxiv_2602_18593.isHermitian_whitenOperator`,
  `Papers.arxiv_2602_18593.conjTranspose_whitenOperator_mul_self`,
  `Papers.arxiv_2602_18593.whitenOperator_mul_kronecker_mul_conjTranspose`,
  `Papers.arxiv_2602_18593.det_whitenOperator_mul_self`,
  `Papers.arxiv_2602_18593.mahalanobis_kronecker_eq_whitenOperator_norm_sq`,
  `Papers.arxiv_2602_18593.likelihood_exp_mahalanobis_eq_whitenOperator`,
  `Papers.arxiv_2602_18593.multivariateGaussianPDFReal_one_kronecker_whitening`,
  `Papers.arxiv_2602_18593.dictionary_likelihood_norm_sq_eq`,
  `Papers.arxiv_2602_18593.dictionary_likelihood_exp_eq`.
- `\label{subsec:dictionary}`,
  `\label{alg:AdjointOp}`: `Papers.arxiv_2602_18593.spatial_prior_cols_iff_eq_mul`,
  `Papers.arxiv_2602_18593.temporal_prior_rows_iff_transpose_eq_mul`,
  `Papers.arxiv_2602_18593.transpose_eq_mul_iff_eq_transpose_mul_transpose`,
  `Papers.arxiv_2602_18593.spatiotemporal_ansatz_reconcile`,
  `Papers.arxiv_2602_18593.spatiotemporalDict`,
  `Papers.arxiv_2602_18593.spatiotemporalDict_def`,
  `Papers.arxiv_2602_18593.spatiotemporalDict_apply`,
  `Papers.arxiv_2602_18593.transpose_spatiotemporalDict`,
  `Papers.arxiv_2602_18593.conjTranspose_spatiotemporalDict`,
  `Papers.arxiv_2602_18593.vec_mul_mul_transpose_eq_spatiotemporalDict_mulVec`,
  `Papers.arxiv_2602_18593.eq_mul_mul_transpose_iff_vec_eq_spatiotemporalDict_mulVec`,
  `Papers.arxiv_2602_18593.spatiotemporalDict_mulVec`,
  `Papers.arxiv_2602_18593.transpose_spatiotemporalDict_mulVec`,
  `Papers.arxiv_2602_18593.conjTranspose_spatiotemporalDict_mulVec`,
  `Papers.arxiv_2602_18593.iasWeightedForwardMatrix`,
  `Papers.arxiv_2602_18593.iasWeightedForwardMatrix_def`,
  `Papers.arxiv_2602_18593.algForwardOp`, `Papers.arxiv_2602_18593.algForwardOp_def`,
  `Papers.arxiv_2602_18593.algAdjointOp`, `Papers.arxiv_2602_18593.algAdjointOp_def`,
  `Papers.arxiv_2602_18593.algForwardOp_eq_mulVec`,
  `Papers.arxiv_2602_18593.algAdjointOp_eq_conjTranspose_mulVec`,
  `Papers.arxiv_2602_18593.inner_algForwardOp_eq_algAdjointOp`.
- `\label{sec:results}`, `\label{L formula}`: `Papers.arxiv_2602_18593.temporalDiffMatrix`,
  `Papers.arxiv_2602_18593.temporalDiffMatrix_def`,
  `Papers.arxiv_2602_18593.temporalDiffMatrix_apply`,
  `Papers.arxiv_2602_18593.temporalCumsumMatrix`,
  `Papers.arxiv_2602_18593.temporalCumsumMatrix_def`,
  `Papers.arxiv_2602_18593.temporalCumsumMatrix_apply`,
  `Papers.arxiv_2602_18593.temporalDiffMatrix_mulVec_zero`,
  `Papers.arxiv_2602_18593.temporalDiffMatrix_mulVec_succ`,
  `Papers.arxiv_2602_18593.temporalCumsumMatrix_mulVec`,
  `Papers.arxiv_2602_18593.temporalDiffMatrix_mul_temporalCumsumMatrix`,
  `Papers.arxiv_2602_18593.temporalCumsumMatrix_mul_temporalDiffMatrix`,
  `Papers.arxiv_2602_18593.isUnit_temporalDiffMatrix`,
  `Papers.arxiv_2602_18593.inv_temporalDiffMatrix`,
  `Papers.arxiv_2602_18593.temporalDiffMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2602_18593.initial_frame_eq_of_temporalCumsumMatrix`,
  `Papers.arxiv_2602_18593.one_kronecker_mulVec_vec_zero_eq_initial_frame`,
  `Papers.arxiv_2602_18593.one_kronecker_mulVec_vec`,
  `Papers.arxiv_2602_18593.exists_nontrivial_spatiotemporal_dictionary_witness`.

## Formalization Notes

Statement discrepancies and formalization notes relative to `Spotlight_Arxiv.tex`:
- In Section 2, the prose writes $\boldsymbol{\epsilon}^{(t)} \in
  \mathbb{C}^{N_P}$, $\Gamma \in \mathbb{C}^{N_T \times N_T}$, and $F \in \mathbb{C}^{M \times N}$
  with $M = N_P N_T$ and $N = N_D N_T$, whereas $\boldsymbol{b}^{(t)} = F^{(t)} \boldsymbol{x}^{(t)}
  + \boldsymbol{\epsilon}^{(t)}$ with $F^{(t)} \in \mathbb{C}^{N_D \times N_P}$ and covariance
  $I_{N_T} \otimes \Gamma$ on $\boldsymbol{b} - F \boldsymbol{x}$ require
  $\boldsymbol{\epsilon}^{(t)} \in \mathbb{C}^{N_D}$, $\Gamma \in \mathbb{C}^{N_D \times N_D}$, and
  $F \in \mathbb{C}^{(N_T N_D) \times (N_T N_P)}$. The formalization indexes `Eps : Matrix nD nT R`,
  `Γ : Matrix nD nD ℂ`, and `dynamicForwardMatrix F : Matrix (nT × nD) (nT × nP) R`.
- In Section 3 (`\label{E formula}` and reconciliation below `\label{final}`), the row index bound
  $1 \le j \le N_s$ is a typographical slip for $1 \le j \le N_P$, and $S Z = \Xi$ has transposed
  dimensions relative to $X^T = E \Xi$ ($X^T \in \mathbb{C}^{N_T \times N_P}$, $E \in
  \mathbb{C}^{N_T \times N_E}$, $S Z \in \mathbb{C}^{N_P \times N_E}$). Setting $\Xi = (S Z)^T$
  reconciles $X = S \Omega$, $X^T = E \Xi$, and $X = \Xi^T E^T = S Z E^T$, formalized in
  `Papers.arxiv_2602_18593.spatiotemporal_ansatz_reconcile`.
-/

@[expose] public section

namespace Papers.arxiv_2602_18593

open scoped ComplexOrder InnerProductSpace Kronecker Matrix


/-! ### 1. Dynamic Forward Model -/

/-- The block-diagonal dynamic forward operator collecting per-frame forward matrices
`F : nT → Matrix nD nP R` into a single matrix of size `(nT × nD) × (nT × nP)` compatible with
column-stacking vectorization `Matrix.vec` (which places the column/time index `nT` first). -/
def dynamicForwardMatrix {nT nD nP R : Type*} [DecidableEq nT] [Zero R]
    (F : nT → Matrix nD nP R) : Matrix (nT × nD) (nT × nP) R :=
  (Matrix.blockDiagonal F).submatrix Prod.swap Prod.swap

section DynamicForwardBasic

variable {nT nD nP R : Type*} [DecidableEq nT]

/-- Definitional expansion of `dynamicForwardMatrix` via `Matrix.blockDiagonal` and `Prod.swap`. -/
theorem dynamicForwardMatrix_def [Zero R] (F : nT → Matrix nD nP R) :
    dynamicForwardMatrix F = (Matrix.blockDiagonal F).submatrix Prod.swap Prod.swap := rfl

/-- Entrywise evaluation of `dynamicForwardMatrix F` at time-space pairs `ti` and `sj`. -/
@[simp, grind =]
theorem dynamicForwardMatrix_apply [Zero R] (F : nT → Matrix nD nP R)
    (ti : nT × nD) (sj : nT × nP) :
    dynamicForwardMatrix F ti sj = if ti.1 = sj.1 then F ti.1 ti.2 sj.2 else 0 := rfl

/-- Diagonal time-block evaluation of `dynamicForwardMatrix F` at matching time index `t`. -/
theorem dynamicForwardMatrix_apply_eq [Zero R] (F : nT → Matrix nD nP R)
    (t : nT) (i : nD) (j : nP) :
    dynamicForwardMatrix F (t, i) (t, j) = F t i j := ite_eq_left rfl

/-- Off-diagonal time-block vanishing of `dynamicForwardMatrix F` for distinct times `t ≠ s`. -/
theorem dynamicForwardMatrix_apply_ne [Zero R] (F : nT → Matrix nD nP R)
    {t s : nT} (hts : t ≠ s) (i : nD) (j : nP) :
    dynamicForwardMatrix F (t, i) (s, j) = 0 := ite_eq_right hts

/-- Transposing `dynamicForwardMatrix F` transposes each frame operator `F t`. -/
@[simp, grind =]
theorem transpose_dynamicForwardMatrix [Zero R] (F : nT → Matrix nD nP R) :
    (dynamicForwardMatrix F)ᵀ = dynamicForwardMatrix fun t ↦ (F t)ᵀ := by
  ext ⟨t, j⟩ ⟨s, i⟩
  simp only [Matrix.transpose_apply, dynamicForwardMatrix_apply, eq_comm]
  split_ifs with h <;> simp [h]

/-- Conjugate-transposing `dynamicForwardMatrix F` conjugate-transposes each frame operator `F t`.
-/
@[simp, grind =]
theorem conjTranspose_dynamicForwardMatrix [AddMonoid R] [StarAddMonoid R]
    (F : nT → Matrix nD nP R) :
    (dynamicForwardMatrix F)ᴴ = dynamicForwardMatrix fun t ↦ (F t)ᴴ := by
  ext ⟨t, j⟩ ⟨s, i⟩
  simp only [Matrix.conjTranspose_apply, dynamicForwardMatrix_apply, eq_comm, apply_ite star,
    star_zero]
  split_ifs with h <;> simp [h]

/-- When the forward matrix is time-invariant (`F t = F₀` for all `t`), `dynamicForwardMatrix`
reduces to the Kronecker product `(1 : Matrix nT nT R) ⊗ₖ F₀`. -/
theorem dynamicForwardMatrix_const [MulZeroOneClass R] (F₀ : Matrix nD nP R) :
    dynamicForwardMatrix (fun _ : nT ↦ F₀) = (1 : Matrix nT nT R) ⊗ₖ F₀ := by
  ext ⟨t, i⟩ ⟨s, j⟩
  simp [Matrix.one_apply]

end DynamicForwardBasic

section DynamicForwardMulVec

variable {nT nD nP R : Type*} [Fintype nT] [DecidableEq nT] [Fintype nP]

/-- Matrix-free per-frame evaluation of `dynamicForwardMatrix F *ᵥ x`: at `(t, i)`, it applies
`F t` to the `t`-th slice `j ↦ x (t, j)`. -/
theorem dynamicForwardMatrix_mulVec [NonUnitalNonAssocSemiring R]
    (F : nT → Matrix nD nP R) (x : nT × nP → R) :
    dynamicForwardMatrix F *ᵥ x = fun ti ↦ (F ti.1 *ᵥ fun j ↦ x (ti.1, j)) ti.2 := by
  ext ⟨t, i⟩
  simp only [Matrix.mulVec, dotProduct, dynamicForwardMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst; simp [Ne.symm hst]
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- Equivalence between the per-frame linear observation model
`B(:, t) = F(t) X(:, t) + Eps(:, t)` for all `t : nT` and the stacked linear system
`B.vec = dynamicForwardMatrix F *ᵥ X.vec + Eps.vec`. -/
theorem perFrame_forward_iff_vec_eq [NonUnitalNonAssocSemiring R]
    (F : nT → Matrix nD nP R) (X : Matrix nP nT R) (B Eps : Matrix nD nT R) :
    (∀ t : nT, (fun i ↦ B i t) = F t *ᵥ (fun j ↦ X j t) + (fun i ↦ Eps i t)) ↔
      B.vec = dynamicForwardMatrix F *ᵥ X.vec + Eps.vec := by
  rw [funext_iff, Prod.forall]
  simp only [funext_iff, Pi.add_apply, Matrix.vec, dynamicForwardMatrix_mulVec]

end DynamicForwardMulVec

/-! ### 2. Kronecker Noise Covariance, Spectral Whitening, and Dictionary Likelihood -/

/-- If `Γ` is Hermitian positive definite, then the stationary multi-frame covariance
`(1 : Matrix nT nT R) ⊗ₖ Γ` is positive definite. -/
theorem posDef_one_kronecker {nT nD R : Type*} [Finite nT] [DecidableEq nT] [Finite nD]
    [CommRing R] [PartialOrder R] [StarRing R] [IsOrderedCancelAddMonoid R]
    {Γ : Matrix nD nD R} (hΓ : Γ.PosDef) :
    ((1 : Matrix nT nT R) ⊗ₖ Γ).PosDef := by
  cases nonempty_fintype nT
  cases nonempty_fintype nD
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.kronecker Matrix.isHermitian_one hΓ.isHermitian) fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (((1 : Matrix nT nT R) ⊗ₖ Γ) *ᵥ x) =
      ∑ t : nT, star (fun i ↦ x (t, i)) ⬝ᵥ (Γ *ᵥ fun j ↦ x (t, j)) := by
    rw [← dynamicForwardMatrix_const, dynamicForwardMatrix_mulVec]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  rw [hsum]
  obtain ⟨⟨t₀, i₀⟩, hti₀⟩ := Function.ne_iff.mp hx
  have ht₀ : (fun i ↦ x (t₀, i)) ≠ 0 := fun h0 ↦ hti₀ (congr_fun h0 i₀)
  exact Finset.sum_pos' (fun t _ ↦ hΓ.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨t₀, Finset.mem_univ t₀, hΓ.dotProduct_mulVec_pos ht₀⟩

/-- Nonsingular inverse of the Kronecker product `(1 : Matrix nT nT R) ⊗ₖ Γ` equals
`(1 : Matrix nT nT R) ⊗ₖ Γ⁻¹`. -/
theorem inv_one_kronecker {nT nD R : Type*} [Fintype nT] [DecidableEq nT]
    [Fintype nD] [DecidableEq nD] [CommRing R] (Γ : Matrix nD nD R) :
    ((1 : Matrix nT nT R) ⊗ₖ Γ)⁻¹ = (1 : Matrix nT nT R) ⊗ₖ Γ⁻¹ := by
  rw [Matrix.inv_kronecker, inv_one]

section SpectralWhitening

variable {nD : Type*} [Fintype nD] [DecidableEq nD]

/-- The Hermitian positive-definite inverse square root `Γ^{-1/2}` of a complex positive-definite
covariance matrix `Γ : Matrix nD nD ℂ`, defined via `Matrix.IsHermitian.invSqrt`. -/
public noncomputable abbrev hermitianInvSqrt {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    Matrix nD nD ℂ :=
  hΓ.1.invSqrt

/-- Definitional expansion of `hermitianInvSqrt`. -/
theorem hermitianInvSqrt_def {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    hermitianInvSqrt hΓ = hΓ.1.invSqrt :=
  rfl

/-- Spectral eigenvector-unitary expansion of `hermitianInvSqrt`. -/
theorem hermitianInvSqrt_eq_eigenvectorUnitary {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    hermitianInvSqrt hΓ =
      (hΓ.isHermitian.eigenvectorUnitary : Matrix nD nD ℂ) *
        Matrix.diagonal (fun i ↦ ((Real.sqrt (hΓ.isHermitian.eigenvalues i))⁻¹ : ℂ)) *
        (hΓ.isHermitian.eigenvectorUnitary : Matrix nD nD ℂ)ᴴ := by
  rw [hermitianInvSqrt_def, hΓ.1.invSqrt_def, Matrix.star_eq_conjTranspose]
  rfl

/-- `hermitianInvSqrt hΓ` is Hermitian (`(hermitianInvSqrt hΓ)ᴴ = hermitianInvSqrt hΓ`). -/
theorem isHermitian_hermitianInvSqrt {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    (hermitianInvSqrt hΓ).IsHermitian :=
  hΓ.1.isHermitian_invSqrt

/-- `hermitianInvSqrt hΓ` is positive definite. -/
theorem posDef_hermitianInvSqrt {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    (hermitianInvSqrt hΓ).PosDef :=
  hΓ.invSqrt_posDef

/-- Whitening identity for `hermitianInvSqrt`:
`hermitianInvSqrt hΓ * Γ * hermitianInvSqrt hΓ = 1`. -/
theorem hermitianInvSqrt_mul_self_mul_hermitianInvSqrt {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    hermitianInvSqrt hΓ * Γ * hermitianInvSqrt hΓ = 1 :=
  hΓ.invSqrt_conj_self

/-- Squaring `hermitianInvSqrt hΓ` yields the precision matrix `Γ⁻¹`. -/
theorem hermitianInvSqrt_mul_hermitianInvSqrt {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    hermitianInvSqrt hΓ * hermitianInvSqrt hΓ = Γ⁻¹ :=
  hΓ.invSqrt_sq_eq_inv

/-- Precision Gram factorization `(hermitianInvSqrt hΓ)ᴴ * hermitianInvSqrt hΓ = Γ⁻¹`. -/
theorem conjTranspose_hermitianInvSqrt_mul_self {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    (hermitianInvSqrt hΓ)ᴴ * hermitianInvSqrt hΓ = Γ⁻¹ := by
  rw [(isHermitian_hermitianInvSqrt hΓ).eq, hermitianInvSqrt_mul_hermitianInvSqrt hΓ]

end SpectralWhitening

/-- Real whitening bridge: for a real symmetric positive-definite covariance matrix `ΓR`,
`(1 : Matrix nT nT ℝ) ⊗ₖ Matrix.posDefInvSqrt ΓR` is a whitening matrix (`Matrix.IsWhiteningMatrix`)
for `(1 : Matrix nT nT ℝ) ⊗ₖ ΓR`. -/
theorem isWhiteningMatrix_one_kronecker_posDefInvSqrt {nT nD : Type*}
    [Fintype nT] [DecidableEq nT] [Fintype nD] [DecidableEq nD]
    {ΓR : Matrix nD nD ℝ} (hΓR : ΓR.PosDef) :
    Matrix.IsWhiteningMatrix ((1 : Matrix nT nT ℝ) ⊗ₖ ΓR)
      ((1 : Matrix nT nT ℝ) ⊗ₖ Matrix.posDefInvSqrt ΓR) := by
  rw [Matrix.isWhiteningMatrix_iff, Matrix.transpose_kronecker, Matrix.transpose_one,
    hΓR.isSymm_posDefInvSqrt.eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul]
  have hinner : Matrix.posDefInvSqrt ΓR * ΓR * Matrix.posDefInvSqrt ΓR = 1 := by
    symm
    calc (1 : Matrix nD nD ℝ)
      _ = (Matrix.posDefInvSqrt ΓR * Matrix.covSqrt ΓR) *
            (Matrix.covSqrt ΓR * Matrix.posDefInvSqrt ΓR) := by
          rw [hΓR.posDefInvSqrt_mul_covSqrt, hΓR.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
      _ = Matrix.posDefInvSqrt ΓR * (Matrix.covSqrt ΓR * Matrix.covSqrt ΓR) *
            Matrix.posDefInvSqrt ΓR := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.posDefInvSqrt ΓR * ΓR * Matrix.posDefInvSqrt ΓR := by
          rw [hΓR.posSemidef.covSqrt_mul_self]
  rw [hinner, Matrix.one_kronecker_one]

/-- Multi-frame Kronecker whitening operator `(1 : Matrix nT nT ℂ) ⊗ₖ hermitianInvSqrt hΓ` for
stationary Gaussian measurement noise with spatial covariance `Γ`. -/
noncomputable def whitenOperator (nT : Type*) [DecidableEq nT] {nD : Type*}
    [Fintype nD] [DecidableEq nD] {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    Matrix (nT × nD) (nT × nD) ℂ :=
  (1 : Matrix nT nT ℂ) ⊗ₖ hermitianInvSqrt hΓ

section WhitenOperatorBasic

variable {nT nD : Type*} [DecidableEq nT] [Fintype nD] [DecidableEq nD]

/-- Definitional expansion of `whitenOperator`. -/
theorem whitenOperator_def {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    whitenOperator nT hΓ = (1 : Matrix nT nT ℂ) ⊗ₖ hermitianInvSqrt hΓ :=
  rfl

/-- `whitenOperator nT hΓ` is Hermitian. -/
theorem isHermitian_whitenOperator {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    (whitenOperator nT hΓ).IsHermitian :=
  Matrix.IsHermitian.kronecker Matrix.isHermitian_one (isHermitian_hermitianInvSqrt hΓ)

end WhitenOperatorBasic

section WhitenOperator

variable {nT nD nP : Type*} [Fintype nT] [DecidableEq nT] [Fintype nD] [DecidableEq nD]

/-- Precision factorization `(whitenOperator nT hΓ)ᴴ * whitenOperator nT hΓ = (1 ⊗ₖ Γ)⁻¹`. -/
theorem conjTranspose_whitenOperator_mul_self {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    (whitenOperator nT hΓ)ᴴ * whitenOperator nT hΓ = ((1 : Matrix nT nT ℂ) ⊗ₖ Γ)⁻¹ := by
  rw [whitenOperator_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, conjTranspose_hermitianInvSqrt_mul_self,
    inv_one_kronecker]

/-- Covariance sphering identity
`whitenOperator nT hΓ * (1 ⊗ₖ Γ) * (whitenOperator nT hΓ)ᴴ = 1`. -/
theorem whitenOperator_mul_kronecker_mul_conjTranspose {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    whitenOperator nT hΓ * ((1 : Matrix nT nT ℂ) ⊗ₖ Γ) * (whitenOperator nT hΓ)ᴴ = 1 := by
  rw [whitenOperator_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    (isHermitian_hermitianInvSqrt hΓ).eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, hermitianInvSqrt_mul_self_mul_hermitianInvSqrt,
    Matrix.one_kronecker_one]

/-- Determinant factorization relating the precision determinant `((1 ⊗ₖ Γ).det)⁻¹` to the
squared modulus `(whitenOperator nT hΓ).det * star (whitenOperator nT hΓ).det`. -/
theorem det_whitenOperator_mul_self {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) :
    (whitenOperator nT hΓ).det * star (whitenOperator nT hΓ).det =
      ((1 : Matrix nT nT ℂ) ⊗ₖ Γ).det⁻¹ := by
  rw [mul_comm, ← Matrix.det_conjTranspose, ← Matrix.det_mul,
    conjTranspose_whitenOperator_mul_self, inv_one_kronecker,
    Matrix.det_kronecker, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, one_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_pow]

/-- Exact Mahalanobis-to-Euclidean whitening identity: the `(1 ⊗ₖ Γ)⁻¹`-weighted quadratic data
misfit equals the squared Euclidean `ℓ₂` norm after left multiplication of both data `b` and
forward operator `dynamicForwardMatrix F` by `whitenOperator nT hΓ`. -/
theorem mahalanobis_kronecker_eq_whitenOperator_norm_sq [Fintype nP]
    {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) (F : nT → Matrix nD nP ℂ)
    (b : nT × nD → ℂ) (x : nT × nP → ℂ) :
    Complex.re (star (b - dynamicForwardMatrix F *ᵥ x) ⬝ᵥ
      (((1 : Matrix nT nT ℂ) ⊗ₖ Γ)⁻¹ *ᵥ (b - dynamicForwardMatrix F *ᵥ x))) =
      ‖WithLp.toLp 2 (whitenOperator nT hΓ *ᵥ b -
        (whitenOperator nT hΓ * dynamicForwardMatrix F) *ᵥ x)‖ ^ 2 := by
  set r : nT × nD → ℂ := b - dynamicForwardMatrix F *ᵥ x
  have hsub : whitenOperator nT hΓ *ᵥ b - (whitenOperator nT hΓ * dynamicForwardMatrix F) *ᵥ x =
      whitenOperator nT hΓ *ᵥ r := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  rw [hsub, ← conjTranspose_whitenOperator_mul_self hΓ, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  set u : nT × nD → ℂ := whitenOperator nT hΓ *ᵥ r
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Gaussian likelihood proportional factor before and after applying `whitenOperator nT hΓ`. -/
theorem likelihood_exp_mahalanobis_eq_whitenOperator [Fintype nP]
    {Γ : Matrix nD nD ℂ} (hΓ : Γ.PosDef) (F : nT → Matrix nD nP ℂ)
    (b : nT × nD → ℂ) (x : nT × nP → ℂ) :
    Real.exp (-(1 / 2) * Complex.re (star (b - dynamicForwardMatrix F *ᵥ x) ⬝ᵥ
      (((1 : Matrix nT nT ℂ) ⊗ₖ Γ)⁻¹ *ᵥ (b - dynamicForwardMatrix F *ᵥ x)))) =
      Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (whitenOperator nT hΓ *ᵥ b -
        (whitenOperator nT hΓ * dynamicForwardMatrix F) *ᵥ x)‖ ^ 2) := by
  rw [mahalanobis_kronecker_eq_whitenOperator_norm_sq]

/-- Real multivariate Gaussian likelihood whitening bridge: transforming the stacked observation `b`
and dynamic forward operator `dynamicForwardMatrix FR` by
`W = (1 : Matrix nT nT ℝ) ⊗ₖ Matrix.posDefInvSqrt ΓR` factors out the determinant normalization
`((1 : Matrix nT nT ℝ) ⊗ₖ ΓR).det ^ (-(1 : ℝ) / 2)` and reduces the covariance to `1`. -/
theorem multivariateGaussianPDFReal_one_kronecker_whitening [Fintype nP]
    {ΓR : Matrix nD nD ℝ} (hΓR : ΓR.PosDef) (FR : nT → Matrix nD nP ℝ)
    (b : nT × nD → ℝ) (x : nT × nP → ℝ) :
    let W := (1 : Matrix nT nT ℝ) ⊗ₖ Matrix.posDefInvSqrt ΓR
    TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (dynamicForwardMatrix FR *ᵥ x))
        ((1 : Matrix nT nT ℝ) ⊗ₖ ΓR) (WithLp.toLp 2 b) =
      ((1 : Matrix nT nT ℝ) ⊗ₖ ΓR).det ^ (-(1 : ℝ) / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 ((W * dynamicForwardMatrix FR) *ᵥ x))
          1 (WithLp.toLp 2 (W *ᵥ b)) := by
  intro W
  set S : Matrix (nT × nD) (nT × nD) ℝ := (1 : Matrix nT nT ℝ) ⊗ₖ ΓR
  set r : nT × nD → ℝ := b - dynamicForwardMatrix FR *ᵥ x
  have hS_pos : S.PosDef := posDef_one_kronecker hΓR
  have hW_whit : Matrix.IsWhiteningMatrix S W :=
    isWhiteningMatrix_one_kronecker_posDefInvSqrt hΓR
  have hWtW : Wᵀ * W = S⁻¹ :=
    (hS_pos.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mp hW_whit
  have hdiff_lhs : WithLp.toLp 2 b - WithLp.toLp 2 (dynamicForwardMatrix FR *ᵥ x) =
      WithLp.toLp 2 r :=
    rfl
  have hdiff_rhs : WithLp.toLp 2 (W *ᵥ b) - WithLp.toLp 2 ((W * dynamicForwardMatrix FR) *ᵥ x) =
      WithLp.toLp 2 (W *ᵥ r) := by
    change WithLp.toLp 2 (W *ᵥ b - (W * dynamicForwardMatrix FR) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hdiff_lhs, hdiff_rhs]
  have hinner_lhs :
      inner ℝ (WithLp.toLp 2 r) (S⁻¹.toEuclideanLin (WithLp.toLp 2 r)) =
        r ⬝ᵥ (S⁻¹ *ᵥ r) := by
    change inner ℝ (WithLp.toLp 2 r) (WithLp.toLp 2 (S⁻¹ *ᵥ r)) = _
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hinner_rhs :
      inner ℝ (WithLp.toLp 2 (W *ᵥ r))
          ((1 : Matrix (nT × nD) (nT × nD) ℝ)⁻¹.toEuclideanLin (WithLp.toLp 2 (W *ᵥ r))) =
        r ⬝ᵥ (S⁻¹ *ᵥ r) := by
    rw [inv_one]
    change inner ℝ (WithLp.toLp 2 (W *ᵥ r)) (WithLp.toLp 2 (1 *ᵥ (W *ᵥ r))) = _
    rw [Matrix.one_mulVec, EuclideanSpace.inner_toLp_toLp, star_trivial, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, hWtW]
  rw [hinner_lhs, hinner_rhs, Matrix.det_one, Real.one_rpow, mul_one]
  ring

end WhitenOperator

section DictionaryLikelihood

variable {nT nD nP P : Type*} [Fintype nT] [DecidableEq nT] [Fintype nD] [Fintype nP] [Fintype P]

/-- Dictionary substitution in the whitened squared `ℓ₂` data misfit: when `x = W *ᵥ z`,
`‖b - F x‖₂² = ‖b - (F W) z‖₂²`. -/
theorem dictionary_likelihood_norm_sq_eq (F : nT → Matrix nD nP ℂ)
    (W : Matrix (nT × nP) P ℂ) (b : nT × nD → ℂ) {x : nT × nP → ℂ} {z : P → ℂ}
    (hx : x = W *ᵥ z) :
    ‖WithLp.toLp 2 (b - dynamicForwardMatrix F *ᵥ x)‖ ^ 2 =
      ‖WithLp.toLp 2 (b - (dynamicForwardMatrix F * W) *ᵥ z)‖ ^ 2 := by
  rw [hx, Matrix.mulVec_mulVec]

/-- Dictionary substitution in the whitened Gaussian likelihood factor: when `x = W *ᵥ z`,
`exp(-(1/2) ‖b - F x‖₂²) = exp(-(1/2) ‖b - (F W) z‖₂²)`. -/
theorem dictionary_likelihood_exp_eq (F : nT → Matrix nD nP ℂ)
    (W : Matrix (nT × nP) P ℂ) (b : nT × nD → ℂ) {x : nT × nP → ℂ} {z : P → ℂ}
    (hx : x = W *ᵥ z) :
    Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - dynamicForwardMatrix F *ᵥ x)‖ ^ 2) =
      Real.exp (-(1 / 2) * ‖WithLp.toLp 2 (b - (dynamicForwardMatrix F * W) *ᵥ z)‖ ^ 2) := by
  rw [dictionary_likelihood_norm_sq_eq F W b hx]

end DictionaryLikelihood

/-! ### 3. Spatiotemporal Kronecker Dictionary and Matrix-Free Algorithms -/

section SpatiotemporalPriors

/-- Columnwise spatial dictionary representation `X(:, t) = S Ω(:, t)` for all `t : nT` is
equivalent to the matrix factorization `X = S * Ω`. -/
theorem spatial_prior_cols_iff_eq_mul {nP nS nT R : Type*} [Fintype nS]
    [NonUnitalNonAssocSemiring R] (X : Matrix nP nT R) (S : Matrix nP nS R) (Ω : Matrix nS nT R) :
    (∀ t : nT, (fun i ↦ X i t) = S *ᵥ (fun a ↦ Ω a t)) ↔ X = S * Ω := by
  simp only [funext_iff, ← Matrix.ext_iff, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact forall_comm

/-- Rowwise temporal dictionary representation `X(i, :)ᵀ = E Ξ(:, i)` for all `i : nP` is
equivalent to the matrix factorization `Xᵀ = E * Ξ`. -/
theorem temporal_prior_rows_iff_transpose_eq_mul {nP nT nE R : Type*} [Fintype nE]
    [NonUnitalNonAssocSemiring R] (X : Matrix nP nT R) (E : Matrix nT nE R) (Ξ : Matrix nE nP R) :
    (∀ i : nP, (fun t ↦ X i t) = E *ᵥ (fun b ↦ Ξ b i)) ↔ Xᵀ = E * Ξ :=
  spatial_prior_cols_iff_eq_mul Xᵀ E Ξ

/-- Over a commutative semiring, the temporal dictionary relation `Xᵀ = E * Ξ` is equivalent to
`X = Ξᵀ * Eᵀ`. -/
theorem transpose_eq_mul_iff_eq_transpose_mul_transpose {nP nT nE R : Type*} [Fintype nE]
    [NonUnitalCommSemiring R] (X : Matrix nP nT R) (E : Matrix nT nE R) (Ξ : Matrix nE nP R) :
    Xᵀ = E * Ξ ↔ X = Ξᵀ * Eᵀ := by
  rw [← Matrix.transpose_inj, Matrix.transpose_transpose, Matrix.transpose_mul]

/-- Reconciliation of the spatial prior `X = S * Ω` and temporal prior `Xᵀ = E * Ξ` (`X = Ξᵀ * Eᵀ`):
under the spatiotemporal ansatz `X = S * Z * Eᵀ`, the intermediate coefficient matrices
`Ω = Z * Eᵀ` and `Ξ = (S * Z)ᵀ` simultaneously satisfy all three factorizations. -/
theorem spatiotemporal_ansatz_reconcile {nP nS nT nE R : Type*} [Fintype nS] [Fintype nE]
    [NonUnitalCommSemiring R] {X : Matrix nP nT R} (S : Matrix nP nS R) (E : Matrix nT nE R)
    (Z : Matrix nS nE R) (hX : X = S * Z * Eᵀ) :
    X = S * (Z * Eᵀ) ∧ Xᵀ = E * (S * Z)ᵀ ∧ X = ((S * Z)ᵀ)ᵀ * Eᵀ := by
  refine ⟨by rw [hX, Matrix.mul_assoc], ?_, by rw [Matrix.transpose_transpose, hX]⟩
  rw [hX, Matrix.transpose_mul, Matrix.transpose_transpose]

end SpatiotemporalPriors

/-- The spatiotemporal Kronecker dictionary `W = E ⊗ₖ S` mapping vectorized spatial-temporal
coefficients `Z.vec : nE × nS → R` to vectorized dynamic states `X.vec : nT × nP → R`. -/
def spatiotemporalDict {nP nS nT nE R : Type*} [Mul R]
    (S : Matrix nP nS R) (E : Matrix nT nE R) : Matrix (nT × nP) (nE × nS) R :=
  E ⊗ₖ S

section SpatiotemporalDict

variable {nP nS nT nE R : Type*}

/-- Definitional expansion of `spatiotemporalDict S E` as `E ⊗ₖ S`. -/
theorem spatiotemporalDict_def [Mul R] (S : Matrix nP nS R) (E : Matrix nT nE R) :
    spatiotemporalDict S E = E ⊗ₖ S := rfl

/-- Entrywise formula for `spatiotemporalDict S E`. -/
@[simp, grind =]
theorem spatiotemporalDict_apply [Mul R] (S : Matrix nP nS R) (E : Matrix nT nE R)
    (ti : nT × nP) (ba : nE × nS) :
    spatiotemporalDict S E ti ba = E ti.1 ba.1 * S ti.2 ba.2 := rfl

/-- Transpose of `spatiotemporalDict S E` equals `spatiotemporalDict Sᵀ Eᵀ`. -/
@[simp, grind =]
theorem transpose_spatiotemporalDict [Mul R] (S : Matrix nP nS R) (E : Matrix nT nE R) :
    (spatiotemporalDict S E)ᵀ = spatiotemporalDict Sᵀ Eᵀ := Matrix.transpose_kronecker E S

/-- Conjugate transpose of `spatiotemporalDict S E` equals `spatiotemporalDict Sᴴ Eᴴ`. -/
@[simp, grind =]
theorem conjTranspose_spatiotemporalDict [CommMagma R] [StarMul R]
    (S : Matrix nP nS R) (E : Matrix nT nE R) :
    (spatiotemporalDict S E)ᴴ = spatiotemporalDict Sᴴ Eᴴ := Matrix.conjTranspose_kronecker E S

/-- Vectorizing `S * Z * Eᵀ` yields matrix-vector multiplication by `spatiotemporalDict S E`. -/
theorem vec_mul_mul_transpose_eq_spatiotemporalDict_mulVec [NonUnitalCommSemiring R]
    [Fintype nS] [Fintype nE] (S : Matrix nP nS R) (E : Matrix nT nE R) (Z : Matrix nS nE R) :
    (S * Z * Eᵀ).vec = spatiotemporalDict S E *ᵥ Z.vec :=
  (Matrix.kronecker_mulVec_vec S Z E).symm

/-- Matrix-form equivalence `X = S * Z * Eᵀ ↔ X.vec = spatiotemporalDict S E *ᵥ Z.vec`. -/
theorem eq_mul_mul_transpose_iff_vec_eq_spatiotemporalDict_mulVec [NonUnitalCommSemiring R]
    [Fintype nS] [Fintype nE] (X : Matrix nP nT R) (S : Matrix nP nS R) (E : Matrix nT nE R)
    (Z : Matrix nS nE R) :
    X = S * Z * Eᵀ ↔ X.vec = spatiotemporalDict S E *ᵥ Z.vec := by
  rw [← Matrix.vec_inj, vec_mul_mul_transpose_eq_spatiotemporalDict_mulVec]

/-- Matrix-free forward action of `spatiotemporalDict S E` via unstacking, dense multiplication
`S * Z * Eᵀ`, and column stacking. -/
theorem spatiotemporalDict_mulVec [CommSemiring R] [Fintype nS] [Fintype nE]
    (S : Matrix nP nS R) (E : Matrix nT nE R) (z : nE × nS → R) :
    spatiotemporalDict S E *ᵥ z = (S * (Matrix.vecLinearEquiv R nS nE).symm z * Eᵀ).vec := by
  have hz : ((Matrix.vecLinearEquiv R nS nE).symm z).vec = z := by
    rw [← Matrix.coe_vecLinearEquiv, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [← hz]
  exact (vec_mul_mul_transpose_eq_spatiotemporalDict_mulVec S E _).symm

/-- Matrix-free transpose action `(spatiotemporalDict S E)ᵀ *ᵥ y = (Sᵀ * Y * E).vec`. -/
theorem transpose_spatiotemporalDict_mulVec [CommSemiring R] [Fintype nP] [Fintype nT]
    (S : Matrix nP nS R) (E : Matrix nT nE R) (y : nT × nP → R) :
    (spatiotemporalDict S E)ᵀ *ᵥ y = (Sᵀ * (Matrix.vecLinearEquiv R nP nT).symm y * E).vec := by
  rw [transpose_spatiotemporalDict, spatiotemporalDict_mulVec, Matrix.transpose_transpose]

/-- Matrix-free conjugate-transpose action
`(spatiotemporalDict S E)ᴴ *ᵥ y = (Sᴴ * Y * (Eᴴ)ᵀ).vec`. -/
theorem conjTranspose_spatiotemporalDict_mulVec [CommSemiring R] [StarRing R]
    [Fintype nP] [Fintype nT] (S : Matrix nP nS R) (E : Matrix nT nE R) (y : nT × nP → R) :
    (spatiotemporalDict S E)ᴴ *ᵥ y = (Sᴴ * (Matrix.vecLinearEquiv R nP nT).symm y * (Eᴴ)ᵀ).vec := by
  rw [conjTranspose_spatiotemporalDict, spatiotemporalDict_mulVec]

end SpatiotemporalDict

section MatrixFreeAlgorithms

/-- The variance-weighted forward operator `A_θ = F * (E ⊗ₖ S) * diag(√θ)` appearing in the
normal equations of stage one of the Iterative Alternating Sequential (IAS) algorithm. -/
noncomputable def iasWeightedForwardMatrix {nT nD nP nS nE : Type*}
    [Fintype nT] [DecidableEq nT] [Fintype nP] [Fintype nE] [DecidableEq nE]
    [Fintype nS] [DecidableEq nS]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ) :
    Matrix (nT × nD) (nE × nS) ℂ :=
  dynamicForwardMatrix F * spatiotemporalDict S E * Matrix.diagonal fun i ↦ (Real.sqrt (θ i) : ℂ)

/-- Definitional expansion of `iasWeightedForwardMatrix`. -/
theorem iasWeightedForwardMatrix_def {nT nD nP nS nE : Type*}
    [Fintype nT] [DecidableEq nT] [Fintype nP] [Fintype nE] [DecidableEq nE]
    [Fintype nS] [DecidableEq nS]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ) :
    iasWeightedForwardMatrix F S E θ =
      dynamicForwardMatrix F * spatiotemporalDict S E *
        Matrix.diagonal fun i ↦ (Real.sqrt (θ i) : ℂ) :=
  rfl

/-- Matrix-free forward operator evaluation `y ↦ A_θ y`: (1) componentwise multiplication by `√θ`,
(2) reshape into `Matrix nS nE ℂ`, (3) apply `S` to each column, (4) apply `E` to each row,
(5) vectorize via `Matrix.vec`, and (6) apply `F t` to each time block. -/
noncomputable def algForwardOp {nT nD nP nS nE : Type*}
    [Fintype nP] [Fintype nS] [Fintype nE]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ)
    (y : nE × nS → ℂ) : nT × nD → ℂ :=
  let y₁ : nE × nS → ℂ := fun i ↦ (Real.sqrt (θ i) : ℂ) * y i
  let Y₀ : Matrix nS nE ℂ := (Matrix.vecLinearEquiv ℂ nS nE).symm y₁
  let Y₁ : Matrix nP nE ℂ := Matrix.of fun p b ↦ (S *ᵥ fun a ↦ Y₀ a b) p
  let Y₂ : Matrix nP nT ℂ := Matrix.of fun p t ↦ (E *ᵥ fun b ↦ Y₁ p b) t
  let y₂ : nT × nP → ℂ := Y₂.vec
  fun ti ↦ (F ti.1 *ᵥ fun p ↦ y₂ (ti.1, p)) ti.2

/-- Definitional expansion of `algForwardOp`. -/
theorem algForwardOp_def {nT nD nP nS nE : Type*}
    [Fintype nP] [Fintype nS] [Fintype nE]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ)
    (y : nE × nS → ℂ) :
    algForwardOp F S E θ y =
      let y₁ : nE × nS → ℂ := fun i ↦ (Real.sqrt (θ i) : ℂ) * y i
      let Y₀ : Matrix nS nE ℂ := (Matrix.vecLinearEquiv ℂ nS nE).symm y₁
      let Y₁ : Matrix nP nE ℂ := Matrix.of fun p b ↦ (S *ᵥ fun a ↦ Y₀ a b) p
      let Y₂ : Matrix nP nT ℂ := Matrix.of fun p t ↦ (E *ᵥ fun b ↦ Y₁ p b) t
      let y₂ : nT × nP → ℂ := Y₂.vec
      fun ti ↦ (F ti.1 *ᵥ fun p ↦ y₂ (ti.1, p)) ti.2 :=
  rfl

/-- Matrix-free adjoint operator evaluation `v ↦ A_θᴴ v`: (1) apply `(F t)ᴴ` to each time block,
(2) reshape into `Matrix nP nT ℂ`, (3) apply `Sᴴ` to each column, (4) apply `Eᴴ` to each row,
(5) vectorize via `Matrix.vec`, and (6) multiply componentwise by `√θ`. -/
noncomputable def algAdjointOp {nT nD nP nS nE : Type*}
    [Fintype nT] [Fintype nD] [Fintype nP]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ)
    (v : nT × nD → ℂ) : nE × nS → ℂ :=
  let v₁ : nT × nP → ℂ := fun tp ↦ ((F tp.1)ᴴ *ᵥ fun d ↦ v (tp.1, d)) tp.2
  let Y₀ : Matrix nP nT ℂ := (Matrix.vecLinearEquiv ℂ nP nT).symm v₁
  let Y₁ : Matrix nS nT ℂ := Matrix.of fun a t ↦ (Sᴴ *ᵥ fun p ↦ Y₀ p t) a
  let Y₂ : Matrix nS nE ℂ := Matrix.of fun a b ↦ (Eᴴ *ᵥ fun t ↦ Y₁ a t) b
  let v₂ : nE × nS → ℂ := Y₂.vec
  fun i ↦ v₂ i * (Real.sqrt (θ i) : ℂ)

/-- Definitional expansion of `algAdjointOp`. -/
theorem algAdjointOp_def {nT nD nP nS nE : Type*}
    [Fintype nT] [Fintype nD] [Fintype nP]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ)
    (v : nT × nD → ℂ) :
    algAdjointOp F S E θ v =
      let v₁ : nT × nP → ℂ := fun tp ↦ ((F tp.1)ᴴ *ᵥ fun d ↦ v (tp.1, d)) tp.2
      let Y₀ : Matrix nP nT ℂ := (Matrix.vecLinearEquiv ℂ nP nT).symm v₁
      let Y₁ : Matrix nS nT ℂ := Matrix.of fun a t ↦ (Sᴴ *ᵥ fun p ↦ Y₀ p t) a
      let Y₂ : Matrix nS nE ℂ := Matrix.of fun a b ↦ (Eᴴ *ᵥ fun t ↦ Y₁ a t) b
      let v₂ : nE × nS → ℂ := Y₂.vec
      fun i ↦ v₂ i * (Real.sqrt (θ i) : ℂ) :=
  rfl

private lemma col_mulVec_of_eq_mul {m n k R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (A : Matrix m n R) (B : Matrix n k R) :
    (Matrix.of fun i j ↦ (A *ᵥ fun l ↦ B l j) i) = A * B := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma row_mulVec_of_eq_mul_transpose {m n k R : Type*} [Fintype n] [NonUnitalCommSemiring R]
    (A : Matrix k n R) (B : Matrix m n R) :
    (Matrix.of fun i j ↦ (A *ᵥ fun l ↦ B i l) j) = B * Aᵀ := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Correctness of the matrix-free forward algorithm: `algForwardOp F S E θ y` equals
`iasWeightedForwardMatrix F S E θ *ᵥ y`. -/
theorem algForwardOp_eq_mulVec {nT nD nP nS nE : Type*}
    [Fintype nT] [DecidableEq nT] [Fintype nP] [Fintype nE] [DecidableEq nE]
    [Fintype nS] [DecidableEq nS]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ)
    (y : nE × nS → ℂ) :
    algForwardOp F S E θ y = iasWeightedForwardMatrix F S E θ *ᵥ y := by
  rw [algForwardOp_def, iasWeightedForwardMatrix_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  dsimp only
  have hdiag : (fun i ↦ (Real.sqrt (θ i) : ℂ) * y i) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (θ i) : ℂ)) *ᵥ y := by
    ext i
    rw [Matrix.mulVec_diagonal]
  rw [col_mulVec_of_eq_mul, row_mulVec_of_eq_mul_transpose, ← spatiotemporalDict_mulVec, hdiag,
    ← dynamicForwardMatrix_mulVec]

/-- Correctness of the matrix-free adjoint algorithm: `algAdjointOp F S E θ v` equals
`(iasWeightedForwardMatrix F S E θ)ᴴ *ᵥ v`. -/
theorem algAdjointOp_eq_conjTranspose_mulVec {nT nD nP nS nE : Type*}
    [Fintype nT] [DecidableEq nT] [Fintype nD] [Fintype nP] [Fintype nE] [DecidableEq nE]
    [Fintype nS] [DecidableEq nS]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ)
    (v : nT × nD → ℂ) :
    algAdjointOp F S E θ v = (iasWeightedForwardMatrix F S E θ)ᴴ *ᵥ v := by
  rw [algAdjointOp_def, iasWeightedForwardMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  dsimp only
  have hv₁ : (fun tp : nT × nP ↦ ((F tp.1)ᴴ *ᵥ fun d ↦ v (tp.1, d)) tp.2) =
      (dynamicForwardMatrix F)ᴴ *ᵥ v := by
    rw [conjTranspose_dynamicForwardMatrix, dynamicForwardMatrix_mulVec]
  rw [hv₁, col_mulVec_of_eq_mul, row_mulVec_of_eq_mul_transpose,
    ← conjTranspose_spatiotemporalDict_mulVec]
  ext i
  rw [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
  simp [mul_comm]

/-- Exact Hilbert-space adjointness of `algForwardOp` and `algAdjointOp` with respect to the
complex Euclidean inner product on `EuclideanSpace ℂ`:
`⟪algForwardOp F S E θ y, v⟫_ℂ = ⟪y, algAdjointOp F S E θ v⟫_ℂ`. -/
theorem inner_algForwardOp_eq_algAdjointOp {nT nD nP nS nE : Type*}
    [Fintype nT] [Fintype nD] [Fintype nP] [Fintype nS] [Fintype nE]
    (F : nT → Matrix nD nP ℂ) (S : Matrix nP nS ℂ) (E : Matrix nT nE ℂ) (θ : nE × nS → ℝ)
    (y : nE × nS → ℂ) (v : nT × nD → ℂ) :
    ⟪WithLp.toLp 2 (algForwardOp F S E θ y), WithLp.toLp 2 v⟫_ℂ =
      ⟪WithLp.toLp 2 y, WithLp.toLp 2 (algAdjointOp F S E θ v)⟫_ℂ := by
  classical
  rw [algForwardOp_eq_mulVec, algAdjointOp_eq_conjTranspose_mulVec,
    EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, Matrix.star_mulVec,
    dotProduct_comm v, ← Matrix.dotProduct_mulVec, dotProduct_comm]

end MatrixFreeAlgorithms

/-! ### 4. Temporal Finite-Difference and Cumulative-Sum Dictionary -/

/-- The first-order lower-bidiagonal temporal finite-difference matrix
`L : Matrix (Fin n) (Fin n) R`, with `1` on the main diagonal, `-1` on the first subdiagonal
(`s.1 + 1 = t.1`), and `0` elsewhere. -/
def temporalDiffMatrix (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun t s ↦ if t.1 = s.1 then 1 else if s.1 + 1 = t.1 then -1 else 0

/-- Definitional expansion of `temporalDiffMatrix`. -/
theorem temporalDiffMatrix_def (R : Type*) [Ring R] (n : ℕ) :
    temporalDiffMatrix R n =
      Matrix.of fun t s ↦ if t.1 = s.1 then 1 else if s.1 + 1 = t.1 then -1 else 0 := rfl

/-- Entrywise evaluation of `temporalDiffMatrix R n`. -/
@[simp, grind =]
theorem temporalDiffMatrix_apply (R : Type*) [Ring R] (n : ℕ) (t s : Fin n) :
    temporalDiffMatrix R n t s = if t.1 = s.1 then 1 else if s.1 + 1 = t.1 then -1 else 0 := rfl

/-- The lower-triangular cumulative-sum temporal dictionary matrix `E : Matrix (Fin n) (Fin n) R`,
with `1` for `s ≤ t` and `0` otherwise. -/
def temporalCumsumMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun t s ↦ if s ≤ t then 1 else 0

/-- Definitional expansion of `temporalCumsumMatrix`. -/
theorem temporalCumsumMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    temporalCumsumMatrix R n = Matrix.of fun t s ↦ if s ≤ t then 1 else 0 := rfl

/-- Entrywise evaluation of `temporalCumsumMatrix R n`. -/
@[simp, grind =]
theorem temporalCumsumMatrix_apply (R : Type*) [Semiring R] (n : ℕ) (t s : Fin n) :
    temporalCumsumMatrix R n t s = if s ≤ t then 1 else 0 := rfl

section TemporalDiffAndCumsum

/-- At initial time index `0`, `(temporalDiffMatrix R (n + 1) *ᵥ x) 0 = x 0` (reflecting the
implicit zero-past boundary condition `x_t = 0` for `t < 0`). -/
@[simp, grind =]
theorem temporalDiffMatrix_mulVec_zero {R : Type*} [Ring R] {n : ℕ} (x : Fin (n + 1) → R) :
    (temporalDiffMatrix R (n + 1) *ᵥ x) 0 = x 0 := by
  simp only [Matrix.mulVec, dotProduct, temporalDiffMatrix_apply, Fin.val_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro s _ hs0
    have hval : 0 ≠ s.1 := fun h ↦ hs0 (Fin.ext h.symm)
    simp [hval]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- At successor time index `t.succ`, `(temporalDiffMatrix R (n + 1) *ᵥ x) t.succ` computes the
backward increment `x t.succ - x t.castSucc`. -/
@[simp, grind =]
theorem temporalDiffMatrix_mulVec_succ {R : Type*} [Ring R] {n : ℕ}
    (x : Fin (n + 1) → R) (t : Fin n) :
    (temporalDiffMatrix R (n + 1) *ᵥ x) t.succ = x t.succ - x t.castSucc := by
  have hterm : ∀ s : Fin (n + 1), temporalDiffMatrix R (n + 1) t.succ s * x s =
      (if s = t.succ then x s else 0) + (if s = t.castSucc then -x s else 0) := fun s ↦ by
    rw [temporalDiffMatrix_apply]
    by_cases h1 : s = t.succ
    · subst h1; simp [Fin.ne_of_gt Fin.castSucc_lt_succ]
    · have hv1 : (t.succ).1 ≠ s.1 := fun h ↦ h1 (Fin.ext h.symm)
      by_cases h2 : s = t.castSucc
      · subst h2; rw [ite_eq_right hv1]; simp [Fin.ne_of_lt Fin.castSucc_lt_succ]
      · have hv2 : s.1 + 1 ≠ (t.succ).1 := fun h ↦
          h2 (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using h))
        rw [ite_eq_right hv1, ite_eq_right hv2, ite_eq_right h1, ite_eq_right h2, zero_mul,
          add_zero]
  simp only [Matrix.mulVec, dotProduct, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sub_eq_add_neg]

/-- Matrix-free action of `temporalCumsumMatrix R n`: at time `t`, it computes the cumulative sum
`∑ s ∈ Finset.univ.filter (· ≤ t), ξ s`. -/
theorem temporalCumsumMatrix_mulVec {R : Type*} [Semiring R] {n : ℕ}
    (ξ : Fin n → R) (t : Fin n) :
    (temporalCumsumMatrix R n *ᵥ ξ) t = ∑ s ∈ Finset.univ.filter (· ≤ t), ξ s := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]

/-- `temporalCumsumMatrix R n` is a right inverse of `temporalDiffMatrix R n`. -/
@[simp, grind =]
theorem temporalDiffMatrix_mul_temporalCumsumMatrix (R : Type*) [Ring R] (n : ℕ) :
    temporalDiffMatrix R n * temporalCumsumMatrix R n = 1 := by
  cases n with
  | zero => exact Matrix.ext fun i ↦ i.elim0
  | succ m =>
    ext t u
    have hm := congr_fun (Matrix.mulVec_mulVec (Pi.single u (1 : R))
      (temporalDiffMatrix R (m + 1)) (temporalCumsumMatrix R (m + 1))) t
    rw [Matrix.mulVec_single_one (temporalDiffMatrix R (m + 1) * temporalCumsumMatrix R (m + 1)),
      Matrix.col_apply] at hm
    rw [hm.symm]
    refine Fin.cases ?_ (fun k ↦ ?_) t
    · rw [temporalDiffMatrix_mulVec_zero, Matrix.mulVec_single_one, Matrix.col_apply,
        temporalCumsumMatrix_apply, Matrix.one_apply]
      have h0 : u ≤ (0 : Fin (m + 1)) ↔ (0 : Fin (m + 1)) = u := by rw [Fin.le_zero_iff, eq_comm]
      simp [h0]
    · rw [temporalDiffMatrix_mulVec_succ, Matrix.mulVec_single_one, Matrix.col_apply,
        Matrix.col_apply, temporalCumsumMatrix_apply, temporalCumsumMatrix_apply, Matrix.one_apply]
      by_cases hku : k.succ = u
      · subst hku
        simp [not_le.mpr Fin.castSucc_lt_succ]
      · have hiff : u ≤ k.succ ↔ u ≤ k.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact ⟨fun hle ↦ Nat.le_of_lt_succ
            (lt_of_le_of_ne hle fun hv ↦ hku (Fin.ext hv.symm)), Nat.le_succ_of_le⟩
        simp [hku, hiff]

private lemma cumsum_mulVec_diff_mulVec {R : Type*} [Ring R] {m : ℕ}
    (x : Fin (m + 1) → R) :
    temporalCumsumMatrix R (m + 1) *ᵥ (temporalDiffMatrix R (m + 1) *ᵥ x) = x := by
  suffices ∀ (k : ℕ) (hk : k < m + 1),
      (temporalCumsumMatrix R (m + 1) *ᵥ (temporalDiffMatrix R (m + 1) *ᵥ x)) ⟨k, hk⟩ =
        x ⟨k, hk⟩ from funext fun ⟨k, hk⟩ ↦ this k hk
  intro k
  induction k with
  | zero =>
    intro hk
    change (temporalCumsumMatrix R (m + 1) *ᵥ (temporalDiffMatrix R (m + 1) *ᵥ x)) 0 = x 0
    have hflt : Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} := by ext s; simp
    rw [temporalCumsumMatrix_mulVec, hflt, Finset.sum_singleton, temporalDiffMatrix_mulVec_zero]
  | succ k ih =>
    intro hk
    let t : Fin m := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have htsucc : t.succ = ⟨k + 1, hk⟩ := rfl
    have htcast : t.castSucc = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := rfl
    have hflt : Finset.univ.filter (· ≤ t.succ) =
        insert t.succ (Finset.univ.filter (· ≤ t.castSucc)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnotmem : t.succ ∉ Finset.univ.filter (· ≤ t.castSucc) := by
      simp [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    rw [← htsucc, temporalCumsumMatrix_mulVec, hflt, Finset.sum_insert hnotmem,
      ← temporalCumsumMatrix_mulVec, htcast, ih (Nat.lt_trans (Nat.lt_succ_self k) hk),
      ← htcast, temporalDiffMatrix_mulVec_succ, sub_add_cancel]

/-- `temporalCumsumMatrix R n` is a left inverse of `temporalDiffMatrix R n`. -/
@[simp, grind =]
theorem temporalCumsumMatrix_mul_temporalDiffMatrix (R : Type*) [Ring R] (n : ℕ) :
    temporalCumsumMatrix R n * temporalDiffMatrix R n = 1 := by
  cases n with
  | zero => exact Matrix.ext fun i ↦ i.elim0
  | succ m =>
    ext t u
    have hm := congr_fun (Matrix.mulVec_mulVec (Pi.single u (1 : R))
      (temporalCumsumMatrix R (m + 1)) (temporalDiffMatrix R (m + 1))) t
    rw [Matrix.mulVec_single_one (temporalCumsumMatrix R (m + 1) * temporalDiffMatrix R (m + 1)),
      Matrix.col_apply] at hm
    rw [hm.symm, cumsum_mulVec_diff_mulVec, Matrix.one_apply]
    simp [Pi.single_apply]

/-- `temporalDiffMatrix R n` is an invertible unit in `Matrix (Fin n) (Fin n) R`. -/
theorem isUnit_temporalDiffMatrix (R : Type*) [Ring R] (n : ℕ) :
    IsUnit (temporalDiffMatrix R n) :=
  ⟨⟨temporalDiffMatrix R n, temporalCumsumMatrix R n,
    temporalDiffMatrix_mul_temporalCumsumMatrix R n,
    temporalCumsumMatrix_mul_temporalDiffMatrix R n⟩, rfl⟩

/-- Over a commutative ring `R`, the nonsingular inverse of `temporalDiffMatrix R n` is
`temporalCumsumMatrix R n`. -/
@[simp, grind =]
theorem inv_temporalDiffMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (temporalDiffMatrix R n)⁻¹ = temporalCumsumMatrix R n :=
  Matrix.inv_eq_right_inv (temporalDiffMatrix_mul_temporalCumsumMatrix R n)

/-- Equivalence between the temporal increment relation `L x = ξ` and the cumulative-sum
dictionary representation `x = E ξ`. -/
theorem temporalDiffMatrix_mulVec_eq_iff {R : Type*} [Ring R] {n : ℕ}
    {x ξ : Fin n → R} :
    temporalDiffMatrix R n *ᵥ x = ξ ↔ x = temporalCumsumMatrix R n *ᵥ ξ :=
  ⟨fun h ↦ by
    rw [← h, Matrix.mulVec_mulVec, temporalCumsumMatrix_mul_temporalDiffMatrix, Matrix.one_mulVec],
   fun h ↦ by
    rw [h, Matrix.mulVec_mulVec, temporalDiffMatrix_mul_temporalCumsumMatrix, Matrix.one_mulVec]⟩

/-- Zero-past initial-frame identity: under `X = S * Z * (temporalCumsumMatrix R (n + 1))ᵀ`, the
initial frame `X(:, 0)` coincides with the initial transformed increment `(S * Z)(:, 0)`. -/
theorem initial_frame_eq_of_temporalCumsumMatrix {nP nS R : Type*} [Semiring R] [Fintype nS]
    {n : ℕ} {X : Matrix nP (Fin (n + 1)) R} (S : Matrix nP nS R)
    (Z : Matrix nS (Fin (n + 1)) R) (hX : X = S * Z * (temporalCumsumMatrix R (n + 1))ᵀ)
    (i : nP) :
    X i 0 = (S * Z) i 0 := by
  rw [hX, Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp
  · intro s _ hs0
    simp [hs0]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- Vectorized form of the initial-frame identity: at time `0`, `((1 ⊗ₖ S) *ᵥ Z.vec) (0, i)`
equals `X i 0` whenever `X = S * Z * (temporalCumsumMatrix R (n + 1))ᵀ`. -/
theorem one_kronecker_mulVec_vec_zero_eq_initial_frame {nP nS R : Type*} [Semiring R] [Fintype nS]
    {n : ℕ} {X : Matrix nP (Fin (n + 1)) R} (S : Matrix nP nS R)
    (Z : Matrix nS (Fin (n + 1)) R) (hX : X = S * Z * (temporalCumsumMatrix R (n + 1))ᵀ)
    (i : nP) :
    (((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ⊗ₖ S) *ᵥ Z.vec) (0, i) = X i 0 := by
  rw [← Matrix.vec_mul_eq_mulVec, Matrix.vec, initial_frame_eq_of_temporalCumsumMatrix S Z hX i]

/-- Framewise spatial dictionary transform on column-stacked variance or coefficient matrices:
`((1 : Matrix nT nT R) ⊗ₖ S) *ᵥ Θ.vec = (S * Θ).vec` (corresponding to `(S ⊗ I) θ` in Section 6.1
under column-stacking vectorization). -/
theorem one_kronecker_mulVec_vec {nP nS nT R : Type*} [CommSemiring R]
    [Fintype nS] [Fintype nT] [DecidableEq nT]
    (S : Matrix nP nS R) (Θ : Matrix nS nT R) :
    ((1 : Matrix nT nT R) ⊗ₖ S) *ᵥ Θ.vec = (S * Θ).vec :=
  (Matrix.vec_mul_eq_mulVec S Θ).symm

/-- Concrete non-vacuity check on `Fin 2`: a positive-definite complex noise covariance `Γ`,
distinct non-identity cumulative-sum dictionary `E = temporalCumsumMatrix ℂ 2`, and non-zero
spatiotemporal state `X = S * Z * Eᵀ` satisfying the whitening, initial-frame, and matrix-free
operator identities. -/
theorem exists_nontrivial_spatiotemporal_dictionary_witness :
    ∃ (Γ : Matrix (Fin 2) (Fin 2) ℂ) (hΓ : Γ.PosDef)
      (S Z : Matrix (Fin 2) (Fin 2) ℂ),
      temporalCumsumMatrix ℂ 2 ≠ 1 ∧
      whitenOperator (Fin 2) hΓ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Γ) *
        (whitenOperator (Fin 2) hΓ)ᴴ = 1 ∧
      (S * Z * (temporalCumsumMatrix ℂ 2)ᵀ) 0 0 = (S * Z) 0 0 ∧
      (S * Z * (temporalCumsumMatrix ℂ 2)ᵀ) 0 1 ≠ (S * Z) 0 1 := by
  let Γ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 4]
  have hΓ : Γ.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  refine ⟨Γ, hΓ, 1, 1, ?_, whitenOperator_mul_kronecker_mul_conjTranspose hΓ,
    initial_frame_eq_of_temporalCumsumMatrix 1 1 rfl 0, ?_⟩
  · intro h1
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h1
    simp at h10
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

end TemporalDiffAndCumsum

end Papers.arxiv_2602_18593
