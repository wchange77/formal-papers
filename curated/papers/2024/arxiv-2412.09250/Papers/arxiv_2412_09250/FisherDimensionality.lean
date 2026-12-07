module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessalam Ed-dib, Zhanibek Datbayev, Amine
   Mohamed Aboussalah, "GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning",
   arXiv:2412.09250 (v1), https://arxiv.org/abs/2412.09250v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao

/-!
# Autoregressive Log-Likelihood, Fisher Local Dimensionality, and Cramér–Rao Bounds

This module formalizes Section 3.2 (the autoregressive language-modeling log-likelihood objective,
Figure 1's quadratic loss landscape and free-parameter geometry, Definition 3.1 on local
dimensionality, and Theorem 3.1 on the thresholded intrinsic dimension lower bound) and Appendix
B.2.1 (the Cramér–Rao small-eigenvalue inverse-variance lower bound) of *GeLoRA: Geometric Adaptive
Ranks For Efficient LoRA Fine-tuning* by Abdessalam Ed-dib, Zhanibek Datbayev, and Amine Mohamed
Aboussalah (`arXiv:2412.09250v1`).

Given a symmetric positive semidefinite Fisher Information Matrix $\mathcal{I}(\phi)$ at a
parameter point $\phi$, the **local dimensionality** $d(\phi)$ is the rank of $\mathcal{I}(\phi)$,
which equals the number of its nonzero eigenvalues. Along any unit eigenvector $v_k$ of
$\mathcal{I}(\phi)$ with positive eigenvalue $0 < \lambda_k \le \epsilon$, the multivariate
Cramér–Rao bound forces every locally unbiased square-integrable scalar estimator to have variance
at least $1 / \lambda_k \ge 1 / \epsilon$. Discarding effectively uninformative directions at or
below threshold $\epsilon > 0$ defines the thresholded intrinsic dimension
$\widehat{\mathrm{idim}}_\epsilon(\phi)$, which satisfies
$\widehat{\mathrm{idim}}_\epsilon(\phi) \le d(\phi)$.

## Main declarations

* `Papers.arxiv_2412_09250.autoregressiveLogLikelihood`: dataset sum of token-level conditional
  log-probabilities, with chain-rule product factorization and `(0, 1]` nonpositivity.
* `Papers.arxiv_2412_09250.localDimensionality`: matrix rank `I.rank` of an information matrix,
  with ambient dimension bound and nonzero-eigenvalue count characterization.
* `Papers.arxiv_2412_09250.thresholdIntrinsicDim`,
  `Papers.arxiv_2412_09250.thresholdIntrinsicDimGe`: counts of eigenvalues strictly above `ε`
  and at least `ε`.
* `Papers.arxiv_2412_09250.intrinsicDim_le_localDimensionality`,
  `Papers.arxiv_2412_09250.fisherMatrix_intrinsicDim_le_localDimensionality`: upper bound of
  thresholded intrinsic dimension by local dimensionality, general and specialized to
  `InformationTheory.fisherMatrix S`.
* `Papers.arxiv_2412_09250.fisherMatrix_cramerRao_eigenvalue_variance_bound`: genuine Cramér–Rao
  eigenvalue inverse-variance bound `1 / ε ≤ 1 / λ_k` and `1 / ε ≤ Var_μ(T)` along unit
  eigenvectors of `InformationTheory.fisherMatrix S`.
* `Papers.arxiv_2412_09250.quadLandscapeLoss`,
  `Papers.arxiv_2412_09250.twoByTwoExampleFisher`,
  `Papers.arxiv_2412_09250.exists_cramerRao_sharp_twoByTwoExample`: quadratic loss landscape
  with a free coordinate axis and $2 \times 2$ spectral benchmarks realizing sharp Cramér–Rao
  equality.

## Source correspondence

* Formalized version: `arXiv:2412.09250v1` (`template.tex`).
* Autoregressive language-modeling objective (`Project/Approach/theoretical_formulation.tex`,
  lines 3–6): `autoregressiveLogLikelihood`, `autoregressiveLogLikelihood_eq_sum_log_prod`,
  `autoregressiveLogLikelihood_nonpos`, `autoregressiveLogLikelihood_eq_zero_iff`.
* Figure 1 (`\label{fig: local_dimensionality}`,
  `Project/Approach/theoretical_formulation.tex`, lines 21–117): `quadLandscapeLoss`,
  `quadLandscapeLoss_free_second_coord`, `quadLandscapeLoss_eq_zero_iff`,
  `localDimensionality_diagonal_one_zero`, `twoByTwoExampleFisher`,
  `twoByTwoExampleFisher_posSemidef`, `twoByTwoExample_localDimensionality`,
  `twoByTwoExample_intrinsicDim`, `exists_cramerRao_sharp_twoByTwoExample`.
* Definition 3.1 (`Project/Approach/theoretical_formulation.tex`, lines 119–121):
  `localDimensionality`, `localDimensionality_le_card`,
  `localDimensionality_eq_card_nonzero_eigenvalues`, `posSemidef_eigenvalues_nonneg`.
* Theorem 3.1 and Appendix B.2.1 Cramér–Rao bound (`\label{idim}`,
  `Project/Approach/theoretical_formulation.tex`, lines 126–132; proved in
  `Project/Appendix/pseudo_code_proofs.tex`, lines 67–83):
  `thresholdIntrinsicDim`, `thresholdIntrinsicDimGe`, `intrinsicDim_le_localDimensionality`,
  `intrinsicDimGe_le_localDimensionality`, `fisherMatrix_intrinsicDim_le_localDimensionality`,
  `fisherMatrix_intrinsicDimGe_le_localDimensionality`, `fisherMatrix_eigenvalues_nonneg`,
  `fisherMatrix_eigenvalue_fisherBilin_self`, `fisherMatrix_cramerRao_eigenvalue_inv_le_variance`,
  `fisherMatrix_cramerRao_eigenvalue_variance_bound`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal InnerProductSpace Matrix
open Filter Matrix MeasureTheory

namespace Papers.arxiv_2412_09250

/-! ### Autoregressive Language-Modeling Log-Likelihood Objective -/

section AutoregressiveObjective

/-- Sum of token-level conditional log-probabilities `∑ z ∈ Z, ∑ t, log (condProb z t)` over a
finite dataset `Z : Finset α` with target sequence lengths `seqLen : α → ℕ` and conditional
next-token probabilities `condProb : (z : α) → Fin (seqLen z) → ℝ`. -/
noncomputable def autoregressiveLogLikelihood {α : Type*} (Z : Finset α) (seqLen : α → ℕ)
    (condProb : (z : α) → Fin (seqLen z) → ℝ) : ℝ :=
  ∑ z ∈ Z, ∑ t : Fin (seqLen z), Real.log (condProb z t)

/-- Definitional unfolding of `autoregressiveLogLikelihood`. -/
lemma autoregressiveLogLikelihood_def {α : Type*} (Z : Finset α) (seqLen : α → ℕ)
    (condProb : (z : α) → Fin (seqLen z) → ℝ) :
    autoregressiveLogLikelihood Z seqLen condProb =
      ∑ z ∈ Z, ∑ t : Fin (seqLen z), Real.log (condProb z t) := by rfl

/-- Over the empty dataset, `autoregressiveLogLikelihood` vanishes. -/
@[simp]
theorem autoregressiveLogLikelihood_empty {α : Type*} (seqLen : α → ℕ)
    (condProb : (z : α) → Fin (seqLen z) → ℝ) :
    autoregressiveLogLikelihood ∅ seqLen condProb = 0 := by
  simp [autoregressiveLogLikelihood_def]

/-- Chain-rule factorization of `autoregressiveLogLikelihood`: when every conditional token
probability on `Z` is strictly positive, the inner token sum equals the log-probability of the
product `∏ t, condProb z t` across each target sequence. -/
theorem autoregressiveLogLikelihood_eq_sum_log_prod {α : Type*} {Z : Finset α}
    {seqLen : α → ℕ} {condProb : (z : α) → Fin (seqLen z) → ℝ}
    (hpos : ∀ z ∈ Z, ∀ t : Fin (seqLen z), 0 < condProb z t) :
    autoregressiveLogLikelihood Z seqLen condProb =
      ∑ z ∈ Z, Real.log (∏ t : Fin (seqLen z), condProb z t) := by
  rw [autoregressiveLogLikelihood_def]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Real.log_prod fun t _ ↦ (hpos z hz t).ne']

/-- Nonpositivity of `autoregressiveLogLikelihood`: when every conditional token probability on `Z`
lies in `(0, 1]`, the total log-likelihood is at most `0`. -/
theorem autoregressiveLogLikelihood_nonpos {α : Type*} {Z : Finset α}
    {seqLen : α → ℕ} {condProb : (z : α) → Fin (seqLen z) → ℝ}
    (hprob : ∀ z ∈ Z, ∀ t : Fin (seqLen z), 0 < condProb z t ∧ condProb z t ≤ 1) :
    autoregressiveLogLikelihood Z seqLen condProb ≤ 0 := by
  rw [autoregressiveLogLikelihood_def]
  exact Finset.sum_nonpos fun z hz ↦ Finset.sum_nonpos fun t _ ↦
    Real.log_nonpos (hprob z hz t).1.le (hprob z hz t).2

/-- Zero-loss characterization of `autoregressiveLogLikelihood`: when every conditional token
probability on `Z` lies in `(0, 1]`, the total log-likelihood equals `0` if and only if every
conditional token probability equals `1`. -/
theorem autoregressiveLogLikelihood_eq_zero_iff {α : Type*} {Z : Finset α}
    {seqLen : α → ℕ} {condProb : (z : α) → Fin (seqLen z) → ℝ}
    (hprob : ∀ z ∈ Z, ∀ t : Fin (seqLen z), 0 < condProb z t ∧ condProb z t ≤ 1) :
    autoregressiveLogLikelihood Z seqLen condProb = 0 ↔
      ∀ z ∈ Z, ∀ t : Fin (seqLen z), condProb z t = 1 := by
  rw [autoregressiveLogLikelihood_def]
  constructor
  · intro hsum z hz t
    have houter : ∀ w ∈ Z, ∑ s : Fin (seqLen w), Real.log (condProb w s) ≤ 0 := fun w hw ↦
      Finset.sum_nonpos fun s _ ↦ Real.log_nonpos (hprob w hw s).1.le (hprob w hw s).2
    have hz0 : ∑ s : Fin (seqLen z), Real.log (condProb z s) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos houter).mp hsum z hz
    have hinner : ∀ s ∈ (Finset.univ : Finset (Fin (seqLen z))),
        Real.log (condProb z s) ≤ 0 := fun s _ ↦
      Real.log_nonpos (hprob z hz s).1.le (hprob z hz s).2
    have hlog0 : Real.log (condProb z t) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hinner).mp hz0 t (Finset.mem_univ t)
    rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hm1
    · linarith [(hprob z hz t).1]
    · exact h1
    · linarith [(hprob z hz t).1]
  · intro h1
    refine Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [h1 z hz t, Real.log_one]

end AutoregressiveObjective

/-! ### Local Dimensionality and Thresholded Intrinsic Dimension -/

section LocalDimensionality

variable {ι : Type*} [Fintype ι]

/-- The local dimensionality of an information matrix `I : Matrix ι ι ℝ`, defined as its matrix
rank `I.rank`. -/
noncomputable def localDimensionality (I : Matrix ι ι ℝ) : ℕ :=
  I.rank

/-- Definitional unfolding of `localDimensionality`. -/
lemma localDimensionality_def (I : Matrix ι ι ℝ) :
    localDimensionality I = I.rank := by rfl

/-- The zero matrix has local dimensionality `0`. -/
@[simp]
theorem localDimensionality_zero :
    localDimensionality (0 : Matrix ι ι ℝ) = 0 := by
  simp [localDimensionality_def]

/-- The local dimensionality of `I : Matrix ι ι ℝ` never exceeds the ambient parameter dimension
`Fintype.card ι`. -/
theorem localDimensionality_le_card (I : Matrix ι ι ℝ) :
    localDimensionality I ≤ Fintype.card ι := by
  rw [localDimensionality_def]
  exact I.rank_le_card_width

/-- For any real Hermitian (symmetric) matrix `I`, its local dimensionality equals the number of
nonzero eigenvalues of `I`. -/
theorem localDimensionality_eq_card_nonzero_eigenvalues [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) :
    localDimensionality I = Fintype.card {i // hI.eigenvalues i ≠ 0} := by
  rw [localDimensionality_def, hI.rank_eq_card_non_zero_eigs]

/-- Every eigenvalue of a real positive semidefinite matrix is nonnegative. -/
theorem posSemidef_eigenvalues_nonneg [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.PosSemidef) (i : ι) :
    0 ≤ hI.isHermitian.eigenvalues i :=
  hI.eigenvalues_nonneg i

/-- Strict-cutoff thresholded intrinsic dimension of a Hermitian matrix `I` at cutoff `ε`, counting
eigenvalue directions whose eigenvalue strictly exceeds `ε`. -/
noncomputable def thresholdIntrinsicDim [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) (ε : ℝ) : ℕ :=
  Fintype.card {i // ε < hI.eigenvalues i}

/-- Non-strict thresholded intrinsic dimension of a Hermitian matrix `I` at cutoff `ε`, counting
eigenvalue directions whose eigenvalue is at least `ε`. -/
noncomputable def thresholdIntrinsicDimGe [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) (ε : ℝ) : ℕ :=
  Fintype.card {i // ε ≤ hI.eigenvalues i}

/-- Definitional unfolding of `thresholdIntrinsicDim`. -/
lemma thresholdIntrinsicDim_def [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) (ε : ℝ) :
    thresholdIntrinsicDim hI ε = Fintype.card {i // ε < hI.eigenvalues i} := by rfl

/-- Definitional unfolding of `thresholdIntrinsicDimGe`. -/
lemma thresholdIntrinsicDimGe_def [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) (ε : ℝ) :
    thresholdIntrinsicDimGe hI ε = Fintype.card {i // ε ≤ hI.eigenvalues i} := by rfl

/-- Antitonicity of `thresholdIntrinsicDim` in the cutoff `ε`: increasing the cutoff cannot
increase the count of informative eigenvalue directions. -/
theorem thresholdIntrinsicDim_anti [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    thresholdIntrinsicDim hI ε₂ ≤ thresholdIntrinsicDim hI ε₁ := by
  classical
  simp only [thresholdIntrinsicDim_def, Fintype.card_subtype]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_le_of_lt hε hi

/-- Comparison between strict and non-strict cutoffs: `thresholdIntrinsicDim hI ε` is bounded above
by `thresholdIntrinsicDimGe hI ε`. -/
theorem thresholdIntrinsicDim_le_thresholdIntrinsicDimGe [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) (ε : ℝ) :
    thresholdIntrinsicDim hI ε ≤ thresholdIntrinsicDimGe hI ε := by
  classical
  simp only [thresholdIntrinsicDim_def, thresholdIntrinsicDimGe_def, Fintype.card_subtype]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.le

/-- Non-strict thresholded intrinsic dimension lower bound: for any Hermitian matrix `I` and
positive cutoff `0 < ε`, the count of eigenvalues at least `ε` is at most
`localDimensionality I`. -/
theorem intrinsicDimGe_le_localDimensionality [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    thresholdIntrinsicDimGe hI ε ≤ localDimensionality I := by
  classical
  rw [thresholdIntrinsicDimGe_def, localDimensionality_eq_card_nonzero_eigenvalues hI]
  simp only [Fintype.card_subtype]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (lt_of_lt_of_le hε hi).ne'

/-- Strict-cutoff thresholded intrinsic dimension lower bound: for any Hermitian matrix `I` and
positive cutoff `0 < ε`, `thresholdIntrinsicDim hI ε` is at most `localDimensionality I`. -/
theorem intrinsicDim_le_localDimensionality [DecidableEq ι]
    {I : Matrix ι ι ℝ} (hI : I.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    thresholdIntrinsicDim hI ε ≤ localDimensionality I :=
  (thresholdIntrinsicDim_le_thresholdIntrinsicDimGe hI ε).trans
    (intrinsicDimGe_le_localDimensionality hI hε)

end LocalDimensionality

/-! ### Multivariate Fisher Matrix Specialization and Cramér–Rao Eigenvalue Variance Bound -/

section FisherSpecialization

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- For any coordinate score operator `S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ` and positive cutoff `0 < ε`,
the strict-cutoff thresholded intrinsic dimension of `InformationTheory.fisherMatrix S` is at most
its local dimensionality. -/
theorem fisherMatrix_intrinsicDim_le_localDimensionality
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    thresholdIntrinsicDim (InformationTheory.isHermitian_fisherMatrix S) ε ≤
      localDimensionality (InformationTheory.fisherMatrix S) :=
  intrinsicDim_le_localDimensionality (InformationTheory.isHermitian_fisherMatrix S) hε

/-- For any coordinate score operator `S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ` and positive cutoff `0 < ε`,
the non-strict thresholded intrinsic dimension of `InformationTheory.fisherMatrix S` is at most its
local dimensionality. -/
theorem fisherMatrix_intrinsicDimGe_le_localDimensionality
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    thresholdIntrinsicDimGe (InformationTheory.isHermitian_fisherMatrix S) ε ≤
      localDimensionality (InformationTheory.fisherMatrix S) :=
  intrinsicDimGe_le_localDimensionality (InformationTheory.isHermitian_fisherMatrix S) hε

/-- Every eigenvalue of `InformationTheory.fisherMatrix S` is nonnegative. -/
theorem fisherMatrix_eigenvalues_nonneg
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (i : ι) :
    0 ≤ (InformationTheory.isHermitian_fisherMatrix S).eigenvalues i :=
  posSemidef_eigenvalues_nonneg (InformationTheory.posSemidef_fisherMatrix S) i

/-- Along the `k`-th unit eigenvector of `InformationTheory.fisherMatrix S`, the directional Fisher
information `InformationTheory.fisherBilin S v_k v_k` equals the `k`-th eigenvalue. -/
theorem fisherMatrix_eigenvalue_fisherBilin_self
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (k : ι) :
    InformationTheory.fisherBilin S
      ((InformationTheory.isHermitian_fisherMatrix S).eigenvectorBasis k).ofLp
      ((InformationTheory.isHermitian_fisherMatrix S).eigenvectorBasis k).ofLp =
        (InformationTheory.isHermitian_fisherMatrix S).eigenvalues k := by
  let hI := InformationTheory.isHermitian_fisherMatrix S
  let u : EuclideanSpace ℝ ι := hI.eigenvectorBasis k
  have hmul : InformationTheory.fisherMatrix S *ᵥ u.ofLp = hI.eigenvalues k • u.ofLp :=
    hI.mulVec_eigenvectorBasis k
  have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hinner : ⟪u, u⟫_ℝ = u.ofLp ⬝ᵥ u.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hnorm : ‖u‖ = 1 := hI.eigenvectorBasis.orthonormal.1 k
    rw [← hinner, real_inner_self_eq_norm_sq, hnorm, one_pow]
  rw [← InformationTheory.dotProduct_mulVec_fisherMatrix]
  change u.ofLp ⬝ᵥ (InformationTheory.fisherMatrix S *ᵥ u.ofLp) = hI.eigenvalues k
  rw [hmul, dotProduct_smul, smul_eq_mul, hdot, mul_one]

/-- Cramér–Rao inverse-eigenvalue variance bound along an eigenvector of
`InformationTheory.fisherMatrix S`: if the `k`-th eigenvalue `λ_k` is strictly positive under a
finite measure `μ` and `T : Ω → ℝ` is a square-integrable scalar estimator locally unbiased along
the unit eigenvector `((InformationTheory.isHermitian_fisherMatrix S).eigenvectorBasis k).ofLp`,
then `1 / λ_k ≤ ∫ x, (T x - ∫ y, T y ∂μ) ^ 2 ∂μ`. -/
theorem fisherMatrix_cramerRao_eigenvalue_inv_le_variance [IsFiniteMeasure μ]
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (k : ι)
    (hpos : 0 < (InformationTheory.isHermitian_fisherMatrix S).eigenvalues k)
    {T : Ω → ℝ} (hT : MemLp T 2 μ)
    (hunbiased :
      ∫ x, (T x - ∫ y, T y ∂μ) *
        (S ((InformationTheory.isHermitian_fisherMatrix S).eigenvectorBasis k).ofLp) x ∂μ = 1) :
    1 / (InformationTheory.isHermitian_fisherMatrix S).eigenvalues k ≤
      ∫ x, (T x - ∫ y, T y ∂μ) ^ 2 ∂μ := by
  let hI := InformationTheory.isHermitian_fisherMatrix S
  let vk : ι → ℝ := (hI.eigenvectorBasis k).ofLp
  let A : ℝ →L[ℝ] (ι → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight vk
  have hcov : ∀ t w : ℝ,
      ⟪ContinuousLinearMap.id ℝ ℝ t, w⟫_ℝ =
        ∫ x, ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * ((S.comp A) t) x ∂μ := by
    intro t w
    have hSt : (S.comp A) t = t • S vk := by
      simp [A, map_smul]
    have hae : ∀ᵐ x ∂μ,
        ⟪w, T x - ∫ y, T y ∂μ⟫_ℝ * ((S.comp A) t) x =
          (w * t) * ((T x - ∫ y, T y ∂μ) * (S vk) x) := by
      rw [hSt]
      filter_upwards [Lp.coeFn_smul t (S vk)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    rw [integral_congr_ae hae, integral_const_mul, hunbiased, mul_one,
      ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
  have hcr := InformationTheory.sq_inner_le_fisherBilin_mul_integral hT hcov (1 : ℝ) (1 : ℝ)
  have hA1 : A 1 = vk := by
    simp [A]
  have hbilin : InformationTheory.fisherBilin (S.comp A) 1 1 = hI.eigenvalues k := by
    rw [InformationTheory.fisherBilin_comp, hA1]
    exact fisherMatrix_eigenvalue_fisherBilin_self S k
  simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial, mul_one, one_pow,
    hbilin] at hcr
  exact (div_le_iff₀' hpos).mpr hcr

/-- Cramér–Rao small-eigenvalue inverse-variance lower bound: if the `k`-th eigenvalue `λ_k` of
`InformationTheory.fisherMatrix S` satisfies `0 < λ_k ≤ ε` under a finite measure `μ` and a
square-integrable scalar estimator `T : Ω → ℝ` is locally unbiased along the unit eigenvector
`v_k = ((InformationTheory.isHermitian_fisherMatrix S).eigenvectorBasis k).ofLp`, then both
`1 / ε ≤ 1 / λ_k` and `1 / ε ≤ ∫ x, (T x - ∫ y, T y ∂μ) ^ 2 ∂μ` hold. -/
theorem fisherMatrix_cramerRao_eigenvalue_variance_bound [IsFiniteMeasure μ]
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) (k : ι) {ε : ℝ}
    (hpos : 0 < (InformationTheory.isHermitian_fisherMatrix S).eigenvalues k)
    (hle : (InformationTheory.isHermitian_fisherMatrix S).eigenvalues k ≤ ε)
    {T : Ω → ℝ} (hT : MemLp T 2 μ)
    (hunbiased :
      ∫ x, (T x - ∫ y, T y ∂μ) *
        (S ((InformationTheory.isHermitian_fisherMatrix S).eigenvectorBasis k).ofLp) x ∂μ = 1) :
    1 / ε ≤ 1 / (InformationTheory.isHermitian_fisherMatrix S).eigenvalues k ∧
      1 / ε ≤ ∫ x, (T x - ∫ y, T y ∂μ) ^ 2 ∂μ := by
  have hinv : 1 / ε ≤ 1 / (InformationTheory.isHermitian_fisherMatrix S).eigenvalues k :=
    one_div_le_one_div_of_le hpos hle
  exact ⟨hinv, hinv.trans
    (fisherMatrix_cramerRao_eigenvalue_inv_le_variance S k hpos hT hunbiased)⟩

end FisherSpecialization

/-! ### Quadratic Loss Landscape and Near-Singular Spectral Benchmarks -/

section TwoByTwoBenchmark

/-- Two-parameter quadratic loss function `L(θ₁, θ₂) = (1 / 2) * θ₁ ^ 2` on
`EuclideanSpace ℝ (Fin 2)` depending solely on the first coordinate while leaving the second
coordinate uninformative. -/
noncomputable def quadLandscapeLoss (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (θ 0) ^ 2

/-- Definitional unfolding of `quadLandscapeLoss`. -/
lemma quadLandscapeLoss_def (θ : EuclideanSpace ℝ (Fin 2)) :
    quadLandscapeLoss θ = (1 / 2 : ℝ) * (θ 0) ^ 2 := by rfl

/-- Nonnegativity of `quadLandscapeLoss` across `EuclideanSpace ℝ (Fin 2)`. -/
theorem quadLandscapeLoss_nonneg (θ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ quadLandscapeLoss θ := by
  rw [quadLandscapeLoss_def]
  positivity

/-- Invariance of `quadLandscapeLoss` along the free second coordinate: varying `θ₂` while holding
`θ₁` fixed leaves the loss value unchanged. -/
theorem quadLandscapeLoss_free_second_coord (θ₁ θ₂ θ₂' : ℝ) :
    quadLandscapeLoss !₂[θ₁, θ₂] = quadLandscapeLoss !₂[θ₁, θ₂'] := by
  simp [quadLandscapeLoss_def]

/-- The zero-loss set of `quadLandscapeLoss` is precisely the line `θ 0 = 0` along the second
coordinate axis. -/
theorem quadLandscapeLoss_eq_zero_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    quadLandscapeLoss θ = 0 ↔ θ 0 = 0 := by
  rw [quadLandscapeLoss_def, mul_eq_zero, sq_eq_zero_iff]
  norm_num

/-- The singular $2 \times 2$ diagonal matrix `diag(1, 0)` with one informative direction and one
flat zero-curvature direction has local dimensionality `1`. -/
theorem localDimensionality_diagonal_one_zero :
    localDimensionality (Matrix.diagonal ![1, (0 : ℝ)]) = 1 := by
  rw [localDimensionality_def, Matrix.rank_diagonal]
  have hset : ({i : Fin 2 | (![1, (0 : ℝ)] : Fin 2 → ℝ) i ≠ 0} : Finset (Fin 2)) = {0} := by
    ext i
    fin_cases i <;> simp
  rw [Fintype.card_subtype, hset, Finset.card_singleton]

/-- Concrete $2 \times 2$ diagonal Fisher matrix `diag(1, ε)` modeling a two-parameter system with
one unit-eigenvalue informative direction and one near-singular eigenvalue `ε`. -/
noncomputable def twoByTwoExampleFisher (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, ε]

/-- Definitional unfolding of `twoByTwoExampleFisher`. -/
lemma twoByTwoExampleFisher_def (ε : ℝ) :
    twoByTwoExampleFisher ε = Matrix.diagonal ![1, ε] := by rfl

/-- `twoByTwoExampleFisher ε` is positive semidefinite whenever `0 ≤ ε`. -/
theorem twoByTwoExampleFisher_posSemidef {ε : ℝ} (hε : 0 ≤ ε) :
    (twoByTwoExampleFisher ε).PosSemidef := by
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by fin_cases i <;> simp),
    fun x ↦ Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simp only [twoByTwoExampleFisher, Matrix.diagonal_apply_eq, Fin.zero_eta,
        Matrix.cons_val_zero, star_trivial, mul_one]
      exact mul_self_nonneg _
    · simp only [twoByTwoExampleFisher, Matrix.diagonal_apply_eq, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
      have hsq : 0 ≤ x 1 * x 1 := mul_self_nonneg _
      nlinarith
  · simp [twoByTwoExampleFisher, hij]

/-- For `0 < ε`, the $2 \times 2$ diagonal matrix `twoByTwoExampleFisher ε` has full local
dimensionality `2`. -/
theorem twoByTwoExample_localDimensionality {ε : ℝ} (hε : 0 < ε) :
    localDimensionality (twoByTwoExampleFisher ε) = 2 := by
  rw [localDimensionality_def, twoByTwoExampleFisher, Matrix.rank_diagonal]
  have huniv : ({i : Fin 2 | (![1, ε] : Fin 2 → ℝ) i ≠ 0} : Finset (Fin 2)) = Finset.univ := by
    ext i
    fin_cases i <;> simp [hε.ne']
  rw [Fintype.card_subtype, huniv, Finset.card_univ, Fintype.card_fin]

private lemma twoByTwoExample_eigenvalues_cases {I : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ}
    (hI_eq : I = twoByTwoExampleFisher ε) (hHerm : I.IsHermitian) :
    (hHerm.eigenvalues 0 = 1 ∧ hHerm.eigenvalues 1 = ε) ∨
      (hHerm.eigenvalues 0 = ε ∧ hHerm.eigenvalues 1 = 1) := by
  have htr : hHerm.eigenvalues 0 + hHerm.eigenvalues 1 = 1 + ε := by
    have htr_I : I.trace = 1 + ε := by
      rw [hI_eq]
      simp [twoByTwoExampleFisher]
    have h1 := hHerm.trace_eq_sum_eigenvalues
    rw [htr_I] at h1
    simp only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] at h1
    exact h1.symm
  have hdet : hHerm.eigenvalues 0 * hHerm.eigenvalues 1 = ε := by
    have hdet_I : I.det = ε := by
      rw [hI_eq]
      simp [twoByTwoExampleFisher]
    have h2 := hHerm.det_eq_prod_eigenvalues
    rw [hdet_I] at h2
    simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] at h2
    exact h2.symm
  have hquad : (hHerm.eigenvalues 0 - 1) * (hHerm.eigenvalues 0 - ε) = 0 := by
    have h1 : hHerm.eigenvalues 1 = 1 + ε - hHerm.eigenvalues 0 := by linarith
    rw [h1] at hdet
    linarith [show (hHerm.eigenvalues 0 - 1) * (hHerm.eigenvalues 0 - ε) =
      -(hHerm.eigenvalues 0 * (1 + ε - hHerm.eigenvalues 0) - ε) by ring]
  rcases mul_eq_zero.mp hquad with h0 | h0
  · exact Or.inl ⟨sub_eq_zero.mp h0, by linarith [sub_eq_zero.mp h0]⟩
  · exact Or.inr ⟨sub_eq_zero.mp h0, by linarith [sub_eq_zero.mp h0]⟩

/-- For `0 < ε < 1`, the eigenvalues of `twoByTwoExampleFisher ε` are `1` and `ε`, so
`thresholdIntrinsicDim` at cutoff `ε` equals `1`, strictly below `localDimensionality = 2`. -/
theorem twoByTwoExample_intrinsicDim {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    thresholdIntrinsicDim (twoByTwoExampleFisher_posSemidef hε0.le).isHermitian ε = 1 := by
  let hHerm := (twoByTwoExampleFisher_posSemidef hε0.le).isHermitian
  rcases twoByTwoExample_eigenvalues_cases rfl hHerm with ⟨he0, he1⟩ | ⟨he0, he1⟩
  · rw [thresholdIntrinsicDim_def]
    have hset : ({i : Fin 2 | ε < hHerm.eigenvalues i} : Finset (Fin 2)) = {0} := by
      ext i
      fin_cases i <;> simp [he0, he1, hε1]
    rw [Fintype.card_subtype, hset, Finset.card_singleton]
  · rw [thresholdIntrinsicDim_def]
    have hset : ({i : Fin 2 | ε < hHerm.eigenvalues i} : Finset (Fin 2)) = {1} := by
      ext i
      fin_cases i <;> simp [he0, he1, hε1]
    rw [Fintype.card_subtype, hset, Finset.card_singleton]

/-- Genuine statistical-model realization and Cramér–Rao sharpness on `Bool × Bool`: for every
`0 < ε`, there exist a two-parameter probability model `P : (Fin 2 → ℝ) → Measure (Bool × Bool)`,
a continuous linear score operator `S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)` satisfying
`InformationTheory.HasLinearScoreOpAt P 0 S` with
`InformationTheory.fisherMatrix S = twoByTwoExampleFisher ε`, an eigenvalue index `k : Fin 2` with
eigenvalue `ε`, and a locally unbiased square-integrable scalar estimator `T : Bool × Bool → ℝ`
attaining the exact Cramér–Rao variance lower bound `1 / ε`. -/
theorem exists_cramerRao_sharp_twoByTwoExample {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : (Fin 2 → ℝ) → Measure (Bool × Bool))
      (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0)) (k : Fin 2) (T : Bool × Bool → ℝ),
      InformationTheory.HasLinearScoreOpAt P 0 S ∧
      InformationTheory.fisherMatrix S = twoByTwoExampleFisher ε ∧
      (InformationTheory.isHermitian_fisherMatrix S).eigenvalues k = ε ∧
      MemLp T 2 (P 0) ∧
      ∫ x, (T x - ∫ y, T y ∂(P 0)) *
        (S ((InformationTheory.isHermitian_fisherMatrix S).eigenvectorBasis k).ofLp) x ∂(P 0) = 1 ∧
      ∫ x, (T x - ∫ y, T y ∂(P 0)) ^ 2 ∂(P 0) = 1 / ε := by
  obtain ⟨P0, S0, hscore0, hmat0, -⟩ := InformationTheory.exists_hasLinearScoreOpAt_posDef_fin2
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, √ε]
  let A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.mulVecLin M).toContinuousLinearMap
  have hA0 : A 0 = 0 := map_zero A
  obtain ⟨Sz, hscore_z, hmat_z⟩ :
      ∃ Sz : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P0 (A 0)),
        InformationTheory.HasLinearScoreOpAt P0 (A 0) Sz ∧
          InformationTheory.fisherMatrix Sz = 1 :=
    hA0.symm ▸ ⟨S0, hscore0, hmat0⟩
  let P : (Fin 2 → ℝ) → Measure (Bool × Bool) := P0 ∘ A
  let S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P 0) := Sz.comp A
  have hscore : InformationTheory.HasLinearScoreOpAt P 0 S :=
    hscore_z.comp_continuousLinearMap
  have : IsProbabilityMeasure (P 0) := hscore.isProbabilityMeasure
  have hmat : InformationTheory.fisherMatrix S = twoByTwoExampleFisher ε := by
    have hcomp := InformationTheory.fisherMatrix_comp_mulVecLin Sz M
    change InformationTheory.fisherMatrix S = Mᵀ * InformationTheory.fisherMatrix Sz * M at hcomp
    rw [hcomp, hmat_z, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, twoByTwoExampleFisher, Matrix.mul_apply, Real.mul_self_sqrt hε.le]
  let hI := InformationTheory.isHermitian_fisherMatrix S
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, hI.eigenvalues k = ε := by
    rcases twoByTwoExample_eigenvalues_cases hmat hI with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact ⟨1, h1⟩
    · exact ⟨0, h0⟩
  let vk : Fin 2 → ℝ := (hI.eigenvectorBasis k).ofLp
  let u : Lp ℝ 2 (P 0) := S vk
  let T : Bool × Bool → ℝ := fun x ↦ (1 / ε) * u x
  have hu_mean : ∫ y, u y ∂(P 0) = 0 := hscore.integral_eq_zero vk
  have hT_mean : ∫ y, T y ∂(P 0) = 0 := by
    simp only [T, integral_const_mul, hu_mean, mul_zero]
  have hu_sq : ∫ x, u x * u x ∂(P 0) = ε := by
    rw [← InformationTheory.fisherBilin_apply_eq_integral S vk vk]
    exact (fisherMatrix_eigenvalue_fisherBilin_self S k).trans hk
  refine ⟨P, S, k, T, hscore, hmat, hk, (Lp.memLp u).const_mul (1 / ε), ?_, ?_⟩
  · simp_rw [hT_mean, sub_zero]
    have hpull : (fun x ↦ T x * u x) = fun x ↦ (1 / ε) * (u x * u x) := by
      ext x
      dsimp [T]
      ring
    rw [hpull, integral_const_mul, hu_sq, one_div_mul_cancel hε.ne']
  · simp_rw [hT_mean, sub_zero]
    have hpull : (fun x ↦ T x ^ 2) = fun x ↦ (1 / ε) ^ 2 * (u x * u x) := by
      ext x
      dsimp [T]
      ring
    rw [hpull, integral_const_mul, hu_sq]
    field_simp [hε.ne']

end TwoByTwoBenchmark

end Papers.arxiv_2412_09250
