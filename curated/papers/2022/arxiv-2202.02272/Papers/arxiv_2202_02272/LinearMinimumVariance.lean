module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Michael Ghil, "A multi-model
   ensemble Kalman filter for data assimilation and forecasting", arXiv:2202.02272 (v1),
   https://arxiv.org/abs/2202.02272, DOI: https://doi.org/10.1029/2022MS003123. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02272.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Linear Unbiased Estimation, Error Covariance, and Constrained Lagrangian KKT System

First half of Appendix A for `arXiv:2202.02272v1`:
1. Stochastic multi-source observation model `mvlueObservation`, expectation linearity, and
   characterizations of `IsLinearUnbiasedWeights`.
2. Exact unbiased error decomposition, second-moment / `vecCov` formula `mvlueErrorCovFormula`,
   and trace risk identity `integral_sq_norm_mvlueError_eq`.
3. Constrained Lagrangian `mvlueLagrangian`, directional derivatives `hasDerivAt_mvlueLagrangian`,
   stationary equations `IsMvlueStationary`, and explicit KKT block matrix inversion
   `inv_mvlueKKTMatrix` and `mvlueKKT_solution_iff`.

Minimum-variance optimality, $L = M + 1$ Kalman recovery, and multivariate weight-matrix analysis
continue in `Papers.arxiv_2202_02272.MinimumVarianceOptimality`.

## Main declarations

* `Papers.arxiv_2202_02272.mvlueObservation`,
  `Papers.arxiv_2202_02272.isLinearUnbiasedWeights_iff_forall_vecMean_eq`,
  `Papers.arxiv_2202_02272.vecCov_mvlueError_eq`,
  `Papers.arxiv_2202_02272.secondMoment_mvlueError_eq`,
  `Papers.arxiv_2202_02272.integral_sq_norm_mvlueError_eq`,
  `Papers.arxiv_2202_02272.mvlueLagrangian`,
  `Papers.arxiv_2202_02272.isMvlueStationary_iff_forall_deriv_eq_zero`,
  `Papers.arxiv_2202_02272.inv_mvlueKKTMatrix`,
  `Papers.arxiv_2202_02272.mvlueStackedAT_mvlueOptimalWeights`,
  `Papers.arxiv_2202_02272.mvlueKKT_solution_iff`.

## Source correspondence

* `mmda_arxiv_final.tex` (`arXiv:2202.02272v1`, Appendix A
  , lines 897–1025; ,
  , , and ).

## Formalization Notes

None (the post-proof multivariate $\mathbf{A}_\ell \mathbf{G}_\ell$ discrepancy at line 1027 is
documented with counterexample and repairs in `MinimumVarianceOptimality.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2202_02272

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Stochastic multi-source observation model and unbiasedness -/

section ObservationModel
variable {Ω ι κ : Type*} {n : κ → Type*}

/-- Noisy linear state observation $\hat{\mathbf{x}}_\ell(\omega) = \mathbf{G}_\ell
\mathbf{x}(\omega) + \mathbf{e}_\ell(\omega)$ from source $\ell$. -/
def mvlueObservation [Fintype ι] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (x : Ω → ι → ℝ)
    (e : ∀ ℓ, Ω → n ℓ → ℝ) (ℓ : κ) (ω : Ω) : n ℓ → ℝ := G ℓ *ᵥ x ω + e ℓ ω

/-- Unapplied definitional unfolding of `mvlueObservation`. -/
lemma mvlueObservation_def [Fintype ι] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (x : Ω → ι → ℝ)
    (e : ∀ ℓ, Ω → n ℓ → ℝ) (ℓ : κ) : mvlueObservation G x e ℓ = fun ω ↦ G ℓ *ᵥ x ω + e ℓ ω := by
  rfl

/-- Coordinatewise evaluation of `mvlueObservation`. -/
@[simp, grind =]
lemma mvlueObservation_apply [Fintype ι] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    (x : Ω → ι → ℝ) (e : ∀ ℓ, Ω → n ℓ → ℝ) (ℓ : κ) (ω : Ω) (i : n ℓ) :
    mvlueObservation G x e ℓ ω i = (G ℓ *ᵥ x ω) i + e ℓ ω i := by rfl

private lemma integrable_mulVec_coord {ι' : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    (M : Matrix ι' ι ℝ) {X : Ω → ι → ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ) (i' : ι') :
    Integrable (fun ω ↦ (M *ᵥ X ω) i') μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (M i' i)

/-- Under zero-mean source error, $\mathbb{E}[\hat{\mathbf{x}}_\ell] =
\mathbf{G}_\ell \mathbb{E}[\mathbf{x}]$. -/
theorem vecMean_mvlueObservation [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {x : Ω → ι → ℝ} {e : ∀ ℓ, Ω → n ℓ → ℝ} (ℓ : κ)
    (hx : ∀ i, Integrable (fun ω ↦ x ω i) μ) (he : ∀ j, Integrable (fun ω ↦ e ℓ ω j) μ)
    (he_mean : vecMean μ (e ℓ) = 0) :
    vecMean μ (mvlueObservation G x e ℓ) = G ℓ *ᵥ vecMean μ x := by
  rw [mvlueObservation_def, vecMean_add (integrable_mulVec_coord (G ℓ) hx) he,
    vecMean_mulVec (G ℓ) hx, he_mean, add_zero]

/-- Linearity of vector expectation across `linearFusionEstimator`. -/
theorem vecMean_linearFusionEstimator [MeasurableSpace Ω] [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    {μ : Measure Ω} (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) {xHat : ∀ ℓ, Ω → n ℓ → ℝ}
    (hxHat : ∀ ℓ j, Integrable (fun ω ↦ xHat ℓ ω j) μ) :
    vecMean μ (fun ω ↦ linearFusionEstimator A (fun ℓ ↦ xHat ℓ ω)) =
      linearFusionEstimator A (fun ℓ ↦ vecMean μ (xHat ℓ)) := by
  ext i; simp only [vecMean_apply, linearFusionEstimator_apply]
  rw [integral_finsetSum Finset.univ fun ℓ _ ↦ integrable_mulVec_coord (A ℓ) (hxHat ℓ) i]
  exact Finset.sum_congr rfl fun ℓ _ ↦ congr_fun (vecMean_mulVec (A ℓ) (hxHat ℓ)) i

/-- Combined estimator expectation $\mathbb{E}[\hat{\mathbf{x}}] =
(\sum_\ell \mathbf{A}_\ell \mathbf{G}_\ell) \mathbb{E}[\mathbf{x}]$ under zero-mean errors. -/
theorem vecMean_linearFusionEstimator_mvlueObservation [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [∀ ℓ, Fintype (n ℓ)] {μ : Measure Ω} (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ)
    {x : Ω → ι → ℝ} {e : ∀ ℓ, Ω → n ℓ → ℝ} (hx : ∀ i, Integrable (fun ω ↦ x ω i) μ)
    (he : ∀ ℓ j, Integrable (fun ω ↦ e ℓ ω j) μ) (he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0) :
    vecMean μ (fun ω ↦ linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) =
      (∑ ℓ, A ℓ * G ℓ) *ᵥ vecMean μ x := by
  have hobs : ∀ ℓ j, Integrable (fun ω ↦ mvlueObservation G x e ℓ ω j) μ := fun ℓ j ↦
    (integrable_mulVec_coord (G ℓ) hx j).add (he ℓ j)
  rw [vecMean_linearFusionEstimator A hobs, linearFusionEstimator_def, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [vecMean_mvlueObservation G ℓ hx (he ℓ) (he_mean ℓ), Matrix.mulVec_mulVec]

/-- `IsLinearUnbiasedWeights G A` holds iff $(\sum_\ell \mathbf{A}_\ell \mathbf{G}_\ell)\mathbf{m}
= \mathbf{m}$ for every state mean $\mathbf{m}$. -/
theorem isLinearUnbiasedWeights_iff_forall_mulVec [Fintype ι] [DecidableEq ι] [Fintype κ]
    [∀ ℓ, Fintype (n ℓ)] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) :
    IsLinearUnbiasedWeights G A ↔ ∀ m : ι → ℝ, (∑ ℓ, A ℓ * G ℓ) *ᵥ m = m := by
  rw [isLinearUnbiasedWeights_iff]
  refine ⟨fun h m ↦ by rw [h, Matrix.one_mulVec], fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using
    congr_fun (h (Pi.single j 1)) i

/-- Under `IsLinearUnbiasedWeights G A` and zero-mean errors, $\mathbb{E}[\hat{\mathbf{x}}] =
\mathbb{E}[\mathbf{x}]$ for every integrable random state $\mathbf{x}$. -/
theorem vecMean_linearFusionEstimator_eq_of_isLinearUnbiasedWeights [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)] {μ : Measure Ω}
    {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A)
    {x : Ω → ι → ℝ} {e : ∀ ℓ, Ω → n ℓ → ℝ} (hx : ∀ i, Integrable (fun ω ↦ x ω i) μ)
    (he : ∀ ℓ j, Integrable (fun ω ↦ e ℓ ω j) μ) (he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0) :
    vecMean μ (fun ω ↦ linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) =
      vecMean μ x := by
  rw [vecMean_linearFusionEstimator_mvlueObservation G A hx he he_mean,
    (isLinearUnbiasedWeights_iff G A).mp hA, Matrix.one_mulVec]

/-- On a probability space, universal unbiasedness across all integrable state random vectors is
equivalent to `IsLinearUnbiasedWeights G A`. -/
theorem isLinearUnbiasedWeights_iff_forall_vecMean_eq [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) {e : ∀ ℓ, Ω → n ℓ → ℝ}
    (he : ∀ ℓ j, Integrable (fun ω ↦ e ℓ ω j) μ) (he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0) :
    IsLinearUnbiasedWeights G A ↔ ∀ x : Ω → ι → ℝ, (∀ i, Integrable (fun ω ↦ x ω i) μ) →
      vecMean μ (fun ω ↦ linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) =
        vecMean μ x := by
  refine ⟨fun hA x hx ↦ vecMean_linearFusionEstimator_eq_of_isLinearUnbiasedWeights
    hA hx he he_mean, fun hunb ↦ (isLinearUnbiasedWeights_iff_forall_mulVec G A).mpr fun m ↦ ?_⟩
  have hm : ∀ i, Integrable (fun _ : Ω ↦ m i) μ := fun i ↦ integrable_const (m i)
  have hspec := hunb (fun _ ↦ m) hm
  rwa [vecMean_linearFusionEstimator_mvlueObservation G A hm he he_mean, vecMean_const] at hspec
end ObservationModel

/-! ### Estimation error decomposition, error covariance, and trace risk -/

section ErrorCovariance

private lemma isVecUncorrelated_finset_sum_right {Ω ι κ α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {Z : α → Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (s : Finset α)
    (hZ : ∀ a ∈ s, ∀ j, MemLp (fun ω ↦ Z a ω j) 2 μ)
    (hunc : ∀ a ∈ s, IsVecUncorrelated μ X (Z a)) :
    IsVecUncorrelated μ X (fun ω ↦ ∑ a ∈ s, Z a ω) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    intro i j; rw [show (fun ω ↦ (∑ a ∈ (∅ : Finset α), Z a ω) j) = 0 from funext fun _ ↦ by simp]
    exact covariance_zero_right
  | cons a t _ ih =>
    have ha := hZ a (Finset.mem_cons_self a t)
    have ht := fun b hb ↦ hZ b (Finset.mem_cons_of_mem hb)
    have hsum_lp : ∀ j, MemLp (fun ω ↦ (∑ b ∈ t, Z b ω) j) 2 μ := fun j ↦ by
      simpa only [Finset.sum_apply] using memLp_finsetSum t fun b hb ↦ ht b hb j
    simpa only [Finset.sum_cons] using isVecUncorrelated_add_right hX ha hsum_lp
      (hunc a (Finset.mem_cons_self a t)) (ih ht fun b hb ↦ hunc b (Finset.mem_cons_of_mem hb))

private lemma vecCov_finset_sum_of_pairwise {Ω ι α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : α → Ω → ι → ℝ} (s : Finset α)
    (hZ : ∀ a ∈ s, ∀ i, MemLp (fun ω ↦ Z a ω i) 2 μ)
    (hunc : (s : Set α).Pairwise fun a b ↦ IsVecUncorrelated μ (Z a) (Z b)) :
    vecCov μ (fun ω ↦ ∑ a ∈ s, Z a ω) = ∑ a ∈ s, vecCov μ (Z a) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    rw [show (fun ω ↦ ∑ a ∈ (∅ : Finset α), Z a ω) = 0 from funext fun _ ↦ Finset.sum_empty,
      Finset.sum_empty, vecCov_zero]
  | cons a t hat ih =>
    have ha := hZ a (Finset.mem_cons_self a t)
    have ht := fun b hb ↦ hZ b (Finset.mem_cons_of_mem hb)
    have hsum_lp : ∀ i, MemLp (fun ω ↦ (∑ b ∈ t, Z b ω) i) 2 μ := fun i ↦ by
      simpa only [Finset.sum_apply] using memLp_finsetSum t fun b hb ↦ ht b hb i
    have hunc_at := isVecUncorrelated_finset_sum_right ha t ht fun b hb ↦
      hunc (Finset.mem_cons_self a t) (Finset.mem_cons_of_mem hb) (fun hab ↦ hat (hab ▸ hb))
    simp only [Finset.sum_cons, vecCov_add_of_isVecUncorrelated ha hsum_lp hunc_at,
      ih ht (hunc.mono fun _ hx ↦ Finset.mem_cons_of_mem hx)]

/-- Under zero-mean square-integrable errors, `vecCov` equals the second-moment matrix and
`IsVecUncorrelated` is equivalent to vanishing cross-second-moment matrix. -/
theorem vecCov_eq_secondMoment_and_isVecUncorrelated_iff {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {e₁ : Ω → ι₁ → ℝ} {e₂ : Ω → ι₂ → ℝ}
    (he₁ : ∀ i, MemLp (fun ω ↦ e₁ ω i) 2 μ) (he₂ : ∀ j, MemLp (fun ω ↦ e₂ ω j) 2 μ)
    (hm₁ : vecMean μ e₁ = 0) :
    vecCov μ e₁ = Matrix.of (fun i k ↦ ∫ ω, e₁ ω i * e₁ ω k ∂μ) ∧
      (IsVecUncorrelated μ e₁ e₂ ↔ Matrix.of (fun i j ↦ ∫ ω, e₁ ω i * e₂ ω j ∂μ) = 0) := by
  have h0 : ∀ i, ∫ ω, e₁ ω i ∂μ = 0 := fun i ↦ by simpa [vecMean_apply] using congr_fun hm₁ i
  refine ⟨Matrix.ext fun i k ↦ ?_, ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h i j ↦ ?_⟩⟩
  · have hc := covariance_eq_sub (he₁ i) (he₁ k)
    simp only [vecCov_apply, Matrix.of_apply, Pi.mul_apply] at hc ⊢
    linarith [hc, mul_eq_zero_of_left (h0 i) (∫ ω, e₁ ω k ∂μ)]
  · have hc := covariance_eq_sub (he₁ i) (he₂ j)
    have hij := h i j
    simp only [Matrix.of_apply, Matrix.zero_apply, Pi.mul_apply] at hc ⊢
    linarith [hc, hij, mul_eq_zero_of_left (h0 i) (∫ ω, e₂ ω j ∂μ)]
  · have hc := covariance_eq_sub (he₁ i) (he₂ j)
    have hij : ∫ ω, e₁ ω i * e₂ ω j ∂μ = 0 := by
      simpa [Matrix.of_apply] using congr_fun (congr_fun h i) j
    simp only [Pi.mul_apply] at hc
    linarith [hc, hij, mul_eq_zero_of_left (h0 i) (∫ ω, e₂ ω j ∂μ)]

variable {Ω ι κ : Type*} {n : κ → Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [∀ ℓ, Fintype (n ℓ)]

/-- Pointwise unbiased error decomposition $\mathbf{x}(\omega) - \hat{\mathbf{x}}(\omega) =
\sum_\ell \mathbf{A}_\ell (\mathbf{G}_\ell \mathbf{x}(\omega) - \hat{\mathbf{x}}_\ell(\omega))$. -/
theorem sub_linearFusionEstimator_mvlueObservation_eq_sum {G : ∀ ℓ, Matrix (n ℓ) ι ℝ}
    {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A)
    (x : Ω → ι → ℝ) (e : ∀ ℓ, Ω → n ℓ → ℝ) (ω : Ω) :
    x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω) =
      ∑ ℓ, A ℓ *ᵥ (G ℓ *ᵥ x ω - mvlueObservation G x e ℓ ω) := by
  have hx : x ω = ∑ ℓ, A ℓ *ᵥ (G ℓ *ᵥ x ω) := by
    conv_lhs =>
      rw [← Matrix.one_mulVec (x ω), ← (isLinearUnbiasedWeights_iff G A).mp hA, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (Matrix.mulVec_mulVec (x ω) (A ℓ) (G ℓ)).symm
  conv_lhs => rw [hx]
  rw [linearFusionEstimator_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ℓ _ ↦ (Matrix.mulVec_sub (A ℓ) _ _).symm

/-- Complete cancellation of $\mathbf{x}(\omega)$ from the unbiased estimation error:
$\mathbf{x}(\omega) - \hat{\mathbf{x}}(\omega) =
-\sum_\ell \mathbf{A}_\ell \mathbf{e}_\ell(\omega)$. -/
theorem sub_linearFusionEstimator_mvlueObservation_eq_neg_sum {G : ∀ ℓ, Matrix (n ℓ) ι ℝ}
    {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A)
    (x : Ω → ι → ℝ) (e : ∀ ℓ, Ω → n ℓ → ℝ) (ω : Ω) :
    x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω) =
      -∑ ℓ, A ℓ *ᵥ e ℓ ω := by
  rw [sub_linearFusionEstimator_mvlueObservation_eq_sum hA x e ω, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [mvlueObservation_def, sub_add_cancel_left, Matrix.mulVec_neg]

private lemma memLp_mvlueError [MeasurableSpace Ω] {μ : Measure Ω} {G : ∀ ℓ, Matrix (n ℓ) ι ℝ}
    {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A) (x : Ω → ι → ℝ)
    {e : ∀ ℓ, Ω → n ℓ → ℝ} (he_lp : ∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ) (i : ι) :
    MemLp (fun ω ↦ (x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) i) 2 μ := by
  rw [show (fun ω ↦ (x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) i) =
    fun ω ↦ -∑ ℓ, (A ℓ *ᵥ e ℓ ω) i from funext fun ω ↦ by
      simpa only [Pi.neg_apply, Finset.sum_apply] using
        congr_fun (sub_linearFusionEstimator_mvlueObservation_eq_neg_sum hA x e ω) i]
  exact (memLp_finsetSum Finset.univ fun ℓ _ ↦ memLp_mulVec (A ℓ) (he_lp ℓ) i).neg

/-- Under `IsLinearUnbiasedWeights G A` and zero-mean integrable errors, the estimation error
$\widetilde{\mathbf{x}} = \mathbf{x} - \hat{\mathbf{x}}$ has zero mean. -/
theorem vecMean_mvlueError_eq_zero [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {A : ∀ ℓ, Matrix ι (n ℓ) ℝ} (hA : IsLinearUnbiasedWeights G A)
    (x : Ω → ι → ℝ) {e : ∀ ℓ, Ω → n ℓ → ℝ} (he : ∀ ℓ j, Integrable (fun ω ↦ e ℓ ω j) μ)
    (he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0) :
    vecMean μ (fun ω ↦ x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) = 0 := by
  rw [show (fun ω ↦ x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) =
    fun ω ↦ -linearFusionEstimator A (fun ℓ ↦ e ℓ ω) from funext fun ω ↦ by
      rw [sub_linearFusionEstimator_mvlueObservation_eq_neg_sum hA x e ω]
      exact congr_arg Neg.neg (linearFusionEstimator_def A _).symm,
    vecMean_neg, vecMean_linearFusionEstimator A he]
  ext i; simp [linearFusionEstimator_apply, he_mean]

/-- Covariance matrix of the unbiased fusion error under pairwise uncorrelated errors:
$\mathrm{Cov}(\mathbf{x} - \hat{\mathbf{x}}) =
\sum_\ell \mathbf{A}_\ell \mathbf{P}_\ell \mathbf{A}_\ell^\top$. -/
theorem vecCov_mvlueError_eq [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} {A : ∀ ℓ, Matrix ι (n ℓ) ℝ}
    (hA : IsLinearUnbiasedWeights G A) (x : Ω → ι → ℝ) {e : ∀ ℓ, Ω → n ℓ → ℝ}
    (he_lp : ∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ) (he_cov : ∀ ℓ, vecCov μ (e ℓ) = P ℓ)
    (he_uncorr : Pairwise fun ℓ ℓ' ↦ IsVecUncorrelated μ (e ℓ) (e ℓ')) :
    vecCov μ (fun ω ↦ x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) =
      mvlueErrorCovFormula P A := by
  have hneg : vecCov μ (fun ω ↦ -(∑ ℓ, A ℓ *ᵥ e ℓ ω)) = vecCov μ (fun ω ↦ ∑ ℓ, A ℓ *ᵥ e ℓ ω) :=
    Matrix.ext fun i j ↦ by
      simp [vecCov_apply, covariance_fun_neg_left, covariance_fun_neg_right]
  rw [funext (sub_linearFusionEstimator_mvlueObservation_eq_neg_sum hA x e), hneg,
    vecCov_finset_sum_of_pairwise Finset.univ (fun ℓ _ i ↦ memLp_mulVec (A ℓ) (he_lp ℓ) i)
      (fun ℓ _ ℓ' _ hne ↦ isVecUncorrelated_mulVec_right (fun i ↦ memLp_mulVec (A ℓ) (he_lp ℓ) i)
        (he_lp ℓ') (isVecUncorrelated_mulVec_left (he_lp ℓ) (he_lp ℓ') (he_uncorr hne) (A ℓ))
        (A ℓ')), mvlueErrorCovFormula_def]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [vecCov_mulVec (A ℓ) (he_lp ℓ), he_cov ℓ]

/-- Second-moment matrix identity $\mathbb{E}[\widetilde{\mathbf{x}} \widetilde{\mathbf{x}}^\top] =
\sum_\ell \mathbf{A}_\ell \mathbf{P}_\ell \mathbf{A}_\ell^\top$ for the unbiased fusion error. -/
theorem secondMoment_mvlueError_eq [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} {A : ∀ ℓ, Matrix ι (n ℓ) ℝ}
    (hA : IsLinearUnbiasedWeights G A) (x : Ω → ι → ℝ) {e : ∀ ℓ, Ω → n ℓ → ℝ}
    (he_lp : ∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ) (he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0)
    (he_cov : ∀ ℓ, vecCov μ (e ℓ) = P ℓ)
    (he_uncorr : Pairwise fun ℓ ℓ' ↦ IsVecUncorrelated μ (e ℓ) (e ℓ')) :
    Matrix.of (fun i j ↦ ∫ ω,
      (x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) i *
      (x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)) j ∂μ) =
      mvlueErrorCovFormula P A := by
  have hxT_lp := memLp_mvlueError hA x he_lp
  have hxT_mean :=
    vecMean_mvlueError_eq_zero hA x (fun ℓ j ↦ (he_lp ℓ j).integrable one_le_two) he_mean
  rw [← (vecCov_eq_secondMoment_and_isVecUncorrelated_iff hxT_lp hxT_lp hxT_mean).1,
    vecCov_mvlueError_eq hA x he_lp he_cov he_uncorr]

/-- Expected squared Euclidean estimation error equals the trace risk objective $J(\mathbf{A})$. -/
theorem integral_sq_norm_mvlueError_eq [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ∀ ℓ, Matrix (n ℓ) ι ℝ} {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} {A : ∀ ℓ, Matrix ι (n ℓ) ℝ}
    (hA : IsLinearUnbiasedWeights G A) (x : Ω → ι → ℝ) {e : ∀ ℓ, Ω → n ℓ → ℝ}
    (he_lp : ∀ ℓ j, MemLp (fun ω ↦ e ℓ ω j) 2 μ) (he_mean : ∀ ℓ, vecMean μ (e ℓ) = 0)
    (he_cov : ∀ ℓ, vecCov μ (e ℓ) = P ℓ)
    (he_uncorr : Pairwise fun ℓ ℓ' ↦ IsVecUncorrelated μ (e ℓ) (e ℓ')) :
    ∫ ω, (∑ i, ((x ω - linearFusionEstimator A
      (fun ℓ ↦ mvlueObservation G x e ℓ ω)) i) ^ 2) ∂μ = mvlueTraceObjective P A := by
  set xTilde : Ω → ι → ℝ :=
    fun ω ↦ x ω - linearFusionEstimator A (fun ℓ ↦ mvlueObservation G x e ℓ ω)
  have hxT_mean :=
    vecMean_mvlueError_eq_zero hA x (fun ℓ j ↦ (he_lp ℓ j).integrable one_le_two) he_mean
  rw [show (fun ω ↦ ∑ i, (xTilde ω i) ^ 2) = fun ω ↦ xTilde ω ⬝ᵥ xTilde ω from
      funext fun _ ↦ by simp [dotProduct, sq],
    integral_dotProduct_self_eq_vecMean_add_trace_vecCov (memLp_mvlueError hA x he_lp), hxT_mean,
    zero_dotProduct, zero_add, vecCov_mvlueError_eq hA x he_lp he_cov he_uncorr,
    mvlueTraceObjective_def]
end ErrorCovariance

/-! ### Constrained Lagrangian, stationary condition, and block KKT matrix system -/

section LagrangianAndKKT
variable {ι κ : Type*} {n : κ → Type*}

/-- First-order Lagrangian stationarity condition
$\mathbf{A}_\ell \mathbf{P}_\ell + \frac{1}{2} \mathbf{\Lambda} \mathbf{G}_\ell^\top = \mathbf{0}$.
-/
def IsMvlueStationary [Fintype ι] [∀ ℓ, Fintype (n ℓ)] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) : Prop :=
  ∀ ℓ : κ, A ℓ * P ℓ + (1 / 2 : ℝ) • (Λ * (G ℓ)ᵀ) = 0

/-- Definitional characterization of `IsMvlueStationary`. -/
@[simp, grind =]
lemma isMvlueStationary_iff [Fintype ι] [∀ ℓ, Fintype (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ)
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) :
    IsMvlueStationary G P A Λ ↔ ∀ ℓ : κ, A ℓ * P ℓ + (1 / 2 : ℝ) • (Λ * (G ℓ)ᵀ) = 0 := by rfl

section StationarityDerivative
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)]

/-- Constrained Lagrangian $\mathcal{L}(\mathbf{A}, \mathbf{\Lambda}) = J(\mathbf{A}) +
\sum_j \bm{\lambda}_j^\top (\sum_\ell \mathbf{A}_\ell \mathbf{G}_\ell - \mathbf{I}) \mathbf{e}_j$.
-/
def mvlueLagrangian (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ)
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) : ℝ :=
  mvlueTraceObjective P A +
    ∑ j : ι, dotProduct (fun i ↦ Λ i j) ((∑ ℓ, A ℓ * G ℓ - 1) *ᵥ Pi.single j 1)

/-- Definitional unfolding of `mvlueLagrangian`. -/
lemma mvlueLagrangian_def (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ)
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) : mvlueLagrangian G P A Λ =
      mvlueTraceObjective P A +
        ∑ j : ι, dotProduct (fun i ↦ Λ i j) ((∑ ℓ, A ℓ * G ℓ - 1) *ᵥ Pi.single j 1) := by rfl

/-- Trace-pairing reformulation $\mathcal{L}(\mathbf{A}, \mathbf{\Lambda}) = J(\mathbf{A}) +
\mathrm{tr}(\mathbf{\Lambda}^\top (\sum_\ell \mathbf{A}_\ell \mathbf{G}_\ell - \mathbf{I}))$. -/
theorem mvlueLagrangian_eq_add_trace (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ)
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) :
    mvlueLagrangian G P A Λ = mvlueTraceObjective P A + (Λᵀ * (∑ ℓ, A ℓ * G ℓ - 1)).trace := by
  rw [mvlueLagrangian_def]; congr 1
  simp [dotProduct, Matrix.trace, Matrix.mul_apply]

private lemma mvlueLagrangian_line_expansion (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hPsymm : ∀ ℓ, (P ℓ).IsSymm)
    (A H : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) (t : ℝ) :
    mvlueLagrangian G P (fun ℓ ↦ A ℓ + t • H ℓ) Λ = mvlueLagrangian G P A Λ +
      t * (2 * ∑ ℓ, ((A ℓ * P ℓ + (1 / 2 : ℝ) • (Λ * (G ℓ)ᵀ)) * (H ℓ)ᵀ).trace) +
      t ^ 2 * mvlueTraceObjective P H := by
  have hJ : ∀ ℓ, ((A ℓ + t • H ℓ) * P ℓ * (A ℓ + t • H ℓ)ᵀ).trace =
      (A ℓ * P ℓ * (A ℓ)ᵀ).trace + 2 * t * (A ℓ * P ℓ * (H ℓ)ᵀ).trace +
        t ^ 2 * (H ℓ * P ℓ * (H ℓ)ᵀ).trace := fun ℓ ↦ by
    have htr : (H ℓ * P ℓ * (A ℓ)ᵀ).trace = (A ℓ * P ℓ * (H ℓ)ᵀ).trace := by
      rw [← Matrix.trace_transpose (H ℓ * P ℓ * (A ℓ)ᵀ), Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, (hPsymm ℓ).eq, Matrix.mul_assoc]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr]; ring
  have hC : (Λᵀ * (∑ ℓ, (A ℓ + t • H ℓ) * G ℓ - 1)).trace =
      (Λᵀ * (∑ ℓ, A ℓ * G ℓ - 1)).trace + t * ∑ ℓ, (Λ * (G ℓ)ᵀ * (H ℓ)ᵀ).trace := by
    have hsplit : (∑ ℓ, (A ℓ + t • H ℓ) * G ℓ - 1) =
        (∑ ℓ, A ℓ * G ℓ - 1) + t • ∑ ℓ, H ℓ * G ℓ := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum]; abel
    rw [hsplit, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]; congr 2
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Matrix.trace_transpose (Λᵀ * (H ℓ * G ℓ)), Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.trace_mul_comm ((G ℓ)ᵀ * (H ℓ)ᵀ) Λ, ← Matrix.mul_assoc]
  rw [mvlueLagrangian_eq_add_trace, mvlueLagrangian_eq_add_trace, hC]
  simp only [mvlueTraceObjective_apply]; simp_rw [hJ]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring

/-- First-order directional derivative of `mvlueLagrangian` along perturbation `H` when all `P ℓ`
are symmetric. -/
theorem hasDerivAt_mvlueLagrangian (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hPsymm : ∀ ℓ, (P ℓ).IsSymm) (A H : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ mvlueLagrangian G P (fun ℓ ↦ A ℓ + t • H ℓ) Λ)
      (2 * ∑ ℓ, ((A ℓ * P ℓ + (1 / 2 : ℝ) • (Λ * (G ℓ)ᵀ)) * (H ℓ)ᵀ).trace) 0 := by
  set g := 2 * ∑ ℓ, ((A ℓ * P ℓ + (1 / 2 : ℝ) • (Λ * (G ℓ)ᵀ)) * (H ℓ)ᵀ).trace
  rw [show (fun t : ℝ ↦ mvlueLagrangian G P (fun ℓ ↦ A ℓ + t • H ℓ) Λ) =
      fun t : ℝ ↦ (mvlueLagrangian G P A Λ + t * g) + (t * t) * mvlueTraceObjective P H from
    funext fun t ↦ by simpa [sq, g] using mvlueLagrangian_line_expansion G hPsymm A H Λ t]
  have h1 := (hasDerivAt_const (0 : ℝ) (mvlueLagrangian G P A Λ)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const g)
  have h2 := ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).mul_const
    (mvlueTraceObjective P H)
  simpa using h1.fun_add h2

/-- Under symmetric `P ℓ`, all directional derivatives of `mvlueLagrangian` with respect to `A`
vanish iff `IsMvlueStationary G P A Λ` holds. -/
theorem isMvlueStationary_iff_forall_deriv_eq_zero (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hPsymm : ∀ ℓ, (P ℓ).IsSymm)
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) :
    IsMvlueStationary G P A Λ ↔ ∀ H : ∀ ℓ, Matrix ι (n ℓ) ℝ,
      deriv (fun t : ℝ ↦ mvlueLagrangian G P (fun ℓ ↦ A ℓ + t • H ℓ) Λ) 0 = 0 := by
  classical
  refine ⟨fun hstat H ↦ ?_, fun hderiv ℓ₀ ↦ ?_⟩
  · rw [(hasDerivAt_mvlueLagrangian G hPsymm A H Λ).deriv]
    simp_rw [(isMvlueStationary_iff G P A Λ).mp hstat]; simp
  · set M : Matrix ι (n ℓ₀) ℝ := A ℓ₀ * P ℓ₀ + (1 / 2 : ℝ) • (Λ * (G ℓ₀)ᵀ)
    let H : ∀ ℓ, Matrix ι (n ℓ) ℝ := fun ℓ ↦ if h : ℓ = ℓ₀ then h ▸ M else 0
    have h0 := hderiv H
    rw [(hasDerivAt_mvlueLagrangian G hPsymm A H Λ).deriv,
      Finset.sum_eq_single ℓ₀ (fun ℓ _ hne ↦ by simp [H, hne])
        (fun habs ↦ False.elim (habs (Finset.mem_univ ℓ₀)))] at h0
    simp only [H, ↓reduceDIte, mul_eq_zero] at h0
    have htr : (M * Mᴴ).trace = 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact h0.resolve_left (by norm_num)
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp htr
end StationarityDerivative

/-- Block-diagonal error covariance matrix $\mathbf{\Sigma} = \mathrm{diag}(\mathbf{P}_1, \dots,
\mathbf{P}_L)$ on `Σ ℓ : κ, n ℓ`. -/
def mvlueBlockSigma [DecidableEq κ] (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) :
    Matrix (Σ ℓ, n ℓ) (Σ ℓ, n ℓ) ℝ := Matrix.blockDiagonal' P

/-- Definitional unfolding of `mvlueBlockSigma`. -/
lemma mvlueBlockSigma_def [DecidableEq κ] (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) :
    mvlueBlockSigma P = Matrix.blockDiagonal' P := by rfl

/-- Vertically stacked transposed weight matrix $\overline{\mathbf{A}} =
[\mathbf{A}_1,\dots,\mathbf{A}_L]^\top$. -/
def mvlueStackedAT (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) : Matrix (Σ ℓ, n ℓ) ι ℝ :=
  Matrix.of fun p i ↦ A p.1 i p.2

/-- Definitional unfolding of `mvlueStackedAT`. -/
lemma mvlueStackedAT_def (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) :
    mvlueStackedAT A = Matrix.of fun p i ↦ A p.1 i p.2 := by rfl

/-- Entry evaluation of `mvlueStackedAT`. -/
@[simp, grind =]
lemma mvlueStackedAT_apply (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (p : Σ ℓ, n ℓ) (i : ι) :
    mvlueStackedAT A p i = A p.1 i p.2 := by rfl

/-- Vertically stacked observation operator $\overline{\mathbf{G}} =
[\mathbf{G}_1^\top,\dots,\mathbf{G}_L^\top]^\top$. -/
def mvlueStackedG (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) : Matrix (Σ ℓ, n ℓ) ι ℝ :=
  Matrix.of fun p i ↦ G p.1 p.2 i

/-- Definitional unfolding of `mvlueStackedG`. -/
lemma mvlueStackedG_def (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) :
    mvlueStackedG G = Matrix.of fun p i ↦ G p.1 p.2 i := by rfl

/-- Entry evaluation of `mvlueStackedG`. -/
@[simp, grind =]
lemma mvlueStackedG_apply (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (p : Σ ℓ, n ℓ) (i : ι) :
    mvlueStackedG G p i = G p.1 p.2 i := by rfl

/-- Saddle-point KKT block matrix $\begin{pmatrix} \mathbf{\Sigma} & \overline{\mathbf{G}} \\
\overline{\mathbf{G}}^\top & \mathbf{0} \end{pmatrix}$. -/
def mvlueKKTMatrix [DecidableEq κ] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) :
    Matrix ((Σ ℓ, n ℓ) ⊕ ι) ((Σ ℓ, n ℓ) ⊕ ι) ℝ :=
  Matrix.fromBlocks (mvlueBlockSigma P) (mvlueStackedG G) (mvlueStackedG G)ᵀ 0

/-- Definitional unfolding of `mvlueKKTMatrix`. -/
lemma mvlueKKTMatrix_def [DecidableEq κ] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) : mvlueKKTMatrix G P =
      Matrix.fromBlocks (mvlueBlockSigma P) (mvlueStackedG G) (mvlueStackedG G)ᵀ 0 := by rfl

/-- Block inner product $\overline{\mathbf{G}}^\top \overline{\mathbf{A}} =
(\sum_\ell \mathbf{A}_\ell \mathbf{G}_\ell)^\top$. -/
theorem transpose_mvlueStackedG_mul_mvlueStackedAT [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) :
    (mvlueStackedG G)ᵀ * mvlueStackedAT A = (∑ ℓ, A ℓ * G ℓ)ᵀ := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, mvlueStackedG_apply,
    mvlueStackedAT_apply, Fintype.sum_sigma, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Equivalence of stationarity plus unbiasedness with the KKT block equation under symmetric
`P ℓ`. -/
theorem mvlueKKT_block_eq_iff [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [∀ ℓ, Fintype (n ℓ)] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hPsymm : ∀ ℓ, (P ℓ).IsSymm) (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) :
    (IsMvlueStationary G P A Λ ∧ IsLinearUnbiasedWeights G A) ↔
      mvlueKKTMatrix G P * Matrix.of (Sum.elim (mvlueStackedAT A) ((1 / 2 : ℝ) • Λᵀ)) =
        Matrix.of (Sum.elim 0 (1 : Matrix ι ι ℝ)) := by
  have hprod : mvlueKKTMatrix G P * Matrix.of (Sum.elim (mvlueStackedAT A) ((1 / 2 : ℝ) • Λᵀ)) =
      Matrix.of (Sum.elim (mvlueBlockSigma P * mvlueStackedAT A +
        mvlueStackedG G * ((1 / 2 : ℝ) • Λᵀ)) ((mvlueStackedG G)ᵀ * mvlueStackedAT A)) := by
    ext r j; cases r with
    | inl p =>
      simp only [mvlueKKTMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]; rfl
    | inr i =>
      simp only [mvlueKKTMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]; rfl
  have hentry : ∀ ℓ k i, (mvlueBlockSigma P * mvlueStackedAT A +
      mvlueStackedG G * ((1 / 2 : ℝ) • Λᵀ)) ⟨ℓ, k⟩ i =
      (A ℓ * P ℓ + (1 / 2 : ℝ) • (Λ * (G ℓ)ᵀ)) i k := fun ℓ k i ↦ by
    simp only [Matrix.add_apply, Matrix.mul_apply, mvlueBlockSigma_def, Fintype.sum_sigma,
      Matrix.blockDiagonal'_apply, mvlueStackedAT_apply, mvlueStackedG_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
      (fun habs ↦ False.elim (habs (Finset.mem_univ ℓ)))]
    simp only [↓reduceDIte, cast_eq, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun k' _ ↦ by
        have hk : P ℓ k k' = P ℓ k' k := congr_fun (congr_fun (hPsymm ℓ).eq k') k
        rw [hk, mul_comm]
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htop : mvlueBlockSigma P * mvlueStackedAT A + mvlueStackedG G * ((1 / 2 : ℝ) • Λᵀ) = 0 ↔
      IsMvlueStationary G P A Λ := by
    rw [isMvlueStationary_iff]
    exact ⟨fun h ℓ ↦ Matrix.ext fun i k ↦ (hentry ℓ k i).symm.trans (congr_arg (· ⟨ℓ, k⟩ i) h),
      fun h ↦ Matrix.ext fun ⟨ℓ, k⟩ i ↦ (hentry ℓ k i).trans (congr_arg (· i k) (h ℓ))⟩
  have hbot : (mvlueStackedG G)ᵀ * mvlueStackedAT A = 1 ↔ IsLinearUnbiasedWeights G A := by
    rw [transpose_mvlueStackedG_mul_mvlueStackedAT, isLinearUnbiasedWeights_iff]
    exact ⟨fun h ↦ by simpa using congr_arg Matrix.transpose h, fun h ↦ by rw [h, transpose_one]⟩
  rw [hprod, ← htop, ← hbot]
  exact ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; rfl, fun h ↦
    ⟨Matrix.ext fun p j ↦ congr_arg (· (Sum.inl p) j) h,
     Matrix.ext fun i j ↦ congr_arg (· (Sum.inr i) j) h⟩⟩

/-- When all `P ℓ` are positive semidefinite, `mvluePrecision G P` is positive semidefinite. -/
theorem posSemidef_mvluePrecision [Finite ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosSemidef) : (mvluePrecision G P).PosSemidef := by
  rw [mvluePrecision_def]
  exact Matrix.posSemidef_sum Finset.univ fun ℓ _ ↦ (hP ℓ).inv.conjTranspose_mul_mul_same (G ℓ)

/-- Under positive definite `P ℓ`, `mvluePrecision G P` is positive definite iff `mvlueStackedG G`
has injective `mulVec`. -/
theorem posDef_mvluePrecision_iff_mulVec_injective [Fintype ι] [Fintype κ] [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosDef) :
    (mvluePrecision G P).PosDef ↔ Function.Injective (mvlueStackedG G).mulVec := by
  have hpsd := posSemidef_mvluePrecision G fun ℓ ↦ (hP ℓ).posSemidef
  refine ⟨fun hPrec u v huv ↦ hPrec.mulVec_injective ?_, fun hinj ↦ ?_⟩
  · have hdiff : ∀ ℓ, G ℓ *ᵥ (u - v) = 0 := fun ℓ ↦ by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact funext fun k ↦ congr_fun huv ⟨ℓ, k⟩
    have hmul : mvluePrecision G P *ᵥ (u - v) = 0 := by
      rw [mvluePrecision_def, Matrix.sum_mulVec]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiff ℓ,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_sub, sub_eq_zero] at hmul
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ (mvluePrecision G P *ᵥ v) =
        ∑ ℓ, star (G ℓ *ᵥ v) ⬝ᵥ ((P ℓ)⁻¹ *ᵥ (G ℓ *ᵥ v)) := by
      rw [mvluePrecision_def, Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by
        simp [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
    rw [hquad]
    have hnotall : ¬ ∀ ℓ, G ℓ *ᵥ v = 0 := fun hall ↦ hv <| hinj <| funext fun ⟨ℓ, k⟩ ↦ by
      simpa [Matrix.mulVec, dotProduct] using congr_fun (hall ℓ) k
    push Not at hnotall; rcases hnotall with ⟨ℓ₀, hℓ₀⟩
    exact Finset.sum_pos'
      (fun ℓ _ ↦ (hP ℓ).inv.posSemidef.dotProduct_mulVec_nonneg (G ℓ *ᵥ v))
      ⟨ℓ₀, Finset.mem_univ ℓ₀, (hP ℓ₀).inv.dotProduct_mulVec_pos hℓ₀⟩

/-- `mvlueOptimalWeights G P` satisfies `IsLinearUnbiasedWeights` whenever `mvluePrecision G P` is
invertible. -/
theorem isLinearUnbiasedWeights_mvlueOptimalWeights_of_isUnit [Fintype ι] [DecidableEq ι]
    [Fintype κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    (P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ) (hPrec : IsUnit (mvluePrecision G P)) :
    IsLinearUnbiasedWeights G (mvlueOptimalWeights G P) := by
  have hsum : (∑ ℓ, mvlueOptimalWeights G P ℓ * G ℓ) =
      mvlueOptimalCov G P * mvluePrecision G P := by
    rw [mvluePrecision_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [mvlueOptimalWeights_def]; simp [Matrix.mul_assoc]
  rw [isLinearUnbiasedWeights_iff, hsum, mvlueOptimalCov_def]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPrec)

/-- Under positive definite `P ℓ`, `mvluePrecision G P` is positive definite iff at least one
unbiased linear weight family exists. -/
theorem posDef_mvluePrecision_iff_exists_unbiased [Finite ι] [DecidableEq ι] [Fintype κ]
    [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)] (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef) :
    (mvluePrecision G P).PosDef ↔ ∃ A, IsLinearUnbiasedWeights G A := by
  cases nonempty_fintype ι
  refine ⟨fun hPrec ↦ ⟨mvlueOptimalWeights G P,
    isLinearUnbiasedWeights_mvlueOptimalWeights_of_isUnit G P hPrec.isUnit⟩, ?_⟩
  rintro ⟨A, hA⟩; rw [posDef_mvluePrecision_iff_mulVec_injective G hP]; intro u v huv
  have hsum : ∀ w : ι → ℝ, w = ∑ ℓ, A ℓ *ᵥ (G ℓ *ᵥ w) := fun w ↦ by
    conv_lhs =>
      rw [← Matrix.one_mulVec w, ← (isLinearUnbiasedWeights_iff G A).mp hA, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (Matrix.mulVec_mulVec w (A ℓ) (G ℓ)).symm
  rw [hsum u, hsum v]
  exact Finset.sum_congr rfl fun ℓ _ ↦ congr_arg (A ℓ *ᵥ ·) (funext fun k ↦ congr_fun huv ⟨ℓ, k⟩)

/-- Block-diagonal inverse identity $\mathbf{\Sigma}^{-1} = \mathrm{diag}(\mathbf{P}_1^{-1}, \dots,
\mathbf{P}_L^{-1})$ when every `P ℓ` is invertible. -/
theorem inv_mvlueBlockSigma [Fintype κ] [DecidableEq κ] [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, IsUnit (P ℓ)) :
    (mvlueBlockSigma P)⁻¹ = mvlueBlockSigma (fun ℓ ↦ (P ℓ)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [mvlueBlockSigma_def, mvlueBlockSigma_def, ← Matrix.blockDiagonal'_mul,
    show (fun ℓ ↦ P ℓ * (P ℓ)⁻¹) = 1 from funext fun ℓ ↦
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hP ℓ)),
    Matrix.blockDiagonal'_one]

/-- Block precision identity $\overline{\mathbf{G}}^\top \mathbf{\Sigma}^{-1} \overline{\mathbf{G}}
= \sum_\ell \mathbf{G}_\ell^\top \mathbf{P}_\ell^{-1} \mathbf{G}_\ell$. -/
theorem transpose_mvlueStackedG_mul_inv_mvlueBlockSigma_mul_mvlueStackedG [Fintype κ]
    [DecidableEq κ] [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, IsUnit (P ℓ)) :
    (mvlueStackedG G)ᵀ * (mvlueBlockSigma P)⁻¹ * mvlueStackedG G = mvluePrecision G P := by
  have hleft : (mvlueStackedG G)ᵀ * (mvlueBlockSigma P)⁻¹ =
      Matrix.of fun i (p : Σ ℓ, n ℓ) ↦ ((G p.1)ᵀ * (P p.1)⁻¹) i p.2 := by
    rw [inv_mvlueBlockSigma hP]; ext i ⟨ℓ, k⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mvlueStackedG_apply, mvlueBlockSigma_def,
      Fintype.sum_sigma, Matrix.blockDiagonal'_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
      (fun habs ↦ False.elim (habs (Finset.mem_univ ℓ)))]; simp
  rw [hleft, mvluePrecision_def]; ext i j
  simp [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]

section BlockInversion
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]

private lemma mvlueKKTMatrix_mul_invFormula (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef)
    (hPrec : (mvluePrecision G P).PosDef) :
    mvlueKKTMatrix G P * Matrix.fromBlocks
      ((mvlueBlockSigma P)⁻¹ - (mvlueBlockSigma P)⁻¹ * mvlueStackedG G *
        mvlueOptimalCov G P * (mvlueStackedG G)ᵀ * (mvlueBlockSigma P)⁻¹)
      ((mvlueBlockSigma P)⁻¹ * mvlueStackedG G * mvlueOptimalCov G P)
      (mvlueOptimalCov G P * (mvlueStackedG G)ᵀ * (mvlueBlockSigma P)⁻¹)
      (-mvlueOptimalCov G P) = 1 := by
  have hSb : mvlueBlockSigma P * (mvlueBlockSigma P)⁻¹ = 1 := by
    rw [inv_mvlueBlockSigma (fun ℓ ↦ (hP ℓ).isUnit), mvlueBlockSigma_def, mvlueBlockSigma_def,
      ← Matrix.blockDiagonal'_mul, show (fun ℓ ↦ P ℓ * (P ℓ)⁻¹) = 1 from funext fun ℓ ↦
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hP ℓ).isUnit),
      Matrix.blockDiagonal'_one]
  have hSC : mvluePrecision G P * mvlueOptimalCov G P = 1 := by
    rw [mvlueOptimalCov_def]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPrec.isUnit)
  have hGSbG := transpose_mvlueStackedG_mul_inv_mvlueBlockSigma_mul_mvlueStackedG G
    fun ℓ ↦ (hP ℓ).isUnit
  rw [mvlueKKTMatrix_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hSb, Matrix.one_mul, sub_add_cancel]
  · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hSb, Matrix.one_mul, add_neg_cancel]
  · simp only [Matrix.zero_mul, add_zero, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mvlueStackedG G)ᵀ, ← Matrix.mul_assoc _ (mvlueStackedG G),
      hGSbG, ← Matrix.mul_assoc (mvluePrecision G P), hSC, Matrix.one_mul, sub_self]
  · simp only [Matrix.zero_mul, add_zero]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGSbG, hSC]

/-- Explicit Schur-complement block matrix inverse of `mvlueKKTMatrix G P`. -/
theorem inv_mvlueKKTMatrix (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosDef) (hPrec : (mvluePrecision G P).PosDef) :
    (mvlueKKTMatrix G P)⁻¹ = Matrix.fromBlocks
      ((mvlueBlockSigma P)⁻¹ - (mvlueBlockSigma P)⁻¹ * mvlueStackedG G *
        mvlueOptimalCov G P * (mvlueStackedG G)ᵀ * (mvlueBlockSigma P)⁻¹)
      ((mvlueBlockSigma P)⁻¹ * mvlueStackedG G * mvlueOptimalCov G P)
      (mvlueOptimalCov G P * (mvlueStackedG G)ᵀ * (mvlueBlockSigma P)⁻¹)
      (-mvlueOptimalCov G P) :=
  Matrix.inv_eq_right_inv (mvlueKKTMatrix_mul_invFormula G hP hPrec)

/-- Block-matrix formula $\overline{\mathbf{A}} = \mathbf{\Sigma}^{-1} \overline{\mathbf{G}}
(\overline{\mathbf{G}}^\top \mathbf{\Sigma}^{-1} \overline{\mathbf{G}})^{-1}$ for the stacked
optimal weight matrices. -/
theorem mvlueStackedAT_mvlueOptimalWeights (G : ∀ ℓ, Matrix (n ℓ) ι ℝ)
    {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ} (hP : ∀ ℓ, (P ℓ).PosDef) :
    mvlueStackedAT (mvlueOptimalWeights G P) = (mvlueBlockSigma P)⁻¹ * mvlueStackedG G *
      ((mvlueStackedG G)ᵀ * (mvlueBlockSigma P)⁻¹ * mvlueStackedG G)⁻¹ := by
  have hunit : ∀ ℓ, IsUnit (P ℓ) := fun ℓ ↦ (hP ℓ).isUnit
  have hCsymm : (mvlueOptimalCov G P).IsSymm := by
    rw [mvlueOptimalCov_def]
    exact (posSemidef_mvluePrecision G fun ℓ ↦ (hP ℓ).posSemidef).inv.isHermitian.isSymm
  rw [transpose_mvlueStackedG_mul_inv_mvlueBlockSigma_mul_mvlueStackedG G hunit,
    ← mvlueOptimalCov_def, inv_mvlueBlockSigma hunit]; ext ⟨ℓ, k⟩ i
  have hentry : mvlueOptimalWeights G P ℓ i k =
      (((P ℓ)⁻¹ * G ℓ) * mvlueOptimalCov G P) k i := by
    change (mvlueOptimalWeights G P ℓ)ᵀ k i = _
    rw [mvlueOptimalWeights_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hP ℓ).inv.isHermitian.isSymm.eq, hCsymm.eq, Matrix.mul_assoc]
  rw [mvlueStackedAT_apply, hentry]
  simp only [Matrix.mul_apply, mvlueBlockSigma_def, Fintype.sum_sigma,
    Matrix.blockDiagonal'_apply, mvlueStackedG_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm])
    (fun habs ↦ False.elim (habs (Finset.mem_univ ℓ)))]; simp

omit [DecidableEq κ] in
/-- Unique solution of the constrained KKT system via block inversion: under positive definite
`P ℓ` and `mvluePrecision G P`, `(A, Λ)` satisfies stationarity and unbiasedness iff
`A = mvlueOptimalWeights G P` and `Λ = (-2 : ℝ) • mvlueOptimalCov G P`. -/
theorem mvlueKKT_solution_iff (G : ∀ ℓ, Matrix (n ℓ) ι ℝ) {P : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℝ}
    (hP : ∀ ℓ, (P ℓ).PosDef) (hPrec : (mvluePrecision G P).PosDef)
    (A : ∀ ℓ, Matrix ι (n ℓ) ℝ) (Λ : Matrix ι ι ℝ) :
    (IsMvlueStationary G P A Λ ∧ IsLinearUnbiasedWeights G A) ↔
      A = mvlueOptimalWeights G P ∧ Λ = (-2 : ℝ) • mvlueOptimalCov G P := by
  classical
  have hPsymm : ∀ ℓ, (P ℓ).IsSymm := fun ℓ ↦ (hP ℓ).isHermitian.isSymm
  have hbwd : IsMvlueStationary G P (mvlueOptimalWeights G P) ((-2 : ℝ) • mvlueOptimalCov G P) ∧
      IsLinearUnbiasedWeights G (mvlueOptimalWeights G P) := by
    refine ⟨(isMvlueStationary_iff G P _ _).mpr fun ℓ ↦ ?_,
      isLinearUnbiasedWeights_mvlueOptimalWeights_of_isUnit G P hPrec.isUnit⟩
    rw [mvlueOptimalWeights_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hP ℓ).isUnit),
      Matrix.mul_one, Matrix.smul_mul, smul_smul]; norm_num
  refine ⟨fun hkkt ↦ ?_, fun ⟨hA, hΛ⟩ ↦ hA ▸ hΛ ▸ hbwd⟩
  have h1 := (mvlueKKT_block_eq_iff G hPsymm A Λ).mp hkkt
  have h2 := (mvlueKKT_block_eq_iff G hPsymm (mvlueOptimalWeights G P)
    ((-2 : ℝ) • mvlueOptimalCov G P)).mp hbwd
  have hKinv_K : (mvlueKKTMatrix G P)⁻¹ * mvlueKKTMatrix G P = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (IsUnit.of_mul_eq_one _ (mvlueKKTMatrix_mul_invFormula G hP hPrec)))
  let lhs := Matrix.of (Sum.elim (mvlueStackedAT A) ((1 / 2 : ℝ) • Λᵀ))
  let rhs := Matrix.of (Sum.elim (mvlueStackedAT (mvlueOptimalWeights G P))
    ((1 / 2 : ℝ) • ((-2 : ℝ) • mvlueOptimalCov G P)ᵀ))
  have heq : lhs = rhs := calc
    lhs = (1 : Matrix ((Σ ℓ, n ℓ) ⊕ ι) ((Σ ℓ, n ℓ) ⊕ ι) ℝ) * lhs := (Matrix.one_mul lhs).symm
    _ = ((mvlueKKTMatrix G P)⁻¹ * mvlueKKTMatrix G P) * lhs := by rw [hKinv_K]
    _ = (mvlueKKTMatrix G P)⁻¹ * (mvlueKKTMatrix G P * lhs) := Matrix.mul_assoc _ _ _
    _ = (mvlueKKTMatrix G P)⁻¹ * (mvlueKKTMatrix G P * rhs) := by rw [h1, h2]
    _ = ((mvlueKKTMatrix G P)⁻¹ * mvlueKKTMatrix G P) * rhs := (Matrix.mul_assoc _ _ _).symm
    _ = (1 : Matrix ((Σ ℓ, n ℓ) ⊕ ι) ((Σ ℓ, n ℓ) ⊕ ι) ℝ) * rhs := by rw [hKinv_K]
    _ = rhs := Matrix.one_mul rhs
  refine ⟨funext fun ℓ ↦ Matrix.ext fun i k ↦ congr_arg (· (Sum.inl ⟨ℓ, k⟩) i) heq, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  have hij : (1 / 2 : ℝ) • Λᵀ j i = (1 / 2 : ℝ) • ((-2 : ℝ) • mvlueOptimalCov G P)ᵀ j i :=
    congr_arg (· (Sum.inr j) i) heq
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply] at hij ⊢
  linarith
end BlockInversion
end LagrangianAndKKT

end Papers.arxiv_2202_02272
