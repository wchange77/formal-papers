module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02777.ParametricUncertainty

import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Stochastic Parametric Uncertainty DD-CS (`arXiv:2408.02777`, Section 7)

This module formalizes the stochastic moment propagation equations in Section 7 (`sec:PUDDCS`) of
Joshua Pilipovsky and Panagiotis Tsiotras, *"DUST: A Framework for Data-Driven Density Steering"*
(`arXiv:2408.02777v1`, `main_revision_v2.tex`) under standard Lean
axioms (the fixed-$\Xi_{0,T}$ correlation counterexample appears in `ParametricUncertaintyErrata`):

1. **Affine feedback control moments** (`eq:controlCovariances`): `vecMean_affineControlLaw`,
   `vecCov_affineControlLaw`, and `vecCrossCov_affineControlLaw`.
2. **Single-step stochastic PU moment propagation** (`eq:PU_dynamics`, `eq:PU_cov_dynamics`):
   `puNextState`, `puNextState_eq_puDynamics2`, `puNextState_sub_meanStep`, `puStepNoiseFamily`,
   `IsPUStepNoiseRealization`, `memLp_puNextState`, `vecMean_puNextState`, `vecCov_puNextState`,
   and `vecCov_puNextState_eq_puCovStep`.
3. **Multi-step stochastic PU trajectory propagation under per-step i.i.d. resampled shocks**:
   `puStochasticStateTraj`, `puStochasticFeedbackInput`, `puTrajNoiseFamily`,
   `IsPUTrajNoiseRealization`, `isPUStepNoiseRealization_puStochasticStateTraj`,
   `memLp_puStochasticStateTraj`, `vecMean_puStochasticStateTraj`, `vecCov_puStochasticStateTraj`,
   `vecMean_puStochasticFeedbackInput`, `vecCov_puStochasticFeedbackInput`, and
   `vecCrossCov_puStochasticStateTraj_feedbackInput`.

## Main declarations

- One-step stochastic dynamics & affine control moments: `puNextState`,
  `puNextState_eq_puDynamics2`, `puNextState_sub_meanStep`, `vecMean_affineControlLaw`,
  `vecCov_affineControlLaw`, `vecCrossCov_affineControlLaw`.
- Single-step noise model & moment propagation: `puStepNoiseFamily`, `IsPUStepNoiseRealization`,
  `memLp_puNextState`, `vecMean_puNextState`, `vecCov_puNextState`,
  `vecCov_puNextState_eq_puCovStep`.
- Multi-step stochastic trajectory & moment propagation: `puStochasticStateTraj`,
  `puStochasticFeedbackInput`, `puTrajNoiseFamily`, `IsPUTrajNoiseRealization`,
  `isPUStepNoiseRealization_puStochasticStateTraj`, `memLp_puStochasticStateTraj`,
  `vecMean_puStochasticStateTraj`, `vecCov_puStochasticStateTraj`,
  `vecMean_puStochasticFeedbackInput`, `vecCov_puStochasticFeedbackInput`,
  `vecCrossCov_puStochasticStateTraj_feedbackInput`.

## Source correspondence

Source paper in `main_revision_v2.tex`:
- `\label{eq:PU_dynamics}`, `\label{eq:PU_dynamics_2}`: `puNextState`,
  `puNextState_eq_puDynamics2`, `puNextState_sub_meanStep`.
- `\label{eq:PU_cov_dynamics}`,
  `\label{eq:controlCovariances}`: `vecMean_affineControlLaw`, `vecCov_affineControlLaw`,
  `vecCrossCov_affineControlLaw`, `puStepNoiseFamily`, `IsPUStepNoiseRealization`,
  `memLp_puNextState`, `vecMean_puNextState`, `vecCov_puNextState`,
  `vecCov_puNextState_eq_puCovStep`, `puStochasticStateTraj`, `puStochasticFeedbackInput`,
  `puTrajNoiseFamily`, `IsPUTrajNoiseRealization`,
  `isPUStepNoiseRealization_puStochasticStateTraj`, `memLp_puStochasticStateTraj`,
  `vecMean_puStochasticStateTraj`, `vecCov_puStochasticStateTraj`,
  `vecMean_puStochasticFeedbackInput`, `vecCov_puStochasticFeedbackInput`,
  `vecCrossCov_puStochasticStateTraj_feedbackInput`, and `exists_puStochastic_fin_two_witness`.

## Formalization Notes

- **Multi-step correlation under fixed $\Xi_{0,T}$ in `eq:PU_dynamics` and
  `eq:PU_cov_dynamics`** (`main_revision_v2.tex`, lines 1530 and 1550–1572): `eq:PU_dynamics`
  evolves all steps $k = 0, \dots, N-1$ with the same offline dataset disturbance realization
  $\Xi_{0,T}$, whereas the recursion `eq:PU_cov_dynamics` holds unconditionally when independent
  fresh realizations $(\Xi^{(k)}, \xi_k)$ are drawn at each step (`vecCov_puStochasticStateTraj`).
  See `Papers.arxiv_2408_02777.puFixedNoise_correlation_erratum_counterexample` in
  `ParametricUncertaintyErrata` for the explicit fixed-$\Xi_{0,T}$ divergence at $k = 2$.
- **Covariance notation typo in `eq:PU_cov_dynamics` derivation** (`main_revision_v2.tex`,
  line 1570): the text writes $\mathbb{E}[\xi_k \xi_j^\top] = \delta_{kj} I_n$ despite using
  general process covariance $\Sigma_\xi$ in the immediately preceding equations (lines 1558–1564);
  the general covariance formula requires $\delta_{kj} \Sigma_\xi$.
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder NNReal

/-! ### 1. One-Step Stochastic PU Dynamics and Affine Feedback Moments -/

section OneStepStochasticPU

/-- One-step stochastic PU-DD-DS dynamics (`eq:PU_dynamics`):
$x_{k+1} = (\hat{A} + \Delta A(\Xi)) x_k + (\hat{B} + \Delta B(\Xi)) u_k + \xi_k$. -/
noncomputable def puNextState {n m T : ℕ} (D : TrajectoryDataset n m T) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (Ξ : Matrix (Fin n) (Fin T) ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  ltiNextState (D.ceEstA + D.puDeltaA Ξ) (D.ceEstB + D.puDeltaB Ξ) x u ξ

/-- Definitional expansion of `puNextState`. -/
theorem puNextState_def {n m T : ℕ} (D : TrajectoryDataset n m T) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (Ξ : Matrix (Fin n) (Fin T) ℝ) (ξ : Fin n → ℝ) :
    puNextState D x u Ξ ξ =
      ltiNextState (D.ceEstA + D.puDeltaA Ξ) (D.ceEstB + D.puDeltaB Ξ) x u ξ := by
  unfold puNextState; rfl

@[simp, grind =]
lemma puNextState_apply {n m T : ℕ} (D : TrajectoryDataset n m T) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (Ξ : Matrix (Fin n) (Fin T) ℝ) (ξ : Fin n → ℝ) (r : Fin n) :
    puNextState D x u Ξ ξ r =
      ((D.ceEstA + D.puDeltaA Ξ) *ᵥ x + (D.ceEstB + D.puDeltaB Ξ) *ᵥ u + ξ) r := by
  simp only [puNextState_def, ltiNextState_apply, Pi.add_apply]

/-- Repaired outer-product form (`eq:PU_dynamics_2`) of `puNextState`. -/
theorem puNextState_eq_puDynamics2 {n m T : ℕ} (D : TrajectoryDataset n m T) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (Ξ : Matrix (Fin n) (Fin T) ℝ) (ξ : Fin n → ℝ) :
    puNextState D x u Ξ ξ =
      ltiNextState
        (D.ceEstA - ∑ i : Fin T, Matrix.vecMulVec (fun r ↦ Ξ r i) (D.puSigma i))
        (D.ceEstB - ∑ i : Fin T, Matrix.vecMulVec (fun r ↦ Ξ r i) (D.puTau i)) x u ξ := by
  simp only [puNextState_def, TrajectoryDataset.puDeltaA_def, TrajectoryDataset.puDeltaB_def,
    sub_eq_add_neg]

/-- Closed-loop deviation decomposition for `puNextState` under affine feedback
`u = affineControlLaw K μ v x` around `meanStep D.ceEstA D.ceEstB μ v`. -/
theorem puNextState_sub_meanStep {n m T : ℕ} (D : TrajectoryDataset n m T)
    (K : Matrix (Fin m) (Fin n) ℝ) (μ x ξ : Fin n → ℝ) (v : Fin m → ℝ)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    puNextState D x (affineControlLaw K μ v x) Ξ ξ - meanStep D.ceEstA D.ceEstB μ v =
      (D.ceEstA + D.ceEstB * K) *ᵥ (x - μ) + ξ -
        ∑ i : Fin T,
          (((D.puSigma i + Kᵀ *ᵥ D.puTau i) ⬝ᵥ (x - μ)) +
            (D.puSigma i ⬝ᵥ μ + D.puTau i ⬝ᵥ v)) • (fun r ↦ Ξ r i) := by
  rw [puNextState_def, ltiNextState_def, affineControlLaw_def, meanStep_def]
  have h1 : (D.ceEstA + D.puDeltaA Ξ) *ᵥ x +
      (D.ceEstB + D.puDeltaB Ξ) *ᵥ (K *ᵥ (x - μ) + v) + ξ -
      (D.ceEstA *ᵥ μ + D.ceEstB *ᵥ v) =
      (D.ceEstA + D.ceEstB * K) *ᵥ (x - μ) + ξ +
        (D.puDeltaA Ξ *ᵥ x + D.puDeltaB Ξ *ᵥ (K *ᵥ (x - μ) + v)) := by
    rw [Matrix.add_mulVec D.ceEstA, Matrix.add_mulVec D.ceEstB, Matrix.mulVec_add D.ceEstB,
      Matrix.mulVec_mulVec (x - μ) D.ceEstB K, Matrix.add_mulVec D.ceEstA (D.ceEstB * K),
      Matrix.mulVec_sub D.ceEstA, Matrix.mulVec_sub (D.ceEstB * K)]
    abel
  rw [h1, D.puDeltaA_mulVec, D.puDeltaB_mulVec, ← neg_add,
    ← sub_eq_add_neg ((D.ceEstA + D.ceEstB * K) *ᵥ (x - μ) + ξ)]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul]
  congr 1
  have hx : D.puSigma i ⬝ᵥ x = D.puSigma i ⬝ᵥ (x - μ) + D.puSigma i ⬝ᵥ μ := by
    rw [← dotProduct_add, sub_add_cancel]
  have hu : D.puTau i ⬝ᵥ (K *ᵥ (x - μ) + v) =
      (Kᵀ *ᵥ D.puTau i) ⬝ᵥ (x - μ) + D.puTau i ⬝ᵥ v := by
    rw [dotProduct_add, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hx, hu, add_dotProduct]
  ring

private lemma indepFun_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hind : f ⟂ᵢ[P] g) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  refine (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr ?_
  have hsq : (fun ω ↦ (f * g) ω ^ 2) = fun ω ↦ f ω ^ 2 * g ω ^ 2 := by
    funext ω; simp [mul_pow]
  rw [hsq]
  exact (hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg)

private lemma moments_of_hasLaw_multivariateGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω))
      (multivariateGaussian (WithLp.toLp 2 μ) S) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ vecMean P X = μ ∧ vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hXi : ∀ i : Fin n, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (S i i).toNNReal) P :=
    fun i ↦
      (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 μ) hS (i := i)).hasLaw.comp
        hLaw
  refine ⟨fun i ↦ (hXi i).memLp (memLp_id_gaussianReal 2),
    funext fun i ↦ by rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j
  rw [vecCov_apply]
  have hcov := hLaw.covariance_fun_comp
    (f := fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
    (g := fun z : EuclideanSpace ℝ (Fin n) ↦ z j) (by fun_prop) (by fun_prop)
  simpa only [covariance_eval_multivariateGaussian hS] using hcov

private lemma isVecUncorrelated_finsetSum_right {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ} {ι' : Type*} (s : Finset ι')
    {Y : ι' → Ω → κ → ℝ} (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 P)
    (hY : ∀ i ∈ s, ∀ c, MemLp (fun ω ↦ Y i ω c) 2 P)
    (hUnc : ∀ i ∈ s, IsVecUncorrelated P X (Y i)) :
    IsVecUncorrelated P X (fun ω ↦ ∑ i ∈ s, Y i ω) := by
  intro r c
  simp_rw [Finset.sum_apply]
  exact (covariance_fun_sum_right' (fun i hi ↦ hY i hi c) (hX r)).trans
    (Finset.sum_eq_zero fun i hi ↦ hUnc i hi r c)

private lemma vecCov_finsetSum_of_pairwise {Ω ι ι' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ι') {Z : ι' → Ω → ι → ℝ}
    (hZ : ∀ i, ∀ r, MemLp (fun ω ↦ Z i ω r) 2 P)
    (hUnc : Pairwise fun i j ↦ IsVecUncorrelated P (Z i) (Z j)) :
    vecCov P (fun ω ↦ ∑ i ∈ s, Z i ω) = ∑ i ∈ s, vecCov P (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    simp only [vecCov_apply, Finset.sum_empty, Pi.zero_apply]
    simp [covariance]
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, Z i ω) = fun ω ↦ Z a ω + ∑ i ∈ s, Z i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    have hLpS : ∀ r, MemLp (fun ω ↦ (∑ i ∈ s, Z i ω) r) 2 P := fun r ↦ by
      have hfun : (fun ω ↦ (∑ i ∈ s, Z i ω) r) = ∑ i ∈ s, fun ω ↦ Z i ω r :=
        funext fun ω ↦ by simp only [Finset.sum_apply]
      rw [hfun]
      exact memLp_finsetSum' s fun i _ ↦ hZ i r
    have hUncS : IsVecUncorrelated P (Z a) (fun ω ↦ ∑ i ∈ s, Z i ω) :=
      isVecUncorrelated_finsetSum_right s (hZ a) (fun i _ ↦ hZ i)
        fun i hi ↦ hUnc (ne_of_mem_of_not_mem hi ha).symm
    rw [hsum, vecCov_add_of_isVecUncorrelated (hZ a) hLpS hUncS, ih, Finset.sum_insert ha]

private lemma iIndep_biSup_of_pairwise_disjoint {Ω ι κ : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ _mΩ) (hind : iIndep m P)
    (S : κ → Set ι) (hS : Pairwise fun a b ↦ Disjoint (S a) (S b)) :
    iIndep (fun a ↦ ⨆ i ∈ S a, m i) P := by
  classical
  rw [iIndep_iff_iIndepSets, iIndepSets_iff]
  intro U t ht
  induction U using Finset.induction_on with
  | empty =>
    have : IsProbabilityMeasure P := hind.iIndepSets'.isProbabilityMeasure
    simp
  | @insert a U ha ih =>
    let TU : Set ι := ⋃ b ∈ U, S b
    have hdisj : Disjoint (S a) TU :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦ hS (ne_of_mem_of_not_mem hb ha).symm
    have hindPair : Indep (⨆ i ∈ S a, m i) (⨆ i ∈ TU, m i) P :=
      indep_iSup_of_disjoint hm hind hdisj
    have haMeas : MeasurableSet[⨆ i ∈ S a, m i] (t a) := ht a (Finset.mem_insert_self a U)
    have hUMeas : MeasurableSet[⨆ i ∈ TU, m i] (⋂ b ∈ U, t b) := by
      refine Finset.measurableSet_biInter U fun b hb ↦ ?_
      have hle : (⨆ i ∈ S b, m i) ≤ ⨆ i ∈ TU, m i :=
        iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Set.mem_biUnion hb hi) le_rfl
      exact hle _ (ht b (Finset.mem_insert_of_mem hb))
    rw [Finset.set_biInter_insert,
      (hindPair.indepSet_of_measurableSet haMeas hUMeas).measure_inter_eq_mul,
      ih (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)), Finset.prod_insert ha]

/-- Mean identity for the affine feedback control `u = affineControlLaw K μ v x`
(`eq:controlCovariances`). -/
theorem vecMean_affineControlLaw {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ)
    {x : Ω → Fin n → ℝ} (hxLp : ∀ r, MemLp (fun ω ↦ x ω r) 2 P) (hxMean : vecMean P x = μ) :
    vecMean P (fun ω ↦ affineControlLaw K μ v (x ω)) = v := by
  have hxInt : ∀ r, Integrable (fun ω ↦ x ω r) P := fun r ↦ (hxLp r).integrable one_le_two
  have hdev : ∀ r, Integrable (fun ω ↦ (x ω - μ) r) P := fun r ↦ (hxInt r).sub (integrable_const _)
  have hlin : ∀ j, Integrable (fun ω ↦ (K *ᵥ (x ω - μ)) j) P :=
    fun j ↦ (memLp_mulVec K (fun r ↦ (hxLp r).sub (memLp_const _)) j).integrable one_le_two
  simp only [affineControlLaw_def]
  rw [vecMean_add (Y := fun _ ↦ v) hlin (fun _ ↦ integrable_const _), vecMean_const,
    vecMean_mulVec K hdev, vecMean_sub (Y := fun _ ↦ μ) hxInt (fun _ ↦ integrable_const _),
    vecMean_const, hxMean, sub_self, Matrix.mulVec_zero, zero_add]

/-- Control covariance identity $\Sigma_u = K \Sigma_x K^\top$ (`eq:controlCovariances`). -/
theorem vecCov_affineControlLaw {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ)
    {x : Ω → Fin n → ℝ} (hxLp : ∀ r, MemLp (fun ω ↦ x ω r) 2 P) :
    vecCov P (fun ω ↦ affineControlLaw K μ v (x ω)) = K * vecCov P x * Kᵀ := by
  have hxInt : ∀ r, Integrable (fun ω ↦ x ω r) P := fun r ↦ (hxLp r).integrable one_le_two
  have hdevLp : ∀ r, MemLp (fun ω ↦ (x ω - μ) r) 2 P := fun r ↦ (hxLp r).sub (memLp_const _)
  have hlinInt : ∀ j, Integrable (fun ω ↦ (K *ᵥ (x ω - μ)) j) P :=
    fun j ↦ (memLp_mulVec K hdevLp j).integrable one_le_two
  simp only [affineControlLaw_def]
  rw [vecCov_add_const hlinInt, vecCov_mulVec K hdevLp, vecCov_sub_const hxInt]

/-- State-control cross-covariance identity $\Sigma_{x, u} = \Sigma_x K^\top$
(`eq:controlCovariances`). -/
theorem vecCrossCov_affineControlLaw {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ)
    {x : Ω → Fin n → ℝ} (hxLp : ∀ r, MemLp (fun ω ↦ x ω r) 2 P) :
    vecCrossCov P x (fun ω ↦ affineControlLaw K μ v (x ω)) = vecCov P x * Kᵀ := by
  have hxInt : ∀ r, Integrable (fun ω ↦ x ω r) P := fun r ↦ (hxLp r).integrable one_le_two
  have hdevLp : ∀ r, MemLp (fun ω ↦ (x ω - μ) r) 2 P := fun r ↦ (hxLp r).sub (memLp_const _)
  have hlinInt : ∀ j, Integrable (fun ω ↦ (K *ᵥ (x ω - μ)) j) P :=
    fun j ↦ (memLp_mulVec K hdevLp j).integrable one_le_two
  ext i j
  rw [vecCrossCov_apply]
  simp_rw [affineControlLaw_def]
  change cov[fun ω ↦ x ω i, fun ω ↦ (K *ᵥ (x ω - μ)) j + v j; P] = (vecCov P x * Kᵀ) i j
  rw [covariance_add_const_right (hlinInt j) (v j)]
  have hmul : (fun ω ↦ (K *ᵥ (x ω - μ)) j) = fun ω ↦ ∑ l : Fin n, K j l * (x ω - μ) l := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hmul, covariance_fun_sum_right (fun l ↦ (hdevLp l).const_mul (K j l)) (hxLp i),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsub : (fun ω ↦ (x ω - μ) l) = fun ω ↦ x ω l - μ l := rfl
  rw [covariance_const_mul_right, hsub, covariance_sub_const_right (hxInt l) (μ l),
    vecCov_apply, Matrix.transpose_apply, mul_comm]

/-- Single-step joint random family `(x, ξ, Ξ_{·,0}, ..., Ξ_{·,T-1})` indexed by
`Option (Option (Fin T))`. -/
noncomputable def puStepNoiseFamily {n T : ℕ} {Ω : Type*} (x : Ω → Fin n → ℝ)
    (Ξ : Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : Ω → Fin n → ℝ) :
    Option (Option (Fin T)) → Ω → EuclideanSpace ℝ (Fin n)
  | none => fun ω ↦ WithLp.toLp 2 (x ω)
  | some none => fun ω ↦ WithLp.toLp 2 (ξ ω)
  | some (some i) => fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ ω r i)

/-- Definitional expansion of `puStepNoiseFamily`. -/
theorem puStepNoiseFamily_def {n T : ℕ} {Ω : Type*} (x : Ω → Fin n → ℝ)
    (Ξ : Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : Ω → Fin n → ℝ) :
    puStepNoiseFamily x Ξ ξ = fun idx ↦ match idx with
      | none => fun ω ↦ WithLp.toLp 2 (x ω)
      | some none => fun ω ↦ WithLp.toLp 2 (ξ ω)
      | some (some i) => fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ ω r i) := by
  unfold puStepNoiseFamily; rfl

@[simp, grind =]
lemma puStepNoiseFamily_none {n T : ℕ} {Ω : Type*} (x : Ω → Fin n → ℝ)
    (Ξ : Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : Ω → Fin n → ℝ) :
    puStepNoiseFamily x Ξ ξ none = fun ω ↦ WithLp.toLp 2 (x ω) := by
  rw [puStepNoiseFamily_def]

@[simp, grind =]
lemma puStepNoiseFamily_some_none {n T : ℕ} {Ω : Type*} (x : Ω → Fin n → ℝ)
    (Ξ : Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : Ω → Fin n → ℝ) :
    puStepNoiseFamily x Ξ ξ (some none) = fun ω ↦ WithLp.toLp 2 (ξ ω) := by
  rw [puStepNoiseFamily_def]

@[simp, grind =]
lemma puStepNoiseFamily_some_some {n T : ℕ} {Ω : Type*} (x : Ω → Fin n → ℝ)
    (Ξ : Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : Ω → Fin n → ℝ) (i : Fin T) :
    puStepNoiseFamily x Ξ ξ (some (some i)) = fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ ω r i) := by
  rw [puStepNoiseFamily_def]

/-- Single-step stochastic PU realization hypothesis: `Pξ.PosSemidef`, `x` is coordinatewise $L^2$
with mean `μ` and covariance `Pk`, `ξ` and each column of `Ξ` have law `multivariateGaussian 0 Pξ`,
and `(x, ξ, Ξ_{·,0}, ..., Ξ_{·,T-1})` are mutually independent. -/
def IsPUStepNoiseRealization {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Fin n → ℝ) (Pk Pξ : Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω)
    (x : Ω → Fin n → ℝ) (Ξ : Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : Ω → Fin n → ℝ) : Prop :=
  Pξ.PosSemidef ∧
    (∀ r : Fin n, MemLp (fun ω ↦ x ω r) 2 P) ∧
    vecMean P x = μ ∧
    vecCov P x = Pk ∧
    HasLaw (fun ω ↦ WithLp.toLp 2 (ξ ω)) (multivariateGaussian 0 Pξ) P ∧
    (∀ i : Fin T,
      HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ ω r i)) (multivariateGaussian 0 Pξ) P) ∧
    iIndepFun (puStepNoiseFamily x Ξ ξ) P

/-- Definitional equivalence for `IsPUStepNoiseRealization`. -/
theorem isPUStepNoiseRealization_def {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Fin n → ℝ) (Pk Pξ : Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω)
    (x : Ω → Fin n → ℝ) (Ξ : Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : Ω → Fin n → ℝ) :
    IsPUStepNoiseRealization μ Pk Pξ P x Ξ ξ ↔
      Pξ.PosSemidef ∧ (∀ r : Fin n, MemLp (fun ω ↦ x ω r) 2 P) ∧
      vecMean P x = μ ∧ vecCov P x = Pk ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 (ξ ω)) (multivariateGaussian 0 Pξ) P ∧
      (∀ i : Fin T,
        HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ ω r i)) (multivariateGaussian 0 Pξ) P) ∧
      iIndepFun (puStepNoiseFamily x Ξ ξ) P := Iff.rfl

@[simp, grind =]
lemma isPUStepNoiseRealization_iff {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Fin n → ℝ} {Pk Pξ : Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    {x : Ω → Fin n → ℝ} {Ξ : Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : Ω → Fin n → ℝ} :
    IsPUStepNoiseRealization μ Pk Pξ P x Ξ ξ ↔
      Pξ.PosSemidef ∧ (∀ r : Fin n, MemLp (fun ω ↦ x ω r) 2 P) ∧
      vecMean P x = μ ∧ vecCov P x = Pk ∧
      HasLaw (fun ω ↦ WithLp.toLp 2 (ξ ω)) (multivariateGaussian 0 Pξ) P ∧
      (∀ i : Fin T,
        HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ ω r i)) (multivariateGaussian 0 Pξ) P) ∧
      iIndepFun (puStepNoiseFamily x Ξ ξ) P := Iff.rfl

private lemma puNextState_moments {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ)
    (Pk Pξ : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) {P : Measure Ω}
    {x : Ω → Fin n → ℝ} {Ξ : Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : Ω → Fin n → ℝ}
    (hReal : IsPUStepNoiseRealization μ Pk Pξ P x Ξ ξ) :
    (∀ r, MemLp (fun ω ↦ puNextState D (x ω) (affineControlLaw K μ v (x ω)) (Ξ ω) (ξ ω) r) 2 P) ∧
      vecMean P (fun ω ↦ puNextState D (x ω) (affineControlLaw K μ v (x ω)) (Ξ ω) (ξ ω)) =
        meanStep D.ceEstA D.ceEstB μ v ∧
      vecCov P (fun ω ↦ puNextState D (x ω) (affineControlLaw K μ v (x ω)) (Ξ ω) (ξ ω)) =
        puFeedbackCovStep D.ceEstA D.ceEstB Pξ D K Pk μ v := by
  classical
  rcases hReal with ⟨hPξ, hxLp, hxMean, hxCov, hξLaw, hΞLaw, hind⟩
  have : IsProbabilityMeasure P := hξLaw.isProbabilityMeasure
  have hξm := moments_of_hasLaw_multivariateGaussian hPξ
    (by simpa only [← WithLp.toLp_zero] using hξLaw)
  have hΞm : ∀ i : Fin T, (∀ r, MemLp (fun ω ↦ Ξ ω r i) 2 P) ∧
      vecMean P (fun ω r ↦ Ξ ω r i) = 0 ∧ vecCov P (fun ω r ↦ Ξ ω r i) = Pξ :=
    fun i ↦ moments_of_hasLaw_multivariateGaussian hPξ
      (by simpa only [← WithLp.toLp_zero] using hΞLaw i)
  have hx_meas : AEMeasurable (fun ω ↦ WithLp.toLp 2 (x ω)) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun r ↦ (hxLp r).aestronglyMeasurable.aemeasurable)
  have hfam_meas : ∀ idx, AEMeasurable (puStepNoiseFamily x Ξ ξ idx) P := by
    rintro (⟨⟩ | ⟨⟨⟩ | i⟩)
    · exact hx_meas
    · exact hξLaw.aemeasurable
    · exact (hΞLaw i).aemeasurable
  let Ak : Matrix (Fin n) (Fin n) ℝ := D.ceEstA + D.ceEstB * K
  let yNext : Ω → Fin n → ℝ :=
    fun ω ↦ puNextState D (x ω) (affineControlLaw K μ v (x ω)) (Ξ ω) (ξ ω)
  let yMean : Fin n → ℝ := meanStep D.ceEstA D.ceEstB μ v
  let s : Fin T → Fin n → ℝ := fun i ↦ D.puSigma i + Kᵀ *ᵥ D.puTau i
  let m : Fin T → ℝ := fun i ↦ D.puSigma i ⬝ᵥ μ + D.puTau i ⬝ᵥ v
  let d : Fin T → Ω → ℝ := fun i ω ↦ s i ⬝ᵥ (x ω - μ)
  let c : Fin T → Ω → ℝ := fun i ω ↦ d i ω + m i
  let Z₀ : Ω → Fin n → ℝ := fun ω ↦ Ak *ᵥ (x ω - μ)
  let ZΔ : Fin T → Ω → Fin n → ℝ := fun i ω ↦ -(c i ω • fun r ↦ Ξ ω r i)
  have hxInt : ∀ r, Integrable (fun ω ↦ x ω r) P := fun r ↦ (hxLp r).integrable one_le_two
  have hdevLp : ∀ r, MemLp (fun ω ↦ (x ω - μ) r) 2 P := fun r ↦ (hxLp r).sub (memLp_const _)
  have hdevInt : ∀ r, Integrable (fun ω ↦ (x ω - μ) r) P :=
    fun r ↦ (hdevLp r).integrable one_le_two
  have hZ₀Lp : ∀ r, MemLp (fun ω ↦ Z₀ ω r) 2 P := memLp_mulVec Ak hdevLp
  have hZ₀Int : ∀ r, Integrable (fun ω ↦ Z₀ ω r) P := fun r ↦ (hZ₀Lp r).integrable one_le_two
  have hdLp : ∀ i, MemLp (d i) 2 P := fun i ↦ by
    have heq : d i = ∑ r : Fin n, fun ω ↦ s i r * (x ω - μ) r := by
      funext ω; simp [d, dotProduct]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun r _ ↦ (hdevLp r).const_mul (s i r)
  have hcLp : ∀ i, MemLp (c i) 2 P := fun i ↦ (hdLp i).add (memLp_const _)
  let gs : Fin T → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (∑ r : Fin n, s i r * (z r - μ r)) + m i
  have hgs_meas : ∀ i, Measurable (gs i) := fun i ↦
    (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).measurable.sub
        measurable_const)).add measurable_const
  have hgs_eq : ∀ i, gs i ∘ puStepNoiseFamily x Ξ ξ none = c i := fun i ↦ by
    funext ω; simp [gs, c, d, dotProduct]
  let gZ₀ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r z ↦ ∑ l : Fin n, Ak r l * (z l - μ l)
  have hgZ₀_meas : ∀ r, Measurable (gZ₀ r) := fun r ↦
    Finset.measurable_sum _ fun l _ ↦ measurable_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) l).measurable.sub measurable_const)
  have hgZ₀_eq : ∀ r, gZ₀ r ∘ puStepNoiseFamily x Ξ ξ none = fun ω ↦ Z₀ ω r := fun r ↦ by
    funext ω; simp [gZ₀, Z₀, Matrix.mulVec, dotProduct]
  have hcoord : ∀ r, Measurable fun z : EuclideanSpace ℝ (Fin n) ↦ z r := fun r ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).measurable
  have hZΔLp : ∀ i r, MemLp (fun ω ↦ ZΔ i ω r) 2 P := fun i r ↦ by
    have hind_c : c i ⟂ᵢ[P] (fun ω ↦ Ξ ω r i) := by
      rw [← hgs_eq i]
      exact (hind.indepFun (by simp : (none : Option (Option (Fin T))) ≠ some (some i))).comp
        (hgs_meas i) (hcoord r)
    change MemLp (fun ω ↦ -(c i ω * Ξ ω r i)) 2 P
    exact (indepFun_memLp_two_mul hind_c (hcLp i) ((hΞm i).1 r)).neg
  have hZΔInt : ∀ i r, Integrable (fun ω ↦ ZΔ i ω r) P :=
    fun i r ↦ (hZΔLp i r).integrable one_le_two
  have hZΔMean : ∀ i, vecMean P (ZΔ i) = 0 := fun i ↦ by
    ext r
    rw [vecMean_apply, Pi.zero_apply]
    have hind_c : c i ⟂ᵢ[P] (fun ω ↦ Ξ ω r i) := by
      rw [← hgs_eq i]
      exact (hind.indepFun (by simp : (none : Option (Option (Fin T))) ≠ some (some i))).comp
        (hgs_meas i) (hcoord r)
    have hmul := hind_c.integral_fun_mul_eq_mul_integral
      (hcLp i).aestronglyMeasurable ((hΞm i).1 r).aestronglyMeasurable
    have hΞ0 : ∫ ω, Ξ ω r i ∂P = 0 := by
      simpa [vecMean_apply] using congrFun (hΞm i).2.1 r
    simp [ZΔ, integral_neg, hmul, hΞ0]
  have hZ₀Mean : vecMean P Z₀ = 0 := by
    have hZ₀_eq : Z₀ = fun ω ↦ Ak *ᵥ (x ω - μ) := rfl
    rw [hZ₀_eq, vecMean_mulVec Ak hdevInt,
      vecMean_sub (Y := fun _ ↦ μ) hxInt (fun _ ↦ integrable_const _), vecMean_const, hxMean,
      sub_self, Matrix.mulVec_zero]
  have hdecomp : ∀ ω, yNext ω = (Z₀ ω + ξ ω + ∑ i : Fin T, ZΔ i ω) + yMean := fun ω ↦ by
    have hs := puNextState_sub_meanStep D K μ (x ω) (ξ ω) v (Ξ ω)
    have hsum : (∑ i : Fin T, ZΔ i ω) =
        -(∑ i : Fin T, (c i ω) • fun r ↦ Ξ ω r i) := by
      simp [ZΔ, Finset.sum_neg_distrib]
    change yNext ω = (Z₀ ω + ξ ω + ∑ i : Fin T, ZΔ i ω) + yMean
    rw [hsum, ← sub_eq_add_neg, ← hs]
    abel
  have hySubLp : ∀ r, MemLp (fun ω ↦ (Z₀ ω + ξ ω + ∑ i : Fin T, ZΔ i ω) r) 2 P := fun r ↦ by
    have hsumLp : MemLp (fun ω ↦ (∑ i : Fin T, ZΔ i ω) r) 2 P := by
      have hfun : (fun ω ↦ (∑ i : Fin T, ZΔ i ω) r) = ∑ i : Fin T, fun ω ↦ ZΔ i ω r :=
        funext fun ω ↦ by simp only [Finset.sum_apply]
      rw [hfun]
      exact memLp_finsetSum' Finset.univ fun i _ ↦ hZΔLp i r
    exact ((hZ₀Lp r).add (hξm.1 r)).add hsumLp
  have hyLp : ∀ r, MemLp (fun ω ↦ yNext ω r) 2 P := fun r ↦ by
    have heq : (fun ω ↦ yNext ω r) = fun ω ↦ (Z₀ ω + ξ ω + ∑ i : Fin T, ZΔ i ω) r + yMean r :=
      funext fun ω ↦ congrFun (hdecomp ω) r
    rw [heq]
    exact (hySubLp r).add (memLp_const _)
  have hyMean : vecMean P yNext = yMean := by
    have heq : yNext = fun ω ↦ (Z₀ ω + ξ ω + ∑ i : Fin T, ZΔ i ω) + yMean := funext hdecomp
    have hsumInt : ∀ r, Integrable (fun ω ↦ (∑ i : Fin T, ZΔ i ω) r) P := fun r ↦ by
      simp_rw [Finset.sum_apply]
      exact integrable_finsetSum Finset.univ fun i _ ↦ hZΔInt i r
    have hsumMean : vecMean P (fun ω ↦ ∑ i : Fin T, ZΔ i ω) = 0 := by
      ext r
      rw [vecMean_apply, Pi.zero_apply]
      simp_rw [Finset.sum_apply]
      rw [integral_finsetSum Finset.univ fun i _ ↦ hZΔInt i r]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simpa [vecMean_apply] using congrFun (hZΔMean i) r
    have h01Int : ∀ r, Integrable (fun ω ↦ (Z₀ ω + ξ ω) r) P :=
      fun r ↦ (hZ₀Int r).add ((hξm.1 r).integrable one_le_two)
    rw [heq, vecMean_add (X := fun ω ↦ Z₀ ω + ξ ω + ∑ i : Fin T, ZΔ i ω) (Y := fun _ ↦ yMean)
        (fun r ↦ (hySubLp r).integrable one_le_two) (fun _ ↦ integrable_const _),
      vecMean_const,
      vecMean_add (X := fun ω ↦ Z₀ ω + ξ ω) (Y := fun ω ↦ ∑ i : Fin T, ZΔ i ω) h01Int hsumInt,
      vecMean_add hZ₀Int (fun r ↦ (hξm.1 r).integrable one_le_two),
      hZ₀Mean, hξm.2.1, hsumMean, add_zero, add_zero, zero_add]
  have hdMean : ∀ i, ∫ ω, d i ω ∂P = 0 := fun i ↦ by
    have heq : (fun ω ↦ d i ω) = fun ω ↦ ∑ r : Fin n, s i r * (x ω - μ) r := by
      funext ω; simp [d, dotProduct]
    rw [heq, integral_finsetSum Finset.univ fun r _ ↦ (hdevInt r).const_mul (s i r)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_const_mul]
    have hxr : ∫ ω, (x ω - μ) r ∂P = 0 := by
      have hm := congrFun
        ((vecMean_sub (Y := fun _ ↦ μ) hxInt (fun _ ↦ integrable_const _)).trans
          (by rw [vecMean_const, hxMean, sub_self])) r
      simpa [vecMean_apply] using hm
    rw [hxr, mul_zero]
  have hdSq : ∀ i, ∫ ω, d i ω ^ 2 ∂P = s i ⬝ᵥ (Pk *ᵥ s i) := fun i ↦ by
    have hcov_sub := covariance_eq_sub (hdLp i) (hdLp i)
    rw [hdMean i, mul_zero, sub_zero] at hcov_sub
    have hsq_eq : (fun ω ↦ d i ω ^ 2) = d i * d i := funext fun ω ↦ sq (d i ω)
    rw [hsq_eq, ← hcov_sub]
    have heq : d i = fun ω ↦ ∑ a : Fin n, s i a * (x ω - μ) a :=
      funext fun ω ↦ by simp [d, dotProduct]
    rw [heq, covariance_fun_sum_left (fun a ↦ (hdevLp a).const_mul (s i a)) (heq ▸ hdLp i)]
    have hsub_eq : ∀ a : Fin n, (fun ω ↦ (x ω - μ) a) = fun ω ↦ x ω a - μ a := fun _ ↦ rfl
    calc
      ∑ a : Fin n,
          cov[fun ω ↦ s i a * (x ω - μ) a, fun ω ↦ ∑ b : Fin n, s i b * (x ω - μ) b; P]
        = ∑ a : Fin n, ∑ b : Fin n,
            cov[fun ω ↦ s i a * (x ω - μ) a, fun ω ↦ s i b * (x ω - μ) b; P] :=
          Finset.sum_congr rfl fun a _ ↦
            covariance_fun_sum_right (fun b ↦ (hdevLp b).const_mul (s i b))
              ((hdevLp a).const_mul (s i a))
      _ = ∑ a : Fin n, ∑ b : Fin n, s i a * (Pk a b * s i b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [covariance_const_mul_left, covariance_const_mul_right, hsub_eq a, hsub_eq b,
            covariance_sub_const_left (hxInt a) (μ a),
            covariance_sub_const_right (hxInt b) (μ b), ← vecCov_apply, hxCov]
          ring
      _ = s i ⬝ᵥ (Pk *ᵥ s i) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hcSq : ∀ i, ∫ ω, c i ω ^ 2 ∂P = s i ⬝ᵥ (Pk *ᵥ s i) + m i ^ 2 := fun i ↦ by
    have h1 : (fun ω ↦ c i ω ^ 2) = fun ω ↦ (d i ω ^ 2 + 2 * m i * d i ω) + m i ^ 2 := by
      funext ω; dsimp [c]; ring
    have hd1 : Integrable (fun ω ↦ d i ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (hdLp i).aestronglyMeasurable).mp (hdLp i)
    have hd2 : Integrable (fun ω ↦ 2 * m i * d i ω) P :=
      ((hdLp i).integrable one_le_two).const_mul _
    have hd12 : Integrable (fun ω ↦ d i ω ^ 2 + 2 * m i * d i ω) P := hd1.add hd2
    rw [h1, integral_add hd12 (integrable_const _), integral_add hd1 hd2,
      integral_const_mul, hdMean i, mul_zero, add_zero, integral_const, probReal_univ, one_smul,
      hdSq i]
  have hZΔCov : ∀ i, vecCov P (ZΔ i) = (s i ⬝ᵥ (Pk *ᵥ s i) + m i ^ 2) • Pξ := fun i ↦ by
    ext r t
    rw [vecCov_apply, covariance_eq_sub (hZΔLp i r) (hZΔLp i t)]
    have hmr : ∫ ω, ZΔ i ω r ∂P = 0 := by simpa [vecMean_apply] using congrFun (hZΔMean i) r
    have hmt : ∫ ω, ZΔ i ω t ∂P = 0 := by simpa [vecMean_apply] using congrFun (hZΔMean i) t
    rw [hmr, hmt, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    rw [show (fun ω ↦ ZΔ i ω r * ZΔ i ω t) =
        fun ω ↦ c i ω ^ 2 * (Ξ ω r i * Ξ ω t i) from
      funext fun ω ↦ by simp [ZΔ]; ring]
    have hind_c2 : (fun ω ↦ c i ω ^ 2) ⟂ᵢ[P] (fun ω ↦ Ξ ω r i * Ξ ω t i) := by
      have h1 : (fun ω ↦ c i ω ^ 2) = (fun z ↦ gs i z ^ 2) ∘ puStepNoiseFamily x Ξ ξ none :=
        funext fun ω ↦ congrArg (· ^ 2) (congrFun (hgs_eq i) ω).symm
      have h2 : (fun ω ↦ Ξ ω r i * Ξ ω t i) =
          (fun z : EuclideanSpace ℝ (Fin n) ↦ z r * z t) ∘
            puStepNoiseFamily x Ξ ξ (some (some i)) := rfl
      rw [h1, h2]
      exact (hind.indepFun (by simp : (none : Option (Option (Fin T))) ≠ some (some i))).comp
        ((hgs_meas i).pow_const 2) ((hcoord r).mul (hcoord t))
    rw [hind_c2.integral_fun_mul_eq_mul_integral
      ((hcLp i).aestronglyMeasurable.pow 2)
      (((hΞm i).1 r).aestronglyMeasurable.mul ((hΞm i).1 t).aestronglyMeasurable), hcSq i]
    have hΞrt : ∫ ω, Ξ ω r i * Ξ ω t i ∂P = Pξ r t := by
      have hcov := covariance_eq_sub ((hΞm i).1 r) ((hΞm i).1 t)
      have hr0 : ∫ ω, Ξ ω r i ∂P = 0 := by simpa [vecMean_apply] using congrFun (hΞm i).2.1 r
      have ht0 : ∫ ω, Ξ ω t i ∂P = 0 := by simpa [vecMean_apply] using congrFun (hΞm i).2.1 t
      rw [hr0, ht0, mul_zero, sub_zero, ← vecCov_apply (X := fun ω r ↦ Ξ ω r i),
        (hΞm i).2.2] at hcov
      simpa only [Pi.mul_apply] using hcov.symm
    simp [hΞrt]
  have hUnc_Z₀_ξ : IsVecUncorrelated P Z₀ ξ := by
    let fZ₀ : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun z r ↦ gZ₀ r z
    have hfZ₀ : Measurable fZ₀ := measurable_pi_iff.mpr hgZ₀_meas
    have hid : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ (fun r ↦ z r)) :=
      measurable_pi_iff.mpr hcoord
    have h1 : Z₀ = fZ₀ ∘ puStepNoiseFamily x Ξ ξ none := funext fun ω ↦ funext fun r ↦
      congrFun (hgZ₀_eq r) ω
    have h2 : ξ = (fun z : EuclideanSpace ℝ (Fin n) ↦ fun r ↦ z r) ∘
        puStepNoiseFamily x Ξ ξ (some none) := rfl
    have hind_Z₀_ξ : Z₀ ⟂ᵢ[P] ξ := by
      rw [h1, h2]
      exact (hind.indepFun (by simp : (none : Option (Option (Fin T))) ≠ some none)).comp hfZ₀ hid
    exact hind_Z₀_ξ.isVecUncorrelated hZ₀Lp hξm.1
  have hUnc_Z₀_ZΔ : ∀ i, IsVecUncorrelated P Z₀ (ZΔ i) := fun i r t ↦ by
    rw [covariance_eq_sub (hZ₀Lp r) (hZΔLp i t)]
    have hmr : ∫ ω, Z₀ ω r ∂P = 0 := by simpa [vecMean_apply] using congrFun hZ₀Mean r
    have hmt : ∫ ω, ZΔ i ω t ∂P = 0 := by simpa [vecMean_apply] using congrFun (hZΔMean i) t
    rw [hmr, hmt, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    rw [show (fun ω ↦ Z₀ ω r * ZΔ i ω t) =
        fun ω ↦ -(Z₀ ω r * c i ω) * Ξ ω t i from
      funext fun ω ↦ by simp [ZΔ]; ring]
    have hind_Z₀c : (fun ω ↦ -(Z₀ ω r * c i ω)) ⟂ᵢ[P] (fun ω ↦ Ξ ω t i) := by
      have h1 : (fun ω ↦ -(Z₀ ω r * c i ω)) =
          (fun z ↦ -(gZ₀ r z * gs i z)) ∘ puStepNoiseFamily x Ξ ξ none :=
        funext fun ω ↦ congrArg Neg.neg
          (congrArg₂ HMul.hMul (congrFun (hgZ₀_eq r) ω).symm (congrFun (hgs_eq i) ω).symm)
      have h2 : (fun ω ↦ Ξ ω t i) =
          (fun z : EuclideanSpace ℝ (Fin n) ↦ z t) ∘
            puStepNoiseFamily x Ξ ξ (some (some i)) := rfl
      rw [h1, h2]
      exact (hind.indepFun (by simp : (none : Option (Option (Fin T))) ≠ some (some i))).comp
        ((hgZ₀_meas r).mul (hgs_meas i)).neg (hcoord t)
    rw [hind_Z₀c.integral_fun_mul_eq_mul_integral
      ((hZ₀Lp r).aestronglyMeasurable.mul (hcLp i).aestronglyMeasurable).neg
      ((hΞm i).1 t).aestronglyMeasurable]
    have hΞ0 : ∫ ω, Ξ ω t i ∂P = 0 := by simpa [vecMean_apply] using congrFun (hΞm i).2.1 t
    rw [hΞ0, mul_zero]
  have hUnc_ξ_ZΔ : ∀ i, IsVecUncorrelated P ξ (ZΔ i) := fun i ↦ by
    let S : Finset (Option (Option (Fin T))) := {some none}
    let U : Finset (Option (Option (Fin T))) := {none, some (some i)}
    have hnoneU : none ∈ U := Finset.mem_insert_self none _
    have hsomeU : some (some i) ∈ U := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hSU : Disjoint S U := by simp [S, U]
    have hindSU := hind.indepFun_finset₀ S U hSU hfam_meas
    let φ₁ : ((j : S) → EuclideanSpace ℝ (Fin n)) → Fin n → ℝ :=
      fun f r ↦ (f ⟨some none, Finset.mem_singleton_self _⟩) r
    let φ₂ : ((j : U) → EuclideanSpace ℝ (Fin n)) → Fin n → ℝ :=
      fun f r ↦ -(gs i (f ⟨none, hnoneU⟩) * (f ⟨some (some i), hsomeU⟩) r)
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun r ↦
      (hcoord r).comp (measurable_pi_apply (⟨some none, Finset.mem_singleton_self _⟩ : S))
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun r ↦
      (((hgs_meas i).comp (measurable_pi_apply (⟨none, hnoneU⟩ : U))).mul
        ((hcoord r).comp (measurable_pi_apply (⟨some (some i), hsomeU⟩ : U)))).neg
    have hξZΔ : ξ ⟂ᵢ[P] ZΔ i := by
      have h1 : ξ = φ₁ ∘ fun ω (j : S) ↦ puStepNoiseFamily x Ξ ξ j.1 ω := rfl
      have h2 : ZΔ i = φ₂ ∘ fun ω (j : U) ↦ puStepNoiseFamily x Ξ ξ j.1 ω := by
        funext ω r
        simp only [φ₂, Function.comp_apply, ZΔ, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          puStepNoiseFamily_some_some, WithLp.ofLp_toLp]
        rw [← congrFun (hgs_eq i) ω]
        rfl
      rw [h1, h2]
      exact hindSU.comp hφ₁ hφ₂
    exact hξZΔ.isVecUncorrelated hξm.1 (hZΔLp i)
  have hUnc_ZΔ : Pairwise fun i j ↦ IsVecUncorrelated P (ZΔ i) (ZΔ j) := fun i j hij r t ↦ by
    rw [covariance_eq_sub (hZΔLp i r) (hZΔLp j t)]
    have hmr : ∫ ω, ZΔ i ω r ∂P = 0 := by simpa [vecMean_apply] using congrFun (hZΔMean i) r
    have hmt : ∫ ω, ZΔ j ω t ∂P = 0 := by simpa [vecMean_apply] using congrFun (hZΔMean j) t
    rw [hmr, hmt, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    rw [show (fun ω ↦ ZΔ i ω r * ZΔ j ω t) =
        fun ω ↦ (c i ω * c j ω * Ξ ω r i) * Ξ ω t j from
      funext fun ω ↦ by simp [ZΔ]; ring]
    let S : Finset (Option (Option (Fin T))) := {none, some (some i)}
    let U : Finset (Option (Option (Fin T))) := {some (some j)}
    have hnoneS : none ∈ S := Finset.mem_insert_self none _
    have hsomeS : some (some i) ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hSU : Disjoint S U := by
      rw [Finset.disjoint_singleton_right]
      simp only [S, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Option.some.injEq,
        false_or]
      exact fun h ↦ hij h.symm
    have hindSU := hind.indepFun_finset₀ S U hSU hfam_meas
    let φ₁ : ((k : S) → EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun f ↦ gs i (f ⟨none, hnoneS⟩) * gs j (f ⟨none, hnoneS⟩) * (f ⟨some (some i), hsomeS⟩) r
    let φ₂ : ((k : U) → EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun f ↦ (f ⟨some (some j), Finset.mem_singleton_self _⟩) t
    have hφ₁ : Measurable φ₁ :=
      (((hgs_meas i).comp (measurable_pi_apply (⟨none, hnoneS⟩ : S))).mul
        ((hgs_meas j).comp (measurable_pi_apply (⟨none, hnoneS⟩ : S)))).mul
        ((hcoord r).comp (measurable_pi_apply (⟨some (some i), hsomeS⟩ : S)))
    have hφ₂ : Measurable φ₂ :=
      (hcoord t).comp (measurable_pi_apply (⟨some (some j), Finset.mem_singleton_self _⟩ : U))
    have hind_ij : (fun ω ↦ c i ω * c j ω * Ξ ω r i) ⟂ᵢ[P] (fun ω ↦ Ξ ω t j) := by
      have h1 : (fun ω ↦ c i ω * c j ω * Ξ ω r i) =
          φ₁ ∘ fun ω (k : S) ↦ puStepNoiseFamily x Ξ ξ k.1 ω := by
        funext ω
        simp only [φ₁, Function.comp_apply, puStepNoiseFamily_some_some, WithLp.ofLp_toLp]
        exact congrArg (· * Ξ ω r i)
          (congrArg₂ HMul.hMul (congrFun (hgs_eq i) ω).symm (congrFun (hgs_eq j) ω).symm)
      have h2 : (fun ω ↦ Ξ ω t j) = φ₂ ∘ fun ω (k : U) ↦ puStepNoiseFamily x Ξ ξ k.1 ω := rfl
      rw [h1, h2]
      exact hindSU.comp hφ₁ hφ₂
    rw [hind_ij.integral_fun_mul_eq_mul_integral
      (((hcLp i).aestronglyMeasurable.mul (hcLp j).aestronglyMeasurable).mul
        ((hΞm i).1 r).aestronglyMeasurable) ((hΞm j).1 t).aestronglyMeasurable]
    have hΞ0 : ∫ ω, Ξ ω t j ∂P = 0 := by simpa [vecMean_apply] using congrFun (hΞm j).2.1 t
    rw [hΞ0, mul_zero]
  have hyCov : vecCov P yNext = puFeedbackCovStep D.ceEstA D.ceEstB Pξ D K Pk μ v := by
    have heq : yNext = fun ω ↦ (Z₀ ω + ξ ω + ∑ i : Fin T, ZΔ i ω) + yMean := funext hdecomp
    have hsumLp : ∀ r, MemLp (fun ω ↦ (∑ i : Fin T, ZΔ i ω) r) 2 P := fun r ↦ by
      have hfun : (fun ω ↦ (∑ i : Fin T, ZΔ i ω) r) = ∑ i : Fin T, fun ω ↦ ZΔ i ω r :=
        funext fun ω ↦ by simp only [Finset.sum_apply]
      rw [hfun]
      exact memLp_finsetSum' Finset.univ fun i _ ↦ hZΔLp i r
    have hUnc_Z₀_sum : IsVecUncorrelated P Z₀ (fun ω ↦ ∑ i : Fin T, ZΔ i ω) :=
      isVecUncorrelated_finsetSum_right Finset.univ hZ₀Lp (fun i _ ↦ hZΔLp i)
        (fun i _ ↦ hUnc_Z₀_ZΔ i)
    have hUnc_ξ_sum : IsVecUncorrelated P ξ (fun ω ↦ ∑ i : Fin T, ZΔ i ω) :=
      isVecUncorrelated_finsetSum_right Finset.univ hξm.1 (fun i _ ↦ hZΔLp i)
        (fun i _ ↦ hUnc_ξ_ZΔ i)
    have hUnc_01_sum : IsVecUncorrelated P (fun ω ↦ Z₀ ω + ξ ω) (fun ω ↦ ∑ i : Fin T, ZΔ i ω) :=
      isVecUncorrelated_add_left hZ₀Lp hξm.1 hsumLp hUnc_Z₀_sum hUnc_ξ_sum
    have hZ₀Cov : vecCov P Z₀ = Ak * Pk * Akᵀ := by
      have hZ₀_eq : Z₀ = fun ω ↦ Ak *ᵥ (x ω - μ) := rfl
      rw [hZ₀_eq, vecCov_mulVec Ak hdevLp, vecCov_sub_const hxInt, hxCov]
    have h01Lp : ∀ r, MemLp (fun ω ↦ (Z₀ ω + ξ ω) r) 2 P := fun r ↦ (hZ₀Lp r).add (hξm.1 r)
    rw [heq,
      vecCov_add_const (X := fun ω ↦ Z₀ ω + ξ ω + ∑ i : Fin T, ZΔ i ω)
        (fun r ↦ (hySubLp r).integrable one_le_two),
      vecCov_add_of_isVecUncorrelated (X := fun ω ↦ Z₀ ω + ξ ω)
        (Y := fun ω ↦ ∑ i : Fin T, ZΔ i ω) h01Lp hsumLp hUnc_01_sum,
      vecCov_add_of_isVecUncorrelated hZ₀Lp hξm.1 hUnc_Z₀_ξ,
      vecCov_finsetSum_of_pairwise Finset.univ hZΔLp hUnc_ZΔ, hZ₀Cov, hξm.2.2]
    simp_rw [hZΔCov, add_smul, Finset.sum_add_distrib]
    have hPks : Pk.IsSymm := hxCov ▸ isSymm_vecCov P x
    rw [puFeedbackCovStep_def, puCovStep_def,
      puNominalCovStep_feedback_eq D.ceEstA D.ceEstB Pξ hPks K, puDeltaCov2_def]
    have hd1 : (∑ i : Fin T, (s i ⬝ᵥ (Pk *ᵥ s i)) • Pξ) =
        puDeltaCov1 D Pξ Pk (Pk * Kᵀ) (K * Pk * Kᵀ) := by
      rw [puDeltaCov1_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [puDeltaCov1_feedback_term_eq hPks K (D.puSigma i) (D.puTau i)]
    rw [← hd1]
    abel
  exact ⟨hyLp, hyMean, hyCov⟩

/-- Coordinatewise $L^2$ integrability of the one-step PU state under `IsPUStepNoiseRealization`.
-/
theorem memLp_puNextState {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ)
    (Pk Pξ : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) {P : Measure Ω}
    {x : Ω → Fin n → ℝ} {Ξ : Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : Ω → Fin n → ℝ}
    (hReal : IsPUStepNoiseRealization μ Pk Pξ P x Ξ ξ) (r : Fin n) :
    MemLp (fun ω ↦ puNextState D (x ω) (affineControlLaw K μ v (x ω)) (Ξ ω) (ξ ω) r) 2 P :=
  (puNextState_moments D K μ Pk Pξ v hReal).1 r

/-- One-step mean propagation `vecMean P x_{k+1} = D.ceEstA *ᵥ μ + D.ceEstB *ᵥ v`. -/
theorem vecMean_puNextState {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ)
    (Pk Pξ : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) {P : Measure Ω}
    {x : Ω → Fin n → ℝ} {Ξ : Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : Ω → Fin n → ℝ}
    (hReal : IsPUStepNoiseRealization μ Pk Pξ P x Ξ ξ) :
    vecMean P (fun ω ↦ puNextState D (x ω) (affineControlLaw K μ v (x ω)) (Ξ ω) (ξ ω)) =
      meanStep D.ceEstA D.ceEstB μ v :=
  (puNextState_moments D K μ Pk Pξ v hReal).2.1

/-- One-step closed-loop covariance propagation `eq:PU_cov_dynamics`
(`vecCov P x_{k+1} = puFeedbackCovStep ...`). -/
theorem vecCov_puNextState {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ)
    (Pk Pξ : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) {P : Measure Ω}
    {x : Ω → Fin n → ℝ} {Ξ : Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : Ω → Fin n → ℝ}
    (hReal : IsPUStepNoiseRealization μ Pk Pξ P x Ξ ξ) :
    vecCov P (fun ω ↦ puNextState D (x ω) (affineControlLaw K μ v (x ω)) (Ξ ω) (ξ ω)) =
      puFeedbackCovStep D.ceEstA D.ceEstB Pξ D K Pk μ v :=
  (puNextState_moments D K μ Pk Pξ v hReal).2.2

/-- Explicit `puCovStep` form of `eq:PU_cov_dynamics` in terms of `vecCov P x`,
`vecCrossCov P x u`, `vecCov P u`, `vecMean P x`, and `vecMean P u` (`eq:controlCovariances`). -/
theorem vecCov_puNextState_eq_puCovStep {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ)
    (Pk Pξ : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) {P : Measure Ω}
    {x : Ω → Fin n → ℝ} {Ξ : Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : Ω → Fin n → ℝ}
    (hReal : IsPUStepNoiseRealization μ Pk Pξ P x Ξ ξ) :
    let u : Ω → Fin m → ℝ := fun ω ↦ affineControlLaw K μ v (x ω)
    vecCov P (fun ω ↦ puNextState D (x ω) (u ω) (Ξ ω) (ξ ω)) =
      puCovStep D.ceEstA D.ceEstB Pξ D (vecCov P x) (vecCrossCov P x u) (vecCov P u)
        (vecMean P x) (vecMean P u) := by
  have : IsProbabilityMeasure P := hReal.2.2.2.2.1.isProbabilityMeasure
  intro u
  rw [vecCov_puNextState D K μ Pk Pξ v hReal, puFeedbackCovStep_def,
    ← hReal.2.2.1, ← hReal.2.2.2.1,
    ← vecMean_affineControlLaw K μ v hReal.2.1 hReal.2.2.1,
    ← vecCov_affineControlLaw K μ v hReal.2.1,
    ← vecCrossCov_affineControlLaw K μ v hReal.2.1]

end OneStepStochasticPU

/-! ### 2. Multi-Step Stochastic PU Trajectory under Per-Step Resampled Shocks -/

section MultiStepStochasticPU

/-- Multi-step stochastic PU closed-loop state trajectory with per-step disturbance matrices
`Ξ k` and additive disturbances `ξ k`. -/
noncomputable def puStochasticStateTraj {n m T : ℕ} {Ω : Type*} (D : TrajectoryDataset n m T)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ) :
    ℕ → Ω → Fin n → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦
      let xk := puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω
      let μk := meanTrajectory D.ceEstA D.ceEstB μ₀ v k
      puNextState D xk (affineControlLaw (K k) μk (v k) xk) (Ξ k ω) (ξ k ω)

/-- Structural recursion characterization of `puStochasticStateTraj`. -/
theorem puStochasticStateTraj_def {n m T : ℕ} {Ω : Type*} (D : TrajectoryDataset n m T)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ) :
    puStochasticStateTraj D μ₀ K v x₀ Ξ ξ =
      Nat.rec x₀ fun k xk ω ↦
        puNextState D (xk ω)
          (affineControlLaw (K k) (meanTrajectory D.ceEstA D.ceEstB μ₀ v k) (v k) (xk ω))
          (Ξ k ω) (ξ k ω) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [puStochasticStateTraj, ih]

@[simp, grind =]
lemma puStochasticStateTraj_zero {n m T : ℕ} {Ω : Type*} (D : TrajectoryDataset n m T)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ) :
    puStochasticStateTraj D μ₀ K v x₀ Ξ ξ 0 = x₀ := by rfl

@[simp, grind =]
lemma puStochasticStateTraj_succ {n m T : ℕ} {Ω : Type*} (D : TrajectoryDataset n m T)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ)
    (k : ℕ) :
    puStochasticStateTraj D μ₀ K v x₀ Ξ ξ (k + 1) = fun ω ↦
      let xk := puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω
      let μk := meanTrajectory D.ceEstA D.ceEstB μ₀ v k
      puNextState D xk (affineControlLaw (K k) μk (v k) xk) (Ξ k ω) (ξ k ω) := by rfl

/-- Closed-loop stochastic PU feedback input $u_k = K_k (x_k - \mu_k) + v_k$. -/
noncomputable def puStochasticFeedbackInput {n m T : ℕ} {Ω : Type*}
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ)
    (ξ : ℕ → Ω → Fin n → ℝ) (k : ℕ) (ω : Ω) : Fin m → ℝ :=
  affineControlLaw (K k) (meanTrajectory D.ceEstA D.ceEstB μ₀ v k) (v k)
    (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω)

/-- Definitional expansion of `puStochasticFeedbackInput`. -/
theorem puStochasticFeedbackInput_def {n m T : ℕ} {Ω : Type*}
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ)
    (ξ : ℕ → Ω → Fin n → ℝ) (k : ℕ) :
    puStochasticFeedbackInput D μ₀ K v x₀ Ξ ξ k = fun ω ↦
      affineControlLaw (K k) (meanTrajectory D.ceEstA D.ceEstB μ₀ v k) (v k)
        (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω) := by
  unfold puStochasticFeedbackInput; rfl

@[simp, grind =]
lemma puStochasticFeedbackInput_apply {n m T : ℕ} {Ω : Type*}
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ)
    (ξ : ℕ → Ω → Fin n → ℝ) (k : ℕ) (ω : Ω) :
    puStochasticFeedbackInput D μ₀ K v x₀ Ξ ξ k ω =
      affineControlLaw (K k) (meanTrajectory D.ceEstA D.ceEstB μ₀ v k) (v k)
        (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω) := by
  rw [puStochasticFeedbackInput_def]

/-- Multi-step joint shock family `(x₀, ξ_0, Ξ^{(0)}, ξ_1, Ξ^{(1)}, ...)` with per-step
independent resampling, indexed by `Option (ℕ × Option (Fin T))`. -/
noncomputable def puTrajNoiseFamily {n T : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ)
    (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ) :
    Option (ℕ × Option (Fin T)) → Ω → EuclideanSpace ℝ (Fin n)
  | none => fun ω ↦ WithLp.toLp 2 (x₀ ω)
  | some (k, none) => fun ω ↦ WithLp.toLp 2 (ξ k ω)
  | some (k, some i) => fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i)

/-- Definitional expansion of `puTrajNoiseFamily`. -/
theorem puTrajNoiseFamily_def {n T : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ)
    (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ) :
    puTrajNoiseFamily x₀ Ξ ξ = fun idx ↦ match idx with
      | none => fun ω ↦ WithLp.toLp 2 (x₀ ω)
      | some (k, none) => fun ω ↦ WithLp.toLp 2 (ξ k ω)
      | some (k, some i) => fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i) := by
  unfold puTrajNoiseFamily; rfl

@[simp, grind =]
lemma puTrajNoiseFamily_none {n T : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ)
    (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ) :
    puTrajNoiseFamily x₀ Ξ ξ none = fun ω ↦ WithLp.toLp 2 (x₀ ω) := by
  rw [puTrajNoiseFamily_def]

@[simp, grind =]
lemma puTrajNoiseFamily_some_none {n T : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ)
    (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ) (k : ℕ) :
    puTrajNoiseFamily x₀ Ξ ξ (some (k, none)) = fun ω ↦ WithLp.toLp 2 (ξ k ω) := by
  rw [puTrajNoiseFamily_def]

@[simp, grind =]
lemma puTrajNoiseFamily_some_some {n T : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ)
    (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ) (k : ℕ) (i : Fin T) :
    puTrajNoiseFamily x₀ Ξ ξ (some (k, some i)) =
      fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i) := by
  rw [puTrajNoiseFamily_def]

/-- Multi-step stochastic PU realization hypothesis with per-step i.i.d. resampled disturbances
`(Ξ k, ξ k)`: `P₀, Pξ` are PSD, `x₀` is coordinatewise $L^2$ with mean `μ₀` and covariance `P₀`,
each `ξ k` and column `Ξ k · i` has law `multivariateGaussian 0 Pξ`, and `puTrajNoiseFamily` is
mutually independent. -/
def IsPUTrajNoiseRealization {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω)
    (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ)
    (ξ : ℕ → Ω → Fin n → ℝ) : Prop :=
  P₀.PosSemidef ∧ Pξ.PosSemidef ∧
    (∀ r : Fin n, MemLp (fun ω ↦ x₀ ω r) 2 P) ∧
    vecMean P x₀ = μ₀ ∧ vecCov P x₀ = P₀ ∧
    (∀ k : ℕ, HasLaw (fun ω ↦ WithLp.toLp 2 (ξ k ω)) (multivariateGaussian 0 Pξ) P) ∧
    (∀ (k : ℕ) (i : Fin T),
      HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i)) (multivariateGaussian 0 Pξ) P) ∧
    iIndepFun (puTrajNoiseFamily x₀ Ξ ξ) P

/-- Definitional equivalence for `IsPUTrajNoiseRealization`. -/
theorem isPUTrajNoiseRealization_def {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω)
    (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ)
    (ξ : ℕ → Ω → Fin n → ℝ) :
    IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ ↔
      P₀.PosSemidef ∧ Pξ.PosSemidef ∧
      (∀ r : Fin n, MemLp (fun ω ↦ x₀ ω r) 2 P) ∧
      vecMean P x₀ = μ₀ ∧ vecCov P x₀ = P₀ ∧
      (∀ k : ℕ, HasLaw (fun ω ↦ WithLp.toLp 2 (ξ k ω)) (multivariateGaussian 0 Pξ) P) ∧
      (∀ (k : ℕ) (i : Fin T),
        HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i)) (multivariateGaussian 0 Pξ) P) ∧
      iIndepFun (puTrajNoiseFamily x₀ Ξ ξ) P := Iff.rfl

@[simp, grind =]
lemma isPUTrajNoiseRealization_iff {n T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Fin n → ℝ} {P₀ Pξ : Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ}
    {ξ : ℕ → Ω → Fin n → ℝ} :
    IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ ↔
      P₀.PosSemidef ∧ Pξ.PosSemidef ∧
      (∀ r : Fin n, MemLp (fun ω ↦ x₀ ω r) 2 P) ∧
      vecMean P x₀ = μ₀ ∧ vecCov P x₀ = P₀ ∧
      (∀ k : ℕ, HasLaw (fun ω ↦ WithLp.toLp 2 (ξ k ω)) (multivariateGaussian 0 Pξ) P) ∧
      (∀ (k : ℕ) (i : Fin T),
        HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i)) (multivariateGaussian 0 Pξ) P) ∧
      iIndepFun (puTrajNoiseFamily x₀ Ξ ξ) P := Iff.rfl

private def puShockIndexSet (T k : ℕ) : Finset (Option (ℕ × Option (Fin T))) :=
  insert none ((Finset.range k).biUnion fun j ↦
    insert (some (j, none)) (Finset.univ.image fun i ↦ some (j, some i)))

private lemma mem_puShockIndexSet_of_lt {T k j : ℕ} (hj : j < k) :
    some (j, none) ∈ puShockIndexSet T k ∧
      ∀ i : Fin T, some (j, some i) ∈ puShockIndexSet T k := by
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_range.mpr hj, Finset.mem_insert_self _ _⟩), fun i ↦ ?_⟩
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)

private lemma puShockIndexSet_mono {T k : ℕ} :
    puShockIndexSet T k ⊆ puShockIndexSet T (k + 1) := by
  intro idx hidx
  simp only [puShockIndexSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hidx ⊢
  rcases hidx with rfl | ⟨j, hj, hmem⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hmem⟩

private lemma puShockIndexSet_disjoint_step {T k : ℕ} :
    some (k, none) ∉ puShockIndexSet T k ∧
      ∀ i : Fin T, some (k, some i) ∉ puShockIndexSet T k := by
  simp [puShockIndexSet]

private lemma measurable_puClosedLoopStep {n m T : ℕ} {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (D : TrajectoryDataset n m T) (K : Matrix (Fin m) (Fin n) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ)
    {x : Ω → Fin n → ℝ} {Ξ : Fin T → Ω → Fin n → ℝ} {ξ : Ω → Fin n → ℝ}
    (hx : Measurable[mΩ] x) (hΞ : ∀ i, Measurable[mΩ] (Ξ i)) (hξ : Measurable[mΩ] ξ) :
    Measurable[mΩ] (fun ω ↦ puNextState D (x ω) (affineControlLaw K μ v (x ω))
      (Matrix.of fun r i ↦ Ξ i ω r) (ξ ω)) := by
  let : MeasurableSpace Ω := mΩ
  refine Measurable.of_eval fun r ↦ ?_
  have hrow :
      (fun ω ↦
        puNextState D (x ω) (affineControlLaw K μ v (x ω))
          (Matrix.of fun r i ↦ Ξ i ω r) (ξ ω) r) =
      fun ω ↦
        (∑ j : Fin n, (D.ceEstA r j - ∑ i : Fin T, Ξ i ω r * D.puSigma i j) * x ω j) +
          (∑ l : Fin m, (D.ceEstB r l - ∑ i : Fin T, Ξ i ω r * D.puTau i l) *
            ((∑ j : Fin n, K l j * (x ω j - μ j)) + v l)) + ξ ω r := by
    ext ω
    simp [puNextState_apply, TrajectoryDataset.puDeltaA_apply, TrajectoryDataset.puDeltaB_apply,
      affineControlLaw_apply, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  rw [hrow]
  have hp1 : ∀ j, Measurable fun ω ↦ x ω j := fun j ↦ (measurable_pi_apply j).comp hx
  have hpΞ : ∀ i, Measurable fun ω ↦ Ξ i ω r := fun i ↦ (measurable_pi_apply r).comp (hΞ i)
  have hpξ : Measurable fun ω ↦ ξ ω r := (measurable_pi_apply r).comp hξ
  refine ((Finset.measurable_sum _ fun j _ ↦
    ((measurable_const.sub (Finset.measurable_sum _ fun i _ ↦
      (hpΞ i).mul measurable_const)).mul (hp1 j))).add
    (Finset.measurable_sum _ fun l _ ↦
      (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦
        (hpΞ i).mul measurable_const)).mul
        ((Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ((hp1 j).sub measurable_const)).add measurable_const))).add hpξ

private noncomputable def evalPuStateRaw {n m T : ℕ} (D : TrajectoryDataset n m T)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) :
    ℕ → (Option (ℕ × Option (Fin T)) → EuclideanSpace ℝ (Fin n)) → Fin n → ℝ
  | 0, s => (s none).ofLp
  | j + 1, s =>
      let xj := evalPuStateRaw D μ₀ K v j s
      let μj := meanTrajectory D.ceEstA D.ceEstB μ₀ v j
      let Ξj : Matrix (Fin n) (Fin T) ℝ := Matrix.of fun r i ↦ (s (some (j, some i))) r
      let ξj : Fin n → ℝ := (s (some (j, none))).ofLp
      puNextState D xj (affineControlLaw (K j) μj (v j) xj) Ξj ξj

private lemma measurable_evalPuStateRaw {n m T : ℕ} {Ω : Type*} (D : TrajectoryDataset n m T)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    (g : Option (ℕ × Option (Fin T)) → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Measurable[⨆ idx ∈ (puShockIndexSet T k : Set _),
        MeasurableSpace.comap (g idx) inferInstance]
      (fun ω ↦ evalPuStateRaw D μ₀ K v k (fun idx ↦ g idx ω)) := by
  have hcoord : ∀ j idx (hidx : idx ∈ puShockIndexSet T j),
      Measurable[⨆ idx ∈ (puShockIndexSet T j : Set _),
          MeasurableSpace.comap (g idx) inferInstance]
        (fun ω ↦ (g idx ω).ofLp) := fun j idx hidx ↦ by
    have hle : MeasurableSpace.comap (g idx) inferInstance ≤
        ⨆ idx ∈ (puShockIndexSet T j : Set _),
          MeasurableSpace.comap (g idx) inferInstance :=
      le_iSup₂ (f := fun idx (_ : idx ∈ (puShockIndexSet T j : Set _)) ↦
        MeasurableSpace.comap (g idx) inferInstance) idx hidx
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      ((@measurable_iff_comap_le Ω (EuclideanSpace ℝ (Fin n)) _ inferInstance (g idx)).mpr hle)
  induction k with
  | zero =>
    exact hcoord 0 none (Finset.mem_insert_self none _)
  | succ k ih =>
    have hsub :
        (⨆ idx ∈ (puShockIndexSet T k : Set _),
          MeasurableSpace.comap (g idx) inferInstance) ≤
        ⨆ idx ∈ (puShockIndexSet T (k + 1) : Set _),
          MeasurableSpace.comap (g idx) inferInstance :=
      iSup₂_le fun idx hidx ↦
        le_iSup₂ (f := fun idx (_ : idx ∈ (puShockIndexSet T (k + 1) : Set _)) ↦
          MeasurableSpace.comap (g idx) inferInstance) idx (puShockIndexSet_mono hidx)
    have ih' := ih.mono hsub le_rfl
    have hmem := mem_puShockIndexSet_of_lt (T := T) (Nat.lt_succ_self k)
    dsimp only [evalPuStateRaw]
    exact measurable_puClosedLoopStep _ D (K k) (meanTrajectory D.ceEstA D.ceEstB μ₀ v k)
      (v k) ih' (fun i ↦ hcoord (k + 1) (some (k, some i)) (hmem.2 i))
      (hcoord (k + 1) (some (k, none)) hmem.1)

private lemma evalPuStateRaw_congr {n m T : ℕ} (D : TrajectoryDataset n m T)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    (s₁ s₂ : Option (ℕ × Option (Fin T)) → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (h : ∀ idx ∈ puShockIndexSet T k, s₁ idx = s₂ idx) :
    evalPuStateRaw D μ₀ K v k s₁ = evalPuStateRaw D μ₀ K v k s₂ := by
  induction k with
  | zero =>
    simp only [evalPuStateRaw]
    rw [h none (Finset.mem_insert_self none _)]
  | succ k ih =>
    have hmem := mem_puShockIndexSet_of_lt (T := T) (Nat.lt_succ_self k)
    have ih' := ih fun idx hidx ↦ h idx (puShockIndexSet_mono hidx)
    simp only [evalPuStateRaw, ih', h (some (k, none)) hmem.1]
    congr 2
    ext r i
    rw [h (some (k, some i)) (hmem.2 i)]

private lemma evalPuStateRaw_eq {n m T : ℕ} {Ω : Type*} (D : TrajectoryDataset n m T)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    (x₀ : Ω → Fin n → ℝ) (Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ) (ξ : ℕ → Ω → Fin n → ℝ)
    (k : ℕ) (ω : Ω) :
    evalPuStateRaw D μ₀ K v k (fun idx ↦ puTrajNoiseFamily x₀ Ξ ξ idx ω) =
      puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [evalPuStateRaw, puStochasticStateTraj_succ, ih, puTrajNoiseFamily_some_none,
      puTrajNoiseFamily_some_some]
    congr 2

private lemma iIndepFun_puStepNoiseFamily_traj {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hT : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ) (k : ℕ) :
    iIndepFun (puStepNoiseFamily (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k) (Ξ k) (ξ k)) P := by
  classical
  have hx₀_meas : AEMeasurable (fun ω ↦ WithLp.toLp 2 (x₀ ω)) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun r ↦ (hT.2.2.1 r).aestronglyMeasurable.aemeasurable)
  have hfam_meas : ∀ idx, AEMeasurable (puTrajNoiseFamily x₀ Ξ ξ idx) P := by
    rintro (⟨⟩ | ⟨j, ⟨⟩ | i⟩)
    · exact hx₀_meas
    · exact (hT.2.2.2.2.2.1 j).aemeasurable
    · exact (hT.2.2.2.2.2.2.1 j i).aemeasurable
  let g : (idx : Option (ℕ × Option (Fin T))) → Ω → EuclideanSpace ℝ (Fin n) :=
    fun idx ↦ (hfam_meas idx).mk _
  have hg_eq : ∀ idx, puTrajNoiseFamily x₀ Ξ ξ idx =ᵐ[P] g idx :=
    fun idx ↦ (hfam_meas idx).ae_eq_mk
  have hg_meas : ∀ idx, Measurable (g idx) := fun idx ↦ (hfam_meas idx).measurable_mk
  have hg_indep : iIndep (fun idx ↦ MeasurableSpace.comap (g idx) inferInstance) P :=
    ((iIndepFun_congr hg_eq).mp hT.2.2.2.2.2.2.2).iIndep
  let S : Option (Option (Fin T)) → Set (Option (ℕ × Option (Fin T)))
    | none => (puShockIndexSet T k : Set _)
    | some none => {some (k, none)}
    | some (some i) => {some (k, some i)}
  have hS : Pairwise fun a b ↦ Disjoint (S a) (S b) := by
    intro a b hab
    rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j)
    · exact (hab rfl).elim
    · exact Set.disjoint_singleton_right.mpr
        (by simpa [S, Finset.mem_coe] using puShockIndexSet_disjoint_step.1)
    · exact Set.disjoint_singleton_right.mpr
        (by simpa [S, Finset.mem_coe] using puShockIndexSet_disjoint_step.2 j)
    · exact Set.disjoint_singleton_left.mpr
        (by simpa [S, Finset.mem_coe] using puShockIndexSet_disjoint_step.1)
    · exact (hab rfl).elim
    · simp [S]
    · exact Set.disjoint_singleton_left.mpr
        (by simpa [S, Finset.mem_coe] using puShockIndexSet_disjoint_step.2 i)
    · simp [S]
    · simp [S, show i ≠ j from fun h ↦ hab (by subst h; rfl)]
  have hsup_ind :=
    iIndep_biSup_of_pairwise_disjoint (fun idx ↦ (hg_meas idx).comap_le) hg_indep S hS
  let f' : Option (Option (Fin T)) → Ω → EuclideanSpace ℝ (Fin n)
    | none => fun ω ↦ WithLp.toLp 2 (evalPuStateRaw D μ₀ K v k (fun idx ↦ g idx ω))
    | some none => g (some (k, none))
    | some (some i) => g (some (k, some i))
  have hf'_le : ∀ a, MeasurableSpace.comap (f' a) inferInstance ≤
      ⨆ idx ∈ S a, MeasurableSpace.comap (g idx) inferInstance := by
    rintro (⟨⟩ | ⟨⟨⟩ | i⟩)
    · refine Measurable.comap_le ?_
      exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
        (measurable_evalPuStateRaw D μ₀ K v g k)
    · exact le_iSup₂ (f := fun idx (_ : idx ∈ S (some none)) ↦
        MeasurableSpace.comap (g idx) inferInstance) (some (k, none)) rfl
    · exact le_iSup₂ (f := fun idx (_ : idx ∈ S (some (some i))) ↦
        MeasurableSpace.comap (g idx) inferInstance) (some (k, some i)) rfl
  have hf'_indep : iIndepFun f' P :=
    (iIndepFun_iff_iIndep _ _ _).mpr (iIndep_of_iIndep_of_le hsup_ind hf'_le)
  refine (iIndepFun_congr ?_).mpr hf'_indep
  rintro (⟨⟩ | ⟨⟨⟩ | i⟩)
  · have hae : ∀ᶠ ω in ae P,
        ∀ i ∈ puShockIndexSet T k, puTrajNoiseFamily x₀ Ξ ξ i ω = g i ω :=
      (Finset.eventually_all _).mpr fun i _ ↦ hg_eq i
    filter_upwards [hae] with ω hω
    simp only [puStepNoiseFamily_none, f']
    congr 1
    rw [← evalPuStateRaw_eq D μ₀ K v x₀ Ξ ξ k ω]
    exact evalPuStateRaw_congr D μ₀ K v _ _ k hω
  · simpa [puStepNoiseFamily_some_none, f'] using hg_eq (some (k, none))
  · simpa [puStepNoiseFamily_some_some, f'] using hg_eq (some (k, some i))

/-- Under `IsPUTrajNoiseRealization`, every step $k$ satisfies the single-step hypothesis
`IsPUStepNoiseRealization` at `(meanTrajectory ... k, puCovTrajectory ... k)`. -/
theorem isPUStepNoiseRealization_puStochasticStateTraj {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hT : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ) (k : ℕ) :
    IsPUStepNoiseRealization
      (meanTrajectory D.ceEstA D.ceEstB μ₀ v k)
      (puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀ (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v k)
      Pξ P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k) (Ξ k) (ξ k) := by
  induction k with
  | zero =>
    refine ⟨hT.2.1, hT.2.2.1, ?_, ?_, hT.2.2.2.2.2.1 0, hT.2.2.2.2.2.2.1 0,
      iIndepFun_puStepNoiseFamily_traj D μ₀ P₀ Pξ K v hT 0⟩
    · simpa [puStochasticStateTraj_zero, meanTrajectory_zero] using hT.2.2.2.1
    · simpa [puStochasticStateTraj_zero, puCovTrajectory_zero] using hT.2.2.2.2.1
  | succ k ih =>
    have hm := puNextState_moments D (K k) (meanTrajectory D.ceEstA D.ceEstB μ₀ v k)
      (puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀ (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v k)
      Pξ (v k) ih
    refine ⟨hT.2.1, hm.1, ?_, ?_, hT.2.2.2.2.2.1 (k + 1), hT.2.2.2.2.2.2.1 (k + 1),
      iIndepFun_puStepNoiseFamily_traj D μ₀ P₀ Pξ K v hT (k + 1)⟩
    · simpa [puStochasticStateTraj_succ, meanTrajectory_succ] using hm.2.1
    · simpa [puStochasticStateTraj_succ, puCovTrajectory_succ] using hm.2.2

/-- Coordinatewise $L^2$ integrability of `puStochasticStateTraj` at every step `k`. -/
theorem memLp_puStochasticStateTraj {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hT : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ) (k : ℕ) (r : Fin n) :
    MemLp (fun ω ↦ puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k ω r) 2 P :=
  (isPUStepNoiseRealization_puStochasticStateTraj D μ₀ P₀ Pξ K v hT k).2.1 r

/-- Mean propagation for `puStochasticStateTraj`:
`vecMean P (X k) = meanTrajectory D.ceEstA D.ceEstB μ₀ v k`. -/
theorem vecMean_puStochasticStateTraj {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hT : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ) (k : ℕ) :
    vecMean P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k) =
      meanTrajectory D.ceEstA D.ceEstB μ₀ v k :=
  (isPUStepNoiseRealization_puStochasticStateTraj D μ₀ P₀ Pξ K v hT k).2.2.1

/-- Multi-step closed-loop covariance propagation `eq:PU_cov_dynamics` under per-step
i.i.d. resampled `(Ξ k, ξ k)`:
`puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀ μ v k = vecCov P (X k)`. -/
theorem vecCov_puStochasticStateTraj {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hT : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ) (k : ℕ) :
    puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀ (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v k =
      vecCov P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k) :=
  (isPUStepNoiseRealization_puStochasticStateTraj D μ₀ P₀ Pξ K v hT k).2.2.2.1.symm

/-- Mean identity for `puStochasticFeedbackInput` (`eq:controlCovariances`). -/
theorem vecMean_puStochasticFeedbackInput {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hT : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ) (k : ℕ) :
    vecMean P (puStochasticFeedbackInput D μ₀ K v x₀ Ξ ξ k) = v k := by
  have hStep := isPUStepNoiseRealization_puStochasticStateTraj D μ₀ P₀ Pξ K v hT k
  have : IsProbabilityMeasure P := hStep.2.2.2.2.1.isProbabilityMeasure
  simp only [puStochasticFeedbackInput_def]
  exact vecMean_affineControlLaw (K k) _ (v k) hStep.2.1 hStep.2.2.1

/-- Covariance identity $\Sigma_{u_k} = K_k \Sigma_k K_k^\top$ for `puStochasticFeedbackInput`
(`eq:controlCovariances`). -/
theorem vecCov_puStochasticFeedbackInput {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hT : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ) (k : ℕ) :
    vecCov P (puStochasticFeedbackInput D μ₀ K v x₀ Ξ ξ k) =
      K k *
        puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀ (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v k *
        (K k)ᵀ := by
  have hStep := isPUStepNoiseRealization_puStochasticStateTraj D μ₀ P₀ Pξ K v hT k
  have : IsProbabilityMeasure P := hStep.2.2.2.2.1.isProbabilityMeasure
  simp only [puStochasticFeedbackInput_def]
  rw [vecCov_affineControlLaw (K k) _ (v k) hStep.2.1, hStep.2.2.2.1]

/-- Cross-covariance identity $\Sigma_{x_k, u_k} = \Sigma_k K_k^\top$ for
`puStochasticFeedbackInput` (`eq:controlCovariances`). -/
theorem vecCrossCov_puStochasticStateTraj_feedbackInput {n m T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (D : TrajectoryDataset n m T) (μ₀ : Fin n → ℝ) (P₀ Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {Ξ : ℕ → Ω → Matrix (Fin n) (Fin T) ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hT : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ) (k : ℕ) :
    vecCrossCov P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k)
        (puStochasticFeedbackInput D μ₀ K v x₀ Ξ ξ k) =
      puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀ (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v k *
        (K k)ᵀ := by
  have hStep := isPUStepNoiseRealization_puStochasticStateTraj D μ₀ P₀ Pξ K v hT k
  have : IsProbabilityMeasure P := hStep.2.2.2.2.1.isProbabilityMeasure
  simp only [puStochasticFeedbackInput_def]
  rw [vecCrossCov_affineControlLaw (K k) _ (v k) hStep.2.1, hStep.2.2.2.1]

end MultiStepStochasticPU

/-- Unconditional non-degenerate `Fin 2` joint-hypothesis witness for `IsPUTrajNoiseRealization`,
`IsPUStepNoiseRealization`, and the multi-step stochastic PU mean/covariance propagation theorems
(`vecMean_puStochasticStateTraj`, `vecCov_puStochasticStateTraj`,
`vecMean_puStochasticFeedbackInput`, `vecCov_puStochasticFeedbackInput`,
`vecCrossCov_puStochasticStateTraj_feedbackInput`) with `Nontrivial Ω`, controllable `A ≠ 0`,
`B ≠ 0`, `D.HasPEData`, `D.IsRealizationOf A B`, `D.Ξ0T ≠ 0`, `P₀.PosDef` with `P₀ 0 1 ≠ 0`,
`Pξ.PosDef`, and `μ₀ ≠ 0`. -/
theorem exists_puStochastic_fin_two_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (D : TrajectoryDataset 2 2 4)
      (μ₀ : Fin 2 → ℝ) (P₀ Pξ : Matrix (Fin 2) (Fin 2) ℝ)
      (K : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℕ → Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (Ξ : ℕ → Ω → Matrix (Fin 2) (Fin 4) ℝ)
      (ξ : ℕ → Ω → Fin 2 → ℝ),
      Matrix.IsControllable A B ∧ A ≠ 0 ∧ B ≠ 0 ∧
        D.HasPEData ∧ D.IsRealizationOf A B ∧ D.Ξ0T ≠ 0 ∧
        μ₀ ≠ 0 ∧ P₀.PosDef ∧ P₀ 0 1 ≠ 0 ∧ Pξ.PosDef ∧
        IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ ∧
        (∀ k, IsPUStepNoiseRealization
          (meanTrajectory D.ceEstA D.ceEstB μ₀ v k)
          (puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀
            (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v k)
          Pξ P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k) (Ξ k) (ξ k)) ∧
        (∀ k, vecMean P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k) =
          meanTrajectory D.ceEstA D.ceEstB μ₀ v k) ∧
        (∀ k, puCovTrajectory D.ceEstA D.ceEstB Pξ D K P₀
            (meanTrajectory D.ceEstA D.ceEstB μ₀ v) v k =
          vecCov P (puStochasticStateTraj D μ₀ K v x₀ Ξ ξ k)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let uData : Fin 4 → Fin 2 → ℝ := fun k ↦
    if k = 0 then ![1, 0] else if k = 1 then ![0, 1] else 0
  let xData : Fin 5 → Fin 2 → ℝ := fun k ↦
    if k.val = 2 then ![1, 0] else if k.val = 3 then ![0, 1] else 0
  let ξData : Fin 4 → Fin 2 → ℝ := fun k ↦ xData k.succ - A *ᵥ xData k.castSucc - B *ᵥ uData k
  let D : TrajectoryDataset 2 2 4 := ⟨uData, xData, ξData⟩
  let μ₀ : Fin 2 → ℝ := ![1, 0]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let Pξ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 2 : ℝ) • 1
  let v : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  have hCtrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    exact fun w _ ↦ by simpa [B] using Matrix.mulVec_mem_reachableSubmodule A B w
  have hA_ne : A ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [A] at this
  have hB_ne : B ≠ 0 := one_ne_zero
  have hSS : D.Smat * D.Smatᵀ = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [D, TrajectoryDataset.Smat_def, uData, xData, Matrix.mul_apply, Fin.sum_univ_four]
  have hPE : D.HasPEData := by
    have hUnit : IsUnit (D.Smat * D.Smatᴴ) := by
      change IsUnit (D.Smat * D.Smatᵀ)
      rw [hSS]
      exact isUnit_one
    rw [TrajectoryDataset.hasPEData_iff]
    simpa [Fintype.card_sum, Fintype.card_fin] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card D.Smat).mp hUnit
  have hReal : D.IsRealizationOf A B := fun k ↦ by
    ext i
    simp [D, ξData]
  have hΞ_ne : D.Ξ0T ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 4) ℝ ↦ M 0 1) h
    norm_num [D, ξData, uData, xData, A, B, Matrix.mulVec, dotProduct] at this
  have hμ_ne : μ₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    norm_num [μ₀] at this
  have hP₀_pd : P₀.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P₀], fun x hx ↦ ?_⟩
    have hsum : star x ⬝ᵥ (P₀ *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, P₀, Fin.sum_univ_two]
      ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hP₀_off : P₀ 0 1 ≠ 0 := by norm_num [P₀]
  let μFam : Option (ℕ × Option (Fin 4)) → Measure (EuclideanSpace ℝ (Fin 2))
    | none => multivariateGaussian (WithLp.toLp 2 μ₀) P₀
    | some _ => multivariateGaussian 0 Pξ
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟩ | ⟨k, ⟨⟩ | i⟩) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Option (ℕ × Option (Fin 4)) ↦ EuclideanSpace ℝ (Fin 2)) μFam
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (X none ω).ofLp
  let Ξ : ℕ → Ω → Matrix (Fin 2) (Fin 4) ℝ :=
    fun k ω ↦ Matrix.of fun r i ↦ (X (some (k, some i)) ω) r
  let ξ : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (some (k, none)) ω).ofLp
  have hx₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω))
      (multivariateGaussian (WithLp.toLp 2 μ₀) P₀) P := by
    simpa [x₀, μFam] using hX_law none
  have hx₀_mom := moments_of_hasLaw_multivariateGaussian hP₀_pd.posSemidef hx₀_law
  have hξ_law : ∀ k : ℕ, HasLaw (fun ω ↦ WithLp.toLp 2 (ξ k ω)) (multivariateGaussian 0 Pξ) P :=
    fun k ↦ by simpa [ξ, μFam] using hX_law (some (k, none))
  have hΞ_law : ∀ (k : ℕ) (i : Fin 4),
      HasLaw (fun ω ↦ WithLp.toLp 2 (fun r ↦ Ξ k ω r i)) (multivariateGaussian 0 Pξ) P :=
    fun k i ↦ by
      have h := hX_law (some (k, some i))
      simpa [Ξ, μFam] using h
  have hfam_eq : puTrajNoiseFamily x₀ Ξ ξ = X := by
    ext idx ω r
    rcases idx with ⟨⟩ | ⟨k, ⟨⟩ | i⟩ <;> rfl
  have hTraj : IsPUTrajNoiseRealization μ₀ P₀ Pξ P x₀ Ξ ξ :=
    ⟨hP₀_pd.posSemidef, Matrix.PosDef.one.posSemidef, hx₀_mom.1, hx₀_mom.2.1, hx₀_mom.2.2,
      hξ_law, hΞ_law, hfam_eq ▸ hX_ind⟩
  have hNontriv : Nontrivial Ω := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hconst : x₀ = fun _ ↦ x₀ ω₀ := funext fun ω ↦ congrArg x₀ (Subsingleton.elim ω ω₀)
    have h00 := congrFun (congrFun hx₀_mom.2.2 0) 0
    rw [hconst, vecCov_const] at h00
    norm_num [P₀] at h00
  exact ⟨A, B, D, μ₀, P₀, Pξ, K, v, Ω, mΩ, hNontriv, P, hP, x₀, Ξ, ξ,
    hCtrl, hA_ne, hB_ne, hPE, hReal, hΞ_ne, hμ_ne, hP₀_pd, hP₀_off, Matrix.PosDef.one, hTraj,
    fun k ↦ isPUStepNoiseRealization_puStochasticStateTraj D μ₀ P₀ Pξ K v hTraj k,
    fun k ↦ vecMean_puStochasticStateTraj D μ₀ P₀ Pξ K v hTraj k,
    fun k ↦ vecCov_puStochasticStateTraj D μ₀ P₀ Pξ K v hTraj k⟩

end Papers.arxiv_2408_02777
