module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.L2RhoAndLaplacian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Three Downstream Reward Models and Their Second Moments

Probability measures over downstream reward functions on a finite state-action space $S \times A$
equipped with a reference distribution $\rho$, together with exact second-moment matrices
$\mathbb{E}[r r^\top]$ and norm-moment integrability bounds:

1. **Random Gaussian (white-noise) rewards**: centered multivariate Gaussian measure
   `gaussianRewardMeasure ρ` on `EuclideanSpace ℝ (S × A)` with covariance `diag(ρ)⁻¹`.
2. **Random goal-reaching (Dirac) rewards**: discrete mixture `goalRewardMeasure ρ` sampling a
   goal state-action $(s^\star, a^\star) \sim \rho$ and placing reward $1 / \rho(s^\star, a^\star)$
   at $(s^\star, a^\star)$.
3. **Scattered random rewards**: compound Poisson point-process law `scatteredRewardMeasure ρ κ pw`
   sampling $N \sim \mathrm{Poisson}(\kappa)$, independent locations $(s_k, a_k) \sim \rho$, and
   independent weights $w_k \sim p_w$.

## Main declarations

- `Papers.arxiv_2502_10790.gaussianRewardMeasure`,
  `Papers.arxiv_2502_10790.gaussianReward_secondMoment`: Gaussian reward model and second moment
  $\mathbb{E}[r r^\top] = \mathrm{diag}(\rho)^{-1}$.
- `Papers.arxiv_2502_10790.goalReward`, `Papers.arxiv_2502_10790.goalRewardMeasure`,
  `Papers.arxiv_2502_10790.goalReward_secondMoment`: goal-reaching Dirac reward model, integral
  formula, and second moment $\mathbb{E}[r r^\top] = \mathrm{diag}(\rho)^{-1}$.
- `Papers.arxiv_2502_10790.scatteredTupleReward`, `Papers.arxiv_2502_10790.rhoMeasure`,
  `Papers.arxiv_2502_10790.scatteredCondMeasure`,
  `Papers.arxiv_2502_10790.scatteredRewardMeasure`,
  `Papers.arxiv_2502_10790.scatteredReward_secondMoment`: Poisson-scattered reward model and
  second moment
  $\kappa(\mu^2 + \sigma^2)\mathrm{diag}(\rho)^{-1} + (\kappa\mu)^2 \mathbf{1}\mathbf{1}^\top$.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 3 (`L637-765`) and
Proposition 11 (`prop:Err`, `L1277-1376`). All declarations use standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_10790

/-! ### Random Gaussian Reward Model -/

section GaussianRewardModel

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- For nonnegative weights `ρ`, the inverse diagonal matrix `diagRhoInv ρ` is positive
semidefinite. -/
theorem posSemidef_diagRhoInv {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) :
    (diagRhoInv ρ).PosSemidef := by
  rw [diagRhoInv_def]
  exact Matrix.PosSemidef.diagonal fun sa ↦ inv_nonneg.mpr (hρ sa)

variable [Fintype S] [Fintype A]

/-- Centered multivariate Gaussian reward distribution on `EuclideanSpace ℝ (S × A)` with
covariance matrix `diagRhoInv ρ`. -/
noncomputable def gaussianRewardMeasure (ρ : S × A → ℝ) :
    Measure (EuclideanSpace ℝ (S × A)) :=
  ProbabilityTheory.multivariateGaussian 0 (diagRhoInv ρ)

/-- Definitional formula for `gaussianRewardMeasure`. -/
lemma gaussianRewardMeasure_def (ρ : S × A → ℝ) :
    gaussianRewardMeasure ρ = ProbabilityTheory.multivariateGaussian 0 (diagRhoInv ρ) := (rfl)

/-- `gaussianRewardMeasure ρ` is a Gaussian measure. -/
instance isGaussian_gaussianRewardMeasure (ρ : S × A → ℝ) :
    IsGaussian (gaussianRewardMeasure ρ) := by
  rw [gaussianRewardMeasure_def]
  infer_instance

/-- `gaussianRewardMeasure ρ` is a probability measure. -/
instance isProbabilityMeasure_gaussianRewardMeasure (ρ : S × A → ℝ) :
    IsProbabilityMeasure (gaussianRewardMeasure ρ) :=
  inferInstance

/-- Every coordinate evaluation belongs to $L^p$ under `gaussianRewardMeasure ρ` for finite `p`. -/
theorem memLp_eval_gaussianRewardMeasure (ρ : S × A → ℝ) (sa : S × A)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun r : EuclideanSpace ℝ (S × A) ↦ r sa) p (gaussianRewardMeasure ρ) := by
  have hid : MemLp (id : EuclideanSpace ℝ (S × A) → EuclideanSpace ℝ (S × A)) p
      (gaussianRewardMeasure ρ) :=
    IsGaussian.memLp_id (gaussianRewardMeasure ρ) p hp
  simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) sa).comp_memLp' hid

/-- Every coordinate evaluation is integrable under `gaussianRewardMeasure ρ`. -/
theorem integrable_eval_gaussianRewardMeasure (ρ : S × A → ℝ) (sa : S × A) :
    Integrable (fun r : EuclideanSpace ℝ (S × A) ↦ r sa) (gaussianRewardMeasure ρ) :=
  memLp_one_iff_integrable.mp (memLp_eval_gaussianRewardMeasure ρ sa ENNReal.one_ne_top)

/-- Each reward coordinate has zero expectation under `gaussianRewardMeasure ρ`. -/
@[simp]
theorem integral_eval_gaussianRewardMeasure (ρ : S × A → ℝ) (sa : S × A) :
    ∫ r, r sa ∂(gaussianRewardMeasure ρ) = 0 := by
  have hproj : (fun r : EuclideanSpace ℝ (S × A) ↦ r sa) =
      fun r ↦ (EuclideanSpace.proj (𝕜 := ℝ) sa) r := by
    ext r
    simp
  rw [hproj, gaussianRewardMeasure_def,
    ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id
      (EuclideanSpace.proj (𝕜 := ℝ) sa),
    ProbabilityTheory.integral_id_multivariateGaussian, map_zero]

/-- Marginal Gaussian law of a single coordinate under `gaussianRewardMeasure ρ`. -/
theorem measurePreserving_eval_gaussianRewardMeasure {ρ : S × A → ℝ}
    (hρ : ∀ sa, 0 ≤ ρ sa) (sa : S × A) :
    MeasurePreserving (fun r : EuclideanSpace ℝ (S × A) ↦ r sa)
      (gaussianRewardMeasure ρ) (gaussianReal 0 ((ρ sa)⁻¹).toNNReal) := by
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := 0) (posSemidef_diagRhoInv hρ) (i := sa)
  simpa [gaussianRewardMeasure_def, diagRhoInv_apply] using hmp

/-- Pairwise products of reward coordinates are integrable under `gaussianRewardMeasure ρ`. -/
theorem integrable_mul_eval_gaussianRewardMeasure (ρ : S × A → ℝ) (i j : S × A) :
    Integrable (fun r : EuclideanSpace ℝ (S × A) ↦ r i * r j) (gaussianRewardMeasure ρ) :=
  ((memLp_eval_gaussianRewardMeasure ρ i (p := 2) (by norm_num)).integrable_mul
    (memLp_eval_gaussianRewardMeasure ρ j (p := 2) (by norm_num))).congr
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Entrywise second moment `E[r_i r_j] = (diag(ρ)⁻¹)_{i,j}` under `gaussianRewardMeasure ρ`. -/
theorem gaussianReward_secondMoment_apply {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    (i j : S × A) :
    ∫ r, r i * r j ∂(gaussianRewardMeasure ρ) = diagRhoInv ρ i j := by
  have hpsd : (diagRhoInv ρ).PosSemidef := posSemidef_diagRhoInv fun sa ↦ (hρ sa).le
  have hcov : cov[fun r : EuclideanSpace ℝ (S × A) ↦ r i, fun r ↦ r j;
      gaussianRewardMeasure ρ] = diagRhoInv ρ i j := by
    rw [gaussianRewardMeasure_def]
    exact ProbabilityTheory.covariance_eval_multivariateGaussian hpsd i j
  have hsub := ProbabilityTheory.covariance_eq_sub
    (memLp_eval_gaussianRewardMeasure ρ i (by norm_num))
    (memLp_eval_gaussianRewardMeasure ρ j (by norm_num))
  rw [hsub, integral_eval_gaussianRewardMeasure, integral_eval_gaussianRewardMeasure,
    mul_zero, sub_zero] at hcov
  exact hcov

/-- Matrix second moment `E[r rᵀ] = diag(ρ)⁻¹` under `gaussianRewardMeasure ρ`. -/
theorem gaussianReward_secondMoment {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) :
    Matrix.of (fun i j : S × A ↦ ∫ r, r i * r j ∂(gaussianRewardMeasure ρ)) = diagRhoInv ρ := by
  ext i j
  simp [gaussianReward_secondMoment_apply hρ]

/-- Any positive integer power of the supremum norm on `S × A → ℝ` is integrable under
`gaussianRewardMeasure ρ`. -/
private lemma integrable_pi_norm_pow_gaussianRewardMeasure (ρ : S × A → ℝ)
    {m : ℕ} (hm : m ≠ 0) :
    Integrable (fun r : EuclideanSpace ℝ (S × A) ↦ ‖(r : S × A → ℝ)‖ ^ m)
      (gaussianRewardMeasure ρ) := by
  have hid : Integrable (fun r : EuclideanSpace ℝ (S × A) ↦ ‖r‖ ^ m)
      (gaussianRewardMeasure ρ) :=
    (IsGaussian.memLp_id (gaussianRewardMeasure ρ) m (ENNReal.natCast_ne_top m)).integrable_norm_pow
      hm
  have hcont : Continuous (fun r : EuclideanSpace ℝ (S × A) ↦ ‖(r : S × A → ℝ)‖ ^ m) := by
    fun_prop
  refine hid.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg r)).mpr fun sa ↦ PiLp.norm_apply_le r sa

/-- Square of the supremum norm on `S × A → ℝ` is integrable under `gaussianRewardMeasure ρ`. -/
theorem integrable_norm_sq_gaussianRewardMeasure (ρ : S × A → ℝ) :
    Integrable (fun r : EuclideanSpace ℝ (S × A) ↦ ‖(r : S × A → ℝ)‖ ^ 2)
      (gaussianRewardMeasure ρ) :=
  integrable_pi_norm_pow_gaussianRewardMeasure ρ (by decide)

/-- Cube of the supremum norm on `S × A → ℝ` is integrable under `gaussianRewardMeasure ρ`. -/
theorem integrable_norm_cube_gaussianRewardMeasure (ρ : S × A → ℝ) :
    Integrable (fun r : EuclideanSpace ℝ (S × A) ↦ ‖(r : S × A → ℝ)‖ ^ 3)
      (gaussianRewardMeasure ρ) :=
  integrable_pi_norm_pow_gaussianRewardMeasure ρ (by decide)

end GaussianRewardModel

/-! ### Random Goal-Reaching (Dirac) Reward Model -/

section GoalRewardModel

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- Goal-reaching reward vector placing `(ρ saStar)⁻¹` at `saStar` and `0` elsewhere. -/
noncomputable def goalReward (ρ : S × A → ℝ) (saStar : S × A) : S × A → ℝ :=
  fun sa ↦ if sa = saStar then (ρ saStar)⁻¹ else 0

/-- Definitional formula for `goalReward`. -/
lemma goalReward_def (ρ : S × A → ℝ) (saStar : S × A) :
    goalReward ρ saStar = fun sa ↦ if sa = saStar then (ρ saStar)⁻¹ else 0 := (rfl)

/-- Entrywise evaluation of `goalReward`. -/
@[simp, grind =]
lemma goalReward_apply (ρ : S × A → ℝ) (saStar sa : S × A) :
    goalReward ρ saStar sa = if sa = saStar then (ρ saStar)⁻¹ else 0 := (rfl)

/-- Goal-reaching reward law on `S × A → ℝ`, sampling `saStar ~ ρ` and emitting
`goalReward ρ saStar`. -/
noncomputable def goalRewardMeasure (ρ : S × A → ℝ) : Measure (S × A → ℝ) :=
  Measure.sum fun saStar : S × A ↦ ENNReal.ofReal (ρ saStar) • Measure.dirac (goalReward ρ saStar)

/-- Definitional formula for `goalRewardMeasure`. -/
lemma goalRewardMeasure_def (ρ : S × A → ℝ) :
    goalRewardMeasure ρ =
      Measure.sum fun saStar : S × A ↦
        ENNReal.ofReal (ρ saStar) • Measure.dirac (goalReward ρ saStar) := (rfl)

/-- Every Banach-space-valued function on `S × A → ℝ` is integrable under `goalRewardMeasure ρ`. -/
theorem integrable_goalRewardMeasure [Finite S] [Finite A] {E : Type*} [NormedAddCommGroup E]
    (ρ : S × A → ℝ) (F : (S × A → ℝ) → E) :
    Integrable F (goalRewardMeasure ρ) := by
  cases nonempty_fintype S
  cases nonempty_fintype A
  rw [goalRewardMeasure_def]
  exact integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) (hasSum_fintype _).summable

section FintypeGoal

variable [Fintype S] [Fintype A]

/-- Unit-mass normalization `∑ sa, ρ sa * goalReward ρ saStar sa = 1` when `ρ` is nowhere zero. -/
theorem goalReward_sum_mul_eq_one {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) (saStar : S × A) :
    ∑ sa : S × A, ρ sa * goalReward ρ saStar sa = 1 := by
  simp [goalReward_apply, mul_ite, hρ saStar]

/-- Feature correlation `∑ sa, ρ sa * goalReward ρ saStar sa * φ sa = φ saStar` when `ρ` is
nowhere zero. -/
theorem goalReward_feature_corr {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) (saStar : S × A)
    (φ : S × A → ℝ) :
    ∑ sa : S × A, ρ sa * goalReward ρ saStar sa * φ sa = φ saStar := by
  rw [Finset.sum_eq_single saStar]
  · simp [hρ saStar]
  · intro sa _ hsa
    simp [hsa]
  · simp

/-- `L²(ρ)` inner product of `goalReward ρ saStar` with any feature `φ` evaluates `φ saStar`. -/
theorem l2RhoInner_goalReward {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) (saStar : S × A)
    (φ : S × A → ℝ) :
    l2RhoInner ρ (goalReward ρ saStar) φ = φ saStar := by
  rw [l2RhoInner_def]
  exact goalReward_feature_corr hρ saStar φ

/-- `goalRewardMeasure ρ` is a probability measure whenever `ρ` is a probability distribution. -/
theorem isProbabilityMeasure_goalRewardMeasure {ρ : S × A → ℝ} (hρ : IsProbDist ρ) :
    IsProbabilityMeasure (goalRewardMeasure ρ) := by
  refine ⟨?_⟩
  rw [goalRewardMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp [hρ.sum_ofReal]

/-- Exact finite-sum evaluation of expectations under `goalRewardMeasure ρ`. -/
theorem integral_goalRewardMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) (F : (S × A → ℝ) → E) :
    ∫ r, F r ∂(goalRewardMeasure ρ) = ∑ saStar : S × A, ρ saStar • F (goalReward ρ saStar) := by
  have hint : Integrable F (goalRewardMeasure ρ) := integrable_goalRewardMeasure ρ F
  rw [goalRewardMeasure_def] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun saStar _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hρ saStar)]

end FintypeGoal

/-- Entrywise second moment `E[r_i r_j] = (diag(ρ)⁻¹)_{i,j}` under `goalRewardMeasure ρ`. -/
theorem goalReward_secondMoment_apply [Finite S] [Finite A] {ρ : S × A → ℝ}
    (hρ : ∀ sa, 0 < ρ sa) (i j : S × A) :
    ∫ r, r i * r j ∂(goalRewardMeasure ρ) = diagRhoInv ρ i j := by
  cases nonempty_fintype S
  cases nonempty_fintype A
  rw [integral_goalRewardMeasure (fun sa ↦ (hρ sa).le)]
  simp only [smul_eq_mul, goalReward_apply, diagRhoInv_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hne : ρ i ≠ 0 := (hρ i).ne'
      field_simp [hne]
    · intro saStar _ hsa
      simp [Ne.symm hsa]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun saStar _ ↦ ?_
    by_cases hi : i = saStar
    · subst hi
      simp [Ne.symm hij]
    · simp [hi]

/-- Matrix second moment `E[r rᵀ] = diag(ρ)⁻¹` under `goalRewardMeasure ρ`. -/
theorem goalReward_secondMoment [Finite S] [Finite A] {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) :
    Matrix.of (fun i j : S × A ↦ ∫ r, r i * r j ∂(goalRewardMeasure ρ)) = diagRhoInv ρ := by
  ext i j
  simp [goalReward_secondMoment_apply hρ]

end GoalRewardModel

/-! ### Poisson Moment Identities -/

section PoissonMoments

/-- Polynomial moments are summable against the Poisson probability mass function. -/
theorem summable_poisson_mul_pow (κ : ℝ≥0) (m : ℕ) :
    Summable fun n : ℕ ↦ (ProbabilityTheory.poissonMeasure κ).real {n} * (n : ℝ) ^ m := by
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ) ^ m) (ProbabilityTheory.poissonMeasure κ) := by
    simpa [Real.rpow_natCast] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure κ (Nat.cast_nonneg m)
  rw [ProbabilityTheory.integrable_poissonMeasure_iff] at hint
  refine hint.congr fun n ↦ ?_
  rw [ProbabilityTheory.poissonMeasure_real_singleton,
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) m)]

/-- Series form of the first moment of `poissonMeasure κ`. -/
theorem hasSum_poissonMeasure_expect (κ : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (ProbabilityTheory.poissonMeasure κ).real {n} * (n : ℝ)) (κ : ℝ) := by
  simpa [ProbabilityTheory.poissonMeasure_real_singleton] using
    TauCeti.Probability.hasSum_descFactorial_poissonMeasure κ 1

/-- Infinite-sum form of the first moment of `poissonMeasure κ`. -/
theorem tsum_poissonMeasure_expect (κ : ℝ≥0) :
    (∑' n : ℕ, (ProbabilityTheory.poissonMeasure κ).real {n} * (n : ℝ)) = (κ : ℝ) :=
  (hasSum_poissonMeasure_expect κ).tsum_eq

/-- Real cast identity `(n.descFactorial 2 : ℝ) = n * (n - 1)` for all `n : ℕ`. -/
private lemma nat_descFactorial_two_cast (n : ℕ) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · simp [Nat.descFactorial_succ]
    ring

/-- Series form of the second factorial moment `E[N(N - 1)] = κ²` of `poissonMeasure κ`. -/
theorem hasSum_poissonMeasure_factorialTwo (κ : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (ProbabilityTheory.poissonMeasure κ).real {n} * ((n : ℝ) * ((n : ℝ) - 1)))
      ((κ : ℝ) ^ 2) := by
  have h := TauCeti.Probability.hasSum_descFactorial_poissonMeasure κ 2
  refine h.congr_fun fun n ↦ ?_
  rw [ProbabilityTheory.poissonMeasure_real_singleton, nat_descFactorial_two_cast]

/-- Infinite-sum form of the second factorial moment of `poissonMeasure κ`. -/
theorem tsum_poissonMeasure_factorialTwo (κ : ℝ≥0) :
    (∑' n : ℕ, (ProbabilityTheory.poissonMeasure κ).real {n} * ((n : ℝ) * ((n : ℝ) - 1))) =
      (κ : ℝ) ^ 2 :=
  (hasSum_poissonMeasure_factorialTwo κ).tsum_eq

/-- Second factorial moment `E[N(N - 1)] = κ²` of `N ~ Poisson(κ)`. -/
theorem poissonMeasure_factorialTwo_expect_eq (κ : ℝ≥0) :
    ∫ n, (n : ℝ) * ((n : ℝ) - 1) ∂(ProbabilityTheory.poissonMeasure κ) = (κ : ℝ) ^ 2 := by
  rw [ProbabilityTheory.integral_poissonMeasure]
  simp_rw [smul_eq_mul, ← ProbabilityTheory.poissonMeasure_real_singleton]
  exact tsum_poissonMeasure_factorialTwo κ

end PoissonMoments

/-! ### Scattered Random Reward Model -/

section ScatteredRewardModel

section TupleDefs

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- Realization of an `n`-point scattered reward from locations `pts` and weights `ws`. -/
noncomputable def scatteredTupleReward (ρ : S × A → ℝ) {n : ℕ}
    (pts : Fin n → S × A) (ws : Fin n → ℝ) : S × A → ℝ :=
  fun sa ↦ ∑ k : Fin n, if sa = pts k then ws k / ρ (pts k) else 0

/-- Definitional formula for `scatteredTupleReward`. -/
lemma scatteredTupleReward_def (ρ : S × A → ℝ) {n : ℕ}
    (pts : Fin n → S × A) (ws : Fin n → ℝ) :
    scatteredTupleReward ρ pts ws =
      fun sa ↦ ∑ k : Fin n, if sa = pts k then ws k / ρ (pts k) else 0 := (rfl)

/-- Entrywise evaluation of `scatteredTupleReward`. -/
@[simp, grind =]
lemma scatteredTupleReward_apply (ρ : S × A → ℝ) {n : ℕ}
    (pts : Fin n → S × A) (ws : Fin n → ℝ) (sa : S × A) :
    scatteredTupleReward ρ pts ws sa =
      ∑ k : Fin n, if sa = pts k then ws k / ρ (pts k) else 0 := (rfl)

/-- Feature correlation `∑ sa, ρ sa * r sa * φ sa = ∑ k, ws k * φ (pts k)` for an `n`-point
scattered reward when `ρ` is nowhere zero. -/
theorem scatteredTupleReward_feature_corr [Fintype S] [Fintype A] {ρ : S × A → ℝ}
    (hρ : ∀ sa, ρ sa ≠ 0) {n : ℕ} (pts : Fin n → S × A) (ws : Fin n → ℝ) (φ : S × A → ℝ) :
    ∑ sa : S × A, ρ sa * scatteredTupleReward ρ pts ws sa * φ sa =
      ∑ k : Fin n, ws k * φ (pts k) := by
  simp_rw [scatteredTupleReward_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (pts k)]
  · simp only [↓reduceIte]
    have hne : ρ (pts k) ≠ 0 := hρ (pts k)
    field_simp [hne]
  · intro sa _ hsa
    simp [hsa]
  · simp

/-- `L²(ρ)` inner product of `scatteredTupleReward ρ pts ws` with `φ`. -/
theorem l2RhoInner_scatteredTupleReward [Fintype S] [Fintype A] {ρ : S × A → ℝ}
    (hρ : ∀ sa, ρ sa ≠ 0) {n : ℕ} (pts : Fin n → S × A) (ws : Fin n → ℝ) (φ : S × A → ℝ) :
    l2RhoInner ρ (scatteredTupleReward ρ pts ws) φ = ∑ k : Fin n, ws k * φ (pts k) := by
  rw [l2RhoInner_def]
  exact scatteredTupleReward_feature_corr hρ pts ws φ

end TupleDefs

section WeightMoments

/-- Mean `μ = ∫ w, w ∂pw` of a scalar weight distribution `pw`. -/
noncomputable def weightMean (pw : Measure ℝ) : ℝ :=
  ∫ w, w ∂pw

/-- Definitional formula for `weightMean`. -/
lemma weightMean_def (pw : Measure ℝ) : weightMean pw = ∫ w, w ∂pw := (rfl)

/-- Centered variance `σ² = ∫ w, (w - μ)² ∂pw` of a scalar weight distribution `pw`. -/
noncomputable def weightVar (pw : Measure ℝ) : ℝ :=
  ∫ w, (w - weightMean pw) ^ 2 ∂pw

/-- Definitional formula for `weightVar`. -/
lemma weightVar_def (pw : Measure ℝ) :
    weightVar pw = ∫ w, (w - weightMean pw) ^ 2 ∂pw := (rfl)

/-- Nonnegativity `0 ≤ weightVar pw`. -/
theorem weightVar_nonneg (pw : Measure ℝ) : 0 ≤ weightVar pw :=
  integral_nonneg fun w ↦ sq_nonneg (w - weightMean pw)

/-- Second-moment integrability under a probability measure implies first-moment integrability. -/
theorem integrable_id_of_integrable_sq {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) pw) :
    Integrable (fun w : ℝ ↦ w) pw := by
  refine ((integrable_const (1 : ℝ)).add hpw2).mono' aestronglyMeasurable_id
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|w| - 1), sq_abs w, abs_nonneg w]

/-- Second moment decomposition `∫ w, w² ∂pw = μ² + σ²` for a probability measure `pw` with
finite second moment. -/
theorem integral_sq_eq_weightMean_sq_add_weightVar {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) pw) :
    (∫ w, w ^ 2 ∂pw) = weightMean pw ^ 2 + weightVar pw := by
  have hpw1 : Integrable (fun w : ℝ ↦ w) pw := integrable_id_of_integrable_sq hpw2
  let μ := weightMean pw
  have hexp : (fun w : ℝ ↦ (w - μ) ^ 2) =
      fun w ↦ (w ^ 2 - 2 * μ * w) + μ ^ 2 := by
    ext w
    ring
  have hint_sub : Integrable (fun w : ℝ ↦ w ^ 2 - 2 * μ * w) pw :=
    hpw2.sub (hpw1.const_mul (2 * μ))
  have hvar : weightVar pw = (∫ w, w ^ 2 ∂pw) - μ ^ 2 := by
    rw [weightVar_def, show weightMean pw = μ from rfl, hexp,
      integral_add hint_sub (integrable_const (μ ^ 2)),
      integral_sub hpw2 (hpw1.const_mul (2 * μ)),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ w, w ^ 2 ∂pw) - 2 * μ * μ + μ ^ 2 = (∫ w, w ^ 2 ∂pw) - μ ^ 2
    ring
  linarith

end WeightMoments

section ScatteredMeasures

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Discrete measure on `S × A` with point masses `ρ(s, a)`. -/
noncomputable def rhoMeasure (ρ : S × A → ℝ) : Measure (S × A) :=
  Measure.sum fun sa : S × A ↦ ENNReal.ofReal (ρ sa) • Measure.dirac sa

/-- Definitional formula for `rhoMeasure`. -/
lemma rhoMeasure_def (ρ : S × A → ℝ) :
    rhoMeasure ρ = Measure.sum fun sa : S × A ↦ ENNReal.ofReal (ρ sa) • Measure.dirac sa := (rfl)

/-- `rhoMeasure ρ` is a finite measure on `S × A`. -/
instance isFiniteMeasure_rhoMeasure [Finite S] [Finite A] (ρ : S × A → ℝ) :
    IsFiniteMeasure (rhoMeasure ρ) := by
  cases nonempty_fintype S
  cases nonempty_fintype A
  refine ⟨?_⟩
  rw [rhoMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun sa _ ↦ ENNReal.ofReal_lt_top

/-- `rhoMeasure ρ` is a probability measure whenever `ρ` is a probability distribution. -/
theorem isProbabilityMeasure_rhoMeasure [Fintype S] [Fintype A] {ρ : S × A → ℝ}
    (hρ : IsProbDist ρ) :
    IsProbabilityMeasure (rhoMeasure ρ) := by
  refine ⟨?_⟩
  rw [rhoMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp [hρ.sum_ofReal]

/-- Exact finite-sum evaluation of integrals against `rhoMeasure ρ`. -/
theorem integral_rhoMeasure [Fintype S] [Fintype A] [DiscreteMeasurableSpace S]
    [DiscreteMeasurableSpace A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ρ : S × A → ℝ} (hρ : ∀ sa, 0 ≤ ρ sa) (g : S × A → E) :
    ∫ sa, g sa ∂(rhoMeasure ρ) = ∑ sa : S × A, ρ sa • g sa := by
  have hint : Integrable g (rhoMeasure ρ) := Integrable.of_finite
  rw [rhoMeasure_def] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hρ sa)]

variable [DecidableEq S] [DecidableEq A]

/-- Conditional law of an `n`-point scattered reward on `S × A → ℝ` given point count `n`. -/
noncomputable def scatteredCondMeasure (ρ : S × A → ℝ) (pw : Measure ℝ) (n : ℕ) :
    Measure (S × A → ℝ) :=
  ((Measure.pi fun _ : Fin n ↦ rhoMeasure ρ).prod (Measure.pi fun _ : Fin n ↦ pw)).map
    (fun p ↦ scatteredTupleReward ρ p.1 p.2)

/-- Definitional formula for `scatteredCondMeasure`. -/
lemma scatteredCondMeasure_def (ρ : S × A → ℝ) (pw : Measure ℝ) (n : ℕ) :
    scatteredCondMeasure ρ pw n =
      ((Measure.pi fun _ : Fin n ↦ rhoMeasure ρ).prod (Measure.pi fun _ : Fin n ↦ pw)).map
        (fun p ↦ scatteredTupleReward ρ p.1 p.2) := (rfl)

/-- Compound Poisson scattered random reward distribution on `S × A → ℝ` with intensity `κ` and
weight distribution `pw`. -/
noncomputable def scatteredRewardMeasure (ρ : S × A → ℝ) (κ : ℝ≥0) (pw : Measure ℝ) :
    Measure (S × A → ℝ) :=
  Measure.sum fun n : ℕ ↦ (ProbabilityTheory.poissonMeasure κ {n}) • scatteredCondMeasure ρ pw n

/-- Definitional formula for `scatteredRewardMeasure`. -/
lemma scatteredRewardMeasure_def (ρ : S × A → ℝ) (κ : ℝ≥0) (pw : Measure ℝ) :
    scatteredRewardMeasure ρ κ pw =
      Measure.sum fun n : ℕ ↦
        (ProbabilityTheory.poissonMeasure κ {n}) • scatteredCondMeasure ρ pw n := (rfl)

/-- Expectation against `scatteredRewardMeasure` expands as the Poisson-weighted series of
conditional `n`-point expectations. -/
theorem integral_scatteredRewardMeasure_eq_tsum_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : S × A → ℝ} {κ : ℝ≥0} {pw : Measure ℝ} {F : (S × A → ℝ) → E}
    (hF : Integrable F (scatteredRewardMeasure ρ κ pw)) :
    ∫ r, F r ∂(scatteredRewardMeasure ρ κ pw) =
      ∑' n : ℕ, (ProbabilityTheory.poissonMeasure κ).real {n} •
        ∫ r, F r ∂(scatteredCondMeasure ρ pw n) := by
  rw [scatteredRewardMeasure_def] at hF ⊢
  rw [integral_sum_measure hF]
  congr with n
  rw [integral_smul_measure]
  rfl

/-- Real-valued expectation against `scatteredRewardMeasure` as a Poisson-weighted series. -/
theorem integral_scatteredRewardMeasure_eq_tsum {ρ : S × A → ℝ} {κ : ℝ≥0} {pw : Measure ℝ}
    {F : (S × A → ℝ) → ℝ} (hF : Integrable F (scatteredRewardMeasure ρ κ pw)) :
    ∫ r, F r ∂(scatteredRewardMeasure ρ κ pw) =
      ∑' n : ℕ, (ProbabilityTheory.poissonMeasure κ).real {n} *
        ∫ r, F r ∂(scatteredCondMeasure ρ pw n) := by
  simpa [smul_eq_mul] using integral_scatteredRewardMeasure_eq_tsum_smul hF

/-- `scatteredCondMeasure ρ pw n` is a probability measure when `ρ` and `pw` are probability
distributions. -/
theorem isProbabilityMeasure_scatteredCondMeasure [Fintype S] [Fintype A] {ρ : S × A → ℝ}
    (hρ : IsProbDist ρ) (pw : Measure ℝ) [IsProbabilityMeasure pw] (n : ℕ) :
    IsProbabilityMeasure (scatteredCondMeasure ρ pw n) := by
  have : IsProbabilityMeasure (rhoMeasure ρ) := isProbabilityMeasure_rhoMeasure hρ
  rw [scatteredCondMeasure_def]
  infer_instance

/-- `scatteredRewardMeasure ρ κ pw` is a probability measure when `ρ` and `pw` are probability
distributions. -/
theorem isProbabilityMeasure_scatteredRewardMeasure [Fintype S] [Fintype A] {ρ : S × A → ℝ}
    (hρ : IsProbDist ρ) (κ : ℝ≥0) (pw : Measure ℝ) [IsProbabilityMeasure pw] :
    IsProbabilityMeasure (scatteredRewardMeasure ρ κ pw) := by
  have hcond : ∀ n, IsProbabilityMeasure (scatteredCondMeasure ρ pw n) :=
    fun n ↦ isProbabilityMeasure_scatteredCondMeasure hρ pw n
  refine ⟨?_⟩
  rw [scatteredRewardMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  calc (∑' n : ℕ, ProbabilityTheory.poissonMeasure κ {n})
      = ProbabilityTheory.poissonMeasure κ (⋃ n : ℕ, ({n} : Set ℕ)) :=
          (measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
            fun n ↦ measurableSet_singleton n).symm
    _ = ProbabilityTheory.poissonMeasure κ Set.univ := by
          congr 1
          ext n
          simp
    _ = 1 := measure_univ

variable [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A]

/-- Joint measurability of `scatteredTupleReward ρ` on `(Fin n → S × A) × (Fin n → ℝ)`. -/
private lemma measurable_scatteredTupleReward [Finite S] [Finite A] (ρ : S × A → ℝ) (n : ℕ) :
    Measurable fun p : (Fin n → S × A) × (Fin n → ℝ) ↦ scatteredTupleReward ρ p.1 p.2 := by
  rw [measurable_pi_iff]
  intro sa
  simp_rw [scatteredTupleReward_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hpt : Measurable fun p : (Fin n → S × A) × (Fin n → ℝ) ↦ p.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  have hw : Measurable fun p : (Fin n → S × A) × (Fin n → ℝ) ↦ p.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have hrho : Measurable fun p : (Fin n → S × A) × (Fin n → ℝ) ↦ ρ (p.1 k) :=
    Measurable.of_discrete.comp hpt
  have hset : MeasurableSet {p : (Fin n → S × A) × (Fin n → ℝ) | sa = p.1 k} := by
    have hsing : MeasurableSet ({sa} : Set (S × A)) := measurableSet_singleton sa
    simpa [Set.preimage, eq_comm] using hpt hsing
  exact Measurable.ite hset (hw.div hrho) measurable_const

variable [Fintype S] [Fintype A]

/-! ### Norm-Moment Integrability and Second Moment for Scattered Rewards -/

omit [MeasurableSpace S] [MeasurableSpace A]
  [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A] in
/-- Pointwise supremum-norm bound `‖scatteredTupleReward ρ pts ws‖ ≤ C * ∑ k, |ws k|`. -/
private lemma norm_scatteredTupleReward_le (ρ : S × A → ℝ) {n : ℕ}
    (pts : Fin n → S × A) (ws : Fin n → ℝ) :
    ‖scatteredTupleReward ρ pts ws‖ ≤
      (∑ x : S × A, |(ρ x)⁻¹|) * ∑ k : Fin n, |ws k| := by
  let C : ℝ := ∑ x : S × A, |(ρ x)⁻¹|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun x _ ↦ abs_nonneg _
  have hsum_nonneg : 0 ≤ ∑ k : Fin n, |ws k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC_nonneg hsum_nonneg)).mpr fun sa ↦ ?_
  rw [Real.norm_eq_abs, scatteredTupleReward_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  split_ifs with hsa
  · rw [div_eq_mul_inv, abs_mul, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (ws k))
    exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (ρ x)⁻¹) (Finset.mem_univ (pts k))
  · rw [abs_zero]
    exact mul_nonneg hC_nonneg (abs_nonneg (ws k))

/-- Cubic power-mean inequality `(∑ k : Fin n, a k) ^ 3 ≤ n ^ 2 * ∑ k : Fin n, a k ^ 3` for
nonnegative reals. -/
private lemma sum_cube_le_sq_mul_sum_cube {n : ℕ} {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k) :
    (∑ k : Fin n, a k) ^ 3 ≤ (n : ℝ) ^ 2 * ∑ k : Fin n, a k ^ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let s : ℝ := ∑ k : Fin n, a k
    have hs : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ ha k
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm : ∀ k : Fin n,
        0 ≤ (n : ℝ) ^ 3 * a k ^ 3 - 3 * (n : ℝ) * s ^ 2 * a k + 2 * s ^ 3 := fun k ↦ by
      have hfac : (n : ℝ) ^ 3 * a k ^ 3 - 3 * (n : ℝ) * s ^ 2 * a k + 2 * s ^ 3 =
          ((n : ℝ) * a k - s) ^ 2 * ((n : ℝ) * a k + 2 * s) := by ring
      have ha_pos : 0 ≤ (n : ℝ) * a k + 2 * s := by
        have := ha k
        positivity
      rw [hfac]
      exact mul_nonneg (sq_nonneg _) ha_pos
    have hsum : 0 ≤ ∑ k : Fin n,
        ((n : ℝ) ^ 3 * a k ^ 3 - 3 * (n : ℝ) * s ^ 2 * a k + 2 * s ^ 3) :=
      Finset.sum_nonneg fun k _ ↦ hterm k
    have hsimp : (∑ k : Fin n,
          ((n : ℝ) ^ 3 * a k ^ 3 - 3 * (n : ℝ) * s ^ 2 * a k + 2 * s ^ 3)) =
        (n : ℝ) * ((n : ℝ) ^ 2 * (∑ k : Fin n, a k ^ 3) - s ^ 3) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [s]
      ring
    rw [hsimp] at hsum
    have hsub : 0 ≤ (n : ℝ) ^ 2 * (∑ k : Fin n, a k ^ 3) - s ^ 3 :=
      nonneg_of_mul_nonneg_right hsum hn_pos
    linarith

/-- Square of the supremum norm is integrable under `scatteredRewardMeasure` when `pw` has
finite second moment. -/
theorem integrable_norm_sq_scatteredRewardMeasure {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (κ : ℝ≥0) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) pw) :
    Integrable (fun r : S × A → ℝ ↦ ‖r‖ ^ 2) (scatteredRewardMeasure ρ κ pw) := by
  have : IsProbabilityMeasure (rhoMeasure ρ) := isProbabilityMeasure_rhoMeasure hρ_prob
  let C : ℝ := ∑ x : S × A, |(ρ x)⁻¹|
  have hcond : ∀ n : ℕ, Integrable (fun r : S × A → ℝ ↦ ‖r‖ ^ 2)
        (scatteredCondMeasure ρ pw n) ∧
      (∫ r, ‖r‖ ^ 2 ∂(scatteredCondMeasure ρ pw n)) ≤
        C ^ 2 * (∫ w, w ^ 2 ∂pw) * (n : ℝ) ^ 2 := fun n ↦ by
    let μ1 := Measure.pi fun _ : Fin n ↦ rhoMeasure ρ
    let μ2 := Measure.pi fun _ : Fin n ↦ pw
    have hw_sum : Integrable (fun ws : Fin n → ℝ ↦ ∑ k : Fin n, (ws k) ^ 2) μ2 :=
      integrable_finsetSum Finset.univ fun k _ ↦
        MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n ↦ pw) (i := k) hpw2
    have hdom_int : Integrable
        (fun p : (Fin n → S × A) × (Fin n → ℝ) ↦
          C ^ 2 * (n : ℝ) * ∑ k : Fin n, (p.2 k) ^ 2)
        (μ1.prod μ2) :=
      (hw_sum.const_mul (C ^ 2 * (n : ℝ))).comp_snd μ1
    have hmeas_norm : Measurable (fun r : S × A → ℝ ↦ ‖r‖ ^ 2) :=
      continuous_norm.measurable.pow_const 2
    have hpw_le : ∀ p : (Fin n → S × A) × (Fin n → ℝ),
        ‖scatteredTupleReward ρ p.1 p.2‖ ^ 2 ≤
          C ^ 2 * (n : ℝ) * ∑ k : Fin n, (p.2 k) ^ 2 := fun p ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_scatteredTupleReward_le ρ p.1 p.2) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
        (fun k : Fin n ↦ |p.2 k|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      calc ‖scatteredTupleReward ρ p.1 p.2‖ ^ 2
          ≤ (C * ∑ k : Fin n, |p.2 k|) ^ 2 := h1
        _ = C ^ 2 * (∑ k : Fin n, |p.2 k|) ^ 2 := by ring
        _ ≤ C ^ 2 * ((n : ℝ) * ∑ k : Fin n, (p.2 k) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
        _ = C ^ 2 * (n : ℝ) * ∑ k : Fin n, (p.2 k) ^ 2 := by ring
    have hcomp_int : Integrable
        (fun p : (Fin n → S × A) × (Fin n → ℝ) ↦ ‖scatteredTupleReward ρ p.1 p.2‖ ^ 2)
        (μ1.prod μ2) :=
      hdom_int.mono' (hmeas_norm.comp (measurable_scatteredTupleReward ρ n)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hpw_le p)
    have hmap_int : Integrable (fun r : S × A → ℝ ↦ ‖r‖ ^ 2) (scatteredCondMeasure ρ pw n) := by
      rw [scatteredCondMeasure_def]
      exact (integrable_map_measure hmeas_norm.aestronglyMeasurable
        (measurable_scatteredTupleReward ρ n).aemeasurable).mpr hcomp_int
    refine ⟨hmap_int, ?_⟩
    rw [scatteredCondMeasure_def,
      integral_map (measurable_scatteredTupleReward ρ n).aemeasurable
        hmeas_norm.aestronglyMeasurable]
    calc (∫ p, ‖scatteredTupleReward ρ p.1 p.2‖ ^ 2 ∂(μ1.prod μ2))
        ≤ ∫ p, C ^ 2 * (n : ℝ) * ∑ k : Fin n, (p.2 k) ^ 2 ∂(μ1.prod μ2) :=
          integral_mono hcomp_int hdom_int hpw_le
      _ = C ^ 2 * (n : ℝ) * ∑ k : Fin n, ∫ ws, (ws k) ^ 2 ∂μ2 := by
          rw [integral_fun_snd (fun ws : Fin n → ℝ ↦
              C ^ 2 * (n : ℝ) * ∑ k : Fin n, (ws k) ^ 2),
            probReal_univ, one_smul, integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦
              MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n ↦ pw) (i := k) hpw2]
      _ = C ^ 2 * (∫ w, w ^ 2 ∂pw) * (n : ℝ) ^ 2 := by
          simp_rw [μ2, MeasureTheory.integral_comp_eval (μ := fun _ : Fin n ↦ pw)
            hpw2.aestronglyMeasurable, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  rw [scatteredRewardMeasure_def]
  refine integrable_sum_measure (fun n ↦ (hcond n).1.smul_measure (measure_ne_top _ _)) ?_
  have hdom_sum : Summable fun n : ℕ ↦
      (C ^ 2 * ∫ w, w ^ 2 ∂pw) * ((ProbabilityTheory.poissonMeasure κ).real {n} * (n : ℝ) ^ 2) :=
    (summable_poisson_mul_pow κ 2).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun r ↦ norm_nonneg _) (fun n ↦ ?_)
    hdom_sum
  rw [integral_smul_measure, smul_eq_mul]
  have hnorm_eq : (∫ r : S × A → ℝ, ‖‖r‖ ^ 2‖ ∂scatteredCondMeasure ρ pw n) =
      ∫ r : S × A → ℝ, ‖r‖ ^ 2 ∂scatteredCondMeasure ρ pw n :=
    integral_congr_ae (Filter.Eventually.of_forall fun r ↦ Real.norm_of_nonneg (sq_nonneg _))
  rw [hnorm_eq]
  have hp_nonneg : 0 ≤ (ProbabilityTheory.poissonMeasure κ {n}).toReal := ENNReal.toReal_nonneg
  calc (ProbabilityTheory.poissonMeasure κ {n}).toReal *
          ∫ r, ‖r‖ ^ 2 ∂(scatteredCondMeasure ρ pw n)
      ≤ (ProbabilityTheory.poissonMeasure κ {n}).toReal *
          (C ^ 2 * (∫ w, w ^ 2 ∂pw) * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hcond n).2 hp_nonneg
    _ = (C ^ 2 * ∫ w, w ^ 2 ∂pw) *
          ((ProbabilityTheory.poissonMeasure κ).real {n} * (n : ℝ) ^ 2) := by
        rw [measureReal_def]
        ring

/-- Cube of the supremum norm is integrable under `scatteredRewardMeasure` when `pw` has
finite absolute third moment. -/
theorem integrable_norm_cube_scatteredRewardMeasure {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (κ : ℝ≥0) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw3 : Integrable (fun w : ℝ ↦ |w| ^ 3) pw) :
    Integrable (fun r : S × A → ℝ ↦ ‖r‖ ^ 3) (scatteredRewardMeasure ρ κ pw) := by
  have : IsProbabilityMeasure (rhoMeasure ρ) := isProbabilityMeasure_rhoMeasure hρ_prob
  let C : ℝ := ∑ x : S × A, |(ρ x)⁻¹|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcond : ∀ n : ℕ, Integrable (fun r : S × A → ℝ ↦ ‖r‖ ^ 3)
        (scatteredCondMeasure ρ pw n) ∧
      (∫ r, ‖r‖ ^ 3 ∂(scatteredCondMeasure ρ pw n)) ≤
        C ^ 3 * (∫ w, |w| ^ 3 ∂pw) * (n : ℝ) ^ 3 := fun n ↦ by
    let μ1 := Measure.pi fun _ : Fin n ↦ rhoMeasure ρ
    let μ2 := Measure.pi fun _ : Fin n ↦ pw
    have hw_sum : Integrable (fun ws : Fin n → ℝ ↦ ∑ k : Fin n, |ws k| ^ 3) μ2 :=
      integrable_finsetSum Finset.univ fun k _ ↦
        MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n ↦ pw) (i := k) hpw3
    have hdom_int : Integrable
        (fun p : (Fin n → S × A) × (Fin n → ℝ) ↦
          C ^ 3 * (n : ℝ) ^ 2 * ∑ k : Fin n, |p.2 k| ^ 3)
        (μ1.prod μ2) :=
      (hw_sum.const_mul (C ^ 3 * (n : ℝ) ^ 2)).comp_snd μ1
    have hmeas_norm : Measurable (fun r : S × A → ℝ ↦ ‖r‖ ^ 3) :=
      continuous_norm.measurable.pow_const 3
    have hpw_le : ∀ p : (Fin n → S × A) × (Fin n → ℝ),
        ‖scatteredTupleReward ρ p.1 p.2‖ ^ 3 ≤
          C ^ 3 * (n : ℝ) ^ 2 * ∑ k : Fin n, |p.2 k| ^ 3 := fun p ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_scatteredTupleReward_le ρ p.1 p.2) 3
      have hcb := sum_cube_le_sq_mul_sum_cube (a := fun k : Fin n ↦ |p.2 k|) fun k ↦ abs_nonneg _
      calc ‖scatteredTupleReward ρ p.1 p.2‖ ^ 3
          ≤ (C * ∑ k : Fin n, |p.2 k|) ^ 3 := h1
        _ = C ^ 3 * (∑ k : Fin n, |p.2 k|) ^ 3 := by ring
        _ ≤ C ^ 3 * ((n : ℝ) ^ 2 * ∑ k : Fin n, |p.2 k| ^ 3) :=
            mul_le_mul_of_nonneg_left hcb (pow_nonneg hC 3)
        _ = C ^ 3 * (n : ℝ) ^ 2 * ∑ k : Fin n, |p.2 k| ^ 3 := by ring
    have hcomp_int : Integrable
        (fun p : (Fin n → S × A) × (Fin n → ℝ) ↦ ‖scatteredTupleReward ρ p.1 p.2‖ ^ 3)
        (μ1.prod μ2) :=
      hdom_int.mono' (hmeas_norm.comp (measurable_scatteredTupleReward ρ n)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
          exact hpw_le p)
    have hmap_int : Integrable (fun r : S × A → ℝ ↦ ‖r‖ ^ 3) (scatteredCondMeasure ρ pw n) := by
      rw [scatteredCondMeasure_def]
      exact (integrable_map_measure hmeas_norm.aestronglyMeasurable
        (measurable_scatteredTupleReward ρ n).aemeasurable).mpr hcomp_int
    refine ⟨hmap_int, ?_⟩
    rw [scatteredCondMeasure_def,
      integral_map (measurable_scatteredTupleReward ρ n).aemeasurable
        hmeas_norm.aestronglyMeasurable]
    calc (∫ p, ‖scatteredTupleReward ρ p.1 p.2‖ ^ 3 ∂(μ1.prod μ2))
        ≤ ∫ p, C ^ 3 * (n : ℝ) ^ 2 * ∑ k : Fin n, |p.2 k| ^ 3 ∂(μ1.prod μ2) :=
          integral_mono hcomp_int hdom_int hpw_le
      _ = C ^ 3 * (n : ℝ) ^ 2 * ∑ k : Fin n, ∫ ws, |ws k| ^ 3 ∂μ2 := by
          rw [integral_fun_snd (fun ws : Fin n → ℝ ↦
              C ^ 3 * (n : ℝ) ^ 2 * ∑ k : Fin n, |ws k| ^ 3),
            probReal_univ, one_smul, integral_const_mul,
            integral_finsetSum Finset.univ fun k _ ↦
              MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n ↦ pw) (i := k) hpw3]
      _ = C ^ 3 * (∫ w, |w| ^ 3 ∂pw) * (n : ℝ) ^ 3 := by
          simp_rw [μ2, MeasureTheory.integral_comp_eval (μ := fun _ : Fin n ↦ pw)
            hpw3.aestronglyMeasurable, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  rw [scatteredRewardMeasure_def]
  refine integrable_sum_measure (fun n ↦ (hcond n).1.smul_measure (measure_ne_top _ _)) ?_
  have hdom_sum : Summable fun n : ℕ ↦
      (C ^ 3 * ∫ w, |w| ^ 3 ∂pw) *
        ((ProbabilityTheory.poissonMeasure κ).real {n} * (n : ℝ) ^ 3) :=
    (summable_poisson_mul_pow κ 3).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun r ↦ norm_nonneg _) (fun n ↦ ?_)
    hdom_sum
  rw [integral_smul_measure, smul_eq_mul]
  have hnorm_eq : (∫ r : S × A → ℝ, ‖‖r‖ ^ 3‖ ∂scatteredCondMeasure ρ pw n) =
      ∫ r : S × A → ℝ, ‖r‖ ^ 3 ∂scatteredCondMeasure ρ pw n :=
    integral_congr_ae
      (Filter.Eventually.of_forall fun r ↦ Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3))
  rw [hnorm_eq]
  have hp_nonneg : 0 ≤ (ProbabilityTheory.poissonMeasure κ {n}).toReal := ENNReal.toReal_nonneg
  calc (ProbabilityTheory.poissonMeasure κ {n}).toReal *
          ∫ r, ‖r‖ ^ 3 ∂(scatteredCondMeasure ρ pw n)
      ≤ (ProbabilityTheory.poissonMeasure κ {n}).toReal *
          (C ^ 3 * (∫ w, |w| ^ 3 ∂pw) * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (hcond n).2 hp_nonneg
    _ = (C ^ 3 * ∫ w, |w| ^ 3 ∂pw) *
          ((ProbabilityTheory.poissonMeasure κ).real {n} * (n : ℝ) ^ 3) := by
        rw [measureReal_def]
        ring

/-- Pairwise products of reward coordinates are integrable under `scatteredRewardMeasure` when
`pw` has finite second moment. -/
theorem integrable_mul_eval_scatteredRewardMeasure {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (κ : ℝ≥0) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) pw) (i j : S × A) :
    Integrable (fun r : S × A → ℝ ↦ r i * r j) (scatteredRewardMeasure ρ κ pw) := by
  have hcont : Continuous (fun r : S × A → ℝ ↦ r i * r j) := by fun_prop
  refine (integrable_norm_sq_scatteredRewardMeasure hρ_prob κ hpw2).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (Real.norm_eq_abs (r i) ▸ norm_le_pi_norm r i)
    (Real.norm_eq_abs (r j) ▸ norm_le_pi_norm r j) (abs_nonneg _) (norm_nonneg _)

/-- Finite product of a two-index indicator family reduces to `a k * b l` when `k ≠ l`. -/
private lemma prod_ite_pair {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (a b : Fin n → ℝ) :
    (∏ m : Fin n, if m = k then a m else if m = l then b m else 1) = a k * b l := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase k) _ hl_mem]
  simp only [hkl.symm, ↓reduceIte]
  have hrest : (∏ m ∈ (Finset.univ.erase k).erase l,
      if m = k then a m else if m = l then b m else 1) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hml : m ≠ l := (Finset.mem_erase.mp hm).1
    have hmk : m ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    simp [hmk, hml]
  rw [hrest, mul_one]

/-- Expectation of `f (x k) * g (x l)` under an i.i.d. product probability measure for `k ≠ l`. -/
private lemma integral_pi_mul_of_ne {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {n : ℕ} {k l : Fin n} (hkl : k ≠ l) {f g : α → ℝ} :
    (∫ x : Fin n → α, f (x k) * g (x l) ∂Measure.pi (fun _ : Fin n ↦ ν)) =
      (∫ z, f z ∂ν) * ∫ z, g z ∂ν := by
  let F : Fin n → α → ℝ := fun m z ↦ if m = k then f z else if m = l then g z else 1
  have hcongr : (fun x : Fin n → α ↦ f (x k) * g (x l)) = fun x ↦ ∏ m : Fin n, F m (x m) := by
    ext x
    exact (prod_ite_pair hkl (fun m ↦ f (x m)) (fun m ↦ g (x m))).symm
  rw [hcongr, MeasureTheory.integral_fintype_prod_eq_prod]
  have hprod := prod_ite_pair hkl (fun _ : Fin n ↦ ∫ z, f z ∂ν) (fun _ : Fin n ↦ ∫ z, g z ∂ν)
  refine Eq.trans ?_ hprod
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  by_cases hmk : m = k
  · simp [F, hmk]
  · by_cases hml : m = l
    · subst hml
      simp [F, hkl.symm]
    · simp [F, hmk, hml]

/-- Integrability of `f (x k) * g (x l)` under an i.i.d. product probability measure for `k ≠ l`. -/
private lemma integrable_pi_mul_of_ne {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {n : ℕ} {k l : Fin n} (hkl : k ≠ l) {f g : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x : Fin n → α ↦ f (x k) * g (x l)) (Measure.pi fun _ : Fin n ↦ ν) := by
  let F : Fin n → α → ℝ := fun m z ↦ if m = k then f z else if m = l then g z else 1
  have hF : ∀ m : Fin n, Integrable (F m) ν := fun m ↦ by
    by_cases hmk : m = k
    · simpa [F, hmk] using hf
    · by_cases hml : m = l
      · subst hml
        simpa [F, hkl.symm] using hg
      · simp [F, hmk, hml]
  have hcongr : (fun x : Fin n → α ↦ f (x k) * g (x l)) = fun x ↦ ∏ m : Fin n, F m (x m) := by
    ext x
    exact (prod_ite_pair hkl (fun m ↦ f (x m)) (fun m ↦ g (x m))).symm
  rw [hcongr]
  exact MeasureTheory.Integrable.fintype_prod hF

/-- Conditional `n`-point second moment of `scatteredCondMeasure ρ pw n`. -/
private lemma scatteredCondMeasure_secondMoment_apply {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) pw) (n : ℕ) (i j : S × A) :
    ∫ r, r i * r j ∂(scatteredCondMeasure ρ pw n) =
      (n : ℝ) * ((weightMean pw ^ 2 + weightVar pw) * diagRhoInv ρ i j) +
        ((n : ℝ) * ((n : ℝ) - 1)) * weightMean pw ^ 2 := by
  have : IsProbabilityMeasure (rhoMeasure ρ) := isProbabilityMeasure_rhoMeasure hρ_prob
  have hpw1 : Integrable (fun w : ℝ ↦ w) pw := integrable_id_of_integrable_sq hpw2
  let μ1 := Measure.pi fun _ : Fin n ↦ rhoMeasure ρ
  let μ2 := Measure.pi fun _ : Fin n ↦ pw
  let g : S × A → S × A → ℝ := fun sa pt ↦ if sa = pt then (ρ pt)⁻¹ else 0
  have hg_one : ∀ sa : S × A, ∫ pt, g sa pt ∂(rhoMeasure ρ) = 1 := fun sa ↦ by
    rw [integral_rhoMeasure hρ_prob.nonneg]
    simp only [smul_eq_mul, g]
    rw [Finset.sum_eq_single sa]
    · simp only [↓reduceIte]
      exact mul_inv_cancel₀ (hρ_pos sa).ne'
    · intro pt _ hpt
      simp [Ne.symm hpt]
    · simp
  have hg_two : ∫ pt, g i pt * g j pt ∂(rhoMeasure ρ) = diagRhoInv ρ i j := by
    rw [integral_rhoMeasure hρ_prob.nonneg]
    simp only [smul_eq_mul, g, diagRhoInv_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hne : ρ i ≠ 0 := (hρ_pos i).ne'
        field_simp [hne]
      · intro pt _ hpt
        simp [Ne.symm hpt]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun pt _ ↦ ?_
      by_cases hi : i = pt
      · subst hi
        simp [Ne.symm hij]
      · simp [hi]
  have hmeas_ij : Measurable (fun r : S × A → ℝ ↦ r i * r j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  rw [scatteredCondMeasure_def,
    integral_map (measurable_scatteredTupleReward ρ n).aemeasurable
      hmeas_ij.aestronglyMeasurable]
  have hexp : (fun p : (Fin n → S × A) × (Fin n → ℝ) ↦
        scatteredTupleReward ρ p.1 p.2 i * scatteredTupleReward ρ p.1 p.2 j) =
      fun p ↦ ∑ k : Fin n, ∑ l : Fin n, (g i (p.1 k) * g j (p.1 l)) * (p.2 k * p.2 l) := by
    ext p
    have hr : ∀ sa : S × A, scatteredTupleReward ρ p.1 p.2 sa =
        ∑ k : Fin n, g sa (p.1 k) * p.2 k := fun sa ↦ by
      simp only [scatteredTupleReward_apply, g, div_eq_mul_inv]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hr i, hr j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hw_kl_int : ∀ k l : Fin n, Integrable (fun ws : Fin n → ℝ ↦ ws k * ws l) μ2 :=
    fun k l ↦ by
      by_cases hkl : k = l
      · subst hkl
        simpa [sq] using
          MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n ↦ pw) (i := k) hpw2
      · exact integrable_pi_mul_of_ne hkl hpw1 hpw1
  have hterm_int : ∀ k l : Fin n, Integrable
      (fun p : (Fin n → S × A) × (Fin n → ℝ) ↦ (g i (p.1 k) * g j (p.1 l)) * (p.2 k * p.2 l))
      (μ1.prod μ2) :=
    fun k l ↦
      (Integrable.of_finite :
        Integrable (fun pts : Fin n → S × A ↦ g i (pts k) * g j (pts l)) μ1).mul_prod
        (hw_kl_int k l)
  rw [hexp, integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hterm_int k l]
  have hterm_eval : ∀ k l : Fin n,
      (∫ p, (g i (p.1 k) * g j (p.1 l)) * (p.2 k * p.2 l) ∂(μ1.prod μ2)) =
        if k = l then (weightMean pw ^ 2 + weightVar pw) * diagRhoInv ρ i j
        else weightMean pw ^ 2 := fun k l ↦ by
    have hprod_eq : (∫ p, (g i (p.1 k) * g j (p.1 l)) * (p.2 k * p.2 l) ∂(μ1.prod μ2)) =
        (∫ pts, g i (pts k) * g j (pts l) ∂μ1) * ∫ ws, ws k * ws l ∂μ2 := by
      simpa only [smul_eq_mul] using integral_prod_smul
        (fun pts : Fin n → S × A ↦ g i (pts k) * g j (pts l))
        (fun ws : Fin n → ℝ ↦ ws k * ws l)
    rw [hprod_eq]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      have h1 : (∫ pts : Fin n → S × A, g i (pts k) * g j (pts k) ∂μ1) = diagRhoInv ρ i j := by
        rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin n ↦ rhoMeasure ρ) (i := k)
          (f := fun pt ↦ g i pt * g j pt) Measurable.of_discrete.aestronglyMeasurable, hg_two]
      have h2 : (∫ ws : Fin n → ℝ, ws k * ws k ∂μ2) = weightMean pw ^ 2 + weightVar pw := by
        simp_rw [← sq]
        rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin n ↦ pw) (i := k)
          hpw2.aestronglyMeasurable, integral_sq_eq_weightMean_sq_add_weightVar hpw2]
      rw [h1, h2, mul_comm]
    · simp only [hkl, ↓reduceIte]
      rw [integral_pi_mul_of_ne hkl, hg_one i, hg_one j, one_mul, one_mul,
        integral_pi_mul_of_ne (f := fun w : ℝ ↦ w) (g := fun w : ℝ ↦ w) hkl,
        ← weightMean_def, sq]
  let D : ℝ := (weightMean pw ^ 2 + weightVar pw) * diagRhoInv ρ i j
  let M : ℝ := weightMean pw ^ 2
  calc (∑ k : Fin n,
          ∫ p, (∑ l : Fin n, (g i (p.1 k) * g j (p.1 l)) * (p.2 k * p.2 l)) ∂(μ1.prod μ2))
      = ∑ k : Fin n, ∑ l : Fin n, (if k = l then D else M) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun l _ ↦ hterm_int k l]
          exact Finset.sum_congr rfl fun l _ ↦ hterm_eval k l
    _ = ∑ k : Fin n, ∑ l : Fin n, (M + if k = l then D - M else 0) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
    _ = (n : ℝ) * D + ((n : ℝ) * ((n : ℝ) - 1)) * M := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Entrywise second moment `E[r_i r_j] = κ (μ² + σ²) (diag(ρ)⁻¹)_{i,j} + (κ μ)²` under
`scatteredRewardMeasure ρ κ pw`. -/
theorem scatteredReward_secondMoment_apply {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (κ : ℝ≥0) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) pw) (i j : S × A) :
    ∫ r, r i * r j ∂(scatteredRewardMeasure ρ κ pw) =
      (κ : ℝ) * (weightMean pw ^ 2 + weightVar pw) * diagRhoInv ρ i j +
        ((κ : ℝ) * weightMean pw) ^ 2 := by
  rw [integral_scatteredRewardMeasure_eq_tsum
    (integrable_mul_eval_scatteredRewardMeasure hρ_prob κ hpw2 i j)]
  simp_rw [scatteredCondMeasure_secondMoment_apply hρ_prob hρ_pos hpw2 _ i j]
  let D : ℝ := (weightMean pw ^ 2 + weightVar pw) * diagRhoInv ρ i j
  let M : ℝ := weightMean pw ^ 2
  have h1 : HasSum (fun n : ℕ ↦ (ProbabilityTheory.poissonMeasure κ).real {n} * ((n : ℝ) * D))
      ((κ : ℝ) * D) := by
    simpa [mul_assoc] using (hasSum_poissonMeasure_expect κ).mul_right D
  have h2 : HasSum (fun n : ℕ ↦
        (ProbabilityTheory.poissonMeasure κ).real {n} * (((n : ℝ) * ((n : ℝ) - 1)) * M))
      ((κ : ℝ) ^ 2 * M) := by
    simpa [mul_assoc] using (hasSum_poissonMeasure_factorialTwo κ).mul_right M
  have hsum : HasSum (fun n : ℕ ↦
        (ProbabilityTheory.poissonMeasure κ).real {n} *
          ((n : ℝ) * D + ((n : ℝ) * ((n : ℝ) - 1)) * M))
      ((κ : ℝ) * D + (κ : ℝ) ^ 2 * M) := by
    simpa [mul_add] using h1.add h2
  rw [hsum.tsum_eq]
  simp only [D, M]
  ring

/-- Matrix second moment `E[r rᵀ] = κ (μ² + σ²) • diag(ρ)⁻¹ + (κ μ)² • 1 1ᵀ` under
`scatteredRewardMeasure ρ κ pw`. -/
theorem scatteredReward_secondMoment {ρ : S × A → ℝ} (hρ_prob : IsProbDist ρ)
    (hρ_pos : ∀ sa, 0 < ρ sa) (κ : ℝ≥0) {pw : Measure ℝ} [IsProbabilityMeasure pw]
    (hpw2 : Integrable (fun w : ℝ ↦ w ^ 2) pw) :
    Matrix.of (fun i j : S × A ↦ ∫ r, r i * r j ∂(scatteredRewardMeasure ρ κ pw)) =
      ((κ : ℝ) * (weightMean pw ^ 2 + weightVar pw)) • diagRhoInv ρ +
        ((κ : ℝ) * weightMean pw) ^ 2 • Matrix.of (fun _ _ : S × A ↦ (1 : ℝ)) := by
  ext i j
  simp [scatteredReward_secondMoment_apply hρ_prob hρ_pos κ hpw2 i j]

end ScatteredMeasures

end ScatteredRewardModel

end Papers.arxiv_2502_10790

end
