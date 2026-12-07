module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Raphaëlle Tihon,
   "Simplified Kalman filter for online rating: one-fits-all approach", arXiv:2104.14012 (v1),
   https://arxiv.org/abs/2104.14012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Online Skill-Rating Model, Likelihood Concavity, and Markov Gaussian Dynamics

This module formalizes Section II (``) and the static maximum-likelihood
concavity results at the start of Section III (``) of Szczecinski and Tihon
(`arXiv:2104.14012v1`) on canonical Euclidean and Gaussian measure carriers:

1. **Scheduling vectors and skill differences**: home/away indicator vectors on
   `EuclideanSpace ℝ ι`, combined scheduling vectors `x_t = x_{t,h} - x_{t,a}`, the worked
   10-player scheduling example, inner-product vs. team-sum characterizations of `z_t = x_tᵀ θ_t`,
   and shift invariance under `θ ↦ θ + c • 1` for equal-sized teams.
2. **Skills-outcome likelihood and static maximum-likelihood concavity**: general scaled outcome
   likelihood `L(z_t / s; y_t)`, binary CDF likelihood construction, static log-likelihood
   concavity on `EuclideanSpace ℝ ι`, and the second-derivative log-concavity criterion
   `L''(z) L(z) ≤ (L'(z))²` (`concaveOn_log_of_mul_le_sq`).
3. **Damped Markov Gaussian skills dynamics**: elapsed-time drift `ε_t` and damping `β_t`, the
   Gaussian transition kernel `multivariateGaussian (β_t • θ_{t-1}) (ε_t • 1)` and its density,
   the variance-consistent increment realization `β_t • θ_{t-1} + √ε_t • u_t`, genuine-carrier
   disproofs of the unscaled increment formula `β_t • θ_{t-1} + ε_t • u_t` for `ε_t > 0` with
   `ε_t ≠ 1`, stationary standard Gaussian preservation when `ε = 1 - β²`, and first/second
   coordinate moments of `stdGaussian`.

## Main declarations

* `Papers.arxiv_2104_14012.homeScheduleVec`, `Papers.arxiv_2104_14012.awayScheduleVec`,
  `Papers.arxiv_2104_14012.scheduleVec`, `Papers.arxiv_2104_14012.skillDiff`: scheduling
  vectors and linear skill differences on `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2104_14012.outcomeLikelihood`,
  `Papers.arxiv_2104_14012.binaryOutcomeLikelihood`,
  `Papers.arxiv_2104_14012.outcomeLogLikelihood`, `Papers.arxiv_2104_14012.staticLogLikelihood`,
  `Papers.arxiv_2104_14012.concaveOn_staticLogLikelihood`,
  `Papers.arxiv_2104_14012.hasDerivAt_log_deriv_nonpos_iff`,
  `Papers.arxiv_2104_14012.mul_le_sq_of_concaveOn_log`,
  `Papers.arxiv_2104_14012.concaveOn_log_of_mul_le_sq`: skills-outcome likelihoods and
  concavity properties.
* `Papers.arxiv_2104_14012.driftVarStep`, `Papers.arxiv_2104_14012.dampingStep`,
  `Papers.arxiv_2104_14012.skillIncrementStep`,
  `Papers.arxiv_2104_14012.skillTransitionMeasure`,
  `Papers.arxiv_2104_14012.skillTransitionPDFReal`,
  `Papers.arxiv_2104_14012.map_skillIncrementStep_stdGaussian`,
  `Papers.arxiv_2104_14012.unscaled_skillIncrement_ne_skillTransitionMeasure`,
  `Papers.arxiv_2104_14012.unscaled_skillIncrement_ne_skillTransitionMeasure_of_ne_one`,
  `Papers.arxiv_2104_14012.stationary_stdGaussian_damped_conv`,
  `Papers.arxiv_2104_14012.integral_stdGaussian_coord`,
  `Papers.arxiv_2104_14012.integral_sq_stdGaussian_coord`: damped Markov Gaussian skills
  transition law, increment variance analysis, and stationary coordinate moments.

## Source correspondence

* ``, ``, ``, ``,
  ``, ``, ``, ``,
  `` in `main.arxiv.tex` (`arXiv:2104.14012v1`).
* ``, `` in
  `main.arxiv.tex`.

## Formalization notes

* Display `\eqref{btheta.t.t1}` writes `θ_t = β_t θ_{t-1} + u_t ε_t` for standard normal `u_t`,
  whereas the immediately following prose ("`ε_t` has the meaning of the variance of the random
  increment") and Gaussian Markov kernel `\eqref{dumped.Markov}` specify covariance `ε_t I`. On
  `EuclideanSpace ℝ (Fin 2)` with `ε_t = 1/4`
  (`unscaled_skillIncrement_ne_skillTransitionMeasure`), and more generally for any nonempty
  index type `ι` and `0 < ε_t` with `ε_t ≠ 1`
  (`unscaled_skillIncrement_ne_skillTransitionMeasure_of_ne_one`), the unscaled pushforward has
  covariance `ε_t² I ≠ ε_t I`, while `skillIncrementStep` uses `√ε_t • u_t` and
  `map_skillIncrementStep_stdGaussian` recovers `\eqref{dumped.Markov}`. See
  README.md.
-/

public section

namespace Papers.arxiv_2104_14012

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped InnerProductSpace

/-! ### Scheduling Vectors and Skill Differences -/

section Scheduling

variable {ι : Type*}

/-- Home-team indicator vector `x_{t,h}` in `EuclideanSpace ℝ ι`, equal to `1` on `I` and `0`
elsewhere. -/
noncomputable def homeScheduleVec [DecidableEq ι] (I : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun m ↦ if m ∈ I then (1 : ℝ) else 0

lemma homeScheduleVec_def [DecidableEq ι] (I : Finset ι) :
    homeScheduleVec I = WithLp.toLp 2 fun m ↦ if m ∈ I then (1 : ℝ) else 0 := by rfl

@[simp]
lemma homeScheduleVec_apply [DecidableEq ι] (I : Finset ι) (m : ι) :
    (homeScheduleVec I).ofLp m = if m ∈ I then (1 : ℝ) else 0 := by rfl

/-- Away-team indicator vector `x_{t,a}` in `EuclideanSpace ℝ ι`, equal to `1` on `J` and `0`
elsewhere. -/
noncomputable def awayScheduleVec [DecidableEq ι] (J : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun m ↦ if m ∈ J then (1 : ℝ) else 0

lemma awayScheduleVec_def [DecidableEq ι] (J : Finset ι) :
    awayScheduleVec J = WithLp.toLp 2 fun m ↦ if m ∈ J then (1 : ℝ) else 0 := by rfl

@[simp]
lemma awayScheduleVec_apply [DecidableEq ι] (J : Finset ι) (m : ι) :
    (awayScheduleVec J).ofLp m = if m ∈ J then (1 : ℝ) else 0 := by rfl

/-- Combined scheduling vector `x_t = x_{t,h} - x_{t,a}` in `EuclideanSpace ℝ ι`. -/
noncomputable def scheduleVec [DecidableEq ι] (I J : Finset ι) : EuclideanSpace ℝ ι :=
  homeScheduleVec I - awayScheduleVec J

lemma scheduleVec_def [DecidableEq ι] (I J : Finset ι) :
    scheduleVec I J = homeScheduleVec I - awayScheduleVec J := by rfl

@[simp]
lemma scheduleVec_apply [DecidableEq ι] (I J : Finset ι) (m : ι) :
    (scheduleVec I J).ofLp m =
      (if m ∈ I then (1 : ℝ) else 0) - (if m ∈ J then (1 : ℝ) else 0) := by rfl

lemma scheduleVec_apply_of_mem_left [DecidableEq ι] {I J : Finset ι} (hIJ : Disjoint I J)
    {m : ι} (hm : m ∈ I) :
    (scheduleVec I J).ofLp m = 1 := by
  have hmJ : m ∉ J := Finset.disjoint_left.mp hIJ hm
  simp [hm, hmJ]

lemma scheduleVec_apply_of_mem_right [DecidableEq ι] {I J : Finset ι} (hIJ : Disjoint I J)
    {m : ι} (hm : m ∈ J) :
    (scheduleVec I J).ofLp m = -1 := by
  have hmI : m ∉ I := Finset.disjoint_right.mp hIJ hm
  simp [hm, hmI]

lemma scheduleVec_apply_of_notMem [DecidableEq ι] {I J : Finset ι} {m : ι}
    (hm : m ∉ I ∪ J) :
    (scheduleVec I J).ofLp m = 0 := by
  rw [Finset.mem_union, not_or] at hm
  simp [hm.1, hm.2]

/-- For disjoint home and away sets `I` and `J`, `|x_{t,m}|` is the indicator of `I ∪ J`. -/
theorem abs_scheduleVec_apply_of_disjoint [DecidableEq ι] {I J : Finset ι} (hIJ : Disjoint I J)
    (m : ι) :
    |(scheduleVec I J).ofLp m| = if m ∈ I ∪ J then (1 : ℝ) else 0 := by
  by_cases hmI : m ∈ I
  · have hmJ : m ∉ J := Finset.disjoint_left.mp hIJ hmI
    simp [hmI, hmJ]
  · by_cases hmJ : m ∈ J
    · simp [hmI, hmJ]
    · simp [hmI, hmJ]

/-- For disjoint home and away sets `I` and `J`, `x_{t,m}²` equals `|x_{t,m}|`. -/
theorem sq_scheduleVec_apply_of_disjoint [DecidableEq ι] {I J : Finset ι} (hIJ : Disjoint I J)
    (m : ι) :
    (scheduleVec I J).ofLp m ^ 2 = |(scheduleVec I J).ofLp m| := by
  rw [abs_scheduleVec_apply_of_disjoint hIJ]
  by_cases hmI : m ∈ I
  · have hmJ : m ∉ J := Finset.disjoint_left.mp hIJ hmI
    simp [hmI, hmJ]
  · by_cases hmJ : m ∈ J
    · simp [hmI, hmJ]
    · simp [hmI, hmJ]

/-- Each coordinate of `scheduleVec I J` takes values in `{-1, 0, 1}`. -/
theorem scheduleVec_apply_mem_three [DecidableEq ι] (I J : Finset ι) (m : ι) :
    (scheduleVec I J).ofLp m = -1 ∨ (scheduleVec I J).ofLp m = 0 ∨
      (scheduleVec I J).ofLp m = 1 := by
  by_cases hmI : m ∈ I <;> by_cases hmJ : m ∈ J <;> simp [hmI, hmJ]

/-- Ten-player home roster `{3, 6}` in `Fin 10` (corresponding to 1-indexed players `{4, 7}`). -/
def exampleHomeRoster : Finset (Fin 10) := {3, 6}

/-- Ten-player away roster `{2, 9}` in `Fin 10` (corresponding to 1-indexed players `{3, 10}`). -/
def exampleAwayRoster : Finset (Fin 10) := {2, 9}

/-- Verification of the ten-player scheduling vector `[0, 0, -1, 1, 0, 0, 1, 0, 0, -1]ᵀ`. -/
theorem scheduleVec_example_fin10 :
    (scheduleVec exampleHomeRoster exampleAwayRoster).ofLp =
      ![0, 0, -1, 1, 0, 0, 1, 0, 0, -1] := by
  ext m
  fin_cases m <;> simp [exampleHomeRoster, exampleAwayRoster]

/-- Linear skill difference `z_t = x_tᵀ θ_t` modeled via the inner product on
`EuclideanSpace ℝ ι`. -/
noncomputable def skillDiff [Fintype ι] (x θ : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, θ⟫_ℝ

lemma skillDiff_def [Fintype ι] (x θ : EuclideanSpace ℝ ι) :
    skillDiff x θ = ⟪x, θ⟫_ℝ := by rfl

lemma skillDiff_eq_sum [Fintype ι] (x θ : EuclideanSpace ℝ ι) :
    skillDiff x θ = ∑ m : ι, x.ofLp m * θ.ofLp m := by
  rw [skillDiff_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

@[simp]
lemma skillDiff_smul_right [Fintype ι] (c : ℝ) (x θ : EuclideanSpace ℝ ι) :
    skillDiff x (c • θ) = c * skillDiff x θ := by
  rw [skillDiff_def, skillDiff_def, real_inner_smul_right]

@[simp]
lemma skillDiff_zero_right [Fintype ι] (x : EuclideanSpace ℝ ι) :
    skillDiff x 0 = 0 := by
  rw [skillDiff_def, inner_zero_right]

/-- Decomposition `x_tᵀ θ_t = x_{t,h}ᵀ θ_t - x_{t,a}ᵀ θ_t` as the difference between the
home-team skill sum and away-team skill sum. -/
theorem skillDiff_scheduleVec_eq_sum_sub_sum [Fintype ι] [DecidableEq ι]
    (I J : Finset ι) (θ : EuclideanSpace ℝ ι) :
    skillDiff (scheduleVec I J) θ = (∑ m ∈ I, θ.ofLp m) - ∑ m ∈ J, θ.ofLp m := by
  rw [skillDiff_eq_sum]
  simp only [scheduleVec_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  congr 1 <;> simp [Finset.sum_ite_mem]

/-- Shift invariance of `skillDiff`: adding a uniform constant `c` to all player skills leaves
the skill difference unchanged whenever home and away teams have equal size `|I| = |J|`. -/
theorem skillDiff_scheduleVec_add_const [Fintype ι] [DecidableEq ι]
    {I J : Finset ι} (hcard : I.card = J.card) (θ : EuclideanSpace ℝ ι) (c : ℝ) :
    skillDiff (scheduleVec I J) (θ + WithLp.toLp 2 fun _ ↦ c) =
      skillDiff (scheduleVec I J) θ := by
  rw [skillDiff_scheduleVec_eq_sum_sub_sum, skillDiff_scheduleVec_eq_sum_sub_sum]
  simp only [PiLp.add_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

end Scheduling

/-! ### Skills-Outcome Likelihood and Static ML Concavity -/

section Likelihood

variable {ι Y : Type*}

/-- Conditional outcome likelihood `P(y_t | θ_t) = L(z_t / s; y_t)` for scale `s`. -/
noncomputable def outcomeLikelihood [Fintype ι] (L : ℝ → Y → ℝ) (s : ℝ)
    (x θ : EuclideanSpace ℝ ι) (y : Y) : ℝ :=
  L (skillDiff x θ / s) y

lemma outcomeLikelihood_def [Fintype ι] (L : ℝ → Y → ℝ) (s : ℝ)
    (x θ : EuclideanSpace ℝ ι) (y : Y) :
    outcomeLikelihood L s x θ y = L (skillDiff x θ / s) y := by rfl

@[simp]
lemma outcomeLikelihood_apply [Fintype ι] (L : ℝ → Y → ℝ) (s : ℝ)
    (x θ : EuclideanSpace ℝ ι) (y : Y) :
    outcomeLikelihood L s x θ y = L (⟪x, θ⟫_ℝ / s) y := by rfl

/-- Binary-game likelihood built from a scalar cumulative function `F`: `F(z)` for a home win
(`y = 1`), `F(-z)` for an away win (`y = 0`), and `0` off `{0, 1}`. -/
def binaryOutcomeLikelihood (F : ℝ → ℝ) (z : ℝ) (y : ℕ) : ℝ :=
  if y = 1 then F z else if y = 0 then F (-z) else 0

lemma binaryOutcomeLikelihood_def (F : ℝ → ℝ) (z : ℝ) (y : ℕ) :
    binaryOutcomeLikelihood F z y =
      if y = 1 then F z else if y = 0 then F (-z) else 0 := by rfl

@[simp]
lemma binaryOutcomeLikelihood_zero (F : ℝ → ℝ) (z : ℝ) :
    binaryOutcomeLikelihood F z 0 = F (-z) := by rfl

@[simp]
lemma binaryOutcomeLikelihood_one (F : ℝ → ℝ) (z : ℝ) :
    binaryOutcomeLikelihood F z 1 = F z := by rfl

/-- Monotone CDF `F` makes home-win probability non-decreasing in the skill difference `z`. -/
theorem monotone_binaryOutcomeLikelihood_one {F : ℝ → ℝ} (hF : Monotone F) :
    Monotone (fun z ↦ binaryOutcomeLikelihood F z 1) :=
  hF

/-- Monotone CDF `F` makes away-win probability non-increasing in the skill difference `z`. -/
theorem antitone_binaryOutcomeLikelihood_zero {F : ℝ → ℝ} (hF : Monotone F) :
    Antitone (fun z ↦ binaryOutcomeLikelihood F z 0) :=
  fun _ _ h ↦ hF (neg_le_neg h)

/-- Normalization of `binaryOutcomeLikelihood` when `F(z) + F(-z) = 1`. -/
theorem binaryOutcomeLikelihood_sum_eq_one {F : ℝ → ℝ} (hF : ∀ z, F z + F (-z) = 1) (z : ℝ) :
    binaryOutcomeLikelihood F z 0 + binaryOutcomeLikelihood F z 1 = 1 := by
  simp only [binaryOutcomeLikelihood_zero, binaryOutcomeLikelihood_one]
  linarith [hF z]

/-- Scalar log-likelihood `ℓ(z; y) = log L(z; y)`. -/
noncomputable def outcomeLogLikelihood (L : ℝ → Y → ℝ) (z : ℝ) (y : Y) : ℝ :=
  Real.log (L z y)

lemma outcomeLogLikelihood_def (L : ℝ → Y → ℝ) (z : ℝ) (y : Y) :
    outcomeLogLikelihood L z y = Real.log (L z y) := by rfl

@[simp]
lemma outcomeLogLikelihood_apply (L : ℝ → Y → ℝ) (z : ℝ) (y : Y) :
    outcomeLogLikelihood L z y = Real.log (L z y) := by rfl

/-- Static total log-likelihood `∑_{t=1}^T ℓ(x_tᵀ θ / s; y_t)` for time-invariant skills `θ`. -/
noncomputable def staticLogLikelihood [Fintype ι] {T : ℕ} (ell : ℝ → Y → ℝ) (s : ℝ)
    (x : Fin T → EuclideanSpace ℝ ι) (y : Fin T → Y) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ t : Fin T, ell (skillDiff (x t) θ / s) (y t)

lemma staticLogLikelihood_def [Fintype ι] {T : ℕ} (ell : ℝ → Y → ℝ) (s : ℝ)
    (x : Fin T → EuclideanSpace ℝ ι) (y : Fin T → Y) (θ : EuclideanSpace ℝ ι) :
    staticLogLikelihood ell s x y θ = ∑ t : Fin T, ell (skillDiff (x t) θ / s) (y t) := by rfl

/-- Single-game log-likelihood `θ ↦ ℓ(x_tᵀ θ / s; y_t)` is concave on `EuclideanSpace ℝ ι`
whenever `z ↦ ℓ(z; y_t)` is concave on `ℝ`. -/
theorem concaveOn_outcomeLogLikelihood_term [Fintype ι] {ell : ℝ → Y → ℝ} {y : Y}
    (hell : ConcaveOn ℝ Set.univ (fun z ↦ ell z y)) (s : ℝ) (x : EuclideanSpace ℝ ι) :
    ConcaveOn ℝ Set.univ (fun θ : EuclideanSpace ℝ ι ↦ ell (skillDiff x θ / s) y) := by
  let Lmap : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    { toFun := fun θ ↦ skillDiff x θ / s
      map_add' := fun θ₁ θ₂ ↦ by
        simp only [skillDiff_def, inner_add_right, add_div]
      map_smul' := fun c θ ↦ by
        simp only [skillDiff_def, real_inner_smul_right, RingHom.id_apply, smul_eq_mul,
          mul_div_assoc] }
  have hsub : Lmap ⁻¹' (Set.univ : Set ℝ) = Set.univ := rfl
  rw [← hsub]
  exact hell.comp_linearMap Lmap

/-- Static total log-likelihood `θ ↦ ∑_{t=1}^T ℓ(x_tᵀ θ / s; y_t)` is concave on
`EuclideanSpace ℝ ι` whenever each scalar log-likelihood `z ↦ ℓ(z; y_t)` is concave on `ℝ`. -/
theorem concaveOn_staticLogLikelihood [Fintype ι] {T : ℕ} {ell : ℝ → Y → ℝ}
    {y : Fin T → Y} (hell : ∀ t, ConcaveOn ℝ Set.univ (fun z ↦ ell z (y t)))
    (s : ℝ) (x : Fin T → EuclideanSpace ℝ ι) :
    ConcaveOn ℝ Set.univ (staticLogLikelihood ell s x y) := by
  classical
  have hsum : ∀ S : Finset (Fin T),
      ConcaveOn ℝ Set.univ (fun θ : EuclideanSpace ℝ ι ↦
        ∑ t ∈ S, ell (skillDiff (x t) θ / s) (y t)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using concaveOn_const (0 : ℝ) convex_univ
    | @insert a S ha ih =>
      have h_eq : (fun θ : EuclideanSpace ℝ ι ↦
          ∑ t ∈ insert a S, ell (skillDiff (x t) θ / s) (y t)) =
          (fun θ ↦ ell (skillDiff (x a) θ / s) (y a)) +
            (fun θ ↦ ∑ t ∈ S, ell (skillDiff (x t) θ / s) (y t)) := by
        ext θ
        simp [Finset.sum_insert ha]
      rw [h_eq]
      exact (concaveOn_outcomeLogLikelihood_term (hell a) s (x a)).add ih
  exact hsum Finset.univ

/-- Second-derivative criterion for log-concavity: for a positive likelihood `f` with first
derivative `f'` in a neighborhood of `z` and second derivative `f''` at `z`, the derivative of
`(log ∘ f)'` at `z` is `(f'' * f z - f' z ^ 2) / f z ^ 2`, which is `≤ 0` if and only if
`f'' * f z ≤ f' z ^ 2`. -/
theorem hasDerivAt_log_deriv_nonpos_iff {f f' : ℝ → ℝ} {z f'' : ℝ}
    (hf_pos : 0 < f z) (hf : HasDerivAt f (f' z) z) (hf' : HasDerivAt f' f'' z) :
    HasDerivAt (fun w ↦ f' w / f w) ((f'' * f z - f' z ^ 2) / f z ^ 2) z ∧
      ((f'' * f z - f' z ^ 2) / f z ^ 2 ≤ 0 ↔ f'' * f z ≤ f' z ^ 2) := by
  have hquot : HasDerivAt (fun w ↦ f' w / f w)
      ((f'' * f z - f' z * f' z) / f z ^ 2) z :=
    hf'.div hf hf_pos.ne'
  rw [← sq] at hquot
  refine ⟨hquot, ?_⟩
  rw [div_nonpos_iff]
  have hsq : 0 < f z ^ 2 := sq_pos_of_pos hf_pos
  constructor
  · rintro (⟨_, hbad⟩ | ⟨hle, _⟩)
    · linarith
    · linarith
  · intro hle
    exact Or.inr ⟨by linarith, hsq.le⟩

/-- Sufficient second-derivative log-concavity criterion (Section III footnote,
`main.arxiv.tex:224`): if `0 < f z`, `f` has derivative `f' z` everywhere, `f'` has derivative
`f'' z` everywhere, and `f'' z * f z ≤ f' z ^ 2` for all `z : ℝ`, then `z ↦ Real.log (f z)` is
concave on `Set.univ`. -/
theorem concaveOn_log_of_mul_le_sq {f f' f'' : ℝ → ℝ}
    (hf_pos : ∀ z, 0 < f z) (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : ∀ z, HasDerivAt f' (f'' z) z) (hlog : ∀ z, f'' z * f z ≤ f' z ^ 2) :
    ConcaveOn ℝ Set.univ (fun z ↦ Real.log (f z)) := by
  have hlog_deriv : ∀ z, HasDerivAt (fun w ↦ Real.log (f w)) (f' z / f z) z :=
    fun z ↦ (hf z).log (hf_pos z).ne'
  have hdiff : Differentiable ℝ (fun w ↦ Real.log (f w)) :=
    fun z ↦ (hlog_deriv z).differentiableAt
  have hderiv_eq : deriv (fun w ↦ Real.log (f w)) = fun z ↦ f' z / f z :=
    funext fun z ↦ (hlog_deriv z).deriv
  have hanti : Antitone (fun z ↦ f' z / f z) :=
    antitone_of_hasDerivAt_nonpos
      (fun z ↦ (hasDerivAt_log_deriv_nonpos_iff (hf_pos z) (hf z) (hf' z)).1)
      (fun z ↦ (hasDerivAt_log_deriv_nonpos_iff (hf_pos z) (hf z) (hf' z)).2.mpr (hlog z))
  exact Antitone.concaveOn_univ_of_deriv hdiff (hderiv_eq ▸ hanti)

/-- Necessary second-derivative log-concavity condition (Section III footnote,
`main.arxiv.tex:224`): if `0 < f z`, `f` has derivative `f' z` everywhere, `f'` has derivative
`f'' z` everywhere, and `z ↦ Real.log (f z)` is concave on `Set.univ`, then
`f'' z * f z ≤ f' z ^ 2` for all `z : ℝ`. -/
theorem mul_le_sq_of_concaveOn_log {f f' f'' : ℝ → ℝ}
    (hf_pos : ∀ z, 0 < f z) (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : ∀ z, HasDerivAt f' (f'' z) z)
    (hconc : ConcaveOn ℝ Set.univ (fun z ↦ Real.log (f z))) (z : ℝ) :
    f'' z * f z ≤ f' z ^ 2 := by
  have hlog_deriv : ∀ w, HasDerivAt (fun x ↦ Real.log (f x)) (f' w / f w) w :=
    fun w ↦ (hf w).log (hf_pos w).ne'
  have hant := hconc.antitoneOn_deriv (fun w _ ↦ (hlog_deriv w).differentiableAt)
  rw [show deriv (fun x ↦ Real.log (f x)) = fun w ↦ f' w / f w from
    funext fun w ↦ (hlog_deriv w).deriv] at hant
  have hpair := hasDerivAt_log_deriv_nonpos_iff (hf_pos z) (hf z) (hf' z)
  exact hpair.2.mp (hpair.1.nonpos_of_antitone (fun a b hab ↦ hant trivial trivial hab))

end Likelihood

/-! ### Damped Markov Gaussian Skills Dynamics -/

section Dynamics

variable {ι : Type*}

/-- Elapsed-time drift variance `ε_t = (τ(t+1) - τ(t)) ε`. -/
def driftVarStep (ε : ℝ) (τ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (τ (t + 1) - τ t) * ε

lemma driftVarStep_def (ε : ℝ) (τ : ℕ → ℝ) (t : ℕ) :
    driftVarStep ε τ t = (τ (t + 1) - τ t) * ε := by rfl

@[simp]
lemma driftVarStep_apply (ε : ℝ) (τ : ℕ → ℝ) (t : ℕ) :
    driftVarStep ε τ t = (τ (t + 1) - τ t) * ε := by rfl

/-- Elapsed-time damping factor `β_t = β^(τ(t+1) - τ(t))`. -/
noncomputable def dampingStep (β : ℝ) (τ : ℕ → ℝ) (t : ℕ) : ℝ :=
  β ^ (τ (t + 1) - τ t)

lemma dampingStep_def (β : ℝ) (τ : ℕ → ℝ) (t : ℕ) :
    dampingStep β τ t = β ^ (τ (t + 1) - τ t) := by rfl

@[simp]
lemma dampingStep_apply (β : ℝ) (τ : ℕ → ℝ) (t : ℕ) :
    dampingStep β τ t = β ^ (τ (t + 1) - τ t) := by rfl

/-- Variance-consistent damped random-walk transition `θ_t = β_t • θ_{t-1} + √ε_t • u_t` for a
standard normal increment `u_t` and increment variance `ε_t ≥ 0`. -/
noncomputable def skillIncrementStep (β_t ε_t : ℝ) (θ_prev u_t : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  β_t • θ_prev + Real.sqrt ε_t • u_t

lemma skillIncrementStep_def (β_t ε_t : ℝ) (θ_prev u_t : EuclideanSpace ℝ ι) :
    skillIncrementStep β_t ε_t θ_prev u_t = β_t • θ_prev + Real.sqrt ε_t • u_t := by rfl

@[simp]
lemma skillIncrementStep_apply (β_t ε_t : ℝ) (θ_prev u_t : EuclideanSpace ℝ ι) (m : ι) :
    (skillIncrementStep β_t ε_t θ_prev u_t).ofLp m =
      β_t * θ_prev.ofLp m + Real.sqrt ε_t * u_t.ofLp m := by rfl

/-- Damped Markov Gaussian conditional transition measure `N(β_t θ_{t-1}, ε_t I)` on
`EuclideanSpace ℝ ι`. -/
noncomputable def skillTransitionMeasure [Fintype ι] [DecidableEq ι]
    (β_t ε_t : ℝ) (θ_prev : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (β_t • θ_prev) (ε_t • (1 : Matrix ι ι ℝ))

lemma skillTransitionMeasure_def [Fintype ι] [DecidableEq ι]
    (β_t ε_t : ℝ) (θ_prev : EuclideanSpace ℝ ι) :
    skillTransitionMeasure β_t ε_t θ_prev =
      multivariateGaussian (β_t • θ_prev) (ε_t • (1 : Matrix ι ι ℝ)) := by rfl

/-- Damped Markov Gaussian conditional transition density `f(θ_t | θ_{t-1}) = N(θ_t; β_t θ_{t-1},
ε_t I)` on `EuclideanSpace ℝ ι`. -/
noncomputable def skillTransitionPDFReal [Fintype ι] [DecidableEq ι]
    (β_t ε_t : ℝ) (θ_prev θ : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (β_t • θ_prev) (ε_t • (1 : Matrix ι ι ℝ)) θ

lemma skillTransitionPDFReal_def [Fintype ι] [DecidableEq ι]
    (β_t ε_t : ℝ) (θ_prev θ : EuclideanSpace ℝ ι) :
    skillTransitionPDFReal β_t ε_t θ_prev θ =
      TauCeti.Probability.multivariateGaussianPDFReal
        (β_t • θ_prev) (ε_t • (1 : Matrix ι ι ℝ)) θ := by rfl

/-- Pushing forward `stdGaussian (EuclideanSpace ℝ ι)` along `skillIncrementStep β_t ε_t θ_prev`
for `0 ≤ ε_t` yields `skillTransitionMeasure β_t ε_t θ_prev`. -/
theorem map_skillIncrementStep_stdGaussian [Fintype ι] [DecidableEq ι]
    (β_t : ℝ) {ε_t : ℝ} (hε : 0 ≤ ε_t) (θ_prev : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (skillIncrementStep β_t ε_t θ_prev) =
      skillTransitionMeasure β_t ε_t θ_prev := by
  have hfun : skillIncrementStep β_t ε_t θ_prev =
      fun z ↦ β_t • θ_prev + Real.sqrt ε_t • z := rfl
  rw [hfun, ← multivariateGaussian_zero_one, skillTransitionMeasure_def]
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) h1 (β_t • θ_prev) (Real.sqrt ε_t)
  simpa [Real.sq_sqrt hε] using hmap

/-- Disproof of the unscaled increment formula `β_t • θ_{t-1} + ε_t • u_t` against the isotropic
Gaussian transition law `N(β_t θ_{t-1}, ε_t I)`: on `EuclideanSpace ℝ (Fin 2)` with
`ε_t = 1/4 ∈ (0, 1)`, pushing forward `stdGaussian` along `u_t ↦ β_t • θ_{t-1} + ε_t • u_t`
produces covariance `(1/16) I`, hence does not equal `skillTransitionMeasure β_t (1/4) θ_prev`. -/
theorem unscaled_skillIncrement_ne_skillTransitionMeasure (β_t : ℝ)
    (θ_prev : EuclideanSpace ℝ (Fin 2)) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (fun u ↦ β_t • θ_prev + (1 / 4 : ℝ) • u) ≠
      skillTransitionMeasure β_t (1 / 4 : ℝ) θ_prev := by
  intro heq
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun u ↦ β_t • θ_prev + (1 / 4 : ℝ) • u) =
      multivariateGaussian (β_t • θ_prev) (((1 / 4 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [← multivariateGaussian_zero_one]
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) h1 (β_t • θ_prev) (1 / 4 : ℝ)
  rw [hmap, skillTransitionMeasure_def] at heq
  have hpsdL : (((1 / 4 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    h1.smul (by positivity)
  have hpsdR : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    h1.smul (by positivity)
  have hcov := congr_arg (fun μ ↦ TauCeti.covMatrix μ 0 0) heq
  rw [TauCeti.Probability.covMatrix_multivariateGaussian _ hpsdL,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hpsdR] at hcov
  norm_num at hcov

/-- General disproof of the unscaled increment formula `β_t • θ_{t-1} + ε_t • u_t` against the
isotropic Gaussian transition law `N(β_t θ_{t-1}, ε_t I)`: for any nonempty finite index type `ι`
and any `ε_t > 0` with `ε_t ≠ 1`, pushing forward `stdGaussian` along
`u_t ↦ β_t • θ_{t-1} + ε_t • u_t` produces covariance `ε_t² I ≠ ε_t I`, hence does not equal
`skillTransitionMeasure β_t ε_t θ_prev`. -/
theorem unscaled_skillIncrement_ne_skillTransitionMeasure_of_ne_one
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (β_t : ℝ) {ε_t : ℝ} (hε_pos : 0 < ε_t) (hε_ne : ε_t ≠ 1) (θ_prev : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun u ↦ β_t • θ_prev + ε_t • u) ≠
      skillTransitionMeasure β_t ε_t θ_prev := by
  intro heq
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map
      (fun u ↦ β_t • θ_prev + ε_t • u) =
      multivariateGaussian (β_t • θ_prev) ((ε_t ^ 2) • (1 : Matrix ι ι ℝ)) := by
    rw [← multivariateGaussian_zero_one]
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) h1 (β_t • θ_prev) ε_t
  rw [hmap, skillTransitionMeasure_def] at heq
  have hpsdL : ((ε_t ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef := h1.smul (sq_nonneg ε_t)
  have hpsdR : (ε_t • (1 : Matrix ι ι ℝ)).PosSemidef := h1.smul hε_pos.le
  let m : ι := Classical.arbitrary ι
  have hcov := congr_arg (fun μ ↦ TauCeti.covMatrix μ m m) heq
  rw [TauCeti.Probability.covMatrix_multivariateGaussian _ hpsdL,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hpsdR] at hcov
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcov
  have hmul : ε_t * (ε_t - 1) = 0 := by
    calc ε_t * (ε_t - 1) = ε_t ^ 2 - ε_t := by ring
    _ = 0 := sub_eq_zero.mpr hcov
  rcases mul_eq_zero.mp hmul with h0 | hsub
  · exact hε_pos.ne' h0
  · exact hε_ne (sub_eq_zero.mp hsub)

/-- Stationary unit-variance autoregressive identity: when `|β| ≤ 1` and `ε = 1 - β²`,
convolving a `β`-damped standard Gaussian with independent Gaussian drift `N(0, ε I)` preserves
`stdGaussian (EuclideanSpace ℝ ι)` (zero mean and identity covariance). -/
theorem stationary_stdGaussian_damped_conv [Fintype ι] [DecidableEq ι]
    {β : ℝ} (hβ : |β| ≤ 1) :
    ((stdGaussian (EuclideanSpace ℝ ι)).map (fun θ ↦ β • θ)) ∗
        multivariateGaussian 0 ((1 - β ^ 2) • (1 : Matrix ι ι ℝ)) =
      stdGaussian (EuclideanSpace ℝ ι) := by
  have hε : 0 ≤ 1 - β ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hβ
    nlinarith
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map (fun θ ↦ β • θ) =
      multivariateGaussian 0 ((β ^ 2) • (1 : Matrix ι ι ℝ)) := by
    rw [← multivariateGaussian_zero_one]
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) h1 (0 : EuclideanSpace ℝ ι) β
  rw [hmap, TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
    0 0 (h1.smul (sq_nonneg β)) (h1.smul hε), add_zero, ← add_smul]
  have hsum : β ^ 2 + (1 - β ^ 2) = (1 : ℝ) := by ring
  rw [hsum, one_smul, multivariateGaussian_zero_one]

/-- First coordinate moment `E[θ_{t,m}] = 0` for a stationary standard Gaussian skill vector
(`main.arxiv.tex:808`). -/
theorem integral_stdGaussian_coord [Fintype ι] (m : ι) :
    ∫ θ : EuclideanSpace ℝ ι, θ.ofLp m ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  classical
  rw [← multivariateGaussian_zero_one]
  simpa using TauCeti.Probability.integral_eval_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) m

/-- Second coordinate moment `E[θ_{t,m}²] = 1` for a stationary standard Gaussian skill vector
(`main.arxiv.tex:808`). -/
theorem integral_sq_stdGaussian_coord [Fintype ι] (m : ι) :
    ∫ θ : EuclideanSpace ℝ ι, θ.ofLp m ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) = 1 := by
  classical
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  have hmp : MeasurePreserving (fun θ : EuclideanSpace ℝ ι ↦ θ.ofLp m)
      (stdGaussian (EuclideanSpace ℝ ι)) (gaussianReal 0 1) := by
    simpa [multivariateGaussian_zero_one] using
      measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) h1 (i := m)
  have hmem : MemLp (fun θ : EuclideanSpace ℝ ι ↦ θ.ofLp m) 2
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp
  have hcov : cov[fun θ : EuclideanSpace ℝ ι ↦ θ.ofLp m,
      fun θ : EuclideanSpace ℝ ι ↦ θ.ofLp m; stdGaussian (EuclideanSpace ℝ ι)] = 1 := by
    have hmat := TauCeti.Probability.covMatrix_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) h1
    rw [multivariateGaussian_zero_one] at hmat
    have hdiag := congr_arg (fun M : Matrix ι ι ℝ ↦ M m m) hmat
    rw [TauCeti.covMatrix_apply] at hdiag
    simpa using hdiag
  rw [ProbabilityTheory.covariance_eq_sub hmem hmem] at hcov
  simpa [sq, integral_stdGaussian_coord m] using hcov

end Dynamics

end Papers.arxiv_2104_14012
