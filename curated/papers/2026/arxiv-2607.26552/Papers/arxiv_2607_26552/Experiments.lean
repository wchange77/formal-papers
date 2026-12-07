module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoji Toyota and Yuto Miyatake, "Bayesian
   Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering",
   arXiv:2607.26552v1
   (2026-07-29), https://arxiv.org/abs/2607.26552v1. Original paper copyright (c) 2026 the
   author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26552.EnKF
public import Papers.arxiv_2607_26552.MarkovPrior
public import Papers.arxiv_2607_26552.Model

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLawExists

/-!
# Experimental Benchmarks and Intended-Domain Consistency Witnesses

Formalization of Section 4 (Sections 4.1–4.2) and Appendix E of Shoji Toyota and Yuto Miyatake,
*Bayesian Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering*
(`arXiv:2607.26552v1`), together with concrete intended-domain joint-satisfiability witnesses
linking the pendulum benchmark to the EnKF consistency theorem (Theorem 2.1) and the Markov prior
convergence theorem (Theorem 3.1):

1. **Section 4 numerical integrators**: explicit Euler trajectories `eulerTrajectory` (reusing
   `forwardEulerStep` from `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`), the 2-stage
   explicit Runge method `runge2Step`, and the two-solver local error estimator `runge2MinusEuler`.
2. **Section 4.1 Pendulum System**: the pendulum vector field `pendulumField`, its global
   Lipschitz continuity `lipschitzWith_pendulumField`, smoothness `contDiff_pendulumField`, and
   the coupled non-diagonal observation matrix `pendulumObsMatrix` with determinant `-3` and full
   row rank.
3. **Section 4.2 FitzHugh–Nagumo Model**: the FitzHugh–Nagumo vector field `fitzhughNagumoField`,
   smoothness `contDiff_fitzhughNagumoField`, and the scaled observation matrix
   `fitzhughNagumoObsMatrix = 3 • 1` with determinant `9` and full row rank.
4. **Appendix E Lorenz–96 Model**: the periodic `d`-dimensional Lorenz–96 vector field
   `lorenz96Field` with explicit `d = 8` wraparound identities, smoothness `contDiff_lorenz96Field`,
   and the identity observation matrix `lorenz96ObsMatrix` with full row rank.
5. **Intended-domain joint-satisfiability witnesses**:
   - `exists_pendulum_enkf_consistency_witness`: concrete independent Gaussian spaces on the
     pendulum benchmark verifying exact ODE flow, full row rank, positive-definite covariances,
     reduced observation law (`hasLaw_reducedObs_of_gaussianPrior`), single-space `TendstoInMeasure`
     (`tendstoInMeasure_enkfAnalysisMean_and_enkfAnalysisCov`), and almost-sure conditional
     distribution convergence (`enkfAnalysisMean_and_enkfAnalysisCov_limit_eq_condDistrib`).
   - `exists_pendulum_markovPrior_convergence_witness`: concrete shared `Option ℕ` probability space
     for the pendulum Euler discretization with scalar Gaussian transitions
     `M k m = (1 + h k * ξ m) • 1`, verifying Conditions (I)–(IV) uniformly over `1 ≤ k` and
     `m < k` and concluding both `tendsto_sup_prob_markovPriorMatrixState` and
     `isTightFamily_markovPriorMatrixState`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_26552`:

- Section 4 integrators: `eulerTrajectory`, `eulerTrajectory_def`, `eulerTrajectory_zero`,
  `eulerTrajectory_succ`, `runge2Step`, `runge2Step_def`, `runge2Step_apply`, `runge2MinusEuler`,
  `runge2MinusEuler_def`, `runge2MinusEuler_apply`.
- Section 4.1 Pendulum System: `pendulumField`, `pendulumField_def`, `pendulumField_apply_zero`,
  `pendulumField_apply_one`, `lipschitzWith_pendulumField`, `contDiff_pendulumField`,
  `pendulumObsMatrix`, `pendulumObsMatrix_def`, `pendulumObsMatrix_apply`, `pendulumObsMatrix_det`,
  `pendulumObsMatrix_det_ne_zero`, `isFullRowRank_pendulumObsMatrix`.
- Section 4.2 FitzHugh–Nagumo Model: `fitzhughNagumoField`, `fitzhughNagumoField_def`,
  `fitzhughNagumoField_apply_zero`, `fitzhughNagumoField_apply_one`,
  `contDiff_fitzhughNagumoField`, `fitzhughNagumoObsMatrix`, `fitzhughNagumoObsMatrix_def`,
  `fitzhughNagumoObsMatrix_apply`, `fitzhughNagumoObsMatrix_det`,
  `isFullRowRank_fitzhughNagumoObsMatrix`.
- Appendix E Lorenz–96 Model: `lorenz96Field`, `lorenz96Field_def`, `lorenz96Field_apply`,
  `lorenz96Field_eight_zero`, `lorenz96Field_eight_seven`, `contDiff_lorenz96Field`,
  `lorenz96ObsMatrix`, `lorenz96ObsMatrix_def`, `lorenz96ObsMatrix_apply`,
  `isFullRowRank_lorenz96ObsMatrix`.
- Intended-domain joint-satisfiability witnesses:
  `exists_pendulum_enkf_consistency_witness`, `exists_pendulum_markovPrior_convergence_witness`.

## Source correspondence

- Section 4: `eulerTrajectory`, `runge2Step`, `runge2MinusEuler`.
- Section 4.1 (Pendulum System): `pendulumField`, `lipschitzWith_pendulumField`,
  `contDiff_pendulumField`, `pendulumObsMatrix`, `pendulumObsMatrix_det`,
  `isFullRowRank_pendulumObsMatrix`, `exists_pendulum_enkf_consistency_witness`,
  `exists_pendulum_markovPrior_convergence_witness`.
- Section 4.2 (FitzHugh–Nagumo model): `fitzhughNagumoField`, `contDiff_fitzhughNagumoField`,
  `fitzhughNagumoObsMatrix`, `fitzhughNagumoObsMatrix_det`,
  `isFullRowRank_fitzhughNagumoObsMatrix`.
- Appendix E (Lorenz–96 model): `lorenz96Field`, `lorenz96Field_eight_zero`,
  `lorenz96Field_eight_seven`, `contDiff_lorenz96Field`, `lorenz96ObsMatrix`,
  `isFullRowRank_lorenz96ObsMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26552

section Benchmarks

open scoped NNReal

/-! ### Section 4: Numerical Integrators -/

section Integrators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Explicit forward Euler trajectory advancing `x₀` by step size `h` using `forwardEulerStep`. -/
def eulerTrajectory (f : E → E) (h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | m + 1 => forwardEulerStep f h (eulerTrajectory f h x₀ m)

/-- Definitional unfolding of `eulerTrajectory`. -/
lemma eulerTrajectory_def (f : E → E) (h : ℝ) (x₀ : E) (m : ℕ) :
    eulerTrajectory f h x₀ m = match m with
      | 0 => x₀
      | k + 1 => forwardEulerStep f h (eulerTrajectory f h x₀ k) := by
  cases m <;> rfl

/-- Initial value `m = 0` of `eulerTrajectory`. -/
@[simp, grind =]
lemma eulerTrajectory_zero (f : E → E) (h : ℝ) (x₀ : E) :
    eulerTrajectory f h x₀ 0 = x₀ := rfl

/-- One-step recurrence of `eulerTrajectory`. -/
@[simp, grind =]
lemma eulerTrajectory_succ (f : E → E) (h : ℝ) (x₀ : E) (m : ℕ) :
    eulerTrajectory f h x₀ (m + 1) = forwardEulerStep f h (eulerTrajectory f h x₀ m) := rfl

/-- Two-stage second-order explicit Runge (midpoint) step
`x + h • f (x + (h / 2) • f x)`. -/
noncomputable def runge2Step (f : E → E) (h : ℝ) (x : E) : E :=
  x + h • f (x + (h / 2) • f x)

/-- Definitional unfolding of `runge2Step`. -/
lemma runge2Step_def (f : E → E) (h : ℝ) :
    runge2Step f h = fun x ↦ x + h • f (x + (h / 2) • f x) := rfl

/-- Evaluation formula for `runge2Step`. -/
@[simp, grind =]
lemma runge2Step_apply (f : E → E) (h : ℝ) (x : E) :
    runge2Step f h x = x + h • f (x + (h / 2) • f x) := rfl

/-- Two-solver local error estimator comparing the 2nd-order explicit Runge step against the
1st-order forward Euler step: `runge2Step f h x - forwardEulerStep f h x`. -/
noncomputable def runge2MinusEuler (f : E → E) (h : ℝ) (x : E) : E :=
  runge2Step f h x - forwardEulerStep f h x

/-- Definitional unfolding of `runge2MinusEuler`. -/
lemma runge2MinusEuler_def (f : E → E) (h : ℝ) :
    runge2MinusEuler f h = fun x ↦ runge2Step f h x - forwardEulerStep f h x := rfl

/-- Evaluation formula for `runge2MinusEuler`. -/
@[simp, grind =]
lemma runge2MinusEuler_apply (f : E → E) (h : ℝ) (x : E) :
    runge2MinusEuler f h x = runge2Step f h x - forwardEulerStep f h x := rfl

end Integrators

/-! ### Section 4.1: Pendulum System -/

section Pendulum

/-- First-order autonomous vector field of the pendulum ODE
`(x₀, x₁) ↦ (x₁, -(g / l) * sin x₀)` (`g / l` uses totalized division when `l = 0`). -/
noncomputable def pendulumField (g l : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun
    | 0 => x 1
    | 1 => -(g / l) * Real.sin (x 0)

/-- Definitional unfolding of `pendulumField`. -/
lemma pendulumField_def (g l : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumField g l x = WithLp.toLp 2 fun
      | 0 => x 1
      | 1 => -(g / l) * Real.sin (x 0) := rfl

/-- First coordinate of `pendulumField g l x`. -/
@[simp, grind =]
lemma pendulumField_apply_zero (g l : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumField g l x 0 = x 1 := rfl

/-- Second coordinate of `pendulumField g l x`. -/
@[simp, grind =]
lemma pendulumField_apply_one (g l : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumField g l x 1 = -(g / l) * Real.sin (x 0) := rfl

/-- Global Lipschitz continuity of `pendulumField g l` with Lipschitz constant
`max 1 (Real.toNNReal |g / l|)`. -/
theorem lipschitzWith_pendulumField (g l : ℝ) :
    LipschitzWith (max 1 (Real.toNNReal |g / l|)) (pendulumField g l) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  let K : ℝ := max 1 |g / l|
  have hK_eq : ((max 1 (Real.toNNReal |g / l|) : ℝ≥0) : ℝ) = K := by
    rw [NNReal.coe_max, NNReal.coe_one, Real.coe_toNNReal _ (abs_nonneg _)]
  have hK_nonneg : 0 ≤ K := le_trans zero_le_one (le_max_left 1 |g / l|)
  have h1_le : (1 : ℝ) ≤ K ^ 2 := by
    have h1 : (1 : ℝ) ≤ K := le_max_left 1 |g / l|
    nlinarith
  have hgl_le : |g / l| ^ 2 ≤ K ^ 2 := by
    have h2 : |g / l| ≤ K := le_max_right 1 |g / l|
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg hK_nonneg, abs_abs] using h2)
  have hsin : (Real.sin (u 0) - Real.sin (v 0)) ^ 2 ≤ (u 0 - v 0) ^ 2 :=
    sq_le_sq.mpr (Real.abs_sin_sub_sin_le (u 0) (v 0))
  rw [hK_eq, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK_nonneg (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, pendulumField_apply_zero, pendulumField_apply_one]
  have h2_eq : (-(g / l) * Real.sin (u 0) - -(g / l) * Real.sin (v 0)) ^ 2 =
      |g / l| ^ 2 * (Real.sin (u 0) - Real.sin (v 0)) ^ 2 := by
    rw [sq_abs]
    ring
  rw [h2_eq]
  calc (u 1 - v 1) ^ 2 + |g / l| ^ 2 * (Real.sin (u 0) - Real.sin (v 0)) ^ 2
      ≤ K ^ 2 * (u 1 - v 1) ^ 2 + K ^ 2 * (u 0 - v 0) ^ 2 := by
        refine add_le_add ?_ ?_
        · exact le_mul_of_one_le_left (sq_nonneg _) h1_le
        · exact mul_le_mul hgl_le hsin (sq_nonneg _) (sq_nonneg _)
    _ = K ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by ring

/-- Smoothness (`C^∞`) of the pendulum vector field `pendulumField g l`. -/
theorem contDiff_pendulumField (g l : ℝ) : ContDiff ℝ ⊤ (pendulumField g l) := by
  have hcoord : ContDiff ℝ ⊤ (fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
      match i with
      | 0 => x 1
      | 1 => -(g / l) * Real.sin (x 0)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sin)
  have heq : pendulumField g l = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
      fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
        match i with
        | 0 => x 1
        | 1 => -(g / l) * Real.sin (x 0) := by
    ext x i
    fin_cases i <;> rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hcoord

/-- Non-diagonal `2 × 2` observation matrix `[[1, 2], [2, 1]]` for the pendulum benchmark. -/
def pendulumObsMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 2

/-- Definitional unfolding of `pendulumObsMatrix`. -/
lemma pendulumObsMatrix_def :
    pendulumObsMatrix = Matrix.of fun i j ↦ if i = j then 1 else 2 := rfl

/-- Entry `(i, j)` of `pendulumObsMatrix`. -/
@[simp, grind =]
lemma pendulumObsMatrix_apply (i j : Fin 2) :
    pendulumObsMatrix i j = if i = j then 1 else 2 := rfl

/-- Determinant identity `pendulumObsMatrix.det = -3`. -/
theorem pendulumObsMatrix_det : pendulumObsMatrix.det = -3 := by
  rw [Matrix.det_fin_two]
  norm_num [pendulumObsMatrix_apply]

/-- Nonvanishing of `pendulumObsMatrix.det`. -/
theorem pendulumObsMatrix_det_ne_zero : pendulumObsMatrix.det ≠ 0 := by
  rw [pendulumObsMatrix_det]
  norm_num

/-- Full row rank of the coupled pendulum observation matrix `pendulumObsMatrix`. -/
theorem isFullRowRank_pendulumObsMatrix : IsFullRowRank pendulumObsMatrix :=
  isFullRowRank_of_det_ne_zero pendulumObsMatrix_det_ne_zero

end Pendulum

/-! ### Section 4.2: FitzHugh–Nagumo Model -/

section FitzHughNagumo

/-- Autonomous vector field of the FitzHugh–Nagumo model sending `(x₀, x₁)` to
`(c * (x₀ - x₀ ^ 3 / 3 + x₁), -(1 / c) * (x₀ - a + b * x₁))` (`1 / c` uses totalized `1 / 0 = 0`
when `c = 0`). -/
noncomputable def fitzhughNagumoField (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun
    | 0 => c * (x 0 - x 0 ^ 3 / 3 + x 1)
    | 1 => -(1 / c) * (x 0 - a + b * x 1)

/-- Definitional unfolding of `fitzhughNagumoField`. -/
lemma fitzhughNagumoField_def (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzhughNagumoField a b c x = WithLp.toLp 2 fun
      | 0 => c * (x 0 - x 0 ^ 3 / 3 + x 1)
      | 1 => -(1 / c) * (x 0 - a + b * x 1) := rfl

/-- First coordinate of `fitzhughNagumoField a b c x`. -/
@[simp, grind =]
lemma fitzhughNagumoField_apply_zero (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzhughNagumoField a b c x 0 = c * (x 0 - x 0 ^ 3 / 3 + x 1) := rfl

/-- Second coordinate of `fitzhughNagumoField a b c x`. -/
@[simp, grind =]
lemma fitzhughNagumoField_apply_one (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fitzhughNagumoField a b c x 1 = -(1 / c) * (x 0 - a + b * x 1) := rfl

/-- Smoothness (`C^∞`) of the FitzHugh–Nagumo vector field `fitzhughNagumoField a b c`. -/
theorem contDiff_fitzhughNagumoField (a b c : ℝ) :
    ContDiff ℝ ⊤ (fitzhughNagumoField a b c) := by
  have hx0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hcoord : ContDiff ℝ ⊤ (fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
      match i with
      | 0 => c * (x 0 - x 0 ^ 3 / 3 + x 1)
      | 1 => -(1 / c) * (x 0 - a + b * x 1)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const.mul ((hx0.sub ((hx0.pow 3).div_const 3)).add hx1)
    · exact contDiff_const.mul ((hx0.sub contDiff_const).add (contDiff_const.mul hx1))
  have heq : fitzhughNagumoField a b c = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
      fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
        match i with
        | 0 => c * (x 0 - x 0 ^ 3 / 3 + x 1)
        | 1 => -(1 / c) * (x 0 - a + b * x 1) := by
    ext x i
    fin_cases i <;> rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hcoord

/-- Scaled diagonal observation matrix `3 • 1` for the FitzHugh–Nagumo benchmark. -/
def fitzhughNagumoObsMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (3 : ℝ) • 1

/-- Definitional unfolding of `fitzhughNagumoObsMatrix`. -/
lemma fitzhughNagumoObsMatrix_def :
    fitzhughNagumoObsMatrix = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Entry `(i, j)` of `fitzhughNagumoObsMatrix`. -/
@[simp, grind =]
lemma fitzhughNagumoObsMatrix_apply (i j : Fin 2) :
    fitzhughNagumoObsMatrix i j = ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := rfl

/-- Determinant identity `fitzhughNagumoObsMatrix.det = 9`. -/
theorem fitzhughNagumoObsMatrix_det : fitzhughNagumoObsMatrix.det = 9 := by
  rw [Matrix.det_fin_two]
  norm_num [fitzhughNagumoObsMatrix_apply]

/-- Full row rank of the FitzHugh–Nagumo observation matrix `fitzhughNagumoObsMatrix`. -/
theorem isFullRowRank_fitzhughNagumoObsMatrix : IsFullRowRank fitzhughNagumoObsMatrix := by
  refine isFullRowRank_of_det_ne_zero ?_
  rw [fitzhughNagumoObsMatrix_det]
  norm_num

end FitzHughNagumo

/-! ### Appendix E: Lorenz–96 Model -/

section Lorenz96

/-- Periodic `d`-dimensional Lorenz–96 vector field with forcing `F`, sending coordinate `i : Fin d`
to `(x (i + 1) - x (i - 2)) * x (i - 1) - x i + F` via modular `Fin d` arithmetic (`[NeZero d]`). -/
def lorenz96Field (d : ℕ) [NeZero d] (F : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F

/-- Definitional unfolding of `lorenz96Field`. -/
lemma lorenz96Field_def (d : ℕ) [NeZero d] (F : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lorenz96Field d F x =
      WithLp.toLp 2 fun i ↦ (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F := rfl

/-- Coordinate `i` of `lorenz96Field d F x`. -/
@[simp, grind =]
lemma lorenz96Field_apply (d : ℕ) [NeZero d] (F : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lorenz96Field d F x i = (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F := rfl

/-- Explicit periodic wraparound formula for `lorenz96Field 8 F x` at index `0`. -/
theorem lorenz96Field_eight_zero (F : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    lorenz96Field 8 F x 0 = (x 1 - x 6) * x 7 - x 0 + F := by
  rw [lorenz96Field_apply]
  have h1 : (0 : Fin 8) + 1 = 1 := by decide
  have h2 : (0 : Fin 8) - 2 = 6 := by decide
  have h3 : (0 : Fin 8) - 1 = 7 := by decide
  rw [h1, h2, h3]

/-- Explicit periodic wraparound formula for `lorenz96Field 8 F x` at index `7`. -/
theorem lorenz96Field_eight_seven (F : ℝ) (x : EuclideanSpace ℝ (Fin 8)) :
    lorenz96Field 8 F x 7 = (x 0 - x 5) * x 6 - x 7 + F := by
  rw [lorenz96Field_apply]
  have h1 : (7 : Fin 8) + 1 = 0 := by decide
  have h2 : (7 : Fin 8) - 2 = 5 := by decide
  have h3 : (7 : Fin 8) - 1 = 6 := by decide
  rw [h1, h2, h3]

/-- Smoothness (`C^∞`) of the `d`-dimensional Lorenz–96 vector field `lorenz96Field d F`. -/
theorem contDiff_lorenz96Field (d : ℕ) [NeZero d] (F : ℝ) : ContDiff ℝ ⊤ (lorenz96Field d F) := by
  have hcoord : ContDiff ℝ ⊤ (fun (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) ↦
      (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F) := by
    rw [contDiff_pi]
    intro i
    have hp1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x (i + 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).contDiff
    have hm2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x (i - 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i - 2)).contDiff
    have hm1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x (i - 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i - 1)).contDiff
    have hi : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (((hp1.sub hm2).mul hm1).sub hi).add contDiff_const
  have heq : lorenz96Field d F = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      fun (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) ↦
        (x (i + 1) - x (i - 2)) * x (i - 1) - x i + F := rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp hcoord

/-- Identity observation matrix for the `d`-dimensional Lorenz–96 benchmark. -/
def lorenz96ObsMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := 1

/-- Definitional unfolding of `lorenz96ObsMatrix`. -/
lemma lorenz96ObsMatrix_def (d : ℕ) :
    lorenz96ObsMatrix d = (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Entry `(i, j)` of `lorenz96ObsMatrix d`. -/
@[simp, grind =]
lemma lorenz96ObsMatrix_apply (d : ℕ) (i j : Fin d) :
    lorenz96ObsMatrix d i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

/-- Full row rank of `lorenz96ObsMatrix d`. -/
theorem isFullRowRank_lorenz96ObsMatrix (d : ℕ) : IsFullRowRank (lorenz96ObsMatrix d) := by
  intro y
  exact ⟨y, by simp [lorenz96ObsMatrix_def]⟩

end Lorenz96

end Benchmarks

/-! ### Intended-Domain Joint-Satisfiability Witnesses -/

section IntendedDomainWitnesses

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal Topology

section PendulumEnKFWitness

open scoped Matrix.Norms.Elementwise

/-- Concrete intended-domain joint-satisfiability witness for the nonlinear pendulum system
(`g = 981 / 100`, `l = 3`, `H = pendulumObsMatrix`, `errCov = (1 / 2) • 1`, `Γ = 1`,
`μ_pred = 0`, `S_pred = 1`, Euler numerical point `xNum` at step size `0.05` after `20` steps),
constructing independent Gaussian probability spaces via `exists_hasLaw_indepFun` and verifying the
exact ODE flow, full row rank, positive-definite covariances, reduced observation law, single-space
`TendstoInMeasure`, and almost-sure conditional-distribution EnKF convergence. -/
theorem exists_pendulum_enkf_consistency_witness :
    ∃ (Ω₀ Ω : Type) (_ : MeasurableSpace Ω₀) (_ : MeasurableSpace Ω)
      (P₀ : Measure Ω₀) (P : Measure Ω)
      (_ : IsProbabilityMeasure P₀) (_ : IsProbabilityMeasure P)
      (μ_state : Ω₀ → EuclideanSpace ℝ (Fin 2))
      (ε_obs : Ω₀ → EuclideanSpace ℝ (Fin 2))
      (μ_seq : ℕ → Ω → Fin 2 → ℝ)
      (w_seq : ℕ → Ω → Fin 2 → ℝ),
      let g : ℝ := 981 / 100
      let l : ℝ := 3
      let f := pendulumField g l
      let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => 1 | 1 => 0
      let xNum := eulerTrajectory f (1 / 20) x₀ 20
      let H := pendulumObsMatrix
      let errCov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
      let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let μ_pred : EuclideanSpace ℝ (Fin 2) := 0
      let S_pred : Matrix (Fin 2) (Fin 2) ℝ := 1
      IsExactODESolution f
        (fun t ↦
          TauCeti.flowOfLipschitz f (lipschitzWith_pendulumField g l) t x₀) ∧
      IsFullRowRank H ∧
      errCov.PosDef ∧
      Γ.PosDef ∧
      S_pred.PosDef ∧
      HasLaw (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω)
        (multivariateGaussian (H.toEuclideanLin (xNum + μ_pred))
          (H * S_pred * Hᵀ + discretizationObsCov H errCov Γ)) P₀ ∧
      (∀ yObs : EuclideanSpace ℝ (Fin 2),
        TendstoInMeasure P
          (fun N_e ω ↦ enkfAnalysisMean H errCov Γ yObs.ofLp xNum.ofLp
            (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω))
          atTop
          (fun _ ↦ (gaussianBayesMean H μ_pred S_pred (H.toEuclideanLin xNum)
            (H * errCov * Hᵀ + Γ) yObs).ofLp) ∧
        TendstoInMeasure P
          (fun N_e ω ↦ enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
            (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω))
          atTop
          (fun _ ↦ gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ))) ∧
      (∀ᵐ yObs ∂(P₀.map (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω)),
        ∫ z, z ∂(condDistrib μ_state (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs) =
            gaussianBayesMean H μ_pred S_pred (H.toEuclideanLin xNum)
              (H * errCov * Hᵀ + Γ) yObs ∧
          TauCeti.covMatrix
              (condDistrib μ_state (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs) =
            gaussianBayesCov H S_pred (H * errCov * Hᵀ + Γ) ∧
          (∀ U ∈ 𝓝 (∫ z, z ∂(condDistrib μ_state
                (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs)).ofLp,
            Tendsto (fun N_e ↦ P.real
              {ω | enkfAnalysisMean H errCov Γ yObs.ofLp xNum.ofLp
                (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω) ∉ U})
              atTop (𝓝 0)) ∧
          (∀ V ∈ 𝓝 (TauCeti.covMatrix
                (condDistrib μ_state (fun ω ↦ H.toEuclideanLin (μ_state ω) + ε_obs ω) P₀ yObs)),
            Tendsto (fun N_e ↦ P.real
              {ω | enkfAnalysisCov H errCov Γ yObs.ofLp xNum.ofLp
                (fun n : Fin N_e ↦ μ_seq n ω) (fun n : Fin N_e ↦ w_seq n ω) ∉ V})
              atTop (𝓝 0))) := by
  let g : ℝ := 981 / 100
  let l : ℝ := 3
  let f := pendulumField g l
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => 1 | 1 => 0
  let xNum := eulerTrajectory f (1 / 20) x₀ 20
  let H := pendulumObsMatrix
  let errCov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ_pred : EuclideanSpace ℝ (Fin 2) := 0
  let S_pred : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hH : IsFullRowRank H := isFullRowRank_pendulumObsMatrix
  have hErr : errCov.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hΓ : Γ.PosDef := Matrix.PosDef.one
  have hS : S_pred.PosDef := Matrix.PosDef.one
  let ν₀ : Bool → Measure (EuclideanSpace ℝ (Fin 2)) := fun b ↦
    if b then multivariateGaussian μ_pred S_pred
    else multivariateGaussian (H.toEuclideanLin xNum) (discretizationObsCov H errCov Γ)
  have hν₀_prob : ∀ b : Bool, IsProbabilityMeasure (ν₀ b) := by
    intro b
    cases b <;> dsimp [ν₀] <;> infer_instance
  obtain ⟨Ω₀, mΩ₀, P₀, Z₀, _, hLaw₀, hInd₀, hProb₀⟩ :=
    exists_hasLaw_indepFun (fun _ : Bool ↦ EuclideanSpace ℝ (Fin 2)) ν₀
  let μ_state : Ω₀ → EuclideanSpace ℝ (Fin 2) := Z₀ true
  let ε_obs : Ω₀ → EuclideanSpace ℝ (Fin 2) := Z₀ false
  have hState : HasLaw μ_state (multivariateGaussian μ_pred S_pred) P₀ := hLaw₀ true
  have hObs_cov : HasLaw ε_obs
      (multivariateGaussian (H.toEuclideanLin xNum) (discretizationObsCov H errCov Γ)) P₀ :=
    hLaw₀ false
  have hObs : HasLaw ε_obs
      (multivariateGaussian (H.toEuclideanLin xNum) (H * errCov * Hᵀ + Γ)) P₀ := by
    simpa only [discretizationObsCov_def] using hObs_cov
  have hStateInd : μ_state ⟂ᵢ[P₀] ε_obs := hInd₀.indepFun (by decide)
  let ν : ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := Sum.elim
    (fun _ ↦ multivariateGaussian μ_pred S_pred)
    (fun _ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (H * errCov * Hᵀ + Γ))
  have hν_prob : ∀ s : ℕ ⊕ ℕ, IsProbabilityMeasure (ν s) := by
    rintro (n | n) <;> dsimp [ν] <;> infer_instance
  obtain ⟨Ω, mΩ, P, Z, hMeas, hLaw, hInd, hProb⟩ :=
    exists_hasLaw_indepFun (fun _ : ℕ ⊕ ℕ ↦ EuclideanSpace ℝ (Fin 2)) ν
  let μ_seq : ℕ → Ω → Fin 2 → ℝ := fun n ω ↦ (Z (Sum.inl n) ω).ofLp
  let w_seq : ℕ → Ω → Fin 2 → ℝ := fun n ω ↦ (Z (Sum.inr n) ω).ofLp
  have hLaw_μ : ∀ n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (μ_seq n ω)) (multivariateGaussian μ_pred S_pred) P := by
    intro n
    have hfun : (fun ω ↦ WithLp.toLp 2 (μ_seq n ω)) = Z (Sum.inl n) :=
      funext fun ω ↦ WithLp.toLp_ofLp 2 (Z (Sum.inl n) ω)
    rw [hfun]
    exact hLaw (Sum.inl n)
  have hLaw_w : ∀ n,
      HasLaw (fun ω ↦ WithLp.toLp 2 (w_seq n ω))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (H * errCov * Hᵀ + Γ)) P := by
    intro n
    have hfun : (fun ω ↦ WithLp.toLp 2 (w_seq n ω)) = Z (Sum.inr n) :=
      funext fun ω ↦ WithLp.toLp_ofLp 2 (Z (Sum.inr n) ω)
    rw [hfun]
    exact hLaw (Sum.inr n)
  have hIndep : iIndepFun (Sum.elim
      (fun n ω ↦ (Sum.inl (WithLp.toLp 2 (μ_seq n ω)) :
        EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)))
      (fun n ω ↦ Sum.inr (WithLp.toLp 2 (w_seq n ω)))) P := by
    let gMap : ℕ ⊕ ℕ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) :=
      Sum.elim (fun _ ↦ Sum.inl) (fun _ ↦ Sum.inr)
    have hg_meas : ∀ s : ℕ ⊕ ℕ, Measurable (gMap s) := by
      rintro (n | n)
      · exact measurable_inl
      · exact measurable_inr
    have hcomp := hInd.comp gMap hg_meas
    convert hcomp using 1
    funext s ω
    rcases s with n | n <;> simp [gMap, μ_seq, w_seq]
  refine ⟨Ω₀, Ω, mΩ₀, mΩ, P₀, P, hProb₀, hProb, μ_state, ε_obs, μ_seq, w_seq,
    isExactODESolution_flowOfLipschitz (lipschitzWith_pendulumField g l) x₀,
    hH, hErr, hΓ, hS, ?_, ?_, ?_⟩
  · exact hasLaw_reducedObs_of_gaussianPrior H hS.posSemidef hErr.posSemidef hΓ.posSemidef
      hState hObs_cov hStateInd
  · intro yObs
    exact tendstoInMeasure_enkfAnalysisMean_and_enkfAnalysisCov H hErr.posSemidef hΓ μ_pred
      hS.posSemidef xNum yObs hLaw_μ hLaw_w hIndep
  · refine enkfAnalysisMean_and_enkfAnalysisCov_limit_eq_condDistrib H hErr.posSemidef hΓ μ_pred
      hS.posSemidef xNum hState hObs hStateInd
      (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
      (μ_ens := fun N_e (n : Fin N_e) ω ↦ μ_seq n ω)
      (w_ens := fun N_e (n : Fin N_e) ω ↦ w_seq n ω)
      (fun _ n ↦ hLaw_μ n) (fun _ n ↦ hLaw_w n) fun N_e ↦ ?_
    have hinj : Function.Injective (Sum.map (Fin.val : Fin N_e → ℕ) (Fin.val : Fin N_e → ℕ)) :=
      Sum.map_injective.mpr ⟨Fin.val_injective, Fin.val_injective⟩
    convert hIndep.precomp hinj using 1
    funext s ω
    rcases s with n | n <;> rfl

end PendulumEnKFWitness

section PendulumMarkovPriorWitness

open scoped Matrix.Norms.L2Operator

private abbrev PendulumOptionSpace : Option ℕ → Type
  | none => EuclideanSpace ℝ (Fin 2)
  | some _ => ℝ

private instance instMeasurableSpacePendulumOptionSpace (o : Option ℕ) :
    MeasurableSpace (PendulumOptionSpace o) :=
  match o with
  | none => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
  | some _ => inferInstanceAs (MeasurableSpace ℝ)

private lemma norm_eulerTrajectory_pendulum_le (g l : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ k) :
    ‖eulerTrajectory (pendulumField g l) (1 / k) x₀ m‖ ≤
      Real.exp (max 1 (Real.toNNReal |g / l|)) * ‖x₀‖ := by
  let f := pendulumField g l
  let K : ℝ := (max 1 (Real.toNNReal |g / l|) : ℝ≥0)
  have hf := lipschitzWith_pendulumField g l
  have hf0 : f 0 = 0 := by
    ext i
    fin_cases i <;> simp [f]
  have hbound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ K * ‖x‖ := fun x ↦ by
    have hd := hf.dist_le_mul x 0
    simpa [f, hf0, dist_eq_norm, K] using hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hh_nonneg : 0 ≤ (1 : ℝ) / k := by positivity
  have hind : ∀ r : ℕ, ‖eulerTrajectory f (1 / k) x₀ r‖ ≤
      (1 + K * (1 / k)) ^ r * ‖x₀‖ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [eulerTrajectory_succ, forwardEulerStep_apply]
      calc ‖eulerTrajectory f (1 / k) x₀ r +
              ((1 : ℝ) / k) • f (eulerTrajectory f (1 / k) x₀ r)‖
          ≤ ‖eulerTrajectory f (1 / k) x₀ r‖ +
              ((1 : ℝ) / k) * ‖f (eulerTrajectory f (1 / k) x₀ r)‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, Real.norm_of_nonneg hh_nonneg]
        _ ≤ ‖eulerTrajectory f (1 / k) x₀ r‖ +
              ((1 : ℝ) / k) * (K * ‖eulerTrajectory f (1 / k) x₀ r‖) := by
            gcongr
            exact hbound _
        _ = (1 + K * ((1 : ℝ) / k)) * ‖eulerTrajectory f (1 / k) x₀ r‖ := by
            ring
        _ ≤ (1 + K * ((1 : ℝ) / k)) * ((1 + K * ((1 : ℝ) / k)) ^ r * ‖x₀‖) := by
            refine mul_le_mul_of_nonneg_left ih ?_
            positivity
        _ = (1 + K * ((1 : ℝ) / k)) ^ (r + 1) * ‖x₀‖ := by ring
  have hpow_le : (1 + K * ((1 : ℝ) / k)) ^ m ≤ Real.exp K := by
    have h1 : (1 : ℝ) ≤ 1 + K * ((1 : ℝ) / k) := by
      have : 0 ≤ K * ((1 : ℝ) / k) := by positivity
      linarith
    calc (1 + K * ((1 : ℝ) / k)) ^ m
        ≤ (1 + K * ((1 : ℝ) / k)) ^ k := pow_le_pow_right₀ h1 hm
      _ ≤ (Real.exp (K * ((1 : ℝ) / k))) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (K * ((1 : ℝ) / k))]) k
      _ = Real.exp ((k : ℝ) * (K * ((1 : ℝ) / k))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp K := by
          congr 1
          field_simp [hk_pos.ne']
  exact (hind m).trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))

private noncomputable def pendulumPrefixState
    (h : ℕ → ℝ) (L : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)) (k m : ℕ)
    (g : (o : (insert none ((Finset.range m).image some) : Finset (Option ℕ))) →
      PendulumOptionSpace o.1) :
    (r : ℕ) → r ≤ m → EuclideanSpace ℝ (Fin 2)
  | 0, _ => h k • g ⟨none, Finset.mem_insert_self _ _⟩
  | r + 1, hr =>
      let prev := pendulumPrefixState h L k m g r (Nat.le_of_succ_le hr)
      let hr_mem : (some r : Option ℕ) ∈
          (insert none ((Finset.range m).image some) : Finset (Option ℕ)) :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hr))
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((1 + h k * g ⟨some r, hr_mem⟩) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) prev + L k r

private lemma measurable_pendulumPrefixState
    (h : ℕ → ℝ) (L : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)) (k m r : ℕ) (hr : r ≤ m) :
    Measurable (fun g : (o : (insert none ((Finset.range m).image some) :
        Finset (Option ℕ))) → PendulumOptionSpace o.1 ↦
      pendulumPrefixState h L k m g r hr) := by
  let T : Finset (Option ℕ) := insert none ((Finset.range m).image some)
  induction r with
  | zero =>
    have h0 : Measurable (fun g : (o : T) → PendulumOptionSpace o.1 ↦
        (g ⟨none, Finset.mem_insert_self _ _⟩ : EuclideanSpace ℝ (Fin 2))) :=
      measurable_pi_apply (X := fun o : T ↦ PendulumOptionSpace o.1)
        ⟨none, Finset.mem_insert_self _ _⟩
    exact h0.const_smul (h k)
  | succ r ih =>
    have hprev := ih (Nat.le_of_succ_le hr)
    have hr_mem : (some r : Option ℕ) ∈ T :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hr))
    have hcoord : Measurable (fun g : (o : T) → PendulumOptionSpace o.1 ↦
        (g ⟨some r, hr_mem⟩ : ℝ)) :=
      measurable_pi_apply (X := fun o : T ↦ PendulumOptionSpace o.1) ⟨some r, hr_mem⟩
    have hcoeff : Measurable (fun g : (o : T) → PendulumOptionSpace o.1 ↦
        (1 + h k * g ⟨some r, hr_mem⟩) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
      (measurable_const.add (hcoord.const_mul (h k))).smul measurable_const
    have hclm : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
      ({ toFun := Matrix.toEuclideanCLM (𝕜 := ℝ)
         map_add' := map_add _
         map_smul' := map_smul _ } :
        Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).continuous_of_finiteDimensional
    have happ : Measurable (fun g : (o : T) → PendulumOptionSpace o.1 ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 + h k * g ⟨some r, hr_mem⟩) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (pendulumPrefixState h L k m g r (Nat.le_of_succ_le hr))) :=
      _root_.isBoundedBilinearMap_apply.continuous.measurable.comp
        ((hclm.measurable.comp hcoeff).prodMk hprev)
    exact happ.add measurable_const

private lemma pendulumPrefixState_eq_markovPriorMatrixState {Ω : Type*}
    (z₀ : Ω → EuclideanSpace ℝ (Fin 2)) (ξ : ℕ → Ω → ℝ)
    (Z : (o : Option ℕ) → Ω → PendulumOptionSpace o)
    (hz₀ : ∀ ω, Z none ω = z₀ ω) (hξ : ∀ m ω, Z (some m) ω = ξ m ω)
    (h : ℕ → ℝ) (L : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)) (k m r : ℕ) (hr : r ≤ m) (ω : Ω) :
    pendulumPrefixState h L k m
        (fun (o : (insert none ((Finset.range m).image some) : Finset (Option ℕ))) ↦
          Z o.1 ω) r hr =
      markovPriorMatrixState (fun r ω ↦ (1 + h k * ξ r ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (L k) (fun ω ↦ h k • z₀ ω) r ω := by
  induction r with
  | zero =>
    simp [pendulumPrefixState, hz₀]
  | succ r ih =>
    simp only [pendulumPrefixState, markovPriorMatrixState_succ, hξ, ih (Nat.le_of_succ_le hr)]

/-- Concrete intended-domain joint-satisfiability witness for the Markov prior convergence rate on
the nonlinear pendulum Euler discretization: on one shared `Option ℕ` probability space `(Ω, P)`
carrying independent `z₀ ~ N(0, 1)` and i.i.d. `ξ m ~ N(0, 1)`, setting `h k = 1 / k`,
`μ₀ k ω = (h k) • z₀ ω`, `M k m ω = (1 + h k * ξ m ω) • 1`, and `L k m` to the exact pendulum Euler
local error at step `m`, all transition, local-error, initial-moment, and step-independence
hypotheses hold uniformly over `1 ≤ k` and `m < k`, yielding both
`tendsto_sup_prob_markovPriorMatrixState` and `isTightFamily_markovPriorMatrixState` at rate
`h k ^ 1`. -/
theorem exists_pendulum_markovPrior_convergence_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z₀ : Ω → EuclideanSpace ℝ (Fin 2)) (ξ : ℕ → Ω → ℝ),
      let g : ℝ := 981 / 100
      let l : ℝ := 3
      let f := pendulumField g l
      let φ := TauCeti.flowOfLipschitz f (lipschitzWith_pendulumField g l)
      let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => 1 | 1 => 0
      let h : ℕ → ℝ := fun k ↦ 1 / k
      let μ₀ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ h k • z₀ ω
      let M : ℕ → ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ :=
        fun k m ω ↦ (1 + h k * ξ m ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let L : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun k m ↦
        localError φ (forwardEulerStep f) (h k)
          (eulerTrajectory f (h k) x₀ m)
      HasLaw z₀ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) P ∧
      (∀ m : ℕ, HasLaw (ξ m) (gaussianReal 0 1) P) ∧
      Tendsto
        (fun ε : ℝ ↦ ⨆ (k : ℕ) (_ : (1 : ℝ) ≤ (k : ℝ)),
          P.real {ω | ε ≤ ‖(h k ^ (1 : ℝ))⁻¹ •
            markovPriorMatrixState (M k) (L k) (μ₀ k) (1 * k) ω‖})
        atTop (𝓝 0) ∧
      IsTightFamily P atTop
        (fun k ω ↦ (h k ^ (1 : ℝ))⁻¹ •
          markovPriorMatrixState (M k) (L k) (μ₀ k) (1 * k) ω) := by
  let g : ℝ := 981 / 100
  let l : ℝ := 3
  let f := pendulumField g l
  let hf := lipschitzWith_pendulumField g l
  let φ := TauCeti.flowOfLipschitz f hf
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun | 0 => 1 | 1 => 0
  let h : ℕ → ℝ := fun k ↦ 1 / k
  let ν : (o : Option ℕ) → Measure (PendulumOptionSpace o) := fun o ↦ match o with
    | none => multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
    | some _ => gaussianReal 0 1
  have hν_prob : ∀ o, IsProbabilityMeasure (ν o) := fun o ↦ by
    cases o <;> dsimp [ν] <;> infer_instance
  obtain ⟨Ω, mΩ, P, Z, hMeas, hLaw, hInd, hProb⟩ :=
    exists_hasLaw_indepFun PendulumOptionSpace ν
  let z₀ : Ω → EuclideanSpace ℝ (Fin 2) := Z none
  let ξ : ℕ → Ω → ℝ := fun m ↦ Z (some m)
  let μ₀ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ h k • z₀ ω
  let M : ℕ → ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k m ω ↦ (1 + h k * ξ m ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let L : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun k m ↦
    localError φ (forwardEulerStep f) (h k)
      (eulerTrajectory f (h k) x₀ m)
  have hz₀ : HasLaw z₀ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) P := hLaw none
  have hξ : ∀ m : ℕ, HasLaw (ξ m) (gaussianReal 0 1) P := fun m ↦ hLaw (some m)
  let K : ℝ := (max 1 (Real.toNNReal |g / l|) : ℝ≥0)
  let C_M : ℝ := 1
  let C_L : ℝ := K ^ 2 * Real.exp (2 * K) * ‖x₀‖
  let C_μ : ℝ := ∫ ω, ‖z₀ ω‖ ∂P
  have hC_M : 0 < C_M := one_pos
  have hC_L : 0 ≤ C_L := by positivity
  have hC_μ : 0 ≤ C_μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hh : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) → h k = 1 / k := fun _ _ ↦ rfl
  have hM_meas : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) → ∀ m < 1 * k, AEMeasurable (M k m) P := by
    intro k _ m _
    exact ((measurable_const.add ((hMeas (some m)).const_mul (h k))).smul
      measurable_const).aemeasurable
  have hμ₀_meas : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) → AEMeasurable (μ₀ k) P := by
    intro k _
    exact ((hMeas none).const_smul (h k)).aemeasurable
  have hI : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) → ∀ m < 1 * k,
      Integrable (fun ω ↦ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - M k m ω‖) P ∧
        ∫ ω, ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - M k m ω‖ ∂P ≤ C_M * h k := by
    intro k _ m _
    have hh_nn : 0 ≤ h k := by dsimp [h]; positivity
    have hm_law : HasLaw (fun ω ↦ 1 + h k * ξ m ω)
        (gaussianReal 1 (NNReal.mk ((h k) ^ 2) (sq_nonneg (h k)))) P := by
      simpa only [mul_zero, zero_add, mul_one] using
        gaussianReal_const_add (gaussianReal_const_mul (hξ m) (h k)) 1
    refine ⟨integrable_norm_one_sub_scalarGaussian hm_law, ?_⟩
    have hle := expectation_norm_one_sub_scalarGaussian_le (dX := 2) hh_nn hm_law
    simpa [C_M, M] using hle
  have hII : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) → ∀ m < 1 * k,
      ‖L k m‖ ≤ C_L * h k ^ ((1 : ℝ) + 1) := by
    intro k hk m hm
    have hk1 : 1 ≤ k := by exact_mod_cast hk
    have hm_le : m ≤ k := by omega
    have hh_nn : 0 ≤ h k := by dsimp [h]; positivity
    have hh_le : h k ≤ 1 := by
      dsimp [h]
      exact div_le_one_of_le₀ hk (Nat.cast_nonneg k)
    have hf0 : pendulumField g l 0 = 0 := by
      ext i
      fin_cases i <;> simp
    have hEuler_bd : ‖eulerTrajectory f (h k) x₀ m‖ ≤ Real.exp K * ‖x₀‖ :=
      norm_eulerTrajectory_pendulum_le g l x₀ hk1 hm_le
    have hf_bd : ‖f (eulerTrajectory f (h k) x₀ m)‖ ≤
        K * (Real.exp K * ‖x₀‖) := by
      have hd := hf.dist_le_mul (eulerTrajectory f (h k) x₀ m) 0
      simp only [hf0, dist_eq_norm, sub_zero] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hEuler_bd (NNReal.coe_nonneg _))
    have hL_eq : L k m =
        φ (h k) (eulerTrajectory f (h k) x₀ m) -
          (eulerTrajectory f (h k) x₀ m +
            (h k) • f (eulerTrajectory f (h k) x₀ m)) := by
      simp [L, localError_apply, forwardEulerStep_apply]
    have htaylor := norm_flowOfLipschitz_sub_taylor1_le hf
      (eulerTrajectory f (h k) x₀ m) hh_nn
    have hexp_le : Real.exp (K * h k) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (NNReal.coe_nonneg _) hh_le)
    have hrpow : h k ^ ((1 : ℝ) + 1) = h k ^ (2 : ℕ) := by
      norm_num
    rw [hL_eq, hrpow]
    calc ‖φ (h k) (eulerTrajectory f (h k) x₀ m) -
            (eulerTrajectory f (h k) x₀ m +
              (h k) • f (eulerTrajectory f (h k) x₀ m))‖
        ≤ K * ‖f (eulerTrajectory f (h k) x₀ m)‖ *
            Real.exp (K * h k) * (h k ^ 2 / 2) := htaylor
      _ ≤ K * (K * (Real.exp K * ‖x₀‖)) * Real.exp K * (h k ^ 2) := by
          refine mul_le_mul ?_ (by linarith [sq_nonneg (h k)]) (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hf_bd (NNReal.coe_nonneg _))
            hexp_le (Real.exp_pos _).le (by positivity)
      _ = C_L * h k ^ 2 := by
          dsimp only [C_L]
          rw [show Real.exp (2 * K) = Real.exp K * Real.exp K by
            rw [← Real.exp_add]; ring_nf]
          ring
  have hz₀_int : Integrable (fun ω ↦ ‖z₀ ω‖) P := by
    have hmg : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)).norm
    exact hz₀.integrable_comp hmg
  have hIII : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) →
      Integrable (fun ω ↦ ‖μ₀ k ω‖) P ∧ ∫ ω, ‖μ₀ k ω‖ ∂P ≤ C_μ * h k ^ (1 : ℝ) := by
    intro k hk
    have hh_nn : 0 ≤ h k := by dsimp [h]; positivity
    have hnorm_eq : (fun ω ↦ ‖μ₀ k ω‖) = fun ω ↦ h k * ‖z₀ ω‖ := by
      ext ω
      simp [μ₀, norm_smul, Real.norm_of_nonneg hh_nn]
    refine ⟨?_, ?_⟩
    · rw [hnorm_eq]
      exact hz₀_int.const_mul (h k)
    · rw [hnorm_eq, integral_const_mul, Real.rpow_one]
      exact le_of_eq (mul_comm _ _)
  have hIV : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) → ∀ m < 1 * k,
      IndepFun (M k m) (markovPriorMatrixState (M k) (L k) (μ₀ k) m) P := by
    intro k _ m _
    let S : Finset (Option ℕ) := {some m}
    let T : Finset (Option ℕ) := insert none ((Finset.range m).image some)
    have hST : Disjoint S T := by
      refine Finset.disjoint_singleton_left.mpr ?_
      simp [T]
    have hIndST := hInd.indepFun_finset S T hST hMeas
    let projM : ((o : S) → PendulumOptionSpace o.1) → Matrix (Fin 2) (Fin 2) ℝ := fun g_S ↦
      (1 + h k * g_S ⟨some m, Finset.mem_singleton_self _⟩) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hprojM_meas : Measurable projM := by
      have hm_eval : Measurable (fun g_S : (o : S) → PendulumOptionSpace o.1 ↦
          (g_S ⟨some m, Finset.mem_singleton_self _⟩ : ℝ)) :=
        measurable_pi_apply (X := fun o : S ↦ PendulumOptionSpace o.1)
          ⟨some m, Finset.mem_singleton_self _⟩
      exact (measurable_const.add (hm_eval.const_mul (h k))).smul measurable_const
    let projState : ((o : T) → PendulumOptionSpace o.1) → EuclideanSpace ℝ (Fin 2) := fun g_T ↦
      pendulumPrefixState h L k m g_T m le_rfl
    have hprojState_meas : Measurable projState :=
      measurable_pendulumPrefixState h L k m m le_rfl
    have hcomp := hIndST.comp hprojM_meas hprojState_meas
    refine hcomp.congr ?_ ?_
    · exact Eventually.of_forall fun ω ↦ by rfl
    · exact Eventually.of_forall fun ω ↦
        pendulumPrefixState_eq_markovPriorMatrixState z₀ ξ Z (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          h L k m m le_rfl ω
  have hSup := tendsto_sup_prob_markovPriorMatrixState (hΔt := one_pos) hC_M hC_L hC_μ hh
    hM_meas hμ₀_meas hI hII hIII hIV
  have hTight := isTightFamily_markovPriorMatrixState (hΔt := one_pos) hC_M hC_L hC_μ hh
    hM_meas hμ₀_meas hI hII hIII hIV
  simp only [min_self] at hSup hTight
  exact ⟨Ω, mΩ, P, hProb, z₀, ξ, hz₀, hξ, hSup, hTight⟩

end PendulumMarkovPriorWitness

end IntendedDomainWitnesses

end Papers.arxiv_2607_26552
