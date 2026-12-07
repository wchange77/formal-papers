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

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Papers.arxiv_2408_02777.DatasetDefs
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Sum

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLawExists

/-!
# Problem Formulation, Gaussian Decoupling, and System Identification (`arXiv:2408.02777`)

This module formalizes Sections 2 and 3.1 of Joshua Pilipovsky and Panagiotis Tsiotras,
*"DUST: A Framework for Data-Driven Density Steering"* (`arXiv:2408.02777v1`,
`main_revision_v2.tex`) on top of `Defs` and `DatasetDefs` under
standard Lean axioms:

1. **Pointwise state-deviation and stage-cost decoupling** (`Section 2.2`): closed-loop deviation
   $\tilde{x}_{k+1} = (A + B K_k) \tilde{x}_k + \xi_k$, rank-one outer-product covariance update,
   cyclic trace identity $z^\top M z = \mathrm{tr}(M z z^\top)$, and pointwise stage-cost
   separation.
2. **Stochastic Gaussian trajectory propagation and Bochner cost separation** (`Section 2.1–2.2`):
   `stochasticStateTraj`, `stochasticFeedbackInput`, `stochasticStageCost`, `stochasticTotalCost`,
   Gaussian shock realization `IsGaussianNoiseRealization` on `Option ℕ` via
   `multivariateGaussian`, `HasLaw`, and `iIndepFun`, past-future independence
   `indepFun_stochasticStateTraj_noise`, law propagation `hasLaw_stochasticStateTraj`, moment
   propagation (`vecMean_stochasticStateTraj`, `vecCov_stochasticStateTraj`,
   `vecMean_stochasticFeedbackInput`, `vecCov_stochasticFeedbackInput`), expectation separation
   `integral_stochasticTotalCost_eq_totalSeparatedCost`, horizon controllability feasibility
   `IsHorizonControllable.exists_isDDMSAdmissible`, and a `Fin 2` non-vacuity witness.
3. **Behavioral system identification and indirect DD-MS** (`Section 3.1`): data-based mean
   dynamics representation `(X_{1,T} - \Xi_{0,T}) \mathcal{S}^\dagger`, Frobenius-norm
   least-squares optimality and uniqueness `sysID_least_squares_frobenius`, and exact equivalence
   of feasible sets and objectives between the data-driven mean steering problem and DD-MS.

## Main declarations

- Pointwise decoupling: `ltiNextState_sub_meanStep`, `ltiNextStateNoise_sub_meanStep`,
  `vecMulVec_ltiNextState_sub_meanStep`, `covStep_eq_of_vecMulVec`,
  `dotProduct_mulVec_eq_trace_vecMulVec`,
  `stageCost_eq_meanStageCost_add_covStageCost_vecMulVec_add_cross`,
  `stageCost_eq_meanStageCost_add_covStageCost`,
  `sum_meanStageCost_add_covStageCost_eq_totalSeparatedCost`.
- Stochastic Gaussian separation: `stochasticStateTraj`, `stochasticFeedbackInput`,
  `stochasticStageCost`, `stochasticTotalCost`, `LtiShockSpace`, `ltiShockFamily`,
  `IsGaussianNoiseRealization`, `measurable_stochasticStateTraj`,
  `indepFun_stochasticStateTraj_noise`, `hasLaw_stochasticStateTraj`,
  `vecMean_stochasticStateTraj`, `vecCov_stochasticStateTraj`, `vecMean_stochasticFeedbackInput`,
  `vecCov_stochasticFeedbackInput`, `integral_stochasticTotalCost_eq_totalSeparatedCost`,
  `IsHorizonControllable.exists_isDDMSAdmissible`, `exists_gaussianNoiseRealization_fin_two`.
- Behavioral system ID: `TrajectoryDataset.dataMeanMatrix_Ξ0T_eq_fromCols`,
  `TrajectoryDataset.dataMeanFv_Ξ0T_eq`, `TrajectoryDataset.dataMeanFμ_Ξ0T_eq`,
  `fromCols_eq_of_isRealizationOf_of_hasPEData`, `meanStep_eq_dataMeanMatrix`,
  `meanStep_eq_dataMeanFv_add_dataMeanFμ`, `sysID_least_squares_residual_eq_zero_iff`,
  `sysID_least_squares_unique`, `sysID_least_squares_frobenius`,
  `TrajectoryDataset.isDDMSConstraintValid_iff_isDDMSAdmissible`, `ddms_problem_cost_eq`,
  `ddms_problem_equiv`.

## Source correspondence

Source paper in `main_revision_v2.tex`:
- `\label{subsec:DDCS_problem}`:
  `stochasticStateTraj`, `stochasticFeedbackInput`, `stochasticStageCost`, `stochasticTotalCost`,
  `IsGaussianNoiseRealization`, `indepFun_stochasticStateTraj_noise`,
  `IsHorizonControllable.exists_isDDMSAdmissible`.
- `\label{subsec:PS_reformulation}`:
  `ltiNextState_sub_meanStep`, `vecMulVec_ltiNextState_sub_meanStep`, `covStep_eq_of_vecMulVec`,
  `dotProduct_mulVec_eq_trace_vecMulVec`, `stageCost_eq_meanStageCost_add_covStageCost`,
  `hasLaw_stochasticStateTraj`, `vecMean_stochasticStateTraj`, `vecCov_stochasticStateTraj`,
  `vecMean_stochasticFeedbackInput`, `vecCov_stochasticFeedbackInput`,
  `integral_stochasticTotalCost_eq_totalSeparatedCost`.
- `\label{sec:DataDrivenDesign}`:
  `TrajectoryDataset.dataMeanMatrix_Ξ0T_eq_fromCols`, `fromCols_eq_of_isRealizationOf_of_hasPEData`,
  `meanStep_eq_dataMeanMatrix`, `meanStep_eq_dataMeanFv_add_dataMeanFμ`,
  `sysID_least_squares_residual_eq_zero_iff`, `sysID_least_squares_unique`,
  `sysID_least_squares_frobenius`, `TrajectoryDataset.isDDMSConstraintValid_iff_isDDMSAdmissible`,
  `ddms_problem_cost_eq`, `ddms_problem_equiv`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02777

open Matrix

/-! ### Part 1: Pointwise State-Deviation and Stage-Cost Decoupling -/

section PointwiseDecoupling

/-- Under the affine feedback policy $u_k = K_k (x_k - \mu_k) + v_k$ and mean update
$\mu_{k+1} = A \mu_k + B v_k$, the state deviation $\tilde{x}_k = x_k - \mu_k$ evolves according
to $\tilde{x}_{k+1} = (A + B K_k) \tilde{x}_k + \xi_k$. -/
theorem ltiNextState_sub_meanStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (μ x ξ : Fin n → ℝ) (v : Fin m → ℝ) :
    ltiNextState A B x (affineControlLaw K μ v x) ξ - meanStep A B μ v =
      (A + B * K) *ᵥ (x - μ) + ξ := by
  simp only [ltiNextState_def, affineControlLaw_def, meanStep_def, Matrix.mulVec_add,
    Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

/-- Channel-noise form of the closed-loop state deviation update:
$x_{k+1} - \mu_{k+1} = (A + B K_k)(x_k - \mu_k) + D w_k$. -/
theorem ltiNextStateNoise_sub_meanStep {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (μ x : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin d → ℝ) :
    ltiNextStateNoise A B D x (affineControlLaw K μ v x) w - meanStep A B μ v =
      (A + B * K) *ᵥ (x - μ) + D *ᵥ w := by
  rw [ltiNextStateNoise_eq_ltiNextState]
  exact ltiNextState_sub_meanStep A B K μ x (D *ᵥ w) v

private lemma vecMulVec_mulVec_left {n p q : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    Matrix.vecMulVec (M *ᵥ a) b = M * Matrix.vecMulVec a b := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_mulVec_right {n p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (a : Fin n → ℝ) (b : Fin p → ℝ) :
    Matrix.vecMulVec a (M *ᵥ b) = Matrix.vecMulVec a b * Mᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_add_add {n : ℕ} (a b c d : Fin n → ℝ) :
    Matrix.vecMulVec (a + b) (c + d) =
      Matrix.vecMulVec a c + Matrix.vecMulVec a d +
        Matrix.vecMulVec b c + Matrix.vecMulVec b d := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- Pointwise rank-one outer-product expansion for the next-step state deviation
$\tilde{x}_{k+1} = (A + B K_k)\tilde{x}_k + \xi_k$. -/
theorem vecMulVec_ltiNextState_sub_meanStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (μ x ξ : Fin n → ℝ) (v : Fin m → ℝ) :
    Matrix.vecMulVec
        (ltiNextState A B x (affineControlLaw K μ v x) ξ - meanStep A B μ v)
        (ltiNextState A B x (affineControlLaw K μ v x) ξ - meanStep A B μ v) =
      (A + B * K) * Matrix.vecMulVec (x - μ) (x - μ) * (A + B * K)ᵀ +
        (A + B * K) * Matrix.vecMulVec (x - μ) ξ +
        Matrix.vecMulVec ξ (x - μ) * (A + B * K)ᵀ + Matrix.vecMulVec ξ ξ := by
  rw [ltiNextState_sub_meanStep, vecMulVec_add_add, vecMulVec_mulVec_left, vecMulVec_mulVec_right,
    vecMulVec_mulVec_left, vecMulVec_mulVec_right, ← Matrix.mul_assoc]

/-- When the state-disturbance cross outer products vanish and the state-deviation and disturbance
outer products equal $\Sigma_k$ and $\Sigma_\xi$, the next-step outer product equals `covStep`. -/
theorem covStep_eq_of_vecMulVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (μ x ξ : Fin n → ℝ) (v : Fin m → ℝ)
    (hPk : Matrix.vecMulVec (x - μ) (x - μ) = Pk)
    (hPξ : Matrix.vecMulVec ξ ξ = Pξ)
    (hCross : (A + B * K) * Matrix.vecMulVec (x - μ) ξ +
      Matrix.vecMulVec ξ (x - μ) * (A + B * K)ᵀ = 0) :
    Matrix.vecMulVec
        (ltiNextState A B x (affineControlLaw K μ v x) ξ - meanStep A B μ v)
        (ltiNextState A B x (affineControlLaw K μ v x) ξ - meanStep A B μ v) =
      covStep A B Pξ K Pk := by
  rw [vecMulVec_ltiNextState_sub_meanStep, hPk, hPξ, covStep_def]
  calc
    (A + B * K) * Pk * (A + B * K)ᵀ + (A + B * K) * Matrix.vecMulVec (x - μ) ξ +
        Matrix.vecMulVec ξ (x - μ) * (A + B * K)ᵀ + Pξ
      = (A + B * K) * Pk * (A + B * K)ᵀ +
          ((A + B * K) * Matrix.vecMulVec (x - μ) ξ +
            Matrix.vecMulVec ξ (x - μ) * (A + B * K)ᵀ) + Pξ := by abel
    _ = (A + B * K) * Pk * (A + B * K)ᵀ + Pξ := by rw [hCross, add_zero]

/-- Cyclic trace identity for a quadratic form: $z^\top M z = \mathrm{tr}(M z z^\top)$. -/
theorem dotProduct_mulVec_eq_trace_vecMulVec {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (z : Fin p → ℝ) :
    z ⬝ᵥ M *ᵥ z = (M * Matrix.vecMulVec z z).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_add_mulVec_add {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (a b : Fin p → ℝ) :
    (a + b) ⬝ᵥ M *ᵥ (a + b) =
      a ⬝ᵥ M *ᵥ a + b ⬝ᵥ M *ᵥ b + (a ⬝ᵥ M *ᵥ b + b ⬝ᵥ M *ᵥ a) := by
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring

/-- Pointwise quadratic stage-cost decomposition under `affineControlLaw K μ v` into
`meanStageCost`, `covStageCost`, and bilinear cross terms in $x - \mu$. -/
theorem stageCost_eq_meanStageCost_add_covStageCost_vecMulVec_add_cross {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (xr μ x : Fin n → ℝ) (v : Fin m → ℝ) :
    (x - xr) ⬝ᵥ Q *ᵥ (x - xr) + affineControlLaw K μ v x ⬝ᵥ R *ᵥ affineControlLaw K μ v x =
      meanStageCost Q R xr μ v +
        covStageCost Q R (Matrix.vecMulVec (x - μ) (x - μ)) K +
        ((μ - xr) ⬝ᵥ Q *ᵥ (x - μ) + (x - μ) ⬝ᵥ Q *ᵥ (μ - xr) +
          v ⬝ᵥ R *ᵥ (K *ᵥ (x - μ)) + (K *ᵥ (x - μ)) ⬝ᵥ R *ᵥ v) := by
  have hx : x - xr = (μ - xr) + (x - μ) := by abel
  have hu : affineControlLaw K μ v x = v + K *ᵥ (x - μ) := by
    simp only [affineControlLaw_def, add_comm]
  have hQ := dotProduct_add_mulVec_add Q (μ - xr) (x - μ)
  have hR := dotProduct_add_mulVec_add R v (K *ᵥ (x - μ))
  have htrQ : (x - μ) ⬝ᵥ Q *ᵥ (x - μ) = (Q * Matrix.vecMulVec (x - μ) (x - μ)).trace :=
    dotProduct_mulVec_eq_trace_vecMulVec Q (x - μ)
  have htrR : (K *ᵥ (x - μ)) ⬝ᵥ R *ᵥ (K *ᵥ (x - μ)) =
      (R * K * Matrix.vecMulVec (x - μ) (x - μ) * Kᵀ).trace := by
    rw [dotProduct_mulVec_eq_trace_vecMulVec R (K *ᵥ (x - μ)), vecMulVec_mulVec_left,
      vecMulVec_mulVec_right]
    simp only [Matrix.mul_assoc]
  rw [hx, hu, hQ, hR, htrQ, htrR, meanStageCost_def, covStageCost_def]
  ring

/-- When the cross terms linear in $x - \mu$ vanish and $(x - \mu)(x - \mu)^\top = \Sigma_k$, the
quadratic stage cost separates into `meanStageCost Q R xr μ v + covStageCost Q R Pk K`. -/
theorem stageCost_eq_meanStageCost_add_covStageCost {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (xr μ x : Fin n → ℝ) (v : Fin m → ℝ)
    (hPk : Matrix.vecMulVec (x - μ) (x - μ) = Pk)
    (hCross : (μ - xr) ⬝ᵥ Q *ᵥ (x - μ) + (x - μ) ⬝ᵥ Q *ᵥ (μ - xr) +
      v ⬝ᵥ R *ᵥ (K *ᵥ (x - μ)) + (K *ᵥ (x - μ)) ⬝ᵥ R *ᵥ v = 0) :
    (x - xr) ⬝ᵥ Q *ᵥ (x - xr) + affineControlLaw K μ v x ⬝ᵥ R *ᵥ affineControlLaw K μ v x =
      meanStageCost Q R xr μ v + covStageCost Q R Pk K := by
  rw [stageCost_eq_meanStageCost_add_covStageCost_vecMulVec_add_cross, hPk, hCross, add_zero]

/-- Summing `meanStageCost + covStageCost` over $k \in \{0, \dots, N-1\}$ yields
`totalSeparatedCost N Q R xr μ v Pseq K`. -/
theorem sum_meanStageCost_add_covStageCost_eq_totalSeparatedCost {n m : ℕ} (N : ℕ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (xr μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    (∑ k ∈ Finset.range N,
        (meanStageCost (Q k) (R k) (xr k) (μ k) (v k) +
          covStageCost (Q k) (R k) (Pseq k) (K k))) =
      totalSeparatedCost N Q R xr μ v Pseq K := by
  rw [Finset.sum_add_distrib, ← meanCost_def, ← covCost_def, totalSeparatedCost_def]

end PointwiseDecoupling

/-! ### Part 2: Stochastic Gaussian Trajectory and Expectation Cost Separation -/

section StochasticGaussianSeparation

open MeasureTheory ProbabilityTheory

section TrajectoryAndShockDefs

/-- Closed-loop stochastic LTI state trajectory $x_k(\omega)$ under the affine state-feedback law
$u_k(\omega) = K_k(x_k(\omega) - \mu_k) + v_k$, where $\mu_k$ is `meanTrajectory A B μ₀ v k`. -/
def stochasticStateTraj {n m d : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) : ℕ → Ω → Fin n → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦
      let xk := stochasticStateTraj A B D μ₀ K v x₀ w k ω
      ltiNextStateNoise A B D xk
        (affineControlLaw (K k) (meanTrajectory A B μ₀ v k) (v k) xk) (w k ω)

/-- Recursor characterization of `stochasticStateTraj`. -/
theorem stochasticStateTraj_def {n m d : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) :
    stochasticStateTraj A B D μ₀ K v x₀ w =
      Nat.rec x₀ fun k xk ω ↦
        ltiNextStateNoise A B D (xk ω)
          (affineControlLaw (K k) (meanTrajectory A B μ₀ v k) (v k) (xk ω)) (w k ω) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => funext ω; simp only [stochasticStateTraj, ih]

/-- Initial state evaluation `stochasticStateTraj ... 0 = x₀`. -/
@[simp, grind =]
lemma stochasticStateTraj_zero {n m d : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) :
    stochasticStateTraj A B D μ₀ K v x₀ w 0 = x₀ := rfl

/-- One-step stochastic state transition equation for `stochasticStateTraj`. -/
@[simp, grind =]
lemma stochasticStateTraj_succ {n m d : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) :
    stochasticStateTraj A B D μ₀ K v x₀ w (k + 1) ω =
      ltiNextStateNoise A B D (stochasticStateTraj A B D μ₀ K v x₀ w k ω)
        (affineControlLaw (K k) (meanTrajectory A B μ₀ v k) (v k)
          (stochasticStateTraj A B D μ₀ K v x₀ w k ω)) (w k ω) := rfl

/-- Closed-loop affine state-feedback input $u_k(\omega) = K_k(x_k(\omega) - \mu_k) + v_k$. -/
def stochasticFeedbackInput {n m d : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) : Fin m → ℝ :=
  affineControlLaw (K k) (meanTrajectory A B μ₀ v k) (v k)
    (stochasticStateTraj A B D μ₀ K v x₀ w k ω)

/-- Definitional expansion of `stochasticFeedbackInput` at step `k`. -/
theorem stochasticFeedbackInput_def {n m d : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (k : ℕ) :
    stochasticFeedbackInput A B D μ₀ K v x₀ w k =
      fun ω ↦ affineControlLaw (K k) (meanTrajectory A B μ₀ v k) (v k)
        (stochasticStateTraj A B D μ₀ K v x₀ w k ω) := rfl

/-- Pointwise evaluation of `stochasticFeedbackInput`. -/
@[simp, grind =]
lemma stochasticFeedbackInput_apply {n m d : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) :
    stochasticFeedbackInput A B D μ₀ K v x₀ w k ω =
      affineControlLaw (K k) (meanTrajectory A B μ₀ v k) (v k)
        (stochasticStateTraj A B D μ₀ K v x₀ w k ω) := rfl

/-- Single-stage stochastic quadratic cost $(x(\omega) - x^r)^\top Q (x(\omega) - x^r) +
u(\omega)^\top R u(\omega)$. -/
def stochasticStageCost {n m : ℕ} {Ω : Type*} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (xr : Fin n → ℝ) (x : Ω → Fin n → ℝ) (u : Ω → Fin m → ℝ)
    (ω : Ω) : ℝ :=
  (x ω - xr) ⬝ᵥ Q *ᵥ (x ω - xr) + u ω ⬝ᵥ R *ᵥ u ω

/-- Definitional expansion of `stochasticStageCost`. -/
theorem stochasticStageCost_def {n m : ℕ} {Ω : Type*} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (xr : Fin n → ℝ) (x : Ω → Fin n → ℝ) (u : Ω → Fin m → ℝ) :
    stochasticStageCost Q R xr x u =
      fun ω ↦ (x ω - xr) ⬝ᵥ Q *ᵥ (x ω - xr) + u ω ⬝ᵥ R *ᵥ u ω := rfl

/-- Pointwise evaluation of `stochasticStageCost`. -/
@[simp, grind =]
lemma stochasticStageCost_apply {n m : ℕ} {Ω : Type*} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (xr : Fin n → ℝ) (x : Ω → Fin n → ℝ) (u : Ω → Fin m → ℝ)
    (ω : Ω) :
    stochasticStageCost Q R xr x u ω =
      (x ω - xr) ⬝ᵥ Q *ᵥ (x ω - xr) + u ω ⬝ᵥ R *ᵥ u ω := rfl

/-- Finite-horizon sample-path quadratic cost $\sum_{k=0}^{N-1} ((x_k(\omega) - x_k^r)^\top Q_k
(x_k(\omega) - x_k^r) + u_k(\omega)^\top R_k u_k(\omega))$. -/
def stochasticTotalCost {n m d : ℕ} {Ω : Type*} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr : ℕ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, stochasticStageCost (Q k) (R k) (xr k)
    (stochasticStateTraj A B D μ₀ K v x₀ w k)
    (stochasticFeedbackInput A B D μ₀ K v x₀ w k) ω

/-- Definitional expansion of `stochasticTotalCost`. -/
theorem stochasticTotalCost_def {n m d : ℕ} {Ω : Type*} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr : ℕ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) :
    stochasticTotalCost N Q R xr A B D μ₀ K v x₀ w =
      fun ω ↦ ∑ k ∈ Finset.range N, stochasticStageCost (Q k) (R k) (xr k)
        (stochasticStateTraj A B D μ₀ K v x₀ w k)
        (stochasticFeedbackInput A B D μ₀ K v x₀ w k) ω := rfl

/-- Pointwise evaluation of `stochasticTotalCost`. -/
@[simp, grind =]
lemma stochasticTotalCost_apply {n m d : ℕ} {Ω : Type*} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr : ℕ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (ω : Ω) :
    stochasticTotalCost N Q R xr A B D μ₀ K v x₀ w ω =
      ∑ k ∈ Finset.range N, stochasticStageCost (Q k) (R k) (xr k)
        (stochasticStateTraj A B D μ₀ K v x₀ w k)
        (stochasticFeedbackInput A B D μ₀ K v x₀ w k) ω := rfl

/-- Zero-horizon stochastic total cost vanishes identically. -/
lemma stochasticTotalCost_zero {n m d : ℕ} {Ω : Type*} (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr : ℕ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (ω : Ω) :
    stochasticTotalCost 0 Q R xr A B D μ₀ K v x₀ w ω = 0 := by
  simp [stochasticTotalCost]

/-- Horizon-step recurrence for `stochasticTotalCost`. -/
lemma stochasticTotalCost_succ {n m d : ℕ} {Ω : Type*} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr : ℕ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (ω : Ω) :
    stochasticTotalCost (N + 1) Q R xr A B D μ₀ K v x₀ w ω =
      stochasticTotalCost N Q R xr A B D μ₀ K v x₀ w ω +
        stochasticStageCost (Q N) (R N) (xr N) (stochasticStateTraj A B D μ₀ K v x₀ w N)
          (stochasticFeedbackInput A B D μ₀ K v x₀ w N) ω :=
  Finset.sum_range_succ _ N

/-- Dependent Euclidean codomain for the stochastic initial-state and noise shock family on
`Option ℕ` (`none` indexes $x_0 \in \mathbb{R}^n$ and `some k` indexes $w_k \in \mathbb{R}^d$). -/
abbrev LtiShockSpace (n d : ℕ) : Option ℕ → Type
  | none => EuclideanSpace ℝ (Fin n)
  | some _ => EuclideanSpace ℝ (Fin d)

/-- Borel measurable space family on `LtiShockSpace n d`. -/
scoped instance instMeasurableSpaceLtiShockSpace (n d : ℕ) :
    ∀ idx : Option ℕ, MeasurableSpace (LtiShockSpace n d idx)
  | none => inferInstance
  | some _ => inferInstance

/-- Combined initial-state and channel-disturbance shock family indexed by `Option ℕ`. -/
def ltiShockFamily {n d : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin d → ℝ) :
    (idx : Option ℕ) → Ω → LtiShockSpace n d idx
  | none => fun ω ↦ WithLp.toLp 2 (x₀ ω)
  | some k => fun ω ↦ WithLp.toLp 2 (w k ω)

/-- Definitional expansion of `ltiShockFamily`. -/
theorem ltiShockFamily_def {n d : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) :
    ltiShockFamily x₀ w = fun idx ↦ match idx with
      | none => fun ω ↦ WithLp.toLp 2 (x₀ ω)
      | some k => fun ω ↦ WithLp.toLp 2 (w k ω) := rfl

/-- Initial-state component `none` of `ltiShockFamily`. -/
@[simp, grind =]
lemma ltiShockFamily_none {n d : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin d → ℝ) :
    ltiShockFamily x₀ w none = fun ω ↦ WithLp.toLp 2 (x₀ ω) := rfl

/-- Disturbance component `some k` of `ltiShockFamily`. -/
@[simp, grind =]
lemma ltiShockFamily_some {n d : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin d → ℝ)
    (k : ℕ) :
    ltiShockFamily x₀ w (some k) = fun ω ↦ WithLp.toLp 2 (w k ω) := rfl

/-- Gaussian shock realization predicate: $P_0 \succeq 0$, $x_0 \sim \mathcal{N}(\mu_i, P_0)$,
$w_k \sim \mathcal{N}(0, I_d)$ for all $k$, and `(x₀, w₀, w₁, ...)` is mutually independent under
`P`. -/
def IsGaussianNoiseRealization {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin d → ℝ) : Prop :=
  P₀.PosSemidef ∧
    HasLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω)) (multivariateGaussian (WithLp.toLp 2 μi) P₀) P ∧
    (∀ k, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω))
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P) ∧
    iIndepFun (ltiShockFamily x₀ w) P

/-- Definitional expansion of `IsGaussianNoiseRealization`. -/
theorem isGaussianNoiseRealization_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin d → ℝ) :
    IsGaussianNoiseRealization μi P₀ P x₀ w ↔
      P₀.PosSemidef ∧
        HasLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω)) (multivariateGaussian (WithLp.toLp 2 μi) P₀) P ∧
        (∀ k, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω))
          (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P) ∧
        iIndepFun (ltiShockFamily x₀ w) P := Iff.rfl

/-- Definitional equivalence for `IsGaussianNoiseRealization`. -/
@[simp, grind =]
lemma isGaussianNoiseRealization_iff {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μi : Fin n → ℝ} {P₀ : Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ} :
    IsGaussianNoiseRealization μi P₀ P x₀ w ↔
      P₀.PosSemidef ∧
        HasLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω)) (multivariateGaussian (WithLp.toLp 2 μi) P₀) P ∧
        (∀ k, HasLaw (fun ω ↦ WithLp.toLp 2 (w k ω))
          (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P) ∧
        iIndepFun (ltiShockFamily x₀ w) P := Iff.rfl

end TrajectoryAndShockDefs

section MeasurabilityAndPropagation

private lemma measurable_closedLoopStep {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    Measurable fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦
      ltiNextStateNoise A B D p.1 (affineControlLaw K μ v p.1) p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  have hrow :
      (fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦
        ltiNextStateNoise A B D p.1 (affineControlLaw K μ v p.1) p.2 i) =
      fun p ↦ (∑ j : Fin n, A i j * p.1 j) +
        (∑ l : Fin m, B i l * ((∑ j : Fin n, K l j * (p.1 j - μ j)) + v l)) +
        ∑ r : Fin d, D i r * p.2 r := by
    ext p
    simp [ltiNextStateNoise_apply, affineControlLaw_apply, Matrix.mulVec, dotProduct]
  rw [hrow]
  have hfst : ∀ j : Fin n, Measurable fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ p.1 j :=
    fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hsnd : ∀ r : Fin d, Measurable fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ p.2 r :=
    fun r ↦ (measurable_pi_apply r).comp measurable_snd
  refine ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hfst j)).add
    (Finset.measurable_sum _ fun l _ ↦ measurable_const.mul
      ((Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((hfst j).sub measurable_const)).add measurable_const))).add
    (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (hsnd r))

/-- Measurability of `stochasticStateTraj ... k` when $x_0$ and every $w_j$ are measurable. -/
theorem measurable_stochasticStateTraj {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ j, Measurable (w j)) (k : ℕ) :
    Measurable (stochasticStateTraj A B D μ₀ K v x₀ w k) := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    exact (measurable_closedLoopStep A B D (K k) (meanTrajectory A B μ₀ v k) (v k)).comp
      (ih.prodMk (hw k))

/-- Almost-everywhere measurability of `stochasticStateTraj ... k` under $P$. -/
theorem aemeasurable_stochasticStateTraj {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hx₀ : AEMeasurable x₀ P) (hw : ∀ j, AEMeasurable (w j) P) (k : ℕ) :
    AEMeasurable (stochasticStateTraj A B D μ₀ K v x₀ w k) P := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    exact (measurable_closedLoopStep A B D (K k) (meanTrajectory A B μ₀ v k)
      (v k)).comp_aemeasurable (ih.prodMk (hw k))

private def shockIndexSet (k : ℕ) : Finset (Option ℕ) :=
  insert none ((Finset.range k).image some)

private lemma some_not_mem_shockIndexSet (k : ℕ) : some k ∉ shockIndexSet k := by
  simp [shockIndexSet]

private def evalStateFromShocks {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (k : ℕ) :
    ∀ j : ℕ, j ≤ k → ((i : shockIndexSet k) → LtiShockSpace n d i.1) → Fin n → ℝ
  | 0, _, s => (s ⟨none, Finset.mem_insert_self none _⟩).ofLp
  | j + 1, hj, s =>
      let xj := evalStateFromShocks A B D μ₀ K v k j (Nat.le_of_succ_le hj) s
      let uj := affineControlLaw (K j) (meanTrajectory A B μ₀ v j) (v j) xj
      have hmem : some j ∈ shockIndexSet k :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hj))
      ltiNextStateNoise A B D xj uj (s ⟨some j, hmem⟩).ofLp

private lemma measurable_evalStateFromShocks {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (k : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ k), Measurable (evalStateFromShocks A B D μ₀ K v k j hj)
  | 0, _ => by
      have h0 : Measurable fun s : ((i : shockIndexSet k) → LtiShockSpace n d i.1) ↦
          s ⟨none, Finset.mem_insert_self none _⟩ :=
        measurable_pi_apply (⟨none, Finset.mem_insert_self none _⟩ : shockIndexSet k)
      exact (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp h0
  | j + 1, hj => by
      have ih := measurable_evalStateFromShocks A B D μ₀ K v k j (Nat.le_of_succ_le hj)
      have hmem : some j ∈ shockIndexSet k :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_range.mpr hj))
      have hw0 : Measurable fun s : ((i : shockIndexSet k) → LtiShockSpace n d i.1) ↦
          s ⟨some j, hmem⟩ :=
        measurable_pi_apply (⟨some j, hmem⟩ : shockIndexSet k)
      have hw : Measurable fun s : ((i : shockIndexSet k) → LtiShockSpace n d i.1) ↦
          (s ⟨some j, hmem⟩).ofLp :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp hw0
      exact (measurable_closedLoopStep A B D (K j) (meanTrajectory A B μ₀ v j) (v j)).comp
        (ih.prodMk hw)

private lemma evalStateFromShocks_eq {n m d : ℕ} {Ω : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin d → ℝ) (k : ℕ) (ω : Ω) :
    ∀ (j : ℕ) (hj : j ≤ k),
      evalStateFromShocks A B D μ₀ K v k j hj
        (fun i : shockIndexSet k ↦ ltiShockFamily x₀ w i.1 ω) =
      stochasticStateTraj A B D μ₀ K v x₀ w j ω
  | 0, _ => rfl
  | j + 1, hj => by
      have ih := evalStateFromShocks_eq A B D μ₀ K v x₀ w k ω j (Nat.le_of_succ_le hj)
      simp only [evalStateFromShocks, stochasticStateTraj_succ, ih, ltiShockFamily_some]

/-- Because $x_k$ depends measurably on $\{x_0, w_0, \dots, w_{k-1}\}$, $x_k$ is independent of
the future channel disturbance $w_k$ under `IsGaussianNoiseRealization`. -/
theorem indepFun_stochasticStateTraj_noise {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) :
    (fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω)) ⟂ᵢ[P]
      (fun ω ↦ WithLp.toLp 2 (w k ω)) := by
  have hDisj : Disjoint (shockIndexSet k) ({some k} : Finset (Option ℕ)) :=
    Finset.disjoint_singleton_right.mpr (some_not_mem_shockIndexSet k)
  have hAEMeas : ∀ idx : Option ℕ, AEMeasurable (ltiShockFamily x₀ w idx) P := by
    rintro (⟨⟩ | j)
    · exact hG.2.1.aemeasurable
    · exact (hG.2.2.1 j).aemeasurable
  have hindFin := hG.2.2.2.indepFun_finset₀ (shockIndexSet k) {some k} hDisj hAEMeas
  have hLeftMeas : Measurable
      (WithLp.toLp 2 ∘ evalStateFromShocks A B D μi K v k k le_rfl) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_evalStateFromShocks A B D μi K v k k le_rfl)
  have hRightMeas : Measurable
      (fun f : ((i : ({some k} : Finset (Option ℕ))) → LtiShockSpace n d i.1) ↦
        f ⟨some k, Finset.mem_singleton_self (some k)⟩) :=
    measurable_pi_apply
      (⟨some k, Finset.mem_singleton_self (some k)⟩ : ({some k} : Finset (Option ℕ)))
  have hLeftEq :
      (WithLp.toLp 2 ∘ evalStateFromShocks A B D μi K v k k le_rfl) ∘
        (fun ω (i : shockIndexSet k) ↦ ltiShockFamily x₀ w i.1 ω) =
      fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω) := by
    funext ω
    exact congrArg (WithLp.toLp 2) (evalStateFromShocks_eq A B D μi K v x₀ w k ω k le_rfl)
  have hRightEq :
      (fun f : ((i : ({some k} : Finset (Option ℕ))) → LtiShockSpace n d i.1) ↦
          f ⟨some k, Finset.mem_singleton_self (some k)⟩) ∘
        (fun ω (i : ({some k} : Finset (Option ℕ))) ↦ ltiShockFamily x₀ w i.1 ω) =
      fun ω ↦ WithLp.toLp 2 (w k ω) := rfl
  rw [← hLeftEq, ← hRightEq]
  exact hindFin.comp hLeftMeas hRightMeas

/-- Covariance trajectory propagation preserves positive semidefiniteness whenever $P_0 \succeq 0$
and $P_\xi \succeq 0$. -/
theorem posSemidef_covTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Pξ P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hPξ : Pξ.PosSemidef) (hP₀ : P₀.PosSemidef) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (covTrajectory A B Pξ P₀ K k).PosSemidef := by
  induction k with
  | zero => exact hP₀
  | succ k ih =>
    rw [covTrajectory_succ, covStep_def]
    have hconj : ((A + B * K k) * covTrajectory A B Pξ P₀ K k * (A + B * K k)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ih.mul_mul_conjTranspose_same (A + B * K k)
    exact hconj.add hPξ

private lemma toLp_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (z : Fin q → ℝ) :
    WithLp.toLp 2 (M *ᵥ z) = M.toEuclideanLin (WithLp.toLp 2 z) := by
  ext i
  simp [Matrix.toLpLin_apply]

/-- Closed-loop Gaussian law propagation: under `IsGaussianNoiseRealization μi P₀ P x₀ w`, the
stochastic state $x_k$ has multivariate Gaussian law $\mathcal{N}(\mu_k, \Sigma_k)$ at every step
$k \in \mathbb{N}$. -/
theorem hasLaw_stochasticStateTraj {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω))
      (multivariateGaussian (WithLp.toLp 2 (meanTrajectory A B μi v k))
        (covTrajectory A B (noiseCovariance D) P₀ K k)) P := by
  have : IsProbabilityMeasure P := hG.2.2.2.isProbabilityMeasure
  induction k with
  | zero =>
    simpa only [stochasticStateTraj_zero, meanTrajectory_zero, covTrajectory_zero] using hG.2.1
  | succ k ih =>
    set μk := meanTrajectory A B μi v k
    set Pk := covTrajectory A B (noiseCovariance D) P₀ K k
    have hPk : Pk.PosSemidef :=
      posSemidef_covTrajectory A B (posSemidef_noiseCovariance D) hG.1 K k
    let Ak : Matrix (Fin n) (Fin n) ℝ := A + B * K k
    let ck : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B *ᵥ (v k - K k *ᵥ μk))
    let f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ Ak.toEuclideanLin x + ck
    let f₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
      fun wv ↦ D.toEuclideanLin wv + 0
    have hf₁_meas : Measurable f₁ := by
      change Measurable fun x ↦ Ak.toEuclideanLin.toContinuousLinearMap x + ck
      fun_prop
    have hf₂_meas : Measurable f₂ := by
      change Measurable fun wv ↦ D.toEuclideanLin.toContinuousLinearMap wv + 0
      fun_prop
    have hLaw1 :
        HasLaw (f₁ ∘ fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω))
          (multivariateGaussian (Ak.toEuclideanLin (WithLp.toLp 2 μk) + ck)
            (Ak * Pk * Akᵀ)) P := by
      refine ⟨hf₁_meas.comp_aemeasurable ih.aemeasurable, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable hf₁_meas.aemeasurable ih.aemeasurable, ih.map_eq]
      exact TauCeti.Probability.map_affine_multivariateGaussian (WithLp.toLp 2 μk) hPk Ak ck
    have hLaw2 :
        HasLaw (f₂ ∘ fun ω ↦ WithLp.toLp 2 (w k ω))
          (multivariateGaussian (D.toEuclideanLin 0 + 0)
            (D * (1 : Matrix (Fin d) (Fin d) ℝ) * Dᵀ)) P := by
      have hw := hG.2.2.1 k
      refine ⟨hf₂_meas.comp_aemeasurable hw.aemeasurable, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable hf₂_meas.aemeasurable hw.aemeasurable, hw.map_eq]
      exact TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (Matrix.PosDef.one (n := Fin d) (R := ℝ)).posSemidef D 0
    have hind :
        (f₁ ∘ fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω)) ⟂ᵢ[P]
          (f₂ ∘ fun ω ↦ WithLp.toLp 2 (w k ω)) :=
      (indepFun_stochasticStateTraj_noise A B D μi P₀ K v hG k).comp hf₁_meas hf₂_meas
    have hProd :
        HasLaw (fun ω ↦
          ((f₁ ∘ fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω)) ω,
            (f₂ ∘ fun ω ↦ WithLp.toLp 2 (w k ω)) ω))
          ((multivariateGaussian (Ak.toEuclideanLin (WithLp.toLp 2 μk) + ck)
              (Ak * Pk * Akᵀ)).prod
            (multivariateGaussian (D.toEuclideanLin 0 + 0)
              (D * (1 : Matrix (Fin d) (Fin d) ℝ) * Dᵀ))) P :=
      (indepFun_iff_hasLaw_prodMk_prod hLaw1 hLaw2).mp hind
    have hAddMeas : Measurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) :=
      measurable_fst.add measurable_snd
    have hSumLaw :
        HasLaw (fun ω ↦
          (f₁ ∘ fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω)) ω +
            (f₂ ∘ fun ω ↦ WithLp.toLp 2 (w k ω)) ω)
          ((multivariateGaussian (Ak.toEuclideanLin (WithLp.toLp 2 μk) + ck)
              (Ak * Pk * Akᵀ)) ∗
            (multivariateGaussian (D.toEuclideanLin 0 + 0)
              (D * (1 : Matrix (Fin d) (Fin d) ℝ) * Dᵀ))) P :=
      ⟨hAddMeas.comp_aemeasurable hProd.aemeasurable, by
        have hcomp :
            Measure.map (fun ω ↦
                (f₁ ∘ fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω)) ω +
                  (f₂ ∘ fun ω ↦ WithLp.toLp 2 (w k ω)) ω) P =
              Measure.map (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                p.1 + p.2)
                (Measure.map (fun ω ↦
                  ((f₁ ∘ fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω)) ω,
                    (f₂ ∘ fun ω ↦ WithLp.toLp 2 (w k ω)) ω)) P) :=
          (AEMeasurable.map_map_of_aemeasurable hAddMeas.aemeasurable hProd.aemeasurable).symm
        rw [hcomp, hProd.map_eq]
        rfl⟩
    have hAkP : (Ak * Pk * Akᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hPk.mul_mul_conjTranspose_same Ak
    have hD1D : (D * (1 : Matrix (Fin d) (Fin d) ℝ) * Dᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.PosDef.one (n := Fin d) (R := ℝ)).posSemidef.mul_mul_conjTranspose_same D
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hAkP hD1D]
      at hSumLaw
    have hMeanEq :
        Ak.toEuclideanLin (WithLp.toLp 2 μk) + ck + (D.toEuclideanLin 0 + 0) =
          WithLp.toLp 2 (meanTrajectory A B μi v (k + 1)) := by
      rw [map_zero, add_zero, add_zero, ← toLp_mulVec]
      change WithLp.toLp 2 (Ak *ᵥ μk + B *ᵥ (v k - K k *ᵥ μk)) =
        WithLp.toLp 2 (meanTrajectory A B μi v (k + 1))
      refine congrArg (WithLp.toLp 2) ?_
      rw [meanTrajectory_succ, meanStep_def]
      simp only [Ak, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      abel
    have hCovEq :
        Ak * Pk * Akᵀ + D * (1 : Matrix (Fin d) (Fin d) ℝ) * Dᵀ =
          covTrajectory A B (noiseCovariance D) P₀ K (k + 1) := by
      rw [covTrajectory_succ, covStep_def, Matrix.mul_one, noiseCovariance_def]
      rfl
    have hFunEq :
        (fun ω ↦
          (f₁ ∘ fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w k ω)) ω +
            (f₂ ∘ fun ω ↦ WithLp.toLp 2 (w k ω)) ω) =
        fun ω ↦ WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w (k + 1) ω) := by
      funext ω
      simp only [Function.comp_apply, f₁, f₂, ck, add_zero, ← toLp_mulVec]
      change WithLp.toLp 2 ((Ak *ᵥ stochasticStateTraj A B D μi K v x₀ w k ω +
          B *ᵥ (v k - K k *ᵥ μk)) + D *ᵥ w k ω) =
        WithLp.toLp 2 (stochasticStateTraj A B D μi K v x₀ w (k + 1) ω)
      refine congrArg (WithLp.toLp 2) ?_
      rw [stochasticStateTraj_succ, ltiNextStateNoise_def, affineControlLaw_def]
      simp only [Ak, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec]
      abel
    rw [hMeanEq, hCovEq, hFunEq] at hSumLaw
    exact hSumLaw

end MeasurabilityAndPropagation

section MomentsAndCostSeparation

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
  refine ⟨fun i ↦ (hXi i).memLp IsGaussian.memLp_two_id,
    funext fun i ↦ by rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j
  rw [vecCov_apply]
  have hcov := hLaw.covariance_fun_comp
    (f := fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
    (g := fun z : EuclideanSpace ℝ (Fin n) ↦ z j) (by fun_prop) (by fun_prop)
  simpa only [covariance_eval_multivariateGaussian hS] using hcov

/-- Every coordinate of `stochasticStateTraj` is square-integrable under `P`. -/
theorem memLp_stochasticStateTraj {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ stochasticStateTraj A B D μi K v x₀ w k ω i) 2 P :=
  (moments_of_hasLaw_multivariateGaussian
    (posSemidef_covTrajectory A B (posSemidef_noiseCovariance D) hG.1 K k)
    (hasLaw_stochasticStateTraj A B D μi P₀ K v hG k)).1 i

/-- The coordinatewise mean vector of `stochasticStateTraj` at step `k` equals
`meanTrajectory A B μi v k`. -/
theorem vecMean_stochasticStateTraj {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) :
    vecMean P (stochasticStateTraj A B D μi K v x₀ w k) = meanTrajectory A B μi v k :=
  (moments_of_hasLaw_multivariateGaussian
    (posSemidef_covTrajectory A B (posSemidef_noiseCovariance D) hG.1 K k)
    (hasLaw_stochasticStateTraj A B D μi P₀ K v hG k)).2.1

/-- The coordinatewise covariance matrix of `stochasticStateTraj` at step `k` equals
`covTrajectory A B (noiseCovariance D) P₀ K k`. -/
theorem vecCov_stochasticStateTraj {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) :
    vecCov P (stochasticStateTraj A B D μi K v x₀ w k) =
      covTrajectory A B (noiseCovariance D) P₀ K k :=
  (moments_of_hasLaw_multivariateGaussian
    (posSemidef_covTrajectory A B (posSemidef_noiseCovariance D) hG.1 K k)
    (hasLaw_stochasticStateTraj A B D μi P₀ K v hG k)).2.2

/-- Every coordinate of `stochasticFeedbackInput` is square-integrable under `P`. -/
theorem memLp_stochasticFeedbackInput {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) (j : Fin m) :
    MemLp (fun ω ↦ stochasticFeedbackInput A B D μi K v x₀ w k ω j) 2 P := by
  have : IsProbabilityMeasure P := hG.2.2.2.isProbabilityMeasure
  have hdev : ∀ i, MemLp
      (fun ω ↦ (stochasticStateTraj A B D μi K v x₀ w k ω - meanTrajectory A B μi v k) i) 2 P :=
    fun i ↦ (memLp_stochasticStateTraj A B D μi P₀ K v hG k i).sub (memLp_const _)
  have hlin := memLp_mulVec (K k) hdev j
  change MemLp ((fun ω ↦ (K k *ᵥ (stochasticStateTraj A B D μi K v x₀ w k ω -
      meanTrajectory A B μi v k)) j) + fun _ ↦ v k j) 2 P
  exact hlin.add (memLp_const _)

/-- The mean of the affine feedback input `stochasticFeedbackInput` at step `k` equals `v k`. -/
theorem vecMean_stochasticFeedbackInput {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) :
    vecMean P (stochasticFeedbackInput A B D μi K v x₀ w k) = v k := by
  have : IsProbabilityMeasure P := hG.2.2.2.isProbabilityMeasure
  have hxk : ∀ i, Integrable (fun ω ↦ stochasticStateTraj A B D μi K v x₀ w k ω i) P :=
    fun i ↦ (memLp_stochasticStateTraj A B D μi P₀ K v hG k i).integrable one_le_two
  have hdev : ∀ i, Integrable
      (fun ω ↦ (stochasticStateTraj A B D μi K v x₀ w k ω - meanTrajectory A B μi v k) i) P :=
    fun i ↦ (hxk i).sub (integrable_const _)
  have hlin : ∀ j, Integrable
      (fun ω ↦ (K k *ᵥ (stochasticStateTraj A B D μi K v x₀ w k ω -
        meanTrajectory A B μi v k)) j) P :=
    fun j ↦ (memLp_mulVec (K k) (fun i ↦
      (memLp_stochasticStateTraj A B D μi P₀ K v hG k i).sub (memLp_const _)) j).integrable
      one_le_two
  simp only [stochasticFeedbackInput_def, affineControlLaw_def]
  rw [vecMean_add (Y := fun _ ↦ v k) hlin (fun _ ↦ integrable_const _), vecMean_const,
    vecMean_mulVec (K k) hdev,
    vecMean_sub (Y := fun _ ↦ meanTrajectory A B μi v k) hxk (fun _ ↦ integrable_const _),
    vecMean_const, vecMean_stochasticStateTraj A B D μi P₀ K v hG k, sub_self,
    Matrix.mulVec_zero, zero_add]

/-- The covariance matrix of `stochasticFeedbackInput` at step `k` equals
$K_k \Sigma_k K_k^\top$. -/
theorem vecCov_stochasticFeedbackInput {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) :
    vecCov P (stochasticFeedbackInput A B D μi K v x₀ w k) =
      K k * covTrajectory A B (noiseCovariance D) P₀ K k * (K k)ᵀ := by
  have : IsProbabilityMeasure P := hG.2.2.2.isProbabilityMeasure
  have hxk : ∀ i, Integrable (fun ω ↦ stochasticStateTraj A B D μi K v x₀ w k ω i) P :=
    fun i ↦ (memLp_stochasticStateTraj A B D μi P₀ K v hG k i).integrable one_le_two
  have hdevLp : ∀ i, MemLp
      (fun ω ↦ (stochasticStateTraj A B D μi K v x₀ w k ω - meanTrajectory A B μi v k) i) 2 P :=
    fun i ↦ (memLp_stochasticStateTraj A B D μi P₀ K v hG k i).sub (memLp_const _)
  have hlinInt : ∀ j, Integrable
      (fun ω ↦ (K k *ᵥ (stochasticStateTraj A B D μi K v x₀ w k ω -
        meanTrajectory A B μi v k)) j) P :=
    fun j ↦ (memLp_mulVec (K k) hdevLp j).integrable one_le_two
  simp only [stochasticFeedbackInput_def, affineControlLaw_def]
  rw [vecCov_add_const hlinInt, vecCov_mulVec (K k) hdevLp, vecCov_sub_const hxk,
    vecCov_stochasticStateTraj A B D μi P₀ K v hG k]

private lemma integrable_dotProduct_mulVec {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (M : Matrix (Fin p) (Fin p) ℝ) {Z : Ω → Fin p → ℝ}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) :
    Integrable (fun ω ↦ Z ω ⬝ᵥ M *ᵥ Z ω) P := by
  have hpt : (fun ω ↦ Z ω ⬝ᵥ M *ᵥ Z ω) =
      fun ω ↦ ∑ i : Fin p, ∑ j : Fin p, M i j * (Z ω j * Z ω i) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hZ j).integrable_mul (hZ i)).const_mul _

/-- Single-stage expectation separation: the Bochner integral of `stochasticStageCost` at step
`k` equals `meanStageCost + covStageCost`. -/
theorem integral_stochasticStageCost {n m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (xr : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ)
    (μi : Fin n → ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (v : ℕ → Fin m → ℝ) {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) (k : ℕ) :
    ∫ ω, stochasticStageCost Q R xr (stochasticStateTraj A B D μi K v x₀ w k)
        (stochasticFeedbackInput A B D μi K v x₀ w k) ω ∂P =
      meanStageCost Q R xr (meanTrajectory A B μi v k) (v k) +
        covStageCost Q R (covTrajectory A B (noiseCovariance D) P₀ K k) (K k) := by
  have : IsProbabilityMeasure P := hG.2.2.2.isProbabilityMeasure
  let xk := stochasticStateTraj A B D μi K v x₀ w k
  let uk := stochasticFeedbackInput A B D μi K v x₀ w k
  have hxk : ∀ i, MemLp (fun ω ↦ xk ω i) 2 P :=
    memLp_stochasticStateTraj A B D μi P₀ K v hG k
  have hdev : ∀ i, MemLp (fun ω ↦ (xk ω - xr) i) 2 P :=
    fun i ↦ (hxk i).sub (memLp_const _)
  have huk : ∀ j, MemLp (fun ω ↦ uk ω j) 2 P :=
    memLp_stochasticFeedbackInput A B D μi P₀ K v hG k
  have hIntX : Integrable (fun ω ↦ (xk ω - xr) ⬝ᵥ Q *ᵥ (xk ω - xr)) P :=
    integrable_dotProduct_mulVec Q hdev
  have hIntU : Integrable (fun ω ↦ uk ω ⬝ᵥ R *ᵥ uk ω) P :=
    integrable_dotProduct_mulVec R huk
  have hMeanDev : vecMean P (fun ω ↦ xk ω - xr) = meanTrajectory A B μi v k - xr := by
    rw [vecMean_sub (Y := fun _ ↦ xr) (fun i ↦ (hxk i).integrable one_le_two)
        (fun _ ↦ integrable_const _),
      vecMean_const, vecMean_stochasticStateTraj A B D μi P₀ K v hG k]
  have hCovDev : vecCov P (fun ω ↦ xk ω - xr) =
      covTrajectory A B (noiseCovariance D) P₀ K k := by
    rw [vecCov_sub_const (fun i ↦ (hxk i).integrable one_le_two),
      vecCov_stochasticStateTraj A B D μi P₀ K v hG k]
  simp only [stochasticStageCost_def]
  rw [integral_add hIntX hIntU, integral_dotProduct_mulVec_eq_trace_add Q hdev,
    integral_dotProduct_mulVec_eq_trace_add R huk, hMeanDev, hCovDev,
    vecMean_stochasticFeedbackInput A B D μi P₀ K v hG k,
    vecCov_stochasticFeedbackInput A B D μi P₀ K v hG k, meanStageCost_def, covStageCost_def]
  simp only [Matrix.mul_assoc]
  ring

/-- Expectation separation of the finite-horizon quadratic objective: under
`IsGaussianNoiseRealization μi P₀ P x₀ w`, the expected total quadratic cost equals
`totalSeparatedCost = J_μ + J_Σ`. -/
theorem integral_stochasticTotalCost_eq_totalSeparatedCost {n m d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr : ℕ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (μi : Fin n → ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin m → ℝ)
    {P : Measure Ω} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin d → ℝ}
    (hG : IsGaussianNoiseRealization μi P₀ P x₀ w) :
    ∫ ω, stochasticTotalCost N Q R xr A B D μi K v x₀ w ω ∂P =
      totalSeparatedCost N Q R xr (meanTrajectory A B μi v) v
        (covTrajectory A B (noiseCovariance D) P₀ K) K := by
  have : IsProbabilityMeasure P := hG.2.2.2.isProbabilityMeasure
  have hStageInt : ∀ k ∈ Finset.range N, Integrable (fun ω ↦
      stochasticStageCost (Q k) (R k) (xr k) (stochasticStateTraj A B D μi K v x₀ w k)
        (stochasticFeedbackInput A B D μi K v x₀ w k) ω) P := by
    intro k _
    have hdev : ∀ i, MemLp
        (fun ω ↦ (stochasticStateTraj A B D μi K v x₀ w k ω - xr k) i) 2 P :=
      fun i ↦ (memLp_stochasticStateTraj A B D μi P₀ K v hG k i).sub (memLp_const _)
    have huk : ∀ j, MemLp (fun ω ↦ stochasticFeedbackInput A B D μi K v x₀ w k ω j) 2 P :=
      memLp_stochasticFeedbackInput A B D μi P₀ K v hG k
    exact (integrable_dotProduct_mulVec (Q k) hdev).add (integrable_dotProduct_mulVec (R k) huk)
  simp only [stochasticTotalCost_def]
  rw [integral_finsetSum (Finset.range N) hStageInt]
  have hEq :
      (∑ k ∈ Finset.range N, ∫ ω, stochasticStageCost (Q k) (R k) (xr k)
          (stochasticStateTraj A B D μi K v x₀ w k)
          (stochasticFeedbackInput A B D μi K v x₀ w k) ω ∂P) =
        ∑ k ∈ Finset.range N,
          (meanStageCost (Q k) (R k) (xr k) (meanTrajectory A B μi v k) (v k) +
            covStageCost (Q k) (R k) (covTrajectory A B (noiseCovariance D) P₀ K k) (K k)) :=
    Finset.sum_congr rfl fun k _ ↦
      integral_stochasticStageCost (Q k) (R k) (xr k) A B D μi P₀ K v hG k
  rw [hEq, sum_meanStageCost_add_covStageCost_eq_totalSeparatedCost]

/-- Horizon-$N$ controllability of $(A, B)$ guarantees feasibility of the mean steering subproblem
for every pair of boundary means $(\mu_i, \mu_f)$. -/
theorem IsHorizonControllable.exists_isDDMSAdmissible {n m : ℕ} {N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hCtrl : IsHorizonControllable N A B) (μi μf : Fin n → ℝ) :
    ∃ (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ), IsDDMSAdmissible N A B μi μf μ v := by
  obtain ⟨v, hv⟩ := (isHorizonControllable_iff.mp hCtrl) μi μf
  refine ⟨meanTrajectory A B μi v, v, ?_, meanTrajectory_zero A B μi v, ?_⟩
  · intro k _
    exact meanTrajectory_succ A B μi v k
  · rw [meanTrajectory_def, hv]

private def sampleCoupledCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma posDef_sampleCoupledCov : sampleCoupledCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [sampleCoupledCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ sampleCoupledCov *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, sampleCoupledCov,
      Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Non-vacuity witness on `Fin 2`: there exists a nontrivial probability space carrying a
coupled Gaussian noise realization with non-diagonal initial covariance $P_0$, non-identity
$(A, B, D)$, and nontrivial separated quadratic cost integral. -/
theorem exists_gaussianNoiseRealization_fin_two :
    ∃ (A B D P₀ : Matrix (Fin 2) (Fin 2) ℝ) (μi : Fin 2 → ℝ)
      (K : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℕ → Fin 2 → ℝ)
      (Q R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (xr : ℕ → Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ),
      P₀ 0 1 ≠ 0 ∧ A ≠ 1 ∧ B ≠ 1 ∧ D ≠ 1 ∧
      IsGaussianNoiseRealization μi P₀ P x₀ w ∧
      ∫ ω, stochasticTotalCost 2 Q R xr A B D μi K v x₀ w ω ∂P =
        totalSeparatedCost 2 Q R xr (meanTrajectory A B μi v) v
          (covTrajectory A B (noiseCovariance D) P₀ K) K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  let μi : Fin 2 → ℝ := ![1, -1]
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let v : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 2]
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let xr : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  let μFam : Option ℕ → Measure (EuclideanSpace ℝ (Fin 2))
    | none => multivariateGaussian (WithLp.toLp 2 μi) sampleCoupledCov
    | some _ => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟩ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Option ℕ ↦ EuclideanSpace ℝ (Fin 2)) μFam
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (X none ω).ofLp
  let w : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (X (some k) ω).ofLp
  have hG : IsGaussianNoiseRealization μi sampleCoupledCov P x₀ w := by
    refine ⟨posDef_sampleCoupledCov.posSemidef,
      by simpa [x₀, μFam] using hX_law none,
      fun k ↦ by simpa [w, μFam] using hX_law (some k), ?_⟩
    let g : (idx : Option ℕ) → EuclideanSpace ℝ (Fin 2) → LtiShockSpace 2 2 idx
      | none => id
      | some _ => id
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (⟨⟩ | _) <;> exact measurable_id
    convert hX_ind.comp g hg_meas using 1
    ext idx
    rcases idx with ⟨⟩ | k <;> rfl
  have hNontriv : Nontrivial Ω := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨ω₀⟩ := P.nonempty_of_neZero
    have hw0 : w 0 = fun _ ↦ w 0 ω₀ := funext fun ω ↦ congrArg (w 0) (Subsingleton.elim ω ω₀)
    have hcov :=
      (moments_of_hasLaw_multivariateGaussian
        (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef
        (by simpa only [← WithLp.toLp_zero] using hG.2.2.1 0)).2.2
    have h00 := congrFun (congrFun hcov 0) 0
    rw [hw0, vecCov_const] at h00
    simp at h00
  have hAne : A ≠ 1 := fun h ↦ by have := congrFun (congrFun h 0) 1; simp [A] at this
  have hBne : B ≠ 1 := fun h ↦ by have := congrFun (congrFun h 0) 1; simp [B] at this
  have hDne : D ≠ 1 := fun h ↦ by have := congrFun (congrFun h 0) 1; simp [D] at this
  exact ⟨A, B, D, sampleCoupledCov, μi, K, v, Q, R, xr, Ω, mΩ, hNontriv, P, hP, x₀, w,
    by simp [sampleCoupledCov], hAne, hBne, hDne, hG,
    integral_stochasticTotalCost_eq_totalSeparatedCost 2 Q R xr A B D μi sampleCoupledCov K v hG⟩

end MomentsAndCostSeparation

end StochasticGaussianSeparation

/-! ### Part 3: Behavioral System Identification and Indirect DD-MS -/

section BehavioralSystemID

namespace TrajectoryDataset

variable {n m T : ℕ}

/-- Under `D.IsRealizationOf A B` and `D.HasPEData`, `D.dataMeanMatrix D.Ξ0T` recovers
$[B \ A]$. -/
theorem dataMeanMatrix_Ξ0T_eq_fromCols {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    D.dataMeanMatrix D.Ξ0T = Matrix.fromCols B A := by
  rw [dataMeanMatrix_def, hR.X1T_sub_Ξ0T_eq, Matrix.mul_assoc, hPE.Smat_mul_pinv, Matrix.mul_one]

/-- Under `D.IsRealizationOf A B` and `D.HasPEData`, $F_v(\Xi_{0,T}) = B$. -/
theorem dataMeanFv_Ξ0T_eq {D : TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    D.dataMeanFv D.Ξ0T = B := by
  rw [dataMeanFv_def, D.dataMeanMatrix_Ξ0T_eq_fromCols hR hPE]
  ext i j
  rfl

/-- Under `D.IsRealizationOf A B` and `D.HasPEData`, $F_\mu(\Xi_{0,T}) = A$. -/
theorem dataMeanFμ_Ξ0T_eq {D : TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    D.dataMeanFμ D.Ξ0T = A := by
  rw [dataMeanFμ_def, D.dataMeanMatrix_Ξ0T_eq_fromCols hR hPE]
  ext i j
  rfl

end TrajectoryDataset

/-- Under `D.IsRealizationOf A B` and `D.HasPEData`, $[B \ A] = (X_{1,T} - \Xi_{0,T})
\mathcal{S}^\dagger$. -/
theorem fromCols_eq_of_isRealizationOf_of_hasPEData {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    Matrix.fromCols B A = (D.X1T - D.Ξ0T) * D.Smat.pinv :=
  (D.dataMeanMatrix_Ξ0T_eq_fromCols hR hPE).symm

/-- Data-based representation of the mean state dynamics: under `D.IsRealizationOf A B` and
`D.HasPEData`, $A \mu + B v = (X_{1,T} - \Xi_{0,T}) \mathcal{S}^\dagger
[v^\top \ \mu^\top]^\top$. -/
theorem meanStep_eq_dataMeanMatrix {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    meanStep A B μ v = ((D.X1T - D.Ξ0T) * D.Smat.pinv) *ᵥ Sum.elim v μ := by
  rw [← fromCols_eq_of_isRealizationOf_of_hasPEData hR hPE, meanStep_def, add_comm]
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Partitioned data-based representation of the mean state dynamics: under `D.IsRealizationOf A B`
and `D.HasPEData`, $A \mu + B v = F_v(\Xi_{0,T}) v + F_\mu(\Xi_{0,T}) \mu$. -/
theorem meanStep_eq_dataMeanFv_add_dataMeanFμ {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    meanStep A B μ v = D.dataMeanFv D.Ξ0T *ᵥ v + D.dataMeanFμ D.Ξ0T *ᵥ μ := by
  rw [D.dataMeanFv_Ξ0T_eq hR hPE, D.dataMeanFμ_Ξ0T_eq hR hPE, meanStep_def, add_comm]

/-- Least-squares zero-residual uniqueness characterization in terms of the partitioned data
matrices: under `D.IsRealizationOf A B` and `D.HasPEData`,
$X_{1,T} - \Xi_{0,T} - [B' \ A'] \mathcal{S} = 0$ holds iff
$B' = F_v(\Xi_{0,T})$ and $A' = F_\mu(\Xi_{0,T})$. -/
theorem sysID_least_squares_residual_eq_zero_iff {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A A' : Matrix (Fin n) (Fin n) ℝ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    D.X1T - D.Ξ0T - Matrix.fromCols B' A' * D.Smat = 0 ↔
      B' = D.dataMeanFv D.Ξ0T ∧ A' = D.dataMeanFμ D.Ξ0T := by
  rw [D.dataMeanFv_Ξ0T_eq hR hPE, D.dataMeanFμ_Ξ0T_eq hR hPE, hR.X1T_sub_Ξ0T_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hB, hA⟩ ↦ by rw [hB, hA, sub_self]⟩
  have hmul : Matrix.fromCols B' A' * D.Smat = Matrix.fromCols B A * D.Smat :=
    (sub_eq_zero.mp h).symm
  have hcols : Matrix.fromCols B' A' = Matrix.fromCols B A := by
    calc
      Matrix.fromCols B' A'
        = Matrix.fromCols B' A' * (D.Smat * D.Smat.pinv) := by
            rw [hPE.Smat_mul_pinv, Matrix.mul_one]
      _ = (Matrix.fromCols B' A' * D.Smat) * D.Smat.pinv := by rw [Matrix.mul_assoc]
      _ = (Matrix.fromCols B A * D.Smat) * D.Smat.pinv := by rw [hmul]
      _ = Matrix.fromCols B A * (D.Smat * D.Smat.pinv) := by rw [Matrix.mul_assoc]
      _ = Matrix.fromCols B A := by rw [hPE.Smat_mul_pinv, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · ext i j; exact congrArg (fun M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ ↦ M i (Sum.inl j)) hcols
  · ext i j; exact congrArg (fun M : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ ↦ M i (Sum.inr j)) hcols

/-- Least-squares zero-residual uniqueness in terms of $(A, B)$: under `D.IsRealizationOf A B`
and `D.HasPEData`, $X_{1,T} - \Xi_{0,T} - [B' \ A'] \mathcal{S} = 0$ holds iff $B' = B$ and
$A' = A$. -/
theorem sysID_least_squares_unique {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A A' : Matrix (Fin n) (Fin n) ℝ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    D.X1T - D.Ξ0T - Matrix.fromCols B' A' * D.Smat = 0 ↔ B' = B ∧ A' = A := by
  rw [sysID_least_squares_residual_eq_zero_iff hR hPE, D.dataMeanFv_Ξ0T_eq hR hPE,
    D.dataMeanFμ_Ξ0T_eq hR hPE]

section FrobeniusOptimality

open scoped Matrix.Norms.Frobenius

/-- Frobenius-norm global optimality for system identification: for any realization `D` of
$(A, B)$, the true pair $(B, A)$ minimizes $\|X_{1,T} - \Xi_{0,T} - [B' \ A'] \mathcal{S}\|_F$. -/
theorem sysID_frobenius_norm_le {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (A' : Matrix (Fin n) (Fin n) ℝ)
    (B' : Matrix (Fin n) (Fin m) ℝ) :
    ‖D.X1T - D.Ξ0T - Matrix.fromCols B A * D.Smat‖ ≤
      ‖D.X1T - D.Ξ0T - Matrix.fromCols B' A' * D.Smat‖ := by
  rw [hR.X1T_sub_Ξ0T_eq, sub_self, norm_zero]
  exact norm_nonneg _

/-- Frobenius-norm equality characterization under persistency of excitation: equality in the
least-squares Frobenius objective holds iff $B' = B$ and $A' = A$. -/
theorem sysID_frobenius_norm_eq_iff {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A A' : Matrix (Fin n) (Fin n) ℝ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) :
    ‖D.X1T - D.Ξ0T - Matrix.fromCols B A * D.Smat‖ =
      ‖D.X1T - D.Ξ0T - Matrix.fromCols B' A' * D.Smat‖ ↔ B' = B ∧ A' = A := by
  have hzero : ‖D.X1T - D.Ξ0T - Matrix.fromCols B A * D.Smat‖ = 0 := by
    rw [hR.X1T_sub_Ξ0T_eq, sub_self, norm_zero]
  rw [hzero, eq_comm, norm_eq_zero]
  exact sysID_least_squares_unique hR hPE

/-- Combined Frobenius-norm least-squares optimality and strict uniqueness: under
`D.IsRealizationOf A B` and `D.HasPEData`, $(B, A)$ is the unique global minimizer of
$(B', A') \mapsto \|X_{1,T} - \Xi_{0,T} - [B' \ A'] \mathcal{S}\|_F$. -/
theorem sysID_least_squares_frobenius {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ) :
    ‖D.X1T - D.Ξ0T - Matrix.fromCols B A * D.Smat‖ ≤
        ‖D.X1T - D.Ξ0T - Matrix.fromCols B' A' * D.Smat‖ ∧
      (‖D.X1T - D.Ξ0T - Matrix.fromCols B A * D.Smat‖ =
          ‖D.X1T - D.Ξ0T - Matrix.fromCols B' A' * D.Smat‖ ↔
        B' = B ∧ A' = A) :=
  ⟨sysID_frobenius_norm_le hR A' B', sysID_frobenius_norm_eq_iff hR hPE⟩

end FrobeniusOptimality

/-- Equivalence of the data-driven mean steering constraints with model-based DD-MS admissibility
under `D.IsRealizationOf A B` and `D.HasPEData`. -/
theorem TrajectoryDataset.isDDMSConstraintValid_iff_isDDMSAdmissible {n m T : ℕ}
    {D : TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) (N : ℕ) (μi μf : Fin n → ℝ)
    (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    D.IsDDMSConstraintValid N D.Ξ0T μi μf μ v ↔ IsDDMSAdmissible N A B μi μf μ v := by
  rw [TrajectoryDataset.isDDMSConstraintValid_iff, isDDMSAdmissible_iff]
  refine and_congr_left' (forall₂_congr fun k _ ↦ ?_)
  rw [← meanStep_eq_dataMeanFv_add_dataMeanFμ hR hPE (μ k) (v k), sub_eq_zero, eq_comm]

/-- Equality of feasible `(μ, v)` trajectory sets between the data-driven mean steering problem
and model-based DD-MS under `D.IsRealizationOf A B` and `D.HasPEData`. -/
theorem ddms_feasibleSet_eq {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) (N : ℕ) (μi μf : Fin n → ℝ) :
    {p : (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ) |
        D.IsDDMSConstraintValid N D.Ξ0T μi μf p.1 p.2} =
      {p : (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ) | IsDDMSAdmissible N A B μi μf p.1 p.2} := by
  ext ⟨μ, v⟩
  exact D.isDDMSConstraintValid_iff_isDDMSAdmissible hR hPE N μi μf μ v

/-- Objective identity between the data-driven mean steering cost and model-based `meanCost`. -/
theorem ddms_problem_cost_eq {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    (∑ k ∈ Finset.range N, ((μ k - xr k) ⬝ᵥ Q k *ᵥ (μ k - xr k) + v k ⬝ᵥ R k *ᵥ v k)) =
      meanCost N Q R xr μ v := by
  rw [meanCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [meanStageCost_def]

/-- Full optimization equivalence between the data-driven mean steering problem and model-based
DD-MS under `D.IsRealizationOf A B` and `D.HasPEData`. -/
theorem ddms_problem_equiv {n m T : ℕ} {D : TrajectoryDataset n m T}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hR : D.IsRealizationOf A B) (hPE : D.HasPEData) (N : ℕ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (xr : ℕ → Fin n → ℝ) (μi μf : Fin n → ℝ) (c : ℝ) :
    (∃ (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ),
        D.IsDDMSConstraintValid N D.Ξ0T μi μf μ v ∧
          (∑ k ∈ Finset.range N, ((μ k - xr k) ⬝ᵥ Q k *ᵥ (μ k - xr k) + v k ⬝ᵥ R k *ᵥ v k)) ≤
            c) ↔
      (∃ (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ),
        IsDDMSAdmissible N A B μi μf μ v ∧ meanCost N Q R xr μ v ≤ c) := by
  refine exists₂_congr fun μ v ↦ ?_
  rw [D.isDDMSConstraintValid_iff_isDDMSAdmissible hR hPE N μi μf μ v,
    ddms_problem_cost_eq N Q R xr μ v]

end BehavioralSystemID

end Papers.arxiv_2408_02777
