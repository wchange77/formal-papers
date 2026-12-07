module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Prabhat, Raktim Bhattacharya, "A
   Convex Optimization Framework for Computing Robustness Margins of Kalman Filters",
   arXiv:2403.02996 (v1), https://arxiv.org/abs/2403.02996v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Papers.arxiv_2403_02996.Defs

/-!
# Discrete-Time Kalman Filter Dynamics, Covariance Propagation, and Steady-State Relaxation

Formalization of Section I and the covariance recursion equations of Section II-A of Himanshu
Prabhat and Raktim Bhattacharya, *A Convex Optimization Framework for Computing Robustness Margins
of Kalman Filters* (`arXiv:2403.02996v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Discrete-time linear state and measurement dynamics (`\elab{model}`)**: `discStateStep`
   ($x_{k+1} = A x_k + B w_k$), `discMeasModel` ($y_k = C x_k + n_k$), `discPriorEstimate`
   ($\hat{x}^-_{k+1} = A \hat{x}^+_k$), and `discPosteriorEstimate`
   ($\hat{x}^+_{k+1} = \hat{x}^-_{k+1} + K (y_{k+1} - C \hat{x}^-_{k+1})$).
2. **Stochastic covariance derivations, Joseph update, and DARE bridge**: `discPriorCovStep`
   (`\elab{cov_prop}`), `discJosephUpdate` (`\elab{cov_update}`), first-principles derivations
   `vecCov_priorError_eq_discPriorCovStep` and `vecCov_posteriorError_eq_discJosephUpdate` from
   `ProbabilityTheory.vecCov`, optimal gain comparison with `kalmanMeasUpdateCov`, combined
   posterior covariance operator `discPosteriorCovStep`, steady-state fixed-point equation
   `IsDiscSteadyStateCov` (`\elab{sscov}`), and discrete algebraic Riccati equation bridge
   `priorCov_dare_of_isDiscSteadyStateCov_kalmanFilterGain`.
3. **Relaxed steady-state covariance inequality (`\elab{sscov2}`)**: `discSteadyStateSlack` and
   multi-step Loewner invariance `posSemidef_sub_iterate_discPosteriorCovStep`.

## Source correspondence

- `root.tex`:
  - Section I (`\elab{model}`, lines 36–53): `discStateStep`, `discMeasModel`, `discPriorEstimate`,
    `discPosteriorEstimate`, `priorCov_dare_of_isDiscSteadyStateCov_kalmanFilterGain`.
  - Section II-A (`\elab{cov_prop}`, `\elab{cov_update}`, `\elab{sscov}`, `\elab{sscov2}`,
    lines 100–160): `discPriorCovStep`, `discJosephUpdate`, `discPosteriorCovStep`,
    `vecCov_priorError_eq_discPriorCovStep`, `vecCov_posteriorError_eq_discJosephUpdate`,
    `IsDiscSteadyStateCov`, `discSteadyStateSlack`,
    `posSemidef_discSteadyStateSlack_of_isDiscSteadyStateCov`,
    `posSemidef_sub_iterate_discPosteriorCovStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02996

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder

/-! ### 1. Discrete-time state dynamics, measurement model, and state estimates -/

section DiscreteModel

variable {n m p : Type*} [Fintype n]

/-- One-step discrete-time linear state dynamics $x_{k+1} = A x_k + B w_k$. -/
def discStateStep [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (w : m → ℝ) : n → ℝ := A *ᵥ x + B *ᵥ w

/-- Definitional unfolding of `discStateStep`. -/
theorem discStateStep_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (w : m → ℝ) : discStateStep A B x w = A *ᵥ x + B *ᵥ w := by rfl

/-- Componentwise evaluation of `discStateStep`. -/
@[simp, grind =]
theorem discStateStep_apply [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (w : m → ℝ) (i : n) :
    discStateStep A B x w i = (A *ᵥ x) i + (B *ᵥ w) i := by rfl

/-- Discrete-time linear measurement model $y_k = C x_k + n_k$. -/
def discMeasModel (C : Matrix p n ℝ) (x : n → ℝ) (n_noise : p → ℝ) : p → ℝ := C *ᵥ x + n_noise

/-- Definitional unfolding of `discMeasModel`. -/
theorem discMeasModel_def (C : Matrix p n ℝ) (x : n → ℝ) (n_noise : p → ℝ) :
    discMeasModel C x n_noise = C *ᵥ x + n_noise := by rfl

/-- Componentwise evaluation of `discMeasModel`. -/
@[simp, grind =]
theorem discMeasModel_apply (C : Matrix p n ℝ) (x : n → ℝ) (n_noise : p → ℝ) (i : p) :
    discMeasModel C x n_noise i = (C *ᵥ x) i + n_noise i := by rfl

/-- One-step discrete-time prior state prediction $\hat{x}^-_{k+1} = A \hat{x}^+_k$. -/
def discPriorEstimate (A : Matrix n n ℝ) (xhatPlus : n → ℝ) : n → ℝ := A *ᵥ xhatPlus

/-- Definitional unfolding of `discPriorEstimate`. -/
theorem discPriorEstimate_def (A : Matrix n n ℝ) (xhatPlus : n → ℝ) :
    discPriorEstimate A xhatPlus = A *ᵥ xhatPlus := by rfl

/-- Componentwise evaluation of `discPriorEstimate`. -/
@[simp, grind =]
theorem discPriorEstimate_apply (A : Matrix n n ℝ) (xhatPlus : n → ℝ) (i : n) :
    discPriorEstimate A xhatPlus i = (A *ᵥ xhatPlus) i := by rfl

/-- Linear discrete-time posterior state update
$\hat{x}^+_{k+1} = \hat{x}^-_{k+1} + K (y_{k+1} - C \hat{x}^-_{k+1})$. -/
def discPosteriorEstimate [Fintype p] (C : Matrix p n ℝ) (K : Matrix n p ℝ)
    (xhatMinus : n → ℝ) (y : p → ℝ) : n → ℝ := xhatMinus + K *ᵥ (y - C *ᵥ xhatMinus)

/-- Definitional unfolding of `discPosteriorEstimate`. -/
theorem discPosteriorEstimate_def [Fintype p] (C : Matrix p n ℝ) (K : Matrix n p ℝ)
    (xhatMinus : n → ℝ) (y : p → ℝ) :
    discPosteriorEstimate C K xhatMinus y = xhatMinus + K *ᵥ (y - C *ᵥ xhatMinus) := by rfl

/-- Componentwise evaluation of `discPosteriorEstimate`. -/
@[simp, grind =]
theorem discPosteriorEstimate_apply [Fintype p] (C : Matrix p n ℝ) (K : Matrix n p ℝ)
    (xhatMinus : n → ℝ) (y : p → ℝ) (i : n) :
    discPosteriorEstimate C K xhatMinus y i = xhatMinus i + (K *ᵥ (y - C *ᵥ xhatMinus)) i := by
  rfl

/-- When column $j$ of the Kalman gain $K$ vanishes, changing the $j$-th sensor measurement $y_j$
leaves the discrete-time posterior state update `discPosteriorEstimate` completely unchanged
(Remark 1: sensors with $\zeta_j = 0$ do not contribute to the update law). -/
theorem discPosteriorEstimate_update_eq_of_col_eq_zero [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (K : Matrix n p ℝ) {j : p} (hK : ∀ i : n, K i j = 0)
    (xhatMinus : n → ℝ) (y : p → ℝ) (v : ℝ) :
    discPosteriorEstimate C K xhatMinus (Function.update y j v) =
      discPosteriorEstimate C K xhatMinus y := by
  have hdiff : Function.update y j v - C *ᵥ xhatMinus =
      (y - C *ᵥ xhatMinus) + Pi.single j (v - y j) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [discPosteriorEstimate_def, discPosteriorEstimate_def, hdiff, mulVec_add, mulVec_single,
    show K.col j = 0 from funext hK, smul_zero, add_zero]

end DiscreteModel

/-! ### 2. Discrete-time covariance propagation, Joseph update, and steady-state relaxation -/

section DiscreteCovarianceDynamics

variable {n m p : Type*} [Fintype n]

section PriorStep

variable [Fintype m]

/-- Prior covariance propagation $\Sigma^-_{k+1} = A \Sigma^+_k A^\top + B Q B^\top$. -/
def discPriorCovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (Pplus : Matrix n n ℝ) : Matrix n n ℝ := A * Pplus * Aᵀ + B * Q * Bᵀ

/-- Definitional unfolding of `discPriorCovStep A B Q Pplus`. -/
theorem discPriorCovStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (Pplus : Matrix n n ℝ) : discPriorCovStep A B Q Pplus = A * Pplus * Aᵀ + B * Q * Bᵀ := by rfl

/-- Entrywise evaluation of `discPriorCovStep A B Q Pplus`. -/
@[simp, grind =]
theorem discPriorCovStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix m m ℝ)
    (Pplus : Matrix n n ℝ) (i j : n) :
    discPriorCovStep A B Q Pplus i j = (A * Pplus * Aᵀ + B * Q * Bᵀ) i j := by rfl

/-- `discPriorCovStep` agrees with `ProbabilityTheory.kalmanTimeUpdateCov`. -/
theorem discPriorCovStep_eq_kalmanTimeUpdateCov (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix m m ℝ) (Pplus : Matrix n n ℝ) :
    discPriorCovStep A B Q Pplus = kalmanTimeUpdateCov A B Q Pplus := by
  rw [discPriorCovStep_def, kalmanTimeUpdateCov_def]

/-- Stochastic derivation of the prior covariance propagation law: when the posterior estimation
error $e_k^+ = x_k - \hat{x}_k^+$ and process noise $w_k$ are coordinatewise $L^2(\mu)$ and
uncorrelated, the prior error $e_{k+1}^- = x_{k+1} - \hat{x}_{k+1}^-$ has covariance
$A\,\mathrm{Cov}_\mu(e_k^+)\,A^\top + B\,\mathrm{Cov}_\mu(w_k)\,B^\top$. -/
theorem vecCov_priorError_eq_discPriorCovStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {x xhat : Ω → n → ℝ} {w : Ω → m → ℝ}
    (he : ∀ i, MemLp (fun ω ↦ x ω i - xhat ω i) 2 μ)
    (hw : ∀ j, MemLp (fun ω ↦ w ω j) 2 μ)
    (huncorr : IsVecUncorrelated μ (fun ω ↦ x ω - xhat ω) w) :
    vecCov μ (fun ω ↦ discStateStep A B (x ω) (w ω) - discPriorEstimate A (xhat ω)) =
      discPriorCovStep A B (vecCov μ w) (vecCov μ (fun ω ↦ x ω - xhat ω)) := by
  have herr : (fun ω ↦ discStateStep A B (x ω) (w ω) - discPriorEstimate A (xhat ω)) =
      fun ω ↦ A *ᵥ (x ω - xhat ω) + B *ᵥ w ω := by
    ext ω i
    simp only [discStateStep_def, discPriorEstimate_def, Pi.sub_apply, Pi.add_apply, mulVec_sub]
    ring
  have hAe : ∀ i, MemLp (fun ω ↦ (A *ᵥ (x ω - xhat ω)) i) 2 μ := memLp_mulVec A he
  have hBw : ∀ i, MemLp (fun ω ↦ (B *ᵥ w ω) i) 2 μ := memLp_mulVec B hw
  have hAB : IsVecUncorrelated μ (fun ω ↦ A *ᵥ (x ω - xhat ω)) (fun ω ↦ B *ᵥ w ω) :=
    isVecUncorrelated_mulVec_right hAe hw (isVecUncorrelated_mulVec_left he hw huncorr A) B
  rw [herr, vecCov_add_of_isVecUncorrelated hAe hBw hAB,
    vecCov_mulVec A (X := fun ω ↦ x ω - xhat ω) he, vecCov_mulVec B hw, discPriorCovStep_def]

end PriorStep

section JosephUpdate

variable [Fintype p] [DecidableEq n]

/-- Joseph form of the discrete-time posterior covariance update:
$\Sigma^+_{k+1} = (I - K C) \Sigma^-_{k+1} (I - K C)^\top + K R K^\top$. -/
def discJosephUpdate (C : Matrix p n ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    (Pminus : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - K * C) * Pminus * (1 - K * C)ᵀ + K * R * Kᵀ

/-- Definitional unfolding of `discJosephUpdate C R K Pminus`. -/
theorem discJosephUpdate_def (C : Matrix p n ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    (Pminus : Matrix n n ℝ) :
    discJosephUpdate C R K Pminus = (1 - K * C) * Pminus * (1 - K * C)ᵀ + K * R * Kᵀ := by rfl

/-- Entrywise evaluation of `discJosephUpdate C R K Pminus`. -/
@[simp, grind =]
theorem discJosephUpdate_apply (C : Matrix p n ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    (Pminus : Matrix n n ℝ) (i j : n) :
    discJosephUpdate C R K Pminus i j =
      (((1 : Matrix n n ℝ) - K * C) * Pminus * ((1 : Matrix n n ℝ) - K * C)ᵀ + K * R * Kᵀ) i j :=
  by rfl

/-- Stochastic derivation of the Joseph posterior covariance update law: when the prior estimation
error $e^- = x - \hat{x}^-$ and sensor noise $n$ are coordinatewise $L^2(\mu)$ and uncorrelated,
the posterior estimation error $e^+ = x - \hat{x}^+$ under gain $K$ has covariance
$(I - K C)\,\mathrm{Cov}_\mu(e^-)\,(I - K C)^\top + K\,\mathrm{Cov}_\mu(n)\,K^\top$. -/
theorem vecCov_posteriorError_eq_discJosephUpdate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (C : Matrix p n ℝ) (K : Matrix n p ℝ)
    {x_next xhat_minus : Ω → n → ℝ} {n_noise : Ω → p → ℝ}
    (he : ∀ i, MemLp (fun ω ↦ x_next ω i - xhat_minus ω i) 2 μ)
    (hn : ∀ j, MemLp (fun ω ↦ n_noise ω j) 2 μ)
    (huncorr : IsVecUncorrelated μ (fun ω ↦ x_next ω - xhat_minus ω) n_noise) :
    vecCov μ (fun ω ↦
        x_next ω - discPosteriorEstimate C K (xhat_minus ω)
          (discMeasModel C (x_next ω) (n_noise ω))) =
      discJosephUpdate C (vecCov μ n_noise) K
        (vecCov μ (fun ω ↦ x_next ω - xhat_minus ω)) := by
  have herr : (fun ω ↦
        x_next ω - discPosteriorEstimate C K (xhat_minus ω)
          (discMeasModel C (x_next ω) (n_noise ω))) =
      fun ω ↦ (1 - K * C) *ᵥ (x_next ω - xhat_minus ω) + (-K) *ᵥ n_noise ω := by
    funext ω
    simp only [discPosteriorEstimate_def, discMeasModel_def, sub_mulVec, one_mulVec, neg_mulVec]
    have hmeas : C *ᵥ x_next ω + n_noise ω - C *ᵥ xhat_minus ω =
        C *ᵥ (x_next ω - xhat_minus ω) + n_noise ω := by
      rw [mulVec_sub]; abel
    rw [hmeas, mulVec_add, mulVec_mulVec]; abel
  have h1 : ∀ i, MemLp (fun ω ↦ ((1 - K * C) *ᵥ (x_next ω - xhat_minus ω)) i) 2 μ :=
    memLp_mulVec (1 - K * C) he
  have h2 : ∀ i, MemLp (fun ω ↦ ((-K) *ᵥ n_noise ω) i) 2 μ := memLp_mulVec (-K) hn
  have h12 : IsVecUncorrelated μ
      (fun ω ↦ (1 - K * C) *ᵥ (x_next ω - xhat_minus ω)) (fun ω ↦ (-K) *ᵥ n_noise ω) :=
    isVecUncorrelated_mulVec_right h1 hn
      (isVecUncorrelated_mulVec_left he hn huncorr (1 - K * C)) (-K)
  rw [herr, vecCov_add_of_isVecUncorrelated h1 h2 h12,
    vecCov_mulVec (1 - K * C) (X := fun ω ↦ x_next ω - xhat_minus ω) he,
    vecCov_mulVec (-K) hn, discJosephUpdate_def]
  simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- At the optimal Kalman gain $K^* = P^- C^\top (C P^- C^\top + R)^{-1}$, `discJosephUpdate`
equals `kalmanMeasUpdateCov`. -/
theorem discJosephUpdate_kalmanFilterGain_eq_kalmanMeasUpdateCov [DecidableEq p] (C : Matrix p n ℝ)
    {R : Matrix p p ℝ} {Pminus : Matrix n n ℝ} (hP : Pminus.PosSemidef) (hR : R.PosDef) :
    discJosephUpdate C R (kalmanFilterGain C R Pminus) Pminus =
      kalmanMeasUpdateCov C R Pminus := by
  rw [discJosephUpdate_def]; exact (kalmanMeasUpdateCov_eq_joseph C hP hR).symm

/-- For any candidate gain $K$, `discJosephUpdate` exceeds the optimal posterior covariance
`kalmanMeasUpdateCov` by a positive semidefinite quadratic gain residual. -/
theorem posSemidef_discJosephUpdate_sub_kalmanMeasUpdateCov [DecidableEq p] (C : Matrix p n ℝ)
    {R : Matrix p p ℝ} (K : Matrix n p ℝ) {Pminus : Matrix n n ℝ} (hP : Pminus.PosSemidef)
    (hR : R.PosDef) :
    (discJosephUpdate C R K Pminus - kalmanMeasUpdateCov C R Pminus).PosSemidef := by
  rw [discJosephUpdate_def, joseph_completion_of_squares C hP hR K, add_sub_cancel_left]
  exact (posDef_kalmanInnovCov C hP hR).posSemidef.mul_mul_conjTranspose_same _

end JosephUpdate

section PosteriorAndSteadyState

variable [Fintype m] [Fintype p] [DecidableEq n]

/-- Combined one-step discrete-time posterior covariance operator:
$\Sigma^+_{k+1} = (I - K C) (A \Sigma^+_k A^\top + B Q B^\top) (I - K C)^\top + K R K^\top$. -/
def discPosteriorCovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pplus : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (1 - K * C) * (A * Pplus * Aᵀ + B * Q * Bᵀ) * (1 - K * C)ᵀ + K * R * Kᵀ

/-- Definitional unfolding of `discPosteriorCovStep`. -/
theorem discPosteriorCovStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pplus : Matrix n n ℝ) :
    discPosteriorCovStep A B C Q R K Pplus =
      (1 - K * C) * (A * Pplus * Aᵀ + B * Q * Bᵀ) * (1 - K * C)ᵀ + K * R * Kᵀ := by rfl

/-- Entrywise evaluation of `discPosteriorCovStep`. -/
@[simp, grind =]
theorem discPosteriorCovStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pplus : Matrix n n ℝ) (i j : n) :
    discPosteriorCovStep A B C Q R K Pplus i j =
      (((1 : Matrix n n ℝ) - K * C) * (A * Pplus * Aᵀ + B * Q * Bᵀ) *
        ((1 : Matrix n n ℝ) - K * C)ᵀ + K * R * Kᵀ) i j := by rfl

/-- `discPosteriorCovStep` is the composition of `discPriorCovStep` followed by
`discJosephUpdate`. -/
theorem discPosteriorCovStep_eq_comp (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pplus : Matrix n n ℝ) :
    discPosteriorCovStep A B C Q R K Pplus =
      discJosephUpdate C R K (discPriorCovStep A B Q Pplus) := by rfl

/-- Positive semidefiniteness preservation of `discPosteriorCovStep` for $\Sigma^+, Q, R \succeq 0$.
-/
theorem posSemidef_discPosteriorCovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    {Q : Matrix m m ℝ} {R : Matrix p p ℝ} (K : Matrix n p ℝ) {Pplus : Matrix n n ℝ}
    (hP : Pplus.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (discPosteriorCovStep A B C Q R K Pplus).PosSemidef := by
  have hprior : (discPriorCovStep A B Q Pplus).PosSemidef := by
    rw [discPriorCovStep_eq_kalmanTimeUpdateCov]
    exact posSemidef_kalmanTimeUpdateCov A B hP hQ
  rw [discPosteriorCovStep_eq_comp, discJosephUpdate_def]
  exact (hprior.mul_mul_conjTranspose_same (1 - K * C)).add (hR.mul_mul_conjTranspose_same K)

/-- Loewner monotonicity of `discPosteriorCovStep`: if $\Sigma_1 \preceq \Sigma_2$, then
$\mathcal{J}_K(\Sigma_1) \preceq \mathcal{J}_K(\Sigma_2)$. -/
theorem posSemidef_discPosteriorCovStep_sub (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    {P₁ P₂ : Matrix n n ℝ} (hP : (P₂ - P₁).PosSemidef) :
    (discPosteriorCovStep A B C Q R K P₂ - discPosteriorCovStep A B C Q R K P₁).PosSemidef := by
  have hdiff : discPosteriorCovStep A B C Q R K P₂ - discPosteriorCovStep A B C Q R K P₁ =
      ((1 - K * C) * A) * (P₂ - P₁) * ((1 - K * C) * A)ᴴ := by
    have h1 : ((1 - K * C) * A) * (P₂ - P₁) * ((1 - K * C) * A)ᴴ =
        (1 - K * C) * (A * P₂ * Aᵀ) * (1 - K * C)ᵀ -
          (1 - K * C) * (A * P₁ * Aᵀ) * (1 - K * C)ᵀ := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, discPosteriorCovStep_def, discPosteriorCovStep_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hdiff]
  exact hP.mul_mul_conjTranspose_same ((1 - K * C) * A)

/-- Steady-state discrete-time Joseph covariance equation:
$\Sigma_\infty = (I - K C)(A \Sigma_\infty A^\top + B Q B^\top)(I - K C)^\top + K R K^\top$. -/
def IsDiscSteadyStateCov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) : Prop :=
  Pss = discPosteriorCovStep A B C Q R K Pss

/-- Characterization of `IsDiscSteadyStateCov` as a fixed point of `discPosteriorCovStep`. -/
@[simp, grind =]
theorem isDiscSteadyStateCov_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) :
    IsDiscSteadyStateCov A B C Q R K Pss ↔ Pss = discPosteriorCovStep A B C Q R K Pss :=
  Iff.rfl

/-- Connection to the discrete-time algebraic Riccati equation: if the prior covariance
$P^- = A \Sigma_\infty A^\top + B Q B^\top$ is updated with the optimal gain
$K^* = P^- C^\top (C P^- C^\top + R)^{-1}$, then $P^-$ satisfies
$A P^- A^\top + B Q B^\top - P^- - A P^- C^\top (C P^- C^\top + R)^{-1} C P^- A^\top = 0$. -/
theorem priorCov_dare_of_isDiscSteadyStateCov_kalmanFilterGain [DecidableEq p] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix m m ℝ) {R : Matrix p p ℝ}
    {Pss : Matrix n n ℝ} (hPss : Pss.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hss : IsDiscSteadyStateCov A B C Q R
      (kalmanFilterGain C R (discPriorCovStep A B Q Pss)) Pss) :
    let Pminus := discPriorCovStep A B Q Pss
    A * Pminus * Aᵀ + B * Q * Bᵀ - Pminus -
      A * Pminus * Cᵀ * (C * Pminus * Cᵀ + R)⁻¹ * C * Pminus * Aᵀ = 0 := by
  intro Pminus
  have hP : Pminus.PosSemidef := by
    rw [show Pminus = kalmanTimeUpdateCov A B Q Pss from
      discPriorCovStep_eq_kalmanTimeUpdateCov A B Q Pss]
    exact posSemidef_kalmanTimeUpdateCov A B hPss hQ
  have hU : Pss = kalmanMeasUpdateCov C R Pminus := by
    rw [isDiscSteadyStateCov_iff, discPosteriorCovStep_eq_comp,
      discJosephUpdate_kalmanFilterGain_eq_kalmanMeasUpdateCov C hP hR] at hss
    exact hss
  have hstep : kalmanCovarianceStep A C (B * Q * Bᵀ) R Pminus = Pminus := by
    rw [kalmanCovarianceStep_eq_mul_measUpdateCov, ← hU]; rfl
  rw [← sub_eq_zero.mpr hstep, kalmanCovarianceStep_def]; abel

/-- Relaxed discrete-time steady-state covariance slack matrix:
$\Sigma_\infty - (I - K C)(A \Sigma_\infty A^\top)(I - K C)^\top -
(I - K C)(B Q B^\top)(I - K C)^\top - K R K^\top$. -/
def discSteadyStateSlack (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Pss - (1 - K * C) * (A * Pss * Aᵀ) * (1 - K * C)ᵀ -
    (1 - K * C) * (B * Q * Bᵀ) * (1 - K * C)ᵀ - K * R * Kᵀ

/-- Definitional unfolding of `discSteadyStateSlack`. -/
theorem discSteadyStateSlack_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) :
    discSteadyStateSlack A B C Q R K Pss =
      Pss - (1 - K * C) * (A * Pss * Aᵀ) * (1 - K * C)ᵀ -
        (1 - K * C) * (B * Q * Bᵀ) * (1 - K * C)ᵀ - K * R * Kᵀ := by rfl

/-- Entrywise evaluation of `discSteadyStateSlack`. -/
@[simp, grind =]
theorem discSteadyStateSlack_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ) (Pss : Matrix n n ℝ) (i j : n) :
    discSteadyStateSlack A B C Q R K Pss i j =
      (Pss - ((1 : Matrix n n ℝ) - K * C) * (A * Pss * Aᵀ) * ((1 : Matrix n n ℝ) - K * C)ᵀ -
        ((1 : Matrix n n ℝ) - K * C) * (B * Q * Bᵀ) * ((1 : Matrix n n ℝ) - K * C)ᵀ -
        K * R * Kᵀ) i j := by rfl

/-- `discSteadyStateSlack` is identically $\Sigma_\infty - \mathcal{J}_K(\Sigma_\infty)$. -/
theorem discSteadyStateSlack_eq_sub_discPosteriorCovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    (Pss : Matrix n n ℝ) :
    discSteadyStateSlack A B C Q R K Pss = Pss - discPosteriorCovStep A B C Q R K Pss := by
  simp only [discSteadyStateSlack_def, discPosteriorCovStep_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Every exact steady-state covariance satisfies the relaxed positive semidefinite slack
inequality `discSteadyStateSlack A B C Q R K Pss ⪰ 0`. -/
theorem posSemidef_discSteadyStateSlack_of_isDiscSteadyStateCov (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    {Pss : Matrix n n ℝ} (hss : IsDiscSteadyStateCov A B C Q R K Pss) :
    (discSteadyStateSlack A B C Q R K Pss).PosSemidef := by
  rw [discSteadyStateSlack_eq_sub_discPosteriorCovStep,
    ← (isDiscSteadyStateCov_iff A B C Q R K Pss).mp hss, sub_self]
  exact PosSemidef.zero

/-- Multi-step covariance bounding property of the steady-state relaxation: if
`discSteadyStateSlack A B C Q R K Pss ⪰ 0` and $\Sigma_0 \preceq \Sigma_\infty$, then
$\Sigma_k^+ \preceq \Sigma_\infty$ for every $k \in \mathbb{N}$. -/
theorem posSemidef_sub_iterate_discPosteriorCovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (K : Matrix n p ℝ)
    {Pss P₀ : Matrix n n ℝ} (hslack : (discSteadyStateSlack A B C Q R K Pss).PosSemidef)
    (h₀ : (Pss - P₀).PosSemidef) (k : ℕ) :
    (Pss - (discPosteriorCovStep A B C Q R K)^[k] P₀).PosSemidef := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hsplit : Pss - discPosteriorCovStep A B C Q R K
        ((discPosteriorCovStep A B C Q R K)^[k] P₀) =
      discSteadyStateSlack A B C Q R K Pss +
        (discPosteriorCovStep A B C Q R K Pss -
          discPosteriorCovStep A B C Q R K ((discPosteriorCovStep A B C Q R K)^[k] P₀)) := by
      rw [discSteadyStateSlack_eq_sub_discPosteriorCovStep]; abel
    rw [hsplit]
    exact hslack.add (posSemidef_discPosteriorCovStep_sub A B C Q R K ih)

/-- Noise-covariance monotonicity of `discPosteriorCovStep` (Section I, line 52): if
$Q_1 \preceq Q_2$ and $R_1 \preceq R_2$, then increasing process and sensor noise worsens the
one-step posterior error covariance $\mathcal{J}_K(\Sigma; Q_1, R_1) \preceq
\mathcal{J}_K(\Sigma; Q_2, R_2)$. -/
theorem posSemidef_discPosteriorCovStep_mono_noise (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) {Q₁ Q₂ : Matrix m m ℝ} {R₁ R₂ : Matrix p p ℝ} (K : Matrix n p ℝ)
    (Pplus : Matrix n n ℝ) (hQ : (Q₂ - Q₁).PosSemidef) (hR : (R₂ - R₁).PosSemidef) :
    (discPosteriorCovStep A B C Q₂ R₂ K Pplus -
      discPosteriorCovStep A B C Q₁ R₁ K Pplus).PosSemidef := by
  have hdiff : discPosteriorCovStep A B C Q₂ R₂ K Pplus -
      discPosteriorCovStep A B C Q₁ R₁ K Pplus =
      ((1 - K * C) * B) * (Q₂ - Q₁) * ((1 - K * C) * B)ᴴ + K * (R₂ - R₁) * Kᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_mul (1 - K * C) B]
    simp only [discPosteriorCovStep_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hdiff]
  exact (hQ.mul_mul_conjTranspose_same ((1 - K * C) * B)).add
    (hR.mul_mul_conjTranspose_same K)

/-- Noise-covariance antimonotonicity of `discSteadyStateSlack`: if $(Q_2, R_2)$ meets the relaxed
steady-state covariance bound $\Sigma_\infty$ and $Q_1 \preceq Q_2$, $R_1 \preceq R_2$, then
$(Q_1, R_1)$ also meets the same steady-state bound $\Sigma_\infty$. -/
theorem posSemidef_discSteadyStateSlack_mono_noise (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) {Q₁ Q₂ : Matrix m m ℝ} {R₁ R₂ : Matrix p p ℝ} (K : Matrix n p ℝ)
    {Pss : Matrix n n ℝ} (hslack : (discSteadyStateSlack A B C Q₂ R₂ K Pss).PosSemidef)
    (hQ : (Q₂ - Q₁).PosSemidef) (hR : (R₂ - R₁).PosSemidef) :
    (discSteadyStateSlack A B C Q₁ R₁ K Pss).PosSemidef := by
  have hsplit : discSteadyStateSlack A B C Q₁ R₁ K Pss =
      discSteadyStateSlack A B C Q₂ R₂ K Pss +
        (discPosteriorCovStep A B C Q₂ R₂ K Pss -
          discPosteriorCovStep A B C Q₁ R₁ K Pss) := by
    rw [discSteadyStateSlack_eq_sub_discPosteriorCovStep,
      discSteadyStateSlack_eq_sub_discPosteriorCovStep]
    abel
  rw [hsplit]
  exact hslack.add (posSemidef_discPosteriorCovStep_mono_noise A B C K Pss hQ hR)

end PosteriorAndSteadyState

end DiscreteCovarianceDynamics

end Papers.arxiv_2403_02996
