module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya, "Utility
   and Privacy in Object Tracking from Video Stream using Kalman Filter", arXiv:2006.08098 (v1),
   https://arxiv.org/abs/2006.08098. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.KalmanRiccati
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Problem Formulation, Kalman Filter Recursions, and Utility/Privacy LMI Predicates

Formalizes the discrete-time linear stochastic state-space model, the discrete-time Kalman
filter mean and error-covariance recursions, the weighted trace objective functional, and the
linear matrix inequality (LMI) and covariance feasibility/optimality predicates for utility
and privacy in video-stream object tracking.

## Main declarations

- `Papers.arxiv_2006_08098.ltiState`, `Papers.arxiv_2006_08098.ltiState_eq_controlTrajectory`,
  `Papers.arxiv_2006_08098.ltiOutput`.
- `Papers.arxiv_2006_08098.kalmanPriorMean`, `Papers.arxiv_2006_08098.kalmanPriorCov`,
  `Papers.arxiv_2006_08098.kalmanPostMean`, `Papers.arxiv_2006_08098.kalmanPriorCovSeq`,
  `Papers.arxiv_2006_08098.kalmanPriorCovSeq_succ_eq_kalmanCovStep`,
  `Papers.arxiv_2006_08098.kalmanPriorCovSeq_zero_init_eq_riccatiIter`,
  `Papers.arxiv_2006_08098.kalmanPostCovSeq`, `Papers.arxiv_2006_08098.kalmanPostMeanSeq`,
  `Papers.arxiv_2006_08098.kalmanPriorMeanSeq`.
- `Papers.arxiv_2006_08098.weightedTraceCost`,
  `Papers.arxiv_2006_08098.weightedTraceCost_nonneg_of_posSemidef`,
  `Papers.arxiv_2006_08098.weightedTraceCost_mono`.
- `Papers.arxiv_2006_08098.utilityLMIBlock`,
  `Papers.arxiv_2006_08098.UtilityLMIFeasible`,
  `Papers.arxiv_2006_08098.UtilityDissipationFeasible`,
  `Papers.arxiv_2006_08098.UtilityCovFeasible`,
  `Papers.arxiv_2006_08098.IsUtilityLMIOptimal`.
- `Papers.arxiv_2006_08098.privacyLMIBlock`,
  `Papers.arxiv_2006_08098.PrivacyLMIFeasible`,
  `Papers.arxiv_2006_08098.PrivacyCovFeasible`,
  `Papers.arxiv_2006_08098.IsPrivacyLMIOptimal`,
  `Papers.arxiv_2006_08098.IsPrivacyCovOptimal`.

## Source correspondence

- Source preprint `arXiv:2006.08098v1` (`conference_101719.tex`):
  - Section II, Eqs. (1a)–(1b): `ltiState`, `ltiOutput`, `kalmanPriorMean`, `kalmanPriorCov`,
    `kalmanPostMean`, `kalmanPriorCovSeq`, `kalmanPostCovSeq`, `kalmanPostMeanSeq`,
    `kalmanPriorMeanSeq`.
  - Section III, Theorem 1, Eq. (3): `weightedTraceCost`, `utilityLMIBlock`,
    `UtilityLMIFeasible`, `UtilityDissipationFeasible`, `UtilityCovFeasible`,
    `IsUtilityLMIOptimal`.
  - Section IV, Theorem 2, Eq. (9): `privacyLMIBlock`, `PrivacyLMIFeasible`,
    `PrivacyCovFeasible`, `IsPrivacyLMIOptimal`, `IsPrivacyCovOptimal`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_08098

section LTIModel

variable {n p : Type*} [Fintype n]

/-- Discrete-time linear state evolution $x_{k+1} = F x_k + w_k$ initialized at $x_0$. -/
def ltiState (F : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => F *ᵥ ltiState F x₀ w k + w k

/-- Structural recursion characterization of `ltiState`. -/
theorem ltiState_def (F : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    ltiState F x₀ w = Nat.rec x₀ (fun k xk ↦ F *ᵥ xk + w k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ltiState, ih]

/-- Initial condition `ltiState F x₀ w 0 = x₀`. -/
@[simp, grind =]
lemma ltiState_zero (F : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    ltiState F x₀ w 0 = x₀ := rfl

/-- One-step state transition `ltiState F x₀ w (k + 1) = F *ᵥ ltiState F x₀ w k + w k`. -/
@[simp, grind =]
lemma ltiState_succ (F : Matrix n n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    ltiState F x₀ w (k + 1) = F *ᵥ ltiState F x₀ w k + w k := rfl

/-- Identification of `ltiState F x₀ w` with `Matrix.controlTrajectory F 1 x₀ w`. -/
theorem ltiState_eq_controlTrajectory [DecidableEq n] (F : Matrix n n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (k : ℕ) :
    ltiState F x₀ w k = Matrix.controlTrajectory F 1 x₀ w k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Discrete-time linear observation equation $y_k = H x_k + v_k$. -/
def ltiOutput (H : Matrix p n ℝ) (x : ℕ → n → ℝ) (v : ℕ → p → ℝ) (k : ℕ) : p → ℝ :=
  H *ᵥ x k + v k

/-- Definitional formula for `ltiOutput`. -/
theorem ltiOutput_def (H : Matrix p n ℝ) (x : ℕ → n → ℝ) (v : ℕ → p → ℝ) (k : ℕ) :
    ltiOutput H x v k = H *ᵥ x k + v k := rfl

/-- Coordinatewise evaluation of `ltiOutput`. -/
@[simp, grind =]
lemma ltiOutput_apply (H : Matrix p n ℝ) (x : ℕ → n → ℝ) (v : ℕ → p → ℝ) (k : ℕ) (i : p) :
    ltiOutput H x v k i = (H *ᵥ x k + v k) i := rfl

end LTIModel

section KalmanFilterRecursion

variable {n p : Type*} [Fintype n]

/-- One-step Kalman prior mean propagation $\mu_k^- = F \mu_{k-1}^+$. -/
def kalmanPriorMean (F : Matrix n n ℝ) (muPost : n → ℝ) : n → ℝ :=
  F *ᵥ muPost

/-- Definitional formula for `kalmanPriorMean`. -/
theorem kalmanPriorMean_def (F : Matrix n n ℝ) (muPost : n → ℝ) :
    kalmanPriorMean F muPost = F *ᵥ muPost := rfl

/-- Coordinatewise evaluation of `kalmanPriorMean`. -/
@[simp, grind =]
lemma kalmanPriorMean_apply (F : Matrix n n ℝ) (muPost : n → ℝ) (i : n) :
    kalmanPriorMean F muPost i = (F *ᵥ muPost) i := rfl

/-- One-step Kalman prior covariance propagation $\Sigma_k^- = F \Sigma_{k-1}^+ F^\top + Q$. -/
def kalmanPriorCov (F Q SigmaPost : Matrix n n ℝ) : Matrix n n ℝ :=
  F * SigmaPost * Fᵀ + Q

/-- Definitional formula for `kalmanPriorCov`. -/
theorem kalmanPriorCov_def (F Q SigmaPost : Matrix n n ℝ) :
    kalmanPriorCov F Q SigmaPost = F * SigmaPost * Fᵀ + Q := rfl

/-- Entrywise evaluation of `kalmanPriorCov`. -/
@[simp, grind =]
lemma kalmanPriorCov_apply (F Q SigmaPost : Matrix n n ℝ) (i j : n) :
    kalmanPriorCov F Q SigmaPost i j = (F * SigmaPost * Fᵀ + Q) i j := rfl

variable [Fintype p] [DecidableEq p]

/-- Kalman posterior mean update $\mu_k^+ = F \mu_{k-1}^+ + K_k (y_k - H \mu_k^-)$. -/
noncomputable def kalmanPostMean (F : Matrix n n ℝ) (H : Matrix p n ℝ) (R : Matrix p p ℝ)
    (muPost : n → ℝ) (SigmaPrior : Matrix n n ℝ) (y : p → ℝ) : n → ℝ :=
  F *ᵥ muPost + Matrix.kalmanGain H SigmaPrior R *ᵥ (y - H *ᵥ kalmanPriorMean F muPost)

/-- Definitional formula for `kalmanPostMean`. -/
theorem kalmanPostMean_def (F : Matrix n n ℝ) (H : Matrix p n ℝ) (R : Matrix p p ℝ)
    (muPost : n → ℝ) (SigmaPrior : Matrix n n ℝ) (y : p → ℝ) :
    kalmanPostMean F H R muPost SigmaPrior y =
      F *ᵥ muPost + Matrix.kalmanGain H SigmaPrior R *ᵥ (y - H *ᵥ kalmanPriorMean F muPost) :=
  rfl

/-- Coordinatewise evaluation of `kalmanPostMean`. -/
@[simp, grind =]
lemma kalmanPostMean_apply (F : Matrix n n ℝ) (H : Matrix p n ℝ) (R : Matrix p p ℝ)
    (muPost : n → ℝ) (SigmaPrior : Matrix n n ℝ) (y : p → ℝ) (i : n) :
    kalmanPostMean F H R muPost SigmaPrior y i =
      (F *ᵥ muPost +
        Matrix.kalmanGain H SigmaPrior R *ᵥ (y - H *ᵥ kalmanPriorMean F muPost)) i :=
  rfl

variable [DecidableEq n]

/-- Sequence of Kalman filter prior error covariances $\Sigma_k^-$ starting at $\Sigma_0^-$. -/
noncomputable def kalmanPriorCovSeq (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => Sigma₀
  | k + 1 =>
      kalmanPriorCov F Q (Matrix.kalmanCovUpdate H (kalmanPriorCovSeq F H Q R Sigma₀ k) R)

/-- Structural recursion characterization of `kalmanPriorCovSeq`. -/
theorem kalmanPriorCovSeq_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma₀ : Matrix n n ℝ) :
    kalmanPriorCovSeq F H Q R Sigma₀ =
      Nat.rec Sigma₀ fun _ S ↦ kalmanPriorCov F Q (Matrix.kalmanCovUpdate H S R) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [kalmanPriorCovSeq, ih]

/-- Initial prior error covariance `kalmanPriorCovSeq F H Q R Sigma₀ 0 = Sigma₀`. -/
@[simp, grind =]
lemma kalmanPriorCovSeq_zero (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma₀ : Matrix n n ℝ) :
    kalmanPriorCovSeq F H Q R Sigma₀ 0 = Sigma₀ := rfl

/-- One-step prior error covariance propagation in `kalmanPriorCovSeq`. -/
@[simp, grind =]
lemma kalmanPriorCovSeq_succ (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma₀ : Matrix n n ℝ) (k : ℕ) :
    kalmanPriorCovSeq F H Q R Sigma₀ (k + 1) =
      kalmanPriorCov F Q (Matrix.kalmanCovUpdate H (kalmanPriorCovSeq F H Q R Sigma₀ k) R) :=
  rfl

/-- Identification of the coupled prior/posterior Kalman covariance update with
`Matrix.kalmanCovStep`. -/
theorem kalmanPriorCovSeq_succ_eq_kalmanCovStep (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma₀ : Matrix n n ℝ) (k : ℕ) :
    kalmanPriorCovSeq F H Q R Sigma₀ (k + 1) =
      Matrix.kalmanCovStep F H Q R (kalmanPriorCovSeq F H Q R Sigma₀ k) := by
  rw [kalmanPriorCovSeq_succ, kalmanPriorCov_def, Matrix.kalmanCovStep_def]

/-- Zero-initialized `kalmanPriorCovSeq` coincides with dual Riccati iteration
`Matrix.riccatiIter Fᵀ Hᵀ Q R 0`. -/
theorem kalmanPriorCovSeq_zero_init_eq_riccatiIter (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (k : ℕ) :
    kalmanPriorCovSeq F H Q R 0 k = Matrix.riccatiIter Fᵀ Hᵀ Q R 0 k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [kalmanPriorCovSeq_succ_eq_kalmanCovStep, ih, Matrix.riccatiIter_succ,
        Matrix.kalmanCovStep_eq_riccatiStep]

/-- Sequence of Kalman filter posterior error covariances $\Sigma_k^+ = (I - K_k H)\Sigma_k^-$. -/
noncomputable def kalmanPostCovSeq (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma₀ : Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  Matrix.kalmanCovUpdate H (kalmanPriorCovSeq F H Q R Sigma₀ k) R

/-- Definitional formula for `kalmanPostCovSeq`. -/
theorem kalmanPostCovSeq_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma₀ : Matrix n n ℝ) (k : ℕ) :
    kalmanPostCovSeq F H Q R Sigma₀ k =
      Matrix.kalmanCovUpdate H (kalmanPriorCovSeq F H Q R Sigma₀ k) R := rfl

/-- Entrywise evaluation of `kalmanPostCovSeq`. -/
@[simp, grind =]
lemma kalmanPostCovSeq_apply (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (Sigma₀ : Matrix n n ℝ) (k : ℕ) (i j : n) :
    kalmanPostCovSeq F H Q R Sigma₀ k i j =
      Matrix.kalmanCovUpdate H (kalmanPriorCovSeq F H Q R Sigma₀ k) R i j := rfl

/-- Sequence of Kalman filter posterior state estimates $\mu_k^+$ driven by observations `y`. -/
noncomputable def kalmanPostMeanSeq (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (mu₀Post : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (y : ℕ → p → ℝ) : ℕ → n → ℝ
  | 0 => mu₀Post
  | k + 1 =>
      kalmanPostMean F H R (kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y k)
        (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) (y (k + 1))

/-- Structural recursion characterization of `kalmanPostMeanSeq`. -/
theorem kalmanPostMeanSeq_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (mu₀Post : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (y : ℕ → p → ℝ) :
    kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y =
      Nat.rec mu₀Post fun k muk ↦
        kalmanPostMean F H R muk (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) (y (k + 1)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [kalmanPostMeanSeq, ih]

/-- Initial posterior mean estimate `kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y 0 = mu₀Post`. -/
@[simp, grind =]
lemma kalmanPostMeanSeq_zero (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (mu₀Post : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (y : ℕ → p → ℝ) :
    kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y 0 = mu₀Post := rfl

/-- One-step posterior mean update in `kalmanPostMeanSeq`. -/
@[simp, grind =]
lemma kalmanPostMeanSeq_succ (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (mu₀Post : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (y : ℕ → p → ℝ) (k : ℕ) :
    kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y (k + 1) =
      kalmanPostMean F H R (kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y k)
        (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) (y (k + 1)) :=
  rfl

/-- Sequence of Kalman filter prior state predictions $\mu_{k+1}^- = F \mu_k^+$. -/
noncomputable def kalmanPriorMeanSeq (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (mu₀Post : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (y : ℕ → p → ℝ) (k : ℕ) : n → ℝ :=
  kalmanPriorMean F (kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y k)

/-- Definitional formula for `kalmanPriorMeanSeq`. -/
theorem kalmanPriorMeanSeq_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (mu₀Post : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (y : ℕ → p → ℝ) (k : ℕ) :
    kalmanPriorMeanSeq F H Q R mu₀Post Sigma₀ y k =
      kalmanPriorMean F (kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y k) := rfl

/-- Coordinatewise evaluation of `kalmanPriorMeanSeq`. -/
@[simp, grind =]
lemma kalmanPriorMeanSeq_apply (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (mu₀Post : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (y : ℕ → p → ℝ) (k : ℕ) (i : n) :
    kalmanPriorMeanSeq F H Q R mu₀Post Sigma₀ y k i =
      (F *ᵥ kalmanPostMeanSeq F H Q R mu₀Post Sigma₀ y k) i := rfl

end KalmanFilterRecursion

section WeightedTraceCost

variable {p : Type*} [Fintype p]

/-- Normalized quadratic trace objective $\mathrm{tr}(W M W^\top)$ for sensor precision
or injected noise design. -/
def weightedTraceCost (W M : Matrix p p ℝ) : ℝ :=
  Matrix.trace (W * M * Wᵀ)

/-- Definitional formula for `weightedTraceCost`. -/
theorem weightedTraceCost_def (W M : Matrix p p ℝ) :
    weightedTraceCost W M = Matrix.trace (W * M * Wᵀ) := rfl

/-- Trace expansion of `weightedTraceCost`. -/
@[simp, grind =]
lemma weightedTraceCost_apply (W M : Matrix p p ℝ) :
    weightedTraceCost W M = ∑ i : p, (W * M * Wᵀ) i i := rfl

/-- Nonnegativity of `weightedTraceCost W M` when `M` is positive semidefinite. -/
theorem weightedTraceCost_nonneg_of_posSemidef (W : Matrix p p ℝ) {M : Matrix p p ℝ}
    (hM : M.PosSemidef) : 0 ≤ weightedTraceCost W M := by
  have hWMW : (W * M * Wᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same W
  rw [weightedTraceCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ hWMW.diag_nonneg

/-- Loewner monotonicity of `weightedTraceCost W`: if `M₁ ≤ M₂`, then
`weightedTraceCost W M₁ ≤ weightedTraceCost W M₂`. -/
theorem weightedTraceCost_mono (W : Matrix p p ℝ) {M₁ M₂ : Matrix p p ℝ}
    (hM : (M₂ - M₁).PosSemidef) : weightedTraceCost W M₁ ≤ weightedTraceCost W M₂ := by
  have hdiff : weightedTraceCost W (M₂ - M₁) = weightedTraceCost W M₂ - weightedTraceCost W M₁ := by
    simp only [weightedTraceCost_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  linarith [weightedTraceCost_nonneg_of_posSemidef W hM]

end WeightedTraceCost

section UtilityPredicates

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- Block matrix appearing in the steady-state Kalman utility LMI for target covariance
`SigmaD` and precision matrix `Ups`. -/
noncomputable def utilityLMIBlock (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (Ups : Matrix p p ℝ) : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  let L := H * SigmaD * Hᵀ
  let M11 := SigmaD - F * SigmaD * Fᵀ - Q + F * SigmaD * Hᵀ * L⁻¹ * H * SigmaD * Fᵀ
  Matrix.fromBlocks M11 (F * SigmaD * Hᵀ) (H * SigmaD * Fᵀ) (L + L * Ups * L)

/-- Definitional formula for `utilityLMIBlock`. -/
theorem utilityLMIBlock_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (Ups : Matrix p p ℝ) :
    utilityLMIBlock F H Q SigmaD Ups =
      let L := H * SigmaD * Hᵀ
      let M11 := SigmaD - F * SigmaD * Fᵀ - Q + F * SigmaD * Hᵀ * L⁻¹ * H * SigmaD * Fᵀ
      Matrix.fromBlocks M11 (F * SigmaD * Hᵀ) (H * SigmaD * Fᵀ) (L + L * Ups * L) := rfl

/-- Feasibility of the utility LMI (`Ups ≥ 0` and `utilityLMIBlock F H Q SigmaD Ups ≥ 0`). -/
def UtilityLMIFeasible (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (Ups : Matrix p p ℝ) : Prop :=
  Ups.PosSemidef ∧ (utilityLMIBlock F H Q SigmaD Ups).PosSemidef

/-- Definitional unfolding of `UtilityLMIFeasible`. -/
theorem utilityLMIFeasible_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (Ups : Matrix p p ℝ) :
    UtilityLMIFeasible F H Q SigmaD Ups =
      (Ups.PosSemidef ∧ (utilityLMIBlock F H Q SigmaD Ups).PosSemidef) := rfl

/-- Characterization of `UtilityLMIFeasible`. -/
@[simp, grind =]
lemma utilityLMIFeasible_iff {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q SigmaD : Matrix n n ℝ} {Ups : Matrix p p ℝ} :
    UtilityLMIFeasible F H Q SigmaD Ups ↔
      Ups.PosSemidef ∧ (utilityLMIBlock F H Q SigmaD Ups).PosSemidef := Iff.rfl

/-- Woodbury-relaxed Riccati dissipation inequality for precision `Ups ≥ 0` (valid even when
`Ups` is singular). -/
def UtilityDissipationFeasible (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (Ups : Matrix p p ℝ) : Prop :=
  Ups.PosSemidef ∧
    (SigmaD - F * SigmaD * Fᵀ - Q +
      F * SigmaD * Hᵀ * (Ups * (1 + (H * SigmaD * Hᵀ) * Ups)⁻¹) * H * SigmaD * Fᵀ).PosSemidef

/-- Definitional unfolding of `UtilityDissipationFeasible`. -/
theorem utilityDissipationFeasible_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (Ups : Matrix p p ℝ) :
    UtilityDissipationFeasible F H Q SigmaD Ups =
      (Ups.PosSemidef ∧
        (SigmaD - F * SigmaD * Fᵀ - Q +
          F * SigmaD * Hᵀ * (Ups * (1 + (H * SigmaD * Hᵀ) * Ups)⁻¹) *
            H * SigmaD * Fᵀ).PosSemidef) := rfl

/-- Characterization of `UtilityDissipationFeasible`. -/
@[simp, grind =]
lemma utilityDissipationFeasible_iff {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q SigmaD : Matrix n n ℝ} {Ups : Matrix p p ℝ} :
    UtilityDissipationFeasible F H Q SigmaD Ups ↔
      Ups.PosSemidef ∧
        (SigmaD - F * SigmaD * Fᵀ - Q +
          F * SigmaD * Hᵀ * (Ups * (1 + (H * SigmaD * Hᵀ) * Ups)⁻¹) *
            H * SigmaD * Fᵀ).PosSemidef := Iff.rfl

/-- Steady-state covariance feasibility condition: `Ups > 0` and
`Matrix.kalmanSteadyCov F H Q Ups⁻¹ ≤ SigmaD`. -/
def UtilityCovFeasible (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (Ups : Matrix p p ℝ) : Prop :=
  Ups.PosDef ∧ (SigmaD - Matrix.kalmanSteadyCov F H Q Ups⁻¹).PosSemidef

/-- Definitional unfolding of `UtilityCovFeasible`. -/
theorem utilityCovFeasible_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (Ups : Matrix p p ℝ) :
    UtilityCovFeasible F H Q SigmaD Ups =
      (Ups.PosDef ∧ (SigmaD - Matrix.kalmanSteadyCov F H Q Ups⁻¹).PosSemidef) := rfl

/-- Characterization of `UtilityCovFeasible`. -/
@[simp, grind =]
lemma utilityCovFeasible_iff {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q SigmaD : Matrix n n ℝ} {Ups : Matrix p p ℝ} :
    UtilityCovFeasible F H Q SigmaD Ups ↔
      Ups.PosDef ∧ (SigmaD - Matrix.kalmanSteadyCov F H Q Ups⁻¹).PosSemidef := Iff.rfl

/-- Global optimality predicate for the utility LMI minimization problem with weight `W`. -/
def IsUtilityLMIOptimal (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (W UpsStar : Matrix p p ℝ) : Prop :=
  UtilityLMIFeasible F H Q SigmaD UpsStar ∧
    ∀ Ups : Matrix p p ℝ, UtilityLMIFeasible F H Q SigmaD Ups →
      weightedTraceCost W UpsStar ≤ weightedTraceCost W Ups

/-- Definitional unfolding of `IsUtilityLMIOptimal`. -/
theorem isUtilityLMIOptimal_def (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q SigmaD : Matrix n n ℝ) (W UpsStar : Matrix p p ℝ) :
    IsUtilityLMIOptimal F H Q SigmaD W UpsStar =
      (UtilityLMIFeasible F H Q SigmaD UpsStar ∧
        ∀ Ups : Matrix p p ℝ, UtilityLMIFeasible F H Q SigmaD Ups →
          weightedTraceCost W UpsStar ≤ weightedTraceCost W Ups) := rfl

/-- Characterization of `IsUtilityLMIOptimal`. -/
@[simp, grind =]
lemma isUtilityLMIOptimal_iff {F : Matrix n n ℝ} {H : Matrix p n ℝ}
    {Q SigmaD : Matrix n n ℝ} {W UpsStar : Matrix p p ℝ} :
    IsUtilityLMIOptimal F H Q SigmaD W UpsStar ↔
      UtilityLMIFeasible F H Q SigmaD UpsStar ∧
        ∀ Ups : Matrix p p ℝ, UtilityLMIFeasible F H Q SigmaD Ups →
          weightedTraceCost W UpsStar ≤ weightedTraceCost W Ups := Iff.rfl

end UtilityPredicates

section PrivacyPredicates

variable {n p : Type*} [Fintype n]

/-- Block matrix appearing in the finite-horizon Kalman privacy LMI for current prior
covariance `SigmaK`, inherent sensor noise `Rs`, target lower bound `SigmaD`, and added
privacy noise `Rp`. -/
def privacyLMIBlock (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  let L1 := F * SigmaK * Hᵀ
  let L2 := H * SigmaK * Hᵀ + Rs
  let M11 := -SigmaD + F * SigmaK * Fᵀ + Q
  Matrix.fromBlocks M11 L1 L1ᵀ (L2 + Rp)

/-- Definitional formula for `privacyLMIBlock`. -/
theorem privacyLMIBlock_def (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) :
    privacyLMIBlock F H Q Rs SigmaK SigmaD Rp =
      let L1 := F * SigmaK * Hᵀ
      let L2 := H * SigmaK * Hᵀ + Rs
      let M11 := -SigmaD + F * SigmaK * Fᵀ + Q
      Matrix.fromBlocks M11 L1 L1ᵀ (L2 + Rp) := rfl

/-- Feasibility of the privacy LMI (`Rp ≥ 0` and `privacyLMIBlock ≥ 0`). -/
def PrivacyLMIFeasible (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) : Prop :=
  Rp.PosSemidef ∧ (privacyLMIBlock F H Q Rs SigmaK SigmaD Rp).PosSemidef

/-- Definitional unfolding of `PrivacyLMIFeasible`. -/
theorem privacyLMIFeasible_def (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) :
    PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp =
      (Rp.PosSemidef ∧ (privacyLMIBlock F H Q Rs SigmaK SigmaD Rp).PosSemidef) := rfl

/-- Characterization of `PrivacyLMIFeasible`. -/
@[simp, grind =]
lemma privacyLMIFeasible_iff {F : Matrix n n ℝ} {H : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {Rs : Matrix p p ℝ} {SigmaK SigmaD : Matrix n n ℝ} {Rp : Matrix p p ℝ} :
    PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp ↔
      Rp.PosSemidef ∧ (privacyLMIBlock F H Q Rs SigmaK SigmaD Rp).PosSemidef := Iff.rfl

variable [Fintype p]

/-- Predicted-covariance lower-bound feasibility condition: `Rp ≥ 0` and
`SigmaD ≤ Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK`. -/
def PrivacyCovFeasible [DecidableEq n] [DecidableEq p] (F : Matrix n n ℝ) (H : Matrix p n ℝ)
    (Q : Matrix n n ℝ) (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ)
    (Rp : Matrix p p ℝ) : Prop :=
  Rp.PosSemidef ∧ (Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK - SigmaD).PosSemidef

/-- Definitional unfolding of `PrivacyCovFeasible`. -/
theorem privacyCovFeasible_def [DecidableEq n] [DecidableEq p] (F : Matrix n n ℝ)
    (H : Matrix p n ℝ) (Q : Matrix n n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (Rp : Matrix p p ℝ) :
    PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp =
      (Rp.PosSemidef ∧ (Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK - SigmaD).PosSemidef) :=
  rfl

/-- Characterization of `PrivacyCovFeasible`. -/
@[simp, grind =]
lemma privacyCovFeasible_iff [DecidableEq n] [DecidableEq p] {F : Matrix n n ℝ}
    {H : Matrix p n ℝ} {Q : Matrix n n ℝ} {Rs : Matrix p p ℝ}
    {SigmaK SigmaD : Matrix n n ℝ} {Rp : Matrix p p ℝ} :
    PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp ↔
      Rp.PosSemidef ∧ (Matrix.kalmanCovStep F H Q (Rs + Rp) SigmaK - SigmaD).PosSemidef :=
  Iff.rfl

/-- Global optimality predicate for the privacy LMI minimization problem with weight `W`. -/
def IsPrivacyLMIOptimal (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (W RpStar : Matrix p p ℝ) : Prop :=
  PrivacyLMIFeasible F H Q Rs SigmaK SigmaD RpStar ∧
    ∀ Rp : Matrix p p ℝ, PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp →
      weightedTraceCost W RpStar ≤ weightedTraceCost W Rp

/-- Definitional unfolding of `IsPrivacyLMIOptimal`. -/
theorem isPrivacyLMIOptimal_def (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (Rs : Matrix p p ℝ) (SigmaK SigmaD : Matrix n n ℝ) (W RpStar : Matrix p p ℝ) :
    IsPrivacyLMIOptimal F H Q Rs SigmaK SigmaD W RpStar =
      (PrivacyLMIFeasible F H Q Rs SigmaK SigmaD RpStar ∧
        ∀ Rp : Matrix p p ℝ, PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp →
          weightedTraceCost W RpStar ≤ weightedTraceCost W Rp) := rfl

/-- Characterization of `IsPrivacyLMIOptimal`. -/
@[simp, grind =]
lemma isPrivacyLMIOptimal_iff {F : Matrix n n ℝ} {H : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {Rs : Matrix p p ℝ} {SigmaK SigmaD : Matrix n n ℝ} {W RpStar : Matrix p p ℝ} :
    IsPrivacyLMIOptimal F H Q Rs SigmaK SigmaD W RpStar ↔
      PrivacyLMIFeasible F H Q Rs SigmaK SigmaD RpStar ∧
        ∀ Rp : Matrix p p ℝ, PrivacyLMIFeasible F H Q Rs SigmaK SigmaD Rp →
          weightedTraceCost W RpStar ≤ weightedTraceCost W Rp := Iff.rfl

/-- Global optimality predicate for the covariance-constrained privacy minimization problem. -/
def IsPrivacyCovOptimal [DecidableEq n] [DecidableEq p] (F : Matrix n n ℝ)
    (H : Matrix p n ℝ) (Q : Matrix n n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (W RpStar : Matrix p p ℝ) : Prop :=
  PrivacyCovFeasible F H Q Rs SigmaK SigmaD RpStar ∧
    ∀ Rp : Matrix p p ℝ, PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp →
      weightedTraceCost W RpStar ≤ weightedTraceCost W Rp

/-- Definitional unfolding of `IsPrivacyCovOptimal`. -/
theorem isPrivacyCovOptimal_def [DecidableEq n] [DecidableEq p] (F : Matrix n n ℝ)
    (H : Matrix p n ℝ) (Q : Matrix n n ℝ) (Rs : Matrix p p ℝ)
    (SigmaK SigmaD : Matrix n n ℝ) (W RpStar : Matrix p p ℝ) :
    IsPrivacyCovOptimal F H Q Rs SigmaK SigmaD W RpStar =
      (PrivacyCovFeasible F H Q Rs SigmaK SigmaD RpStar ∧
        ∀ Rp : Matrix p p ℝ, PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp →
          weightedTraceCost W RpStar ≤ weightedTraceCost W Rp) := rfl

/-- Characterization of `IsPrivacyCovOptimal`. -/
@[simp, grind =]
lemma isPrivacyCovOptimal_iff [DecidableEq n] [DecidableEq p] {F : Matrix n n ℝ}
    {H : Matrix p n ℝ} {Q : Matrix n n ℝ} {Rs : Matrix p p ℝ}
    {SigmaK SigmaD : Matrix n n ℝ} {W RpStar : Matrix p p ℝ} :
    IsPrivacyCovOptimal F H Q Rs SigmaK SigmaD W RpStar ↔
      PrivacyCovFeasible F H Q Rs SigmaK SigmaD RpStar ∧
        ∀ Rp : Matrix p p ℝ, PrivacyCovFeasible F H Q Rs SigmaK SigmaD Rp →
          weightedTraceCost W RpStar ≤ weightedTraceCost W Rp := Iff.rfl

end PrivacyPredicates

end Papers.arxiv_2006_08098
