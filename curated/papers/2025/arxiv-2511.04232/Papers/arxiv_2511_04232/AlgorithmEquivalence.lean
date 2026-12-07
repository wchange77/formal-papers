module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2511_04232.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Algorithmic Equivalence and Algebraic Properties of Diag-OCP

Formalizes the unfolding API, connection to `Optimization.splittingNewtonDir`, closed-form
preconditioner equivalence (Lemma 1), Hutchinson diagonal Hessian unbiasedness, diagonal clipping
Loewner bounds, exponential moving average bounds, trajectory-feedback equivalence, and the
auxiliary momentum inner-product decomposition from Section 4 and Appendix A of
`arXiv:2511.04232v1` under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2511_04232

open Matrix MeasureTheory ProbabilityTheory Optimization
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {d numSamples : ℕ}

/-! ### Unfolding and simplification API -/

/-- Function-level unfolding of `diagOcpDir`. -/
theorem diagOcpDir_def (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat : EuclideanSpace ℝ (Fin d)) :
    diagOcpDir M D_hat m_hat = fun l ↦ match l with
      | 0 => Matrix.toEuclideanLin M m_hat
      | l + 1 =>
        Matrix.toEuclideanLin M m_hat +
          Matrix.toEuclideanLin (1 - M * D_hat) (diagOcpDir M D_hat m_hat l) := by
  funext l; cases l <;> rfl

@[simp]
theorem diagOcpDir_zero (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat : EuclideanSpace ℝ (Fin d)) :
    diagOcpDir M D_hat m_hat 0 = Matrix.toEuclideanLin M m_hat := rfl

@[simp]
theorem diagOcpDir_succ (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat : EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    diagOcpDir M D_hat m_hat (l + 1) =
      Matrix.toEuclideanLin M m_hat +
        Matrix.toEuclideanLin (1 - M * D_hat) (diagOcpDir M D_hat m_hat l) := rfl

@[simp]
theorem diagOcpDir_zero_grad (M D_hat : Matrix (Fin d) (Fin d) ℝ) (l : ℕ) :
    diagOcpDir M D_hat 0 l = 0 := by
  induction l with | zero => simp | succ _ ih => simp [ih]

/-- Function-level unfolding of `tunableOcpStep`. -/
theorem tunableOcpStep_def (M : Matrix (Fin d) (Fin d) ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessF : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    tunableOcpStep M gradF hessF = fun k x ↦ x - diagOcpDir M (hessF x) (gradF x) k := rfl

@[simp]
theorem tunableOcpStep_apply (M : Matrix (Fin d) (Fin d) ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessF : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tunableOcpStep M gradF hessF k x = x - diagOcpDir M (hessF x) (gradF x) k := rfl

/-- Function-level unfolding of `stochasticGrad`. -/
theorem stochasticGrad_def :
    (stochasticGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) = fun grad_x ζ ↦ grad_x + ζ := rfl

@[simp]
theorem stochasticGrad_apply (grad_x ζ : EuclideanSpace ℝ (Fin d)) :
    stochasticGrad grad_x ζ = grad_x + ζ := rfl

@[grind =]
theorem stochasticGrad_zero_noise (grad_x : EuclideanSpace ℝ (Fin d)) :
    stochasticGrad grad_x 0 = grad_x := by
  simp

/-- Function-level unfolding of `hutchinsonSampleDiag`. -/
theorem hutchinsonSampleDiag_def (H_exact ε : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    hutchinsonSampleDiag H_exact ε v = fun i ↦ v i * ((H_exact + ε) *ᵥ v) i := rfl

@[simp]
theorem hutchinsonSampleDiag_apply (H_exact ε : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (i : Fin d) :
    hutchinsonSampleDiag H_exact ε v i = v i * ((H_exact + ε) *ᵥ v) i := rfl

/-- Function-level unfolding of `hutchinsonDiagEstimator`. -/
theorem hutchinsonDiagEstimator_def (H_exact ε : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin numSamples → Fin d → ℝ) :
    hutchinsonDiagEstimator H_exact ε v =
      Matrix.diagonal fun i ↦
        (numSamples : ℝ)⁻¹ * ∑ m : Fin numSamples, hutchinsonSampleDiag H_exact ε (v m) i := rfl

@[simp]
theorem hutchinsonDiagEstimator_apply (H_exact ε : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin numSamples → Fin d → ℝ) (i j : Fin d) :
    hutchinsonDiagEstimator H_exact ε v i j =
      if i = j then
        (numSamples : ℝ)⁻¹ * ∑ m : Fin numSamples, hutchinsonSampleDiag H_exact ε (v m) i
      else 0 := by
  rw [hutchinsonDiagEstimator_def, Matrix.diagonal_apply]

theorem hutchinsonDiagEstimator_apply_diag (H_exact ε : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin numSamples → Fin d → ℝ) (i : Fin d) :
    hutchinsonDiagEstimator H_exact ε v i i =
      (numSamples : ℝ)⁻¹ * ∑ m : Fin numSamples, hutchinsonSampleDiag H_exact ε (v m) i := by
  simp

theorem hutchinsonDiagEstimator_apply_of_ne (H_exact ε : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin numSamples → Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) :
    hutchinsonDiagEstimator H_exact ε v i j = 0 := by
  simp [hij]

/-- Function-level unfolding of `clipDiagLower`. -/
theorem clipDiagLower_def (μ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    clipDiagLower μ H = Matrix.diagonal fun i ↦ max (H i i) μ := rfl

@[simp]
theorem clipDiagLower_apply (μ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    clipDiagLower μ H i j = if i = j then max (H i i) μ else 0 := by
  rw [clipDiagLower_def, Matrix.diagonal_apply]

theorem clipDiagLower_apply_diag (μ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    clipDiagLower μ H i i = max (H i i) μ := by
  simp

theorem clipDiagLower_apply_of_ne (μ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) {i j : Fin d}
    (hij : i ≠ j) :
    clipDiagLower μ H i j = 0 := by
  simp [hij]

/-- Function-level unfolding of `diagOcpFirstMoment`. -/
theorem diagOcpFirstMoment_def (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    diagOcpFirstMoment β₁ g = fun k ↦ match k with
      | 0 => 0
      | k + 1 => β₁ • diagOcpFirstMoment β₁ g k + (1 - β₁) • g (k + 1) := by
  funext k; cases k <;> rfl

@[simp]
theorem diagOcpFirstMoment_zero (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    diagOcpFirstMoment β₁ g 0 = 0 := rfl

@[simp]
theorem diagOcpFirstMoment_succ (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpFirstMoment β₁ g (k + 1) =
      β₁ • diagOcpFirstMoment β₁ g k + (1 - β₁) • g (k + 1) := rfl

/-- Function-level unfolding of `diagOcpFirstMomentHat`. -/
theorem diagOcpFirstMomentHat_def (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    diagOcpFirstMomentHat β₁ g = fun k ↦ match k with
      | 0 => 0
      | k + 1 => (1 - β₁ ^ (k + 1))⁻¹ • diagOcpFirstMoment β₁ g (k + 1) := by
  funext k; cases k <;> rfl

@[simp]
theorem diagOcpFirstMomentHat_zero (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    diagOcpFirstMomentHat β₁ g 0 = 0 := rfl

@[simp]
theorem diagOcpFirstMomentHat_succ_eq (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpFirstMomentHat β₁ g (k + 1) =
      (1 - β₁ ^ (k + 1))⁻¹ • diagOcpFirstMoment β₁ g (k + 1) := rfl

/-- Function-level unfolding of `diagOcpSecondMoment`. -/
theorem diagOcpSecondMoment_def (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpSecondMoment β₂ H = fun k ↦ match k with
      | 0 => 0
      | k + 1 => β₂ • diagOcpSecondMoment β₂ H k + (1 - β₂) • H (k + 1) := by
  funext k; cases k <;> rfl

@[simp]
theorem diagOcpSecondMoment_zero (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpSecondMoment β₂ H 0 = 0 := rfl

@[simp]
theorem diagOcpSecondMoment_succ (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    diagOcpSecondMoment β₂ H (k + 1) =
      β₂ • diagOcpSecondMoment β₂ H k + (1 - β₂) • H (k + 1) := rfl

/-- Function-level unfolding of `diagOcpSecondMomentHat`. -/
theorem diagOcpSecondMomentHat_def (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpSecondMomentHat β₂ H = fun k ↦ match k with
      | 0 => 0
      | k + 1 => (1 - β₂ ^ (k + 1))⁻¹ • diagOcpSecondMoment β₂ H (k + 1) := by
  funext k; cases k <;> rfl

@[simp]
theorem diagOcpSecondMomentHat_zero (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpSecondMomentHat β₂ H 0 = 0 := rfl

@[simp]
theorem diagOcpSecondMomentHat_succ (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    diagOcpSecondMomentHat β₂ H (k + 1) =
      (1 - β₂ ^ (k + 1))⁻¹ • diagOcpSecondMoment β₂ H (k + 1) := rfl

theorem diagOcpSecondMomentHat_succ_eq (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    diagOcpSecondMomentHat β₂ H (k + 1) =
      (1 - β₂ ^ (k + 1))⁻¹ • diagOcpSecondMoment β₂ H (k + 1) := rfl

/-- Function-level unfolding of `diagOcpGamma`. -/
theorem diagOcpGamma_def (M D_hat : Matrix (Fin d) (Fin d) ℝ) :
    diagOcpGamma M D_hat = fun k ↦ (1 - (1 - M * D_hat) ^ (k + 1)) * D_hat⁻¹ := rfl

@[simp]
theorem diagOcpGamma_apply (M D_hat : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    diagOcpGamma M D_hat k = (1 - (1 - M * D_hat) ^ (k + 1)) * D_hat⁻¹ := rfl

/-- Function-level unfolding of `diagOcpTraj`. -/
theorem diagOcpTraj_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpTraj M β₁ β₂ x_init g H = fun k ↦ match k with
      | 0 => x_init
      | 1 => x_init
      | k + 2 =>
        diagOcpTraj M β₁ β₂ x_init g H (k + 1) -
          diagOcpDir M (diagOcpSecondMomentHat β₂ H (k + 1))
            (diagOcpFirstMomentHat β₁ g (k + 1)) (k + 1) := by
  funext k
  rcases k with _ | _ | k <;> rfl

@[simp]
theorem diagOcpTraj_zero (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpTraj M β₁ β₂ x_init g H 0 = x_init := rfl

@[simp]
theorem diagOcpTraj_one (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpTraj M β₁ β₂ x_init g H 1 = x_init := rfl

@[simp]
theorem diagOcpTraj_succ_succ (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    diagOcpTraj M β₁ β₂ x_init g H (k + 2) =
      diagOcpTraj M β₁ β₂ x_init g H (k + 1) -
        diagOcpDir M (diagOcpSecondMomentHat β₂ H (k + 1))
          (diagOcpFirstMomentHat β₁ g (k + 1)) (k + 1) := rfl

/-- Function-level unfolding of `diagOcpWeightDecayStep`. -/
theorem diagOcpWeightDecayStep_def (α lam : ℝ) (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat x_k : EuclideanSpace ℝ (Fin d)) :
    diagOcpWeightDecayStep α lam M D_hat m_hat x_k =
      fun k ↦ ((1 - α * lam) • x_k) - diagOcpDir M D_hat m_hat k := rfl

@[simp]
theorem diagOcpWeightDecayStep_apply (α lam : ℝ) (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat x_k : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpWeightDecayStep α lam M D_hat m_hat x_k k =
      ((1 - α * lam) • x_k) - diagOcpDir M D_hat m_hat k := rfl

@[grind =]
theorem diagOcpWeightDecayStep_zero (α : ℝ) (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat x_k : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpWeightDecayStep α 0 M D_hat m_hat x_k k = x_k - diagOcpDir M D_hat m_hat k := by
  simp

/-- Function-level unfolding of `diagOcpFeedback`. -/
theorem diagOcpFeedback_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle =
      diagOcpWeightDecayFeedback 0 0 M β₁ β₂ x_init gradOracle hessOracle := rfl

@[simp]
theorem diagOcpFeedback_zero (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle 0 = (x_init, 0, 0) := rfl

@[simp]
theorem diagOcpFeedback_one (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle 1 =
      (x_init, (1 - β₁) • gradOracle 1 x_init, (1 - β₂) • hessOracle 1 x_init) := rfl

@[simp]
theorem diagOcpFeedback_succ_succ (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 2) =
      let prev := diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 1)
      let x_next := diagOcpWeightDecayStep 0 0 M ((1 - β₂ ^ (k + 1))⁻¹ • prev.2.2)
        ((1 - β₁ ^ (k + 1))⁻¹ • prev.2.1) prev.1 (k + 1)
      (x_next, β₁ • prev.2.1 + (1 - β₁) • gradOracle (k + 2) x_next,
        β₂ • prev.2.2 + (1 - β₂) • hessOracle (k + 2) x_next) := rfl

/-- Function-level unfolding of `diagOcpAux`. -/
theorem diagOcpAux_def (β₁ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    diagOcpAux β₁ x = fun k ↦ x k + (β₁ / (1 - β₁)) • (x k - x (k - 1)) := rfl

@[simp]
theorem diagOcpAux_apply (β₁ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpAux β₁ x k = x k + (β₁ / (1 - β₁)) • (x k - x (k - 1)) := rfl

/-- Function-level unfolding of `diagOcpRes1`. -/
theorem diagOcpRes1_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z : EuclideanSpace ℝ (Fin d)) (D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (m_hat_prev : EuclideanSpace ℝ (Fin d)) :
    diagOcpRes1 M β₁ grad_z D_hat_prev D_hat_curr m_hat_prev = fun k ↦
      (β₁ / (1 - β₁)) * ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_prev (k - 1) -
        ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma M D_hat_curr k) m_hat_prev⟫ := rfl

@[simp]
theorem diagOcpRes1_apply (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z : EuclideanSpace ℝ (Fin d)) (D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (m_hat_prev : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpRes1 M β₁ grad_z D_hat_prev D_hat_curr m_hat_prev k =
      (β₁ / (1 - β₁)) * ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_prev (k - 1) -
        ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma M D_hat_curr k) m_hat_prev⟫ := rfl

/-- Function-level unfolding of `diagOcpRes2`. -/
theorem diagOcpRes2_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z : EuclideanSpace ℝ (Fin d)) (D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (ζ_k : EuclideanSpace ℝ (Fin d)) :
    diagOcpRes2 M β₁ grad_z D_hat_curr ζ_k = fun k ↦
      -(1 - β₁ ^ k)⁻¹ * ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_curr k) ζ_k⟫ := rfl

@[simp]
theorem diagOcpRes2_apply (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z : EuclideanSpace ℝ (Fin d)) (D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (ζ_k : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpRes2 M β₁ grad_z D_hat_curr ζ_k k =
      -(1 - β₁ ^ k)⁻¹ * ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_curr k) ζ_k⟫ := rfl

/-- Function-level unfolding of `diagOcpRes3`. -/
theorem diagOcpRes3_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z grad_x : EuclideanSpace ℝ (Fin d)) (D_hat_curr : Matrix (Fin d) (Fin d) ℝ) :
    diagOcpRes3 M β₁ grad_z grad_x D_hat_curr = fun k ↦
      -(1 - β₁ ^ k)⁻¹ * ⟪grad_z -
        grad_x, Matrix.toEuclideanLin (diagOcpGamma M D_hat_curr k) grad_x⟫ := rfl

@[simp]
theorem diagOcpRes3_apply (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z grad_x : EuclideanSpace ℝ (Fin d)) (D_hat_curr : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    diagOcpRes3 M β₁ grad_z grad_x D_hat_curr k =
      -(1 - β₁ ^ k)⁻¹ * ⟪grad_z -
        grad_x, Matrix.toEuclideanLin (diagOcpGamma M D_hat_curr k) grad_x⟫ := rfl

/-- Function-level unfolding of `diagOcpRes`. -/
theorem diagOcpRes_def (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z grad_x : EuclideanSpace ℝ (Fin d)) (D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (m_hat_prev ζ_k : EuclideanSpace ℝ (Fin d)) :
    diagOcpRes M β₁ grad_z grad_x D_hat_prev D_hat_curr m_hat_prev ζ_k = fun k ↦
      diagOcpRes1 M β₁ grad_z D_hat_prev D_hat_curr m_hat_prev k +
        diagOcpRes2 M β₁ grad_z D_hat_curr ζ_k k + diagOcpRes3 M β₁ grad_z grad_x D_hat_curr k :=
          rfl

@[simp]
theorem diagOcpRes_apply (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z grad_x : EuclideanSpace ℝ (Fin d)) (D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (m_hat_prev ζ_k : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpRes M β₁ grad_z grad_x D_hat_prev D_hat_curr m_hat_prev ζ_k k =
      diagOcpRes1 M β₁ grad_z D_hat_prev D_hat_curr m_hat_prev k +
        diagOcpRes2 M β₁ grad_z D_hat_curr ζ_k k + diagOcpRes3 M β₁ grad_z grad_x D_hat_curr k :=
          rfl

/-! ### Connection to `Optimization.splittingNewtonDir` -/

/-- Exact coordinate correspondence between `diagOcpDir (R + H)⁻¹ H` (`\eqref{eq15}`) and
`Optimization.splittingNewtonDir R H` when `R + H` is invertible. -/
theorem diagOcpDir_inv_add_eq_splittingNewtonDir {R H : Matrix (Fin d) (Fin d) ℝ}
    (hRH : IsUnit (R + H)) (g : EuclideanSpace ℝ (Fin d)) :
    ∀ l : ℕ, (diagOcpDir (R + H)⁻¹ H g l).ofLp = splittingNewtonDir R H g.ofLp l
  | 0 => by
    rw [diagOcpDir_zero, splittingNewtonDir_zero]
    rfl
  | l + 1 => by
    have ih := diagOcpDir_inv_add_eq_splittingNewtonDir hRH g l
    have hinv : (R + H)⁻¹ * (R + H) = 1 :=
      Matrix.nonsing_inv_mul (R + H) ((R + H).isUnit_iff_isUnit_det.mp hRH)
    have hstep : 1 - (R + H)⁻¹ * H = (R + H)⁻¹ * R := by
      have hsplit : (R + H)⁻¹ * R + (R + H)⁻¹ * H = 1 := by
        rw [← Matrix.mul_add, hinv]
      exact sub_eq_of_eq_add hsplit.symm
    rw [diagOcpDir_succ, splittingNewtonDir_succ]
    change (R + H)⁻¹ *ᵥ g.ofLp + (1 - (R + H)⁻¹ * H) *ᵥ (diagOcpDir (R + H)⁻¹ H g l).ofLp = _
    rw [ih, hstep, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Lifting `Optimization.splittingNewtonDir` into `EuclideanSpace` recovers `diagOcpDir` under
`R = M⁻¹ - H` for any invertible tunable matrix `M`. -/
theorem splittingNewtonDir_eq_ocpDir {M H : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) (g : EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    WithLp.toLp 2 (splittingNewtonDir (M⁻¹ - H) H g.ofLp l) = diagOcpDir M H g l := by
  have hsum : M⁻¹ - H + H = M⁻¹ := sub_add_cancel M⁻¹ H
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hinv_unit : IsUnit (M⁻¹ - H + H) := by
    rw [hsum, Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact hdet.ringInverse
  have hinv_eq : (M⁻¹ - H + H)⁻¹ = M := by
    rw [hsum, Matrix.nonsing_inv_nonsing_inv M hdet]
  ext i
  have hcoord := congrFun (diagOcpDir_inv_add_eq_splittingNewtonDir hinv_unit g l) i
  rw [hinv_eq] at hcoord
  exact hcoord.symm

/-! ### Closed-form preconditioner equivalence (Lemma 1) -/

private lemma toEuclideanLin_mul_apply' (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Expansion of the inner recurrence `diagOcpDir` (`\eqref{aeq3}`) as a partial Neumann series. -/
theorem diagOcpDir_eq_sum_pow (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat : EuclideanSpace ℝ (Fin d)) :
    ∀ l : ℕ, diagOcpDir M D_hat m_hat l =
      ∑ i ∈ Finset.range (l + 1),
        Matrix.toEuclideanLin ((1 - M * D_hat) ^ i * M) m_hat
  | 0 => by simp
  | l + 1 => by
    rw [diagOcpDir_succ, diagOcpDir_eq_sum_pow M D_hat m_hat l]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    rw [add_comm, map_sum _ _ (Finset.range (l + 1))]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (1 - M * D_hat) ^ (i + 1) * M =
        (1 - M * D_hat) * ((1 - M * D_hat) ^ i * M) := by
      rw [pow_succ', mul_assoc]
    rw [hmul, toEuclideanLin_mul_apply' (1 - M * D_hat) ((1 - M * D_hat) ^ i * M) m_hat,
      toEuclideanLin_mul_apply' ((1 - M * D_hat) ^ i) M m_hat]

/-- Contraction `‖1 - M * D_hat‖ < 1` implies invertibility of both `M` and `D_hat`. -/
theorem isUnit_of_norm_one_sub_mul_lt_one {M D_hat : Matrix (Fin d) (Fin d) ℝ}
    (h : ‖1 - M * D_hat‖ < 1) : IsUnit M ∧ IsUnit D_hat := by
  have h1sub : IsUnit (1 - (1 - M * D_hat)) := (Units.oneSub (1 - M * D_hat) h).isUnit
  have hMD : IsUnit (M * D_hat) := by rwa [sub_sub_cancel] at h1sub
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hMD
  exact ⟨(Matrix.isUnit_iff_isUnit_det M).mpr hMD.1, (Matrix.isUnit_iff_isUnit_det D_hat).mpr hMD.2⟩

/-- **Lemma 1 (`\label{lemma1}`, `\eqref{aeq2}`)**: whenever `‖1 - M * D_hat‖ < 1`, the inner loop
`diagOcpDir M D_hat m_hat l` equals `diagOcpGamma M D_hat l` applied to `m_hat`. -/
theorem diagOcpDir_eq_diagOcpGamma {M D_hat : Matrix (Fin d) (Fin d) ℝ}
    {m_hat : EuclideanSpace ℝ (Fin d)} {l : ℕ}
    (h : ‖1 - M * D_hat‖ < 1) :
    diagOcpDir M D_hat m_hat l = Matrix.toEuclideanLin (diagOcpGamma M D_hat l) m_hat := by
  obtain ⟨_, hD⟩ := isUnit_of_norm_one_sub_mul_lt_one h
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - M * D_hat
  have hgeom : (∑ i ∈ Finset.range (l + 1), A ^ i) * (1 - A) = 1 - A ^ (l + 1) := by
    induction l with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ, sub_add_sub_cancel]
  have h1A : 1 - A = M * D_hat := sub_sub_cancel 1 (M * D_hat)
  have hsumM : (∑ i ∈ Finset.range (l + 1), A ^ i) * M = (1 - A ^ (l + 1)) * D_hat⁻¹ := by
    calc
      (∑ i ∈ Finset.range (l + 1), A ^ i) * M
          = (∑ i ∈ Finset.range (l + 1), A ^ i) * (M * (D_hat * D_hat⁻¹)) := by
            rw [Matrix.mul_nonsing_inv D_hat (D_hat.isUnit_iff_isUnit_det.mp hD), mul_one]
      _ = ((∑ i ∈ Finset.range (l + 1), A ^ i) * (M * D_hat)) * D_hat⁻¹ := by
            simp only [mul_assoc]
      _ = (1 - A ^ (l + 1)) * D_hat⁻¹ := by rw [← h1A, hgeom]
  rw [diagOcpDir_eq_sum_pow]
  have hlin : (∑ i ∈ Finset.range (l + 1), Matrix.toEuclideanLin (A ^ i * M) m_hat) =
      Matrix.toEuclideanLin ((∑ i ∈ Finset.range (l + 1), A ^ i) * M) m_hat := by
    rw [Finset.sum_mul]
    induction Finset.range (l + 1) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, LinearMap.add_apply, ih]
  rw [hlin, hsumM, diagOcpGamma_apply]

/-- Closed-form step identity for `diagOcpTraj` (`\eqref{aeq2}`) under contraction. -/
theorem diagOcp_step_eq_closed_form {M : Matrix (Fin d) (Fin d) ℝ} {β₁ β₂ : ℝ}
    {x_init : EuclideanSpace ℝ (Fin d)} {g : ℕ → EuclideanSpace ℝ (Fin d)}
    {H : ℕ → Matrix (Fin d) (Fin d) ℝ} {k : ℕ}
    (h : ‖1 - M * diagOcpSecondMomentHat β₂ H (k + 1)‖ < 1) :
    diagOcpTraj M β₁ β₂ x_init g H (k + 2) =
      diagOcpTraj M β₁ β₂ x_init g H (k + 1) -
        Matrix.toEuclideanLin (diagOcpGamma M (diagOcpSecondMomentHat β₂ H (k + 1)) (k + 1))
          (diagOcpFirstMomentHat β₁ g (k + 1)) := by
  rw [diagOcpTraj_succ_succ, diagOcpDir_eq_diagOcpGamma h]

/-- Closed-form step identity for `tunableOcpStep` under contraction. -/
theorem tunableOcpStep_eq_closed_form {M : Matrix (Fin d) (Fin d) ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessF : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {k : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (h : ‖1 - M * hessF x‖ < 1) :
    tunableOcpStep M gradF hessF k x =
      x - Matrix.toEuclideanLin (diagOcpGamma M (hessF x) k) (gradF x) := by
  rw [tunableOcpStep_apply, diagOcpDir_eq_diagOcpGamma h]

/-! ### Hutchinson diagonal Hessian estimator and unbiasedness (`\eqref{eq20}`) -/

/-- The trace of `hutchinsonDiagEstimator` equals `ProbabilityTheory.hutchinsonSampleEst`. -/
theorem trace_hutchinsonDiagEstimator_eq_hutchinsonSampleEst {Ω : Type*}
    (H_exact ε : Matrix (Fin d) (Fin d) ℝ) (V : Fin numSamples → Fin d → Ω → ℝ) (ω : Ω) :
    (hutchinsonDiagEstimator H_exact ε (fun m i ↦ V m i ω)).trace =
      hutchinsonSampleEst (H_exact + ε) numSamples V ω := by
  rw [Matrix.trace, hutchinsonSampleEst_def]
  simp only [Matrix.diag_apply, hutchinsonDiagEstimator_apply_diag, hutchinsonSampleDiag_apply,
    Matrix.mulVec, dotProduct, hutchinsonEst_def, quadForm_def, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def matrixEntryCLM (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma integrable_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → Matrix (Fin d) (Fin d) ℝ} (h : ∀ i j : Fin d, Integrable (fun ω ↦ F ω i j) P) :
    Integrable F P := by
  classical
  have hsum : Integrable (fun ω ↦ ∑ i : Fin d, ∑ j : Fin d,
    F ω i j • Matrix.single i j (1 : ℝ)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (h i j).smul_const _
  convert hsum using 1
  ext ω i j
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

private lemma integral_matrix_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → Matrix (Fin d) (Fin d) ℝ} (hF : Integrable F P) (i j : Fin d) :
    (∫ ω, F ω ∂P) i j = ∫ ω, F ω i j ∂P :=
  ((matrixEntryCLM i j).integral_comp_comm hF).symm

private lemma integrable_and_integral_coord_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P)
    (hint : ∀ i, Integrable (X i) P) (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) (i j : Fin d) :
    Integrable (fun ω ↦ X i ω * X j ω) P ∧
      ∫ ω, X i ω * X j ω ∂P = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have hsq' : Integrable (fun ω ↦ X i ω * X i ω) P := by simpa [sq] using hsq i
    refine ⟨hsq', ?_⟩
    simpa [sq] using hvar i
  · have hij_ind : IndepFun (X i) (X j) P := hindep.indepFun hij
    refine ⟨hij_ind.integrable_mul (hint i) (hint j), ?_⟩
    rw [hij_ind.integral_fun_mul_eq_mul_integral (hint i).aestronglyMeasurable
      (hint j).aestronglyMeasurable, hmean i, zero_mul]
    simp [hij]

/-- Unbiasedness of `hutchinsonDiagEstimator` with deterministic matrix `ε`: its expectation equals
`Matrix.diagonal (fun i ↦ (H_exact + ε) i i)`. -/
theorem integral_hutchinsonDiagEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hm : 0 < numSamples) (H_exact ε : Matrix (Fin d) (Fin d) ℝ)
    {V : Fin numSamples → Fin d → Ω → ℝ}
    (hindep : ∀ m : Fin numSamples, iIndepFun (V m) P)
    (hint : ∀ m i, Integrable (V m i) P)
    (hsq : ∀ m i, Integrable (fun ω ↦ V m i ω ^ 2) P)
    (hmean : ∀ m i, ∫ ω, V m i ω ∂P = 0)
    (hvar : ∀ m i, ∫ ω, V m i ω ^ 2 ∂P = 1) :
    ∫ ω, hutchinsonDiagEstimator H_exact ε (fun m i ↦ V m i ω) ∂P =
      Matrix.diagonal fun i ↦ (H_exact + ε) i i := by
  have hint_prod : ∀ m i j, Integrable (fun ω ↦ V m i ω * V m j ω) P := fun m i j ↦
    (integrable_and_integral_coord_prod (hindep m) (hint m) (hsq m) (hmean m) (hvar m) i j).1
  have hint_diag : ∀ i : Fin d, Integrable (fun ω ↦
      (numSamples : ℝ)⁻¹ * ∑ m : Fin numSamples,
        hutchinsonSampleDiag H_exact ε (fun j ↦ V m j ω) i) P := by
    intro i
    have hint_sum : Integrable (fun ω ↦ ∑ m : Fin numSamples,
        hutchinsonSampleDiag H_exact ε (fun j ↦ V m j ω) i) P := by
      simp only [hutchinsonSampleDiag_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact integrable_finsetSum Finset.univ fun m _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ by
          simpa [mul_left_comm, mul_assoc] using (hint_prod m i j).const_mul ((H_exact + ε) i j)
    simpa using hint_sum.const_mul (numSamples : ℝ)⁻¹
  have hint_mat : Integrable (fun ω ↦ hutchinsonDiagEstimator H_exact ε (fun m i ↦ V m i ω)) P := by
    refine integrable_matrix_of_entries fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simpa using hint_diag i
    · simp [hij]
  ext i j
  rw [integral_matrix_entry hint_mat i j]
  by_cases hij : i = j
  · subst hij
    have hsum_m : ∀ m : Fin numSamples,
        Integrable (fun ω ↦ ∑ j : Fin d, V m i ω * ((H_exact + ε) i j * V m j ω)) P :=
      fun m ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
        simpa [mul_left_comm, mul_assoc] using (hint_prod m i j).const_mul ((H_exact + ε) i j)
    simp only [hutchinsonDiagEstimator_apply_diag, Matrix.diagonal_apply_eq,
      hutchinsonSampleDiag_apply, Matrix.mulVec, dotProduct]
    rw [integral_const_mul]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum Finset.univ fun m _ ↦ hsum_m m]
    have hterm : ∀ m : Fin numSamples,
        (∫ ω, ∑ j : Fin d, V m i ω * ((H_exact + ε) i j * V m j ω) ∂P) = (H_exact + ε) i i := by
      intro m
      rw [integral_finsetSum Finset.univ fun j _ ↦ by
        simpa [mul_left_comm, mul_assoc] using (hint_prod m i j).const_mul ((H_exact + ε) i j)]
      have hsummand : ∀ j : Fin d,
          (∫ ω, V m i ω * ((H_exact + ε) i j * V m j ω) ∂P) =
            if i = j then (H_exact + ε) i i else 0 := by
        intro j
        have hrew : (fun ω ↦ V m i ω * ((H_exact + ε) i j * V m j ω)) =
            fun ω ↦ (H_exact + ε) i j * (V m i ω * V m j ω) := by
          ext ω; ring
        rw [hrew, integral_const_mul,
          (integrable_and_integral_coord_prod (hindep m) (hint m) (hsq m) (hmean m) (hvar m) i j).2]
        split_ifs with h <;> simp [h]
      simp_rw [hsummand]
      simp
    simp_rw [hterm]
    have hN : (numSamples : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hN]
  · simp [hij]

/-- Unbiasedness of `hutchinsonDiagEstimator` with zero-mean random matrix noise `ε` independent
of `V`: `𝔼[hutchinsonDiagEstimator H_exact ε V] = diag(H_exact)`. -/
theorem integral_hutchinsonDiagEstimator_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hm : 0 < numSamples) (H_exact : Matrix (Fin d) (Fin d) ℝ)
    {ε : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Fin numSamples → Fin d → Ω → ℝ}
    (hindep_εV : IndepFun ε (fun ω m i ↦ V m i ω) P)
    (hε_int : Integrable ε P) (hε_mean : ∫ ω, ε ω ∂P = 0)
    (hindep : ∀ m : Fin numSamples, iIndepFun (V m) P)
    (hint : ∀ m i, Integrable (V m i) P)
    (hsq : ∀ m i, Integrable (fun ω ↦ V m i ω ^ 2) P)
    (hmean : ∀ m i, ∫ ω, V m i ω ∂P = 0)
    (hvar : ∀ m i, ∫ ω, V m i ω ^ 2 ∂P = 1) :
    ∫ ω, hutchinsonDiagEstimator H_exact (ε ω) (fun m i ↦ V m i ω) ∂P =
      Matrix.diagonal fun i ↦ H_exact i i := by
  have hint_prod : ∀ m i j, Integrable (fun ω ↦ V m i ω * V m j ω) P := fun m i j ↦
    (integrable_and_integral_coord_prod (hindep m) (hint m) (hsq m) (hmean m) (hvar m) i j).1
  have hint_ε : ∀ i j, Integrable (fun ω ↦ ε ω i j) P := fun i j ↦
    (matrixEntryCLM i j).integrable_comp hε_int
  have hindep_entry : ∀ (m : Fin numSamples) (i j : Fin d),
      IndepFun (fun ω ↦ ε ω i j) (fun ω ↦ V m i ω * V m j ω) P := by
    intro m i j
    have h1 : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j) :=
      (matrixEntryCLM i j).measurable
    have hm_eval : Measurable (fun v : Fin numSamples → Fin d → ℝ ↦ v m) :=
      measurable_pi_apply m
    have h2 : Measurable (fun v : Fin numSamples → Fin d → ℝ ↦ v m i * v m j) :=
      ((measurable_pi_apply i).comp hm_eval).mul ((measurable_pi_apply j).comp hm_eval)
    exact hindep_εV.comp h1 h2
  have hint_εV : ∀ m i j, Integrable (fun ω ↦ ε ω i j * (V m i ω * V m j ω)) P := fun m i j ↦
    (hindep_entry m i j).integrable_mul (hint_ε i j) (hint_prod m i j)
  have hint_term : ∀ m i j,
      Integrable (fun ω ↦ V m i ω * ((H_exact + ε ω) i j * V m j ω)) P := by
    intro m i j
    have hrew : (fun ω ↦ V m i ω * ((H_exact + ε ω) i j * V m j ω)) =
        fun ω ↦ H_exact i j * (V m i ω * V m j ω) + ε ω i j * (V m i ω * V m j ω) := by
      ext ω; simp [Matrix.add_apply]; ring
    rw [hrew]
    exact ((hint_prod m i j).const_mul _).add (hint_εV m i j)
  have hint_mat : Integrable
      (fun ω ↦ hutchinsonDiagEstimator H_exact (ε ω) (fun m i ↦ V m i ω)) P := by
    refine integrable_matrix_of_entries fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hint_sum : Integrable (fun ω ↦ ∑ m : Fin numSamples,
          hutchinsonSampleDiag H_exact (ε ω) (fun j ↦ V m j ω) i) P := by
        simp only [hutchinsonSampleDiag_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact integrable_finsetSum Finset.univ fun m _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_term m i j
      simpa using hint_sum.const_mul (numSamples : ℝ)⁻¹
    · simp [hij]
  ext i j
  rw [integral_matrix_entry hint_mat i j]
  by_cases hij : i = j
  · subst hij
    have hsum_m : ∀ m : Fin numSamples,
        Integrable (fun ω ↦ ∑ j : Fin d, V m i ω * ((H_exact + ε ω) i j * V m j ω)) P :=
      fun m ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_term m i j
    simp only [hutchinsonDiagEstimator_apply_diag, Matrix.diagonal_apply_eq,
      hutchinsonSampleDiag_apply, Matrix.mulVec, dotProduct]
    rw [integral_const_mul]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum Finset.univ fun m _ ↦ hsum_m m]
    have hterm : ∀ m : Fin numSamples,
        (∫ ω, ∑ j : Fin d, V m i ω * ((H_exact + ε ω) i j * V m j ω) ∂P) = H_exact i i := by
      intro m
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term m i j]
      have hsummand : ∀ j : Fin d,
          (∫ ω, V m i ω * ((H_exact + ε ω) i j * V m j ω) ∂P) =
            if i = j then H_exact i i else 0 := by
        intro j
        have hrew : (fun ω ↦ V m i ω * ((H_exact + ε ω) i j * V m j ω)) =
            fun ω ↦ H_exact i j * (V m i ω * V m j ω) + ε ω i j * (V m i ω * V m j ω) := by
          ext ω; simp [Matrix.add_apply]; ring
        rw [hrew, integral_add ((hint_prod m i j).const_mul _) (hint_εV m i j),
          integral_const_mul,
          (hindep_entry m i j).integral_fun_mul_eq_mul_integral
            (hint_ε i j).aestronglyMeasurable (hint_prod m i j).aestronglyMeasurable,
          ← integral_matrix_entry hε_int i j, hε_mean, Matrix.zero_apply, zero_mul, add_zero,
          (integrable_and_integral_coord_prod (hindep m) (hint m) (hsq m) (hmean m) (hvar m) i j).2]
        split_ifs with h <;> simp [h]
      simp_rw [hsummand]
      simp
    simp_rw [hterm]
    simp [hm.ne']
  · simp [hij]

/-! ### Diagonal clipping Loewner bounds (`Algorithm 1`, `(A4)`) -/

/-- Entrywise lower clipping at `μ` enforces `μ I ≼ clipDiagLower μ H`. -/
theorem posSemidef_clipDiagLower_sub {μ : ℝ} (H : Matrix (Fin d) (Fin d) ℝ) :
    (clipDiagLower μ H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have heq : clipDiagLower μ H - μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal fun i ↦ max (H i i) μ - μ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [heq]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (le_max_right _ _)

/-- If `μ ≤ G_d` and `H i i ≤ G_d` for all `i`, then `clipDiagLower μ H ≼ G_d I`. -/
theorem posSemidef_sub_clipDiagLower {μ G_d : ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hμG : μ ≤ G_d) (hH : ∀ i : Fin d, H i i ≤ G_d) :
    (G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - clipDiagLower μ H).PosSemidef := by
  have heq : G_d • (1 : Matrix (Fin d) (Fin d) ℝ) - clipDiagLower μ H =
      Matrix.diagonal fun i ↦ G_d - max (H i i) μ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [heq]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (max_le (hH i) hμG)

/-! ### Exponential moving average sums and first-moment norm bounds -/

/-- Closed-form geometric sum for the first-moment EMA `diagOcpFirstMoment` (`\eqref{eq18}`). -/
theorem diagOcpFirstMoment_eq_sum (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, diagOcpFirstMoment β₁ g k =
      ∑ j ∈ Finset.range k, ((1 - β₁) * β₁ ^ (k - 1 - j)) • g (j + 1)
  | 0 => by simp
  | k + 1 => by
    rw [diagOcpFirstMoment_succ, diagOcpFirstMoment_eq_sum β₁ g k, Finset.sum_range_succ,
      Finset.smul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hexp : k - j = (k - 1 - j) + 1 := by omega
    rw [smul_smul, hexp, pow_succ', ← mul_assoc, mul_left_comm, mul_assoc]

/-- Closed-form geometric sum for the second-moment EMA `diagOcpSecondMoment` (`\eqref{eq18}`). -/
theorem diagOcpSecondMoment_eq_sum (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ, diagOcpSecondMoment β₂ H k =
      ∑ j ∈ Finset.range k, ((1 - β₂) * β₂ ^ (k - 1 - j)) • H (j + 1)
  | 0 => by simp
  | k + 1 => by
    rw [diagOcpSecondMoment_succ, diagOcpSecondMoment_eq_sum β₂ H k, Finset.sum_range_succ,
      Finset.smul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hexp : k - j = (k - 1 - j) + 1 := by omega
    rw [smul_smul, hexp, pow_succ', ← mul_assoc, mul_left_comm, mul_assoc]

/-- Positivity of `1 - β ^ k` for `0 ≤ β < 1` and `1 ≤ k`. -/
theorem one_sub_pow_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - β ^ k :=
  sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (by omega))

/-- Telescoping geometric identity `(1 - β) * ∑_{j < k} β^j = 1 - β^k`. -/
theorem one_sub_mul_sum_pow_eq (β : ℝ) :
    ∀ k : ℕ, (1 - β) * ∑ j ∈ Finset.range k, β ^ j = 1 - β ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_sum_pow_eq β k, pow_succ']
    ring

private lemma norm_diagOcpFirstMoment_le_one_sub_pow {β₁ H_g : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (_hHg : 0 ≤ H_g)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖g j‖ ≤ H_g) :
    ‖diagOcpFirstMoment β₁ g k‖ ≤ (1 - β₁ ^ k) * H_g := by
  rw [diagOcpFirstMoment_eq_sum]
  have h1m : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁₁.le
  calc
    ‖∑ j ∈ Finset.range k, ((1 - β₁) * β₁ ^ (k - 1 - j)) • g (j + 1)‖
        ≤ ∑ j ∈ Finset.range k, ‖((1 - β₁) * β₁ ^ (k - 1 - j)) • g (j + 1)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range k, ((1 - β₁) * β₁ ^ (k - 1 - j)) * H_g := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hw : 0 ≤ (1 - β₁) * β₁ ^ (k - 1 - j) := mul_nonneg h1m (pow_nonneg hβ₁₀ _)
          rw [norm_smul, Real.norm_of_nonneg hw]
          exact mul_le_mul_of_nonneg_left (hg (j + 1) (by omega) (by omega)) hw
    _ = ((1 - β₁) * ∑ j ∈ Finset.range k, β₁ ^ (k - 1 - j)) * H_g := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ((1 - β₁) * ∑ j ∈ Finset.range k, β₁ ^ j) * H_g := by
          rw [Finset.sum_range_reflect (fun j ↦ β₁ ^ j) k]
    _ = (1 - β₁ ^ k) * H_g := by rw [one_sub_mul_sum_pow_eq]

/-- Uniform norm bound `‖m_k‖ ≤ H_g` when `‖g_j‖ ≤ H_g` for `1 ≤ j ≤ k`. -/
theorem norm_diagOcpFirstMoment_le {β₁ H_g : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hHg : 0 ≤ H_g)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖g j‖ ≤ H_g) :
    ‖diagOcpFirstMoment β₁ g k‖ ≤ H_g := by
  refine (norm_diagOcpFirstMoment_le_one_sub_pow hβ₁₀ hβ₁₁ hHg g k hg).trans ?_
  have h1 : 1 - β₁ ^ k ≤ 1 := by linarith [pow_nonneg hβ₁₀ k]
  nlinarith

/-- Sharp uniform norm bound `‖\hat{m}_k‖ ≤ H_g` for `1 ≤ k`. -/
theorem norm_diagOcpFirstMomentHat_le {β₁ H_g : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hHg : 0 ≤ H_g)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖g j‖ ≤ H_g) :
    ‖diagOcpFirstMomentHat β₁ g k‖ ≤ H_g := by
  rcases k with _ | m; · omega
  have hpos : 0 < 1 - β₁ ^ (m + 1) := one_sub_pow_pos hβ₁₀ hβ₁₁ hk
  rw [diagOcpFirstMomentHat_succ_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc
    (1 - β₁ ^ (m + 1))⁻¹ * ‖diagOcpFirstMoment β₁ g (m + 1)‖
        ≤ (1 - β₁ ^ (m + 1))⁻¹ * ((1 - β₁ ^ (m + 1)) * H_g) :=
          mul_le_mul_of_nonneg_left
            (norm_diagOcpFirstMoment_le_one_sub_pow hβ₁₀ hβ₁₁ hHg g (m + 1) hg)
            (inv_nonneg.mpr hpos.le)
    _ = H_g := inv_mul_cancel_left₀ hpos.ne' H_g

/-- Appendix A.5 bound `‖\hat{m}_k‖ ≤ H_g / (1 - β₁)` for `1 ≤ k`. -/
theorem norm_diagOcpFirstMomentHat_le_div {β₁ H_g : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hHg : 0 ≤ H_g)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖g j‖ ≤ H_g) :
    ‖diagOcpFirstMomentHat β₁ g k‖ ≤ H_g / (1 - β₁) := by
  refine (norm_diagOcpFirstMomentHat_le hβ₁₀ hβ₁₁ hHg g hk hg).trans ?_
  have h1m : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1m_le : 1 - β₁ ≤ 1 := by linarith
  exact (le_div_iff₀ h1m).mpr (mul_le_of_le_one_right hHg h1m_le)

/-! ### Closed-loop feedback, trajectory equivalence, and Algorithm 1 -/

private lemma diagOcpFeedback_congr_aux (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle₁ gradOracle₂ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle₁ hessOracle₂ : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ,
      ((∀ j : ℕ, 1 ≤ j → j < k →
          gradOracle₁ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1 =
            gradOracle₂ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1) →
        (∀ j : ℕ, 1 ≤ j → j < k →
          hessOracle₁ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1 =
            hessOracle₂ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1) →
        (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ k).1 =
          (diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ k).1) ∧
      ((∀ j : ℕ, 1 ≤ j → j ≤ k →
          gradOracle₁ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1 =
            gradOracle₂ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1) →
        (∀ j : ℕ, 1 ≤ j → j ≤ k →
          hessOracle₁ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1 =
            hessOracle₂ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1) →
        diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ k =
          diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ k)
  | 0 => ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | 1 => ⟨fun _ _ ↦ rfl, fun hgrad hhess ↦ by
      have hg1 : gradOracle₁ 1 x_init = gradOracle₂ 1 x_init := hgrad 1 le_rfl le_rfl
      have hh1 : hessOracle₁ 1 x_init = hessOracle₂ 1 x_init := hhess 1 le_rfl le_rfl
      ext <;> simp [hg1, hh1]⟩
  | m + 2 => by
    have ih := diagOcpFeedback_congr_aux M β₁ β₂ x_init gradOracle₁ gradOracle₂
      hessOracle₁ hessOracle₂ (m + 1)
    have hfst :
        (∀ j : ℕ, 1 ≤ j → j < m + 2 →
          gradOracle₁ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1 =
            gradOracle₂ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1) →
        (∀ j : ℕ, 1 ≤ j → j < m + 2 →
          hessOracle₁ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1 =
            hessOracle₂ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1) →
        (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ (m + 2)).1 =
          (diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ (m + 2)).1 := by
      intro hgrad hhess
      have hprev := ih.2 (fun j hj1 hjm ↦ hgrad j hj1 (by omega))
        (fun j hj1 hjm ↦ hhess j hj1 (by omega))
      simp only [diagOcpFeedback_succ_succ, hprev]
    refine ⟨hfst, fun hgrad hhess ↦ ?_⟩
    have hprev := ih.2 (fun j hj1 hjm ↦ hgrad j hj1 (by omega))
      (fun j hj1 hjm ↦ hhess j hj1 (by omega))
    have hx : (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ (m + 2)).1 =
        (diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ (m + 2)).1 :=
      hfst (fun j hj1 hjm ↦ hgrad j hj1 (by omega))
        (fun j hj1 hjm ↦ hhess j hj1 (by omega))
    have hg_curr :
        gradOracle₁ (m + 2) (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ (m + 2)).1 =
          gradOracle₂ (m + 2) (diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ (m + 2)).1 :=
      (hgrad (m + 2) (by omega) le_rfl).trans (congrArg (gradOracle₂ (m + 2)) hx)
    have hh_curr :
        hessOracle₁ (m + 2) (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ (m + 2)).1 =
          hessOracle₂ (m + 2) (diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ (m + 2)).1 :=
      (hhess (m + 2) (by omega) le_rfl).trans (congrArg (hessOracle₂ (m + 2)) hx)
    change (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ (m + 2)).1 =
      (diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ (m + 2)).1 at hx
    have hpair :
        diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ (m + 2) =
          let prev := diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ (m + 1)
          let x_next := (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ (m + 2)).1
          (x_next, β₁ • prev.2.1 + (1 - β₁) • gradOracle₁ (m + 2) x_next,
            β₂ • prev.2.2 + (1 - β₂) • hessOracle₁ (m + 2) x_next) := rfl
    have hpair2 :
        diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ (m + 2) =
          let prev := diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ (m + 1)
          let x_next := (diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ (m + 2)).1
          (x_next, β₁ • prev.2.1 + (1 - β₁) • gradOracle₂ (m + 2) x_next,
            β₂ • prev.2.2 + (1 - β₂) • hessOracle₂ (m + 2) x_next) := rfl
    rw [hpair, hpair2]
    dsimp only
    rw [hg_curr, hh_curr, hx, hprev]

/-- Causal congruence: `x_k` in `diagOcpFeedback` depends only on oracle evaluations at steps
`1 ≤ j < k`. -/
theorem diagOcpFeedback_fst_congr (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    {gradOracle₁ gradOracle₂ : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessOracle₁ hessOracle₂ : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {k : ℕ}
    (hgrad : ∀ j : ℕ, 1 ≤ j → j < k →
      gradOracle₁ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1 =
        gradOracle₂ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1)
    (hhess : ∀ j : ℕ, 1 ≤ j → j < k →
      hessOracle₁ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1 =
        hessOracle₂ j (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ j).1) :
    (diagOcpFeedback M β₁ β₂ x_init gradOracle₁ hessOracle₁ k).1 =
      (diagOcpFeedback M β₁ β₂ x_init gradOracle₂ hessOracle₂ k).1 :=
  (diagOcpFeedback_congr_aux M β₁ β₂ x_init gradOracle₁ gradOracle₂
    hessOracle₁ hessOracle₂ k).1 hgrad hhess

private lemma diagOcpFeedback_eq_traj_triple (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ,
      let g := fun j ↦ gradOracle j (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle j).1
      let H := fun j ↦ hessOracle j (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle j).1
      diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle k =
        (diagOcpTraj M β₁ β₂ x_init g H k,
         diagOcpFirstMoment β₁ g k,
         diagOcpSecondMoment β₂ H k)
  | 0 => rfl
  | 1 => by simp
  | k + 2 => by
    have ih := diagOcpFeedback_eq_traj_triple M β₁ β₂ x_init gradOracle hessOracle (k + 1)
    set g : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ gradOracle j (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle j).1
    set H : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      fun j ↦ hessOracle j (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle j).1
    change diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 1) =
      (diagOcpTraj M β₁ β₂ x_init g H (k + 1),
       diagOcpFirstMoment β₁ g (k + 1),
       diagOcpSecondMoment β₂ H (k + 1)) at ih
    have hx : (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 2)).1 =
        diagOcpTraj M β₁ β₂ x_init g H (k + 2) := by
      rw [diagOcpFeedback_succ_succ]
      dsimp only
      rw [ih]
      simp only [diagOcpWeightDecayStep_apply, zero_mul, sub_zero, one_smul,
        diagOcpTraj_succ_succ, diagOcpFirstMomentHat_succ_eq, diagOcpSecondMomentHat_succ]
    have hg_eq : gradOracle (k + 2)
        (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 2)).1 = g (k + 2) := rfl
    have hH_eq : hessOracle (k + 2)
        (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 2)).1 = H (k + 2) := rfl
    have hpair : diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 2) =
        let prev := diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 1)
        let x_next := (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle (k + 2)).1
        (x_next, β₁ • prev.2.1 + (1 - β₁) • gradOracle (k + 2) x_next,
          β₂ • prev.2.2 + (1 - β₂) • hessOracle (k + 2) x_next) := rfl
    rw [hpair]
    dsimp only
    rw [hg_eq, hH_eq, hx, ih]
    dsimp only
    rw [← diagOcpFirstMoment_succ, ← diagOcpSecondMoment_succ]

/-- Closed-loop `diagOcpFeedback` coincides with open-loop `diagOcpTraj` driven by the realized
gradient and Hessian streams along the trajectory. -/
theorem diagOcpFeedback_traj_eq (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle k).1 =
      diagOcpTraj M β₁ β₂ x_init
        (fun j ↦ gradOracle j (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle j).1)
        (fun j ↦ hessOracle j (diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle j).1) k :=
  congrArg Prod.fst (diagOcpFeedback_eq_traj_triple M β₁ β₂ x_init gradOracle hessOracle k)

@[simp]
theorem diagOcpWeightDecayFeedback_zero (α lam : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpWeightDecayFeedback α lam M β₁ β₂ x_init gradOracle hessOracle 0 =
      (x_init, 0, 0) := rfl

@[simp]
theorem diagOcpWeightDecayFeedback_one (α lam : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpWeightDecayFeedback α lam M β₁ β₂ x_init gradOracle hessOracle 1 =
      (x_init, (1 - β₁) • gradOracle 1 x_init, (1 - β₂) • hessOracle 1 x_init) := rfl

@[simp]
theorem diagOcpWeightDecayFeedback_succ_succ (α lam : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    diagOcpWeightDecayFeedback α lam M β₁ β₂ x_init gradOracle hessOracle (k + 2) =
      let prev := diagOcpWeightDecayFeedback α lam M β₁ β₂ x_init gradOracle hessOracle (k + 1)
      let x_next := diagOcpWeightDecayStep α lam M ((1 - β₂ ^ (k + 1))⁻¹ • prev.2.2)
        ((1 - β₁ ^ (k + 1))⁻¹ • prev.2.1) prev.1 (k + 1)
      (x_next, β₁ • prev.2.1 + (1 - β₁) • gradOracle (k + 2) x_next,
        β₂ • prev.2.2 + (1 - β₂) • hessOracle (k + 2) x_next) := rfl

private lemma diagOcpWeightDecayFeedback_zero_lam (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ,
      diagOcpWeightDecayFeedback α 0 M β₁ β₂ x_init gradOracle hessOracle k =
        diagOcpFeedback M β₁ β₂ x_init gradOracle hessOracle k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := diagOcpWeightDecayFeedback_zero_lam α M β₁ β₂ x_init gradOracle hessOracle (k + 1)
    rw [diagOcpWeightDecayFeedback_succ_succ, diagOcpFeedback_succ_succ, ih]
    simp only [diagOcpWeightDecayStep_apply, mul_zero, sub_zero]

/-- Setting weight decay `λ = 0` in `diagOcpAlg1` reduces exactly to `diagOcpFeedback` with
`M = α I` and lower-clipped Hessian oracle. -/
theorem diagOcpAlg1_zero_weightDecay_eq_feedback (α μ β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessRawOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (T : ℕ) :
    diagOcpAlg1 α 0 μ β₁ β₂ x_init gradOracle hessRawOracle T =
      (diagOcpFeedback (α • 1) β₁ β₂ x_init gradOracle
        (fun j x ↦ clipDiagLower μ (hessRawOracle j x)) T).1 :=
  congrArg Prod.fst (diagOcpWeightDecayFeedback_zero_lam α (α • 1) β₁ β₂ x_init gradOracle
    (fun j x ↦ clipDiagLower μ (hessRawOracle j x)) T)

/-! ### Auxiliary momentum sequence and inner-product decomposition -/

/-- Initialization identity `z_1 = x_init` for the auxiliary momentum sequence (`\eqref{aeq4}`). -/
theorem diagOcpAux_one (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) 1 = x_init := by
  simp

/-- **Equation `\eqref{aeq4}`**: one-step difference `z_{k+1} - z_k` of the auxiliary sequence along
`diagOcpTraj` under local contraction. -/
theorem diagOcpAux_succ_sub {M : Matrix (Fin d) (Fin d) ℝ} {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 1) (x_init : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {k : ℕ} (hk : 1 ≤ k)
    (hnorm : ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖1 - M * diagOcpSecondMomentHat β₂ H j‖ < 1) :
    diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) (k + 1) -
      diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) k =
      -(1 - β₁)⁻¹ • Matrix.toEuclideanLin
        (diagOcpGamma M (diagOcpSecondMomentHat β₂ H k) k)
        (diagOcpFirstMomentHat β₁ g k) +
      (β₁ / (1 - β₁)) • Matrix.toEuclideanLin
        (diagOcpGamma M (diagOcpSecondMomentHat β₂ H (k - 1)) (k - 1))
        (diagOcpFirstMomentHat β₁ g (k - 1)) := by
  have h1m : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  set x := diagOcpTraj M β₁ β₂ x_init g H
  set step_curr := Matrix.toEuclideanLin
    (diagOcpGamma M (diagOcpSecondMomentHat β₂ H k) k) (diagOcpFirstMomentHat β₁ g k)
  set step_prev := Matrix.toEuclideanLin
    (diagOcpGamma M (diagOcpSecondMomentHat β₂ H (k - 1)) (k - 1))
    (diagOcpFirstMomentHat β₁ g (k - 1))
  have hx_succ : x (k + 1) - x k = -step_curr := by
    rcases k with _ | m; · omega
    simp only [x, diagOcpTraj_succ_succ, diagOcpDir_eq_diagOcpGamma (hnorm (m + 1) hk le_rfl),
      step_curr, sub_sub_cancel_left]
  have hx_prev : x k - x (k - 1) = -step_prev := by
    rcases k with _ | m; · omega
    rcases m with _ | n
    · simp [x, step_prev]
    · simp only [x, Nat.add_sub_cancel, diagOcpTraj_succ_succ,
        diagOcpDir_eq_diagOcpGamma (hnorm (n + 1) (by omega) (by omega)), step_prev,
        sub_sub_cancel_left]
  have hcoeff : (1 : ℝ) + β₁ / (1 - β₁) = (1 - β₁)⁻¹ := by
    field_simp [h1m]
    ring
  calc
    diagOcpAux β₁ x (k + 1) - diagOcpAux β₁ x k
        = (x (k + 1) - x k) + (β₁ / (1 - β₁)) • ((x (k + 1) - x k) - (x k - x (k - 1))) := by
          simp only [diagOcpAux_apply, Nat.add_sub_cancel]; module
    _ = -step_curr + (β₁ / (1 - β₁)) • (-step_curr - -step_prev) := by rw [hx_succ, hx_prev]
    _ = -((1 : ℝ) + β₁ / (1 - β₁)) • step_curr + (β₁ / (1 - β₁)) • step_prev := by module
    _ = -(1 - β₁)⁻¹ • step_curr + (β₁ / (1 - β₁)) • step_prev := by rw [hcoeff]

/-- **Equation `\eqref{aeq6}`**: recurrence relation for the bias-corrected first moment
`\hat{m}_{k+1}` in terms of `\hat{m}_k` and `g(k + 1)`. -/
theorem diagOcpFirstMomentHat_succ {β₁ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    diagOcpFirstMomentHat β₁ g (k + 1) =
      ((β₁ * (1 - β₁ ^ k)) / (1 - β₁ ^ (k + 1))) • diagOcpFirstMomentHat β₁ g k +
        ((1 - β₁) / (1 - β₁ ^ (k + 1))) • g (k + 1) := by
  have hprev : (1 - β₁ ^ k) • diagOcpFirstMomentHat β₁ g k = diagOcpFirstMoment β₁ g k := by
    rcases k with _ | m
    · simp
    · have hden : 1 - β₁ ^ (m + 1) ≠ 0 := (one_sub_pow_pos hβ₁₀ hβ₁₁ (Nat.succ_pos m)).ne'
      rw [diagOcpFirstMomentHat_succ_eq, smul_smul, mul_inv_cancel₀ hden, one_smul]
  rw [diagOcpFirstMomentHat_succ_eq, diagOcpFirstMoment_succ, ← hprev, smul_add, smul_smul,
    smul_smul, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- **Equation `\eqref{aeq7}`**: inner product expansion of `⟪grad_z, Γ_{k+1} \hat{m}_{k+1}⟫`. -/
theorem inner_grad_diagOcpGamma_firstMomentHat
    (M D_hat_next : Matrix (Fin d) (Fin d) ℝ) {β₁ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (g : ℕ → EuclideanSpace ℝ (Fin d))
    (grad_z grad_x ζ_next : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hg : g (k + 1) = stochasticGrad grad_x ζ_next) :
    ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_next (k + 1))
        (diagOcpFirstMomentHat β₁ g (k + 1))⟫ =
      ((β₁ * (1 - β₁ ^ k)) / (1 - β₁ ^ (k + 1))) *
        ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_next (k + 1))
          (diagOcpFirstMomentHat β₁ g k)⟫ +
      ((1 - β₁) / (1 - β₁ ^ (k + 1))) *
        (⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_next (k + 1)) grad_x⟫ +
         ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_next (k + 1)) ζ_next⟫) := by
  rw [diagOcpFirstMomentHat_succ hβ₁₀ hβ₁₁ g k, hg, stochasticGrad_apply]
  simp only [map_add, map_smul, inner_add_right, inner_smul_right]

/-- **Equation `\eqref{aeq8}`**: exact algebraic decomposition of
`⟪grad_z, z_{k+1} - z_k⟫` into the main preconditioned descent term plus the three-part
residual `diagOcpRes`. -/
theorem inner_grad_diagOcpAux_sub_eq {M : Matrix (Fin d) (Fin d) ℝ} {β₁ β₂ : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (x_init : EuclideanSpace ℝ (Fin d))
    (grad_z grad_x ζ_k : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hg : g k = stochasticGrad grad_x ζ_k)
    (hnorm : ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖1 - M * diagOcpSecondMomentHat β₂ H j‖ < 1) :
    ⟪grad_z, diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) (k + 1) -
        diagOcpAux β₁ (diagOcpTraj M β₁ β₂ x_init g H) k⟫ =
      -(1 - β₁ ^ k)⁻¹ *
        ⟪grad_x, Matrix.toEuclideanLin
          (diagOcpGamma M (diagOcpSecondMomentHat β₂ H k) k) grad_x⟫ +
      diagOcpRes M β₁ grad_z grad_x
        (diagOcpSecondMomentHat β₂ H (k - 1))
        (diagOcpSecondMomentHat β₂ H k)
        (diagOcpFirstMomentHat β₁ g (k - 1)) ζ_k k := by
  have h1m : 1 - β₁ ≠ 0 := (sub_pos.mpr hβ₁₁).ne'
  set D_hat := diagOcpSecondMomentHat β₂ H
  set m_hat := diagOcpFirstMomentHat β₁ g
  have hdiff := diagOcpAux_succ_sub hβ₁₁.ne x_init g H hk hnorm
  have hinner_m : ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) (m_hat k)⟫ =
      ((β₁ * (1 - β₁ ^ (k - 1))) / (1 - β₁ ^ k)) *
        ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) (m_hat (k - 1))⟫ +
      ((1 - β₁) / (1 - β₁ ^ k)) *
        (⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) grad_x⟫ +
         ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) ζ_k⟫) := by
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    have h := inner_grad_diagOcpGamma_firstMomentHat M (D_hat k) hβ₁₀ hβ₁₁ g
      grad_z grad_x ζ_k (k - 1) (by simpa [hk_eq] using hg)
    simpa [hk_eq] using h
  have hsplit_x : ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) grad_x⟫ =
      ⟪grad_x, Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) grad_x⟫ +
        ⟪grad_z - grad_x, Matrix.toEuclideanLin (diagOcpGamma M (D_hat k) k) grad_x⟫ := by
    rw [inner_sub_left]; ring
  rw [hdiff, inner_add_right, inner_smul_right, inner_smul_right, hinner_m, hsplit_x]
  simp only [diagOcpRes_apply, diagOcpRes1_apply, diagOcpRes2_apply, diagOcpRes3_apply,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right]
  field_simp [h1m]
  ring

end Papers.arxiv_2511_04232
