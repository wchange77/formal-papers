module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Brüggemann and Robert R. Bitmead, "Exponential convergence of recursive least squares with
forgetting factor for multiple-output systems", arXiv:2003.07334,
https://arxiv.org/abs/2003.07334v1. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Order

/-!
# Recursive Least Squares with Forgetting Factor Definitions (`arXiv:2003.07334`)

Core definitions and equational API for the multiple-output recursive least squares with
forgetting factor (RLSFF) algorithm, weighted least-squares cost objectives, and persistence of
excitation conditions on matrix regressor sequences in `Matrix`.

## Main declarations

* `rlsOutput`: true linear regression output $y_{k+1} = \psi_k^T \theta$.
* `rlsGainDenomStep`, `rlsGainDenom`: single-step and trajectory gain denominator
  matrices $D_k = \lambda T + \psi_k^T P_{k-1} \psi_k$.
* `rlsCovStep`, `rlsCovPrev`, `rlsCov`: recursive covariance step, shifted
  covariance trajectory $P_{k-1}$, and covariance trajectory $P_k$.
* `rlsEstimate`, `rlsError`: RLSFF parameter estimate $\hat\theta_k$ and estimation
  error $\tilde\theta_k = \theta - \hat\theta_k$.
* `rlsWeightedCost`, `rlsRegWeightedCost`: exponentially weighted quadratic output
  cost and $P_{-1}$-regularized finite-horizon cost.
* `IsPersistentlyExcitingWith`, `IsPersistentlyExciting`,
  `IsPersistentlyExcitingLiteral`: uniform and literal persistence of excitation predicates.

## Source correspondence

From `autosam.tex` (`arXiv:2003.07334v1`):

* : `rlsOutput`.
* : `rlsGainDenomStep`, `rlsGainDenom`,
  `rlsEstimate`.
* , : `rlsCovStep`, `rlsCovPrev`,
  `rlsCov`.
* : `IsPersistentlyExcitingWith`, `IsPersistentlyExciting`,
  `IsPersistentlyExcitingLiteral`.
* : `rlsWeightedCost`, `rlsRegWeightedCost`.
* : `rlsError`.

## Formalization Notes

* In , the literal quantifier order
  $\exists S,\ \forall j,\ \exists \alpha > 0,\ \exists \beta > 0$
  (`IsPersistentlyExcitingLiteral`) allows $\alpha$ and $\beta$ to depend on $j$, whereas
  the uniform condition $\exists S,\ \exists \alpha > 0,\ \exists \beta > 0,\ \forall j$
  (`IsPersistentlyExciting`) is needed for the uniform covariance lower bound and
  exponential convergence rate in .
* In , the unregularized objective (`rlsWeightedCost`) omits the
  initial-covariance prior term $\lambda^k (\vartheta - \hat\theta_0)^T P_{-1}^{-1}
  (\vartheta - \hat\theta_0)$ minimized at finite $k$ (`rlsRegWeightedCost`).
-/

public section

namespace Papers.arxiv_2003_07334

open Matrix

section OutputAndGainStep

variable {m n : Type*} [Fintype m]

/-- True linear-regression output $y_{k+1} = \psi_k^T \theta$ at time index `k`. -/
def rlsOutput (ψ : ℕ → Matrix m n ℝ) (θ : m → ℝ) (k : ℕ) : n → ℝ :=
  (ψ k)ᵀ *ᵥ θ

lemma rlsOutput_def (ψ : ℕ → Matrix m n ℝ) (θ : m → ℝ) :
    rlsOutput ψ θ = fun k ↦ (ψ k)ᵀ *ᵥ θ := by rfl

@[simp, grind =]
lemma rlsOutput_apply (ψ : ℕ → Matrix m n ℝ) (θ : m → ℝ) (k : ℕ) :
    rlsOutput ψ θ k = (ψ k)ᵀ *ᵥ θ := by rfl

/-- Single-step gain denominator matrix $\lambda T + \psi_k^T P \psi_k$ at time index `k`. -/
def rlsGainDenomStep (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P : Matrix m m ℝ) (k : ℕ) : Matrix n n ℝ :=
  lam • T + (ψ k)ᵀ * P * ψ k

lemma rlsGainDenomStep_def (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P : Matrix m m ℝ) :
    rlsGainDenomStep ψ T lam P = fun k ↦ lam • T + (ψ k)ᵀ * P * ψ k := by rfl

@[simp, grind =]
lemma rlsGainDenomStep_apply (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P : Matrix m m ℝ) (k : ℕ) :
    rlsGainDenomStep ψ T lam P k = lam • T + (ψ k)ᵀ * P * ψ k := by rfl

end OutputAndGainStep

section Recursion

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Single-step covariance update $\lambda^{-1}(I - P \psi_k D_k^{-1} \psi_k^T) P$. -/
noncomputable def rlsCovStep (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P : Matrix m m ℝ) (k : ℕ) : Matrix m m ℝ :=
  lam⁻¹ • (1 - P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹ * (ψ k)ᵀ) * P

lemma rlsCovStep_def (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P : Matrix m m ℝ) :
    rlsCovStep ψ T lam P =
      fun k ↦ lam⁻¹ • (1 - P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹ * (ψ k)ᵀ) * P := by rfl

@[simp, grind =]
lemma rlsCovStep_apply (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P : Matrix m m ℝ) (k : ℕ) :
    rlsCovStep ψ T lam P k =
      lam⁻¹ • (1 - P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹ * (ψ k)ᵀ) * P := by rfl

/-- Shifted RLSFF covariance trajectory, representing $P_{k-1}$ at index `k` with $P_{-1} =
`P_init`. -/
noncomputable def rlsCovPrev (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) : ℕ → Matrix m m ℝ
  | 0 => P_init
  | k + 1 => rlsCovStep ψ T lam (rlsCovPrev ψ T lam P_init k) k

@[simp, grind =]
lemma rlsCovPrev_zero (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) :
    rlsCovPrev ψ T lam P_init 0 = P_init := by rfl

@[simp, grind =]
lemma rlsCovPrev_succ (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) :
    rlsCovPrev ψ T lam P_init (k + 1) =
      rlsCovStep ψ T lam (rlsCovPrev ψ T lam P_init k) k := by rfl

lemma rlsCovPrev_def (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) :
    rlsCovPrev ψ T lam P_init 0 = P_init ∧
      ∀ k, rlsCovPrev ψ T lam P_init (k + 1) =
        rlsCovStep ψ T lam (rlsCovPrev ψ T lam P_init k) k := by
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- RLSFF covariance matrix $P_k$ at time index `k`. -/
noncomputable def rlsCov (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) : Matrix m m ℝ :=
  rlsCovPrev ψ T lam P_init (k + 1)

lemma rlsCov_def (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) :
    rlsCov ψ T lam P_init = fun k ↦ rlsCovPrev ψ T lam P_init (k + 1) := by rfl

@[simp, grind =]
lemma rlsCov_apply (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) :
    rlsCov ψ T lam P_init k = rlsCovPrev ψ T lam P_init (k + 1) := by rfl

/-- Initial RLSFF covariance matrix $P_0$ expressed as a single step from $P_{-1}$. -/
theorem rlsCov_zero (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) :
    rlsCov ψ T lam P_init 0 = rlsCovStep ψ T lam P_init 0 := by rfl

/-- Recursive step $P_{k+1} = \mathrm{rlsCovStep}(\psi, T, \lambda, P_k, k+1)$. -/
theorem rlsCov_succ (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) :
    rlsCov ψ T lam P_init (k + 1) =
      rlsCovStep ψ T lam (rlsCov ψ T lam P_init k) (k + 1) := by rfl

/-- RLSFF gain denominator matrix $D_k = \lambda T + \psi_k^T P_{k-1} \psi_k$ at time index
`k`. -/
noncomputable def rlsGainDenom (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) : Matrix n n ℝ :=
  rlsGainDenomStep ψ T lam (rlsCovPrev ψ T lam P_init k) k

lemma rlsGainDenom_def (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) :
    rlsGainDenom ψ T lam P_init =
      fun k ↦ rlsGainDenomStep ψ T lam (rlsCovPrev ψ T lam P_init k) k := by rfl

@[simp, grind =]
lemma rlsGainDenom_apply (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) :
    rlsGainDenom ψ T lam P_init k =
      rlsGainDenomStep ψ T lam (rlsCovPrev ψ T lam P_init k) k := by rfl

/-- Initial RLSFF gain denominator $D_0 = \lambda T + \psi_0^T P_{-1} \psi_0$. -/
theorem rlsGainDenom_zero (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) :
    rlsGainDenom ψ T lam P_init 0 = rlsGainDenomStep ψ T lam P_init 0 := by rfl

/-- Step-shifted RLSFF gain denominator $D_{k+1} = \lambda T + \psi_{k+1}^T P_k \psi_{k+1}$. -/
theorem rlsGainDenom_succ (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) :
    rlsGainDenom ψ T lam P_init (k + 1) =
      rlsGainDenomStep ψ T lam (rlsCov ψ T lam P_init k) (k + 1) := by rfl

/-- RLSFF parameter estimate $\hat\theta_k$ initialized at $\hat\theta_0 = \theta_0$. -/
noncomputable def rlsEstimate (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) : ℕ → (m → ℝ)
  | 0 => θ₀
  | k + 1 =>
    let est := rlsEstimate ψ y T lam P_init θ₀ k
    est + (rlsCovPrev ψ T lam P_init k * ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹) *ᵥ
      (y (k + 1) - (ψ k)ᵀ *ᵥ est)

@[simp, grind =]
lemma rlsEstimate_zero (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) :
    rlsEstimate ψ y T lam P_init θ₀ 0 = θ₀ := by rfl

@[simp, grind =]
lemma rlsEstimate_succ (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (k : ℕ) :
    rlsEstimate ψ y T lam P_init θ₀ (k + 1) =
      rlsEstimate ψ y T lam P_init θ₀ k +
        (rlsCovPrev ψ T lam P_init k * ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹) *ᵥ
          (y (k + 1) - (ψ k)ᵀ *ᵥ rlsEstimate ψ y T lam P_init θ₀ k) := by rfl

lemma rlsEstimate_def (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) :
    rlsEstimate ψ y T lam P_init θ₀ 0 = θ₀ ∧
      ∀ k, rlsEstimate ψ y T lam P_init θ₀ (k + 1) =
        rlsEstimate ψ y T lam P_init θ₀ k +
          (rlsCovPrev ψ T lam P_init k * ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹) *ᵥ
            (y (k + 1) - (ψ k)ᵀ *ᵥ rlsEstimate ψ y T lam P_init θ₀ k) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- RLSFF parameter estimation error $\tilde\theta_k = \theta - \hat\theta_k$. -/
noncomputable def rlsError (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ θ₀ : m → ℝ) (k : ℕ) : m → ℝ :=
  θ - rlsEstimate ψ y T lam P_init θ₀ k

lemma rlsError_def (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (θ θ₀ : m → ℝ) :
    rlsError ψ y T lam P_init θ θ₀ =
      fun k ↦ θ - rlsEstimate ψ y T lam P_init θ₀ k := by rfl

@[simp, grind =]
lemma rlsError_apply (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (θ θ₀ : m → ℝ) (k : ℕ) :
    rlsError ψ y T lam P_init θ θ₀ k = θ - rlsEstimate ψ y T lam P_init θ₀ k := by rfl

/-- Initial RLSFF estimation error $\tilde\theta_0 = \theta - \theta_0$. -/
theorem rlsError_zero (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ θ₀ : m → ℝ) :
    rlsError ψ y T lam P_init θ θ₀ 0 = θ - θ₀ := by rfl

/-- Recursive update of the RLSFF estimation error $\tilde\theta_{k+1}$. -/
theorem rlsError_succ (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ θ₀ : m → ℝ) (k : ℕ) :
    rlsError ψ y T lam P_init θ θ₀ (k + 1) =
      rlsError ψ y T lam P_init θ θ₀ k -
        (rlsCovPrev ψ T lam P_init k * ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹) *ᵥ
          (y (k + 1) - (ψ k)ᵀ *ᵥ rlsEstimate ψ y T lam P_init θ₀ k) := by
  simp [rlsError, sub_add_eq_sub_sub]

end Recursion

section Cost

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Exponentially weighted least-squares output cost
$\sum_{i=1}^k \lambda^{k-i} (y_i - \psi_{i-1}^T \vartheta)^T T^{-1}
(y_i - \psi_{i-1}^T \vartheta)$. -/
noncomputable def rlsWeightedCost (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (k : ℕ) (ϑ : m → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k,
    lam ^ (k - i) * ((y i - (ψ (i - 1))ᵀ *ᵥ ϑ) ⬝ᵥ (T⁻¹ *ᵥ (y i - (ψ (i - 1))ᵀ *ᵥ ϑ)))

lemma rlsWeightedCost_def (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (k : ℕ) (ϑ : m → ℝ) :
    rlsWeightedCost ψ y T lam k ϑ =
      ∑ i ∈ Finset.Icc 1 k,
        lam ^ (k - i) *
          ((y i - (ψ (i - 1))ᵀ *ᵥ ϑ) ⬝ᵥ (T⁻¹ *ᵥ (y i - (ψ (i - 1))ᵀ *ᵥ ϑ))) := by rfl

/-- At horizon `0`, the unregularized weighted cost vanishes. -/
@[simp, grind =]
theorem rlsWeightedCost_zero (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (ϑ : m → ℝ) :
    rlsWeightedCost ψ y T lam 0 ϑ = 0 := by
  simp [rlsWeightedCost]

/-- Re-indexed representation of `rlsWeightedCost` over `Finset.range k`. -/
theorem rlsWeightedCost_eq_sum_range (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (k : ℕ) (ϑ : m → ℝ) :
    rlsWeightedCost ψ y T lam k ϑ =
      ∑ i ∈ Finset.range k,
        lam ^ (k - 1 - i) *
          ((y (i + 1) - (ψ i)ᵀ *ᵥ ϑ) ⬝ᵥ (T⁻¹ *ᵥ (y (i + 1) - (ψ i)ᵀ *ᵥ ϑ))) := by
  rw [rlsWeightedCost_def]
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    have h1 : i - 1 + 1 = i := by omega
    have h2 : k - i = k - 1 - (i - 1) := by omega
    rw [h1, h2]

/-- Recursive update for `rlsWeightedCost` from horizon `k` to `k + 1`. -/
theorem rlsWeightedCost_succ (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (k : ℕ) (ϑ : m → ℝ) :
    rlsWeightedCost ψ y T lam (k + 1) ϑ =
      lam * rlsWeightedCost ψ y T lam k ϑ +
        (y (k + 1) - (ψ k)ᵀ *ᵥ ϑ) ⬝ᵥ (T⁻¹ *ᵥ (y (k + 1) - (ψ k)ᵀ *ᵥ ϑ)) := by
  rw [rlsWeightedCost_def, Finset.sum_Icc_succ_top (by omega)]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
  congr 1
  rw [rlsWeightedCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_Icc] at hi
  have hsub : k + 1 - i = (k - i) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]

end Cost

section RegCost

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Regularized exponentially weighted least-squares cost including the prior penalty
$\lambda^k (\vartheta - \theta_0)^T P_{-1}^{-1} (\vartheta - \theta_0)$. -/
noncomputable def rlsRegWeightedCost (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (k : ℕ) (ϑ : m → ℝ) : ℝ :=
  lam ^ k * ((ϑ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (ϑ - θ₀))) + rlsWeightedCost ψ y T lam k ϑ

lemma rlsRegWeightedCost_def (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (k : ℕ) (ϑ : m → ℝ) :
    rlsRegWeightedCost ψ y T lam P_init θ₀ k ϑ =
      lam ^ k * ((ϑ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (ϑ - θ₀))) +
        rlsWeightedCost ψ y T lam k ϑ := by rfl

/-- At horizon `0`, `rlsRegWeightedCost` reduces to the prior penalty
$(\vartheta - \theta_0)^T P_{-1}^{-1} (\vartheta - \theta_0)$. -/
@[simp, grind =]
theorem rlsRegWeightedCost_zero (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (ϑ : m → ℝ) :
    rlsRegWeightedCost ψ y T lam P_init θ₀ 0 ϑ =
      (ϑ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (ϑ - θ₀)) := by
  simp [rlsRegWeightedCost]

/-- Recursive update for `rlsRegWeightedCost` from horizon `k` to `k + 1`. -/
theorem rlsRegWeightedCost_succ (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (k : ℕ) (ϑ : m → ℝ) :
    rlsRegWeightedCost ψ y T lam P_init θ₀ (k + 1) ϑ =
      lam * rlsRegWeightedCost ψ y T lam P_init θ₀ k ϑ +
        (y (k + 1) - (ψ k)ᵀ *ᵥ ϑ) ⬝ᵥ (T⁻¹ *ᵥ (y (k + 1) - (ψ k)ᵀ *ᵥ ϑ)) := by
  rw [rlsRegWeightedCost_def, rlsWeightedCost_succ, rlsRegWeightedCost_def]
  rw [pow_succ']
  ring

end RegCost

section PersistenceOfExcitation

open scoped MatrixOrder

variable {m n : Type*} [DecidableEq m] [Fintype n]

/-- Persistence of excitation of window length `S` with uniform lower and upper Loewner bounds
`α` and `β`: for every `j`, $\alpha I \le \sum_{i=j}^{j+S} \psi_i \psi_i^T \le \beta I$. -/
def IsPersistentlyExcitingWith (ψ : ℕ → Matrix m n ℝ) (S : ℕ) (α β : ℝ) : Prop :=
  ∀ j : ℕ,
    (α • (1 : Matrix m m ℝ) ≤ ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ) ∧
      (∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ ≤ β • (1 : Matrix m m ℝ))

lemma isPersistentlyExcitingWith_def (ψ : ℕ → Matrix m n ℝ) (S : ℕ) (α β : ℝ) :
    IsPersistentlyExcitingWith ψ S α β =
      (∀ j : ℕ,
        (α • (1 : Matrix m m ℝ) ≤ ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ) ∧
          (∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ ≤ β • (1 : Matrix m m ℝ))) := by rfl

@[simp, grind =]
lemma isPersistentlyExcitingWith_iff (ψ : ℕ → Matrix m n ℝ) (S : ℕ) (α β : ℝ) :
    IsPersistentlyExcitingWith ψ S α β ↔
      ∀ j : ℕ,
        (α • (1 : Matrix m m ℝ) ≤ ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ) ∧
          (∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ ≤ β • (1 : Matrix m m ℝ)) := by
  exact Iff.rfl

/-- Uniform persistence of excitation: there exist a window length `S` and positive constants
`α, β > 0` satisfying `IsPersistentlyExcitingWith ψ S α β`. -/
def IsPersistentlyExciting (ψ : ℕ → Matrix m n ℝ) : Prop :=
  ∃ S : ℕ, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), IsPersistentlyExcitingWith ψ S α β

lemma isPersistentlyExciting_def (ψ : ℕ → Matrix m n ℝ) :
    IsPersistentlyExciting ψ =
      (∃ S : ℕ, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), IsPersistentlyExcitingWith ψ S α β) := by rfl

@[simp, grind =]
lemma isPersistentlyExciting_iff (ψ : ℕ → Matrix m n ℝ) :
    IsPersistentlyExciting ψ ↔
      ∃ S : ℕ, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), IsPersistentlyExcitingWith ψ S α β := by
  exact Iff.rfl

/-- Literal quantifier-order persistence of excitation
($\exists S,\ \forall j,\ \exists \alpha > 0,\ \exists \beta > 0, \dots$), allowing `α` and `β`
to vary with `j`. -/
def IsPersistentlyExcitingLiteral (ψ : ℕ → Matrix m n ℝ) : Prop :=
  ∃ S : ℕ, ∀ j : ℕ, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ),
    (α • (1 : Matrix m m ℝ) ≤ ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ) ∧
      (∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ ≤ β • (1 : Matrix m m ℝ))

lemma isPersistentlyExcitingLiteral_def (ψ : ℕ → Matrix m n ℝ) :
    IsPersistentlyExcitingLiteral ψ =
      (∃ S : ℕ, ∀ j : ℕ, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ),
        (α • (1 : Matrix m m ℝ) ≤ ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ) ∧
          (∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ ≤ β • (1 : Matrix m m ℝ))) := by rfl

@[simp, grind =]
lemma isPersistentlyExcitingLiteral_iff (ψ : ℕ → Matrix m n ℝ) :
    IsPersistentlyExcitingLiteral ψ ↔
      ∃ S : ℕ, ∀ j : ℕ, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ),
        (α • (1 : Matrix m m ℝ) ≤ ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ) ∧
          (∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ ≤ β • (1 : Matrix m m ℝ)) := by
  exact Iff.rfl

/-- Explicit persistence of excitation bounds with positive `α` and `β` imply
`IsPersistentlyExciting`. -/
theorem IsPersistentlyExcitingWith.isPersistentlyExciting {ψ : ℕ → Matrix m n ℝ}
    {S : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hPE : IsPersistentlyExcitingWith ψ S α β) :
    IsPersistentlyExciting ψ :=
  ⟨S, α, hα, β, hβ, hPE⟩

/-- Uniform persistence of excitation implies the literal quantifier-order formulation. -/
theorem IsPersistentlyExciting.isPersistentlyExcitingLiteral {ψ : ℕ → Matrix m n ℝ}
    (hPE : IsPersistentlyExciting ψ) :
    IsPersistentlyExcitingLiteral ψ := by
  rcases hPE with ⟨S, α, hα, β, hβ, h⟩
  exact ⟨S, fun j ↦ ⟨α, hα, β, hβ, h j⟩⟩

omit [DecidableEq m] in
private lemma posSemidef_mul_transpose (A : Matrix m n ℝ) :
    (A * Aᵀ).PosSemidef := by
  refine ⟨by simpa using isHermitian_mul_conjTranspose_self A, fun x ↦ ?_⟩
  have heq :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A * Aᵀ) i j * xj) =
        ∑ k : n, (∑ i ∈ x.support, x i * A i k) ^ 2 := by
    have h1 : ∀ i j : m, x i * (A * Aᵀ) i j * x j =
        ∑ k : n, (x i * A i k) * (x j * A j k) := fun i j ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_apply]
      ring
    simp only [Finsupp.sum, star_trivial]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := x.support) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Under `IsPersistentlyExcitingWith ψ S α β`, each individual outer product
$\psi_j \psi_j^T$ is bounded above in the Loewner order by $\beta I$. -/
theorem IsPersistentlyExcitingWith.mul_transpose_le {ψ : ℕ → Matrix m n ℝ}
    {S : ℕ} {α β : ℝ} (hPE : IsPersistentlyExcitingWith ψ S α β) (j : ℕ) :
    ψ j * (ψ j)ᵀ ≤ β • (1 : Matrix m m ℝ) := by
  have hj : j ∈ Finset.Icc j (j + S) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right j S⟩
  have hle : ψ j * (ψ j)ᵀ ≤ ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ :=
    Finset.single_le_sum (fun i _ ↦ (posSemidef_mul_transpose (ψ i)).nonneg) hj
  exact hle.trans (hPE j).2

end PersistenceOfExcitation

end Papers.arxiv_2003_07334
