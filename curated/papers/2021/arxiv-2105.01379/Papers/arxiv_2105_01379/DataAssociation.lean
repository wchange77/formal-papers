module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haiqi Liu, Xiaojing Shen, Zhiguo Wang,
   Fanqin Meng, Junfeng Wang, Pramod, Varshney, "Randomized Multiple Model Multiple Hypothesis
   Tracking", arXiv:2105.01379 (v1), https://arxiv.org/abs/2105.01379. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Multi-Model Multiple Hypothesis Tracking Data Association and LP Relaxation

This module formalizes the data association, linear programming relaxation, marginal association
probabilities, Appendix A likelihood decomposition, $n$-step pseudo-measurement prediction
recursion, and track management of `arXiv:2105.01379v1` (*Randomized Multiple Model Multiple
Hypothesis Tracking* by Haiqi Liu, Xiaojing Shen, Zhiguo Wang, Fanqin Meng, Junfeng Wang, and
Pramod K. Varshney) under standard Lean axioms.

## Main declarations

* `ModelTuple`, `MeasTuple`, `HypothesisMap`, `logLikelihoodCost`, `mhtProductLikelihood`,
  `mhtLinearCost`: $N$-scan model/measurement tuples, negative log-likelihood cost, and monotonic
  equivalence between product-likelihood maximization and linear cost minimization.
* `HasUnitTargetSum`, `HasUnitMeasSum`, `IsIPFeasible`, `IsMDAFeasible`,
  `isIPFeasible_iff_isMDAFeasible_of_singleModel`: the multi-model 0-1 IP feasible set and its
  reduction to single-model MDA when $S_n = 1$.
* `appenALikelihood`, `appenALikelihood_pos`, `neg_log_appenALikelihood`,
  `appenALikelihood_uniform_surveillance_volume`, `pseudoMeasPred`, `pseudoInnovCov`,
  `pseudoMeasPred_eq_closedForm`, `pseudoInnovCov_eq_closedForm`: Appendix A likelihood
  decomposition and $n$-step ahead pseudo-measurement prediction mean and innovation covariance
  recursions and closed forms.
* `IsLPFeasible`, `IsIPFeasible.isLPFeasible`, `proposition_2_lp_le_ip`,
  `proposition_2_expected_log_posterior_ge`: Section 3.1 LP relaxation and Proposition 2.
* `scanMeasAssocProb`, `measAssocProb`, `scanModelProb`, `modelAssocProb`:
  Sections 3.2–3.3 marginal target-measurement ($P_{\tau, r_1}^h$) and target-model
  ($P_{\tau, s_1}^f$) probability distributions.
* `proposition_3_targetLinearCost_le`, `proposition_3_lp_eq_ip`,
  `proposition_3_unique_confirmed_targets`: Section 3.4 & Appendix C Proposition 3 and strict
  uniqueness corollary.
* `IsTrackInitLPFeasible`, `LosesMeasurementAtScan`, `ShouldTerminateTrack`,
  `witnessBinaryIP_proposition_3_optimal_and_unique`,
  `witnessFractionalLP_isLPFeasible_and_strictly_fractional`: Section 3.5 track management and
  multi-target multi-model non-vacuity witnesses.

## Source correspondence

* Section 2.1 (``–``): Part 1.
* Appendix A (``): Part 2.
* Section 3.1 (``–``, Proposition 2): Part 3.
* Sections 3.2 & 3.3 (``, ``): Part 4.
* Section 3.4 & Appendix C (``, ``–``): Part 5.
* Section 3.5 (Track initialization LP and track termination): Part 6.
* Intended-Domain Non-Vacuity Witnesses: Part 7.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_01379
open scoped BigOperators Matrix

/-! ### Part 1: Multi-Model MHT Hypothesis Space, Log-Likelihood Cost, and 0-1 Integer Program -/
/-- An $N$-scan dynamic model index tuple $\mathbf{s} = (s_1, \dots, s_N)$. -/
abbrev ModelTuple (N : ℕ) (S : Fin N → ℕ) : Type := ∀ n : Fin N, Fin (S n)
/-- An $N$-scan measurement index tuple $\mathbf{r} = (r_1, \dots, r_N)$ with dummy index $0$. -/
abbrev MeasTuple (N : ℕ) (R : Fin N → ℕ) : Type := ∀ n : Fin N, Fin (R n + 1)
/-- Real-valued function over local hypotheses $(\tau, \mathbf{s}, \mathbf{r})$. -/
abbrev HypothesisMap (T N : ℕ) (S R : Fin N → ℕ) : Type :=
  Fin (T + 1) → ModelTuple N S → MeasTuple N R → ℝ
/-- Negative log-likelihood cost $c(\tau, \mathbf{s}, \mathbf{r}) = -\ln L$. -/
noncomputable def logLikelihoodCost {T N : ℕ} {S R : Fin N → ℕ} (L : HypothesisMap T N S R)
    (τ : Fin (T + 1)) (s : ModelTuple N S) (r : MeasTuple N R) : ℝ := -Real.log (L τ s r)
theorem logLikelihoodCost_def {T N : ℕ} {S R : Fin N → ℕ} (L : HypothesisMap T N S R)
    (τ : Fin (T + 1)) (s : ModelTuple N S) (r : MeasTuple N R) :
    logLikelihoodCost L τ s r = -Real.log (L τ s r) := rfl
/-- Inverse map $L(\tau, \mathbf{s}, \mathbf{r}) = \exp(-c(\tau, \mathbf{s}, \mathbf{r}))$. -/
noncomputable def likelihoodFromCost {T N : ℕ} {S R : Fin N → ℕ} (c : HypothesisMap T N S R)
    (τ : Fin (T + 1)) (s : ModelTuple N S) (r : MeasTuple N R) : ℝ := Real.exp (-c τ s r)
theorem likelihoodFromCost_def {T N : ℕ} {S R : Fin N → ℕ} (c : HypothesisMap T N S R)
    (τ : Fin (T + 1)) (s : ModelTuple N S) (r : MeasTuple N R) :
    likelihoodFromCost c τ s r = Real.exp (-c τ s r) := rfl
/-- The exponential likelihood recovered from any cost function is strictly positive. -/
theorem likelihoodFromCost_pos {T N : ℕ} {S R : Fin N → ℕ} (c : HypothesisMap T N S R)
    (τ : Fin (T + 1)) (s : ModelTuple N S) (r : MeasTuple N R) :
    0 < likelihoodFromCost c τ s r := Real.exp_pos (-c τ s r)
/-- Recovering likelihood from `logLikelihoodCost L` yields `L` when `L > 0`. -/
@[simp] theorem likelihoodFromCost_logLikelihoodCost {T N : ℕ} {S R : Fin N → ℕ}
    (L : HypothesisMap T N S R) (τ : Fin (T + 1)) (s : ModelTuple N S) (r : MeasTuple N R)
    (hL : 0 < L τ s r) : likelihoodFromCost (logLikelihoodCost L) τ s r = L τ s r := by
  simp [likelihoodFromCost, logLikelihoodCost, Real.exp_log hL]
/-- Round-trip identity: taking `logLikelihoodCost` of `likelihoodFromCost c` yields `c`. -/
@[simp] theorem logLikelihoodCost_likelihoodFromCost {T N : ℕ} {S R : Fin N → ℕ}
    (c : HypothesisMap T N S R) (τ : Fin (T + 1)) (s : ModelTuple N S) (r : MeasTuple N R) :
    logLikelihoodCost (likelihoodFromCost c) τ s r = c τ s r := by
  simp [logLikelihoodCost, likelihoodFromCost]
/-- Multiplicative global hypothesis likelihood objective. -/
noncomputable def mhtProductLikelihood {T N : ℕ} {S R : Fin N → ℕ}
    (L ρ : HypothesisMap T N S R) : ℝ :=
  ∏ τ : Fin (T + 1), ∏ s : ModelTuple N S, ∏ r : MeasTuple N R, (L τ s r) ^ (ρ τ s r)
@[simp] theorem mhtProductLikelihood_def {T N : ℕ} {S R : Fin N → ℕ}
    (L ρ : HypothesisMap T N S R) : mhtProductLikelihood L ρ =
      ∏ τ : Fin (T + 1), ∏ s : ModelTuple N S, ∏ r : MeasTuple N R, (L τ s r) ^ (ρ τ s r) := rfl
/-- Additive linear cost objective $\sum_{\tau, \mathbf{s}, \mathbf{r}} c \cdot \rho$. -/
def mhtLinearCost {T N : ℕ} {S R : Fin N → ℕ} (c ρ : HypothesisMap T N S R) : ℝ :=
  ∑ τ : Fin (T + 1), ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, c τ s r * ρ τ s r
@[simp] theorem mhtLinearCost_def {T N : ℕ} {S R : Fin N → ℕ} (c ρ : HypothesisMap T N S R) :
    mhtLinearCost c ρ =
      ∑ τ : Fin (T + 1), ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, c τ s r * ρ τ s r := rfl
/-- For $L > 0$, the product likelihood equals $\exp(-\text{mhtLinearCost})$. -/
theorem mhtProductLikelihood_eq_exp_neg_mhtLinearCost {T N : ℕ} {S R : Fin N → ℕ}
    (L ρ : HypothesisMap T N S R) (hL : ∀ τ s r, 0 < L τ s r) :
    mhtProductLikelihood L ρ = Real.exp (-mhtLinearCost (logLikelihoodCost L) ρ) := by
  unfold mhtProductLikelihood mhtLinearCost logLikelihoodCost
  have hterm : ∀ τ s r, (L τ s r) ^ (ρ τ s r) = Real.exp (-(-Real.log (L τ s r) * ρ τ s r)) := by
    intro τ s r; rw [Real.rpow_def_of_pos (hL τ s r)]; ring_nf
  simp_rw [hterm, ← Real.exp_sum, ← Finset.sum_neg_distrib]
/-- Taking the negative log of the product likelihood yields the linear cost objective. -/
theorem neg_log_mhtProductLikelihood {T N : ℕ} {S R : Fin N → ℕ}
    (L ρ : HypothesisMap T N S R) (hL : ∀ τ s r, 0 < L τ s r) :
    -Real.log (mhtProductLikelihood L ρ) = mhtLinearCost (logLikelihoodCost L) ρ := by
  rw [mhtProductLikelihood_eq_exp_neg_mhtLinearCost L ρ hL, Real.log_exp, neg_neg]
/-- Monotonic equivalence between minimizing linear cost and maximizing product likelihood. -/
theorem mhtLinearCost_le_iff_mhtProductLikelihood_ge {T N : ℕ} {S R : Fin N → ℕ}
    (L ρ₁ ρ₂ : HypothesisMap T N S R) (hL : ∀ τ s r, 0 < L τ s r) :
    mhtLinearCost (logLikelihoodCost L) ρ₁ ≤ mhtLinearCost (logLikelihoodCost L) ρ₂ ↔
      mhtProductLikelihood L ρ₂ ≤ mhtProductLikelihood L ρ₁ := by
  rw [mhtProductLikelihood_eq_exp_neg_mhtLinearCost L ρ₁ hL,
    mhtProductLikelihood_eq_exp_neg_mhtLinearCost L ρ₂ hL, Real.exp_le_exp, neg_le_neg_iff]
/-- Confirmed target constraint for each $\tau \in \{1, \dots, T\}$. -/
def HasUnitTargetSum {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) : Prop :=
  ∀ τ : Fin T, ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, ρ τ.succ s r = 1
@[simp] theorem hasUnitTargetSum_iff {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) : HasUnitTargetSum ρ ↔
      ∀ τ : Fin T, ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, ρ τ.succ s r = 1 := Iff.rfl
/-- Real measurement constraint for each scan $n$ and real measurement $r_n \ge 1$. -/
def HasUnitMeasSum {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) : Prop :=
  ∀ (n : Fin N) (r_n : Fin (R n)), ∑ τ : Fin (T + 1), ∑ s : ModelTuple N S,
    ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ), ρ τ s r = 1
@[simp] theorem hasUnitMeasSum_iff {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) : HasUnitMeasSum ρ ↔
      ∀ (n : Fin N) (r_n : Fin (R n)), ∑ τ : Fin (T + 1), ∑ s : ModelTuple N S,
        ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ), ρ τ s r = 1 := Iff.rfl
/-- Binary integrality constraint $\rho(\tau, \mathbf{s}, \mathbf{r}) \in \{0, 1\}$. -/
def IsBinaryAssignment {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) : Prop :=
  ∀ τ s r, ρ τ s r = 0 ∨ ρ τ s r = 1
@[simp] theorem isBinaryAssignment_iff {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) :
    IsBinaryAssignment ρ ↔ ∀ τ s r, ρ τ s r = 0 ∨ ρ τ s r = 1 := Iff.rfl
/-- Feasibility of a 0-1 integer programming assignment for multi-model MHT. -/
def IsIPFeasible {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) : Prop :=
  HasUnitTargetSum ρ ∧ HasUnitMeasSum ρ ∧ IsBinaryAssignment ρ
@[simp] theorem isIPFeasible_iff {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) :
    IsIPFeasible ρ ↔
      HasUnitTargetSum ρ ∧ HasUnitMeasSum ρ ∧ IsBinaryAssignment ρ := Iff.rfl
/-- Global optimality of a 0-1 integer programming assignment for cost function `c`. -/
def IsIPOptimal {T N : ℕ} {S R : Fin N → ℕ} (c ρ : HypothesisMap T N S R) : Prop :=
  IsIPFeasible ρ ∧ ∀ ρ', IsIPFeasible ρ' → mhtLinearCost c ρ ≤ mhtLinearCost c ρ'
@[simp] theorem isIPOptimal_iff {T N : ℕ} {S R : Fin N → ℕ} (c ρ : HypothesisMap T N S R) :
    IsIPOptimal c ρ ↔
      IsIPFeasible ρ ∧ ∀ ρ', IsIPFeasible ρ' → mhtLinearCost c ρ ≤ mhtLinearCost c ρ' := Iff.rfl

/-! #### Reduction to Single-Model Multi-Dimensional Assignment (MDA) when $S_n = 1$ -/
/-- Single-model multidimensional assignment (MDA) linear cost objective. -/
def mdaLinearCost {T N : ℕ} {R : Fin N → ℕ} (c ρ : Fin (T + 1) → MeasTuple N R → ℝ) : ℝ :=
  ∑ τ : Fin (T + 1), ∑ r : MeasTuple N R, c τ r * ρ τ r
@[simp] theorem mdaLinearCost_def {T N : ℕ} {R : Fin N → ℕ}
    (c ρ : Fin (T + 1) → MeasTuple N R → ℝ) :
    mdaLinearCost c ρ = ∑ τ : Fin (T + 1), ∑ r : MeasTuple N R, c τ r * ρ τ r := rfl
/-- Feasibility of a single-model 0-1 multidimensional assignment (MDA) solution. -/
def IsMDAFeasible {T N : ℕ} {R : Fin N → ℕ} (ρ : Fin (T + 1) → MeasTuple N R → ℝ) : Prop :=
  (∀ τ : Fin T, ∑ r : MeasTuple N R, ρ τ.succ r = 1) ∧
  (∀ (n : Fin N) (r_n : Fin (R n)), ∑ τ : Fin (T + 1),
    ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ), ρ τ r = 1) ∧
  (∀ τ r, ρ τ r = 0 ∨ ρ τ r = 1)
@[simp] theorem isMDAFeasible_iff {T N : ℕ} {R : Fin N → ℕ}
    (ρ : Fin (T + 1) → MeasTuple N R → ℝ) : IsMDAFeasible ρ ↔
      (∀ τ : Fin T, ∑ r : MeasTuple N R, ρ τ.succ r = 1) ∧
      (∀ (n : Fin N) (r_n : Fin (R n)), ∑ τ : Fin (T + 1),
        ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ), ρ τ r = 1) ∧
      (∀ τ r, ρ τ r = 0 ∨ ρ τ r = 1) := Iff.rfl
/-- The unique model tuple when $S_n = 1$ at every scan $n \in \{1, \dots, N\}$. -/
def uniqueModelTuple (N : ℕ) : ModelTuple N (fun _ => 1) := fun _ => 0
/-- Restrict a multi-model assignment with $S_n = 1$ to a single-model MDA assignment. -/
def toMDAAssignment {T N : ℕ} {R : Fin N → ℕ} (ρ : HypothesisMap T N (fun _ => 1) R) :
    Fin (T + 1) → MeasTuple N R → ℝ := fun τ r => ρ τ (uniqueModelTuple N) r
/-- Lift a single-model MDA assignment to a multi-model assignment with $S_n = 1$. -/
def ofMDAAssignment {T N : ℕ} {R : Fin N → ℕ} (ρ_mda : Fin (T + 1) → MeasTuple N R → ℝ) :
    HypothesisMap T N (fun _ => 1) R := fun τ _ r => ρ_mda τ r
@[simp] theorem toMDAAssignment_ofMDAAssignment {T N : ℕ} {R : Fin N → ℕ}
    (ρ_mda : Fin (T + 1) → MeasTuple N R → ℝ) :
    toMDAAssignment (ofMDAAssignment ρ_mda) = ρ_mda := rfl
@[simp] theorem ofMDAAssignment_toMDAAssignment {T N : ℕ} {R : Fin N → ℕ}
    (ρ : HypothesisMap T N (fun _ => 1) R) : ofMDAAssignment (toMDAAssignment ρ) = ρ := by
  funext τ s r
  have hs : s = uniqueModelTuple N := by funext n; exact Subsingleton.elim _ _
  simp [ofMDAAssignment, toMDAAssignment, ← hs]
/-- When $S_n = 1$ for all scans $n$, the multi-model linear cost equals the MDA linear cost. -/
theorem mhtLinearCost_eq_mdaLinearCost_of_singleModel {T N : ℕ} {R : Fin N → ℕ}
    (c ρ : HypothesisMap T N (fun _ => 1) R) :
    mhtLinearCost c ρ = mdaLinearCost (toMDAAssignment c) (toMDAAssignment ρ) := by
  unfold mhtLinearCost mdaLinearCost toMDAAssignment
  refine Finset.sum_congr rfl fun τ _ => ?_; rw [Finset.univ_unique, Finset.sum_singleton]; rfl
/-- When $S_n = 1$ for all scans $n$, multi-model 0-1 IP feasibility is equivalent to MDA
feasibility. -/
theorem isIPFeasible_iff_isMDAFeasible_of_singleModel {T N : ℕ} {R : Fin N → ℕ}
    (ρ : HypothesisMap T N (fun _ => 1) R) :
    IsIPFeasible ρ ↔ IsMDAFeasible (toMDAAssignment ρ) := by
  unfold IsIPFeasible IsMDAFeasible HasUnitTargetSum HasUnitMeasSum
    IsBinaryAssignment toMDAAssignment
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun τ => ?_; rw [Finset.univ_unique, Finset.sum_singleton]; rfl
  · refine forall_congr' fun n => forall_congr' fun r_n => ?_
    have hsum : (∑ τ : Fin (T + 1), ∑ s : ModelTuple N (fun _ => 1),
          ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ), ρ τ s r) =
        ∑ τ : Fin (T + 1), ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ),
          ρ τ (uniqueModelTuple N) r := by
      refine Finset.sum_congr rfl fun τ _ => ?_; rw [Finset.univ_unique, Finset.sum_singleton]; rfl
    rw [hsum]
  · refine ⟨fun h τ r => h τ (uniqueModelTuple N) r, fun h τ s r => ?_⟩
    have hs : s = uniqueModelTuple N := by funext n; exact Subsingleton.elim _ _
    rw [hs]; exact h τ r

/-! ### Part 2: Appendix A — Likelihood Function and $n$-Step Pseudo-Measurement Equations -/
/-- Mahalanobis squared distance $(\tilde{\mathbf{z}} - \hat{\mathbf{z}})' \mathbf{S}^{-1}
(\tilde{\mathbf{z}} - \hat{\mathbf{z}})$ on $\mathbb{R}^m$. -/
def mahalanobisSq {m : ℕ} (z_tilde z_hat : Fin m → ℝ) (S_inv : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  dotProduct (z_tilde - z_hat) (S_inv.mulVec (z_tilde - z_hat))
@[simp] theorem mahalanobisSq_def {m : ℕ} (z_tilde z_hat : Fin m → ℝ)
    (S_inv : Matrix (Fin m) (Fin m) ℝ) : mahalanobisSq z_tilde z_hat S_inv =
      dotProduct (z_tilde - z_hat) (S_inv.mulVec (z_tilde - z_hat)) := rfl
/-- Multivariate Gaussian innovation density $\mathcal{N}(\tilde{z}; \hat{z}, S)$. -/
noncomputable def gaussianInnovationDensity (m : ℕ) (z_tilde z_hat : Fin m → ℝ)
    (detS : ℝ) (S_inv : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt detS)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * mahalanobisSq z_tilde z_hat S_inv)
@[simp] theorem gaussianInnovationDensity_def (m : ℕ) (z_tilde z_hat : Fin m → ℝ)
    (detS : ℝ) (S_inv : Matrix (Fin m) (Fin m) ℝ) :
    gaussianInnovationDensity m z_tilde z_hat detS S_inv =
      ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt detS)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * mahalanobisSq z_tilde z_hat S_inv) := rfl
/-- When $\det \mathbf{S} > 0$, the multivariate Gaussian innovation density is positive. -/
theorem gaussianInnovationDensity_pos (m : ℕ) (z_tilde z_hat : Fin m → ℝ)
    (detS : ℝ) (S_inv : Matrix (Fin m) (Fin m) ℝ) (hdet : 0 < detS) :
    0 < gaussianInnovationDensity m z_tilde z_hat detS S_inv := by
  unfold gaussianInnovationDensity
  refine mul_pos (inv_pos.mpr (mul_pos ?_ (Real.sqrt_pos.mpr hdet))) (Real.exp_pos _)
  exact Real.rpow_pos_of_pos (by positivity) _
/-- Negative log of the Gaussian innovation density decomposes into normalizing constant,
log-determinant, and half the Mahalanobis squared distance. -/
theorem neg_log_gaussianInnovationDensity (m : ℕ) (z_tilde z_hat : Fin m → ℝ)
    (detS : ℝ) (S_inv : Matrix (Fin m) (Fin m) ℝ) (hdet : 0 < detS) :
    -Real.log (gaussianInnovationDensity m z_tilde z_hat detS S_inv) =
      ((m : ℝ) / 2) * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log detS +
        (1 / 2 : ℝ) * mahalanobisSq z_tilde z_hat S_inv := by
  unfold gaussianInnovationDensity
  have h2pi : 0 < (2 * Real.pi : ℝ) := by positivity
  have hpow : 0 < (2 * Real.pi : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have hsqrt : 0 < Real.sqrt detS := Real.sqrt_pos.mpr hdet
  have hinv : 0 < ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt detS)⁻¹ :=
    inv_pos.mpr (mul_pos hpow hsqrt)
  rw [Real.log_mul hinv.ne' (Real.exp_pos _).ne', Real.log_inv,
    Real.log_mul hpow.ne' hsqrt.ne', Real.log_rpow h2pi, Real.log_sqrt hdet.le, Real.log_exp]
  ring
/-- Clutter-and-birth likelihood ratio formula from Appendix A (``). -/
noncomputable def appenALikelihood (N : ℕ)
    (P_phi p_t Δ δ v : Fin N → ℝ) (P_d lam_f p_f lam_v p_v : ℝ) : ℝ :=
  ∏ n : Fin N, (P_phi n) ^ (Δ n) * (((P_d * p_t n) / (lam_f * p_f)) ^ (δ n) *
    ((lam_v * p_v) / (lam_f * p_f)) ^ (v n)) ^ (1 - Δ n)
@[simp] theorem appenALikelihood_def (N : ℕ)
    (P_phi p_t Δ δ v : Fin N → ℝ) (P_d lam_f p_f lam_v p_v : ℝ) :
    appenALikelihood N P_phi p_t Δ δ v P_d lam_f p_f lam_v p_v = ∏ n : Fin N,
      (P_phi n) ^ (Δ n) * (((P_d * p_t n) / (lam_f * p_f)) ^ (δ n) *
        ((lam_v * p_v) / (lam_f * p_f)) ^ (v n)) ^ (1 - Δ n) := rfl
/-- Strict positivity of the Appendix A likelihood product when all probabilities, intensities,
and densities are positive. -/
theorem appenALikelihood_pos (N : ℕ)
    (P_phi p_t Δ δ v : Fin N → ℝ) (P_d lam_f p_f lam_v p_v : ℝ)
    (hP_phi : ∀ n, 0 < P_phi n) (hp_t : ∀ n, 0 < p_t n) (hP_d : 0 < P_d)
    (hlam_f : 0 < lam_f) (hp_f : 0 < p_f) (hlam_v : 0 < lam_v) (hp_v : 0 < p_v) :
    0 < appenALikelihood N P_phi p_t Δ δ v P_d lam_f p_f lam_v p_v := by
  unfold appenALikelihood
  refine Finset.prod_pos fun n _ => ?_
  have h1 : 0 < (P_d * p_t n) / (lam_f * p_f) :=
    div_pos (mul_pos hP_d (hp_t n)) (mul_pos hlam_f hp_f)
  have h2 : 0 < (lam_v * p_v) / (lam_f * p_f) :=
    div_pos (mul_pos hlam_v hp_v) (mul_pos hlam_f hp_f)
  exact mul_pos (Real.rpow_pos_of_pos (hP_phi n) _)
    (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)) _)
/-- Exact negative log-likelihood cost decomposition $C_{(\tau, \mathbf{s}, \mathbf{r})} =
-\log L_{(\tau, \mathbf{s}, \mathbf{r})}$ of the Appendix A likelihood product. -/
theorem neg_log_appenALikelihood (N : ℕ)
    (P_phi p_t Δ δ v : Fin N → ℝ) (P_d lam_f p_f lam_v p_v : ℝ)
    (hP_phi : ∀ n, 0 < P_phi n) (hp_t : ∀ n, 0 < p_t n) (hP_d : 0 < P_d)
    (hlam_f : 0 < lam_f) (hp_f : 0 < p_f) (hlam_v : 0 < lam_v) (hp_v : 0 < p_v) :
    -Real.log (appenALikelihood N P_phi p_t Δ δ v P_d lam_f p_f lam_v p_v) = ∑ n : Fin N,
        (-Δ n * Real.log (P_phi n) - (1 - Δ n) *
          (δ n * Real.log ((P_d * p_t n) / (lam_f * p_f)) +
            v n * Real.log ((lam_v * p_v) / (lam_f * p_f)))) := by
  unfold appenALikelihood
  have h1 : ∀ n, 0 < (P_d * p_t n) / (lam_f * p_f) :=
    fun n => div_pos (mul_pos hP_d (hp_t n)) (mul_pos hlam_f hp_f)
  have h2 : 0 < (lam_v * p_v) / (lam_f * p_f) :=
    div_pos (mul_pos hlam_v hp_v) (mul_pos hlam_f hp_f)
  have hfactor : ∀ n : Fin N, 0 < (P_phi n) ^ (Δ n) *
      (((P_d * p_t n) / (lam_f * p_f)) ^ (δ n) *
        ((lam_v * p_v) / (lam_f * p_f)) ^ (v n)) ^ (1 - Δ n) := fun n =>
    mul_pos (Real.rpow_pos_of_pos (hP_phi n) _)
      (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (h1 n) _) (Real.rpow_pos_of_pos h2 _)) _)
  rw [Real.log_prod (fun n _ => (hfactor n).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hr1 : 0 < (P_phi n) ^ (Δ n) := Real.rpow_pos_of_pos (hP_phi n) _
  have hr2 : 0 < ((P_d * p_t n) / (lam_f * p_f)) ^ (δ n) := Real.rpow_pos_of_pos (h1 n) _
  have hr3 : 0 < ((lam_v * p_v) / (lam_f * p_f)) ^ (v n) := Real.rpow_pos_of_pos h2 _
  have hr23 : 0 < (((P_d * p_t n) / (lam_f * p_f)) ^ (δ n) *
      ((lam_v * p_v) / (lam_f * p_f)) ^ (v n)) ^ (1 - Δ n) :=
    Real.rpow_pos_of_pos (mul_pos hr2 hr3) _
  rw [Real.log_mul hr1.ne' hr23.ne', Real.log_rpow (hP_phi n),
    Real.log_rpow (mul_pos hr2 hr3), Real.log_mul hr2.ne' hr3.ne',
    Real.log_rpow (h1 n), Real.log_rpow h2]
  ring
/-- Under uniform clutter and birth spatial densities $p_f = p_v = 1 / V$ with $V \ne 0$, the
birth-to-clutter ratio is $\lambda_v / \lambda_f$ and detection ratio is $P_d V p_t / \lambda_f$. -/
theorem appenALikelihood_uniform_surveillance_volume (N : ℕ)
    (P_phi p_t Δ δ v : Fin N → ℝ) (P_d lam_f lam_v V : ℝ) (hV : V ≠ 0) :
    appenALikelihood N P_phi p_t Δ δ v P_d lam_f (1 / V) lam_v (1 / V) = ∏ n : Fin N,
        (P_phi n) ^ (Δ n) *
          (((P_d * V * p_t n) / lam_f) ^ (δ n) * (lam_v / lam_f) ^ (v n)) ^ (1 - Δ n) := by
  unfold appenALikelihood; refine Finset.prod_congr rfl fun n _ => ?_
  have h1 : (P_d * p_t n) / (lam_f * (1 / V)) = (P_d * V * p_t n) / lam_f := by field_simp [hV]
  have h2 : (lam_v * (1 / V)) / (lam_f * (1 / V)) = lam_v / lam_f := by field_simp [hV]
  rw [h1, h2]

/-! #### Appendix A $n$-Step Ahead Pseudo-Measurement Prediction & Innovation Covariance -/
/-- Recursive $n$-step state transition matrix product $\Phi_n = F_n F_{n-1} \cdots F_1$. -/
def nStepTransition {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | n + 1 => F (n + 1) * nStepTransition F n
@[simp] theorem nStepTransition_zero {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    nStepTransition F 0 = 1 := rfl
@[simp] theorem nStepTransition_succ {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    nStepTransition F (n + 1) = F (n + 1) * nStepTransition F n := rfl
/-- Suffix transition matrix product $\Phi(j, n) = \prod_{i=j+1}^n F_i$. -/
def suffixTransitionProd {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (j : ℕ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | n + 1 => if j < n + 1 then F (n + 1) * suffixTransitionProd F j n else 1
@[simp] theorem suffixTransitionProd_zero {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (j : ℕ) :
    suffixTransitionProd F j 0 = 1 := rfl
@[simp] theorem suffixTransitionProd_zero_left {d : ℕ}
    (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    suffixTransitionProd F 0 n = nStepTransition F n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [suffixTransitionProd, nStepTransition, ih]
@[simp] theorem suffixTransitionProd_self {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    suffixTransitionProd F n n = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [suffixTransitionProd]
theorem suffixTransitionProd_of_lt {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {j n : ℕ} (h : j < n + 1) :
    suffixTransitionProd F j (n + 1) = F (n + 1) * suffixTransitionProd F j n := by
  simp [suffixTransitionProd, h]
/-- Recursive $n$-step ahead predicted state mean $\hat{\mathbf{x}}_{k+n|k}$. -/
def nStepPredState {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => x₀
  | n + 1 => (F (n + 1)).mulVec (nStepPredState F x₀ n)
@[simp] theorem nStepPredState_zero {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    nStepPredState F x₀ 0 = x₀ := rfl
@[simp] theorem nStepPredState_succ {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (n : ℕ) :
    nStepPredState F x₀ (n + 1) = (F (n + 1)).mulVec (nStepPredState F x₀ n) := rfl
/-- Recursive $n$-step ahead predicted state covariance $\mathbf{P}_{k+n|k}$. -/
def nStepPredCov {d : ℕ} (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => P₀
  | n + 1 => F (n + 1) * nStepPredCov F Q P₀ n * (F (n + 1)).transpose + Q (n + 1)
@[simp] theorem nStepPredCov_zero {d : ℕ} (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) : nStepPredCov F Q P₀ 0 = P₀ := rfl
@[simp] theorem nStepPredCov_succ {d : ℕ} (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : nStepPredCov F Q P₀ (n + 1) =
      F (n + 1) * nStepPredCov F Q P₀ n * (F (n + 1)).transpose + Q (n + 1) := rfl
/-- $n$-step ahead pseudo-measurement prediction $\hat{\mathbf{z}}_n$. -/
def pseudoMeasPred {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (n : ℕ) : Fin m → ℝ :=
  (H n).mulVec (nStepPredState F x₀ n)
@[simp] theorem pseudoMeasPred_def {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (n : ℕ) :
    pseudoMeasPred H F x₀ n = (H n).mulVec (nStepPredState F x₀ n) := rfl
/-- $n$-step ahead pseudo-measurement innovation covariance
$\mathbf{S}_n = \mathbf{H}_n \mathbf{P}_{k+n|k} \mathbf{H}_n' + \mathbf{R}_n$. -/
def pseudoInnovCov {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  H n * nStepPredCov F Q P₀ n * (H n).transpose + R n
@[simp] theorem pseudoInnovCov_def {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    pseudoInnovCov H F Q R P₀ n = H n * nStepPredCov F Q P₀ n * (H n).transpose + R n := rfl
/-- Closed-form matrix product identity for the $n$-step ahead predicted state mean. -/
theorem nStepPredState_eq_closedForm {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (n : ℕ) : nStepPredState F x₀ n = (nStepTransition F n).mulVec x₀ := by
  induction n with
  | zero => simp [nStepPredState, nStepTransition]
  | succ n ih => rw [nStepPredState_succ, ih, nStepTransition_succ, Matrix.mulVec_mulVec]
/-- Closed-form matrix product formula for the $n$-step ahead pseudo-measurement prediction. -/
theorem pseudoMeasPred_eq_closedForm {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (n : ℕ) :
    pseudoMeasPred H F x₀ n = (H n * nStepTransition F n).mulVec x₀ := by
  rw [pseudoMeasPred, nStepPredState_eq_closedForm, Matrix.mulVec_mulVec]
/-- Base case $n = 1$ for the pseudo-measurement prediction. -/
theorem pseudoMeasPred_one {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    pseudoMeasPred H F x₀ 1 = (H 1 * F 1).mulVec x₀ := by
  rw [pseudoMeasPred_eq_closedForm]; simp [nStepTransition]
/-- Closed-form expansion of the $n$-step ahead predicted state covariance. -/
theorem nStepPredCov_eq_closedForm {d : ℕ} (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : nStepPredCov F Q P₀ n =
      nStepTransition F n * P₀ * (nStepTransition F n).transpose + ∑ j ∈ Finset.Icc 1 n,
          suffixTransitionProd F j n * Q j * (suffixTransitionProd F j n).transpose := by
  induction n with
  | zero => simp [nStepPredCov, nStepTransition]
  | succ n ih =>
    rw [nStepPredCov_succ, ih, Matrix.mul_add, Matrix.add_mul]
    have hfirst : F (n + 1) * (nStepTransition F n * P₀ * (nStepTransition F n).transpose) *
            (F (n + 1)).transpose =
          nStepTransition F (n + 1) * P₀ * (nStepTransition F (n + 1)).transpose := by
      rw [nStepTransition_succ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hsum : F (n + 1) * (∑ j ∈ Finset.Icc 1 n,
            suffixTransitionProd F j n * Q j * (suffixTransitionProd F j n).transpose) *
          (F (n + 1)).transpose + Q (n + 1) = ∑ j ∈ Finset.Icc 1 (n + 1),
        suffixTransitionProd F j (n + 1) * Q j * (suffixTransitionProd F j (n + 1)).transpose := by
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, suffixTransitionProd_self]
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      rw [Finset.mul_sum, Finset.sum_mul, add_comm (Q (n + 1))]
      refine congrArg (· + Q (n + 1)) (Finset.sum_congr rfl fun j hj => ?_)
      have hjlt : j < n + 1 := by simp only [Finset.mem_Icc] at hj; omega
      rw [suffixTransitionProd_of_lt F hjlt, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hfirst, add_assoc, hsum]
/-- Closed-form expansion of the $n$-step innovation covariance $\mathbf{S}_n$ ($n \ge 1$). -/
theorem pseudoInnovCov_eq_closedForm {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) {n : ℕ} (hn : 1 ≤ n) : pseudoInnovCov H F Q R P₀ n =
      H n * nStepTransition F n * P₀ * (nStepTransition F n).transpose * (H n).transpose + H n *
          (∑ j ∈ Finset.Ico 1 n,
            suffixTransitionProd F j n * Q j * (suffixTransitionProd F j n).transpose + Q n) *
          (H n).transpose + R n := by
  unfold pseudoInnovCov; rw [nStepPredCov_eq_closedForm]
  have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnotmem : n ∉ Finset.Ico 1 n := by simp
  rw [hsplit, Finset.sum_insert hnotmem, suffixTransitionProd_self]
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  rw [add_comm (Q n), Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
/-- Base case $n = 1$ for the innovation covariance in Appendix A. -/
theorem pseudoInnovCov_one {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) : pseudoInnovCov H F Q R P₀ 1 =
      H 1 * F 1 * P₀ * (F 1).transpose * (H 1).transpose + H 1 * Q 1 * (H 1).transpose + R 1 := by
  rw [pseudoInnovCov_eq_closedForm H F Q R P₀ le_rfl]; simp [nStepTransition]
/-- Multi-step linear state evolution $\mathbf{x}_{k+n}$. -/
def nStepStateEvolution {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (w : ℕ → (Fin d → ℝ)) : ℕ → (Fin d → ℝ)
  | 0 => x₀
  | n + 1 => (F (n + 1)).mulVec (nStepStateEvolution F x₀ w n) + w (n + 1)
/-- Multi-step measurement realization $\mathbf{z}_{k+n}$. -/
def nStepMeasEvolution {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (w : ℕ → (Fin d → ℝ)) (v : ℕ → (Fin m → ℝ)) (n : ℕ) : Fin m → ℝ :=
  (H n).mulVec (nStepStateEvolution F x₀ w n) + v n
private theorem mulVec_sum {m d : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin d) ℝ)
    (s : Finset α) (f : α → Fin d → ℝ) : M.mulVec (∑ a ∈ s, f a) = ∑ a ∈ s, M.mulVec (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]
/-- Exact closed-form formula for the $n$-step state evolution. -/
theorem nStepStateEvolution_eq_closedForm {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (w : ℕ → (Fin d → ℝ)) (n : ℕ) : nStepStateEvolution F x₀ w n =
      (nStepTransition F n).mulVec x₀ +
        ∑ j ∈ Finset.Icc 1 n, (suffixTransitionProd F j n).mulVec (w j) := by
  induction n with
  | zero => simp [nStepStateEvolution, nStepTransition]
  | succ n ih =>
    simp only [nStepStateEvolution]
    rw [ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← nStepTransition_succ]
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, suffixTransitionProd_self, Matrix.one_mulVec]
    have hsum : (F (n + 1)).mulVec (∑ j ∈ Finset.Icc 1 n, (suffixTransitionProd F j n).mulVec (w j))
        = ∑ j ∈ Finset.Icc 1 n, (suffixTransitionProd F j (n + 1)).mulVec (w j) := by
      rw [mulVec_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n + 1 := by simp only [Finset.mem_Icc] at hj; omega
      rw [Matrix.mulVec_mulVec, ← suffixTransitionProd_of_lt F hjlt]
    rw [hsum]; abel
/-- Exact innovation residual decomposition $\mathbf{z}_{k+n} - \hat{\mathbf{z}}_n$. -/
theorem nStepMeasEvolution_sub_pseudoMeasPred {m d : ℕ}
    (H : ℕ → Matrix (Fin m) (Fin d) ℝ) (F : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (x₀ x_hat : Fin d → ℝ) (w : ℕ → (Fin d → ℝ)) (v : ℕ → (Fin m → ℝ)) (n : ℕ) :
    nStepMeasEvolution H F x₀ w v n - pseudoMeasPred H F x_hat n =
      (H n * nStepTransition F n).mulVec (x₀ - x_hat) +
        (H n).mulVec (∑ j ∈ Finset.Icc 1 n, (suffixTransitionProd F j n).mulVec (w j)) + v n := by
  unfold nStepMeasEvolution
  rw [nStepStateEvolution_eq_closedForm, pseudoMeasPred_eq_closedForm, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
/-- Symmetry of the $n$-step predicted state covariance when $\mathbf{P}_0$ and $\mathbf{Q}_j$
are symmetric. -/
theorem nStepPredCov_isSymm {d : ℕ} (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (hP₀ : P₀.IsSymm) (hQ : ∀ n, (Q n).IsSymm) (n : ℕ) :
    (nStepPredCov F Q P₀ n).IsSymm := by
  induction n with
  | zero => exact hP₀
  | succ n ih =>
    rw [nStepPredCov_succ]; refine Matrix.IsSymm.add ?_ (hQ (n + 1))
    change (F (n + 1) * nStepPredCov F Q P₀ n * (F (n + 1)).transpose).transpose =
      F (n + 1) * nStepPredCov F Q P₀ n * (F (n + 1)).transpose
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ih.eq]
    simp only [Matrix.mul_assoc]
/-- Symmetry of the $n$-step ahead pseudo-measurement innovation covariance $\mathbf{S}_n$. -/
theorem pseudoInnovCov_isSymm {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (hP₀ : P₀.IsSymm) (hQ : ∀ k, (Q k).IsSymm) (hR : ∀ k, (R k).IsSymm) (n : ℕ) :
    (pseudoInnovCov H F Q R P₀ n).IsSymm := by
  unfold pseudoInnovCov; refine Matrix.IsSymm.add ?_ (hR n)
  have hPn := nStepPredCov_isSymm F Q P₀ hP₀ hQ n
  change (H n * nStepPredCov F Q P₀ n * (H n).transpose).transpose =
    H n * nStepPredCov F Q P₀ n * (H n).transpose
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPn.eq]
  simp only [Matrix.mul_assoc]
private theorem dotProduct_conj_transpose {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin m → ℝ) :
    dotProduct x ((A * M * A.transpose).mulVec x) =
      dotProduct (A.transpose.mulVec x) (M.mulVec (A.transpose.mulVec x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
/-- Positive semidefiniteness of the $n$-step ahead predicted state covariance. -/
theorem nStepPredCov_quadratic_nonneg {d : ℕ} (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (hP₀ : ∀ x, 0 ≤ dotProduct x (P₀.mulVec x))
    (hQ : ∀ k x, 0 ≤ dotProduct x ((Q k).mulVec x)) (n : ℕ) (x : Fin d → ℝ) :
    0 ≤ dotProduct x ((nStepPredCov F Q P₀ n).mulVec x) := by
  induction n generalizing x with
  | zero => exact hP₀ x
  | succ n ih =>
    rw [nStepPredCov_succ, Matrix.add_mulVec, dotProduct_add,
      dotProduct_conj_transpose (F (n + 1)) (nStepPredCov F Q P₀ n) x]
    exact add_nonneg (ih ((F (n + 1)).transpose.mulVec x)) (hQ (n + 1) x)
/-- Strict positive definiteness of $\mathbf{S}_n$ whenever $\mathbf{P}_0 \succeq 0$,
$\mathbf{Q}_k \succeq 0$, and $\mathbf{R}_n \succ 0$. -/
theorem pseudoInnovCov_quadratic_pos {m d : ℕ} (H : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (F Q : ℕ → Matrix (Fin d) (Fin d) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (P₀ : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (hP₀ : ∀ x, 0 ≤ dotProduct x (P₀.mulVec x))
    (hQ : ∀ k x, 0 ≤ dotProduct x ((Q k).mulVec x))
    (hRn : ∀ y, y ≠ 0 → 0 < dotProduct y ((R n).mulVec y)) (y : Fin m → ℝ) (hy : y ≠ 0) :
    0 < dotProduct y ((pseudoInnovCov H F Q R P₀ n).mulVec y) := by
  unfold pseudoInnovCov
  rw [Matrix.add_mulVec, dotProduct_add, dotProduct_conj_transpose (H n) (nStepPredCov F Q P₀ n) y]
  exact add_pos_of_nonneg_of_pos
    (nStepPredCov_quadratic_nonneg F Q P₀ hP₀ hQ n ((H n).transpose.mulVec y)) (hRn y hy)

/-! ### Part 3: Section 3.1 — Randomized Data Association via LP Relaxation & Proposition 2 -/
/-- Box constraint $0 \le \tilde{\rho}(\tau, \mathbf{s}, \mathbf{r}) \le 1$ of the LP relaxation. -/
def IsUnitIntervalAssignment {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) : Prop :=
  ∀ τ s r, 0 ≤ ρ τ s r ∧ ρ τ s r ≤ 1
@[simp] theorem isUnitIntervalAssignment_iff {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) :
    IsUnitIntervalAssignment ρ ↔ ∀ τ s r, 0 ≤ ρ τ s r ∧ ρ τ s r ≤ 1 := Iff.rfl
/-- Feasibility of a randomized data association distribution in the LP relaxation. -/
def IsLPFeasible {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) : Prop :=
  HasUnitTargetSum ρ ∧ HasUnitMeasSum ρ ∧ IsUnitIntervalAssignment ρ
@[simp] theorem isLPFeasible_iff {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R) :
    IsLPFeasible ρ ↔
      HasUnitTargetSum ρ ∧ HasUnitMeasSum ρ ∧ IsUnitIntervalAssignment ρ :=
  Iff.rfl
/-- Global optimality of an LP relaxation solution $\tilde{\rho}$ for cost function `c`. -/
def IsLPOptimal {T N : ℕ} {S R : Fin N → ℕ} (c ρ : HypothesisMap T N S R) : Prop :=
  IsLPFeasible ρ ∧ ∀ ρ', IsLPFeasible ρ' → mhtLinearCost c ρ ≤ mhtLinearCost c ρ'
@[simp] theorem isLPOptimal_iff {T N : ℕ} {S R : Fin N → ℕ} (c ρ : HypothesisMap T N S R) :
    IsLPOptimal c ρ ↔
      IsLPFeasible ρ ∧ ∀ ρ', IsLPFeasible ρ' → mhtLinearCost c ρ ≤ mhtLinearCost c ρ' := Iff.rfl
/-- Automatic upper bound $\tilde{\rho}(\tau, \mathbf{s}, \mathbf{r}) \le 1$ on confirmed tracks. -/
theorem le_one_of_nonneg_of_hasUnitTargetSum {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) (hnonneg : ∀ τ s r, 0 ≤ ρ τ s r)
    (htarget : HasUnitTargetSum ρ) (τ : Fin T) (s : ModelTuple N S) (r : MeasTuple N R) :
    ρ τ.succ s r ≤ 1 := by
  have h1 : ρ τ.succ s r ≤ ∑ r' : MeasTuple N R, ρ τ.succ s r' :=
    Finset.single_le_sum (fun r' _ => hnonneg τ.succ s r') (Finset.mem_univ r)
  have h2 : (∑ r' : MeasTuple N R, ρ τ.succ s r') ≤
      ∑ s' : ModelTuple N S, ∑ r' : MeasTuple N R, ρ τ.succ s' r' :=
    Finset.single_le_sum (fun s' _ => Finset.sum_nonneg fun r' _ => hnonneg τ.succ s' r')
      (Finset.mem_univ s)
  linarith [htarget τ]
/-- Automatic upper bound $\tilde{\rho}(\tau, \mathbf{s}, \mathbf{r}) \le 1$ for any hypothesis
using a real measurement $r(n) = r_n + 1$. -/
theorem le_one_of_nonneg_of_hasUnitMeasSum {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) (hnonneg : ∀ τ s r, 0 ≤ ρ τ s r)
    (hmeas : HasUnitMeasSum ρ) (τ : Fin (T + 1)) (s : ModelTuple N S) (r : MeasTuple N R)
    (n : Fin N) (r_n : Fin (R n)) (hr : r n = r_n.succ) : ρ τ s r ≤ 1 := by
  have hmem : r ∈ Finset.univ.filter (fun r' : MeasTuple N R => r' n = r_n.succ) := by simp [hr]
  have h1 : ρ τ s r ≤
      ∑ r' ∈ Finset.univ.filter (fun r' : MeasTuple N R => r' n = r_n.succ), ρ τ s r' :=
    Finset.single_le_sum (fun r' _ => hnonneg τ s r') hmem
  have h2 : (∑ r' ∈ Finset.univ.filter (fun r' : MeasTuple N R => r' n = r_n.succ), ρ τ s r') ≤
      ∑ s' : ModelTuple N S,
        ∑ r' ∈ Finset.univ.filter (fun r' : MeasTuple N R => r' n = r_n.succ), ρ τ s' r' :=
    Finset.single_le_sum (fun s' _ => Finset.sum_nonneg fun r' _ => hnonneg τ s' r')
      (Finset.mem_univ s)
  have h3 : (∑ s' : ModelTuple N S,
        ∑ r' ∈ Finset.univ.filter (fun r' : MeasTuple N R => r' n = r_n.succ), ρ τ s' r') ≤
      ∑ τ' : Fin (T + 1), ∑ s' : ModelTuple N S,
        ∑ r' ∈ Finset.univ.filter (fun r' : MeasTuple N R => r' n = r_n.succ), ρ τ' s' r' :=
    Finset.single_le_sum
      (fun τ' _ => Finset.sum_nonneg fun s' _ => Finset.sum_nonneg fun r' _ => hnonneg τ' s' r')
      (Finset.mem_univ τ)
  linarith [hmeas n r_n]
/-- Every binary assignment satisfies the unit interval box constraint. -/
theorem IsBinaryAssignment.isUnitIntervalAssignment {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hbin : IsBinaryAssignment ρ) : IsUnitIntervalAssignment ρ := by
  intro τ s r; rcases hbin τ s r with h0 | h1
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
/-- Every feasible 0-1 IP solution is a feasible LP relaxation solution. -/
theorem IsIPFeasible.isLPFeasible {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (h : IsIPFeasible ρ) : IsLPFeasible ρ :=
  ⟨h.1, h.2.1, h.2.2.isUnitIntervalAssignment⟩
/-- Expected value of the log-posterior under independent Bernoulli association decisions. -/
noncomputable def expectedLogPosterior {T N : ℕ} {S R : Fin N → ℕ}
    (L P : HypothesisMap T N S R) : ℝ :=
  ∑ τ : Fin (T + 1), ∑ s : ModelTuple N S, ∑ r : MeasTuple N R,
    (P τ s r * (Real.log (L τ s r) * 1) + (1 - P τ s r) * (Real.log (L τ s r) * 0))
/-- Maximizing expected log-posterior is equivalent to minimizing linear cost. -/
theorem expectedLogPosterior_eq_neg_mhtLinearCost {T N : ℕ} {S R : Fin N → ℕ}
    (L P : HypothesisMap T N S R) :
    expectedLogPosterior L P = -mhtLinearCost (logLikelihoodCost L) P := by
  unfold expectedLogPosterior mhtLinearCost logLikelihoodCost
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_; ring
/-- Proposition 2 (cost minimization form): the optimal LP objective value is less than or equal
to the objective value of any feasible 0-1 IP solution. -/
theorem proposition_2_lp_le_ip {T N : ℕ} {S R : Fin N → ℕ}
    (c ρ_lp ρ_ip : HypothesisMap T N S R) (hlp : IsLPOptimal c ρ_lp) (hip : IsIPFeasible ρ_ip) :
    mhtLinearCost c ρ_lp ≤ mhtLinearCost c ρ_ip := hlp.2 ρ_ip hip.isLPFeasible
/-- Proposition 2 (expected log-posterior maximization form): the optimal LP expected log-posterior
is not worse than that of any feasible 0-1 IP solution. -/
theorem proposition_2_expected_log_posterior_ge {T N : ℕ} {S R : Fin N → ℕ}
    (L ρ_lp ρ_ip : HypothesisMap T N S R)
    (hlp : IsLPOptimal (logLikelihoodCost L) ρ_lp) (hip : IsIPFeasible ρ_ip) :
    expectedLogPosterior L ρ_ip ≤ expectedLogPosterior L ρ_lp := by
  rw [expectedLogPosterior_eq_neg_mhtLinearCost, expectedLogPosterior_eq_neg_mhtLinearCost,
    neg_le_neg_iff]
  exact proposition_2_lp_le_ip (logLikelihoodCost L) ρ_lp ρ_ip hlp hip

/-! ### Part 4: Sections 3.2 & 3.3 — Marginal Target-Measurement & Target-Model Probabilities -/
/-- Marginal target-measurement association probability at scan $n$. -/
def scanMeasAssocProb {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R)
    (n : Fin N) (τ : Fin (T + 1)) (r_n : Fin (R n + 1)) : ℝ :=
  ∑ s : ModelTuple N S, ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n), ρ τ s r
@[simp] theorem scanMeasAssocProb_def {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R)
    (n : Fin N) (τ : Fin (T + 1)) (r_n : Fin (R n + 1)) : scanMeasAssocProb ρ n τ r_n =
      ∑ s : ModelTuple N S,
        ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n), ρ τ s r := rfl
/-- First-scan marginal target-measurement association probability $P_{\tau, r_1}^h$. -/
def measAssocProb {T N : ℕ} {S R : Fin (N + 1) → ℕ} (ρ : HypothesisMap T (N + 1) S R)
    (τ : Fin (T + 1)) (r₁ : Fin (R 0 + 1)) : ℝ := scanMeasAssocProb ρ 0 τ r₁
@[simp] theorem measAssocProb_def {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin (T + 1)) (r₁ : Fin (R 0 + 1)) :
    measAssocProb ρ τ r₁ = scanMeasAssocProb ρ 0 τ r₁ := rfl
/-- Marginal target-model probability at scan $n$. -/
def scanModelProb {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R)
    (n : Fin N) (τ : Fin (T + 1)) (s_n : Fin (S n)) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : ModelTuple N S => s n = s_n), ∑ r : MeasTuple N R, ρ τ s r
@[simp] theorem scanModelProb_def {T N : ℕ} {S R : Fin N → ℕ} (ρ : HypothesisMap T N S R)
    (n : Fin N) (τ : Fin (T + 1)) (s_n : Fin (S n)) : scanModelProb ρ n τ s_n =
      ∑ s ∈ Finset.univ.filter (fun s : ModelTuple N S => s n = s_n),
        ∑ r : MeasTuple N R, ρ τ s r := rfl
/-- First-scan marginal target-model probability $P_{\tau, s_1}^f$. -/
def modelAssocProb {T N : ℕ} {S R : Fin (N + 1) → ℕ} (ρ : HypothesisMap T (N + 1) S R)
    (τ : Fin (T + 1)) (s₁ : Fin (S 0)) : ℝ := scanModelProb ρ 0 τ s₁
@[simp] theorem modelAssocProb_def {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    (ρ : HypothesisMap T (N + 1) S R) (τ : Fin (T + 1)) (s₁ : Fin (S 0)) :
    modelAssocProb ρ τ s₁ = scanModelProb ρ 0 τ s₁ := rfl
/-- Nonnegativity of marginal target-measurement association probabilities. -/
theorem scanMeasAssocProb_nonneg {T N : ℕ} {S R : Fin N → ℕ} {ρ : HypothesisMap T N S R}
    (hlp : IsLPFeasible ρ) (n : Fin N) (τ : Fin (T + 1)) (r_n : Fin (R n + 1)) :
    0 ≤ scanMeasAssocProb ρ n τ r_n :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ => (hlp.2.2 τ s r).1
/-- Nonnegativity of marginal target-model probabilities. -/
theorem scanModelProb_nonneg {T N : ℕ} {S R : Fin N → ℕ} {ρ : HypothesisMap T N S R}
    (hlp : IsLPFeasible ρ) (n : Fin N) (τ : Fin (T + 1)) (s_n : Fin (S n)) :
    0 ≤ scanModelProb ρ n τ s_n :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ => (hlp.2.2 τ s r).1
/-- Fiberwise marginalization identity for measurement probabilities. -/
theorem sum_scanMeasAssocProb_eq_total {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) (n : Fin N) (τ : Fin (T + 1)) :
    ∑ r_n : Fin (R n + 1), scanMeasAssocProb ρ n τ r_n =
      ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, ρ τ s r := by
  unfold scanMeasAssocProb; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
/-- Fiberwise marginalization identity for model probabilities. -/
theorem sum_scanModelProb_eq_total {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) (n : Fin N) (τ : Fin (T + 1)) :
    ∑ s_n : Fin (S n), scanModelProb ρ n τ s_n =
      ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, ρ τ s r := by
  unfold scanModelProb; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
/-- Grand-total marginalization identity: $\sum_{r_n=0}^{R_n} P_{\tau, r_n}^h =
\sum_{s_n=1}^{S_n} P_{\tau, s_n}^f$. -/
theorem sum_scanMeasAssocProb_eq_sum_scanModelProb {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) (n : Fin N) (τ : Fin (T + 1)) :
    ∑ r_n : Fin (R n + 1), scanMeasAssocProb ρ n τ r_n =
      ∑ s_n : Fin (S n), scanModelProb ρ n τ s_n := by
  rw [sum_scanMeasAssocProb_eq_total, sum_scanModelProb_eq_total]
/-- For every LP-feasible $\tilde{\rho}$ and confirmed target $\tau \ge 1$,
$\sum_{r_n=0}^{R_n} P_{\tau, r_n}^h = 1$. -/
theorem sum_scanMeasAssocProb_confirmed {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (n : Fin N) (τ : Fin T) :
    ∑ r_n : Fin (R n + 1), scanMeasAssocProb ρ n τ.succ r_n = 1 := by
  rw [sum_scanMeasAssocProb_eq_total]; exact hlp.1 τ
/-- For every LP-feasible $\tilde{\rho}$ and real measurement $r_n \ge 1$,
$\sum_{\tau=0}^T P_{\tau, r_n}^h = 1$. -/
theorem sum_scanMeasAssocProb_realMeas {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (n : Fin N) (r_n : Fin (R n)) :
    ∑ τ : Fin (T + 1), scanMeasAssocProb ρ n τ r_n.succ = 1 := hlp.2.1 n r_n
/-- For every LP-feasible $\tilde{\rho}$ and confirmed target $\tau \ge 1$,
$\sum_{s_n=1}^{S_n} P_{\tau, s_n}^f = 1$. -/
theorem sum_scanModelProb_confirmed {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (n : Fin N) (τ : Fin T) :
    ∑ s_n : Fin (S n), scanModelProb ρ n τ.succ s_n = 1 := by
  rw [sum_scanModelProb_eq_total]; exact hlp.1 τ
/-- For every LP-feasible $\tilde{\rho}$ and confirmed target $\tau \ge 1$,
$0 \le P_{\tau, r_n}^h \le 1$. -/
theorem scanMeasAssocProb_mem_unitInterval_confirmed {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (n : Fin N) (τ : Fin T)
    (r_n : Fin (R n + 1)) :
    0 ≤ scanMeasAssocProb ρ n τ.succ r_n ∧ scanMeasAssocProb ρ n τ.succ r_n ≤ 1 := by
  refine ⟨scanMeasAssocProb_nonneg hlp n τ.succ r_n, ?_⟩
  have hle : scanMeasAssocProb ρ n τ.succ r_n ≤
      ∑ r' : Fin (R n + 1), scanMeasAssocProb ρ n τ.succ r' :=
    Finset.single_le_sum (fun r' _ => scanMeasAssocProb_nonneg hlp n τ.succ r')
      (Finset.mem_univ r_n)
  linarith [sum_scanMeasAssocProb_confirmed hlp n τ]
/-- For every LP-feasible $\tilde{\rho}$ and confirmed target $\tau \ge 1$,
$0 \le P_{\tau, s_n}^f \le 1$. -/
theorem scanModelProb_mem_unitInterval_confirmed {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (n : Fin N) (τ : Fin T) (s_n : Fin (S n)) :
    0 ≤ scanModelProb ρ n τ.succ s_n ∧ scanModelProb ρ n τ.succ s_n ≤ 1 := by
  refine ⟨scanModelProb_nonneg hlp n τ.succ s_n, ?_⟩
  have hle : scanModelProb ρ n τ.succ s_n ≤ ∑ s' : Fin (S n), scanModelProb ρ n τ.succ s' :=
    Finset.single_le_sum (fun s' _ => scanModelProb_nonneg hlp n τ.succ s') (Finset.mem_univ s_n)
  linarith [sum_scanModelProb_confirmed hlp n τ]
/-- First-scan specialization: $\sum_{r_1=0}^{R_1} P_{\tau, r_1}^h = 1$ and
$\sum_{s_1=1}^{S_1} P_{\tau, s_1}^f = 1$ for confirmed targets $\tau \ge 1$. -/
theorem sum_measAssocProb_and_modelAssocProb_confirmed {T N : ℕ} {S R : Fin (N + 1) → ℕ}
    {ρ : HypothesisMap T (N + 1) S R} (hlp : IsLPFeasible ρ) (τ : Fin T) :
    (∑ r₁ : Fin (R 0 + 1), measAssocProb ρ τ.succ r₁ = 1) ∧
      (∑ s₁ : Fin (S 0), modelAssocProb ρ τ.succ s₁ = 1) :=
  ⟨sum_scanMeasAssocProb_confirmed hlp 0 τ, sum_scanModelProb_confirmed hlp 0 τ⟩

/-! ### Part 5: Section 3.4 & Appendix C — Proposition 3 (0-1 IP and LP Equivalence) -/
/-- Target-wise cost inner product $\mathbf{C}_\tau' \boldsymbol{\rho}_\tau$. -/
def targetLinearCost {T N : ℕ} {S R : Fin N → ℕ}
    (c ρ : HypothesisMap T N S R) (τ : Fin (T + 1)) : ℝ :=
  ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, c τ s r * ρ τ s r
@[simp] theorem targetLinearCost_def {T N : ℕ} {S R : Fin N → ℕ}
    (c ρ : HypothesisMap T N S R) (τ : Fin (T + 1)) :
    targetLinearCost c ρ τ = ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, c τ s r * ρ τ s r := rfl
/-- Total linear cost decomposes into dummy-track cost ($\tau = 0$) plus confirmed target costs. -/
theorem mhtLinearCost_eq_dummy_add_sum_confirmed {T N : ℕ} {S R : Fin N → ℕ}
    (c ρ : HypothesisMap T N S R) :
    mhtLinearCost c ρ = targetLinearCost c ρ 0 + ∑ τ : Fin T, targetLinearCost c ρ τ.succ := by
  unfold mhtLinearCost targetLinearCost; exact Fin.sum_univ_succ _
/-- Steady-state zero dummy-track cost condition $\mathbf{C}_0 = \mathbf{0}$. -/
def HasZeroDummyCost {T N : ℕ} {S R : Fin N → ℕ} (c : HypothesisMap T N S R) : Prop :=
  ∀ s r, c 0 s r = 0
@[simp] theorem hasZeroDummyCost_iff {T N : ℕ} {S R : Fin N → ℕ} (c : HypothesisMap T N S R) :
    HasZeroDummyCost c ↔ ∀ s r, c 0 s r = 0 := Iff.rfl
theorem targetLinearCost_zero_of_hasZeroDummyCost {T N : ℕ} {S R : Fin N → ℕ}
    {c : HypothesisMap T N S R} (hc₀ : HasZeroDummyCost c) (ρ : HypothesisMap T N S R) :
    targetLinearCost c ρ 0 = 0 := by
  unfold targetLinearCost
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => ?_; rw [hc₀ s r, zero_mul]
/-- If an LP-feasible $\rho$ assigns probability $1$ to $(s_0, r_0)$ on confirmed target $\tau$,
then $\rho(\tau, s, r) = 0$ for all $(s, r) \ne (s_0, r_0)$. -/
theorem lpFeasible_eq_zero_of_ne_of_eq_one {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (τ : Fin T)
    (s₀ : ModelTuple N S) (r₀ : MeasTuple N R) (hone : ρ τ.succ s₀ r₀ = 1)
    (s : ModelTuple N S) (r : MeasTuple N R) (hne : (s, r) ≠ (s₀, r₀)) : ρ τ.succ s r = 0 := by
  by_contra hpos_ne
  have hpos : 0 < ρ τ.succ s r := lt_of_le_of_ne (hlp.2.2 τ.succ s r).1 (Ne.symm hpos_ne)
  by_cases hs : s = s₀
  · subst hs; have hr : r ≠ r₀ := fun h => hne (by rw [h])
    have hpair : ρ τ.succ s r + ρ τ.succ s r₀ ≤ ∑ r' : MeasTuple N R, ρ τ.succ s r' := by
      have hsub : ({r, r₀} : Finset (MeasTuple N R)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r' _ _ => (hlp.2.2 τ.succ s r').1
      rwa [Finset.sum_pair hr] at hsum_pair
    have htotal : (∑ r' : MeasTuple N R, ρ τ.succ s r') ≤
        ∑ s' : ModelTuple N S, ∑ r' : MeasTuple N R, ρ τ.succ s' r' := Finset.single_le_sum
        (fun s' _ => Finset.sum_nonneg fun r' _ => (hlp.2.2 τ.succ s' r').1) (Finset.mem_univ s)
    linarith [hlp.1 τ]
  · have h1 : ρ τ.succ s r ≤ ∑ r' : MeasTuple N R, ρ τ.succ s r' :=
      Finset.single_le_sum (fun r' _ => (hlp.2.2 τ.succ s r').1) (Finset.mem_univ r)
    have h2 : ρ τ.succ s₀ r₀ ≤ ∑ r' : MeasTuple N R, ρ τ.succ s₀ r' :=
      Finset.single_le_sum (fun r' _ => (hlp.2.2 τ.succ s₀ r').1) (Finset.mem_univ r₀)
    have hpair : (∑ r' : MeasTuple N R, ρ τ.succ s r') + (∑ r' : MeasTuple N R, ρ τ.succ s₀ r') ≤
          ∑ s' : ModelTuple N S, ∑ r' : MeasTuple N R, ρ τ.succ s' r' := by
      have hsub : ({s, s₀} : Finset (ModelTuple N S)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun s' : ModelTuple N S => ∑ r' : MeasTuple N R, ρ τ.succ s' r')
          hsub fun s' _ _ => Finset.sum_nonneg fun r' _ => (hlp.2.2 τ.succ s' r').1
      rwa [Finset.sum_pair hs] at hsum_pair
    linarith [hlp.1 τ]
/-- When $\rho(\tau, s_0, r_0) = 1$ for an LP-feasible $\rho$ on confirmed target $\tau$,
its target-wise cost inner product equals $c(\tau, s_0, r_0)$. -/
theorem targetLinearCost_eq_of_eq_one {T N : ℕ} {S R : Fin N → ℕ}
    (c : HypothesisMap T N S R) {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (τ : Fin T)
    (s₀ : ModelTuple N S) (r₀ : MeasTuple N R) (hone : ρ τ.succ s₀ r₀ = 1) :
    targetLinearCost c ρ τ.succ = c τ.succ s₀ r₀ := by
  unfold targetLinearCost; rw [Finset.sum_eq_single s₀]
  · rw [Finset.sum_eq_single r₀]
    · rw [hone, mul_one]
    · intro r _ hr
      rw [lpFeasible_eq_zero_of_ne_of_eq_one hlp τ s₀ r₀ hone s₀ r (by simp [hr]), mul_zero]
    · intro habs; exact False.elim (habs (Finset.mem_univ r₀))
  · intro s _ hs; refine Finset.sum_eq_zero fun r _ => ?_
    rw [lpFeasible_eq_zero_of_ne_of_eq_one hlp τ s₀ r₀ hone s r (by simp [hs]), mul_zero]
  · intro habs; exact False.elim (habs (Finset.mem_univ s₀))
/-- If an LP-feasible assignment selects hypothesis $(s_0, r_0)$ with probability $1$ on confirmed
target $\tau$, then marginal measurement and model probabilities are binary $\{0, 1\}$-valued. -/
theorem scanProbs_eq_ite_of_eq_one {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (τ : Fin T)
    (s₀ : ModelTuple N S) (r₀ : MeasTuple N R) (hone : ρ τ.succ s₀ r₀ = 1) (n : Fin N) :
    (∀ r_n : Fin (R n + 1), scanMeasAssocProb ρ n τ.succ r_n = if r_n = r₀ n then 1 else 0) ∧
    (∀ s_n : Fin (S n), scanModelProb ρ n τ.succ s_n = if s_n = s₀ n then 1 else 0) := by
  constructor
  · intro r_n; unfold scanMeasAssocProb; rw [Finset.sum_eq_single s₀]
    · split_ifs with hrn
      · rw [Finset.sum_eq_single r₀]
        · exact hone
        · intro r _ hr
          exact lpFeasible_eq_zero_of_ne_of_eq_one hlp τ s₀ r₀ hone s₀ r (by simp [hr])
        · intro habs; exfalso; apply habs; simp [hrn]
      · refine Finset.sum_eq_zero fun r hr => ?_
        have hr_eq : r n = r_n := (Finset.mem_filter.mp hr).2
        have hr_ne : r ≠ r₀ := fun h => hrn (by rw [← hr_eq, h])
        exact lpFeasible_eq_zero_of_ne_of_eq_one hlp τ s₀ r₀ hone s₀ r (by simp [hr_ne])
    · intro s _ hs; refine Finset.sum_eq_zero fun r _ => ?_
      exact lpFeasible_eq_zero_of_ne_of_eq_one hlp τ s₀ r₀ hone s r (by simp [hs])
    · intro habs; exact False.elim (habs (Finset.mem_univ s₀))
  · intro s_n; unfold scanModelProb; split_ifs with hsn
    · rw [Finset.sum_eq_single s₀]
      · rw [Finset.sum_eq_single r₀]
        · exact hone
        · intro r _ hr
          exact lpFeasible_eq_zero_of_ne_of_eq_one hlp τ s₀ r₀ hone s₀ r (by simp [hr])
        · intro habs; exact False.elim (habs (Finset.mem_univ r₀))
      · intro s _ hs; refine Finset.sum_eq_zero fun r _ => ?_
        exact lpFeasible_eq_zero_of_ne_of_eq_one hlp τ s₀ r₀ hone s r (by simp [hs])
      · intro habs; exfalso; apply habs; simp [hsn]
    · refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun r _ => ?_
      have hs_eq : s n = s_n := (Finset.mem_filter.mp hs).2
      have hs_ne : s ≠ s₀ := fun h => hsn (by rw [← hs_eq, h])
      exact lpFeasible_eq_zero_of_ne_of_eq_one hlp τ s₀ r₀ hone s r (by simp [hs_ne])
/-- Appendix C feasible direction zero-sum identity for confirmed target $\tau \ge 1$. -/
theorem appendixC_direction_sum_eq_zero {T N : ℕ} {S R : Fin N → ℕ}
    {ρStar ρ : HypothesisMap T N S R} (hStar : IsLPFeasible ρStar) (hρ : IsLPFeasible ρ)
    (τ : Fin T) :
    ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, (ρ τ.succ s r - ρStar τ.succ s r) = 0 := by
  simp_rw [Finset.sum_sub_distrib, hρ.1 τ, hStar.1 τ, sub_self]
/-- Proposition 3(a) (Target-wise cost inequality): $\mathbf{C}_\tau' \boldsymbol{\rho}_\tau^* \le
\mathbf{C}_\tau' \tilde{\boldsymbol{\rho}}_\tau$ for every LP-feasible solution $\tilde{\rho}$. -/
theorem proposition_3_targetLinearCost_le {T N : ℕ} {S R : Fin N → ℕ}
    (c : HypothesisMap T N S R) {ρStar ρ : HypothesisMap T N S R}
    (hStar : IsLPFeasible ρStar) (hρ : IsLPFeasible ρ) (τ : Fin T)
    (s₀ : ModelTuple N S) (r₀ : MeasTuple N R)
    (hone : ρStar τ.succ s₀ r₀ = 1) (hmin : ∀ s r, c τ.succ s₀ r₀ ≤ c τ.succ s r) :
    targetLinearCost c ρStar τ.succ ≤ targetLinearCost c ρ τ.succ := by
  rw [targetLinearCost_eq_of_eq_one c hStar τ s₀ r₀ hone]
  have h1 : c τ.succ s₀ r₀ =
      ∑ s : ModelTuple N S, ∑ r : MeasTuple N R, c τ.succ s₀ r₀ * ρ τ.succ s r := by
    simp_rw [← Finset.mul_sum, hρ.1 τ, mul_one]
  rw [h1]; unfold targetLinearCost
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r _ => ?_
  exact mul_le_mul_of_nonneg_right (hmin s r) (hρ.2.2 τ.succ s r).1
/-- Proposition 3(b) (Global optimality and exact equivalence of 0-1 IP and LP relaxation). -/
theorem proposition_3_lp_eq_ip {T N : ℕ} {S R : Fin N → ℕ}
    (c : HypothesisMap T N S R) {ρStar : HypothesisMap T N S R} (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple N S) (rStar : Fin T → MeasTuple N R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1)
    (hmin : ∀ (τ : Fin T) s r, c τ.succ (sStar τ) (rStar τ) ≤ c τ.succ s r)
    (hc₀ : HasZeroDummyCost c) : IsLPOptimal c ρStar ∧ IsIPOptimal c ρStar ∧
      ∀ ρ_lp, IsLPOptimal c ρ_lp → mhtLinearCost c ρ_lp = mhtLinearCost c ρStar := by
  have hlpStar : IsLPFeasible ρStar := hip.isLPFeasible
  have hle_all : ∀ ρ, IsLPFeasible ρ → mhtLinearCost c ρStar ≤ mhtLinearCost c ρ := by
    intro ρ hρ
    rw [mhtLinearCost_eq_dummy_add_sum_confirmed c ρStar,
      mhtLinearCost_eq_dummy_add_sum_confirmed c ρ,
      targetLinearCost_zero_of_hasZeroDummyCost hc₀ ρStar,
      targetLinearCost_zero_of_hasZeroDummyCost hc₀ ρ, zero_add, zero_add]
    refine Finset.sum_le_sum fun τ _ => ?_
    exact proposition_3_targetLinearCost_le c hlpStar hρ τ
      (sStar τ) (rStar τ) (hone τ) (hmin τ)
  refine ⟨⟨hlpStar, hle_all⟩, ⟨hip, fun ρ' hρ' => hle_all ρ' hρ'.isLPFeasible⟩,
    fun ρ_lp hρ_lp => le_antisymm (hρ_lp.2 ρStar hlpStar) (hle_all ρ_lp hρ_lp.1)⟩
/-- Proposition 3(c) (Strict Uniqueness Corollary): if the target-wise minimum cost is uniquely
attained for each confirmed target $\tau \ge 1$, every optimal LP solution coincides identically
with $\rho^*$ on all confirmed targets. -/
theorem proposition_3_unique_confirmed_targets {T N : ℕ} {S R : Fin N → ℕ}
    (c : HypothesisMap T N S R) {ρStar ρ : HypothesisMap T N S R} (hip : IsIPFeasible ρStar)
    (sStar : Fin T → ModelTuple N S) (rStar : Fin T → MeasTuple N R)
    (hone : ∀ τ : Fin T, ρStar τ.succ (sStar τ) (rStar τ) = 1) (hstrict : ∀ (τ : Fin T) s r,
      (s, r) ≠ (sStar τ, rStar τ) → c τ.succ (sStar τ) (rStar τ) < c τ.succ s r)
    (hc₀ : HasZeroDummyCost c) (hρOpt : IsLPOptimal c ρ) :
    ∀ (τ : Fin T) s r, ρ τ.succ s r = ρStar τ.succ s r := by
  have hmin : ∀ (τ : Fin T) s r, c τ.succ (sStar τ) (rStar τ) ≤ c τ.succ s r := by
    intro τ s r; by_cases h : (s, r) = (sStar τ, rStar τ)
    · rcases Prod.mk.injEq s r (sStar τ) (rStar τ) |>.mp h with ⟨rfl, rfl⟩; exact le_rfl
    · exact (hstrict τ s r h).le
  have hlpStar : IsLPFeasible ρStar := hip.isLPFeasible
  have hρlp : IsLPFeasible ρ := hρOpt.1
  have hcost_eq : mhtLinearCost c ρ = mhtLinearCost c ρStar :=
    (proposition_3_lp_eq_ip c hip sStar rStar hone hmin hc₀).2.2 ρ hρOpt
  have hsum_eq : ∑ τ : Fin T, targetLinearCost c ρStar τ.succ =
        ∑ τ : Fin T, targetLinearCost c ρ τ.succ := by
    rw [mhtLinearCost_eq_dummy_add_sum_confirmed c ρ,
      mhtLinearCost_eq_dummy_add_sum_confirmed c ρStar,
      targetLinearCost_zero_of_hasZeroDummyCost hc₀ ρ,
      targetLinearCost_zero_of_hasZeroDummyCost hc₀ ρStar, zero_add, zero_add] at hcost_eq
    exact hcost_eq.symm
  have htarget_le : ∀ τ : Fin T, targetLinearCost c ρStar τ.succ ≤ targetLinearCost c ρ τ.succ :=
    fun τ => proposition_3_targetLinearCost_le c hlpStar hρlp τ
      (sStar τ) (rStar τ) (hone τ) (hmin τ)
  have htarget_eq :
      ∀ τ : Fin T, targetLinearCost c ρStar τ.succ = targetLinearCost c ρ τ.succ := by
    have hiff :=
      (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun τ _ => htarget_le τ)).mp hsum_eq
    exact fun τ => hiff τ (Finset.mem_univ τ)
  intro τ
  have hzero_off : ∀ s r, (s, r) ≠ (sStar τ, rStar τ) → ρ τ.succ s r = 0 := by
    intro s r hne; by_contra hpos_ne
    have hpos : 0 < ρ τ.succ s r := lt_of_le_of_ne (hρlp.2.2 τ.succ s r).1 (Ne.symm hpos_ne)
    have hterm_lt : c τ.succ (sStar τ) (rStar τ) * ρ τ.succ s r < c τ.succ s r * ρ τ.succ s r :=
      mul_lt_mul_of_pos_right (hstrict τ s r hne) hpos
    have hterm_le : ∀ s' r', c τ.succ (sStar τ) (rStar τ) * ρ τ.succ s' r' ≤
        c τ.succ s' r' * ρ τ.succ s' r' :=
      fun s' r' => mul_le_mul_of_nonneg_right (hmin τ s' r') (hρlp.2.2 τ.succ s' r').1
    have hinner_lt : ∑ r' : MeasTuple N R, c τ.succ (sStar τ) (rStar τ) * ρ τ.succ s r' <
          ∑ r' : MeasTuple N R, c τ.succ s r' * ρ τ.succ s r' :=
      Finset.sum_lt_sum (fun r' _ => hterm_le s r') ⟨r, Finset.mem_univ r, hterm_lt⟩
    have houter_lt : ∑ s' : ModelTuple N S, ∑ r' : MeasTuple N R,
            c τ.succ (sStar τ) (rStar τ) * ρ τ.succ s' r' <
          ∑ s' : ModelTuple N S, ∑ r' : MeasTuple N R, c τ.succ s' r' * ρ τ.succ s' r' :=
      Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun r' _ => hterm_le s' r')
        ⟨s, Finset.mem_univ s, hinner_lt⟩
    have hL : (∑ s' : ModelTuple N S, ∑ r' : MeasTuple N R,
          c τ.succ (sStar τ) (rStar τ) * ρ τ.succ s' r') = targetLinearCost c ρStar τ.succ := by
      simp_rw [← Finset.mul_sum, hρlp.1 τ, mul_one]
      exact (targetLinearCost_eq_of_eq_one c hlpStar τ (sStar τ) (rStar τ) (hone τ)).symm
    rw [hL] at houter_lt; exact (ne_of_lt houter_lt) (htarget_eq τ)
  have hone_ρ : ρ τ.succ (sStar τ) (rStar τ) = 1 := by
    have hsum := hρlp.1 τ; rw [Finset.sum_eq_single (sStar τ)] at hsum
    · rw [Finset.sum_eq_single (rStar τ)] at hsum
      · exact hsum
      · intro r _ hr; exact hzero_off (sStar τ) r (by simp [hr])
      · intro habs; exact False.elim (habs (Finset.mem_univ (rStar τ)))
    · intro s _ hs; refine Finset.sum_eq_zero fun r _ => ?_; exact hzero_off s r (by simp [hs])
    · intro habs; exact False.elim (habs (Finset.mem_univ (sStar τ)))
  intro s r; by_cases h : (s, r) = (sStar τ, rStar τ)
  · rcases Prod.mk.injEq s r (sStar τ) (rStar τ) |>.mp h with ⟨rfl, rfl⟩; rw [hone_ρ, hone τ]
  · rw [hzero_off s r h,
      lpFeasible_eq_zero_of_ne_of_eq_one hlpStar τ (sStar τ) (rStar τ) (hone τ) s r h]

/-! ### Part 6: Section 3.5 Track Initialization LP & Track Termination Rule -/
/-- Feasibility of a new-track initialization probability distribution $P_{\mathbf{r}}$. -/
def IsTrackInitLPFeasible {N : ℕ} {R : Fin N → ℕ} (P_init : MeasTuple N R → ℝ) : Prop :=
  (∀ (n : Fin N) (r_n : Fin (R n)),
    ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ), P_init r = 1) ∧
  (∀ r : MeasTuple N R, 0 ≤ P_init r ∧ P_init r ≤ 1)
@[simp] theorem isTrackInitLPFeasible_iff {N : ℕ} {R : Fin N → ℕ} (P_init : MeasTuple N R → ℝ) :
    IsTrackInitLPFeasible P_init ↔ (∀ (n : Fin N) (r_n : Fin (R n)),
        ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ), P_init r = 1) ∧
      (∀ r : MeasTuple N R, 0 ≤ P_init r ∧ P_init r ≤ 1) := Iff.rfl
/-- Track initialization linear cost objective $\sum_{\mathbf{r}} C_{\mathbf{r}} P_{\mathbf{r}}$. -/
def trackInitLinearCost {N : ℕ} {R : Fin N → ℕ} (c_init P_init : MeasTuple N R → ℝ) : ℝ :=
  ∑ r : MeasTuple N R, c_init r * P_init r
@[simp] theorem trackInitLinearCost_def {N : ℕ} {R : Fin N → ℕ}
    (c_init P_init : MeasTuple N R → ℝ) :
    trackInitLinearCost c_init P_init = ∑ r : MeasTuple N R, c_init r * P_init r := rfl
/-- Total new-born track probability $P_{\mathbf{r}}$ assigned to $\tau = 0$. -/
def unassociatedTrackProb {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) (r : MeasTuple N R) : ℝ := ∑ s : ModelTuple N S, ρ 0 s r
/-- When all measurements are unassociated with confirmed targets, every real measurement has
new-born track association probability $P_{0, r_n}^h = 1$ and `unassociatedTrackProb ρ` satisfies
the track initialization LP measurement constraint. -/
theorem unassociatedTrackProb_sum_eq_one {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hmeas : HasUnitMeasSum ρ)
    (hunassoc : ∀ (τ : Fin T) s r, ρ τ.succ s r = 0) (n : Fin N) (r_n : Fin (R n)) :
    scanMeasAssocProb ρ n 0 r_n.succ = 1 ∧
      ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ),
        unassociatedTrackProb ρ r = 1 := by
  have hm := hmeas n r_n; rw [Fin.sum_univ_succ] at hm
  have hzero : (∑ τ : Fin T, ∑ s : ModelTuple N S,
      ∑ r ∈ Finset.univ.filter (fun r : MeasTuple N R => r n = r_n.succ),
        ρ τ.succ s r) = 0 := Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun r _ => hunassoc τ s r
  rw [hzero, add_zero] at hm; refine ⟨hm, ?_⟩
  unfold unassociatedTrackProb; rw [Finset.sum_comm]; exact hm
/-- Predicate stating that confirmed target $\tau \ge 1$ loses its measurement at scan $n$
($P_{\tau, 0}^h = 1$). -/
def LosesMeasurementAtScan {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) (n : Fin N) (τ : Fin T) : Prop := scanMeasAssocProb ρ n τ.succ 0 = 1
@[simp] theorem losesMeasurementAtScan_iff {T N : ℕ} {S R : Fin N → ℕ}
    (ρ : HypothesisMap T N S R) (n : Fin N) (τ : Fin T) :
    LosesMeasurementAtScan ρ n τ ↔ scanMeasAssocProb ρ n τ.succ 0 = 1 := Iff.rfl
/-- For LP-feasible $\tilde{\rho}$, $P_{\tau, 0}^h = 1$ iff real measurement sum vanishes. -/
theorem losesMeasurementAtScan_iff_sum_real_eq_zero {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (n : Fin N) (τ : Fin T) :
    LosesMeasurementAtScan ρ n τ ↔
      ∑ r_n : Fin (R n), scanMeasAssocProb ρ n τ.succ r_n.succ = 0 := by
  unfold LosesMeasurementAtScan; have hsum := sum_scanMeasAssocProb_confirmed hlp n τ
  rw [Fin.sum_univ_succ] at hsum; constructor <;> intro h <;> linarith
/-- For LP-feasible $\tilde{\rho}$, $P_{\tau, 0}^h = 1$ iff all real measurement probs are $0$. -/
theorem losesMeasurementAtScan_iff_forall_real_eq_zero {T N : ℕ} {S R : Fin N → ℕ}
    {ρ : HypothesisMap T N S R} (hlp : IsLPFeasible ρ) (n : Fin N) (τ : Fin T) :
    LosesMeasurementAtScan ρ n τ ↔
      ∀ r_n : Fin (R n), scanMeasAssocProb ρ n τ.succ r_n.succ = 0 := by
  rw [losesMeasurementAtScan_iff_sum_real_eq_zero hlp n τ,
    Finset.sum_eq_zero_iff_of_nonneg (fun r_n _ => scanMeasAssocProb_nonneg hlp n τ.succ r_n.succ)]
  simp
/-- Track termination criterion: consecutive scans with lost measurements exceed $N_l$. -/
def ShouldTerminateTrack (consecutiveUnassociatedScans N_l : ℕ) : Prop :=
  N_l < consecutiveUnassociatedScans
@[simp] theorem shouldTerminateTrack_iff (consecutiveUnassociatedScans N_l : ℕ) :
    ShouldTerminateTrack consecutiveUnassociatedScans N_l ↔
      N_l < consecutiveUnassociatedScans := Iff.rfl

/-! ### Part 7: Intended-Domain Multi-Target Multi-Model Witnesses ($T = 2, S_1 = 2, R_1 = 2$) -/
/-- Model count schedule for the 1-scan two-model (CV and CT) benchmark witness: $S_1 = 2$. -/
abbrev witnessS : Fin 1 → ℕ := fun _ => 2
/-- Real measurement count schedule for the 1-scan two-measurement benchmark witness: $R_1 = 2$. -/
abbrev witnessR : Fin 1 → ℕ := fun _ => 2
/-- Confirmed target 1's optimal model tuple (model 0 = CV). -/
def witnessModelTarget1 : ModelTuple 1 witnessS := fun _ => 0
/-- Confirmed target 2's optimal model tuple (model 1 = CT). -/
def witnessModelTarget2 : ModelTuple 1 witnessS := fun _ => 1
/-- Confirmed target 1's optimal measurement tuple (real measurement 1). -/
def witnessMeasTarget1 : MeasTuple 1 witnessR := fun _ => 1
/-- Confirmed target 2's optimal measurement tuple (real measurement 2). -/
def witnessMeasTarget2 : MeasTuple 1 witnessR := fun _ => 2
/-- Chosen optimal model tuple $\mathbf{s}^*(\tau)$ for confirmed target $\tau \in \{1, 2\}$. -/
def witnessSStar : Fin 2 → ModelTuple 1 witnessS := ![witnessModelTarget1, witnessModelTarget2]
/-- Chosen optimal measurement tuple $\mathbf{r}^*(\tau)$ for target $\tau \in \{1, 2\}$. -/
def witnessRStar : Fin 2 → MeasTuple 1 witnessR := ![witnessMeasTarget1, witnessMeasTarget2]
/-- Explicit 0-1 IP solution $\rho^*$ for the $T = 2, S_1 = 2, R_1 = 2$ scenario. -/
def witnessBinaryIP (τ : Fin 3) (s : ModelTuple 1 witnessS) (r : MeasTuple 1 witnessR) : ℝ :=
  if τ = 1 ∧ s 0 = 0 ∧ r 0 = 1 then 1 else if τ = 2 ∧ s 0 = 1 ∧ r 0 = 2 then 1 else 0
/-- Explicit negative-log-likelihood cost matrix $c(\tau, \mathbf{s}, \mathbf{r})$ for the
$T = 2, S_1 = 2, R_1 = 2$ benchmark scenario. -/
def witnessCost (τ : Fin 3) (s : ModelTuple 1 witnessS) (r : MeasTuple 1 witnessR) : ℝ :=
  if τ = 0 then 0 else if τ = 1 then (if s 0 = 0 ∧ r 0 = 1 then 1 else 4)
  else (if s 0 = 1 ∧ r 0 = 2 then 2 else 5)
private def funFin1Equiv (k : ℕ) : (Fin 1 → Fin k) ≃ Fin k :=
  ⟨fun x => x 0, fun i _ => i, fun x => by funext n; fin_cases n; rfl, fun _ => rfl⟩
private theorem sum_fun_fin1 {k : ℕ} (f : (Fin 1 → Fin k) → ℝ) :
    (∑ x : Fin 1 → Fin k, f x) = ∑ i : Fin k, f (fun _ => i) := by
  rw [← (funFin1Equiv k).symm.sum_comp]; rfl
/-- The explicit $T = 2, S_1 = 2, R_1 = 2$ binary assignment `witnessBinaryIP` is IP-feasible. -/
theorem witnessBinaryIP_isIPFeasible : IsIPFeasible witnessBinaryIP := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ; change ∑ s : Fin 1 → Fin 2, ∑ r : Fin 1 → Fin 3, witnessBinaryIP τ.succ s r = 1
    simp_rw [sum_fun_fin1, Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases τ <;> norm_num [witnessBinaryIP]
  · intro n r_n
    have h1 : (∑ τ : Fin 3, ∑ s : ModelTuple 1 witnessS,
          ∑ r ∈ Finset.univ.filter (fun r : MeasTuple 1 witnessR => r n = r_n.succ),
            witnessBinaryIP τ s r) = ∑ τ : Fin 3, ∑ s : Fin 1 → Fin 2, ∑ r : Fin 1 → Fin 3,
          if r n = r_n.succ then witnessBinaryIP τ s r else 0 := by simp_rw [Finset.sum_filter]
    rw [h1]; simp_rw [sum_fun_fin1, Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases n; fin_cases r_n <;> norm_num [witnessBinaryIP]
  · intro τ s r; unfold witnessBinaryIP
    split_ifs <;> [exact Or.inr rfl; exact Or.inr rfl; exact Or.inl rfl]
/-- The benchmark cost `witnessCost` satisfies all hypotheses of Proposition 3, so
`witnessBinaryIP` is optimal for both the 0-1 IP and the LP relaxation and unique on confirmed
targets. -/
theorem witnessBinaryIP_proposition_3_optimal_and_unique :
    IsLPOptimal witnessCost witnessBinaryIP ∧ IsIPOptimal witnessCost witnessBinaryIP ∧
      (∀ ρ_lp, IsLPOptimal witnessCost ρ_lp →
        ∀ (τ : Fin 2) s r, ρ_lp τ.succ s r = witnessBinaryIP τ.succ s r) := by
  have hone : ∀ τ : Fin 2, witnessBinaryIP τ.succ (witnessSStar τ) (witnessRStar τ) = 1 := by
    intro τ; fin_cases τ <;> rfl
  have hstrict : ∀ (τ : Fin 2) s r, (s, r) ≠ (witnessSStar τ, witnessRStar τ) →
        witnessCost τ.succ (witnessSStar τ) (witnessRStar τ) < witnessCost τ.succ s r := by
    intro τ s r hne
    have hne0 : ¬(s 0 = witnessSStar τ 0 ∧ r 0 = witnessRStar τ 0) := by
      rintro ⟨hs0, hr0⟩; apply hne
      refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
      · fin_cases n; exact hs0
      · fin_cases n; exact hr0
    have hcost_eq : ∀ (t : Fin 3) (s' : ModelTuple 1 witnessS) (r' : MeasTuple 1 witnessR),
        witnessCost t s' r' = if t = 0 then 0
          else if t = 1 then (if s' 0 = 0 ∧ r' 0 = 1 then 1 else 4)
          else (if s' 0 = 1 ∧ r' 0 = 2 then 2 else 5) := fun _ _ _ => rfl
    rw [hcost_eq τ.succ (witnessSStar τ) (witnessRStar τ), hcost_eq τ.succ s r]
    have hstar : ∀ τ : Fin 2, witnessSStar τ 0 = (if τ = 0 then 0 else 1) ∧
          witnessRStar τ 0 = (if τ = 0 then 1 else 2) := by
      intro t; fin_cases t <;> exact ⟨rfl, rfl⟩
    rw [(hstar τ).1, (hstar τ).2] at hne0 ⊢
    generalize s 0 = s0 at hne0 ⊢; generalize r 0 = r0 at hne0 ⊢
    fin_cases τ <;> fin_cases s0 <;> fin_cases r0 <;>
      (try exact False.elim (hne0 ⟨rfl, rfl⟩)) <;> norm_num
  have hmin : ∀ (τ : Fin 2) s r,
        witnessCost τ.succ (witnessSStar τ) (witnessRStar τ) ≤ witnessCost τ.succ s r := by
    intro τ s r; by_cases h : (s, r) = (witnessSStar τ, witnessRStar τ)
    · rcases Prod.mk.injEq s r (witnessSStar τ) (witnessRStar τ) |>.mp h with ⟨rfl, rfl⟩
      exact le_rfl
    · exact (hstrict τ s r h).le
  have hc₀ : HasZeroDummyCost witnessCost := fun _ _ => rfl
  obtain ⟨hlpOpt, hipOpt, _⟩ := proposition_3_lp_eq_ip witnessCost witnessBinaryIP_isIPFeasible
      witnessSStar witnessRStar hone hmin hc₀
  refine ⟨hlpOpt, hipOpt, fun ρ_lp hρ_lp => ?_⟩
  exact proposition_3_unique_confirmed_targets witnessCost witnessBinaryIP_isIPFeasible
    witnessSStar witnessRStar hone hstrict hc₀ hρ_lp
/-- Explicit shared-measurement fractional LP solution $\tilde{\rho}$ on the
$T = 2, S_1 = 2, R_1 = 2$ space. -/
noncomputable def witnessFractionalLP
    (τ : Fin 3) (_s : ModelTuple 1 witnessS) (r : MeasTuple 1 witnessR) : ℝ :=
  if τ = 0 then 0 else if r 0 = 0 then 0 else (1 / 4 : ℝ)
/-- The fractional randomized assignment `witnessFractionalLP` is LP-feasible and produces strictly
fractional marginal probabilities $P_{\tau, r_1}^h = 1/2 \in (0, 1)$ and
$P_{\tau, s_1}^f = 1/2 \in (0, 1)$. -/
theorem witnessFractionalLP_isLPFeasible_and_strictly_fractional :
    IsLPFeasible witnessFractionalLP ∧ (∀ (τ : Fin 2) (r₁ : Fin 2),
        measAssocProb witnessFractionalLP τ.succ r₁.succ = (1 / 2 : ℝ) ∧
        0 < measAssocProb witnessFractionalLP τ.succ r₁.succ ∧
        measAssocProb witnessFractionalLP τ.succ r₁.succ < 1) ∧ (∀ (τ : Fin 2) (s₁ : Fin 2),
        modelAssocProb witnessFractionalLP τ.succ s₁ = (1 / 2 : ℝ) ∧
        0 < modelAssocProb witnessFractionalLP τ.succ s₁ ∧
        modelAssocProb witnessFractionalLP τ.succ s₁ < 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro τ; change ∑ s : Fin 1 → Fin 2, ∑ r : Fin 1 → Fin 3, witnessFractionalLP τ.succ s r = 1
    simp_rw [sum_fun_fin1, Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases τ <;> norm_num [witnessFractionalLP]
  · intro n r_n
    have h1 : (∑ τ : Fin 3, ∑ s : ModelTuple 1 witnessS,
          ∑ r ∈ Finset.univ.filter (fun r : MeasTuple 1 witnessR => r n = r_n.succ),
            witnessFractionalLP τ s r) = ∑ τ : Fin 3, ∑ s : Fin 1 → Fin 2, ∑ r : Fin 1 → Fin 3,
          if r n = r_n.succ then witnessFractionalLP τ s r else 0 := by simp_rw [Finset.sum_filter]
    rw [h1]; simp_rw [sum_fun_fin1, Fin.sum_univ_three, Fin.sum_univ_two]
    fin_cases n; fin_cases r_n <;> norm_num [witnessFractionalLP]
  · intro τ s r; unfold witnessFractionalLP; split_ifs <;> constructor <;> norm_num
  · intro τ r₁
    have h1 : measAssocProb witnessFractionalLP τ.succ r₁.succ =
          ∑ s : Fin 1 → Fin 2, ∑ r : Fin 1 → Fin 3,
            if r 0 = r₁.succ then witnessFractionalLP τ.succ s r else 0 := by
      unfold measAssocProb scanMeasAssocProb; simp_rw [Finset.sum_filter]
    rw [h1]; simp_rw [sum_fun_fin1, Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases τ <;> fin_cases r₁ <;> norm_num [witnessFractionalLP]
  · intro τ s₁
    have h1 : modelAssocProb witnessFractionalLP τ.succ s₁ =
          ∑ s : Fin 1 → Fin 2,
            if s 0 = s₁ then ∑ r : Fin 1 → Fin 3, witnessFractionalLP τ.succ s r else 0 := by
      unfold modelAssocProb scanModelProb; rw [Finset.sum_filter]
    rw [h1]; simp_rw [sum_fun_fin1, Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases τ <;> fin_cases s₁ <;> norm_num [witnessFractionalLP]
end Papers.arxiv_2105_01379
