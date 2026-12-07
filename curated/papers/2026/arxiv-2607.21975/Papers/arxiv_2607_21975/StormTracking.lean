module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Wang, Chengchang Liu, John C. S. Lui,
   "On the Convergence of Stochastic Low-Rank Adaptation", arXiv:2607.21975 (v1),
   https://arxiv.org/abs/2607.21975v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_21975.Deterministic
public import Papers.arxiv_2607_21975.FactorGeometry
public import Papers.arxiv_2607_21975.StochasticProduct

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# LoRA-STORM Recursive Estimator and Variance-Reduced Tracking Bound

Formalization of Algorithm 3 (`LoRA-STORM`, `alg:lora-storm`), its horizon-dependent parameters,
trajectory ball invariance, and Lemma F.1 (`lem:vr-tracking`, `\eqref{eq:appendix-vr-tracking}`)
from Ru Wang, Chengchang Liu, and John C. S. Lui, *On the Convergence of Stochastic Low-Rank
Adaptation* (`arXiv:2607.21975v1`), proved under standard Lean axioms.

## Main declarations

* `stormA`, `stormEta`, `stormRadius`, `stormNoiseScale`, `stormInitNoise`, `stormMssLipSq`,
  `stormMssLip`, `stormLocalLip`: horizon-dependent STORM parameters `a = T⁻²/³`, `η = T⁻⁵/⁶`,
  trajectory radius `R_T = ‖V₀‖_F + T η`, noise scales `S_T = σ R_T` and `S₀ = σ ‖V₀‖_F`, local
  mean-square smoothness scale `Λ_T`, and local gradient Lipschitz scale `L_T`.
* `stormState`, `stormIterate`, `stormDirection`, `stormStatePrefix`, `stormOracleCalls`,
  `stormConst`, `stormComplexity`: recursive STORM gradient estimator
  `D_t = G(V_t; ξ_t) + (1 - a) (D_{t-1} - G(V_{t-1}; ξ_t))` and normalized factor update
  `V_{t+1} = V_t - η D_t / ‖D_t‖_F` using `2 T - 1` oracle calls.
* `storm_step_norm_le`, `storm_norm_iterate_le`, `storm_norm_prefix_le`: step-length and
  trajectory-ball invariance bounds `‖V_{t+1} - V_t‖_F ≤ η` and `‖V_t‖_F ≤ R_T`.
* `storm_tracking`: Lemma F.1 (`lem:vr-tracking`, `\eqref{eq:appendix-vr-tracking}`) bounding
  `T⁻¹ ∑_{t < T} 𝔼‖D_t - ∇ J(V_t)‖_F`.

## Source correspondence

From `main.tex` (`arXiv:2607.21975v1`):

* Section `\label{sec:variance-reduction}`, Algorithm `\label{alg:lora-storm}`, Equation
  `\label{eq:stacked-storm-update}`:
  `stormA`, `stormEta`, `stormState`, `stormIterate`, `stormDirection`, `stormOracleCalls`,
  `stormConst`, `stormComplexity`.
* Appendix `\label{app:variance-reduced}`, Lemma `\label{lem:vr-tracking}`:
  `stormRadius`, `stormNoiseScale`, `stormInitNoise`, `stormMssLipSq`, `stormMssLip`,
  `stormLocalLip`, `storm_step_norm_le`, `storm_norm_iterate_le`, `storm_tracking`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_21975

/-- Entrywise product `MeasurableSpace` structure on real matrices. -/
local instance instStormMeasurableSpaceMatrix {p q : Type*} :
    MeasurableSpace (Matrix p q ℝ) :=
  (inferInstance : MeasurableSpace (p → q → ℝ))

local instance instStormSecondCountableTopologyMatrix {p q : Type*} [Finite p] [Finite q] :
    SecondCountableTopology (Matrix p q ℝ) :=
  (inferInstance : SecondCountableTopology (p → q → ℝ))

local instance instStormBorelSpaceMatrix {p q : Type*} [Finite p] [Finite q] :
    BorelSpace (Matrix p q ℝ) := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : BorelSpace (p → q → ℝ))

local instance instStormPseudoMetrizableSpaceMatrix {p q : Type*} [Finite p] [Finite q] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix p q ℝ) := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : TopologicalSpace.PseudoMetrizableSpace (p → q → ℝ))

local instance instStormOpensMeasurableSpaceMatrixFrob {p q : Type*} [Fintype p] [Fintype q] :
    @OpensMeasurableSpace (Matrix p q ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      instStormMeasurableSpaceMatrix where
  borel_le := instStormBorelSpaceMatrix.measurable_eq.ge

local instance instStormPseudoMetrizableSpaceMatrixFrob {p q : Type*} [Fintype p] [Fintype q] :
    @TopologicalSpace.PseudoMetrizableSpace (Matrix p q ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : TopologicalSpace.PseudoMetrizableSpace (p → q → ℝ))

/-! ### Algorithm 3 (LoRA-STORM) Definitions and Scales -/

@[expose] section Definitions

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- STORM recursive-momentum parameter `a = T⁻²/³` in Algorithm 3 (`alg:lora-storm`). -/
def stormA (T : ℕ) : ℝ :=
  (T : ℝ) ^ (-(2 / 3 : ℝ))

/-- Defining formula for `stormA`. -/
theorem stormA_def (T : ℕ) : stormA T = (T : ℝ) ^ (-(2 / 3 : ℝ)) := rfl

/-- Normalized step length `η = T⁻⁵/⁶` in Algorithm 3 (`alg:lora-storm`). -/
def stormEta (T : ℕ) : ℝ :=
  (T : ℝ) ^ (-(5 / 6 : ℝ))

/-- Defining formula for `stormEta`. -/
theorem stormEta_def (T : ℕ) : stormEta T = (T : ℝ) ^ (-(5 / 6 : ℝ)) := rfl

/-- Deterministic trajectory radius `R_T = ‖V₀‖_F + T η` from Lemma F.1 (`lem:vr-tracking`). -/
def stormRadius (normV₀ : ℝ) (T : ℕ) : ℝ :=
  normV₀ + (T : ℝ) * stormEta T

/-- Defining formula for `stormRadius`. -/
theorem stormRadius_def (normV₀ : ℝ) (T : ℕ) :
    stormRadius normV₀ T = normV₀ + (T : ℝ) * stormEta T := rfl

/-- Trajectory noise scale `S_T = σ R_T` from Lemma F.1 (`lem:vr-tracking`). -/
def stormNoiseScale (σ normV₀ : ℝ) (T : ℕ) : ℝ :=
  σ * stormRadius normV₀ T

/-- Defining formula for `stormNoiseScale`. -/
theorem stormNoiseScale_def (σ normV₀ : ℝ) (T : ℕ) :
    stormNoiseScale σ normV₀ T = σ * stormRadius normV₀ T := rfl

/-- Initial noise scale `S₀ = σ ‖V₀‖_F` from Lemma F.1 (`lem:vr-tracking`). -/
def stormInitNoise (σ normV₀ : ℝ) : ℝ :=
  σ * normV₀

/-- Defining formula for `stormInitNoise`. -/
theorem stormInitNoise_def (σ normV₀ : ℝ) : stormInitNoise σ normV₀ = σ * normV₀ := rfl

/-- Squared local mean-square smoothness scale
`Λ_T^2 = 2 ℓ^2 R_T^4 + 2 ((‖∇ f(0)‖_F + (1 / 2) ℓ R_T^2)^2 + σ^2)` from Lemma F.1. -/
def stormMssLipSq (ell normGradF0 σ normV₀ : ℝ) (T : ℕ) : ℝ :=
  let RT := stormRadius normV₀ T
  2 * ell ^ 2 * RT ^ 4 + 2 * ((normGradF0 + ell * RT ^ 2 / 2) ^ 2 + σ ^ 2)

/-- Defining formula for `stormMssLipSq`. -/
theorem stormMssLipSq_def (ell normGradF0 σ normV₀ : ℝ) (T : ℕ) :
    stormMssLipSq ell normGradF0 σ normV₀ T =
      2 * ell ^ 2 * (stormRadius normV₀ T) ^ 4 +
        2 * ((normGradF0 + ell * (stormRadius normV₀ T) ^ 2 / 2) ^ 2 + σ ^ 2) := rfl

/-- Local mean-square smoothness scale `Λ_T = √(Λ_T^2)` from Lemma F.1 (`lem:vr-tracking`). -/
def stormMssLip (ell normGradF0 σ normV₀ : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (stormMssLipSq ell normGradF0 σ normV₀ T)

/-- Defining formula for `stormMssLip`. -/
theorem stormMssLip_def (ell normGradF0 σ normV₀ : ℝ) (T : ℕ) :
    stormMssLip ell normGradF0 σ normV₀ T =
      Real.sqrt (stormMssLipSq ell normGradF0 σ normV₀ T) := rfl

/-- Local Lipschitz constant `L_T = ‖∇ f(0)‖_F + (3 / 2) ℓ R_T^2` from Appendix F. -/
def stormLocalLip (ell normGradF0 normV₀ : ℝ) (T : ℕ) : ℝ :=
  normGradF0 + 3 * ell * (stormRadius normV₀ T) ^ 2 / 2

/-- Defining formula for `stormLocalLip`. -/
theorem stormLocalLip_def (ell normGradF0 normV₀ : ℝ) (T : ℕ) :
    stormLocalLip ell normGradF0 normV₀ T =
      normGradF0 + 3 * ell * (stormRadius normV₀ T) ^ 2 / 2 := rfl

/-- Joint state `(V_t, D_t)` of Algorithm 3 (`alg:lora-storm`) along trajectory `ω : ℕ → Ξ`,
initialized at `(V₀, G(V₀; ω 0))`. When `D_t = 0`, `stormEta T / ‖D_t‖ = 0` so
`V_{t+1} = V_t`. -/
def stormState (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) :
    ℕ → Matrix (m ⊕ n) r ℝ × Matrix (m ⊕ n) r ℝ
  | 0 => (V₀, factorStochGrad gradStoch V₀ (ω 0))
  | t + 1 =>
      let st := stormState gradStoch V₀ T ω t
      let V1 := st.1 - (stormEta T / ‖st.2‖) • st.2
      let D1 :=
        factorStochGrad gradStoch V1 (ω (t + 1)) +
          (1 - stormA T) • (st.2 - factorStochGrad gradStoch st.1 (ω (t + 1)))
      (V1, D1)

/-- Factor iterate `V_t` generated by Algorithm 3 (`alg:lora-storm`). -/
def stormIterate (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) : Matrix (m ⊕ n) r ℝ :=
  (stormState gradStoch V₀ T ω t).1

/-- Defining formula for `stormIterate`. -/
theorem stormIterate_def (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    stormIterate gradStoch V₀ T ω t = (stormState gradStoch V₀ T ω t).1 := rfl

/-- Recursive variance-reduced gradient estimator `D_t` generated by Algorithm 3
(`alg:lora-storm`). -/
def stormDirection (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) : Matrix (m ⊕ n) r ℝ :=
  (stormState gradStoch V₀ T ω t).2

/-- Defining formula for `stormDirection`. -/
theorem stormDirection_def (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    stormDirection gradStoch V₀ T ω t = (stormState gradStoch V₀ T ω t).2 := rfl

/-- Finite-prefix version of `stormState` at step `t` depending only on `(ω 0, …, ω t)`. -/
def stormStatePrefix (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) :
    (t : ℕ) → (Fin (t + 1) → Ξ) → Matrix (m ⊕ n) r ℝ × Matrix (m ⊕ n) r ℝ
  | 0, p => (V₀, factorStochGrad gradStoch V₀ (p ⟨0, Nat.zero_lt_succ 0⟩))
  | t + 1, p =>
      let st := stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)
      let V1 := st.1 - (stormEta T / ‖st.2‖) • st.2
      let D1 :=
        factorStochGrad gradStoch V1 (p (Fin.last (t + 1))) +
          (1 - stormA T) • (st.2 - factorStochGrad gradStoch st.1 (p (Fin.last (t + 1))))
      (V1, D1)

@[simp]
theorem stormIterate_zero (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) :
    stormIterate gradStoch V₀ T ω 0 = V₀ := rfl

@[simp]
theorem stormDirection_zero (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) :
    stormDirection gradStoch V₀ T ω 0 = factorStochGrad gradStoch V₀ (ω 0) := rfl

@[simp]
theorem stormIterate_succ (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    stormIterate gradStoch V₀ T ω (t + 1) =
      stormIterate gradStoch V₀ T ω t -
        (stormEta T / ‖stormDirection gradStoch V₀ T ω t‖) •
          stormDirection gradStoch V₀ T ω t := rfl

@[simp]
theorem stormDirection_succ (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    stormDirection gradStoch V₀ T ω (t + 1) =
      factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω (t + 1)) (ω (t + 1)) +
        (1 - stormA T) •
          (stormDirection gradStoch V₀ T ω t -
            factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω t) (ω (t + 1))) := rfl

theorem stormState_eq_prefix (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    stormState gradStoch V₀ T ω t =
      stormStatePrefix gradStoch V₀ T t (pastSamples (t + 1) ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stormState, stormStatePrefix, ih]
    rfl

/-- Number of stochastic factor-gradient evaluations `1 + 2 (T - 1) = 2 T - 1` used by
Algorithm 3 (`alg:lora-storm`) over horizon `T`. -/
def stormOracleCalls (T : ℕ) : ℕ :=
  2 * T - 1

/-- Explicit complexity constant `C_vr` (clamped at `1`) from Appendix F
(`\eqref{eq:appendix-vr-explicit}`). -/
def stormConst (ell Δ normV₀ normGradF0 σ : ℝ) : ℝ :=
  max 1
    (8 * (1 + Δ + (1 + normV₀) * (normGradF0 + σ) + ell * (1 + normV₀) ^ 2))

/-- Iteration budget `T = ⌈C_vr^6 ε⁻⁶⌉` for Algorithm 3 (`thm:variance-reduced`). -/
def stormComplexity (ell Δ normV₀ normGradF0 σ ε : ℝ) : ℕ :=
  Nat.ceil (stormConst ell Δ normV₀ normGradF0 σ ^ 6 * ε⁻¹ ^ 6)

end Definitions

/-! ### Helper Bounds on `a`, `η`, Trajectory Radius, and Measurability -/

section Helpers

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

theorem stormA_pos {T : ℕ} (hT : 1 ≤ T) : 0 < stormA T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)
  unfold stormA
  exact Real.rpow_pos_of_pos hTpos _

theorem stormA_le_one {T : ℕ} (hT : 1 ≤ T) : stormA T ≤ 1 := by
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  unfold stormA
  exact Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)

theorem stormEta_pos {T : ℕ} (hT : 1 ≤ T) : 0 < stormEta T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)
  unfold stormEta
  exact Real.rpow_pos_of_pos hTpos _

theorem stormRadius_nonneg {normV₀ : ℝ} (hV₀ : 0 ≤ normV₀) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ stormRadius normV₀ T := by
  unfold stormRadius
  have hη := (stormEta_pos hT).le
  positivity

theorem stormMssLipSq_nonneg (ell normGradF0 σ normV₀ : ℝ) (T : ℕ) :
    0 ≤ stormMssLipSq ell normGradF0 σ normV₀ T := by
  unfold stormMssLipSq
  positivity

theorem stormLocalLip_nonneg {ell normGradF0 normV₀ : ℝ} (hell : 0 ≤ ell)
    (hG0 : 0 ≤ normGradF0) (hV₀ : 0 ≤ normV₀) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ stormLocalLip ell normGradF0 normV₀ T := by
  unfold stormLocalLip
  have hR := stormRadius_nonneg hV₀ hT
  positivity

theorem one_sub_stormA_nonneg {T : ℕ} (hT : 1 ≤ T) : 0 ≤ 1 - stormA T :=
  sub_nonneg.2 (stormA_le_one hT)

private lemma one_sub_stormA_lt_one {T : ℕ} (hT : 1 ≤ T) : 1 - stormA T < 1 :=
  sub_lt_self 1 (stormA_pos hT)

private lemma geom_sum_le_inv_storm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ i ∈ range k, q ^ i ≤ (1 - q)⁻¹ := by
  have hpos : 0 < 1 - q := sub_pos.2 hq1
  rw [geom_sum_eq hq1.ne]
  have hnum : 1 - q ^ k ≤ 1 := sub_le_self 1 (pow_nonneg hq0 k)
  have heq : (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := by
    rw [div_eq_div_iff (sub_ne_zero.2 hq1.ne) hpos.ne']
    ring
  calc
    (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := heq
    _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right hnum hpos.le
    _ = (1 - q)⁻¹ := one_div _

private lemma sqrt_three_add_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have h3 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
  have hc1 : 0 ≤ Real.sqrt x * Real.sqrt y := by positivity
  have hc2 : 0 ≤ Real.sqrt x * Real.sqrt z := by positivity
  have hc3 : 0 ≤ Real.sqrt y * Real.sqrt z := by positivity
  nlinarith

private lemma norm_storm_step_le (η : ℝ) (hη : 0 ≤ η) (D : Matrix (m ⊕ n) r ℝ) :
    ‖(η / ‖D‖) • D‖ ≤ η := by
  by_cases hD : D = 0
  · simp [hD, hη]
  · have hDpos : 0 < ‖D‖ := norm_pos_iff.2 hD
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hη hDpos.le), div_mul_cancel₀ η hDpos.ne']

/-- Step bound `‖V_{t+1} - V_t‖_F ≤ η` for Algorithm 3 (`alg:lora-storm`). -/
theorem storm_step_norm_le (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) (t : ℕ) :
    ‖stormIterate gradStoch V₀ T ω (t + 1) - stormIterate gradStoch V₀ T ω t‖ ≤
      stormEta T := by
  rw [stormIterate_succ, sub_sub_cancel_left, norm_neg]
  exact norm_storm_step_le (stormEta T) (stormEta_pos hT).le _

/-- Linear-in-step iterate norm bound `‖V_t‖_F ≤ ‖V₀‖_F + t η` in Algorithm 3 (`alg:lora-storm`). -/
theorem storm_norm_iterate_le_linear (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) (t : ℕ) :
    ‖stormIterate gradStoch V₀ T ω t‖ ≤ ‖V₀‖ + (t : ℝ) * stormEta T := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := storm_step_norm_le gradStoch V₀ hT ω t
    have htri : ‖stormIterate gradStoch V₀ T ω (t + 1)‖ ≤
        ‖stormIterate gradStoch V₀ T ω t‖ +
          ‖stormIterate gradStoch V₀ T ω (t + 1) - stormIterate gradStoch V₀ T ω t‖ := by
      simpa only [add_sub_cancel] using norm_add_le (stormIterate gradStoch V₀ T ω t)
        (stormIterate gradStoch V₀ T ω (t + 1) - stormIterate gradStoch V₀ T ω t)
    push_cast
    linarith

/-- Iterate norm bound `‖V_t‖_F ≤ R_T` for `t ≤ T` in Algorithm 3 (`alg:lora-storm`). -/
theorem storm_norm_iterate_le (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) {t : ℕ} (ht : t ≤ T) :
    ‖stormIterate gradStoch V₀ T ω t‖ ≤ stormRadius ‖V₀‖ T := by
  have h1 := storm_norm_iterate_le_linear gradStoch V₀ hT ω t
  have hη := (stormEta_pos hT).le
  have htR : (t : ℝ) ≤ T := Nat.cast_le.2 ht
  rw [stormRadius_def]
  nlinarith

/-- Linear-in-step prefix norm bound for `p : Fin (t + 1) → Ξ`. -/
theorem storm_norm_prefix_le_linear (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (t : ℕ) (p : Fin (t + 1) → Ξ) :
    ‖(stormStatePrefix gradStoch V₀ T t p).1‖ ≤ ‖V₀‖ + (t : ℝ) * stormEta T := by
  let ω : ℕ → Ξ := fun k ↦ if hk : k < t + 1 then p ⟨k, hk⟩ else p ⟨0, Nat.zero_lt_succ t⟩
  have hp : pastSamples (t + 1) ω = p := by
    ext ⟨k, hk⟩
    simp only [pastSamples_apply, ω, hk, ↓reduceDIte]
  have hst : (stormStatePrefix gradStoch V₀ T t p).1 = stormIterate gradStoch V₀ T ω t := by
    rw [← hp, stormIterate, stormState_eq_prefix]
  rw [hst]
  exact storm_norm_iterate_le_linear gradStoch V₀ hT ω t

/-- Prefix version of `storm_norm_iterate_le` for `p : Fin (t + 1) → Ξ` (`t ≤ T`). -/
theorem storm_norm_prefix_le (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) {t : ℕ} (ht : t ≤ T)
    (p : Fin (t + 1) → Ξ) :
    ‖(stormStatePrefix gradStoch V₀ T t p).1‖ ≤ stormRadius ‖V₀‖ T := by
  have h1 := storm_norm_prefix_le_linear gradStoch V₀ hT t p
  have hη := (stormEta_pos hT).le
  have htR : (t : ℝ) ≤ T := Nat.cast_le.2 ht
  rw [stormRadius_def]
  nlinarith

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private def liftFactorGradStorm (V : Matrix (m ⊕ n) r ℝ) (G : Matrix m n ℝ) :
    Matrix (m ⊕ n) r ℝ :=
  Matrix.fromRows (G * (bottomFactor V)ᵀ) (Gᵀ * topFactor V)

private lemma norm_liftFactorGradStorm_le (V : Matrix (m ⊕ n) r ℝ) (G : Matrix m n ℝ) :
    ‖liftFactorGradStorm V G‖ ≤ ‖V‖ * ‖G‖ := by
  have hsq : ‖liftFactorGradStorm V G‖ ^ 2 ≤ (‖V‖ * ‖G‖) ^ 2 := by
    have hfrom : ∀ (B : Matrix m r ℝ) (C : Matrix n r ℝ),
        ‖Matrix.fromRows B C‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2 := by
      intro B C
      simp only [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.rpow_two, Fintype.sum_sum_type]
      rfl
    calc
      ‖liftFactorGradStorm V G‖ ^ 2
        = ‖G * (bottomFactor V)ᵀ‖ ^ 2 + ‖Gᵀ * topFactor V‖ ^ 2 := hfrom _ _
      _ ≤ (‖G‖ * ‖(bottomFactor V)ᵀ‖) ^ 2 + (‖Gᵀ‖ * ‖topFactor V‖) ^ 2 := by
          gcongr
          · exact Matrix.frobenius_norm_mul _ _
          · exact Matrix.frobenius_norm_mul _ _
      _ = ‖G‖ ^ 2 * (‖topFactor V‖ ^ 2 + ‖bottomFactor V‖ ^ 2) := by
          simp only [Matrix.frobenius_norm_transpose]
          ring
      _ = ‖G‖ ^ 2 * (‖topFactor V‖ ^ 2 + ‖(bottomFactor V)ᵀ‖ ^ 2) := by
          simp only [Matrix.frobenius_norm_transpose]
      _ = (‖V‖ * ‖G‖) ^ 2 := by
          rw [← hfrom, fromRows_topFactor_bottomFactor]
          ring
  by_contra! hlt
  nlinarith [mul_nonneg (norm_nonneg V) (norm_nonneg G)]

omit [Fintype r] in
private lemma continuous_liftFactorGradStorm :
    Continuous
      (fun q : Matrix (m ⊕ n) r ℝ × Matrix m n ℝ ↦ liftFactorGradStorm q.1 q.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
  rcases i with i | j
  · simp only [liftFactorGradStorm, Matrix.fromRows_apply_inl, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine continuous_sum_finset Finset.univ fun l _ ↦ Continuous.mul ?_ ?_
    · exact (continuous_apply l).comp ((continuous_apply i).comp continuous_snd)
    · exact (continuous_apply k).comp ((continuous_apply (Sum.inr l)).comp continuous_fst)
  · simp only [liftFactorGradStorm, Matrix.fromRows_apply_inr, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine continuous_sum_finset Finset.univ fun l _ ↦ Continuous.mul ?_ ?_
    · exact (continuous_apply j).comp ((continuous_apply l).comp continuous_snd)
    · exact (continuous_apply k).comp ((continuous_apply (Sum.inl l)).comp continuous_fst)

omit [Fintype m] [Fintype n] in
theorem continuous_loraProduct_storm :
    Continuous (loraProduct : Matrix (m ⊕ n) r ℝ → Matrix m n ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [loraProduct_def, topFactor_apply, bottomFactor_apply, Matrix.mul_apply]
  refine continuous_sum_finset Finset.univ fun l _ ↦ Continuous.mul ?_ ?_
  · exact (continuous_apply l).comp
      (continuous_apply (Sum.inl i) : Continuous fun a : Matrix (m ⊕ n) r ℝ ↦ a (Sum.inl i))
  · exact (continuous_apply l).comp
      (continuous_apply (Sum.inr j) : Continuous fun a : Matrix (m ⊕ n) r ℝ ↦ a (Sum.inr j))

theorem continuous_loraGrad_storm
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hgradF : Continuous gradF) :
    Continuous (loraGrad (r := r) gradF) := by
  have heq : (loraGrad (r := r) gradF) =
      fun V ↦ liftFactorGradStorm V (gradF (loraProduct V)) := by
    ext V i k
    rw [loraGrad_def]
    rfl
  rw [heq]
  exact continuous_liftFactorGradStorm.comp
    (continuous_id.prodMk (hgradF.comp continuous_loraProduct_storm))

theorem measurable_uncurry_factorStochGrad_storm [MeasurableSpace Ξ]
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch)) :
    Measurable (Function.uncurry (factorStochGrad (r := r) gradStoch)) := by
  have heq : Function.uncurry (factorStochGrad (r := r) gradStoch) =
      fun q : Matrix (m ⊕ n) r ℝ × Ξ ↦
        liftFactorGradStorm q.1 (Function.uncurry gradStoch (loraProduct q.1, q.2)) := by
    ext ⟨V, ξ⟩ i k
    rw [Function.uncurry_apply_pair, factorStochGrad_def]
    rfl
  rw [heq]
  exact continuous_liftFactorGradStorm.measurable.comp
    (measurable_fst.prodMk
      (hMeas.comp ((continuous_loraProduct_storm.measurable.comp measurable_fst).prodMk
        measurable_snd)))

theorem measurable_stormStatePrefix [MeasurableSpace Ξ]
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (V₀ : Matrix (m ⊕ n) r ℝ) (T t : ℕ) :
    Measurable (stormStatePrefix gradStoch V₀ T t) := by
  have hfsg := measurable_uncurry_factorStochGrad_storm (r := r) hMeas
  induction t with
  | zero =>
    have h0 : Measurable (fun p : Fin 1 → Ξ ↦ p ⟨0, Nat.zero_lt_succ 0⟩) :=
      measurable_pi_apply _
    have hG0 : Measurable (fun p : Fin 1 → Ξ ↦
        factorStochGrad gradStoch V₀ (p ⟨0, Nat.zero_lt_succ 0⟩)) := by
      have heq0 :
          (fun p : Fin 1 → Ξ ↦ factorStochGrad gradStoch V₀ (p ⟨0, Nat.zero_lt_succ 0⟩)) =
            Function.uncurry (factorStochGrad gradStoch) ∘
              (fun p : Fin 1 → Ξ ↦ (V₀, p ⟨0, Nat.zero_lt_succ 0⟩)) := rfl
      rw [heq0]
      exact hfsg.comp (measurable_const.prodMk h0)
    exact measurable_const.prodMk hG0
  | succ t ih =>
    have hprev : Measurable (fun p : Fin (t + 2) → Ξ ↦
        stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)) :=
      ih.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc)
    have hV0 : Measurable (fun p : Fin (t + 2) → Ξ ↦
        (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).1) :=
      measurable_fst.comp hprev
    have hD0 : Measurable (fun p : Fin (t + 2) → Ξ ↦
        (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2) :=
      measurable_snd.comp hprev
    have hV1 : Measurable (fun p : Fin (t + 2) → Ξ ↦
        (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).1 -
          (stormEta T /
            ‖(stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2‖) •
            (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2) :=
      hV0.sub ((measurable_const.div hD0.norm).smul hD0)
    have hlast : Measurable (fun p : Fin (t + 2) → Ξ ↦ p (Fin.last (t + 1))) :=
      measurable_pi_apply (Fin.last (t + 1))
    have hG1 : Measurable (fun p : Fin (t + 2) → Ξ ↦
        factorStochGrad gradStoch
          ((stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).1 -
            (stormEta T /
              ‖(stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2‖) •
              (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2)
          (p (Fin.last (t + 1)))) := by
      have heq1 :
          (fun p : Fin (t + 2) → Ξ ↦
            factorStochGrad gradStoch
              ((stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).1 -
                (stormEta T /
                  ‖(stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2‖) •
                  (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2)
              (p (Fin.last (t + 1)))) =
            Function.uncurry (factorStochGrad gradStoch) ∘
              (fun p : Fin (t + 2) → Ξ ↦
                ((stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).1 -
                  (stormEta T /
                    ‖(stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2‖) •
                    (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).2,
                  p (Fin.last (t + 1)))) := rfl
      rw [heq1]
      exact hfsg.comp (hV1.prodMk hlast)
    have hG0 : Measurable (fun p : Fin (t + 2) → Ξ ↦
        factorStochGrad gradStoch
          (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).1
          (p (Fin.last (t + 1)))) := by
      have heq0 :
          (fun p : Fin (t + 2) → Ξ ↦
            factorStochGrad gradStoch
              (stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).1
              (p (Fin.last (t + 1)))) =
            Function.uncurry (factorStochGrad gradStoch) ∘
              (fun p : Fin (t + 2) → Ξ ↦
                ((stormStatePrefix gradStoch V₀ T t (fun j : Fin (t + 1) ↦ p j.castSucc)).1,
                  p (Fin.last (t + 1)))) := rfl
      rw [heq0]
      exact hfsg.comp (hV0.prodMk hlast)
    exact hV1.prodMk (hG1.add ((hD0.sub hG0).const_smul (1 - stormA T)))

theorem measurable_stormIterate [MeasurableSpace Ξ]
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (V₀ : Matrix (m ⊕ n) r ℝ) (T t : ℕ) :
    Measurable (fun ω ↦ stormIterate gradStoch V₀ T ω t) := by
  have heq : (fun ω ↦ stormIterate gradStoch V₀ T ω t) =
      fun ω ↦ (stormStatePrefix gradStoch V₀ T t (pastSamples (t + 1) ω)).1 := by
    ext ω
    simp [stormIterate, stormState_eq_prefix]
  rw [heq]
  exact measurable_fst.comp
    ((measurable_stormStatePrefix hMeas V₀ T t).comp (measurable_pastSamples (t + 1)))

theorem measurable_stormDirection [MeasurableSpace Ξ]
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (V₀ : Matrix (m ⊕ n) r ℝ) (T t : ℕ) :
    Measurable (fun ω ↦ stormDirection gradStoch V₀ T ω t) := by
  have heq : (fun ω ↦ stormDirection gradStoch V₀ T ω t) =
      fun ω ↦ (stormStatePrefix gradStoch V₀ T t (pastSamples (t + 1) ω)).2 := by
    ext ω
    simp [stormDirection, stormState_eq_prefix]
  rw [heq]
  exact measurable_snd.comp
    ((measurable_stormStatePrefix hMeas V₀ T t).comp (measurable_pastSamples (t + 1)))

private lemma integrable_centered_norm_sq_le [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] {X : Ξ → Matrix (m ⊕ n) r ℝ} {v : Matrix (m ⊕ n) r ℝ}
    (hInt : Integrable X μ₀) (hMean : ∫ ξ, X ξ ∂μ₀ = v)
    (hIntSq : Integrable (fun ξ ↦ ‖X ξ‖ ^ 2) μ₀) :
    Integrable (fun ξ ↦ ‖X ξ - v‖ ^ 2) μ₀ ∧
      ∫ ξ, ‖X ξ - v‖ ^ 2 ∂μ₀ ≤ ∫ ξ, ‖X ξ‖ ^ 2 ∂μ₀ := by
  have h_id : ∀ ξ, ‖X ξ - v‖ ^ 2 = ‖X ξ‖ ^ 2 - 2 * ⟪X ξ, v⟫_ℝ + ‖v‖ ^ 2 := fun ξ ↦
    norm_sub_sq_real (X ξ) v
  have hL : Integrable (fun ξ ↦ frobDualCLM v (X ξ)) μ₀ :=
    (frobDualCLM v).integrable_comp hInt
  have hIntInner : Integrable (fun ξ ↦ 2 * ⟪X ξ, v⟫_ℝ) μ₀ := by
    refine (hL.const_mul 2).congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [frobDualCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hIntAll : Integrable (fun ξ ↦ ‖X ξ - v‖ ^ 2) μ₀ := by
    refine ((hIntSq.sub hIntInner).add (integrable_const (‖v‖ ^ 2))).congr
      (ae_of_all _ fun ξ ↦ (h_id ξ).symm)
  have hInnerVal : ∫ ξ, ⟪X ξ, v⟫_ℝ ∂μ₀ = ‖v‖ ^ 2 := by
    have hcomm : ∫ ξ, ⟪X ξ, v⟫_ℝ ∂μ₀ = frobDualCLM v (∫ ξ, X ξ ∂μ₀) := by
      have heq : (fun ξ ↦ ⟪X ξ, v⟫_ℝ) = fun ξ ↦ frobDualCLM v (X ξ) := by
        ext ξ
        simp only [frobDualCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [heq]
      exact (frobDualCLM v).integral_comp_comm hInt
    rw [hcomm, hMean, frobDualCLM_apply, real_inner_self_eq_norm_sq]
  refine ⟨hIntAll, ?_⟩
  calc
    ∫ ξ, ‖X ξ - v‖ ^ 2 ∂μ₀
      = ∫ ξ, ((‖X ξ‖ ^ 2 - 2 * ⟪X ξ, v⟫_ℝ) + ‖v‖ ^ 2) ∂μ₀ :=
        integral_congr_ae (ae_of_all _ h_id)
    _ = (∫ ξ, ‖X ξ‖ ^ 2 ∂μ₀) - 2 * (∫ ξ, ⟪X ξ, v⟫_ℝ ∂μ₀) + ‖v‖ ^ 2 := by
        rw [integral_add (f := fun ξ ↦ ‖X ξ‖ ^ 2 - 2 * ⟪X ξ, v⟫_ℝ) (g := fun _ ↦ ‖v‖ ^ 2)
            (hIntSq.sub hIntInner) (integrable_const (‖v‖ ^ 2)),
          integral_sub (f := fun ξ ↦ ‖X ξ‖ ^ 2) (g := fun ξ ↦ 2 * ⟪X ξ, v⟫_ℝ)
            hIntSq hIntInner,
          integral_const_mul, integral_const]
        simp
    _ = (∫ ξ, ‖X ξ‖ ^ 2 ∂μ₀) - ‖v‖ ^ 2 := by
        rw [hInnerVal]
        ring
    _ ≤ ∫ ξ, ‖X ξ‖ ^ 2 ∂μ₀ := sub_le_self _ (sq_nonneg _)

private lemma integrable_prod_of_bound_integral_nonneg {P Ξ : Type*} [MeasurableSpace P]
    [MeasurableSpace Ξ] {μ : Measure P} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsFiniteMeasure ν] {g : P → Ξ → ℝ}
    (hgm : Measurable (Function.uncurry g))
    (hgnn : ∀ p ξ, 0 ≤ g p ξ)
    (hgInt : ∀ p, Integrable (g p) ν)
    {B : ℝ}
    (hgB : ∀ p, ∫ ξ, g p ξ ∂ν ≤ B) :
    Integrable (Function.uncurry g) (μ.prod ν) := by
  rw [integrable_prod_iff hgm.aestronglyMeasurable]
  refine ⟨ae_of_all _ hgInt, ?_⟩
  have haesm : AEStronglyMeasurable (fun p ↦ ∫ ξ, ‖Function.uncurry g (p, ξ)‖ ∂ν) μ :=
    hgm.norm.aestronglyMeasurable.integral_prod_right'
  refine (integrable_const B).mono' haesm (ae_of_all _ fun p ↦ ?_)
  have heq : (fun ξ ↦ ‖Function.uncurry g (p, ξ)‖) = g p := by
    ext ξ
    exact Real.norm_of_nonneg (hgnn p ξ)
  rw [heq, Real.norm_of_nonneg (integral_nonneg (hgnn p))]
  exact hgB p

end Helpers

/-! ### Lemma F.1: Recursive Variance-Reduced Tracking Error -/

section Tracking

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Mean-square tracking error recursion for Algorithm 3 (`LoRA-STORM`). -/
private theorem storm_tracking_error_sq [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀]
    {ell σ : ℝ} (hell : 0 ≤ ell) (hσ : 0 ≤ σ)
    {gradF : Matrix m n ℝ → Matrix m n ℝ}
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntVar : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (hIntMss : ∀ W W', Integrable (fun ξ ↦ ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2) μ₀)
    (hMss : ∀ W W',
      ∫ ξ, ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2 ∂μ₀ ≤ ell ^ 2 * ‖W - W'‖ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∀ t < T,
      Integrable (fun ω ↦
        ‖stormDirection gradStoch V₀ T ω t -
          loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ^ 2) (iidProductMeasure μ₀) ∧
        ∫ ω,
          ‖stormDirection gradStoch V₀ T ω t -
            loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ^ 2 ∂iidProductMeasure μ₀ ≤
          ((1 - stormA T) ^ 2) ^ t * stormInitNoise σ ‖V₀‖ ^ 2 +
            (2 * stormA T ^ 2 * stormNoiseScale σ ‖V₀‖ T ^ 2 +
              2 * (1 - stormA T) ^ 2 * stormMssLipSq ell ‖gradF 0‖ σ ‖V₀‖ T *
                stormEta T ^ 2) * ∑ k ∈ range t, ((1 - stormA T) ^ 2) ^ k := by
  set a := stormA T
  set η := stormEta T
  set q := 1 - a
  set RT := stormRadius ‖V₀‖ T
  set ST := stormNoiseScale σ ‖V₀‖ T
  set S0 := stormInitNoise σ ‖V₀‖
  set ΛT2 := stormMssLipSq ell ‖gradF 0‖ σ ‖V₀‖ T
  set ΛT := stormMssLip ell ‖gradF 0‖ σ ‖V₀‖ T
  have ha0 : 0 < a := stormA_pos hT
  have ha1 : a ≤ 1 := stormA_le_one hT
  have hη0 : 0 < η := stormEta_pos hT
  have hq0 : 0 ≤ q := one_sub_stormA_nonneg hT
  have hq1 : q < 1 := one_sub_stormA_lt_one hT
  have hRT0 : 0 ≤ RT := stormRadius_nonneg (norm_nonneg V₀) hT
  have hST0 : 0 ≤ ST := mul_nonneg hσ hRT0
  have hS0_0 : 0 ≤ S0 := mul_nonneg hσ (norm_nonneg V₀)
  have hΛT2_0 : 0 ≤ ΛT2 := stormMssLipSq_nonneg ell ‖gradF 0‖ σ ‖V₀‖ T
  have hΛT0 : 0 ≤ ΛT := Real.sqrt_nonneg _
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)
  have hlipF : ∀ W W', ‖gradF W - gradF W'‖ ≤ ell * ‖W - W'‖ := fun W W' ↦
    norm_grad_sub_le_of_mss μ₀ hell (hInt W) (hInt W') (hUnb W) (hUnb W')
      (hIntMss W W') (hMss W W')
  have hcont_grad : Continuous (loraGrad (r := r) gradF) := by
    have hK1 : LipschitzWith (Real.toNNReal ell) gradF :=
      LipschitzWith.of_dist_le' fun x y ↦ by
        simpa only [dist_eq_norm] using hlipF x y
    have hK : LipschitzWith ⟨ell, hell⟩ gradF := by
      have hsub : Real.toNNReal ell = ⟨ell, hell⟩ :=
        Subtype.ext (Real.coe_toNNReal ell hell)
      rwa [hsub] at hK1
    exact continuous_loraGrad_storm hK.continuous
  let E : ℕ → (ℕ → Ξ) → Matrix (m ⊕ n) r ℝ := fun t ω ↦
    stormDirection gradStoch V₀ T ω t - loraGrad gradF (stormIterate gradStoch V₀ T ω t)
  have hEm : ∀ t, Measurable (E t) := fun t ↦
    (measurable_stormDirection hMeas V₀ T t).sub
      (hcont_grad.measurable.comp (measurable_stormIterate hMeas V₀ T t))
  change ∀ t < T,
      Integrable (fun ω ↦ ‖E t ω‖ ^ 2) (iidProductMeasure μ₀) ∧
        ∫ ω, ‖E t ω‖ ^ 2 ∂iidProductMeasure μ₀ ≤
          (q ^ 2) ^ t * S0 ^ 2 +
            (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) * ∑ k ∈ range t, (q ^ 2) ^ k
  intro t
  induction t with
    | zero =>
      intro _
      have hE0_eq : ∀ ω, E 0 ω = factorStochGrad gradStoch V₀ (ω 0) - loraGrad gradF V₀ := by
        intro ω
        simp [E]
      have hvar0 := integral_norm_factorStochGrad_sub_sq_le μ₀ V₀
        (hInt (loraProduct V₀)) (hIntVar (loraProduct V₀)) (hVar (loraProduct V₀))
      have hfsg0 := measurable_uncurry_factorStochGrad_storm (r := r) hMeas
      have hvar0_prod :
          Integrable
            (fun r' : (Fin 0 → Ξ) × Ξ ↦
              ‖factorStochGrad gradStoch V₀ r'.2 - loraGrad gradF V₀‖ ^ 2)
            ((Measure.pi fun _ : Fin 0 ↦ μ₀).prod μ₀) :=
        integrable_prod_of_bound_integral_nonneg
          (g := fun (_ : Fin 0 → Ξ) (ξ : Ξ) ↦
            ‖factorStochGrad gradStoch V₀ ξ - loraGrad gradF V₀‖ ^ 2)
          ((continuous_norm.pow 2).measurable.comp
            ((hfsg0.comp (measurable_const.prodMk measurable_snd)).sub measurable_const))
          (fun _ _ ↦ sq_nonneg _)
          (fun _ ↦ hvar0.1)
          (fun _ ↦ hvar0.2)
      have hstep0 := integrable_step_iidProduct μ₀ 0
        (Φ := fun (_ : Fin 0 → Ξ) (ξ : Ξ) ↦
          ‖factorStochGrad gradStoch V₀ ξ - loraGrad gradF V₀‖ ^ 2)
        hvar0_prod
      have hint0 : Integrable (fun ω ↦ ‖E 0 ω‖ ^ 2) (iidProductMeasure μ₀) := by
        refine hstep0.congr (ae_of_all _ fun ω ↦ ?_)
        simp [hE0_eq]
      refine ⟨hint0, ?_⟩
      have heq_int : ∫ ω, ‖E 0 ω‖ ^ 2 ∂iidProductMeasure μ₀ =
          ∫ ω, ‖factorStochGrad gradStoch V₀ (ω 0) - loraGrad gradF V₀‖ ^ 2
            ∂iidProductMeasure μ₀ := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [hE0_eq]
      rw [heq_int]
      have hstep_val := integral_step_iidProduct μ₀ 0
        (Φ := fun (_ : Fin 0 → Ξ) (ξ : Ξ) ↦
          ‖factorStochGrad gradStoch V₀ ξ - loraGrad gradF V₀‖ ^ 2)
        hvar0_prod
      simp only [integral_const, probReal_univ, one_smul] at hstep_val
      have hS0sq : σ ^ 2 * ‖V₀‖ ^ 2 = S0 ^ 2 := by
        dsimp only [S0, stormInitNoise]
        ring
      simp only [pow_zero, one_mul, range_zero, sum_empty, mul_zero, add_zero]
      linarith [hvar0.2]
    | succ t ih =>
      intro ht
      rcases ih (Nat.lt_of_succ_lt ht) with ⟨hEt2, hEt2_le⟩
      let Ep : (Fin (t + 1) → Ξ) → Matrix (m ⊕ n) r ℝ := fun p ↦
        let st := stormStatePrefix gradStoch V₀ T t p
        st.2 - loraGrad gradF st.1
      let Vp0 : (Fin (t + 1) → Ξ) → Matrix (m ⊕ n) r ℝ := fun p ↦
        (stormStatePrefix gradStoch V₀ T t p).1
      let Vp1 : (Fin (t + 1) → Ξ) → Matrix (m ⊕ n) r ℝ := fun p ↦
        let st := stormStatePrefix gradStoch V₀ T t p
        st.1 - (stormEta T / ‖st.2‖) • st.2
      let Ξp : (Fin (t + 1) → Ξ) → Ξ → Matrix (m ⊕ n) r ℝ := fun p ξ ↦
        factorStochGrad gradStoch (Vp1 p) ξ - loraGrad gradF (Vp1 p)
      let Xp : (Fin (t + 1) → Ξ) → Ξ → Matrix (m ⊕ n) r ℝ := fun p ξ ↦
        factorStochGrad gradStoch (Vp1 p) ξ - factorStochGrad gradStoch (Vp0 p) ξ
      let Θp : (Fin (t + 1) → Ξ) → Ξ → Matrix (m ⊕ n) r ℝ := fun p ξ ↦
        Xp p ξ - (loraGrad gradF (Vp1 p) - loraGrad gradF (Vp0 p))
      let Wp : (Fin (t + 1) → Ξ) → Ξ → Matrix (m ⊕ n) r ℝ := fun p ξ ↦
        a • Ξp p ξ + q • Θp p ξ
      have hVp0_norm : ∀ p, ‖Vp0 p‖ ≤ RT := fun p ↦
        storm_norm_prefix_le gradStoch V₀ hT (Nat.le_of_lt (Nat.lt_of_succ_lt ht)) p
      have hVp_diff : ∀ p, ‖Vp1 p - Vp0 p‖ ≤ η := by
        intro p
        dsimp only [Vp1, Vp0]
        rw [sub_sub_cancel_left, norm_neg]
        exact norm_storm_step_le η hη0.le _
      have hVp1_norm : ∀ p, ‖Vp1 p‖ ≤ RT := by
        intro p
        have htri : ‖Vp1 p‖ ≤ ‖Vp0 p‖ + ‖Vp1 p - Vp0 p‖ := by
          simpa only [add_sub_cancel] using norm_add_le (Vp0 p) (Vp1 p - Vp0 p)
        have h1 : ‖Vp0 p‖ ≤ ‖V₀‖ + (t : ℝ) * η :=
          storm_norm_prefix_le_linear gradStoch V₀ hT t p
        have h2 := hVp_diff p
        have ht1 : ((t + 1 : ℕ) : ℝ) ≤ T := Nat.cast_le.2 (Nat.le_of_lt ht)
        have hstep_le : (t : ℝ) * η + η ≤ (T : ℝ) * η := by
          have : ((t + 1 : ℕ) : ℝ) * η ≤ (T : ℝ) * η :=
            mul_le_mul_of_nonneg_right ht1 hη0.le
          push_cast at this
          linarith
        change ‖Vp1 p‖ ≤ ‖V₀‖ + (T : ℝ) * η
        linarith
      have hE_split : ∀ ω,
          E (t + 1) ω =
            q • Ep (pastSamples (t + 1) ω) + Wp (pastSamples (t + 1) ω) (ω (t + 1)) := by
        intro ω
        have hst : stormState gradStoch V₀ T ω t =
            stormStatePrefix gradStoch V₀ T t (pastSamples (t + 1) ω) :=
          stormState_eq_prefix gradStoch V₀ T ω t
        have hV0_eq : stormIterate gradStoch V₀ T ω t = Vp0 (pastSamples (t + 1) ω) := by
          simp [stormIterate, Vp0, hst]
        have hV1_eq : stormIterate gradStoch V₀ T ω (t + 1) = Vp1 (pastSamples (t + 1) ω) := by
          rw [stormIterate_succ]
          simp [stormIterate, stormDirection, Vp1, hst]
        have hE_eq : E t ω = Ep (pastSamples (t + 1) ω) := by
          simp [E, Ep, stormDirection, stormIterate, hst]
        dsimp only [E, Wp, Ξp, Θp, Xp]
        rw [stormDirection_succ, hV0_eq, hV1_eq, ← hE_eq]
        dsimp only [E, q]
        rw [hV0_eq]
        module
      have hEp_m : Measurable Ep :=
        (measurable_snd.comp (measurable_stormStatePrefix hMeas V₀ T t)).sub
          (hcont_grad.measurable.comp
            (measurable_fst.comp (measurable_stormStatePrefix hMeas V₀ T t)))
      have hVp0_m : Measurable Vp0 :=
        measurable_fst.comp (measurable_stormStatePrefix hMeas V₀ T t)
      have hVp1_m : Measurable Vp1 := by
        have hD := measurable_snd.comp (measurable_stormStatePrefix hMeas V₀ T t)
        exact hVp0_m.sub ((measurable_const.div hD.norm).smul hD)
      have hfsg := measurable_uncurry_factorStochGrad_storm (r := r) hMeas
      have hΞp_m : Measurable (Function.uncurry Ξp) := by
        have heq : Function.uncurry Ξp =
            (fun q' : (Fin (t + 1) → Ξ) × Ξ ↦
              Function.uncurry (factorStochGrad gradStoch) (Vp1 q'.1, q'.2)) -
            (fun q' : (Fin (t + 1) → Ξ) × Ξ ↦ loraGrad gradF (Vp1 q'.1)) := rfl
        rw [heq]
        exact (hfsg.comp ((hVp1_m.comp measurable_fst).prodMk measurable_snd)).sub
          (hcont_grad.measurable.comp (hVp1_m.comp measurable_fst))
      have hXp_m : Measurable (Function.uncurry Xp) := by
        have heq : Function.uncurry Xp =
            (fun q' : (Fin (t + 1) → Ξ) × Ξ ↦
              Function.uncurry (factorStochGrad gradStoch) (Vp1 q'.1, q'.2)) -
            (fun q' : (Fin (t + 1) → Ξ) × Ξ ↦
              Function.uncurry (factorStochGrad gradStoch) (Vp0 q'.1, q'.2)) := rfl
        rw [heq]
        exact (hfsg.comp ((hVp1_m.comp measurable_fst).prodMk measurable_snd)).sub
          (hfsg.comp ((hVp0_m.comp measurable_fst).prodMk measurable_snd))
      have hΘp_m : Measurable (Function.uncurry Θp) :=
        hXp_m.sub ((hcont_grad.measurable.comp (hVp1_m.comp measurable_fst)).sub
          (hcont_grad.measurable.comp (hVp0_m.comp measurable_fst)))
      have hWp_m : Measurable (Function.uncurry Wp) :=
        (hΞp_m.const_smul a).add (hΘp_m.const_smul q)
      have hΞ_fib : ∀ p,
          Integrable (fun ξ ↦ ‖Ξp p ξ‖ ^ 2) μ₀ ∧ ∫ ξ, ‖Ξp p ξ‖ ^ 2 ∂μ₀ ≤ ST ^ 2 := by
        intro p
        have h1 := integral_norm_factorStochGrad_sub_sq_le μ₀ (Vp1 p)
          (hInt _) (hIntVar _) (hVar _)
        refine ⟨h1.1, h1.2.trans ?_⟩
        have hV := hVp1_norm p
        have hSTsq : σ ^ 2 * RT ^ 2 = ST ^ 2 := by
          dsimp only [ST, stormNoiseScale]
          ring
        rw [← hSTsq]
        gcongr
      have hΘ_fib : ∀ p,
          Integrable (fun ξ ↦ ‖Θp p ξ‖ ^ 2) μ₀ ∧ ∫ ξ, ‖Θp p ξ‖ ^ 2 ∂μ₀ ≤ ΛT2 * η ^ 2 := by
        intro p
        have hXint : Integrable (Xp p) μ₀ :=
          (integral_factorStochGrad_eq μ₀ (Vp1 p) (hInt _) (hUnb _)).1.sub
            (integral_factorStochGrad_eq μ₀ (Vp0 p) (hInt _) (hUnb _)).1
        have hXmean : ∫ ξ, Xp p ξ ∂μ₀ = loraGrad gradF (Vp1 p) - loraGrad gradF (Vp0 p) := by
          have h1 := integral_factorStochGrad_eq μ₀ (Vp1 p) (hInt _) (hUnb _)
          have h0 := integral_factorStochGrad_eq μ₀ (Vp0 p) (hInt _) (hUnb _)
          rw [integral_sub h1.1 h0.1, h1.2, h0.2]
        have hmss_p := integral_norm_factorStochGrad_sub_factorStochGrad_sq_le_intermediate
          μ₀ hell (Vp0 p) (Vp1 p) (hInt _) (hInt _) (hInt 0) (hUnb _) (hUnb 0)
          (hIntVar _) (hVar _) (hIntMss _ _) (hMss _ _) (hIntMss _ _) (hMss _ _)
        have hXsq_int : Integrable (fun ξ ↦ ‖Xp p ξ‖ ^ 2) μ₀ := by
          have hdiff : ∀ ξ, Xp p ξ =
              liftFactorGradStorm (Vp1 p)
                (gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ) +
              liftFactorGradStorm (Vp1 p - Vp0 p) (gradStoch (loraProduct (Vp0 p)) ξ) := by
            intro ξ
            ext (i | j) k <;>
              simp [Xp, factorStochGrad_def, liftFactorGradStorm, Matrix.sub_mul,
                Matrix.mul_sub, Matrix.transpose_sub]
          have h0_sq : Integrable (fun ξ ↦ ‖gradStoch (loraProduct (Vp0 p)) ξ‖ ^ 2) μ₀ := by
            have hpt0 : ∀ ξ, ‖gradStoch (loraProduct (Vp0 p)) ξ‖ ^ 2 ≤
                2 * ‖gradStoch (loraProduct (Vp0 p)) ξ - gradF (loraProduct (Vp0 p))‖ ^ 2 +
                  2 * ‖gradF (loraProduct (Vp0 p))‖ ^ 2 := by
              intro ξ
              have htri : ‖gradStoch (loraProduct (Vp0 p)) ξ‖ ≤
                  ‖gradStoch (loraProduct (Vp0 p)) ξ - gradF (loraProduct (Vp0 p))‖ +
                    ‖gradF (loraProduct (Vp0 p))‖ := by
                simpa only [sub_add_cancel] using norm_add_le
                  (gradStoch (loraProduct (Vp0 p)) ξ - gradF (loraProduct (Vp0 p)))
                  (gradF (loraProduct (Vp0 p)))
              nlinarith [norm_nonneg (gradStoch (loraProduct (Vp0 p)) ξ),
                sq_nonneg (‖gradStoch (loraProduct (Vp0 p)) ξ - gradF (loraProduct (Vp0 p))‖ -
                  ‖gradF (loraProduct (Vp0 p))‖)]
            refine (((hIntVar (loraProduct (Vp0 p))).const_mul 2).add
              (integrable_const (2 * ‖gradF (loraProduct (Vp0 p))‖ ^ 2))).mono'
              ((Integrable.norm (hInt (loraProduct (Vp0 p)))).aestronglyMeasurable.pow 2)
              (ae_of_all _ fun ξ ↦ ?_)
            have hnonneg :
                0 ≤ 2 * ‖gradStoch (loraProduct (Vp0 p)) ξ - gradF (loraProduct (Vp0 p))‖ ^ 2 +
                  2 * ‖gradF (loraProduct (Vp0 p))‖ ^ 2 := by positivity
            simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _),
              Real.norm_of_nonneg hnonneg] using hpt0 ξ
          have hptX : ∀ ξ, ‖Xp p ξ‖ ^ 2 ≤
              2 * ‖Vp1 p‖ ^ 2 *
                ‖gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ‖ ^ 2 +
              2 * ‖Vp1 p - Vp0 p‖ ^ 2 * ‖gradStoch (loraProduct (Vp0 p)) ξ‖ ^ 2 := by
            intro ξ
            rw [hdiff ξ]
            have htri := norm_add_le
              (liftFactorGradStorm (Vp1 p)
                (gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ))
              (liftFactorGradStorm (Vp1 p - Vp0 p) (gradStoch (loraProduct (Vp0 p)) ξ))
            have h1 := norm_liftFactorGradStorm_le (Vp1 p)
              (gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ)
            have h2 := norm_liftFactorGradStorm_le (Vp1 p - Vp0 p)
              (gradStoch (loraProduct (Vp0 p)) ξ)
            nlinarith [norm_nonneg (liftFactorGradStorm (Vp1 p)
                (gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ) +
              liftFactorGradStorm (Vp1 p - Vp0 p) (gradStoch (loraProduct (Vp0 p)) ξ)),
              norm_nonneg (liftFactorGradStorm (Vp1 p)
                (gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ)),
              norm_nonneg (liftFactorGradStorm (Vp1 p - Vp0 p) (gradStoch (loraProduct (Vp0 p)) ξ)),
              sq_nonneg (‖liftFactorGradStorm (Vp1 p)
                (gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ)‖ -
                ‖liftFactorGradStorm (Vp1 p - Vp0 p) (gradStoch (loraProduct (Vp0 p)) ξ)‖),
              norm_nonneg (Vp1 p), norm_nonneg (Vp1 p - Vp0 p),
              norm_nonneg (gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ),
              norm_nonneg (gradStoch (loraProduct (Vp0 p)) ξ)]
          refine (((hIntMss (loraProduct (Vp1 p)) (loraProduct (Vp0 p))).const_mul
              (2 * ‖Vp1 p‖ ^ 2)).add (h0_sq.const_mul (2 * ‖Vp1 p - Vp0 p‖ ^ 2))).mono'
            ((Integrable.norm hXint).aestronglyMeasurable.pow 2) (ae_of_all _ fun ξ ↦ ?_)
          have hnonneg :
              0 ≤ 2 * ‖Vp1 p‖ ^ 2 *
                ‖gradStoch (loraProduct (Vp1 p)) ξ - gradStoch (loraProduct (Vp0 p)) ξ‖ ^ 2 +
              2 * ‖Vp1 p - Vp0 p‖ ^ 2 * ‖gradStoch (loraProduct (Vp0 p)) ξ‖ ^ 2 := by positivity
          simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _),
            Real.norm_of_nonneg hnonneg] using hptX ξ
        have hcent := integrable_centered_norm_sq_le μ₀ hXint hXmean hXsq_int
        have hmaxR : max ‖Vp0 p‖ ‖Vp1 p‖ ≤ RT := max_le (hVp0_norm p) (hVp1_norm p)
        have hcoeff_le :
            2 * ell ^ 2 * (max ‖Vp0 p‖ ‖Vp1 p‖) ^ 4 +
              2 * ((‖gradF 0‖ + ell * (max ‖Vp0 p‖ ‖Vp1 p‖) ^ 2 / 2) ^ 2 + σ ^ 2) ≤ ΛT2 := by
          dsimp only [ΛT2, stormMssLipSq]
          have hmax0 : 0 ≤ max ‖Vp0 p‖ ‖Vp1 p‖ := le_trans (norm_nonneg _) (le_max_left _ _)
          gcongr
        refine ⟨hcent.1, hcent.2.trans (hmss_p.trans ?_)⟩
        have hdiff_n := hVp_diff p
        gcongr
      have hWp_fib : ∀ p,
          Integrable (fun ξ ↦ ‖Wp p ξ‖ ^ 2) μ₀ ∧
            ∫ ξ, ‖Wp p ξ‖ ^ 2 ∂μ₀ ≤ 2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2 := by
        intro p
        have hptW : ∀ ξ, ‖Wp p ξ‖ ^ 2 ≤ 2 * a ^ 2 * ‖Ξp p ξ‖ ^ 2 + 2 * q ^ 2 * ‖Θp p ξ‖ ^ 2 := by
          intro ξ
          dsimp only [Wp]
          set x := ‖Ξp p ξ‖
          set y := ‖Θp p ξ‖
          have hx : 0 ≤ x := norm_nonneg _
          have hy : 0 ≤ y := norm_nonneg _
          have htri : ‖a • Ξp p ξ + q • Θp p ξ‖ ≤ a * x + q * y := by
            calc
              ‖a • Ξp p ξ + q • Θp p ξ‖ ≤ ‖a • Ξp p ξ‖ + ‖q • Θp p ξ‖ := norm_add_le _ _
              _ = a * x + q * y := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0.le,
                    Real.norm_of_nonneg hq0]
          have hsq1 : ‖a • Ξp p ξ + q • Θp p ξ‖ ^ 2 ≤ (a * x + q * y) ^ 2 := by
            nlinarith only [norm_nonneg (a • Ξp p ξ + q • Θp p ξ), htri, hx, hy, ha0, hq0]
          have hsq2 : (a * x + q * y) ^ 2 ≤ 2 * a ^ 2 * x ^ 2 + 2 * q ^ 2 * y ^ 2 := by
            nlinarith only [sq_nonneg (a * x - q * y)]
          exact hsq1.trans hsq2
        have hWp_p : Measurable (fun ξ ↦ Function.uncurry Wp (p, ξ)) :=
          Measurable.comp hWp_m (measurable_const.prodMk measurable_id)
        have hWp_aesm : AEStronglyMeasurable (fun ξ ↦ ‖Wp p ξ‖ ^ 2) μ₀ := by
          have h1 : Measurable (fun ξ ↦ ‖Function.uncurry Wp (p, ξ)‖ ^ 2) :=
            (continuous_norm.pow 2).measurable.comp hWp_p
          simpa only [Function.uncurry_apply_pair] using h1.aestronglyMeasurable
        have hIntW : Integrable (fun ξ ↦ ‖Wp p ξ‖ ^ 2) μ₀ := by
          refine (Integrable.add
            (Integrable.const_mul (hΞ_fib p).1 (2 * a ^ 2))
            (Integrable.const_mul (hΘ_fib p).1 (2 * q ^ 2))).mono'
            hWp_aesm
            (ae_of_all _ fun ξ ↦ ?_)
          have hnonneg :
              0 ≤ 2 * a ^ 2 * ‖Ξp p ξ‖ ^ 2 + 2 * q ^ 2 * ‖Θp p ξ‖ ^ 2 := by positivity
          simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _),
            Real.norm_of_nonneg hnonneg] using hptW ξ
        refine ⟨hIntW, ?_⟩
        calc
          ∫ ξ, ‖Wp p ξ‖ ^ 2 ∂μ₀
            ≤ ∫ ξ, (2 * a ^ 2 * ‖Ξp p ξ‖ ^ 2 + 2 * q ^ 2 * ‖Θp p ξ‖ ^ 2) ∂μ₀ :=
              integral_mono hIntW (((hΞ_fib p).1.const_mul _).add ((hΘ_fib p).1.const_mul _)) hptW
          _ = 2 * a ^ 2 * (∫ ξ, ‖Ξp p ξ‖ ^ 2 ∂μ₀) + 2 * q ^ 2 * (∫ ξ, ‖Θp p ξ‖ ^ 2 ∂μ₀) := by
              rw [integral_add ((hΞ_fib p).1.const_mul _) ((hΘ_fib p).1.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ 2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * (ΛT2 * η ^ 2) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (hΞ_fib p).2 (by positivity))
                (mul_le_mul_of_nonneg_left (hΘ_fib p).2 (by positivity))
          _ = 2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2 := by ring
      have hWp_prod : Integrable (fun r' : (Fin (t + 1) → Ξ) × Ξ ↦ ‖Wp r'.1 r'.2‖ ^ 2)
          ((Measure.pi fun _ : Fin (t + 1) ↦ μ₀).prod μ₀) :=
        integrable_prod_of_bound_integral_nonneg (g := fun p ξ ↦ ‖Wp p ξ‖ ^ 2)
          ((continuous_norm.pow 2).measurable.comp hWp_m)
          (fun _ _ ↦ sq_nonneg _)
          (fun p ↦ (hWp_fib p).1)
          (fun p ↦ (hWp_fib p).2)
      have hWp_iid : Integrable (fun ω ↦ ‖Wp (pastSamples (t + 1) ω) (ω (t + 1))‖ ^ 2)
          (iidProductMeasure μ₀) :=
        integrable_step_iidProduct μ₀ (t + 1) (Φ := fun p ξ ↦ ‖Wp p ξ‖ ^ 2) hWp_prod
      have hWp_iid_le :
          ∫ ω, ‖Wp (pastSamples (t + 1) ω) (ω (t + 1))‖ ^ 2 ∂iidProductMeasure μ₀ ≤
            2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2 := by
        rw [integral_step_iidProduct μ₀ (t + 1) (Φ := fun p ξ ↦ ‖Wp p ξ‖ ^ 2) hWp_prod]
        calc
          ∫ p, (∫ ξ, ‖Wp p ξ‖ ^ 2 ∂μ₀) ∂Measure.pi (fun _ : Fin (t + 1) ↦ μ₀)
            ≤ ∫ _ : Fin (t + 1) → Ξ, (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2)
                ∂Measure.pi (fun _ : Fin (t + 1) ↦ μ₀) :=
              integral_mono hWp_prod.integral_prod_left (integrable_const _)
                (fun p ↦ (hWp_fib p).2)
          _ = 2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2 := by simp
      have hEp2_pi : Integrable (fun p ↦ ‖q • Ep p‖ ^ 2)
          (Measure.pi fun _ : Fin (t + 1) ↦ μ₀) := by
        have hcomp_eq : (fun ω ↦ ‖q • Ep (pastSamples (t + 1) ω)‖ ^ 2) =
            fun ω ↦ q ^ 2 * ‖E t ω‖ ^ 2 := by
          ext ω
          have hE_eq : E t ω = Ep (pastSamples (t + 1) ω) := by
            simp [E, Ep, stormDirection, stormIterate, stormState_eq_prefix]
          rw [← hE_eq, norm_smul, Real.norm_of_nonneg hq0, mul_pow]
        have hInt_omega : Integrable ((fun p ↦ ‖q • Ep p‖ ^ 2) ∘ pastSamples (t + 1))
            (iidProductMeasure μ₀) := by
          change Integrable (fun ω ↦ ‖q • Ep (pastSamples (t + 1) ω)‖ ^ 2) (iidProductMeasure μ₀)
          rw [hcomp_eq]
          exact hEt2.const_mul (q ^ 2)
        rw [← (measurePreserving_pastSamples μ₀ (t + 1)).map_eq]
        exact (integrable_map_measure
          ((continuous_norm.pow 2).measurable.comp (hEp_m.const_smul q)).aestronglyMeasurable
          (measurable_pastSamples (t + 1)).aemeasurable).2 hInt_omega
      have hWp_mean0 : ∀ p, ∫ ξ, Wp p ξ ∂μ₀ = 0 := by
        intro p
        have hΞ_mean0 : ∫ ξ, Ξp p ξ ∂μ₀ = 0 := by
          have h1 := integral_factorStochGrad_eq μ₀ (Vp1 p) (hInt _) (hUnb _)
          dsimp only [Ξp]
          rw [integral_sub h1.1 (integrable_const _), h1.2, integral_const]
          simp
        have hΘ_mean0 : ∫ ξ, Θp p ξ ∂μ₀ = 0 := by
          have h1 := integral_factorStochGrad_eq μ₀ (Vp1 p) (hInt _) (hUnb _)
          have h0 := integral_factorStochGrad_eq μ₀ (Vp0 p) (hInt _) (hUnb _)
          have hdiff_int : Integrable
              (fun ξ ↦ factorStochGrad gradStoch (Vp1 p) ξ - factorStochGrad gradStoch (Vp0 p) ξ)
              μ₀ := Integrable.sub h1.1 h0.1
          dsimp only [Θp, Xp]
          rw [integral_sub hdiff_int (integrable_const _),
            integral_sub h1.1 h0.1, h1.2, h0.2, integral_const]
          simp
        have hΞint : Integrable (Ξp p) μ₀ :=
          Integrable.sub (integral_factorStochGrad_eq μ₀ (Vp1 p) (hInt _) (hUnb _)).1
            (integrable_const _)
        have hΘint : Integrable (Θp p) μ₀ :=
          Integrable.sub
            (Integrable.sub (integral_factorStochGrad_eq μ₀ (Vp1 p) (hInt _) (hUnb _)).1
              (integral_factorStochGrad_eq μ₀ (Vp0 p) (hInt _) (hUnb _)).1)
            (integrable_const _)
        have haΞ : Integrable (fun ξ ↦ a • Ξp p ξ) μ₀ := Integrable.smul a hΞint
        have hqΘ : Integrable (fun ξ ↦ q • Θp p ξ) μ₀ := Integrable.smul q hΘint
        dsimp only [Wp]
        rw [integral_add haΞ hqΘ,
          integral_smul, integral_smul, hΞ_mean0, hΘ_mean0, smul_zero, smul_zero, add_zero]
      have hsmul_eq : ∀ (c : ℝ) (x : Matrix (m ⊕ n) r ℝ),
          (@InnerProductSpace.toNormedSpace ℝ (Matrix (m ⊕ n) r ℝ) _ _
            (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := m ⊕ n) (n := r)
              (E := ℝ))).toSMul.smul c x = c • x := fun c x ↦ by
        refine ext_inner_right ℝ fun y ↦ ?_
        have h1 := (@InnerProductSpace.smul_left ℝ (Matrix (m ⊕ n) r ℝ) _ _
          (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := m ⊕ n) (n := r) (E := ℝ))) x y c
        have h2 := Matrix.frobenius_inner_smul_left (E := ℝ) c x y
        rw [conj_trivial] at h1 h2
        exact h1.trans h2.symm
      have hns :
          (@InnerProductSpace.toNormedSpace ℝ (Matrix (m ⊕ n) r ℝ) _ _
            (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := m ⊕ n) (n := r) (E := ℝ))) =
            Matrix.frobeniusNormedSpace :=
        NormedSpace.ext (funext fun c ↦ funext fun x ↦ hsmul_eq c x)
      have horth :
          ∫ ω, ⟪q • Ep (pastSamples (t + 1) ω), Wp (pastSamples (t + 1) ω) (ω (t + 1))⟫_ℝ
            ∂iidProductMeasure μ₀ = 0 :=
        integral_inner_step_eq_zero μ₀ (t + 1)
          (hEp_m.const_smul q).aestronglyMeasurable
          hWp_m.aestronglyMeasurable
          hEp2_pi
          hWp_prod
          (fun p ↦ (congrArg (fun N : NormedSpace ℝ (Matrix (m ⊕ n) r ℝ) ↦
            @MeasureTheory.integral Ξ (Matrix (m ⊕ n) r ℝ) _ N _ μ₀ (Wp p)) hns).trans
            (hWp_mean0 p))
      have hcross_int :
          Integrable (fun ω ↦ 2 *
            ⟪q • Ep (pastSamples (t + 1) ω), Wp (pastSamples (t + 1) ω) (ω (t + 1))⟫_ℝ)
            (iidProductMeasure μ₀) :=
        (integrable_inner_step μ₀ (t + 1)
          (hEp_m.const_smul q).aestronglyMeasurable
          hWp_m.aestronglyMeasurable
          hEp2_pi
          hWp_prod).const_mul 2
      have hsq_id :
          (fun ω ↦ ‖E (t + 1) ω‖ ^ 2) =
            fun ω ↦ (q ^ 2 * ‖E t ω‖ ^ 2 +
              2 * ⟪q • Ep (pastSamples (t + 1) ω), Wp (pastSamples (t + 1) ω) (ω (t + 1))⟫_ℝ) +
              ‖Wp (pastSamples (t + 1) ω) (ω (t + 1))‖ ^ 2 := by
        ext ω
        rw [hE_split ω, norm_add_sq_real]
        have hE_eq : E t ω = Ep (pastSamples (t + 1) ω) := by
          simp [E, Ep, stormDirection, stormIterate, stormState_eq_prefix]
        rw [← hE_eq, norm_smul, Real.norm_of_nonneg hq0, mul_pow]
      have hEt1_2 : Integrable (fun ω ↦ ‖E (t + 1) ω‖ ^ 2) (iidProductMeasure μ₀) := by
        rw [hsq_id]
        have h1 : Integrable (fun ω ↦ q ^ 2 * ‖E t ω‖ ^ 2) (iidProductMeasure μ₀) :=
          Integrable.const_mul hEt2 (q ^ 2)
        have h2 : Integrable (fun ω ↦ q ^ 2 * ‖E t ω‖ ^ 2 +
            2 * ⟪q • Ep (pastSamples (t + 1) ω), Wp (pastSamples (t + 1) ω) (ω (t + 1))⟫_ℝ)
            (iidProductMeasure μ₀) :=
          Integrable.add h1 hcross_int
        exact Integrable.add h2 hWp_iid
      have hEq_step :
          ∫ ω, ‖E (t + 1) ω‖ ^ 2 ∂iidProductMeasure μ₀ =
            q ^ 2 * (∫ ω, ‖E t ω‖ ^ 2 ∂iidProductMeasure μ₀) +
              ∫ ω, ‖Wp (pastSamples (t + 1) ω) (ω (t + 1))‖ ^ 2 ∂iidProductMeasure μ₀ := by
        have h1 : Integrable (fun ω ↦ q ^ 2 * ‖E t ω‖ ^ 2) (iidProductMeasure μ₀) :=
          Integrable.const_mul hEt2 (q ^ 2)
        have h12 : Integrable (fun ω ↦ q ^ 2 * ‖E t ω‖ ^ 2 +
            2 * ⟪q • Ep (pastSamples (t + 1) ω), Wp (pastSamples (t + 1) ω) (ω (t + 1))⟫_ℝ)
            (iidProductMeasure μ₀) :=
          Integrable.add h1 hcross_int
        rw [hsq_id, integral_add h12 hWp_iid, integral_add h1 hcross_int,
          integral_const_mul, integral_const_mul, horth]
        ring
      have hstep_comb :
          q ^ 2 * (∫ ω, ‖E t ω‖ ^ 2 ∂iidProductMeasure μ₀) +
              ∫ ω, ‖Wp (pastSamples (t + 1) ω) (ω (t + 1))‖ ^ 2 ∂iidProductMeasure μ₀ ≤
            q ^ 2 * ((q ^ 2) ^ t * S0 ^ 2 +
              (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) * ∑ k ∈ range t, (q ^ 2) ^ k) +
              (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) := by
        gcongr
      have hsum_alg :
          q ^ 2 * ((q ^ 2) ^ t * S0 ^ 2 +
            (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) * ∑ k ∈ range t, (q ^ 2) ^ k) +
            (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) =
          (q ^ 2) ^ (t + 1) * S0 ^ 2 +
            (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) *
              ∑ k ∈ range (t + 1), (q ^ 2) ^ k := by
        set r2 := q ^ 2
        set C := 2 * a ^ 2 * ST ^ 2 + 2 * r2 * ΛT2 * η ^ 2
        have ha : r2 * (r2 ^ t * S0 ^ 2 + C * ∑ k ∈ range t, r2 ^ k) + C =
            (r2 * r2 ^ t) * S0 ^ 2 + C * (r2 * ∑ k ∈ range t, r2 ^ k + 1) := by ring
        rw [ha, ← pow_succ', Finset.mul_sum]
        simp only [← pow_succ', Finset.sum_range_succ', pow_zero]
      exact ⟨hEt1_2, (hEq_step.trans_le hstep_comb).trans_eq hsum_alg⟩

/-- Lemma F.1 (`lem:vr-tracking`, `\eqref{eq:appendix-vr-tracking}`): for every horizon `T ≥ 1`,
`T⁻¹ ∑_{t < T} 𝔼‖D_t - ∇ J(V_t)‖_F ≤ S₀ / (a T) + √(2 a) S_T + Λ_T η / √a`. -/
theorem storm_tracking [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ell σ : ℝ} (hell : 0 ≤ ell) (hσ : 0 ≤ σ)
    {gradF : Matrix m n ℝ → Matrix m n ℝ}
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntVar : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (hIntMss : ∀ W W', Integrable (fun ξ ↦ ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2) μ₀)
    (hMss : ∀ W W',
      ∫ ξ, ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2 ∂μ₀ ≤ ell ^ 2 * ‖W - W'‖ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) *
        ∑ t ∈ range T,
          ∫ ω,
            ‖stormDirection gradStoch V₀ T ω t -
              loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖
            ∂iidProductMeasure μ₀ ≤
      stormInitNoise σ ‖V₀‖ / (stormA T * T) +
        Real.sqrt (2 * stormA T) * stormNoiseScale σ ‖V₀‖ T +
        stormMssLip ell ‖gradF 0‖ σ ‖V₀‖ T * stormEta T / Real.sqrt (stormA T) := by
  set a := stormA T
  set η := stormEta T
  set q := 1 - a
  set RT := stormRadius ‖V₀‖ T
  set ST := stormNoiseScale σ ‖V₀‖ T
  set S0 := stormInitNoise σ ‖V₀‖
  set ΛT2 := stormMssLipSq ell ‖gradF 0‖ σ ‖V₀‖ T
  set ΛT := stormMssLip ell ‖gradF 0‖ σ ‖V₀‖ T
  have ha0 : 0 < a := stormA_pos hT
  have ha1 : a ≤ 1 := stormA_le_one hT
  have hη0 : 0 < η := stormEta_pos hT
  have hq0 : 0 ≤ q := one_sub_stormA_nonneg hT
  have hq1 : q < 1 := one_sub_stormA_lt_one hT
  have hRT0 : 0 ≤ RT := stormRadius_nonneg (norm_nonneg V₀) hT
  have hST0 : 0 ≤ ST := mul_nonneg hσ hRT0
  have hS0_0 : 0 ≤ S0 := mul_nonneg hσ (norm_nonneg V₀)
  have hΛT2_0 : 0 ≤ ΛT2 := stormMssLipSq_nonneg ell ‖gradF 0‖ σ ‖V₀‖ T
  have hΛT0 : 0 ≤ ΛT := Real.sqrt_nonneg _
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)
  have hlipF : ∀ W W', ‖gradF W - gradF W'‖ ≤ ell * ‖W - W'‖ := fun W W' ↦
    norm_grad_sub_le_of_mss μ₀ hell (hInt W) (hInt W') (hUnb W) (hUnb W')
      (hIntMss W W') (hMss W W')
  have hcont_grad : Continuous (loraGrad (r := r) gradF) := by
    have hK1 : LipschitzWith (Real.toNNReal ell) gradF :=
      LipschitzWith.of_dist_le' fun x y ↦ by
        simpa only [dist_eq_norm] using hlipF x y
    have hK : LipschitzWith ⟨ell, hell⟩ gradF := by
      have hsub : Real.toNNReal ell = ⟨ell, hell⟩ :=
        Subtype.ext (Real.coe_toNNReal ell hell)
      rwa [hsub] at hK1
    exact continuous_loraGrad_storm hK.continuous
  let E : ℕ → (ℕ → Ξ) → Matrix (m ⊕ n) r ℝ := fun t ω ↦
    stormDirection gradStoch V₀ T ω t - loraGrad gradF (stormIterate gradStoch V₀ T ω t)
  have hEm : ∀ t, Measurable (E t) := fun t ↦
    (measurable_stormDirection hMeas V₀ T t).sub
      (hcont_grad.measurable.comp (measurable_stormIterate hMeas V₀ T t))
  have hE2_rec := storm_tracking_error_sq μ₀ hell hσ hMeas hInt hUnb hIntVar hVar
    hIntMss hMss V₀ hT
  have hpointwise : ∀ t ∈ range T,
      ∫ ω, ‖E t ω‖ ∂iidProductMeasure μ₀ ≤
        q ^ t * S0 + Real.sqrt (2 * a) * ST + ΛT * η / Real.sqrt a := by
    intro t ht
    have htT : t < T := mem_range.1 ht
    rcases hE2_rec t htT with ⟨hEt2, hEt2_le⟩
    have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
    have hq2_lt : q ^ 2 < 1 := by nlinarith
    have h1q2 : 1 - q ^ 2 = a * (2 - a) := by
      dsimp only [q]
      ring
    have h2a : 1 ≤ 2 - a := by linarith
    have h2q2 : 2 * q ^ 2 ≤ 2 - a := by
      dsimp only [q]
      nlinarith [sq_nonneg a]
    have hinv_eq : (1 - q ^ 2)⁻¹ = (a * (2 - a))⁻¹ := by rw [h1q2]
    have hgeom : ∑ k ∈ range t, (q ^ 2) ^ k ≤ (a * (2 - a))⁻¹ :=
      (geom_sum_le_inv_storm hq2_nn hq2_lt t).trans (by rw [hinv_eq])
    have hterm_a : 2 * a ^ 2 * (a * (2 - a))⁻¹ ≤ 2 * a := by
      have hpos : 0 < a * (2 - a) := by positivity
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      nlinarith [sq_nonneg a]
    have hterm_q : 2 * q ^ 2 * (a * (2 - a))⁻¹ ≤ a⁻¹ := by
      have hpos : 0 < a * (2 - a) := by positivity
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      have h1 : 2 * q ^ 2 ≤ (2 - a) * (a * a⁻¹) := by
        rw [mul_inv_cancel₀ ha0.ne', mul_one]
        exact h2q2
      linarith [show a⁻¹ * (a * (2 - a)) = (2 - a) * (a * a⁻¹) by ring]
    have hE2_simp :
        ∫ ω, ‖E t ω‖ ^ 2 ∂iidProductMeasure μ₀ ≤
          (q ^ t * S0) ^ 2 + (Real.sqrt (2 * a) * ST) ^ 2 +
            (ΛT * η / Real.sqrt a) ^ 2 := by
      have hs0_eq : (q ^ 2) ^ t * S0 ^ 2 = (q ^ t * S0) ^ 2 := by
        rw [← pow_mul, mul_comm 2 t, pow_mul, mul_pow]
      have hst_eq : 2 * a * ST ^ 2 = (Real.sqrt (2 * a) * ST) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hlt_eq : ΛT2 * η ^ 2 * a⁻¹ = (ΛT * η / Real.sqrt a) ^ 2 := by
        dsimp only [ΛT, stormMssLip]
        rw [div_pow, mul_pow, Real.sq_sqrt ha0.le, Real.sq_sqrt hΛT2_0, div_eq_mul_inv]
      have hcomb :
          (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) * ∑ k ∈ range t, (q ^ 2) ^ k ≤
            2 * a * ST ^ 2 + ΛT2 * η ^ 2 * a⁻¹ := by
        calc
          (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) * ∑ k ∈ range t, (q ^ 2) ^ k
            ≤ (2 * a ^ 2 * ST ^ 2 + 2 * q ^ 2 * ΛT2 * η ^ 2) * (a * (2 - a))⁻¹ :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = (2 * a ^ 2 * (a * (2 - a))⁻¹) * ST ^ 2 +
                (2 * q ^ 2 * (a * (2 - a))⁻¹) * (ΛT2 * η ^ 2) := by ring
          _ ≤ (2 * a) * ST ^ 2 + a⁻¹ * (ΛT2 * η ^ 2) :=
              add_le_add
                (mul_le_mul_of_nonneg_right hterm_a (sq_nonneg ST))
                (mul_le_mul_of_nonneg_right hterm_q (by positivity))
          _ = 2 * a * ST ^ 2 + ΛT2 * η ^ 2 * a⁻¹ := by ring
      linarith
    have hcs := integral_norm_le_sqrt_integral_norm_sq μ₀ (hEm t).aestronglyMeasurable hEt2
    have hrt := Real.sqrt_le_sqrt hE2_simp
    have hsub := sqrt_three_add_le
      (sq_nonneg (q ^ t * S0)) (sq_nonneg (Real.sqrt (2 * a) * ST))
      (sq_nonneg (ΛT * η / Real.sqrt a))
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_sq (by positivity)] at hsub
    linarith
  have hgeom_avg : ∑ t ∈ range T, q ^ t ≤ a⁻¹ := by
    have h1q : 1 - q = a := by dsimp only [q]; ring
    simpa [h1q] using geom_sum_le_inv_storm hq0 hq1 T
  calc
    (1 / (T : ℝ)) * ∑ t ∈ range T, ∫ ω, ‖E t ω‖ ∂iidProductMeasure μ₀
      ≤ (1 / (T : ℝ)) *
          ∑ t ∈ range T, (q ^ t * S0 + Real.sqrt (2 * a) * ST + ΛT * η / Real.sqrt a) := by
        gcongr with t ht
        exact hpointwise t ht
    _ = (1 / (T : ℝ)) *
          ((∑ t ∈ range T, q ^ t) * S0 +
            (T : ℝ) * (Real.sqrt (2 * a) * ST + ΛT * η / Real.sqrt a)) := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_mul, add_assoc]
        ring
    _ ≤ (1 / (T : ℝ)) *
          (a⁻¹ * S0 + (T : ℝ) * (Real.sqrt (2 * a) * ST + ΛT * η / Real.sqrt a)) := by
        gcongr
    _ = S0 / (a * T) + Real.sqrt (2 * a) * ST + ΛT * η / Real.sqrt a := by
        field_simp [hTpos.ne', ha0.ne']
        ring

end Tracking


end Papers.arxiv_2607_21975

end
