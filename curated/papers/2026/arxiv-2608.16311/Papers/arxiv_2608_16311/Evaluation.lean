module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sandeep Banik and Naira Hovakimyan, "Flip-Team: Cooperative Takeover Games with Stochastic Human
Override", arXiv:2608.16311 (v1), https://arxiv.org/abs/2608.16311. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_16311.LinearQuadraticExact
public import PaperLib.Analysis.Matrix.HermitianInverse

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Evaluation Systems, Critical Thresholds, and Dimensional Switching Structure

Formalizes the mathematical content of Section V of Sandeep Banik and
Naira Hovakimyan, *Flip-Team: Cooperative Takeover Games with Stochastic Human Override*
(`arXiv:2608.16311v1`, `Eval.tex`):

1. **Scalar LTI System**: concrete specification of the scalar
   discrete-time LTI `Flip-Team` system (`L = 40`, `E = 1`, `B = -0.9 * Δt`, `C = -0.6 * Δt`,
   `K = 1`, `W = 1`, `Δt = 1/10`, `G^H = 1.2`, `G^A = 1.0`, `H = 0.35`, `A = 0.2`), its unit
   override probability and positive-definiteness proofs, unconditional scalar exactness (`n = 1`),
   and the critical override probability threshold:
   `H / p ≤ A / (1 - p) ↔ H / (H + A) ≤ p`, giving `p* = 7 / 11 ∈ (0.636, 0.637)`, empty
   override band at `p = 0.4` (and `p = 0.55`), and nonempty band at `p = 0.7`.
2. **2D Vehicle Lateral Regulation**: concrete specification of
   the 2D vehicle lateral regulation system (`L = 30`, `v = 15`, `Δt = 0.1`, `p = 0.6`,
   `K_H = [-0.8, -1.5]`, `K_A = [-0.5, -1.0]`, positive-definite diagonal cost matrices), proof of
   positive-definiteness of `lqMatrix S F 0 ...`, and the uniform worst-case spectral-norm
   quadratic bound `expectedCost ≤ λ_max(P₀) * ‖x₁‖²` derived via
   `Matrix.IsHermitian.dotProduct_le_maxEigenvalue_mul`.
3. **Effect of State Dimension (Higher-Dimensional State-Dependent Switching)**: rigorous theorem
   proving that whenever `M := \tilde{P}_{k+1} - p_k⁻¹ • H_k` is indefinite (exists `x₊` with
   `x₊ᵀ M x₊ > 0` and `x₋` with `x₋ᵀ M x₋ < 0`), the override condition in
   `\label{eq:TP_quadcost_A}` is genuinely state-dependent (`x₊` leaves the retain region while
   `x₋` remains in the retain region), contrasting with the state-independent scalar case.

## Main declarations

- `Papers.arxiv_2608_16311.criticalOverrideProb`,
  `Papers.arxiv_2608_16311.div_le_div_iff_criticalOverrideProb_le`,
  `Papers.arxiv_2608_16311.overrideBandWidth_strictMono`: exact threshold equivalence
  `H / p ≤ A / (1 - p) ↔ H / (H + A) ≤ p` and monotonicity of `[H / p, A / (1 - p)]`.
- `Papers.arxiv_2608_16311.scalarLTISystem`, `Papers.arxiv_2608_16311.scalarLTIFeedback`,
  `Papers.arxiv_2608_16311.scalarLTISystem_hasPosDefCosts`,
  `Papers.arxiv_2608_16311.scalarLTI_criticalOverrideProb_eq`,
  `Papers.arxiv_2608_16311.scalarLTI_band_empty_at_pointFour`,
  `Papers.arxiv_2608_16311.scalarLTI_band_nonempty_at_pointSeven`: scalar LTI parameters,
  `p* = 7 / 11 ∈ (0.636, 0.637)`, and threshold regime evaluations at `p = 0.4`, `0.55`, `0.7`.
- `Papers.arxiv_2608_16311.vehicleLateralSystem`,
  `Papers.arxiv_2608_16311.vehicleLateralFeedback`,
  `Papers.arxiv_2608_16311.vehicleLateralSystem_hasUnitOverrideProb`,
  `Papers.arxiv_2608_16311.vehicleLateralSystem_hasPosDefCosts`,
  `Papers.arxiv_2608_16311.vehicleLateral_lqMatrix_posDef`: 2D vehicle lateral regulation model
  and positive-definiteness of its backward matrix recursion.
- `Papers.arxiv_2608_16311.lqQuadForm_le_maxEigenvalue_mul_norm_sq`,
  `Papers.arxiv_2608_16311.expectedCost_optimalPolicy_le_maxEigenvalue_mul_norm_sq`,
  `Papers.arxiv_2608_16311.vehicleLateral_expectedCost_le_maxEigenvalue`: uniform Rayleigh
  quotient spectral bound `J(x₁, α₁) ≤ λ_max(P₀^{α₁}) * (x₁ ⬝ᵥ x₁)`.
- `Papers.arxiv_2608_16311.stateDependentSwitching_of_indefinite_diff`: state-dependent switching
  theorem for indefinite `\tilde{P}_{k+1} - p_k⁻¹ H_k` in dimension `n ≥ 2`.

## Source correspondence

- `Eval.tex` (lines 1–186):
  - `\label{subsec:scalar_LTI}`, `\label{eq:critical_threshold}`: `scalarLTISystem`,
    `criticalOverrideProb`, `div_le_div_iff_criticalOverrideProb_le`,
    `scalarLTI_criticalOverrideProb_eq`.
  - `\label{subsec:vehicle_lateral}`, `\label{eq:vehicle_dynamics}`: `vehicleLateralSystem`,
    `vehicleLateralFeedback`, `lqQuadForm_le_maxEigenvalue_mul_norm_sq`,
    `expectedCost_optimalPolicy_le_maxEigenvalue_mul_norm_sq`,
    `vehicleLateral_expectedCost_le_maxEigenvalue`.
  - Effect of State Dimension (lines 178–183): `stateDependentSwitching_of_indefinite_diff`.

## Formalization Notes

See `README.md#formalization-notes` for how `stateDependentSwitching_of_indefinite_diff`
illustrates the higher-dimensional gap in Corollary 1 when `\tilde{P}_{k+1} - H_k / p_k` is
indefinite.
-/

public section

namespace Papers.arxiv_2608_16311

open scoped Matrix

section CriticalOverrideThreshold

/-- Critical override probability $p^* := H / (H + A)$. -/
@[expose] noncomputable def criticalOverrideProb (H A : ℝ) : ℝ := H / (H + A)

/-- Definitional equality for `criticalOverrideProb`. -/
theorem criticalOverrideProb_def (H A : ℝ) : criticalOverrideProb H A = H / (H + A) := rfl

/-- Exact threshold equivalence: for `H ≥ 0`, `A > 0` (so
`H + A > 0`), and `p ∈ (0, 1)`, the override feasibility band `[H / p, A / (1 - p)]` is nonempty
(`H / p ≤ A / (1 - p)`) if and only if `criticalOverrideProb H A ≤ p`. -/
theorem div_le_div_iff_criticalOverrideProb_le {H A p : ℝ} (hA : 0 < A) (hH : 0 ≤ H)
    (hp0 : 0 < p) (hp1 : p < 1) :
    H / p ≤ A / (1 - p) ↔ criticalOverrideProb H A ≤ p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsum : 0 < H + A := by linarith
  rw [criticalOverrideProb_def, div_le_iff₀ hp0, div_le_iff₀ hsum]
  constructor
  · intro h
    have hmul : H ≤ (A / (1 - p)) * p := h
    have hmul' : H * (1 - p) ≤ A * p := by
      have : (A / (1 - p)) * p * (1 - p) = A * p := by field_simp
      nlinarith
    linarith
  · intro h
    have hmul : H * (1 - p) ≤ A * p := by linarith
    have hmul' : H * (1 - p) / (1 - p) ≤ A * p / (1 - p) := div_le_div_of_nonneg_right hmul h1p.le
    have hleft : H * (1 - p) / (1 - p) = H := by field_simp
    have hright : A * p / (1 - p) = A / (1 - p) * p := by ring
    linarith

/-- Strictly positive width of `[H / p, A / (1 - p)]` increases strictly with `p` on `(0, 1)`
whenever `H > 0` and `A > 0` (or `H ≥ 0, A ≥ 0` with `H + A > 0`). -/
theorem overrideBandWidth_strictMono {H A p₁ p₂ : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hsum : 0 < H + A) (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hp₂ : p₂ < 1) :
    A / (1 - p₁) - H / p₁ < A / (1 - p₂) - H / p₂ := by
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr (hp.trans hp₂)
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr hp₂
  have hH_ge : H / p₂ ≤ H / p₁ := by
    by_cases hH0 : H = 0
    · simp [hH0]
    · have hHp : 0 < H := lt_of_le_of_ne hH (Ne.symm hH0)
      exact div_le_div_of_nonneg_left hH hp₁ hp.le
  have hA_ge : A / (1 - p₁) ≤ A / (1 - p₂) :=
    div_le_div_of_nonneg_left hA h1p₂ (sub_le_sub_left hp.le 1)
  rcases eq_or_lt_of_le hH with rfl | hHpos
  · have hApos : 0 < A := by linarith
    have hlt : A / (1 - p₁) < A / (1 - p₂) :=
      div_lt_div_of_pos_left hApos h1p₂ (sub_lt_sub_left hp 1)
    linarith
  · have hltH : H / p₂ < H / p₁ := div_lt_div_of_pos_left hHpos hp₁ hp
    linarith

end CriticalOverrideThreshold

section ScalarLTIExample

/-- Closed-loop scalar LTI `Flip-Team` system from Section V-A:
`L = 40`, `E = 1`, `B = -0.09`, `C = -0.06`, `G^H = 1.2`, `G^A = 1.0`, `H = 0.35`, `A = 0.2`,
parametrized by constant override probability `p : ℝ`. -/
@[expose] noncomputable def scalarLTISystem (p : ℝ) : LQTakeoverSystem 40 1 1 1 where
  matE := fun _ ↦ 1
  matB := fun _ ↦ ((-9 / 100 : ℝ)) • 1
  matC := fun _ ↦ ((-6 / 100 : ℝ)) • 1
  overrideProb := fun _ ↦ p
  costG := fun _ α ↦ match α with | .H => (6 / 5 : ℝ) • 1 | .A => 1
  terminalCostG := fun α ↦ match α with | .H => (6 / 5 : ℝ) • 1 | .A => 1
  costH := fun _ ↦ (7 / 20 : ℝ) • 1
  costA := fun _ ↦ (1 / 5 : ℝ) • 1

/-- Linear feedback gains `K_k = 1`, `W_k = 1` yielding closed-loop scalar coefficients
`\tilde{B} = 1 - 0.9 Δt = 0.91` and `\tilde{C} = 1 - 0.6 Δt = 0.94` (`Δt = 0.1`). -/
@[expose] noncomputable def scalarLTIFeedback : LQLinearFeedback 40 1 1 1 where
  gainK := fun _ ↦ 1
  gainW := fun _ ↦ 1

theorem scalarLTISystem_hasUnitOverrideProb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (scalarLTISystem p).HasUnitOverrideProb := fun _ ↦ ⟨hp0, hp1⟩

theorem scalarLTISystem_hasPosDefCosts (p : ℝ) :
    (scalarLTISystem p).HasPosDefCosts := by
  refine ⟨fun _ α ↦ ?_, fun α ↦ ?_, fun _ ↦ Matrix.PosDef.one.smul (by norm_num),
    fun _ ↦ Matrix.PosDef.one.smul (by norm_num)⟩
  · cases α with
    | H => exact Matrix.PosDef.one.smul (by norm_num)
    | A => exact Matrix.PosDef.one
  · cases α with
    | H => exact Matrix.PosDef.one.smul (by norm_num)
    | A => exact Matrix.PosDef.one

theorem scalarLTIFeedback_closedLoopB (p : ℝ) (k : Fin 40) :
    scalarLTIFeedback.closedLoopB (scalarLTISystem p) k = (91 / 100 : ℝ) • 1 := by
  ext i j
  fin_cases i; fin_cases j
  rw [LQLinearFeedback.closedLoopB_def]
  simp [scalarLTISystem, scalarLTIFeedback]
  norm_num

theorem scalarLTIFeedback_closedLoopC (p : ℝ) (k : Fin 40) :
    scalarLTIFeedback.closedLoopC (scalarLTISystem p) k = (94 / 100 : ℝ) • 1 := by
  ext i j
  fin_cases i; fin_cases j
  rw [LQLinearFeedback.closedLoopC_def]
  simp [scalarLTISystem, scalarLTIFeedback]
  norm_num

/-- Exact value of the critical override probability $p^* = 0.35 / (0.35 + 0.2) = 7 / 11 \in
(0.636, 0.637)$. -/
theorem scalarLTI_criticalOverrideProb_eq :
    criticalOverrideProb (7 / 20 : ℝ) (1 / 5 : ℝ) = 7 / 11 ∧
      (636 / 1000 : ℝ) < criticalOverrideProb (7 / 20 : ℝ) (1 / 5 : ℝ) ∧
      criticalOverrideProb (7 / 20 : ℝ) (1 / 5 : ℝ) < (637 / 1000 : ℝ) := by
  rw [criticalOverrideProb_def]
  constructor
  · norm_num
  · constructor <;> norm_num

/-- At `p = 0.4` (and `p = 0.55`), `p < p* = 7/11` so the override feasibility band
`[H / p, A / (1 - p)]` is empty. -/
theorem scalarLTI_band_empty_at_pointFour :
    (7 / 20 : ℝ) / (2 / 5) > (1 / 5 : ℝ) / (1 - 2 / 5) ∧
      (7 / 20 : ℝ) / (11 / 20) > (1 / 5 : ℝ) / (1 - 11 / 20) := by
  norm_num

/-- At `p = 0.7`, `p* ≤ p`, so the override feasibility band `[H / p, A / (1 - p)]` is nonempty
and `scalar_optimalValueFrom_eq_lqQuadForm` applies unconditionally. -/
theorem scalarLTI_band_nonempty_at_pointSeven :
    (7 / 20 : ℝ) / (7 / 10) ≤ (1 / 5 : ℝ) / (1 - 7 / 10) := by
  norm_num

/-- For `p ∈ [7/11, 1)`, the scalar LTI system satisfies exact team-optimality and quadratic
value identity `optimalValueFrom = paperValueFrom = xᵀ lqMatrix x` across all 40 steps. -/
theorem scalarLTI_exact_of_ge_critical {p : ℝ} (hp_crit : (7 / 11 : ℝ) ≤ p) (hp1 : p < 1) :
    (∀ (k : ℕ) (hk : k ≤ 40) (x : Fin 1 → ℝ) (α : Authority),
      optimalValueFrom (scalarLTISystem p).toTakeoverGame
        scalarLTIFeedback.controlH scalarLTIFeedback.controlA k hk x α =
        x ⬝ᵥ lqMatrix (scalarLTISystem p) scalarLTIFeedback k hk α *ᵥ x) ∧
      IsTeamOptimalPolicy (scalarLTISystem p).toTakeoverGame
        scalarLTIFeedback.controlH scalarLTIFeedback.controlA
        (lqPaperPolicyH (scalarLTISystem p) scalarLTIFeedback)
        (lqPaperPolicyA (scalarLTISystem p) scalarLTIFeedback) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp_crit
  refine scalar_optimalValueFrom_eq_lqQuadForm (scalarLTISystem p) scalarLTIFeedback
    (scalarLTISystem_hasUnitOverrideProb hp0 hp1)
    (scalarLTISystem_hasPosDefCosts p).hasSymmPosSemidefCosts fun k ↦ ?_
  have hle : criticalOverrideProb (7 / 20 : ℝ) (1 / 5 : ℝ) ≤ p := by
    rw [scalarLTI_criticalOverrideProb_eq.1]
    exact hp_crit
  have hband := (div_le_div_iff_criticalOverrideProb_le (by norm_num) (by norm_num) hp0 hp1).mpr hle
  simpa [scalarLTISystem] using hband

end ScalarLTIExample

section VehicleLateralRegulationAndRayleigh

/-- 2D vehicle lateral regulation system from Section V-B: horizon `L = 30`, state `x = [e_y,
e_ψ]ᵀ ∈ ℝ²`, longitudinal
velocity `v = 15 m/s`, `Δt = 0.1 s`, `E = [[1, 1.5], [0, 1]]`, `B = C = [[0], [0.1]]`, `p = 0.6`,
`G^H = diag(1.5, 1.0)`, `G^A = diag(1.0, 0.8)`, `H = diag(0.4, 0.3)`, `A = diag(0.2, 0.15)`. -/
@[expose] noncomputable def vehicleLateralSystem : LQTakeoverSystem 30 2 1 1 where
  matE := fun _ ↦ Matrix.of ![![1, 3 / 2], ![0, 1]]
  matB := fun _ ↦ Matrix.of ![![0], ![1 / 10]]
  matC := fun _ ↦ Matrix.of ![![0], ![1 / 10]]
  overrideProb := fun _ ↦ 3 / 5
  costG := fun _ α ↦ match α with
    | .H => Matrix.diagonal ![(3 / 2 : ℝ), 1]
    | .A => Matrix.diagonal ![(1 : ℝ), 4 / 5]
  terminalCostG := fun α ↦ match α with
    | .H => Matrix.diagonal ![(3 / 2 : ℝ), 1]
    | .A => Matrix.diagonal ![(1 : ℝ), 4 / 5]
  costH := fun _ ↦ Matrix.diagonal ![(2 / 5 : ℝ), 3 / 10]
  costA := fun _ ↦ Matrix.diagonal ![(1 / 5 : ℝ), 3 / 20]

/-- Human and autonomous linear steering gains `K_H = [-0.8, -1.5]` and `K_A = [-0.5, -1.0]`. -/
@[expose] noncomputable def vehicleLateralFeedback : LQLinearFeedback 30 2 1 1 where
  gainK := fun _ ↦ Matrix.of ![![-4 / 5, -3 / 2]]
  gainW := fun _ ↦ Matrix.of ![![-1 / 2, -1]]

theorem vehicleLateralSystem_hasUnitOverrideProb :
    vehicleLateralSystem.HasUnitOverrideProb := fun _ ↦ by
  simp only [vehicleLateralSystem]
  norm_num

theorem vehicleLateralSystem_hasPosDefCosts :
    vehicleLateralSystem.HasPosDefCosts := by
  refine ⟨fun _ α ↦ ?_, fun α ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · cases α with
    | H => exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    | A => exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · cases α with
    | H => exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    | A => exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of all backward LQ matrices `P_k^α` on `vehicleLateralSystem`. -/
theorem vehicleLateral_lqMatrix_posDef (k : ℕ) (hk : k ≤ 30) (α : Authority) :
    (lqMatrix vehicleLateralSystem vehicleLateralFeedback k hk α).PosDef :=
  lqMatrix_posDef vehicleLateralSystem vehicleLateralFeedback
    vehicleLateralSystem_hasUnitOverrideProb vehicleLateralSystem_hasPosDefCosts k hk α

/-- Uniform Rayleigh quotient bound for any real symmetric matrix `P`: `xᵀ P x ≤ λ_max(P) (x ⬝ᵥ x)`,
matching `xᵀ P₀ x ≤ λ_max(P₀) ‖x‖²` in Section V-B (`Eval.tex`, line 157). -/
theorem lqQuadForm_le_maxEigenvalue_mul_norm_sq {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (x : Fin n → ℝ) :
    x ⬝ᵥ P *ᵥ x ≤ hP.maxEigenvalue * (x ⬝ᵥ x) :=
  hP.dotProduct_le_maxEigenvalue_mul x

/-- Uniform spectral worst-case upper bound for the optimal switching policy on any
`LQTakeoverSystem` with `n ≥ 1`, `HasUnitOverrideProb`, and `HasSymmPosSemidefCosts`:
`J^*(x₁, α₁) ≤ λ_max(P₀^{α₁}) ‖x₁‖²`. -/
theorem expectedCost_optimalPolicy_le_maxEigenvalue_mul_norm_sq {L n m q : ℕ} [NeZero n]
    (S : LQTakeoverSystem L n m q) (F : LQLinearFeedback L n m q)
    (hp : S.HasUnitOverrideProb) (hpsd : S.HasSymmPosSemidefCosts)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    expectedCost S.toTakeoverGame F.controlH F.controlA x₁ α₁
        (optimalPolicyH S.toTakeoverGame F.controlH F.controlA)
        (optimalPolicyA S.toTakeoverGame F.controlH F.controlA) ≤
      (lqMatrix_isHermitian S F hp hpsd 0 (Nat.zero_le L) α₁).maxEigenvalue * (x₁ ⬝ᵥ x₁) := by
  exact (expectedCost_optimalPolicy_le_lqQuadForm S F hp hpsd x₁ α₁).trans
    ((lqMatrix_isHermitian S F hp hpsd 0 (Nat.zero_le L) α₁).dotProduct_le_maxEigenvalue_mul x₁)

/-- Application of the uniform spectral worst-case bound to the 2D vehicle lateral regulation
task (`L = 30`, `n = 2`). -/
theorem vehicleLateral_expectedCost_le_maxEigenvalue (x₁ : Fin 2 → ℝ) (α₁ : Authority) :
    expectedCost vehicleLateralSystem.toTakeoverGame
        vehicleLateralFeedback.controlH vehicleLateralFeedback.controlA x₁ α₁
        (optimalPolicyH vehicleLateralSystem.toTakeoverGame
          vehicleLateralFeedback.controlH vehicleLateralFeedback.controlA)
        (optimalPolicyA vehicleLateralSystem.toTakeoverGame
          vehicleLateralFeedback.controlH vehicleLateralFeedback.controlA) ≤
      (lqMatrix_isHermitian vehicleLateralSystem vehicleLateralFeedback
        vehicleLateralSystem_hasUnitOverrideProb
        vehicleLateralSystem_hasPosDefCosts.hasSymmPosSemidefCosts
        0 (Nat.zero_le 30) α₁).maxEigenvalue * (x₁ ⬝ᵥ x₁) :=
  expectedCost_optimalPolicy_le_maxEigenvalue_mul_norm_sq
    vehicleLateralSystem vehicleLateralFeedback
    vehicleLateralSystem_hasUnitOverrideProb
    vehicleLateralSystem_hasPosDefCosts.hasSymmPosSemidefCosts x₁ α₁

end VehicleLateralRegulationAndRayleigh

section EffectOfStateDimension

/-- **Higher-dimensional state-dependent switching (`\label{subsec:vehicle_lateral}`, Effect of
State Dimension)**: if `\tilde{P}_{k+1} - p_k⁻¹ H_k` is indefinite—meaning there exist states
`x₊, x₋ ∈ ℝⁿ` with `x₊ᵀ (\tilde{P}_{k+1} - p_k⁻¹ H_k) x₊ > 0` and
`x₋ᵀ (\tilde{P}_{k+1} - p_k⁻¹ H_k) x₋ < 0`—then the autonomous-mode LQ policy `lqPaperPolicyA` is
genuinely state-dependent: at `x₋` both agents remain idle (`{false, false}`), whereas at `x₊` the
human attempts takeover (`lqPaperPolicyH ... x₊ .A = true`). -/
theorem stateDependentSwitching_of_indefinite_diff {L n m q : ℕ}
    (S : LQTakeoverSystem L n m q) (F : LQLinearFeedback L n m q) (k : Fin L)
    (xPos xNeg : Fin n → ℝ)
    (hPos : 0 < xPos ⬝ᵥ (lqMatrixDiff S F k - (S.overrideProb k)⁻¹ • S.costH k) *ᵥ xPos)
    (hNeg : xNeg ⬝ᵥ (lqMatrixDiff S F k - (S.overrideProb k)⁻¹ • S.costH k) *ᵥ xNeg < 0) :
    lqPaperPolicyH S F k xPos .A = true ∧
      lqPaperPolicyH S F k xNeg .A = false ∧
      lqPaperPolicyA S F k xNeg .A = false := by
  simp only [dotProduct_sub_mulVec, dotProduct_smul_mulVec, ← div_eq_inv_mul, sub_pos, sub_lt_zero]
    at hPos hNeg
  simp only [lqPaperPolicyH_A, lqPaperPolicyA_A]
  have hnotPos : ¬ (xPos ⬝ᵥ lqMatrixDiff S F k *ᵥ xPos <
      xPos ⬝ᵥ S.costH k *ᵥ xPos / S.overrideProb k) := not_lt.mpr hPos.le
  refine ⟨?_, ?_, ?_⟩
  · simp only [hnotPos, ↓reduceIte]
  · simp only [hNeg, ↓reduceIte]
  · simp only [hNeg, ↓reduceIte]

end EffectOfStateDimension

end Papers.arxiv_2608_16311

end
