module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28286.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Private-Work Horizon and Synchronization Cost Optimization

This module formalizes the epoch complexity and private-work horizon analysis of Ilin and
Richtárik, *"Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration"*
(`arXiv:2610.28286v1`, Section `sec:main-cost` and Appendix `sec:horizon`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Sufficient epoch count `suffEpochs` (`K_ε(H)`, `dev:eq:time`), exponential and geometric
  expected-gap decay `exp_neg_mul_suffEpochs_le` and `expected_gap_suffEpochs_le`, and the
  modeled completion-cost bound `suffEpochs_cost_bound`.
- Exact continuous-time representation `1 - (1 - ρ)^H = 1 - e^{-λ H}` with
  `λ = -log(1 - ρ) > 0`, the relaxed cost objective `relaxedCost` (`J(H)`, `eq:ratio`), its
  derivative identity `hasDerivAt_relaxedCost` (`eq:derivative`), and the derivative sign
  factor `horizonDerivFactor` (`ψ(H)`).
- Proposition 7 (`prop:horizon`): existence and uniqueness of the positive stationary horizon
  `existsUnique_stationary_horizon` (`eq:stationary`), strict unimodality
  `relaxedCost_strictAntiOn_of_le` / `relaxedCost_strictMonoOn_of_ge` /
  `relaxedCost_min_at_stationary`, the integer minimizer characterization
  `integer_horizon_minimizer_of_pos`, the zero-overhead boundary case
  `relaxedCost_strictMono_of_zero` and `integer_horizon_minimizer_of_zero`, and the small-overhead
  upper bound `stationary_horizon_lt_sqrt`.
-/

public section

namespace Papers.arxiv_2610_28286

/-! ### Sufficient Epoch Count and Completion Cost (`dev:eq:time`) -/

section SufficientEpochs

/-- Number of epochs `K_ε(H) := ⌈κ log(Δ₀ / ε) / (μ q)⌉` sufficient to reach expected gap
at most `ε` under exact corrections (`dev:eq:time`). -/
noncomputable def suffEpochs (μ q Δ₀ ε : ℝ) (κ : ℕ) : ℕ :=
  Nat.ceil ((κ : ℝ) * Real.log (Δ₀ / ε) / (μ * q))

/-- Definitional expansion of `suffEpochs`. -/
theorem suffEpochs_def (μ q Δ₀ ε : ℝ) (κ : ℕ) :
    suffEpochs μ q Δ₀ ε κ = Nat.ceil ((κ : ℝ) * Real.log (Δ₀ / ε) / (μ * q)) := by
  rfl

/-- Effective exponential rate `λ = -log(1 - ρ)` is strictly positive when `0 < ρ < 1`. -/
theorem neg_log_one_sub_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) : 0 < -Real.log (1 - ρ) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h2 : 1 - ρ < 1 := sub_lt_self 1 hρ₀
  exact neg_pos.mpr (Real.log_neg h1 h2)

/-- Discrete local contraction progress `1 - (1 - ρ)^H` equals `1 - exp (-λ H)` where
`λ = -log(1 - ρ)` (`sec:main-cost`, `sec:horizon`). -/
theorem one_sub_pow_eq_one_sub_exp {ρ : ℝ} (hρ₁ : ρ < 1) (H : ℕ) :
    1 - (1 - ρ) ^ H = 1 - Real.exp (-(-Real.log (1 - ρ)) * (H : ℝ)) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have harg : -(-Real.log (1 - ρ)) * (H : ℝ) = (H : ℝ) * Real.log (1 - ρ) := by ring
  rw [harg, Real.exp_nat_mul, Real.exp_log h1]

/-- For `0 < ε < Δ₀` and positive parameters, at least one epoch is required. -/
theorem suffEpochs_pos {μ q Δ₀ ε : ℝ} {κ : ℕ} (hμ : 0 < μ) (hq : 0 < q) (hκ : 0 < κ)
    (hε : 0 < ε) (hεΔ : ε < Δ₀) : 0 < suffEpochs μ q Δ₀ ε κ := by
  rw [suffEpochs_def, Nat.ceil_pos]
  have hratio : 1 < Δ₀ / ε := (one_lt_div hε).mpr hεΔ
  have hlog : 0 < Real.log (Δ₀ / ε) := Real.log_pos hratio
  have hκr : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  positivity

/-- The real ceiling bound `(κ * log(Δ₀ / ε)) / (μ * q) ≤ suffEpochs μ q Δ₀ ε κ`. -/
theorem le_suffEpochs (μ q Δ₀ ε : ℝ) (κ : ℕ) :
    (κ : ℝ) * Real.log (Δ₀ / ε) / (μ * q) ≤ (suffEpochs μ q Δ₀ ε κ : ℝ) := by
  rw [suffEpochs_def]
  exact Nat.le_ceil _

/-- Upper ceiling bound `suffEpochs μ q Δ₀ ε κ < (κ * log(Δ₀ / ε)) / (μ * q) + 1`. -/
theorem suffEpochs_lt_add_one {μ q Δ₀ ε : ℝ} {κ : ℕ} (hμ : 0 < μ) (hq : 0 < q)
    (hε : 0 < ε) (hεΔ : ε < Δ₀) :
    (suffEpochs μ q Δ₀ ε κ : ℝ) < (κ : ℝ) * Real.log (Δ₀ / ε) / (μ * q) + 1 := by
  rw [suffEpochs_def]
  have hlog : 0 ≤ Real.log (Δ₀ / ε) := (Real.log_pos ((one_lt_div hε).mpr hεΔ)).le
  exact Nat.ceil_lt_add_one (by positivity)

/-- Exponential decay bound `exp (-α * K_ε) * Δ₀ ≤ ε` (`dev:eq:time`). -/
theorem exp_neg_mul_suffEpochs_le {μ q Δ₀ ε : ℝ} {κ : ℕ} (hμ : 0 < μ) (hq : 0 < q)
    (hκ : 0 < κ) (hε : 0 < ε) (hεΔ : ε < Δ₀) :
    Real.exp (-(μ * q / (κ : ℝ)) * (suffEpochs μ q Δ₀ ε κ : ℝ)) * Δ₀ ≤ ε := by
  have hΔ₀ : 0 < Δ₀ := hε.trans hεΔ
  have hκr : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hα : 0 < μ * q / (κ : ℝ) := by positivity
  have hceil := le_suffEpochs μ q Δ₀ ε κ
  have hmul : Real.log (Δ₀ / ε) ≤ (μ * q / (κ : ℝ)) * (suffEpochs μ q Δ₀ ε κ : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hceil hα.le
    have hid : (μ * q / (κ : ℝ)) * ((κ : ℝ) * Real.log (Δ₀ / ε) / (μ * q)) =
        Real.log (Δ₀ / ε) := by
      field_simp
    rwa [hid] at h
  have hneg : -(μ * q / (κ : ℝ)) * (suffEpochs μ q Δ₀ ε κ : ℝ) ≤ Real.log (ε / Δ₀) := by
    rw [Real.log_div hΔ₀.ne' hε.ne'] at hmul
    rw [Real.log_div hε.ne' hΔ₀.ne']
    linarith
  have hexp : Real.exp (-(μ * q / (κ : ℝ)) * (suffEpochs μ q Δ₀ ε κ : ℝ)) ≤ ε / Δ₀ := by
    calc Real.exp (-(μ * q / (κ : ℝ)) * (suffEpochs μ q Δ₀ ε κ : ℝ))
        ≤ Real.exp (Real.log (ε / Δ₀)) := Real.exp_le_exp.mpr hneg
      _ = ε / Δ₀ := Real.exp_log (div_pos hε hΔ₀)
  calc Real.exp (-(μ * q / (κ : ℝ)) * (suffEpochs μ q Δ₀ ε κ : ℝ)) * Δ₀
      ≤ (ε / Δ₀) * Δ₀ := mul_le_mul_of_nonneg_right hexp hΔ₀.le
    _ = ε := div_mul_cancel₀ ε hΔ₀.ne'

/-- Using `1 - α ≤ exp (-α)` for `α ≤ 1`, geometric decay is bounded by exponential decay
(`dev:eq:time`). -/
theorem one_sub_pow_mul_le_exp_neg_mul {α Δ₀ : ℝ} (hα : α ≤ 1) (hΔ₀ : 0 ≤ Δ₀) (K : ℕ) :
    (1 - α) ^ K * Δ₀ ≤ Real.exp (-α * (K : ℝ)) * Δ₀ := by
  have hnonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have h1 : 1 - α ≤ Real.exp (-α) := by
    have h := Real.add_one_le_exp (-α)
    linarith
  have hpow : (1 - α) ^ K ≤ Real.exp (-α) ^ K := pow_le_pow_left₀ hnonneg h1 K
  have hexp : Real.exp (-α) ^ K = Real.exp (-α * (K : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hexp]
  exact mul_le_mul_of_nonneg_right hpow hΔ₀

/-- Geometric expected-gap guarantee `(1 - α)^{K_ε} * Δ₀ ≤ ε` with `α = μ q / κ`
(`dev:eq:time`). -/
theorem expected_gap_suffEpochs_le {μ q Δ₀ ε : ℝ} {κ : ℕ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hκ : 0 < κ) (hε : 0 < ε) (hεΔ : ε < Δ₀) :
    (1 - μ * q / (κ : ℝ)) ^ suffEpochs μ q Δ₀ ε κ * Δ₀ ≤ ε := by
  have hΔ₀ : 0 ≤ Δ₀ := (hε.trans hεΔ).le
  have hκge : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hμq : μ * q ≤ 1 := by nlinarith
  have hα : μ * q / (κ : ℝ) ≤ 1 := by
    calc μ * q / (κ : ℝ) ≤ 1 / 1 := div_le_div₀ zero_le_one hμq zero_lt_one hκge
      _ = 1 := one_div_one
  exact (one_sub_pow_mul_le_exp_neg_mul hα hΔ₀ _).trans
    (exp_neg_mul_suffEpochs_le hμ₀ hq₀ hκ hε hεΔ)

/-- Any nonnegative sequence contracting by factor `1 - μ q / κ` per epoch reaches value at most
`ε` within `suffEpochs μ q Δ₀ ε κ` epochs. -/
theorem expected_gap_seq_suffEpochs_le {gap : ℕ → ℝ} {μ q Δ₀ ε : ℝ} {κ : ℕ}
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hκ : 0 < κ) (hε : 0 < ε)
    (hεΔ : ε < Δ₀) (h0 : gap 0 ≤ Δ₀)
    (hstep : ∀ k, gap (k + 1) ≤ (1 - μ * q / (κ : ℝ)) * gap k) :
    gap (suffEpochs μ q Δ₀ ε κ) ≤ ε := by
  have hκge : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hμq : μ * q ≤ 1 := by nlinarith
  have hnonneg : 0 ≤ 1 - μ * q / (κ : ℝ) := by
    rw [sub_nonneg]
    calc μ * q / (κ : ℝ) ≤ 1 / 1 := div_le_div₀ zero_le_one hμq zero_lt_one hκge
      _ = 1 := one_div_one
  have hiter : ∀ k, gap k ≤ (1 - μ * q / (κ : ℝ)) ^ k * Δ₀ := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      calc gap (k + 1) ≤ (1 - μ * q / (κ : ℝ)) * gap k := hstep k
        _ ≤ (1 - μ * q / (κ : ℝ)) * ((1 - μ * q / (κ : ℝ)) ^ k * Δ₀) :=
          mul_le_mul_of_nonneg_left ih hnonneg
        _ = (1 - μ * q / (κ : ℝ)) ^ (k + 1) * Δ₀ := by rw [pow_succ']; ring
  exact (hiter (suffEpochs μ q Δ₀ ε κ)).trans
    (expected_gap_suffEpochs_le hμ₀ hμ₁ hq₀ hq₁ hκ hε hεΔ)

/-- If each of `K ≤ suffEpochs μ q Δ₀ ε κ` epochs incurs cost at most `c * H + C`, the total
modeled completion cost is at most `(c * H + C) * suffEpochs μ q Δ₀ ε κ` (`dev:eq:time`). -/
theorem suffEpochs_cost_bound {μ q Δ₀ ε c C H : ℝ} {κ K : ℕ} {epochCost : ℕ → ℝ}
    (hcC : 0 ≤ c * H + C) (hcost : ∀ k < K, epochCost k ≤ c * H + C)
    (hK : K ≤ suffEpochs μ q Δ₀ ε κ) :
    ∑ k ∈ Finset.range K, epochCost k ≤ (c * H + C) * (suffEpochs μ q Δ₀ ε κ : ℝ) := by
  have hsum : ∑ k ∈ Finset.range K, epochCost k ≤ ∑ _k ∈ Finset.range K, (c * H + C) :=
    Finset.sum_le_sum fun k hk ↦ hcost k (Finset.mem_range.mp hk)
  have hcard : ∑ _k ∈ Finset.range K, (c * H + C) = (K : ℝ) * (c * H + C) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hKne : (K : ℝ) ≤ (suffEpochs μ q Δ₀ ε κ : ℝ) := Nat.cast_le.mpr hK
  calc ∑ k ∈ Finset.range K, epochCost k
      ≤ (K : ℝ) * (c * H + C) := hsum.trans_eq hcard
    _ ≤ (suffEpochs μ q Δ₀ ε κ : ℝ) * (c * H + C) := mul_le_mul_of_nonneg_right hKne hcC
    _ = (c * H + C) * (suffEpochs μ q Δ₀ ε κ : ℝ) := mul_comm _ _

/-- Upper bound on the ceiled completion cost obtained by replacing `⌈x⌉` with `x + 1`. -/
theorem suffEpochs_cost_lt_relaxed_add_one {μ q Δ₀ ε c C H : ℝ} {κ : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 < H) (hμ : 0 < μ) (hq : 0 < q) (hε : 0 < ε)
    (hεΔ : ε < Δ₀) :
    (c * H + C) * (suffEpochs μ q Δ₀ ε κ : ℝ) <
      (c * H + C) * ((κ : ℝ) * Real.log (Δ₀ / ε) / (μ * q) + 1) := by
  have hcC : 0 < c * H + C := by positivity
  exact mul_lt_mul_of_pos_left (suffEpochs_lt_add_one hμ hq hε hεΔ) hcC

end SufficientEpochs

/-! ### Relaxed Cost `J(H)` and Proposition 7 (`eq:ratio`, `eq:stationary`, `prop:horizon`) -/

section RelaxedCost

/-- Strict quadratic Taylor lower bound `1 + t + t^2 / 2 < exp t` for `t > 0`. -/
private lemma one_add_add_sq_div_two_lt_exp {t : ℝ} (ht : 0 < t) :
    1 + t + t ^ 2 / 2 < Real.exp t := by
  have hsum := Real.sum_le_exp_of_nonneg ht.le 4
  have hexpand : ∑ i ∈ Finset.range 4, t ^ i / (Nat.factorial i : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  rw [hexpand] at hsum
  have hcubes : 0 < t ^ 3 / 6 := by positivity
  linarith

/-- Relaxed completion-cost objective `J(H) := (c H + C) / (1 - exp (-λ H))` (`eq:ratio`). -/
noncomputable def relaxedCost (c C lam H : ℝ) : ℝ :=
  (c * H + C) / (1 - Real.exp (-lam * H))

/-- Definitional expansion of `relaxedCost`. -/
theorem relaxedCost_def (c C lam H : ℝ) :
    relaxedCost c C lam H = (c * H + C) / (1 - Real.exp (-lam * H)) := by
  rfl

/-- Derivative sign factor `ψ(H) := exp (λ H) - 1 - λ H - λ C / c` (`prop:horizon`). -/
noncomputable def horizonDerivFactor (c C lam H : ℝ) : ℝ :=
  Real.exp (lam * H) - 1 - lam * H - lam * C / c

/-- Definitional expansion of `horizonDerivFactor`. -/
theorem horizonDerivFactor_def (c C lam H : ℝ) :
    horizonDerivFactor c C lam H = Real.exp (lam * H) - 1 - lam * H - lam * C / c := by
  rfl

/-- Denominator `1 - exp (-λ H)` is strictly positive when `λ > 0` and `H > 0`. -/
theorem one_sub_exp_neg_mul_pos {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) :
    0 < 1 - Real.exp (-lam * H) := by
  have hneg : -lam * H < 0 := by nlinarith
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)

/-- Denominator `1 - exp (-λ H)` is nonzero when `λ > 0` and `H > 0`. -/
theorem one_sub_exp_neg_mul_ne_zero {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) :
    1 - Real.exp (-lam * H) ≠ 0 :=
  (one_sub_exp_neg_mul_pos hlam hH).ne'

/-- Relaxed cost `J(H)` is strictly positive for `c > 0`, `C ≥ 0`, `λ > 0`, `H > 0`. -/
theorem relaxedCost_pos {c C lam H : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hlam : 0 < lam)
    (hH : 0 < H) : 0 < relaxedCost c C lam H := by
  rw [relaxedCost_def]
  have hnum : 0 < c * H + C := by positivity
  exact div_pos hnum (one_sub_exp_neg_mul_pos hlam hH)

/-- Dropping the ceiling in `suffEpochs` yields `κ log(Δ₀ / ε) / μ * J(H)` as a lower bound on
`(c H + C) * K_ε(H)` when `q = 1 - exp (-λ H)` (`sec:main-cost`, `sec:horizon`). -/
theorem relaxedCost_mul_le_suffEpochs_cost {μ Δ₀ ε c C lam H : ℝ} {κ : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (hlam : 0 < lam) (hH : 0 < H) (hμ : 0 < μ) :
    (κ : ℝ) * Real.log (Δ₀ / ε) / μ * relaxedCost c C lam H ≤
      (c * H + C) * (suffEpochs μ (1 - Real.exp (-lam * H)) Δ₀ ε κ : ℝ) := by
  have hq : 0 < 1 - Real.exp (-lam * H) := one_sub_exp_neg_mul_pos hlam hH
  have hcC : 0 ≤ c * H + C := by positivity
  have hceil := le_suffEpochs μ (1 - Real.exp (-lam * H)) Δ₀ ε κ
  have hmul := mul_le_mul_of_nonneg_left hceil hcC
  have hlhs : (κ : ℝ) * Real.log (Δ₀ / ε) / μ * relaxedCost c C lam H =
      (c * H + C) * ((κ : ℝ) * Real.log (Δ₀ / ε) / (μ * (1 - Real.exp (-lam * H)))) := by
    rw [relaxedCost_def]
    field_simp [hq.ne', hμ.ne']
  rwa [hlhs]

/-- Value of `horizonDerivFactor` at `H = 0`. -/
@[simp]
theorem horizonDerivFactor_zero (c C lam : ℝ) :
    horizonDerivFactor c C lam 0 = -(lam * C / c) := by
  rw [horizonDerivFactor_def]
  simp

/-- `horizonDerivFactor c C lam H = 0` is equivalent to the stationarity equation
`exp (λ H) = 1 + λ H + λ C / c` (`eq:stationary`). -/
theorem horizonDerivFactor_eq_zero_iff {c C lam H : ℝ} :
    horizonDerivFactor c C lam H = 0 ↔
      Real.exp (lam * H) = 1 + lam * H + lam * C / c := by
  rw [horizonDerivFactor_def]
  constructor <;> intro h <;> linarith

/-- `horizonDerivFactor` is continuous on `ℝ`. -/
theorem continuous_horizonDerivFactor (c C lam : ℝ) :
    Continuous (horizonDerivFactor c C lam) := by
  have hfn : horizonDerivFactor c C lam =
      fun H ↦ Real.exp (lam * H) - 1 - lam * H - lam * C / c :=
    funext (horizonDerivFactor_def c C lam)
  rw [hfn]
  fun_prop

/-- Derivative `ψ'(H) = λ (exp (λ H) - 1)` of `horizonDerivFactor` (`prop:horizon`). -/
theorem hasDerivAt_horizonDerivFactor (c C lam H : ℝ) :
    HasDerivAt (horizonDerivFactor c C lam) (lam * (Real.exp (lam * H) - 1)) H := by
  have hfn : horizonDerivFactor c C lam =
      fun x ↦ Real.exp (lam * x) - 1 - lam * x - lam * C / c :=
    funext (horizonDerivFactor_def c C lam)
  rw [hfn]
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) (Real.exp (lam * H) * lam) H := by
    simpa using ((hasDerivAt_id H).const_mul lam).exp
  have hlin : HasDerivAt (fun x : ℝ ↦ lam * x) lam H := by
    simpa using (hasDerivAt_id H).const_mul lam
  have hsub := ((hexp.sub_const 1).sub hlin).sub_const (lam * C / c)
  convert hsub using 1
  ring

/-- `horizonDerivFactor` is strictly increasing on `[0, ∞)` whenever `λ > 0`
(`prop:horizon`). -/
theorem horizonDerivFactor_strictMono {c C lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (horizonDerivFactor c C lam) (Set.Ici 0) := by
  intro H₁ hH₁ H₂ hH₂ hlt
  rw [horizonDerivFactor_def, horizonDerivFactor_def]
  have hpos1 : 0 ≤ lam * H₁ := mul_nonneg hlam.le hH₁
  have hexp1 : 1 ≤ Real.exp (lam * H₁) := Real.one_le_exp hpos1
  have hdiff_pos : lam * (H₂ - H₁) ≠ 0 := (mul_pos hlam (sub_pos.mpr hlt)).ne'
  have hexp_diff : lam * (H₂ - H₁) + 1 < Real.exp (lam * (H₂ - H₁)) :=
    Real.add_one_lt_exp hdiff_pos
  have hexp_mul : Real.exp (lam * H₂) = Real.exp (lam * H₁) * Real.exp (lam * (H₂ - H₁)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hstep : Real.exp (lam * H₂) - Real.exp (lam * H₁) =
      Real.exp (lam * H₁) * (Real.exp (lam * (H₂ - H₁)) - 1) := by
    rw [hexp_mul]
    ring
  have hgt : lam * (H₂ - H₁) < Real.exp (lam * H₁) * (Real.exp (lam * (H₂ - H₁)) - 1) := by
    have h1 : lam * (H₂ - H₁) < Real.exp (lam * (H₂ - H₁)) - 1 := by linarith
    have h2 : 0 ≤ Real.exp (lam * (H₂ - H₁)) - 1 := by
      have : 0 < lam * (H₂ - H₁) := mul_pos hlam (sub_pos.mpr hlt)
      linarith
    calc lam * (H₂ - H₁)
        < 1 * (Real.exp (lam * (H₂ - H₁)) - 1) := by linarith
      _ ≤ Real.exp (lam * H₁) * (Real.exp (lam * (H₂ - H₁)) - 1) :=
        mul_le_mul_of_nonneg_right hexp1 h2
  linarith

/-- Numerator identity tying `eq:derivative` to `horizonDerivFactor` (`prop:horizon`). -/
theorem relaxedCost_deriv_num_eq {c C lam H : ℝ} (hc : c ≠ 0) :
    c * (1 - Real.exp (-lam * H)) - lam * (c * H + C) * Real.exp (-lam * H) =
      c * Real.exp (-lam * H) * horizonDerivFactor c C lam H := by
  rw [horizonDerivFactor_def]
  have hprod : Real.exp (-lam * H) * Real.exp (lam * H) = 1 := by
    rw [← Real.exp_add]
    simp
  calc c * (1 - Real.exp (-lam * H)) - lam * (c * H + C) * Real.exp (-lam * H)
      = c * (1 - Real.exp (-lam * H) - lam * H * Real.exp (-lam * H) -
          (lam * C / c) * Real.exp (-lam * H)) := by
        field_simp [hc]
        ring
    _ = c * (Real.exp (-lam * H) * Real.exp (lam * H) - Real.exp (-lam * H) -
          lam * H * Real.exp (-lam * H) - (lam * C / c) * Real.exp (-lam * H)) := by
        rw [hprod]
    _ = c * Real.exp (-lam * H) * (Real.exp (lam * H) - 1 - lam * H - lam * C / c) := by
        ring

/-- Derivative of the relaxed cost objective `J(H)` for `λ > 0`, `H > 0` (`eq:derivative`). -/
theorem hasDerivAt_relaxedCost {c C lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) :
    HasDerivAt (relaxedCost c C lam)
      ((c * (1 - Real.exp (-lam * H)) - lam * (c * H + C) * Real.exp (-lam * H)) /
        (1 - Real.exp (-lam * H)) ^ 2) H := by
  have hfn : relaxedCost c C lam = fun x ↦ (c * x + C) / (1 - Real.exp (-lam * x)) :=
    funext (relaxedCost_def c C lam)
  rw [hfn]
  have hnum : HasDerivAt (fun x : ℝ ↦ c * x + C) c H := by
    simpa using ((hasDerivAt_id H).const_mul c).add_const C
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x))
      (Real.exp (-lam * H) * (-lam)) H := by
    simpa using ((hasDerivAt_id H).const_mul (-lam)).exp
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-lam * x))
      (lam * Real.exp (-lam * H)) H := by
    have h := (hasDerivAt_const H (1 : ℝ)).sub hexp
    convert h using 1
    ring
  have hne : 1 - Real.exp (-lam * H) ≠ 0 := one_sub_exp_neg_mul_ne_zero hlam hH
  convert hnum.div hden hne using 1
  ring

/-- Derivative of `relaxedCost` factored via `horizonDerivFactor` (`prop:horizon`). -/
theorem hasDerivAt_relaxedCost_factor {c C lam H : ℝ} (hc : c ≠ 0) (hlam : 0 < lam)
    (hH : 0 < H) :
    HasDerivAt (relaxedCost c C lam)
      (c * Real.exp (-lam * H) * horizonDerivFactor c C lam H /
        (1 - Real.exp (-lam * H)) ^ 2) H := by
  rw [← relaxedCost_deriv_num_eq hc]
  exact hasDerivAt_relaxedCost hlam hH

/-- `relaxedCost c C lam` is continuous on `(0, ∞)` when `λ > 0`. -/
theorem continuousOn_relaxedCost {c C lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (relaxedCost c C lam) (Set.Ioi 0) := by
  have hfn : relaxedCost c C lam = fun x ↦ (c * x + C) / (1 - Real.exp (-lam * x)) :=
    funext (relaxedCost_def c C lam)
  rw [hfn]
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro H hH
    exact one_sub_exp_neg_mul_ne_zero hlam hH

/-- Proposition 7 (`prop:horizon`, existence and uniqueness): for `c > 0`, `C > 0`, `λ > 0`,
there exists a unique `H_* > 0` satisfying `exp (λ H_*) = 1 + λ H_* + λ C / c`
(`eq:stationary`). -/
theorem existsUnique_stationary_horizon {c C lam : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlam : 0 < lam) :
    ∃! H_star : ℝ, 0 < H_star ∧ Real.exp (lam * H_star) = 1 + lam * H_star + lam * C / c := by
  set a : ℝ := lam * C / c
  have ha : 0 < a := by positivity
  set B : ℝ := (1 + a) / lam
  have hBpos : 0 < B := by positivity
  have h0neg : horizonDerivFactor c C lam 0 < 0 := by
    rw [horizonDerivFactor_zero]
    linarith
  have hBpos_val : 0 < horizonDerivFactor c C lam B := by
    rw [horizonDerivFactor_def]
    have hlamB : lam * B = 1 + a := by
      change lam * ((1 + a) / lam) = 1 + a
      field_simp
    have hquad := one_add_add_sq_div_two_lt_exp (show 0 < lam * B by positivity)
    have hsq : a < (1 + a) ^ 2 / 2 := by nlinarith [sq_nonneg a]
    rw [hlamB] at hquad ⊢
    linarith
  have hcont : ContinuousOn (horizonDerivFactor c C lam) (Set.Icc 0 B) :=
    (continuous_horizonDerivFactor c C lam).continuousOn
  have hivt := intermediate_value_Icc hBpos.le hcont
  have hmem : (0 : ℝ) ∈ Set.Icc (horizonDerivFactor c C lam 0) (horizonDerivFactor c C lam B) :=
    ⟨h0neg.le, hBpos_val.le⟩
  rcases hivt hmem with ⟨H_star, hH_mem, hH_eq⟩
  have hH_pos : 0 < H_star := by
    by_contra hle
    have hzero : H_star = 0 := le_antisymm (not_lt.mp hle) hH_mem.1
    rw [hzero] at hH_eq
    linarith
  refine ⟨H_star, ⟨hH_pos, horizonDerivFactor_eq_zero_iff.mp hH_eq⟩, ?_⟩
  intro H' ⟨hH'_pos, hH'_stat⟩
  have hH'_zero : horizonDerivFactor c C lam H' = 0 :=
    horizonDerivFactor_eq_zero_iff.mpr hH'_stat
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_val := horizonDerivFactor_strictMono (c := c) (C := C) hlam hH'_pos.le hH_pos.le hlt
    linarith
  · have hgt_val := horizonDerivFactor_strictMono (c := c) (C := C) hlam hH_pos.le hH'_pos.le hgt
    linarith

/-- Any positive solution `H_* > 0` of the stationarity equation (`eq:stationary`) requires
strictly positive synchronization overhead `C > 0`. -/
theorem stationary_horizon_overhead_pos {c C lam H_star : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hHstar : 0 < H_star)
    (hstat : Real.exp (lam * H_star) = 1 + lam * H_star + lam * C / c) : 0 < C := by
  have hlt : 1 + lam * H_star < Real.exp (lam * H_star) := by
    have := Real.add_one_lt_exp (mul_pos hlam hHstar).ne'
    linarith
  rw [hstat] at hlt
  have hdiv : 0 < lam * C / c := by linarith
  have hmul : 0 < lam * C := (div_pos_iff_of_pos_right hc).mp hdiv
  exact (mul_pos_iff_of_pos_left hlam).mp hmul

/-- On `(0, H_*]`, the relaxed cost `J` is strictly decreasing (`prop:horizon`). -/
theorem relaxedCost_strictAntiOn_of_le {c C lam H_star : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hHstar : 0 < H_star)
    (hstat : Real.exp (lam * H_star) = 1 + lam * H_star + lam * C / c) :
    StrictAntiOn (relaxedCost c C lam) (Set.Ioc 0 H_star) := by
  have hzero : horizonDerivFactor c C lam H_star = 0 :=
    horizonDerivFactor_eq_zero_iff.mpr hstat
  have hcont : ContinuousOn (relaxedCost c C lam) (Set.Ioc 0 H_star) :=
    (continuousOn_relaxedCost hlam).mono Set.Ioc_subset_Ioi_self
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 H_star) hcont ?_
  intro H hH
  rw [interior_Ioc] at hH
  have hderiv := (hasDerivAt_relaxedCost_factor (C := C) hc.ne' hlam hH.1).deriv
  have hfac : horizonDerivFactor c C lam H < 0 := by
    rw [← hzero]
    exact horizonDerivFactor_strictMono hlam hH.1.le hHstar.le hH.2
  have hexp : 0 < Real.exp (-lam * H) := Real.exp_pos _
  have hden : 0 < (1 - Real.exp (-lam * H)) ^ 2 :=
    sq_pos_of_pos (one_sub_exp_neg_mul_pos hlam hH.1)
  rw [hderiv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc hexp) hfac) hden

/-- On `[H_*, ∞)`, the relaxed cost `J` is strictly increasing (`prop:horizon`). -/
theorem relaxedCost_strictMonoOn_of_ge {c C lam H_star : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hHstar : 0 < H_star)
    (hstat : Real.exp (lam * H_star) = 1 + lam * H_star + lam * C / c) :
    StrictMonoOn (relaxedCost c C lam) (Set.Ici H_star) := by
  have hzero : horizonDerivFactor c C lam H_star = 0 :=
    horizonDerivFactor_eq_zero_iff.mpr hstat
  have hcont : ContinuousOn (relaxedCost c C lam) (Set.Ici H_star) :=
    (continuousOn_relaxedCost hlam).mono (fun _ hx ↦ hHstar.trans_le hx)
  refine strictMonoOn_of_deriv_pos (convex_Ici H_star) hcont ?_
  intro H hH
  rw [interior_Ici] at hH
  have hHpos : 0 < H := hHstar.trans hH
  have hderiv := (hasDerivAt_relaxedCost_factor (C := C) hc.ne' hlam hHpos).deriv
  have hfac : 0 < horizonDerivFactor c C lam H := by
    rw [← hzero]
    exact horizonDerivFactor_strictMono hlam hHstar.le hHpos.le hH
  have hexp : 0 < Real.exp (-lam * H) := Real.exp_pos _
  have hden : 0 < (1 - Real.exp (-lam * H)) ^ 2 :=
    sq_pos_of_pos (one_sub_exp_neg_mul_pos hlam hHpos)
  rw [hderiv]
  exact div_pos (mul_pos (mul_pos hc hexp) hfac) hden

/-- Unique global minimizer property: `J(H_*) < J(H)` for every `H > 0`, `H ≠ H_*`
(`prop:horizon`). -/
theorem relaxedCost_min_at_stationary {c C lam H_star H : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hHstar : 0 < H_star)
    (hstat : Real.exp (lam * H_star) = 1 + lam * H_star + lam * C / c)
    (hH : 0 < H) (hne : H ≠ H_star) :
    relaxedCost c C lam H_star < relaxedCost c C lam H := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti := relaxedCost_strictAntiOn_of_le hc hlam hHstar hstat
    exact hanti ⟨hH, hlt.le⟩ ⟨hHstar, le_rfl⟩ hlt
  · have hmono := relaxedCost_strictMonoOn_of_ge hc hlam hHstar hstat
    exact hmono le_rfl hgt.le hgt

/-- Proposition 7 (`prop:horizon`, integer minimization for `C > 0`): over all integers `n ≥ 1`,
the minimum of `J(n)` is attained at one of the two neighboring integers around `H_*` clamped
to `1`. -/
theorem integer_horizon_minimizer_of_pos {c C lam H_star : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hHstar : 0 < H_star)
    (hstat : Real.exp (lam * H_star) = 1 + lam * H_star + lam * C / c)
    {n : ℕ} (hn : 1 ≤ n) :
    min (relaxedCost c C lam ((max 1 ⌊H_star⌋₊ : ℕ) : ℝ))
        (relaxedCost c C lam ((max 1 ⌈H_star⌉₊ : ℕ) : ℝ)) ≤
      relaxedCost c C lam (n : ℝ) := by
  by_cases hle : n ≤ ⌊H_star⌋₊
  · have hanti := (relaxedCost_strictAntiOn_of_le hc hlam hHstar hstat).antitoneOn
    have hmax : max 1 ⌊H_star⌋₊ = ⌊H_star⌋₊ := Nat.max_eq_right (hn.trans hle)
    rw [hmax]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfl_pos : (0 : ℝ) < (⌊H_star⌋₊ : ℝ) := Nat.cast_pos.mpr (hn.trans hle)
    have hfl_le : (⌊H_star⌋₊ : ℝ) ≤ H_star := Nat.floor_le hHstar.le
    have hn_le_fl : (n : ℝ) ≤ (⌊H_star⌋₊ : ℝ) := Nat.cast_le.mpr hle
    have hstep := hanti ⟨hn_pos, hn_le_fl.trans hfl_le⟩ ⟨hfl_pos, hfl_le⟩ hn_le_fl
    exact min_le_of_left_le hstep
  · have hgt : ⌊H_star⌋₊ < n := Nat.lt_of_not_le hle
    have hmono := (relaxedCost_strictMonoOn_of_ge hc hlam hHstar hstat).monotoneOn
    have hlt_fl : H_star < (⌊H_star⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one H_star
    have hfl_le_n : (⌊H_star⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
    have hH_lt_n : H_star < (n : ℝ) := hlt_fl.trans_le hfl_le_n
    have hceil_le_n : ⌈H_star⌉₊ ≤ n := Nat.ceil_le.mpr hH_lt_n.le
    have hmax_le_n : max 1 ⌈H_star⌉₊ ≤ n := max_le hn hceil_le_n
    have hH_le_ceil : H_star ≤ (⌈H_star⌉₊ : ℝ) := Nat.le_ceil H_star
    have hceil_le_max : (⌈H_star⌉₊ : ℝ) ≤ ((max 1 ⌈H_star⌉₊ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 ⌈H_star⌉₊)
    have hmax_le_nr : ((max 1 ⌈H_star⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmax_le_n
    have hstep := hmono (hH_le_ceil.trans hceil_le_max) hH_lt_n.le hmax_le_nr
    exact min_le_of_right_le hstep

/-- Corollary of `integer_horizon_minimizer_of_pos`: one of `max 1 ⌊H_*⌋₊` or `max 1 ⌈H_*⌉₊`
uniformly minimizes `J(n)` over all integers `n ≥ 1`. -/
theorem exists_integer_horizon_minimizer_of_pos {c C lam H_star : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (hHstar : 0 < H_star)
    (hstat : Real.exp (lam * H_star) = 1 + lam * H_star + lam * C / c) :
    ∃ m : ℕ, (m = max 1 ⌊H_star⌋₊ ∨ m = max 1 ⌈H_star⌉₊) ∧ 1 ≤ m ∧
      ∀ n : ℕ, 1 ≤ n → relaxedCost c C lam (m : ℝ) ≤ relaxedCost c C lam (n : ℝ) := by
  set m₁ := max 1 ⌊H_star⌋₊
  set m₂ := max 1 ⌈H_star⌉₊
  rcases le_total (relaxedCost c C lam (m₁ : ℝ)) (relaxedCost c C lam (m₂ : ℝ)) with h | h
  · refine ⟨m₁, Or.inl rfl, le_max_left 1 _, fun n hn ↦ ?_⟩
    have hmin := integer_horizon_minimizer_of_pos hc hlam hHstar hstat hn
    rwa [min_eq_left h] at hmin
  · refine ⟨m₂, Or.inr rfl, le_max_left 1 _, fun n hn ↦ ?_⟩
    have hmin := integer_horizon_minimizer_of_pos hc hlam hHstar hstat hn
    rwa [min_eq_right h] at hmin

/-- When `C = 0`, `J(H)` is strictly increasing on `(0, ∞)` (`prop:horizon`). -/
theorem relaxedCost_strictMono_of_zero {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    StrictMonoOn (relaxedCost c 0 lam) (Set.Ioi 0) := by
  have hcont : ContinuousOn (relaxedCost c 0 lam) (Set.Ioi 0) :=
    continuousOn_relaxedCost hlam
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
  intro H hH
  rw [interior_Ioi] at hH
  have hderiv := (hasDerivAt_relaxedCost_factor (C := 0) hc.ne' hlam hH).deriv
  have hfac : 0 < horizonDerivFactor c 0 lam H := by
    rw [horizonDerivFactor_def]
    have hne : lam * H ≠ 0 := (mul_pos hlam hH).ne'
    have hlt := Real.add_one_lt_exp hne
    linarith [show lam * (0 : ℝ) / c = 0 by ring]
  have hexp : 0 < Real.exp (-lam * H) := Real.exp_pos _
  have hden : 0 < (1 - Real.exp (-lam * H)) ^ 2 :=
    sq_pos_of_pos (one_sub_exp_neg_mul_pos hlam hH)
  rw [hderiv]
  exact div_pos (mul_pos (mul_pos hc hexp) hfac) hden

/-- Proposition 7 (`prop:horizon`, `C = 0` case): when `C = 0`, `H = 1` uniquely minimizes `J`
over integers `n ≥ 1`. -/
theorem integer_horizon_minimizer_of_zero {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {n : ℕ} (hn : 2 ≤ n) :
    relaxedCost c 0 lam 1 < relaxedCost c 0 lam (n : ℝ) := by
  have hmono := relaxedCost_strictMono_of_zero hc hlam
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hn_pos : (n : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  have hlt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact hmono h1 hn_pos hlt

/-- Asymptotic upper bound `H_* < sqrt (2 C / (c λ))` (`sec:main-cost`). -/
theorem stationary_horizon_lt_sqrt {c C lam H_star : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hHstar : 0 < H_star)
    (hstat : Real.exp (lam * H_star) = 1 + lam * H_star + lam * C / c) :
    H_star < Real.sqrt (2 * C / (c * lam)) := by
  have hquad := one_add_add_sq_div_two_lt_exp (mul_pos hlam hHstar)
  rw [hstat] at hquad
  have hsq_lam : (lam * H_star) ^ 2 / 2 < lam * C / c := by linarith
  have hsq : H_star ^ 2 < 2 * C / (c * lam) := by
    have hpow : (lam * H_star) ^ 2 = lam ^ 2 * H_star ^ 2 := by ring
    have hdiv : 2 * (lam * C / c) = 2 * lam * C / c := by ring
    have h1 : lam ^ 2 * H_star ^ 2 < 2 * lam * C / c := by linarith
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    calc H_star ^ 2 = (lam ^ 2 * H_star ^ 2) / lam ^ 2 := by field_simp [hlam.ne']
      _ < (2 * lam * C / c) / lam ^ 2 := div_lt_div_of_pos_right h1 hlam2
      _ = 2 * C / (c * lam) := by field_simp [hc.ne', hlam.ne']
  exact Real.lt_sqrt_of_sq_lt hsq

end RelaxedCost

end Papers.arxiv_2610_28286

end
