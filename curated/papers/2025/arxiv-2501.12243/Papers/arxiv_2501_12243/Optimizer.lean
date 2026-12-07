module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, Ziming Liu, Jeff Gore, "FOCUS:
   First Order Concentrated Updating Scheme", arXiv:2501.12243 (v1),
   https://arxiv.org/abs/2501.12243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SignMomentum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# FOCUS: First Order Concentrated Updating Scheme

Formalization under standard Lean axioms of the FOCUS (First Order Concentrated Updating Scheme)
first-order optimization algorithm of Yizhou Liu, Ziming Liu, and Jeff Gore
(`arXiv:2501.12243v1`, `FOCUS.tex`), together with its exact
reduction to Signum (`Optimization.signumStep`, `Optimization.signumRollout`).

## Main declarations

- **Hyperparameters & state**: `Papers.arxiv_2501_12243.FocusParams`,
  `Papers.arxiv_2501_12243.FocusParams.IsAdmissible`,
  `Papers.arxiv_2501_12243.FocusParams.const`,
  `Papers.arxiv_2501_12243.focusDefaultParams`,
  `Papers.arxiv_2501_12243.focusOcoDefaultParams`,
  `Papers.arxiv_2501_12243.focusOcoDefaultParams_isAdmissible`,
  `Papers.arxiv_2501_12243.FocusState`, `Papers.arxiv_2501_12243.FocusState.init`.
- **Schedules, step & rollouts**: `Papers.arxiv_2501_12243.focusOcoStepSize`,
  `Papers.arxiv_2501_12243.focusBeta1At`, `Papers.arxiv_2501_12243.focusGammaAt`,
  `Papers.arxiv_2501_12243.focusParamAvgHat`, `Papers.arxiv_2501_12243.focusStep`,
  `Papers.arxiv_2501_12243.focusRollout`, `Papers.arxiv_2501_12243.focusOcoRollout`.
- **Parameter averaging & unbiasedness**: `Papers.arxiv_2501_12243.focusParamAvg_eq_sum`,
  `Papers.arxiv_2501_12243.focusParamAvg_const`,
  `Papers.arxiv_2501_12243.focusParamAvgHat_const`,
  `Papers.arxiv_2501_12243.focusParamAvgHat_step_init`,
  `Papers.arxiv_2501_12243.focusStep_init_attraction_zero`,
  `Papers.arxiv_2501_12243.focusStep_init_params_of_omega_zero`.
- **Step-size modulation & Signum reduction**:
  `Papers.arxiv_2501_12243.focusStep_params_sub_of_sign_eq`,
  `Papers.arxiv_2501_12243.abs_focusStep_params_sub_of_sign_eq`,
  `Papers.arxiv_2501_12243.focusStep_params_sub_of_sign_neg`,
  `Papers.arxiv_2501_12243.abs_focusStep_params_sub_of_sign_neg`,
  `Papers.arxiv_2501_12243.abs_focusStep_params_sub_le`,
  `Papers.arxiv_2501_12243.focusStep_eq_signum_of_gamma_zero`,
  `Papers.arxiv_2501_12243.focusStep_eq_signum_of_gamma_beta2_zero`,
  `Papers.arxiv_2501_12243.focusStep_eq_signumStep`,
  `Papers.arxiv_2501_12243.focusRollout_eq_signumRollout`.
- **Non-vacuity & sharpness witnesses (`Fin 2 → ℝ`)**:
  `Papers.arxiv_2501_12243.exists_focusParams_isAdmissible`,
  `Papers.arxiv_2501_12243.not_focusParams_isAdmissible_lr_zero`,
  `Papers.arxiv_2501_12243.focusStep_default_fin2_nontrivial`,
  `Papers.arxiv_2501_12243.focusStep_attraction_reduces_step_witness`.

## Source correspondence

Corresponds to `FOCUS.tex` (`arXiv:2501.12243v1`):
- Section 2.3, Algorithm 1, and Section 3.2:
  `FocusParams`, `FocusState`, `focusParamAvgHat`, `focusStep`, `focusRollout`,
  `focusParamAvg_const`, `focusParamAvgHat_const`, `focusParamAvgHat_step_init`,
  `focusStep_params_sub_of_sign_eq`, `focusStep_params_sub_of_sign_neg`,
  `focusStep_eq_signumStep`, `focusRollout_eq_signumRollout`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_12243

open Optimization

/-! ### Hyperparameters and admissibility -/

/-- Hyperparameters of the FOCUS optimizer: base learning rate `lr` (`η`), base momentum decay
`beta1` (`β₁`), parameter moving-average decay `beta2` (`β₂`), base attraction strength `gamma`
(`γ`), and schedule decay factors `lambdaBeta` (`λ_β`) and `lambdaGamma` (`λ_γ`). -/
@[ext]
structure FocusParams where
  /-- Base step size (learning rate) `η`. -/
  lr : ℝ
  /-- Base exponential decay rate `β₁` for the gradient first moment. -/
  beta1 : ℝ
  /-- Exponential decay rate `β₂` for the parameter moving average. -/
  beta2 : ℝ
  /-- Base attraction force strength `γ`. -/
  gamma : ℝ
  /-- Schedule decay factor `λ_β` for `β_{1,t} = β₁ * λ_β ^ t`. -/
  lambdaBeta : ℝ
  /-- Schedule decay factor `λ_γ` for `γ_t = γ * λ_γ ^ t`. -/
  lambdaGamma : ℝ

/-- Admissibility condition for FOCUS hyperparameters: `η > 0` and `β₁, β₂, λ_β, λ_γ ∈ [0, 1)`. -/
@[expose] def FocusParams.IsAdmissible (cfg : FocusParams) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧
    0 ≤ cfg.lambdaBeta ∧ cfg.lambdaBeta < 1 ∧ 0 ≤ cfg.lambdaGamma ∧ cfg.lambdaGamma < 1

@[grind =]
theorem FocusParams.isAdmissible_iff (cfg : FocusParams) :
    cfg.IsAdmissible ↔
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧
        0 ≤ cfg.lambdaBeta ∧ cfg.lambdaBeta < 1 ∧ 0 ≤ cfg.lambdaGamma ∧ cfg.lambdaGamma < 1 :=
  ⟨fun h ↦ h, fun h ↦ h⟩

section AdmissibleAPI
variable {cfg : FocusParams}
/-- Strict positivity of `lr` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.lr_pos (h : cfg.IsAdmissible) : 0 < cfg.lr := h.1
/-- Nonnegativity of `beta1` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.beta1_nonneg (h : cfg.IsAdmissible) : 0 ≤ cfg.beta1 := h.2.1
/-- Strict upper bound `beta1 < 1` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.beta1_lt_one (h : cfg.IsAdmissible) : cfg.beta1 < 1 := h.2.2.1
/-- Nonnegativity of `beta2` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.beta2_nonneg (h : cfg.IsAdmissible) : 0 ≤ cfg.beta2 := h.2.2.2.1
/-- Strict upper bound `beta2 < 1` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.beta2_lt_one (h : cfg.IsAdmissible) :
    cfg.beta2 < 1 := h.2.2.2.2.1
/-- Nonnegativity of `lambdaBeta` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.lambdaBeta_nonneg (h : cfg.IsAdmissible) :
    0 ≤ cfg.lambdaBeta := h.2.2.2.2.2.1
/-- Strict upper bound `lambdaBeta < 1` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.lambdaBeta_lt_one (h : cfg.IsAdmissible) :
    cfg.lambdaBeta < 1 := h.2.2.2.2.2.2.1
/-- Nonnegativity of `lambdaGamma` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.lambdaGamma_nonneg (h : cfg.IsAdmissible) :
    0 ≤ cfg.lambdaGamma := h.2.2.2.2.2.2.2.1
/-- Strict upper bound `lambdaGamma < 1` for admissible FOCUS parameters. -/
theorem FocusParams.IsAdmissible.lambdaGamma_lt_one (h : cfg.IsAdmissible) :
    cfg.lambdaGamma < 1 := h.2.2.2.2.2.2.2.2
end AdmissibleAPI

/-- FOCUS parameter configuration with fixed base parameters `(lr, beta1, beta2, gamma)` and
constant schedule multipliers `lambdaBeta = 1`, `lambdaGamma = 1`. -/
@[expose] def FocusParams.const (lr beta1 beta2 gamma : ℝ) : FocusParams :=
  { lr := lr, beta1 := beta1, beta2 := beta2, gamma := gamma, lambdaBeta := 1, lambdaGamma := 1 }

/-- Definitional unfolding of `FocusParams.const`. -/
theorem FocusParams.const_def (lr beta1 beta2 gamma : ℝ) :
    FocusParams.const lr beta1 beta2 gamma =
      { lr := lr, beta1 := beta1, beta2 := beta2, gamma := gamma,
        lambdaBeta := 1, lambdaGamma := 1 } := rfl

section ConstAPI
variable (lr beta1 beta2 gamma : ℝ)
@[simp, grind =] theorem FocusParams.const_lr :
    (FocusParams.const lr beta1 beta2 gamma).lr = lr := rfl
@[simp, grind =] theorem FocusParams.const_beta1 :
    (FocusParams.const lr beta1 beta2 gamma).beta1 = beta1 := rfl
@[simp, grind =] theorem FocusParams.const_beta2 :
    (FocusParams.const lr beta1 beta2 gamma).beta2 = beta2 := rfl
@[simp, grind =] theorem FocusParams.const_gamma :
    (FocusParams.const lr beta1 beta2 gamma).gamma = gamma := rfl
@[simp, grind =] theorem FocusParams.const_lambdaBeta :
    (FocusParams.const lr beta1 beta2 gamma).lambdaBeta = 1 := rfl
@[simp, grind =] theorem FocusParams.const_lambdaGamma :
    (FocusParams.const lr beta1 beta2 gamma).lambdaGamma = 1 := rfl
end ConstAPI

/-- Canonical constant-schedule FOCUS hyperparameters:
`η = 6 × 10⁻⁴`, `β₁ = 0.9`, `β₂ = 0.99`, `γ = 0.2`, `λ_β = 1`, `λ_γ = 1`. -/
@[expose] noncomputable def focusDefaultParams : FocusParams :=
  { lr := 6 / 10000, beta1 := 9 / 10, beta2 := 99 / 100, gamma := 2 / 10,
    lambdaBeta := 1, lambdaGamma := 1 }

/-- Definitional unfolding of `focusDefaultParams`. -/
theorem focusDefaultParams_def :
    focusDefaultParams =
      { lr := 6 / 10000, beta1 := 9 / 10, beta2 := 99 / 100, gamma := 2 / 10,
        lambdaBeta := 1, lambdaGamma := 1 } := rfl

@[simp, grind =] theorem focusDefaultParams_lr : focusDefaultParams.lr = 6 / 10000 := rfl
@[simp, grind =] theorem focusDefaultParams_beta1 : focusDefaultParams.beta1 = 9 / 10 := rfl
@[simp, grind =] theorem focusDefaultParams_beta2 : focusDefaultParams.beta2 = 99 / 100 := rfl
@[simp, grind =] theorem focusDefaultParams_gamma : focusDefaultParams.gamma = 2 / 10 := rfl
@[simp, grind =] theorem focusDefaultParams_lambdaBeta : focusDefaultParams.lambdaBeta = 1 := rfl
@[simp, grind =] theorem focusDefaultParams_lambdaGamma :
    focusDefaultParams.lambdaGamma = 1 := rfl

/-- Decaying-schedule admissible FOCUS parameters for online convex optimization:
`η = 6 × 10⁻⁴`, `β₁ = 0.9`, `β₂ = 0.99`, `γ = 0.2`, `λ_β = 0.9`, `λ_γ = 0.9`. -/
@[expose] noncomputable def focusOcoDefaultParams : FocusParams :=
  { lr := 6 / 10000, beta1 := 9 / 10, beta2 := 99 / 100, gamma := 2 / 10,
    lambdaBeta := 9 / 10, lambdaGamma := 9 / 10 }

/-- Definitional unfolding of `focusOcoDefaultParams`. -/
theorem focusOcoDefaultParams_def :
    focusOcoDefaultParams =
      { lr := 6 / 10000, beta1 := 9 / 10, beta2 := 99 / 100, gamma := 2 / 10,
        lambdaBeta := 9 / 10, lambdaGamma := 9 / 10 } := rfl

@[simp, grind =] theorem focusOcoDefaultParams_lr : focusOcoDefaultParams.lr = 6 / 10000 := rfl
@[simp, grind =] theorem focusOcoDefaultParams_beta1 : focusOcoDefaultParams.beta1 = 9 / 10 := rfl
@[simp, grind =] theorem focusOcoDefaultParams_beta2 :
    focusOcoDefaultParams.beta2 = 99 / 100 := rfl
@[simp, grind =] theorem focusOcoDefaultParams_gamma : focusOcoDefaultParams.gamma = 2 / 10 := rfl
@[simp, grind =] theorem focusOcoDefaultParams_lambdaBeta :
    focusOcoDefaultParams.lambdaBeta = 9 / 10 := rfl
@[simp, grind =] theorem focusOcoDefaultParams_lambdaGamma :
    focusOcoDefaultParams.lambdaGamma = 9 / 10 := rfl

/-- The OCO default FOCUS hyperparameters are admissible (`IsAdmissible`). -/
theorem focusOcoDefaultParams_isAdmissible : focusOcoDefaultParams.IsAdmissible := by
  rw [FocusParams.isAdmissible_iff]; norm_num [focusOcoDefaultParams]

/-! ### Optimizer state and initialization -/

/-- State of the FOCUS optimizer over an arbitrary coordinate index type `ι`. -/
@[ext]
structure FocusState (ι : Type*) where
  /-- Number of completed update steps `t ≥ 0`. -/
  step : ℕ
  /-- Current parameter vector `θ_{t+1} : ι → ℝ` (initialized at `θ₁`). -/
  params : ι → ℝ
  /-- Exponential moving average `m_t : ι → ℝ` of past gradients. -/
  firstMoment : ι → ℝ
  /-- Biased exponential moving average `\overline{θ}_t : ι → ℝ` of past parameters. -/
  paramAvg : ι → ℝ

/-- Initial FOCUS state at step `0` with initial parameter vector `θ₁` and zero accumulators
`m₀ = 0` and `\overline{θ}_0 = 0`. -/
@[expose] def FocusState.init {ι : Type*} (θ₁ : ι → ℝ) : FocusState ι := ⟨0, θ₁, 0, 0⟩

/-- Definitional unfolding of `FocusState.init`. -/
theorem FocusState.init_def {ι : Type*} (θ₁ : ι → ℝ) :
    FocusState.init θ₁ = ⟨0, θ₁, 0, 0⟩ := rfl

section InitAPI
variable {ι : Type*} (θ₁ : ι → ℝ)
@[simp, grind =] theorem FocusState.init_step : (FocusState.init θ₁).step = 0 := rfl
@[simp, grind =] theorem FocusState.init_params : (FocusState.init θ₁).params = θ₁ := rfl
@[simp, grind =] theorem FocusState.init_firstMoment : (FocusState.init θ₁).firstMoment = 0 := rfl
@[simp, grind =] theorem FocusState.init_paramAvg : (FocusState.init θ₁).paramAvg = 0 := rfl
end InitAPI

section General

variable {ι : Type*}

/-! ### Schedules and bias-corrected parameter average -/

/-- Online convex optimization step-size schedule `η_t = η / √t`. Meaningful for `1 ≤ t` and
`0 < cfg.lr`; at `t = 0`, Lean's totalized division returns `0`. -/
@[expose] noncomputable def focusOcoStepSize (cfg : FocusParams) (t : ℕ) : ℝ :=
  cfg.lr / Real.sqrt t

/-- Definitional unfolding of `focusOcoStepSize`. -/
theorem focusOcoStepSize_def (cfg : FocusParams) (t : ℕ) :
    focusOcoStepSize cfg t = cfg.lr / Real.sqrt t := rfl
@[simp, grind =] theorem focusOcoStepSize_apply (cfg : FocusParams) (t : ℕ) :
    focusOcoStepSize cfg t = cfg.lr / Real.sqrt t := rfl

/-- Step size at `t = 1` equals `cfg.lr`. -/
theorem focusOcoStepSize_one (cfg : FocusParams) : focusOcoStepSize cfg 1 = cfg.lr := by
  rw [focusOcoStepSize_apply cfg 1]; simp

/-- Nonnegativity of `focusOcoStepSize cfg t` when `0 ≤ cfg.lr`. -/
theorem focusOcoStepSize_nonneg {cfg : FocusParams} (hlr : 0 ≤ cfg.lr) (t : ℕ) :
    0 ≤ focusOcoStepSize cfg t := by
  rw [focusOcoStepSize_def]; positivity

/-- Strict positivity of `focusOcoStepSize cfg t` when `0 < cfg.lr` and `t ≠ 0`. -/
theorem focusOcoStepSize_pos {cfg : FocusParams} (hlr : 0 < cfg.lr) {t : ℕ} (ht : t ≠ 0) :
    0 < focusOcoStepSize cfg t := by
  rw [focusOcoStepSize_def]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  positivity

/-- Time-dependent first-moment decay rate `β_{1,t} = β₁ * λ_β ^ t`. -/
@[expose] def focusBeta1At (cfg : FocusParams) (t : ℕ) : ℝ := cfg.beta1 * cfg.lambdaBeta ^ t

/-- Definitional unfolding of `focusBeta1At`. -/
theorem focusBeta1At_def (cfg : FocusParams) (t : ℕ) :
    focusBeta1At cfg t = cfg.beta1 * cfg.lambdaBeta ^ t := rfl
@[simp, grind =] theorem focusBeta1At_apply (cfg : FocusParams) (t : ℕ) :
    focusBeta1At cfg t = cfg.beta1 * cfg.lambdaBeta ^ t := rfl

/-- Nonnegativity of `focusBeta1At cfg t` when `0 ≤ cfg.beta1` and `0 ≤ cfg.lambdaBeta`. -/
theorem focusBeta1At_nonneg {cfg : FocusParams} (hβ1 : 0 ≤ cfg.beta1) (hlam : 0 ≤ cfg.lambdaBeta)
    (t : ℕ) : 0 ≤ focusBeta1At cfg t :=
  mul_nonneg hβ1 (pow_nonneg hlam t)

/-- Monotonicity bound `focusBeta1At cfg t ≤ cfg.beta1` when `0 ≤ cfg.beta1` and
`cfg.lambdaBeta ∈ [0, 1]`. -/
theorem focusBeta1At_le_beta1 {cfg : FocusParams} (hβ1 : 0 ≤ cfg.beta1) (hlam0 : 0 ≤ cfg.lambdaBeta)
    (hlam1 : cfg.lambdaBeta ≤ 1) (t : ℕ) : focusBeta1At cfg t ≤ cfg.beta1 := by
  rw [focusBeta1At_def]
  calc cfg.beta1 * cfg.lambdaBeta ^ t
      ≤ cfg.beta1 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hlam0 hlam1) hβ1
    _ = cfg.beta1 := mul_one _

/-- Strict upper bound `focusBeta1At cfg t < 1` under admissibility. -/
theorem focusBeta1At_lt_one {cfg : FocusParams} (hcfg : cfg.IsAdmissible) (t : ℕ) :
    focusBeta1At cfg t < 1 :=
  (focusBeta1At_le_beta1 hcfg.beta1_nonneg hcfg.lambdaBeta_nonneg
    hcfg.lambdaBeta_lt_one.le t).trans_lt hcfg.beta1_lt_one

/-- Time-dependent attraction strength `γ_t = γ * λ_γ ^ t`. -/
@[expose] def focusGammaAt (cfg : FocusParams) (t : ℕ) : ℝ := cfg.gamma * cfg.lambdaGamma ^ t

/-- Definitional unfolding of `focusGammaAt`. -/
theorem focusGammaAt_def (cfg : FocusParams) (t : ℕ) :
    focusGammaAt cfg t = cfg.gamma * cfg.lambdaGamma ^ t := rfl
@[simp, grind =] theorem focusGammaAt_apply (cfg : FocusParams) (t : ℕ) :
    focusGammaAt cfg t = cfg.gamma * cfg.lambdaGamma ^ t := rfl

/-- Magnitude envelope `|focusGammaAt cfg t| ≤ |cfg.gamma|` when `cfg.lambdaGamma ∈ [0, 1]`. -/
theorem abs_focusGammaAt_le {cfg : FocusParams} (hlam0 : 0 ≤ cfg.lambdaGamma)
    (hlam1 : cfg.lambdaGamma ≤ 1) (t : ℕ) : |focusGammaAt cfg t| ≤ |cfg.gamma| := by
  rw [focusGammaAt_def, abs_mul, abs_pow, abs_of_nonneg hlam0]
  calc |cfg.gamma| * cfg.lambdaGamma ^ t
      ≤ |cfg.gamma| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hlam0 hlam1) (abs_nonneg _)
    _ = |cfg.gamma| := mul_one _

/-- Bias-corrected parameter moving average `\hat{θ}_t(i) = \overline{θ}_t(i) / (1 - β₂ ^ t)`.
Meaningful for `1 ≤ st.step` and `cfg.beta2 ∈ [0, 1)`; at `st.step = 0`, Lean's totalized
division returns `0`. -/
@[expose] noncomputable def focusParamAvgHat (cfg : FocusParams) (st : FocusState ι)
    (i : ι) : ℝ :=
  st.paramAvg i / (1 - cfg.beta2 ^ st.step)

/-- Definitional unfolding of `focusParamAvgHat`. -/
theorem focusParamAvgHat_def (cfg : FocusParams) (st : FocusState ι) (i : ι) :
    focusParamAvgHat cfg st i = st.paramAvg i / (1 - cfg.beta2 ^ st.step) := rfl
@[simp, grind =] theorem focusParamAvgHat_apply (cfg : FocusParams) (st : FocusState ι) (i : ι) :
    focusParamAvgHat cfg st i = st.paramAvg i / (1 - cfg.beta2 ^ st.step) := rfl

private lemma one_sub_pow_pos_of_nonneg_of_lt_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {t : ℕ}
    (ht : t ≠ 0) : 0 < 1 - β ^ t := by
  linarith [pow_lt_one₀ h0 h1 ht]

/-- Strict positivity of `1 - β₂ ^ t` for `t ≠ 0` under admissible hyperparameters. -/
theorem one_sub_beta2_pow_pos {cfg : FocusParams} (hcfg : cfg.IsAdmissible) {t : ℕ} (ht : t ≠ 0) :
    0 < 1 - cfg.beta2 ^ t :=
  one_sub_pow_pos_of_nonneg_of_lt_one hcfg.beta2_nonneg hcfg.beta2_lt_one ht

/-! ### Single FOCUS update and iterated rollouts -/

/-- Single FOCUS update step from `st` with weight-decay mask `ω : ι → ℝ`, learning rate `η : ℝ`,
and gradient `g : ι → ℝ`. Advances `step` to `t = st.step + 1`, updates momentum `m` and biased
parameter average `\overline{θ}`, forms bias-corrected `\hat{θ} = \overline{θ} / (1 - β₂ ^ t)`,
applies decoupled weight decay `θ_{dec} = θ - η * ω * \hat{θ}`, and updates
`θ_{next} = θ_{dec} - η * (\mathrm{sign}(m) + γ_t * \mathrm{sign}(θ_{dec} - \hat{θ}))`. -/
@[expose] noncomputable def focusStep (cfg : FocusParams) (ω : ι → ℝ) (η : ℝ) (st : FocusState ι)
    (g : ι → ℝ) : FocusState ι :=
  let t := st.step + 1
  let β1t := focusBeta1At cfg t
  let γt := focusGammaAt cfg t
  let m : ι → ℝ := fun i ↦ β1t * st.firstMoment i + (1 - β1t) * g i
  let θBar : ι → ℝ := fun i ↦ cfg.beta2 * st.paramAvg i + (1 - cfg.beta2) * st.params i
  let θHat : ι → ℝ := fun i ↦ θBar i / (1 - cfg.beta2 ^ t)
  let θDec : ι → ℝ := fun i ↦ st.params i - η * ω i * θHat i
  let θNext : ι → ℝ := fun i ↦ θDec i - η * (Real.sign (m i) + γt * Real.sign (θDec i - θHat i))
  { step := t, params := θNext, firstMoment := m, paramAvg := θBar }

/-- Definitional unfolding of `focusStep`. -/
theorem focusStep_def (cfg : FocusParams) (ω : ι → ℝ) (η : ℝ) (st : FocusState ι) (g : ι → ℝ) :
    focusStep cfg ω η st g =
      let t := st.step + 1
      let β1t := focusBeta1At cfg t
      let γt := focusGammaAt cfg t
      let m : ι → ℝ := fun i ↦ β1t * st.firstMoment i + (1 - β1t) * g i
      let θBar : ι → ℝ := fun i ↦ cfg.beta2 * st.paramAvg i + (1 - cfg.beta2) * st.params i
      let θHat : ι → ℝ := fun i ↦ θBar i / (1 - cfg.beta2 ^ t)
      let θDec : ι → ℝ := fun i ↦ st.params i - η * ω i * θHat i
      let θNext : ι → ℝ := fun i ↦ θDec i - η * (Real.sign (m i) + γt * Real.sign (θDec i - θHat i))
      { step := t, params := θNext, firstMoment := m, paramAvg := θBar } := rfl

section StepAPI
variable (cfg : FocusParams) (ω : ι → ℝ) (η : ℝ) (st : FocusState ι) (g : ι → ℝ)
@[simp, grind =] theorem focusStep_step : (focusStep cfg ω η st g).step = st.step + 1 := rfl
@[simp, grind =] theorem focusStep_firstMoment (i : ι) :
    (focusStep cfg ω η st g).firstMoment i =
      focusBeta1At cfg (st.step + 1) * st.firstMoment i +
        (1 - focusBeta1At cfg (st.step + 1)) * g i := rfl
@[simp, grind =] theorem focusStep_paramAvg (i : ι) :
    (focusStep cfg ω η st g).paramAvg i =
      cfg.beta2 * st.paramAvg i + (1 - cfg.beta2) * st.params i := rfl
@[simp, grind =] theorem focusStep_params (i : ι) :
    (focusStep cfg ω η st g).params i =
      (st.params i - η * ω i *
          ((cfg.beta2 * st.paramAvg i + (1 - cfg.beta2) * st.params i) /
            (1 - cfg.beta2 ^ (st.step + 1)))) -
        η * (Real.sign (focusBeta1At cfg (st.step + 1) * st.firstMoment i +
            (1 - focusBeta1At cfg (st.step + 1)) * g i) +
          focusGammaAt cfg (st.step + 1) * Real.sign
            ((st.params i - η * ω i *
                ((cfg.beta2 * st.paramAvg i + (1 - cfg.beta2) * st.params i) /
                  (1 - cfg.beta2 ^ (st.step + 1)))) -
              ((cfg.beta2 * st.paramAvg i + (1 - cfg.beta2) * st.params i) /
                (1 - cfg.beta2 ^ (st.step + 1))))) := rfl

/-- Post-step bias-corrected parameter average `focusParamAvgHat cfg (focusStep cfg ω η st g) i`. -/
theorem focusParamAvgHat_focusStep (i : ι) :
    focusParamAvgHat cfg (focusStep cfg ω η st g) i =
      (cfg.beta2 * st.paramAvg i + (1 - cfg.beta2) * st.params i) /
        (1 - cfg.beta2 ^ (st.step + 1)) := rfl

/-- Parameter update of `focusStep` written in terms of post-step `focusParamAvgHat` and
`firstMoment`. -/
theorem focusStep_params_eq_hat (i : ι) :
    (focusStep cfg ω η st g).params i =
      (st.params i - η * ω i * focusParamAvgHat cfg (focusStep cfg ω η st g) i) -
        η * (Real.sign ((focusStep cfg ω η st g).firstMoment i) +
          focusGammaAt cfg (st.step + 1) * Real.sign
            ((st.params i - η * ω i * focusParamAvgHat cfg (focusStep cfg ω η st g) i) -
              focusParamAvgHat cfg (focusStep cfg ω η st g) i)) := rfl
end StepAPI

/-- `n`-step FOCUS rollout under weight-decay mask `ω : ι → ℝ`, learning-rate sequence
`ηSeq : ℕ → ℝ`, and time-varying gradient oracle `grad : ℕ → (ι → ℝ) → (ι → ℝ)`. At state `s`,
step `t = s.step + 1` evaluates `ηSeq t` and `grad t s.params`. -/
@[expose] noncomputable def focusRollout (cfg : FocusParams) (ω : ι → ℝ) (ηSeq : ℕ → ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) : ℕ → FocusState ι → FocusState ι
  | 0, st => st
  | n + 1, st =>
    let s := focusRollout cfg ω ηSeq grad n st
    focusStep cfg ω (ηSeq (s.step + 1)) s (grad (s.step + 1) s.params)

section RolloutAPI
variable (cfg : FocusParams) (ω : ι → ℝ) (ηSeq : ℕ → ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
@[simp, grind =] theorem focusRollout_zero (st : FocusState ι) :
    focusRollout cfg ω ηSeq grad 0 st = st := rfl
@[simp, grind =] theorem focusRollout_succ (n : ℕ) (st : FocusState ι) :
    focusRollout cfg ω ηSeq grad (n + 1) st =
      focusStep cfg ω (ηSeq ((focusRollout cfg ω ηSeq grad n st).step + 1))
        (focusRollout cfg ω ηSeq grad n st)
        (grad ((focusRollout cfg ω ηSeq grad n st).step + 1)
          (focusRollout cfg ω ηSeq grad n st).params) := rfl
@[simp, grind =] theorem focusRollout_step (n : ℕ) (st : FocusState ι) :
    (focusRollout cfg ω ηSeq grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [focusRollout_succ, focusStep_step, ih]; omega

/-- Semigroup composition law for `focusRollout`. -/
theorem focusRollout_add (m n : ℕ) (st : FocusState ι) :
    focusRollout cfg ω ηSeq grad (m + n) st =
      focusRollout cfg ω ηSeq grad n (focusRollout cfg ω ηSeq grad m st) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact (focusRollout_zero cfg ω ηSeq grad (focusRollout cfg ω ηSeq grad m st)).symm
  | succ n ih => rw [← Nat.add_assoc, focusRollout_succ, focusRollout_succ, ih]
end RolloutAPI

/-- `n`-step online convex optimization FOCUS trajectory starting from `FocusState.init θ₁` with
zero weight decay `ω = 0` and decaying step size `η_t = η / √t`. -/
@[expose] noncomputable def focusOcoRollout (cfg : FocusParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (n : ℕ) (θ₁ : ι → ℝ) : FocusState ι :=
  focusRollout cfg 0 (focusOcoStepSize cfg) grad n (FocusState.init θ₁)

section OcoRolloutAPI
variable (cfg : FocusParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
/-- Definitional unfolding of `focusOcoRollout`. -/
theorem focusOcoRollout_def (n : ℕ) (θ₁ : ι → ℝ) :
    focusOcoRollout cfg grad n θ₁ =
      focusRollout cfg 0 (focusOcoStepSize cfg) grad n (FocusState.init θ₁) := rfl
@[simp, grind =] theorem focusOcoRollout_zero (θ₁ : ι → ℝ) :
    focusOcoRollout cfg grad 0 θ₁ = FocusState.init θ₁ := rfl
@[simp, grind =] theorem focusOcoRollout_succ (n : ℕ) (θ₁ : ι → ℝ) :
    focusOcoRollout cfg grad (n + 1) θ₁ =
      focusStep cfg 0 (focusOcoStepSize cfg (n + 1)) (focusOcoRollout cfg grad n θ₁)
        (grad (n + 1) (focusOcoRollout cfg grad n θ₁).params) := by
  rw [focusOcoRollout_def, focusRollout_succ, focusRollout_step, FocusState.init_step,
    Nat.zero_add]
  rfl
@[simp, grind =] theorem focusOcoRollout_step (n : ℕ) (θ₁ : ι → ℝ) :
    (focusOcoRollout cfg grad n θ₁).step = n := by
  simp [focusOcoRollout_def]
end OcoRolloutAPI

/-! ### Parameter moving-average representation and unbiasedness -/

section AveragingAPI
variable (cfg : FocusParams) (ω : ι → ℝ) (ηSeq : ℕ → ℝ) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
/-- Exact weighted-sum representation of the biased parameter moving average `\overline{θ}_n(i)`
along a `focusRollout` from `FocusState.init θ₁`. -/
theorem focusParamAvg_eq_sum (n : ℕ) (θ₁ : ι → ℝ) (i : ι) :
    (focusRollout cfg ω ηSeq grad n (FocusState.init θ₁)).paramAvg i =
      (1 - cfg.beta2) * ∑ k ∈ Finset.range n,
        cfg.beta2 ^ (n - 1 - k) *
          (focusRollout cfg ω ηSeq grad k (FocusState.init θ₁)).params i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [focusRollout_succ, focusStep_paramAvg, ih, Finset.sum_range_succ]
    have hsum :
        cfg.beta2 * ∑ k ∈ Finset.range n, cfg.beta2 ^ (n - 1 - k) *
            (focusRollout cfg ω ηSeq grad k (FocusState.init θ₁)).params i =
          ∑ k ∈ Finset.range n, cfg.beta2 ^ (n - k) *
            (focusRollout cfg ω ηSeq grad k (FocusState.init θ₁)).params i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hexp : n - 1 - k + 1 = n - k := by omega
      rw [← mul_assoc, mul_comm cfg.beta2 (cfg.beta2 ^ (n - 1 - k)), ← pow_succ, hexp]
    rw [mul_left_comm cfg.beta2 (1 - cfg.beta2), hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    ring

/-- Closed-form parameter moving average `\overline{θ}_n(i) = (1 - β₂ ^ n) * c` when coordinate
`i` of `params` equals `c` at all steps `k < n`. -/
theorem focusParamAvg_const (n : ℕ) (θ₁ : ι → ℝ) (i : ι) (c : ℝ)
    (hconst : ∀ k < n, (focusRollout cfg ω ηSeq grad k (FocusState.init θ₁)).params i = c) :
    (focusRollout cfg ω ηSeq grad n (FocusState.init θ₁)).paramAvg i =
      (1 - cfg.beta2 ^ n) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [focusRollout_succ, focusStep_paramAvg,
      ih (fun k hk ↦ hconst k (Nat.lt_succ_of_lt hk)), hconst n (Nat.lt_succ_self n)]
    ring

/-- Unbiasedness of `focusParamAvgHat` on a constant parameter sequence (`β₂ ∈ [0, 1)`, `n ≠ 0`). -/
theorem focusParamAvgHat_const_of_lt_one (n : ℕ) (θ₁ : ι → ℝ) (i : ι) (c : ℝ)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1) (hn : n ≠ 0)
    (hconst : ∀ k < n, (focusRollout cfg ω ηSeq grad k (FocusState.init θ₁)).params i = c) :
    focusParamAvgHat cfg (focusRollout cfg ω ηSeq grad n (FocusState.init θ₁)) i = c := by
  have hden : 1 - cfg.beta2 ^ n ≠ 0 :=
    (one_sub_pow_pos_of_nonneg_of_lt_one hβ2_0 hβ2_1 hn).ne'
  rw [focusParamAvgHat_apply, focusRollout_step, FocusState.init_step, Nat.zero_add,
    focusParamAvg_const cfg ω ηSeq grad n θ₁ i c hconst]
  field_simp [hden]

/-- Unbiasedness of `focusParamAvgHat` on a constant parameter sequence under admissibility. -/
theorem focusParamAvgHat_const (n : ℕ) (θ₁ : ι → ℝ) (i : ι) (c : ℝ)
    (hcfg : cfg.IsAdmissible) (hn : n ≠ 0)
    (hconst : ∀ k < n, (focusRollout cfg ω ηSeq grad k (FocusState.init θ₁)).params i = c) :
    focusParamAvgHat cfg (focusRollout cfg ω ηSeq grad n (FocusState.init θ₁)) i = c :=
  focusParamAvgHat_const_of_lt_one cfg ω ηSeq grad n θ₁ i c
    hcfg.beta2_nonneg hcfg.beta2_lt_one hn hconst

end AveragingAPI

/-- Exact first-step cancellation of bias correction for `focusParamAvgHat`: at `t = 1` from
`FocusState.init θ₁`, `\hat{θ}_1 = θ₁` whenever `cfg.beta2 ≠ 1`. -/
theorem focusParamAvgHat_step_init (cfg : FocusParams) (ω : ι → ℝ) (η : ℝ) (θ₁ g : ι → ℝ)
    (i : ι) (hβ2 : cfg.beta2 ≠ 1) :
    focusParamAvgHat cfg (focusStep cfg ω η (FocusState.init θ₁) g) i = θ₁ i := by
  have hden : 1 - cfg.beta2 ≠ 0 := sub_ne_zero.mpr hβ2.symm
  simp only [focusParamAvgHat_apply, focusStep_paramAvg, focusStep_step, FocusState.init_step,
    FocusState.init_paramAvg, FocusState.init_params, Pi.zero_apply, mul_zero, zero_add, pow_one]
  field_simp [hden]

/-- At step `t = 1` from `FocusState.init θ₁` with `cfg.beta2 ≠ 1`, the attraction displacement
`θ₁(i) - \hat{θ}_1(i)` vanishes. -/
theorem focusStep_init_attraction_zero (cfg : FocusParams) (ω : ι → ℝ) (η : ℝ) (θ₁ g : ι → ℝ)
    (i : ι) (hβ2 : cfg.beta2 ≠ 1) :
    θ₁ i - focusParamAvgHat cfg (focusStep cfg ω η (FocusState.init θ₁) g) i = 0 := by
  rw [focusParamAvgHat_step_init cfg ω η θ₁ g i hβ2, sub_self]

/-- At step `t = 1` from `FocusState.init θ₁` with `ω = 0` and `cfg.beta2 ≠ 1`, the attraction
term vanishes and `focusStep` reduces to a pure sign-momentum step. -/
theorem focusStep_init_params_of_omega_zero (cfg : FocusParams) (η : ℝ) (θ₁ g : ι → ℝ)
    (i : ι) (hβ2 : cfg.beta2 ≠ 1) :
    (focusStep cfg 0 η (FocusState.init θ₁) g).params i =
      θ₁ i - η * Real.sign ((1 - focusBeta1At cfg 1) * g i) := by
  have hhat := focusParamAvgHat_step_init cfg 0 η θ₁ g i hβ2
  rw [focusStep_params_eq_hat]
  simp only [FocusState.init_params, FocusState.init_step, FocusState.init_firstMoment,
    Pi.zero_apply, mul_zero, zero_mul, sub_zero, focusStep_firstMoment, hhat, sub_self,
    Real.sign_zero, add_zero, zero_add]

/-! ### Effective step-size modulation and Signum reduction -/

private lemma abs_real_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

section StepModulation

variable (cfg : FocusParams) (η : ℝ) (st : FocusState ι) (g : ι → ℝ) (i : ι)

/-- Effective step-size modulation when momentum and attraction force are sign-aligned:
with `ω = 0` and `\mathrm{sign}(m_t(i)) = \mathrm{sign}(θ_t(i) - \hat{θ}_t(i))`, the coordinate
displacement is `-(1 + γ_t) * η * \mathrm{sign}(m_t(i))`. -/
theorem focusStep_params_sub_of_sign_eq
    (hsign : Real.sign ((focusStep cfg 0 η st g).firstMoment i) =
      Real.sign (st.params i - focusParamAvgHat cfg (focusStep cfg 0 η st g) i)) :
    (focusStep cfg 0 η st g).params i - st.params i =
      -(1 + focusGammaAt cfg (st.step + 1)) * η *
        Real.sign ((focusStep cfg 0 η st g).firstMoment i) := by
  rw [focusStep_params_eq_hat]
  simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, ← hsign]
  ring

/-- Magnitude of the effective step size `(1 + γ_t) * η` when momentum and attraction force are
sign-aligned (`m_t(i) ≠ 0`, `0 ≤ η`, `0 ≤ 1 + γ_t`). -/
theorem abs_focusStep_params_sub_of_sign_eq
    (hsign : Real.sign ((focusStep cfg 0 η st g).firstMoment i) =
      Real.sign (st.params i - focusParamAvgHat cfg (focusStep cfg 0 η st g) i))
    (hm : (focusStep cfg 0 η st g).firstMoment i ≠ 0) (hη : 0 ≤ η)
    (hγ : 0 ≤ 1 + focusGammaAt cfg (st.step + 1)) :
    |(focusStep cfg 0 η st g).params i - st.params i| =
      (1 + focusGammaAt cfg (st.step + 1)) * η := by
  rw [focusStep_params_sub_of_sign_eq cfg η st g i hsign, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hγ, abs_of_nonneg hη, abs_real_sign_of_ne_zero hm, mul_one]

/-- Effective step-size modulation when momentum and attraction force are anti-aligned:
with `ω = 0` and `\mathrm{sign}(θ_t(i) - \hat{θ}_t(i)) = -\mathrm{sign}(m_t(i))` (parameters
"ahead" of `\hat{θ}_t`), the coordinate displacement is `-(1 - γ_t) * η * \mathrm{sign}(m_t(i))`. -/
theorem focusStep_params_sub_of_sign_neg
    (hsign : Real.sign (st.params i - focusParamAvgHat cfg (focusStep cfg 0 η st g) i) =
      -Real.sign ((focusStep cfg 0 η st g).firstMoment i)) :
    (focusStep cfg 0 η st g).params i - st.params i =
      -(1 - focusGammaAt cfg (st.step + 1)) * η *
        Real.sign ((focusStep cfg 0 η st g).firstMoment i) := by
  rw [focusStep_params_eq_hat]
  simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, hsign]
  ring

/-- Magnitude of the effective step size `(1 - γ_t) * η` when momentum and attraction force are
anti-aligned (`m_t(i) ≠ 0`, `0 ≤ η`, `γ_t ≤ 1`). -/
theorem abs_focusStep_params_sub_of_sign_neg
    (hsign : Real.sign (st.params i - focusParamAvgHat cfg (focusStep cfg 0 η st g) i) =
      -Real.sign ((focusStep cfg 0 η st g).firstMoment i))
    (hm : (focusStep cfg 0 η st g).firstMoment i ≠ 0) (hη : 0 ≤ η)
    (hγ : focusGammaAt cfg (st.step + 1) ≤ 1) :
    |(focusStep cfg 0 η st g).params i - st.params i| =
      (1 - focusGammaAt cfg (st.step + 1)) * η := by
  rw [focusStep_params_sub_of_sign_neg cfg η st g i hsign, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr hγ), abs_of_nonneg hη, abs_real_sign_of_ne_zero hm, mul_one]

end StepModulation

/-- Universal per-coordinate step envelope for `focusStep` with arbitrary weight decay `ω`, step
size `η`, and attraction parameter `γ`:
`|θ_{t+1}(i) - θ_t(i)| ≤ |η| * |ω(i)| * |\hat{θ}_t(i)| + |η| * (1 + |γ_t|)`. -/
theorem abs_focusStep_params_sub_le (cfg : FocusParams) (ω : ι → ℝ) (η : ℝ)
    (st : FocusState ι) (g : ι → ℝ) (i : ι) :
    |(focusStep cfg ω η st g).params i - st.params i| ≤
      |η| * |ω i| * |focusParamAvgHat cfg (focusStep cfg ω η st g) i| +
        |η| * (1 + |focusGammaAt cfg (st.step + 1)|) := by
  set θHat := focusParamAvgHat cfg (focusStep cfg ω η st g) i
  set m := (focusStep cfg ω η st g).firstMoment i
  set γt := focusGammaAt cfg (st.step + 1)
  set θDec := st.params i - η * ω i * θHat
  have hdiff : (focusStep cfg ω η st g).params i - st.params i =
      -(η * ω i * θHat) - η * (Real.sign m + γt * Real.sign (θDec - θHat)) := by
    rw [focusStep_params_eq_hat]; ring
  have hsign1 : |Real.sign m| ≤ 1 := abs_sign_le_one m
  have hsign2 : |Real.sign (θDec - θHat)| ≤ 1 := abs_sign_le_one (θDec - θHat)
  have hforce : |Real.sign m + γt * Real.sign (θDec - θHat)| ≤ 1 + |γt| := by
    calc |Real.sign m + γt * Real.sign (θDec - θHat)|
        ≤ |Real.sign m| + |γt * Real.sign (θDec - θHat)| := abs_add_le _ _
      _ = |Real.sign m| + |γt| * |Real.sign (θDec - θHat)| := by rw [abs_mul]
      _ ≤ 1 + |γt| * 1 := by gcongr
      _ = 1 + |γt| := by rw [mul_one]
  calc |(focusStep cfg ω η st g).params i - st.params i|
      = |-(η * ω i * θHat) - η * (Real.sign m + γt * Real.sign (θDec - θHat))| := by rw [hdiff]
    _ ≤ |-(η * ω i * θHat)| + |η * (Real.sign m + γt * Real.sign (θDec - θHat))| :=
        abs_sub _ _
    _ = |η| * |ω i| * |θHat| + |η| * |Real.sign m + γt * Real.sign (θDec - θHat)| := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul]
    _ ≤ |η| * |ω i| * |θHat| + |η| * (1 + |γt|) := by gcongr

/-- Exact reduction of FOCUS to Signum (with decoupled weight decay) when `cfg.gamma = 0`. -/
theorem focusStep_eq_signum_of_gamma_zero (cfg : FocusParams) (ω : ι → ℝ) (η : ℝ)
    (st : FocusState ι) (g : ι → ℝ) (hγ : cfg.gamma = 0) (i : ι) :
    (focusStep cfg ω η st g).params i =
      (st.params i - η * ω i * focusParamAvgHat cfg (focusStep cfg ω η st g) i) -
        η * Real.sign ((focusStep cfg ω η st g).firstMoment i) := by
  rw [focusStep_params_eq_hat cfg ω η st g]; simp [hγ]

/-- Exact reduction of FOCUS to Signum with standard AdamW-style weight decay
`θ_t - η * ω * θ_t - η * \mathrm{sign}(m_t)` when both `cfg.gamma = 0` and `cfg.beta2 = 0`. -/
theorem focusStep_eq_signum_of_gamma_beta2_zero (cfg : FocusParams) (ω : ι → ℝ) (η : ℝ)
    (st : FocusState ι) (g : ι → ℝ) (hγ : cfg.gamma = 0) (hβ2 : cfg.beta2 = 0) (i : ι) :
    (focusStep cfg ω η st g).params i =
      st.params i - η * ω i * st.params i -
        η * Real.sign ((focusStep cfg ω η st g).firstMoment i) := by
  rw [focusStep_eq_signum_of_gamma_zero cfg ω η st g hγ i, focusParamAvgHat_focusStep]
  simp [hβ2]

/-- Single-step bridge identifying constant-schedule FOCUS (`γ = 0`, `β₂ = 0`, `λ_β = 1`, uniform
weight decay `wd`) with `Optimization.signumStep` for arbitrary `β₁ ∈ [0, 1)`. -/
theorem focusStep_eq_signumStep (cfg : FocusParams) (wd : ℝ) (st : FocusState ι)
    (g : ι → ℝ) (hγ : cfg.gamma = 0) (hβ2 : cfg.beta2 = 0)
    (hβ10 : 0 ≤ cfg.beta1) (hβ11 : cfg.beta1 < 1) (hlam : cfg.lambdaBeta = 1) :
    let scfg : SignumParams := { lr := cfg.lr, beta1 := cfg.beta1, weightDecay := wd }
    let sst : SignumState ι := ⟨st.step, st.params, st.firstMoment⟩
    let nextF := focusStep cfg (fun _ ↦ wd) cfg.lr st g
    let nextS := signumStep scfg sst g
    nextF.step = nextS.step ∧ nextF.params = nextS.params ∧
      nextF.firstMoment = nextS.firstMoment := by
  dsimp only
  have hpos : 0 < 1 - cfg.beta1 ^ (st.step + 1) :=
    one_sub_pow_pos_of_nonneg_of_lt_one hβ10 hβ11 (Nat.succ_ne_zero _)
  have hbeta1 : focusBeta1At cfg (st.step + 1) = cfg.beta1 := by
    rw [focusBeta1At_apply, hlam, one_pow, mul_one]
  refine ⟨rfl, ?_, ?_⟩
  · ext i
    rw [focusStep_eq_signum_of_gamma_beta2_zero cfg (fun _ ↦ wd) cfg.lr st g hγ hβ2 i,
      signumStep_params, focusStep_firstMoment, hbeta1, sign_div_pos hpos]
    ring
  · ext i
    rw [focusStep_firstMoment, signumStep_firstMoment, hbeta1]

/-- Trajectory bridge identifying constant-schedule `focusRollout` (`γ = 0`, `β₂ = 0`, `λ_β = 1`,
uniform weight decay `wd`, constant learning rate `cfg.lr`) with `Optimization.signumRollout`
for arbitrary `β₁ ∈ [0, 1)`. -/
theorem focusRollout_eq_signumRollout (cfg : FocusParams) (wd : ℝ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₁ : ι → ℝ)
    (hγ : cfg.gamma = 0) (hβ2 : cfg.beta2 = 0)
    (hβ10 : 0 ≤ cfg.beta1) (hβ11 : cfg.beta1 < 1) (hlam : cfg.lambdaBeta = 1) :
    let scfg : SignumParams := { lr := cfg.lr, beta1 := cfg.beta1, weightDecay := wd }
    let fSt := focusRollout cfg (fun _ ↦ wd) (fun _ ↦ cfg.lr) grad n (FocusState.init θ₁)
    let sSt := signumRollout scfg (fun t θ ↦ grad (t + 1) θ) n (SignumState.init θ₁)
    fSt.step = sSt.step ∧ fSt.params = sSt.params ∧ fSt.firstMoment = sSt.firstMoment := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hstep, hparams, hmom⟩
    let scfg : SignumParams := { lr := cfg.lr, beta1 := cfg.beta1, weightDecay := wd }
    let fPrev := focusRollout cfg (fun _ ↦ wd) (fun _ ↦ cfg.lr) grad n (FocusState.init θ₁)
    let sPrev := signumRollout scfg (fun t θ ↦ grad (t + 1) θ) n (SignumState.init θ₁)
    have hst : (⟨fPrev.step, fPrev.params, fPrev.firstMoment⟩ : SignumState ι) = sPrev := by
      ext x
      · exact hstep
      · exact congrFun hparams x
      · exact congrFun hmom x
    have hbr := focusStep_eq_signumStep cfg wd fPrev (grad (fPrev.step + 1) fPrev.params)
      hγ hβ2 hβ10 hβ11 hlam
    dsimp only at hbr
    have hstepNext :
        (focusStep cfg (fun _ ↦ wd) cfg.lr fPrev (grad (fPrev.step + 1) fPrev.params)).step =
          (signumStep scfg sPrev (grad (sPrev.step + 1) sPrev.params)).step := by
      have h1 := hbr.1
      rw [hst] at h1
      simpa [hstep] using h1
    have hparamsNext :
        (focusStep cfg (fun _ ↦ wd) cfg.lr fPrev (grad (fPrev.step + 1) fPrev.params)).params =
          (signumStep scfg sPrev (grad (sPrev.step + 1) sPrev.params)).params := by
      have h2 := hbr.2.1
      rw [hst] at h2
      rw [h2, ← hstep, ← hparams]
    have hmomNext :
        (focusStep cfg (fun _ ↦ wd) cfg.lr fPrev
            (grad (fPrev.step + 1) fPrev.params)).firstMoment =
          (signumStep scfg sPrev (grad (sPrev.step + 1) sPrev.params)).firstMoment := by
      have h3 := hbr.2.2
      rw [hst] at h3
      rw [h3, ← hstep, ← hparams]
    rw [focusRollout_succ, signumRollout_succ]
    exact ⟨hstepNext, hparamsNext, hmomNext⟩

end General

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

/-- Non-vacuity witness for `FocusParams.IsAdmissible`. -/
theorem exists_focusParams_isAdmissible : ∃ cfg : FocusParams, cfg.IsAdmissible :=
  ⟨focusOcoDefaultParams, focusOcoDefaultParams_isAdmissible⟩

/-- Negative witness: `lr = 0` violates `FocusParams.IsAdmissible`. -/
theorem not_focusParams_isAdmissible_lr_zero :
    ¬ (FocusParams.mk 0 (9 / 10) (99 / 100) (2 / 10) 0 0).IsAdmissible := by
  rw [FocusParams.isAdmissible_iff]; norm_num

/-- Nontrivial step witness on `Fin 2 → ℝ` under `focusDefaultParams` from the origin with
gradient `![1, -2]` and `ω = 0`: coordinate `0` moves by `-lr`, coordinate `1` moves by `+lr`,
and the post-step parameter vector is nonzero. -/
theorem focusStep_default_fin2_nontrivial :
    let st₁ := focusStep focusDefaultParams 0 focusDefaultParams.lr
      (FocusState.init (0 : Fin 2 → ℝ)) ![1, -2]
    st₁.params 0 = -focusDefaultParams.lr ∧ st₁.params 1 = focusDefaultParams.lr ∧
      st₁.params ≠ 0 := by
  dsimp only
  have h0 : (focusStep focusDefaultParams 0 focusDefaultParams.lr
      (FocusState.init (0 : Fin 2 → ℝ)) ![1, -2]).params 0 = -focusDefaultParams.lr := by
    rw [focusStep_init_params_of_omega_zero focusDefaultParams focusDefaultParams.lr 0 ![1, -2] 0
      (by norm_num), Real.sign_of_pos (by simp [focusDefaultParams]; norm_num)]
    simp
  have h1 : (focusStep focusDefaultParams 0 focusDefaultParams.lr
      (FocusState.init (0 : Fin 2 → ℝ)) ![1, -2]).params 1 = focusDefaultParams.lr := by
    rw [focusStep_init_params_of_omega_zero focusDefaultParams focusDefaultParams.lr 0 ![1, -2] 1
      (by norm_num), Real.sign_of_neg (by simp [focusDefaultParams]; norm_num)]
    simp
  have hne : (focusStep focusDefaultParams 0 focusDefaultParams.lr
      (FocusState.init (0 : Fin 2 → ℝ)) ![1, -2]).params ≠ 0 := by
    intro h; have h0' := congrFun h 0; rw [h0, focusDefaultParams_lr] at h0'; norm_num at h0'
  exact ⟨h0, h1, hne⟩

private lemma fin2_step1_of_neg_one (cfg : FocusParams) (hβ1 : cfg.beta1 = 0) (i : Fin 2) :
    (focusRollout cfg 0 (fun _ ↦ cfg.lr) (fun _ _ ↦ ![-1, -1]) 1
      (FocusState.init 0)).params i = cfg.lr := by
  have hi : (![-1, -1] : Fin 2 → ℝ) i = -1 := by fin_cases i <;> rfl
  simp only [focusRollout_succ, focusRollout_zero, focusStep_params, FocusState.init_step,
    FocusState.init_params, FocusState.init_firstMoment, FocusState.init_paramAvg,
    Pi.zero_apply, mul_zero, sub_zero, zero_div, Real.sign_zero, add_zero, zero_add,
    focusBeta1At_apply, hβ1, zero_mul, one_mul, hi]
  rw [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]; ring

/-- Reachable two-step witness on `Fin 2 → ℝ` showing that when parameters move ahead of their
bias-corrected EMA (`\hat{θ}_2 < θ_2`), the attraction force strictly reduces the effective step
size from `η` (Signum, `γ = 0`) to `(1 - γ_2) * η`. -/
theorem focusStep_attraction_reduces_step_witness :
    ∃ (cfg : FocusParams) (grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      cfg.IsAdmissible ∧ 0 < cfg.gamma ∧ cfg.gamma < 1 ∧
        let st₁ := focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 1 (FocusState.init 0)
        let st₂ := focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 2 (FocusState.init 0)
        let st₂Signum :=
          focusRollout { cfg with gamma := 0 } 0 (fun _ ↦ cfg.lr) grad 2 (FocusState.init 0)
        ∀ i : Fin 2,
          focusParamAvgHat cfg st₂ i < st₁.params i ∧
            |st₂.params i - st₁.params i| = (1 - focusGammaAt cfg 2) * cfg.lr ∧
            |st₂.params i - st₁.params i| < |st₂Signum.params i - st₁.params i| := by
  let cfg : FocusParams :=
    { lr := 1, beta1 := 0, beta2 := 1 / 2, gamma := 1 / 2, lambdaBeta := 0, lambdaGamma := 1 / 2 }
  let grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ ![-1, -1]
  refine ⟨cfg, grad, by rw [FocusParams.isAdmissible_iff]; norm_num [cfg],
    by norm_num [cfg], by norm_num [cfg], fun i ↦ ?_⟩
  have hi : (![-1, -1] : Fin 2 → ℝ) i = -1 := by fin_cases i <;> rfl
  have hst1_params :
      (focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 1 (FocusState.init 0)).params i = 1 := by
    simpa [cfg] using fin2_step1_of_neg_one cfg rfl i
  have hst1_avg :
      (focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 1 (FocusState.init 0)).paramAvg i = 0 := by
    simp [cfg]
  have hst1_step :
      (focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 1 (FocusState.init 0)).step = 1 := by simp
  have hhat2 :
      focusParamAvgHat cfg (focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 2 (FocusState.init 0)) i =
        2 / 3 := by
    rw [focusRollout_succ, focusParamAvgHat_focusStep, hst1_avg, hst1_params, hst1_step]
    norm_num [cfg]
  have hst2_sub :
      (focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 2 (FocusState.init 0)).params i -
          (focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 1 (FocusState.init 0)).params i =
        7 / 8 := by
    rw [focusRollout_succ]
    set s₁ := focusRollout cfg 0 (fun _ ↦ cfg.lr) grad 1 (FocusState.init 0)
    have hhat2' :
        focusParamAvgHat cfg (focusStep cfg 0 cfg.lr s₁ (grad (s₁.step + 1) s₁.params)) i =
          2 / 3 := by simpa [focusRollout_succ, s₁] using hhat2
    have hm2 : (focusStep cfg 0 cfg.lr s₁ (grad 2 s₁.params)).firstMoment i = -1 := by
      simp [grad, hi, cfg]
    rw [focusStep_params_eq_hat, hhat2', hst1_params, hst1_step]
    simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, hm2,
      Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 - 2 / 3)]
    norm_num [cfg]
  have hsig1_params :
      (focusRollout { cfg with gamma := 0 } 0 (fun _ ↦ cfg.lr) grad 1
        (FocusState.init 0)).params i = 1 := by
    simpa [cfg] using fin2_step1_of_neg_one { cfg with gamma := 0 } rfl i
  have hsig2_params :
      (focusRollout { cfg with gamma := 0 } 0 (fun _ ↦ cfg.lr) grad 2
        (FocusState.init 0)).params i = 2 := by
    rw [focusRollout_succ, focusStep_eq_signum_of_gamma_zero _ _ _ _ _ rfl]
    simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, hsig1_params]
    have hm_sig :
        (focusStep { cfg with gamma := 0 } 0 cfg.lr
          (focusRollout { cfg with gamma := 0 } 0 (fun _ ↦ cfg.lr) grad 1 (FocusState.init 0))
          (grad 2 (focusRollout { cfg with gamma := 0 } 0 (fun _ ↦ cfg.lr) grad 1
            (FocusState.init 0)).params)).firstMoment i = -1 := by simp [grad, hi, cfg]
    rw [hm_sig, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num [cfg]
  exact ⟨by rw [hhat2, hst1_params]; norm_num, by rw [hst2_sub]; norm_num [cfg],
    by rw [hst2_sub, hsig2_params, hst1_params]; norm_num⟩

end Papers.arxiv_2501_12243

end
