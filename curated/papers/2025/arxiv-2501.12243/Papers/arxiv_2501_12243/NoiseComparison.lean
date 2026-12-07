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

public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Optimization.FirstOrder.SignMomentum
public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic.Positivity

/-!
# Multiplicative Gradient Noise Comparison Between Adam and Signum

Formalization under standard Lean axioms of the multiplicative gradient noise analysis in
Section 2.2 (eqs. (2)–(3) and surrounding discussion) of Yizhou Liu, Ziming Liu, and Jeff Gore,
*FOCUS: First Order Concentrated Updating Scheme* (`arXiv:2501.12243v1`,
`FOCUS.tex`), comparing Adam's noise-attenuated
signal-to-root-second-moment ratio `1 / √(1 + σ ^ 2)` against Signum's noise-invariant fixed
step size.

## Main declarations

- `Papers.arxiv_2501_12243.integral_adamFirstMomentHat_const_mul_noise`: expectation of Adam's
  bias-corrected first moment `\hat{m}_n(i)` equals `g(i)` under `g̃_t = ξ_t * g` with
  `𝔼[ξ_t] = 1`.
- `Papers.arxiv_2501_12243.integral_adamSecondMomentHat_const_mul_noise`: expectation of Adam's
  bias-corrected second moment `\hat{v}_n(i)` equals `(1 + σ ^ 2) * g(i) ^ 2` when
  `Var(ξ_t) = σ ^ 2`.
- `Papers.arxiv_2501_12243.adam_expected_snr_eq`: Adam's expected signal-to-root-second-moment
  ratio `|𝔼[\hat{m}_n(i)]| / √(𝔼[\hat{v}_n(i)]) = 1 / √(1 + σ ^ 2)`.
- `Papers.arxiv_2501_12243.adam_expected_snr_strictAnti`: strict decrease of Adam's expected
  signal-to-root-second-moment ratio as noise standard deviation `σ ≥ 0` increases.
- `Papers.arxiv_2501_12243.sign_signumRollout_const_mul_noise`: under positive multiplicative
  gradient noise `ξ_t > 0` (`g i ≠ 0`), Signum's first-moment sign equals `Real.sign (g i)` at
  every step `n ≥ 1`.
- `Papers.arxiv_2501_12243.abs_signumRollout_const_mul_noise_step_sub`: under positive
  multiplicative gradient noise and zero weight decay (`g i ≠ 0`), Signum's per-step coordinate
  displacement equals `cfg.lr`, independent of the noise standard deviation `σ`.

## Source correspondence

Corresponds to `FOCUS.tex` (`arXiv:2501.12243v1`), Section 2.2
(lines 171–225, eqs. (2)–(3) and multiplicative-noise analysis).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_12243

open Optimization

section MultiplicativeNoise

variable {ι : Type*}

private lemma sum_one_sub_mul_pow_range (β : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range n, (1 - β) * β ^ (n - 1 - s) = 1 - β ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have hsum :
        ∑ x ∈ Finset.range n, (1 - β) * β ^ (n - x) =
          β * ∑ s ∈ Finset.range n, (1 - β) * β ^ (n - 1 - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsn : s < n := Finset.mem_range.mp hs
      rw [show n - s = (n - 1 - s) + 1 by omega, pow_succ]
      ring
    rw [hsum, ih, Nat.sub_self, pow_zero]
    ring

private lemma adamRollout_const_mul_noise_moments
    {Ω : Type*} (cfg : AdamParams) (ξ : ℕ → Ω → ℝ) (g θ₀ : ι → ℝ) (n : ℕ) (i : ι) (ω : Ω) :
    let st := adamRollout cfg (fun t _ j ↦ ξ (t + 1) ω * g j) n (AdamState.init θ₀)
    st.firstMoment i =
      (∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1) ω) * g i ∧
    st.secondMoment i =
      (∑ s ∈ Finset.range n,
        (1 - cfg.beta2) * cfg.beta2 ^ (n - 1 - s) * (ξ (s + 1) ω) ^ 2) * (g i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hm, hv⟩
    dsimp only
    rw [adamRollout_succ, adamStep_firstMoment, adamStep_secondMoment, adamRollout_step,
      AdamState.init_step, Nat.zero_add, hm, hv, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hm_sum :
        ∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - s) * ξ (s + 1) ω =
          cfg.beta1 *
            ∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsn : s < n := Finset.mem_range.mp hs
      rw [show n - s = (n - 1 - s) + 1 by omega, pow_succ]
      ring
    have hv_sum :
        ∑ s ∈ Finset.range n, (1 - cfg.beta2) * cfg.beta2 ^ (n - s) * (ξ (s + 1) ω) ^ 2 =
          cfg.beta2 * ∑ s ∈ Finset.range n,
            (1 - cfg.beta2) * cfg.beta2 ^ (n - 1 - s) * (ξ (s + 1) ω) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsn : s < n := Finset.mem_range.mp hs
      rw [show n - s = (n - 1 - s) + 1 by omega, pow_succ]
      ring
    rw [hm_sum, hv_sum]
    constructor <;> ring

/-- Under multiplicative gradient noise `g̃_t = ξ_t * g` with `𝔼[ξ_t] = 1`, Adam's bias-corrected
first moment `\hat{m}_n(i)` has expectation equal to the true gradient `g(i)` for every `n ≥ 1`. -/
theorem integral_adamFirstMomentHat_const_mul_noise
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    (cfg : AdamParams) (hcfg : cfg.IsAdmissible)
    (ξ : ℕ → Ω → ℝ) (hMemLp : ∀ t, MeasureTheory.MemLp (ξ t) 2 P)
    (hMean : ∀ t, ∫ ω, ξ t ω ∂P = 1)
    (g θ₀ : ι → ℝ) {n : ℕ} (hn : n ≠ 0) (i : ι) :
    ∫ ω, adamFirstMomentHat cfg
      (adamRollout cfg (fun t _ j ↦ ξ (t + 1) ω * g j) n (AdamState.init θ₀)) i ∂P = g i := by
  have hden : 1 - cfg.beta1 ^ n ≠ 0 := (Optimization.one_sub_beta1_pow_pos hcfg hn).ne'
  have hm_eq :
      (fun ω ↦ adamFirstMomentHat cfg
        (adamRollout cfg (fun t _ j ↦ ξ (t + 1) ω * g j) n (AdamState.init θ₀)) i) =
      (fun ω ↦ ((∑ s ∈ Finset.range n,
        (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1) ω) * g i) /
          (1 - cfg.beta1 ^ n)) := by
    ext ω
    rw [adamFirstMomentHat_def, adamRollout_step, AdamState.init_step, Nat.zero_add,
      (adamRollout_const_mul_noise_moments cfg ξ g θ₀ n i ω).1]
  have hint_sum :
      ∫ a, (∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1) a) ∂P =
        ∑ s ∈ Finset.range n,
          ∫ a, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1) a ∂P :=
    MeasureTheory.integral_finsetSum _ fun s _ ↦
      (hMemLp (s + 1)).integrable one_le_two |>.const_mul _
  rw [hm_eq, MeasureTheory.integral_div, MeasureTheory.integral_mul_const, hint_sum]
  simp_rw [MeasureTheory.integral_const_mul, hMean, mul_one, sum_one_sub_mul_pow_range]
  field_simp [hden]

/-- Under multiplicative gradient noise `g̃_t = ξ_t * g` with `𝔼[ξ_t] = 1` and
`Var(ξ_t) = σ ^ 2`, Adam's bias-corrected second moment `\hat{v}_n(i)` has expectation
`(1 + σ ^ 2) * g(i) ^ 2` for every `n ≥ 1`. -/
theorem integral_adamSecondMomentHat_const_mul_noise
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    (cfg : AdamParams) (hcfg : cfg.IsAdmissible)
    (ξ : ℕ → Ω → ℝ) (hMemLp : ∀ t, MeasureTheory.MemLp (ξ t) 2 P)
    (hMean : ∀ t, ∫ ω, ξ t ω ∂P = 1)
    {σ : ℝ} (hVar : ∀ t, ProbabilityTheory.variance (ξ t) P = σ ^ 2)
    (g θ₀ : ι → ℝ) {n : ℕ} (hn : n ≠ 0) (i : ι) :
    ∫ ω, adamSecondMomentHat cfg
      (adamRollout cfg (fun t _ j ↦ ξ (t + 1) ω * g j) n (AdamState.init θ₀)) i ∂P =
      (1 + σ ^ 2) * (g i) ^ 2 := by
  have hden : 1 - cfg.beta2 ^ n ≠ 0 := (Optimization.one_sub_beta2_pow_pos hcfg hn).ne'
  have hsq_mean : ∀ t, ∫ ω, (ξ t ω) ^ 2 ∂P = 1 + σ ^ 2 := by
    intro t
    have hv := ProbabilityTheory.variance_eq_sub (hMemLp t)
    change ProbabilityTheory.variance (ξ t) P =
      (∫ ω, (ξ t ω) ^ 2 ∂P) - (∫ ω, ξ t ω ∂P) ^ 2 at hv
    rw [hVar t, hMean t] at hv
    linarith
  have hv_eq :
      (fun ω ↦ adamSecondMomentHat cfg
        (adamRollout cfg (fun t _ j ↦ ξ (t + 1) ω * g j) n (AdamState.init θ₀)) i) =
      (fun ω ↦ ((∑ s ∈ Finset.range n,
        (1 - cfg.beta2) * cfg.beta2 ^ (n - 1 - s) * (ξ (s + 1) ω) ^ 2) * (g i) ^ 2) /
          (1 - cfg.beta2 ^ n)) := by
    ext ω
    rw [adamSecondMomentHat_def, adamRollout_step, AdamState.init_step, Nat.zero_add,
      (adamRollout_const_mul_noise_moments cfg ξ g θ₀ n i ω).2]
  have hint_sum :
      ∫ a, (∑ s ∈ Finset.range n,
          (1 - cfg.beta2) * cfg.beta2 ^ (n - 1 - s) * (ξ (s + 1) a) ^ 2) ∂P =
        ∑ s ∈ Finset.range n,
          ∫ a, (1 - cfg.beta2) * cfg.beta2 ^ (n - 1 - s) * (ξ (s + 1) a) ^ 2 ∂P :=
    MeasureTheory.integral_finsetSum _ fun s _ ↦ (hMemLp (s + 1)).integrable_sq.const_mul _
  rw [hv_eq, MeasureTheory.integral_div, MeasureTheory.integral_mul_const, hint_sum]
  simp_rw [MeasureTheory.integral_const_mul, hsq_mean, ← Finset.sum_mul, sum_one_sub_mul_pow_range]
  field_simp [hden]

/-- Under multiplicative gradient noise with standard deviation `σ`, Adam's expected
signal-to-root-second-moment ratio `|𝔼[\hat{m}_n(i)]| / √(𝔼[\hat{v}_n(i)])` equals
`1 / √(1 + σ ^ 2)` whenever `g(i) ≠ 0`. -/
theorem adam_expected_snr_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    (cfg : AdamParams) (hcfg : cfg.IsAdmissible)
    (ξ : ℕ → Ω → ℝ) (hMemLp : ∀ t, MeasureTheory.MemLp (ξ t) 2 P)
    (hMean : ∀ t, ∫ ω, ξ t ω ∂P = 1)
    {σ : ℝ} (hVar : ∀ t, ProbabilityTheory.variance (ξ t) P = σ ^ 2)
    (g θ₀ : ι → ℝ) {n : ℕ} (hn : n ≠ 0) {i : ι} (hg : g i ≠ 0) :
    |∫ ω, adamFirstMomentHat cfg
        (adamRollout cfg (fun t _ j ↦ ξ (t + 1) ω * g j) n (AdamState.init θ₀)) i ∂P| /
      Real.sqrt (∫ ω, adamSecondMomentHat cfg
        (adamRollout cfg (fun t _ j ↦ ξ (t + 1) ω * g j) n (AdamState.init θ₀)) i ∂P) =
      1 / Real.sqrt (1 + σ ^ 2) := by
  rw [integral_adamFirstMomentHat_const_mul_noise cfg hcfg ξ hMemLp hMean g θ₀ hn i,
    integral_adamSecondMomentHat_const_mul_noise cfg hcfg ξ hMemLp hMean hVar g θ₀ hn i,
    Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  have habs : |g i| ≠ 0 := abs_ne_zero.mpr hg
  field_simp [habs]

/-- Adam's expected signal-to-root-second-moment ratio `1 / √(1 + σ ^ 2)` strictly decreases as
gradient noise `σ ≥ 0` increases. -/
theorem adam_expected_snr_strictAnti {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂) :
    1 / Real.sqrt (1 + σ₂ ^ 2) < 1 / Real.sqrt (1 + σ₁ ^ 2) := by
  have h1 : 0 < Real.sqrt (1 + σ₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : 1 + σ₁ ^ 2 < 1 + σ₂ ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt h1 (Real.sqrt_lt_sqrt (by positivity) hsq)

private lemma signumRollout_const_mul_noise_firstMoment
    (cfg : SignumParams) (ξ : ℕ → ℝ) (g θ₀ : ι → ℝ) (n : ℕ) (i : ι) :
    (signumRollout cfg (fun t _ j ↦ ξ (t + 1) * g j) n (SignumState.init θ₀)).firstMoment i =
      (∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1)) * g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [signumRollout_succ, signumStep_firstMoment, signumRollout_step,
      SignumState.init_step, Nat.zero_add, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hm_sum :
        ∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - s) * ξ (s + 1) =
          cfg.beta1 *
            ∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsn : s < n := Finset.mem_range.mp hs
      rw [show n - s = (n - 1 - s) + 1 by omega, pow_succ]
      ring
    calc
      cfg.beta1 *
          ((∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1)) * g i) +
          (1 - cfg.beta1) * (ξ (n + 1) * g i)
        = (cfg.beta1 *
            ∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1) +
            (1 - cfg.beta1) * ξ (n + 1)) * g i := by ring
      _ = (∑ x ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - x) * ξ (x + 1) +
            (1 - cfg.beta1) * ξ (n + 1)) * g i := by rw [← hm_sum]

private lemma signum_noise_coeff_pos
    (cfg : SignumParams) (hcfg : cfg.IsAdmissible) (ξ : ℕ → ℝ) (hξ : ∀ t, 0 < ξ t)
    {n : ℕ} (hn : n ≠ 0) :
    0 < ∑ s ∈ Finset.range n, (1 - cfg.beta1) * cfg.beta1 ^ (n - 1 - s) * ξ (s + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hnonneg : ∀ s ∈ Finset.range (k + 1),
      0 ≤ (1 - cfg.beta1) * cfg.beta1 ^ (k - s) * ξ (s + 1) := fun s _ ↦
    mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hcfg.beta1_lt_one.le) (pow_nonneg hcfg.beta1_nonneg _))
      (hξ (s + 1)).le
  have hlast :
      0 < (1 - cfg.beta1) * cfg.beta1 ^ (k - k) * ξ (k + 1) := by
    rw [Nat.sub_self, pow_zero, mul_one]
    exact mul_pos (sub_pos.mpr hcfg.beta1_lt_one) (hξ (k + 1))
  exact Finset.sum_pos' hnonneg ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hlast⟩

/-- Under positive multiplicative gradient noise `g̃_t = ξ_t * g` (`ξ_t > 0`) and admissible
hyperparameters, Signum's first-moment sign at every step `n ≥ 1` equals `Real.sign (g i)`,
invariant to the noise realization. -/
theorem sign_signumRollout_const_mul_noise
    (cfg : SignumParams) (hcfg : cfg.IsAdmissible) (ξ : ℕ → ℝ) (hξ : ∀ t, 0 < ξ t)
    (g θ₀ : ι → ℝ) {n : ℕ} (hn : n ≠ 0) (i : ι) :
    Real.sign ((signumRollout cfg (fun t _ j ↦ ξ (t + 1) * g j) n
      (SignumState.init θ₀)).firstMoment i) = Real.sign (g i) := by
  rw [signumRollout_const_mul_noise_firstMoment]
  have hpos := signum_noise_coeff_pos cfg hcfg ξ hξ hn
  rcases lt_trichotomy (g i) 0 with hg | hg0 | hg
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hpos hg), Real.sign_of_neg hg]
  · simp [hg0]
  · rw [Real.sign_of_pos (mul_pos hpos hg), Real.sign_of_pos hg]

/-- Under positive multiplicative gradient noise `g̃_t = ξ_t * g` (`ξ_t > 0`), admissible
hyperparameters, and zero weight decay `cfg.weightDecay = 0`, Signum's coordinate step magnitude
`|θ_{n+1}(i) - θ_n(i)|` equals `cfg.lr` whenever `g i ≠ 0`, independent of noise level `σ`. -/
theorem abs_signumRollout_const_mul_noise_step_sub
    (cfg : SignumParams) (hcfg : cfg.IsAdmissible) (hwd : cfg.weightDecay = 0)
    (ξ : ℕ → ℝ) (hξ : ∀ t, 0 < ξ t) (g θ₀ : ι → ℝ) (n : ℕ) {i : ι} (hg : g i ≠ 0) :
    let traj := fun k ↦ signumRollout cfg (fun t _ j ↦ ξ (t + 1) * g j) k (SignumState.init θ₀)
    |(traj (n + 1)).params i - (traj n).params i| = cfg.lr := by
  dsimp only
  set grad : ℕ → (ι → ℝ) → (ι → ℝ) := fun t _ j ↦ ξ (t + 1) * g j
  have hstep_pos : (signumRollout cfg grad (n + 1) (SignumState.init θ₀)).step ≠ 0 := by
    simp
  have hsign_hat :
      Real.sign (signumFirstMomentHat cfg
        (signumRollout cfg grad (n + 1) (SignumState.init θ₀)) i) = Real.sign (g i) := by
    rw [sign_signumFirstMomentHat_eq cfg _ i hcfg hstep_pos]
    exact sign_signumRollout_const_mul_noise cfg hcfg ξ hξ g θ₀ (Nat.succ_ne_zero n) i
  rw [signumRollout_succ, signumStep_params_eq_hat]
  change |((signumRollout cfg grad n (SignumState.init θ₀)).params i -
    cfg.lr * (Real.sign (signumFirstMomentHat cfg
      (signumRollout cfg grad (n + 1) (SignumState.init θ₀)) i) +
      cfg.weightDecay * (signumRollout cfg grad n (SignumState.init θ₀)).params i)) -
    (signumRollout cfg grad n (SignumState.init θ₀)).params i| = cfg.lr
  rw [hsign_hat, hwd, zero_mul, add_zero, sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_pos hcfg.lr_pos]
  rcases Real.sign_apply_eq_of_ne_zero (g i) hg with h | h <;> simp [h]

end MultiplicativeNoise

end Papers.arxiv_2501_12243

end
