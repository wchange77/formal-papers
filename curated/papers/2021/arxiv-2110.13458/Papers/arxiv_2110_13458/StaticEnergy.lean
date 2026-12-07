module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Krikidis, Constantinos Psomas,
   "Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering",
   arXiv:2110.13458 (v1), https://arxiv.org/abs/2110.13458. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13458.StaticChannel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Static-Channel State Second Moment, Harvested Energy, and Estimation-Energy Tradeoff

This module formalizes the state second-moment trajectory, average harvested energy, asymptotic
energy-harvesting limit, and monotonicity/tradeoff properties for the static-channel scenario of
Ioannis Krikidis and Constantinos Psomas,
*"Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering"*
(`arXiv:2110.13458v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_13458.stationaryStateVar`,
  `Papers.arxiv_2110_13458.stateSecondMoment`,
  `Papers.arxiv_2110_13458.stateSecondMoment_zero`,
  `Papers.arxiv_2110_13458.stateSecondMoment_succ`,
  `Papers.arxiv_2110_13458.stateSecondMoment_nonneg`,
  `Papers.arxiv_2110_13458.integral_normSq_stateSeq_eq_stateSecondMoment`,
  `Papers.arxiv_2110_13458.tendsto_stateSecondMoment_atTop`,
  `Papers.arxiv_2110_13458.stateSecondMoment_monotone_of_le`,
  `Papers.arxiv_2110_13458.stateSecondMoment_antitone_of_ge`:
  Stationary state variance $\sigma^2$, closed-form state second moment $\mathbb{E}\{|x(n)|^2\}$,
  measure-theoretic derivation, convergence to $\sigma^2$, and monotonicity in $n$.
* `Papers.arxiv_2110_13458.staticHarvestedEnergy`,
  `Papers.arxiv_2110_13458.integral_harvestSignalComponent_eq_staticHarvestedEnergy`,
  `Papers.arxiv_2110_13458.staticAsympHarvestedEnergy`,
  `Papers.arxiv_2110_13458.tendsto_staticHarvestedEnergy_atTop`,
  `Papers.arxiv_2110_13458.staticAsympHarvestedEnergy_zero_rho_eq_mul_asympMmse`,
  `Papers.arxiv_2110_13458.staticHarvestedEnergy_antitone_rho`,
  `Papers.arxiv_2110_13458.staticAsympHarvestedEnergy_antitone_rho`,
  `Papers.arxiv_2110_13458.staticHarvestedEnergy_monotone_of_le`,
  `Papers.arxiv_2110_13458.staticHarvestedEnergy_antitone_of_ge`:
  Average harvested energy $\mathcal{E}(n)$, asymptotic limit $\mathcal{E}(\infty)$, $\rho = 0$
  identity $\mathcal{E}(\infty) = \zeta |h|^2 M(\infty)$, and monotonicity in $\rho$ and $n$.

## Source correspondence

* Section II-A, lines 98–115 (``, ``, ``,
  ``): `stationaryStateVar`, `stateSecondMoment`,
  `integral_normSq_stateSeq_eq_stateSecondMoment`, `tendsto_stateSecondMoment_atTop`,
  `staticHarvestedEnergy`, `integral_harvestSignalComponent_eq_staticHarvestedEnergy`,
  `staticAsympHarvestedEnergy`, `tendsto_staticHarvestedEnergy_atTop`,
  `staticAsympHarvestedEnergy_zero_rho_eq_mul_asympMmse`.
* Section III, lines 226–228: `staticHarvestedEnergy_antitone_rho`,
  `staticAsympHarvestedEnergy_antitone_rho`, `stateSecondMoment_monotone_of_le`,
  `stateSecondMoment_antitone_of_ge`, `staticHarvestedEnergy_monotone_of_le`,
  `staticHarvestedEnergy_antitone_of_ge`.
-/

public section

namespace Papers.arxiv_2110_13458

open MeasureTheory Filter

/-! ### Section 1: Stationary State Variance and State Second Moment -/

/-- Stationary state variance $\sigma^2 = \frac{\sigma_u^2}{1 - a^2}$. -/
noncomputable def stationaryStateVar (a σuSq : ℝ) : ℝ := σuSq / (1 - a ^ 2)
theorem stationaryStateVar_def (a σuSq : ℝ) :
    stationaryStateVar a σuSq = σuSq / (1 - a ^ 2) := by rfl
@[simp, grind =] theorem stationaryStateVar_apply (a σuSq : ℝ) :
    stationaryStateVar a σuSq = σuSq / (1 - a ^ 2) := by rfl

/-- State second moment $\mathbb{E}\{|x(n)|^2\} = a^{2n+2}(\mu_0^2 + \sigma_0^2) +
\sigma^2 (1 - a^{2n+2})$. -/
noncomputable def stateSecondMoment (a μ0 σ0Sq σuSq : ℝ) (n : ℕ) : ℝ :=
  a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + stationaryStateVar a σuSq * (1 - a ^ (2 * n + 2))
theorem stateSecondMoment_def (a μ0 σ0Sq σuSq : ℝ) (n : ℕ) :
    stateSecondMoment a μ0 σ0Sq σuSq n =
      a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + stationaryStateVar a σuSq * (1 - a ^ (2 * n + 2)) := by
  rfl

/-- Initial step of the state second-moment recursion. -/
theorem stateSecondMoment_zero {a : ℝ} (μ0 σ0Sq σuSq : ℝ) (ha : 1 - a ^ 2 ≠ 0) :
    stateSecondMoment a μ0 σ0Sq σuSq 0 = a ^ 2 * (μ0 ^ 2 + σ0Sq) + σuSq := by
  unfold stateSecondMoment stationaryStateVar
  simp only [mul_zero, zero_add, div_mul_cancel₀ _ ha]

/-- Inductive step $\mathbb{E}\{|x(n+1)|^2\} = a^2 \mathbb{E}\{|x(n)|^2\} + \sigma_u^2$. -/
theorem stateSecondMoment_succ {a : ℝ} (μ0 σ0Sq σuSq : ℝ) (n : ℕ) (ha : 1 - a ^ 2 ≠ 0) :
    stateSecondMoment a μ0 σ0Sq σuSq (n + 1) =
      a ^ 2 * stateSecondMoment a μ0 σ0Sq σuSq n + σuSq := by
  unfold stateSecondMoment stationaryStateVar
  rw [show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by ring, pow_add]
  calc
    a ^ 2 * a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) +
        σuSq / (1 - a ^ 2) * (1 - a ^ 2 * a ^ (2 * n + 2))
      = a ^ 2 * (a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) +
          σuSq / (1 - a ^ 2) * (1 - a ^ (2 * n + 2))) +
        σuSq / (1 - a ^ 2) * (1 - a ^ 2) := by ring
    _ = a ^ 2 * (a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) +
          σuSq / (1 - a ^ 2) * (1 - a ^ (2 * n + 2))) + σuSq := by rw [div_mul_cancel₀ _ ha]

/-- Nonnegativity of `stateSecondMoment` for $|a| < 1$, $\sigma_0^2 \ge 0$, $\sigma_u^2 \ge 0$. -/
theorem stateSecondMoment_nonneg {a μ0 σ0Sq σuSq : ℝ}
    (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (n : ℕ) :
    0 ≤ stateSecondMoment a μ0 σ0Sq σuSq n := by
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have h1_ne : 1 - a ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr ha2)
  induction n with
  | zero => rw [stateSecondMoment_zero μ0 σ0Sq σuSq h1_ne]; positivity
  | succ n ih => rw [stateSecondMoment_succ μ0 σ0Sq σuSq n h1_ne]; positivity

private theorem normSq_real_mul_add (c : ℝ) (z w : ℂ) :
    Complex.normSq ((c : ℂ) * z + w) =
      c ^ 2 * Complex.normSq z + Complex.normSq w + 2 * c * (z * star w).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private theorem re_real_mul_add_mul_star (a : ℝ) (z u w : ℂ) :
    (((a : ℂ) * z + u) * star w).re = a * (z * star w).re + (u * star w).re := by
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private theorem integrable_and_integral_re_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Z U1 U2 : Ω → ℂ} (a : ℝ)
    (hZ : Integrable (fun ω => (Z ω * star (U2 ω)).re) μ)
    (hU : Integrable (fun ω => (U1 ω * star (U2 ω)).re) μ)
    (hZ0 : ∫ ω, (Z ω * star (U2 ω)).re ∂μ = 0) (hU0 : ∫ ω, (U1 ω * star (U2 ω)).re ∂μ = 0) :
    Integrable (fun ω => (((a : ℂ) * Z ω + U1 ω) * star (U2 ω)).re) μ ∧
      ∫ ω, (((a : ℂ) * Z ω + U1 ω) * star (U2 ω)).re ∂μ = 0 := by
  have hcongr : (fun ω => (((a : ℂ) * Z ω + U1 ω) * star (U2 ω)).re) =
      fun ω => a * (Z ω * star (U2 ω)).re + (U1 ω * star (U2 ω)).re := by
    ext ω; exact re_real_mul_add_mul_star a (Z ω) (U1 ω) (U2 ω)
  rw [hcongr]; refine ⟨(hZ.const_mul a).add hU, ?_⟩
  rw [integral_add (hZ.const_mul a) hU, integral_const_mul, hZ0, hU0]; ring

private theorem integrable_and_integral_normSq_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Z U1 : Ω → ℂ} (a : ℝ)
    (hZ : Integrable (fun ω => Complex.normSq (Z ω)) μ)
    (hU : Integrable (fun ω => Complex.normSq (U1 ω)) μ)
    (hZU : Integrable (fun ω => (Z ω * star (U1 ω)).re) μ)
    (hZU0 : ∫ ω, (Z ω * star (U1 ω)).re ∂μ = 0) :
    Integrable (fun ω => Complex.normSq ((a : ℂ) * Z ω + U1 ω)) μ ∧
      ∫ ω, Complex.normSq ((a : ℂ) * Z ω + U1 ω) ∂μ =
        a ^ 2 * (∫ ω, Complex.normSq (Z ω) ∂μ) + ∫ ω, Complex.normSq (U1 ω) ∂μ := by
  have hcongr : (fun ω => Complex.normSq ((a : ℂ) * Z ω + U1 ω)) =
      fun ω => (a ^ 2 * Complex.normSq (Z ω) + Complex.normSq (U1 ω)) +
        (2 * a) * (Z ω * star (U1 ω)).re := by
    ext ω; exact normSq_real_mul_add a (Z ω) (U1 ω)
  rw [hcongr]
  have hint1 : Integrable (fun ω => a ^ 2 * Complex.normSq (Z ω) + Complex.normSq (U1 ω)) μ :=
    (hZ.const_mul (a ^ 2)).add hU
  have hint2 : Integrable (fun ω => (2 * a) * (Z ω * star (U1 ω)).re) μ := hZU.const_mul (2 * a)
  refine ⟨hint1.add hint2, ?_⟩
  rw [integral_add hint1 hint2, integral_add (hZ.const_mul (a ^ 2)) hU,
    integral_const_mul, integral_const_mul, hZU0]; ring

/-- Measure-theoretic derivation of the state second-moment formula
$\int \|x_n(\omega)\|^2\,d\mu = \mathrm{stateSecondMoment}\,a\,\mu_0\,\sigma_0^2\,\sigma_u^2\,n$. -/
theorem integral_normSq_stateSeq_eq_stateSecondMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {XInit : Ω → ℂ} {U : ℕ → Ω → ℂ} {a μ0 σ0Sq σuSq : ℝ} (ha : 1 - a ^ 2 ≠ 0)
    (hX_int : Integrable (fun ω => Complex.normSq (XInit ω)) μ)
    (hU_int : ∀ k, Integrable (fun ω => Complex.normSq (U k ω)) μ)
    (hXU_int : ∀ k, Integrable (fun ω => (XInit ω * star (U k ω)).re) μ)
    (hUU_int : ∀ j k, Integrable (fun ω => (U j ω * star (U k ω)).re) μ)
    (hX : ∫ ω, Complex.normSq (XInit ω) ∂μ = μ0 ^ 2 + σ0Sq)
    (hU : ∀ k, ∫ ω, Complex.normSq (U k ω) ∂μ = σuSq)
    (hXU_orth : ∀ k, ∫ ω, (XInit ω * star (U k ω)).re ∂μ = 0)
    (hUU_orth : ∀ j k, j ≠ k → ∫ ω, (U j ω * star (U k ω)).re ∂μ = 0) (n : ℕ) :
    ∫ ω, Complex.normSq (stateSeq a (XInit ω) (fun k => U k ω) n) ∂μ =
      stateSecondMoment a μ0 σ0Sq σuSq n := by
  have horth : ∀ m k, m < k →
      Integrable (fun ω => (stateSeq a (XInit ω) (fun j => U j ω) m * star (U k ω)).re) μ ∧
        ∫ ω, (stateSeq a (XInit ω) (fun j => U j ω) m * star (U k ω)).re ∂μ = 0 := by
    intro m; induction m with
    | zero =>
      intro k hk; simp only [stateSeq_zero]
      exact integrable_and_integral_re_add μ a (hXU_int k) (hUU_int 0 k)
        (hXU_orth k) (hUU_orth 0 k (ne_of_lt hk))
    | succ m ih =>
      intro k hk; obtain ⟨hint_m, horth_m⟩ := ih k (Nat.lt_of_succ_lt hk)
      simp only [stateSeq_succ]
      exact integrable_and_integral_re_add μ a hint_m (hUU_int (m + 1) k)
        horth_m (hUU_orth (m + 1) k (ne_of_lt hk))
  have hmain : ∀ m,
      Integrable (fun ω => Complex.normSq (stateSeq a (XInit ω) (fun k => U k ω) m)) μ ∧
        ∫ ω, Complex.normSq (stateSeq a (XInit ω) (fun k => U k ω) m) ∂μ =
          stateSecondMoment a μ0 σ0Sq σuSq m := by
    intro m; induction m with
    | zero =>
      obtain ⟨hint, hval⟩ := integrable_and_integral_normSq_add μ a hX_int (hU_int 0)
        (hXU_int 0) (hXU_orth 0)
      simp only [stateSeq_zero]; refine ⟨hint, ?_⟩
      rw [hval, hX, hU 0, stateSecondMoment_zero μ0 σ0Sq σuSq ha]
    | succ m ih =>
      obtain ⟨hint_m, hval_m⟩ := ih
      obtain ⟨hint_orth, hval_orth⟩ := horth m (m + 1) (Nat.lt_succ_self m)
      obtain ⟨hint, hval⟩ := integrable_and_integral_normSq_add μ a hint_m (hU_int (m + 1))
        hint_orth hval_orth
      simp only [stateSeq_succ]; refine ⟨hint, ?_⟩
      rw [hval, hval_m, hU (m + 1), stateSecondMoment_succ μ0 σ0Sq σuSq m ha]
  exact (hmain n).2

/-- Convergence $\mathbb{E}\{|x(n)|^2\} \to \sigma^2$ as $n \to \infty$. -/
theorem tendsto_stateSecondMoment_atTop {a : ℝ} (μ0 σ0Sq σuSq : ℝ) (ha : |a| < 1) :
    Tendsto (stateSecondMoment a μ0 σ0Sq σuSq) atTop (nhds (stationaryStateVar a σuSq)) := by
  unfold stateSecondMoment
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hpow : Tendsto (fun n : ℕ => a ^ (2 * n + 2)) atTop (nhds 0) := by
    have hcongr : (fun n : ℕ => a ^ (2 * n + 2)) = fun n : ℕ => (a ^ 2) ^ (n + 1) := by
      ext n; rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring]
    rw [hcongr]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a) ha2).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ =>
      a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) +
        stationaryStateVar a σuSq * (1 - a ^ (2 * n + 2))) atTop
      (nhds (0 * (μ0 ^ 2 + σ0Sq) + stationaryStateVar a σuSq * (1 - 0))) :=
    (hpow.mul_const (μ0 ^ 2 + σ0Sq)).add
      ((tendsto_const_nhds.sub hpow).const_mul (stationaryStateVar a σuSq))
  simpa only [zero_mul, sub_zero, mul_one, zero_add] using hlim

private theorem stateSecondMoment_succ_sub (a μ0 σ0Sq σuSq : ℝ) (n : ℕ) :
    stateSecondMoment a μ0 σ0Sq σuSq (n + 1) - stateSecondMoment a μ0 σ0Sq σuSq n =
      (a ^ 2) ^ (n + 1) * (1 - a ^ 2) * (stationaryStateVar a σuSq - (μ0 ^ 2 + σ0Sq)) := by
  unfold stateSecondMoment
  have hp1 : a ^ (2 * n + 2) = (a ^ 2) ^ (n + 1) := by
    rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring]
  have hp2 : a ^ (2 * (n + 1) + 2) = (a ^ 2) ^ (n + 1) * a ^ 2 := by
    rw [← pow_succ, ← pow_mul, show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by ring]
  rw [hp1, hp2]; ring

/-- When $\mu_0^2 + \sigma_0^2 \le \sigma^2$, $\mathbb{E}\{|x(n)|^2\}$ is monotone in $n$. -/
theorem stateSecondMoment_monotone_of_le {a μ0 σ0Sq σuSq : ℝ}
    (ha : |a| < 1) (hle : μ0 ^ 2 + σ0Sq ≤ stationaryStateVar a σuSq) :
    Monotone (stateSecondMoment a μ0 σ0Sq σuSq) := by
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  refine monotone_nat_of_le_succ fun n => ?_
  have hdiff := stateSecondMoment_succ_sub a μ0 σ0Sq σuSq n
  have hnn : 0 ≤ (a ^ 2) ^ (n + 1) * (1 - a ^ 2) *
      (stationaryStateVar a σuSq - (μ0 ^ 2 + σ0Sq)) :=
    mul_nonneg (mul_nonneg (pow_nonneg (sq_nonneg a) (n + 1)) (sub_nonneg.mpr (le_of_lt ha2)))
      (sub_nonneg.mpr hle)
  linarith

/-- When $\sigma^2 \le \mu_0^2 + \sigma_0^2$, $\mathbb{E}\{|x(n)|^2\}$ is antitone in $n$. -/
theorem stateSecondMoment_antitone_of_ge {a μ0 σ0Sq σuSq : ℝ}
    (ha : |a| < 1) (hge : stationaryStateVar a σuSq ≤ μ0 ^ 2 + σ0Sq) :
    Antitone (stateSecondMoment a μ0 σ0Sq σuSq) := by
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  refine antitone_nat_of_succ_le fun n => ?_
  have hdiff := stateSecondMoment_succ_sub a μ0 σ0Sq σuSq n
  have hnp : (a ^ 2) ^ (n + 1) * (1 - a ^ 2) *
      (stationaryStateVar a σuSq - (μ0 ^ 2 + σ0Sq)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (pow_nonneg (sq_nonneg a) (n + 1)) (sub_nonneg.mpr (le_of_lt ha2)))
      (sub_nonpos.mpr hge)
  linarith

/-! ### Section 2: Average Harvested Energy, Asymptotic Limit, and Tradeoff -/

/-- Average harvested energy $\mathcal{E}(n) = \zeta (1 - \rho) |h|^2 \mathbb{E}\{|x(n)|^2\}$. -/
noncomputable def staticHarvestedEnergy (ζ ρ hNormSq a μ0 σ0Sq σuSq : ℝ) (n : ℕ) : ℝ :=
  ζ * (1 - ρ) * hNormSq * stateSecondMoment a μ0 σ0Sq σuSq n
theorem staticHarvestedEnergy_def (ζ ρ hNormSq a μ0 σ0Sq σuSq : ℝ) (n : ℕ) :
    staticHarvestedEnergy ζ ρ hNormSq a μ0 σ0Sq σuSq n =
      ζ * (1 - ρ) * hNormSq * stateSecondMoment a μ0 σ0Sq σuSq n := by rfl
@[simp, grind =] theorem staticHarvestedEnergy_apply (ζ ρ hNormSq a μ0 σ0Sq σuSq : ℝ) (n : ℕ) :
    staticHarvestedEnergy ζ ρ hNormSq a μ0 σ0Sq σuSq n =
      ζ * (1 - ρ) * hNormSq * stateSecondMoment a μ0 σ0Sq σuSq n := by rfl

/-- Measure-theoretic expectation identity
$\zeta \int \|\sqrt{1 - \rho}\,h x_n(\omega)\|^2\,d\mu = \mathcal{E}(n)$. -/
theorem integral_harvestSignalComponent_eq_staticHarvestedEnergy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {XInit : Ω → ℂ} {U : ℕ → Ω → ℂ} {ζ ρ a μ0 σ0Sq σuSq : ℝ} (h : ℂ)
    (hρ1 : ρ ≤ 1) (ha : 1 - a ^ 2 ≠ 0)
    (hX_int : Integrable (fun ω => Complex.normSq (XInit ω)) μ)
    (hU_int : ∀ k, Integrable (fun ω => Complex.normSq (U k ω)) μ)
    (hXU_int : ∀ k, Integrable (fun ω => (XInit ω * star (U k ω)).re) μ)
    (hUU_int : ∀ j k, Integrable (fun ω => (U j ω * star (U k ω)).re) μ)
    (hX : ∫ ω, Complex.normSq (XInit ω) ∂μ = μ0 ^ 2 + σ0Sq)
    (hU : ∀ k, ∫ ω, Complex.normSq (U k ω) ∂μ = σuSq)
    (hXU_orth : ∀ k, ∫ ω, (XInit ω * star (U k ω)).re ∂μ = 0)
    (hUU_orth : ∀ j k, j ≠ k → ∫ ω, (U j ω * star (U k ω)).re ∂μ = 0) (n : ℕ) :
    ζ * (∫ ω, Complex.normSq
          (harvestSignalComponent ρ h (stateSeq a (XInit ω) (fun k => U k ω)) n) ∂μ) =
      staticHarvestedEnergy ζ ρ (Complex.normSq h) a μ0 σ0Sq σuSq n := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hcongr : (fun ω => Complex.normSq
      (harvestSignalComponent ρ h (stateSeq a (XInit ω) (fun k => U k ω)) n)) =
    fun ω => ((1 - ρ) * Complex.normSq h) *
      Complex.normSq (stateSeq a (XInit ω) (fun k => U k ω) n) := by
    ext ω
    simp only [harvestSignalComponent_apply, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt h1ρ]
  rw [hcongr, integral_const_mul,
    integral_normSq_stateSeq_eq_stateSecondMoment μ ha hX_int hU_int hXU_int hUU_int
      hX hU hXU_orth hUU_orth n]; unfold staticHarvestedEnergy; ring

/-- Asymptotic average harvested energy $\mathcal{E}(\infty) =
\zeta \frac{(1 - \rho) |h|^2 \sigma_u^2}{1 - a^2}$. -/
noncomputable def staticAsympHarvestedEnergy (ζ ρ hNormSq a σuSq : ℝ) : ℝ :=
  ζ * ((1 - ρ) * hNormSq * σuSq / (1 - a ^ 2))
theorem staticAsympHarvestedEnergy_def (ζ ρ hNormSq a σuSq : ℝ) :
    staticAsympHarvestedEnergy ζ ρ hNormSq a σuSq =
      ζ * ((1 - ρ) * hNormSq * σuSq / (1 - a ^ 2)) := by rfl
@[simp, grind =] theorem staticAsympHarvestedEnergy_apply (ζ ρ hNormSq a σuSq : ℝ) :
    staticAsympHarvestedEnergy ζ ρ hNormSq a σuSq =
      ζ * ((1 - ρ) * hNormSq * σuSq / (1 - a ^ 2)) := by rfl

/-- Convergence $\mathcal{E}(n) \to \mathcal{E}(\infty)$ as $n \to \infty$. -/
theorem tendsto_staticHarvestedEnergy_atTop
    {a : ℝ} (ζ ρ hNormSq μ0 σ0Sq σuSq : ℝ) (ha : |a| < 1) :
    Tendsto (staticHarvestedEnergy ζ ρ hNormSq a μ0 σ0Sq σuSq) atTop
      (nhds (staticAsympHarvestedEnergy ζ ρ hNormSq a σuSq)) := by
  have hlim :=
    (tendsto_stateSecondMoment_atTop μ0 σ0Sq σuSq ha).const_mul (ζ * (1 - ρ) * hNormSq)
  have heq : ζ * (1 - ρ) * hNormSq * stationaryStateVar a σuSq =
      staticAsympHarvestedEnergy ζ ρ hNormSq a σuSq := by
    unfold stationaryStateVar staticAsympHarvestedEnergy; ring
  rwa [← heq]

/-- For $\rho = 0$, $\mathcal{E}(\infty) = \zeta |h|^2 M(\infty)$. -/
theorem staticAsympHarvestedEnergy_zero_rho_eq_mul_asympMmse
    {ζ hNormSq a σuSq σeSq : ℝ} (ha : |a| < 1) (hσe : 0 < σeSq) :
    staticAsympHarvestedEnergy ζ 0 hNormSq a σuSq =
      ζ * hNormSq * asympMmse 0 hNormSq a σuSq σeSq := by
  rw [asympMmse_zero_rho ha hσe]; unfold staticAsympHarvestedEnergy; ring

/-- $\mathcal{E}(n)$ is antitone in the power-splitting factor $\rho$. -/
theorem staticHarvestedEnergy_antitone_rho
    {ζ hNormSq a μ0 σ0Sq σuSq : ℝ} (n : ℕ)
    (hζ : 0 ≤ ζ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) :
    Antitone (fun ρ => staticHarvestedEnergy ζ ρ hNormSq a μ0 σ0Sq σuSq n) := by
  intro ρ1 ρ2 hρ; unfold staticHarvestedEnergy
  have h3 : ζ * (1 - ρ2) * hNormSq ≤ ζ * (1 - ρ1) * hNormSq :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hρ 1) hζ) hh
  exact mul_le_mul_of_nonneg_right h3 (stateSecondMoment_nonneg ha hσ0 hσu n)

/-- $\mathcal{E}(\infty)$ is antitone in the power-splitting factor $\rho$. -/
theorem staticAsympHarvestedEnergy_antitone_rho
    {ζ hNormSq a σuSq : ℝ}
    (hζ : 0 ≤ ζ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 ≤ σuSq) :
    Antitone (fun ρ => staticAsympHarvestedEnergy ζ ρ hNormSq a σuSq) := by
  intro ρ1 ρ2 hρ; unfold staticAsympHarvestedEnergy
  have ha2 : 0 < 1 - a ^ 2 := by
    have : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    linarith
  have h2 : (1 - ρ2) * hNormSq * σuSq ≤ (1 - ρ1) * hNormSq * σuSq :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hρ 1) hh) hσu
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (le_of_lt ha2)) hζ

/-- When $\mu_0^2 + \sigma_0^2 \le \sigma^2$, the average harvested energy $\mathcal{E}(n)$ is
monotone in $n$. -/
theorem staticHarvestedEnergy_monotone_of_le
    {ζ ρ hNormSq a μ0 σ0Sq σuSq : ℝ}
    (hζ : 0 ≤ ζ) (hρ1 : ρ ≤ 1) (hh : 0 ≤ hNormSq) (ha : |a| < 1)
    (hle : μ0 ^ 2 + σ0Sq ≤ stationaryStateVar a σuSq) :
    Monotone (staticHarvestedEnergy ζ ρ hNormSq a μ0 σ0Sq σuSq) := by
  intro n1 n2 hn; unfold staticHarvestedEnergy
  have hc : 0 ≤ ζ * (1 - ρ) * hNormSq :=
    mul_nonneg (mul_nonneg hζ (sub_nonneg.mpr hρ1)) hh
  exact mul_le_mul_of_nonneg_left (stateSecondMoment_monotone_of_le ha hle hn) hc

/-- When $\sigma^2 \le \mu_0^2 + \sigma_0^2$, the average harvested energy $\mathcal{E}(n)$ is
antitone in $n$. -/
theorem staticHarvestedEnergy_antitone_of_ge
    {ζ ρ hNormSq a μ0 σ0Sq σuSq : ℝ}
    (hζ : 0 ≤ ζ) (hρ1 : ρ ≤ 1) (hh : 0 ≤ hNormSq) (ha : |a| < 1)
    (hge : stationaryStateVar a σuSq ≤ μ0 ^ 2 + σ0Sq) :
    Antitone (staticHarvestedEnergy ζ ρ hNormSq a μ0 σ0Sq σuSq) := by
  intro n1 n2 hn; unfold staticHarvestedEnergy
  have hc : 0 ≤ ζ * (1 - ρ) * hNormSq :=
    mul_nonneg (mul_nonneg hζ (sub_nonneg.mpr hρ1)) hh
  exact mul_le_mul_of_nonneg_left (stateSecondMoment_antitone_of_ge ha hge hn) hc

end Papers.arxiv_2110_13458
