module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic J. N. Jorgensen, Steven G.
   Johnson, "Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event
   Detection, with Application to Single-Photon Lidar", arXiv:2605.23210 (v1),
   https://arxiv.org/abs/2605.23210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Wrapped-Gaussian Lidar Pulse Shape

Formalizes the wrapped-Gaussian pulse shape of Section 5.4 of Jorgensen and Johnson
(`arXiv:2605.23210v1`, `main.tex` L847–855, `eq:wrapped_gaussian`):

* `wrappedGaussianPulse` (`eq:wrapped_gaussian`): period-`K` wrapping of the centered Gaussian
  density `φ_σ(z) = (√(2π) σ)⁻¹ exp(-z² / (2σ²))`.
* `gaussianPDFReal_zero_sq_eq`: closed form matching `φ_σ(z)`.
* `summable_wrappedGaussianPulse`: absolute summability of the wrapped Gaussian series.
* `wrappedGaussianPulse_nonneg`, `wrappedGaussianPulse_pos`, `wrappedGaussianPulse_periodic`:
  positivity and `K`-periodicity.
* `contDiff_wrappedGaussianPulse`: `C³` regularity via uniform compact derivative bounds.
* `integral_wrappedGaussianPulse_eq_one`: unit normalization `∫ x in 0..K, f(x) = 1`.

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.

## Formalization notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Definition & Gaussian Density Formula (`eq:wrapped_gaussian`) -/

/-- The period-`K` wrapped-Gaussian pulse shape with width `σ`,
`f(x) = ∑_{ℓ ∈ ℤ} φ_σ(x + ℓ K)` (`eq:wrapped_gaussian`, `main.tex` L847–855). -/
def wrappedGaussianPulse (K σ x : ℝ) : ℝ :=
  ∑' ℓ : ℤ, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K)

/-- Definitional unfolding of `wrappedGaussianPulse` as a function of `x`. -/
theorem wrappedGaussianPulse_def (K σ : ℝ) :
    wrappedGaussianPulse K σ =
      fun x ↦ ∑' ℓ : ℤ, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K) := by
  rfl

/-- Pointwise evaluation of `wrappedGaussianPulse`. -/
theorem wrappedGaussianPulse_apply (K σ x : ℝ) :
    wrappedGaussianPulse K σ x =
      ∑' ℓ : ℤ, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K) := by
  rfl

/-- Closed form of the centered Gaussian density `φ_σ(z) = (√(2π) σ)⁻¹ exp(-z² / (2σ²))`
for `0 < σ`. -/
theorem gaussianPDFReal_zero_sq_eq {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ z =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-z ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussianPDFReal
  change (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * σ ^ 2)) = _
  rw [sub_zero, show 2 * Real.pi * σ ^ 2 = (2 * Real.pi) * σ ^ 2 by ring,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]

/-! ### 2. Tail Decay, Compact Uniform Bounds & Summability -/

/-- Cubic exponential decay `exp(-u) ≤ 6 / u³` for `u > 0`. -/
private lemma exp_neg_le_six_div_cube {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 6 / u ^ 3 := by
  have hsum : ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu.le 4
  have hterm : u ^ 3 / 6 ≤ Real.exp u := by
    have h4 : ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) =
        1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith [sq_nonneg u]
  have hpos : 0 < u ^ 3 / 6 := by positivity
  rw [Real.exp_neg, show 6 / u ^ 3 = (u ^ 3 / 6)⁻¹ by field_simp]
  exact inv_anti₀ hpos hterm

/-- Uniform cubic decay `|z|^j φ_σ(z) ≤ C / |z|³` for `j ≤ 3` and `1 ≤ |z|`. -/
private lemma pow_abs_mul_gaussianPDFReal_le {σ : ℝ} (hσ : 0 < σ) {j : ℕ} (hj : j ≤ 3)
    {z : ℝ} (hz : 1 ≤ |z|) :
    |z| ^ j * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ z ≤
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (48 * σ ^ 6) / |z| ^ 3 := by
  rw [gaussianPDFReal_zero_sq_eq hσ]
  have hz_pos : 0 < |z| := lt_of_lt_of_le zero_lt_one hz
  have hu_pos : 0 < z ^ 2 / (2 * σ ^ 2) := by
    have hz2 : 0 < z ^ 2 := by nlinarith [sq_abs z]
    positivity
  have hexp : Real.exp (-z ^ 2 / (2 * σ ^ 2)) ≤ 48 * σ ^ 6 / |z| ^ 6 := by
    rw [show -z ^ 2 / (2 * σ ^ 2) = -(z ^ 2 / (2 * σ ^ 2)) by ring]
    refine (exp_neg_le_six_div_cube hu_pos).trans_eq ?_
    have hz6 : |z| ^ 6 = (z ^ 2) ^ 3 := by
      rw [← sq_abs z]
      ring
    rw [hz6]
    field_simp
    ring
  have hpow : |z| ^ j ≤ |z| ^ 3 := pow_le_pow_right₀ hz hj
  have hc_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by positivity
  calc
    |z| ^ j * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-z ^ 2 / (2 * σ ^ 2)))
        ≤ |z| ^ 3 * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * (48 * σ ^ 6 / |z| ^ 6)) := by
          gcongr
    _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (48 * σ ^ 6) / |z| ^ 3 := by
          have hz0 : |z| ≠ 0 := hz_pos.ne'
          field_simp

/-- Summability of `1 / |ℓ|³` over `ℤ`. -/
private lemma summable_inv_abs_int_cube : Summable (fun ℓ : ℤ ↦ (1 : ℝ) / |(ℓ : ℝ)| ^ 3) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  constructor
  · exact hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · exact hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- On any unit ball `Metric.ball x₀ 1`, `(x + ℓ K)^j φ_σ(x + ℓ K)` (`j ≤ 3`) admits a
uniform summable bound over `ℓ ∈ ℤ`. -/
private lemma exists_summable_bound_pow_mul_gaussianPDFReal {K σ : ℝ} (hK : 0 < K)
    (hσ : 0 < σ) (x₀ : ℝ) {j : ℕ} (hj : j ≤ 3) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ ℓ : ℤ, ∀ x ∈ Metric.ball x₀ 1,
        ‖(x + (ℓ : ℝ) * K) ^ j *
          gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K)‖ ≤ u ℓ := by
  set R : ℝ := |x₀| + 1
  set M : ℝ := max (2 * R) 2
  set C : ℝ := (Real.sqrt (2 * Real.pi) * σ)⁻¹ * (48 * σ ^ 6)
  let base : ℤ → ℝ := fun ℓ ↦ (8 * C / K ^ 3) * (1 / |(ℓ : ℝ)| ^ 3)
  let u : ℤ → ℝ := fun ℓ ↦
    if M ≤ |(ℓ : ℝ)| * K then base ℓ
    else (R + |(ℓ : ℝ)| * K) ^ j * (Real.sqrt (2 * Real.pi) * σ)⁻¹
  refine ⟨u, ?_, ?_⟩
  · have hbase : Summable base := summable_inv_abs_int_cube.mul_left (8 * C / K ^ 3)
    set N : ℕ := Nat.ceil (M / K)
    have hdiff : Summable (fun ℓ ↦ u ℓ - base ℓ) := by
      refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun ℓ hℓ ↦ ?_
      have hge : M ≤ |(ℓ : ℝ)| * K := by
        by_contra hlt
        have hlt' : |(ℓ : ℝ)| * K < M := not_le.mp hlt
        have habs : |(ℓ : ℝ)| ≤ (N : ℝ) :=
          ((lt_div_iff₀ hK).mpr hlt').le.trans (Nat.le_ceil (M / K))
        have hbounds : -(N : ℝ) ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ (N : ℝ) := abs_le.mp habs
        exact hℓ (Finset.mem_Icc.mpr ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩)
      simp [u, hge]
    exact (hbase.add hdiff).congr fun ℓ ↦ by ring
  · intro ℓ x hx
    have hxR : |x| ≤ R := by
      have hdist : |x - x₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
      have htri : |x| ≤ |x - x₀| + |x₀| := by
        simpa [sub_add_cancel] using abs_add_le (x - x₀) x₀
      linarith
    have hnorm :
        ‖(x + (ℓ : ℝ) * K) ^ j *
            gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K)‖ =
          |x + (ℓ : ℝ) * K| ^ j *
            gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K) := by
      have hnn : 0 ≤ gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K) :=
        gaussianPDFReal_nonneg 0 ⟨σ ^ 2, sq_nonneg σ⟩ _
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
    rw [hnorm]
    by_cases hM : M ≤ |(ℓ : ℝ)| * K
    · simp only [u, hM, ↓reduceIte, base]
      have h2R : 2 * R ≤ |(ℓ : ℝ)| * K := (le_max_left _ _).trans hM
      have h2 : 2 ≤ |(ℓ : ℝ)| * K := (le_max_right _ _).trans hM
      have hlower : |(ℓ : ℝ)| * K / 2 ≤ |x + (ℓ : ℝ) * K| := by
        have hrev : |(ℓ : ℝ) * K| - |x| ≤ |x + (ℓ : ℝ) * K| := by
          have := abs_sub_abs_le_abs_add ((ℓ : ℝ) * K) x
          rw [add_comm] at this
          exact this
        rw [abs_mul, abs_of_pos hK] at hrev
        linarith
      have hz1 : 1 ≤ |x + (ℓ : ℝ) * K| := by linarith
      have hdec := pow_abs_mul_gaussianPDFReal_le hσ hj hz1
      refine hdec.trans ?_
      have hC_nonneg : 0 ≤ C := by positivity
      have hpos_half : 0 < |(ℓ : ℝ)| * K / 2 := by linarith
      have hℓ_ne : |(ℓ : ℝ)| ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        linarith
      calc
        C / |x + (ℓ : ℝ) * K| ^ 3 ≤ C / (|(ℓ : ℝ)| * K / 2) ^ 3 := by gcongr
        _ = (8 * C / K ^ 3) * (1 / |(ℓ : ℝ)| ^ 3) := by
          field_simp
          ring
    · simp only [u, hM, ↓reduceIte]
      rw [gaussianPDFReal_zero_sq_eq hσ]
      have hexp1 : Real.exp (-(x + (ℓ : ℝ) * K) ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hsq : 0 ≤ (x + (ℓ : ℝ) * K) ^ 2 := sq_nonneg _
        have hden : 0 < 2 * σ ^ 2 := by positivity
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) hden.le
      have habs_le : |x + (ℓ : ℝ) * K| ≤ R + |(ℓ : ℝ)| * K := by
        calc
          |x + (ℓ : ℝ) * K| ≤ |x| + |(ℓ : ℝ) * K| := abs_add_le _ _
          _ = |x| + |(ℓ : ℝ)| * K := by rw [abs_mul, abs_of_pos hK]
          _ ≤ R + |(ℓ : ℝ)| * K := by linarith
      have hpow_le : |x + (ℓ : ℝ) * K| ^ j ≤ (R + |(ℓ : ℝ)| * K) ^ j :=
        pow_le_pow_left₀ (abs_nonneg _) habs_le j
      have hc_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by positivity
      calc
        |x + (ℓ : ℝ) * K| ^ j *
            ((Real.sqrt (2 * Real.pi) * σ)⁻¹ *
              Real.exp (-(x + (ℓ : ℝ) * K) ^ 2 / (2 * σ ^ 2)))
            ≤ (R + |(ℓ : ℝ)| * K) ^ j * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * 1) := by
              gcongr
        _ = (R + |(ℓ : ℝ)| * K) ^ j * (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by ring

/-- For `0 < K` and `0 < σ`, the wrapped-Gaussian series is summable at every `x ∈ ℝ`. -/
theorem summable_wrappedGaussianPulse {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (x : ℝ) :
    Summable (fun ℓ : ℤ ↦ gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K)) := by
  obtain ⟨u, hu, hbound⟩ :=
    exists_summable_bound_pow_mul_gaussianPDFReal hK hσ x (j := 0) (by decide)
  refine Summable.of_norm_bounded hu fun ℓ ↦ ?_
  simpa using hbound ℓ x (Metric.mem_ball_self zero_lt_one)

/-! ### 3. Positivity & Periodicity -/

/-- The wrapped-Gaussian pulse is everywhere nonnegative. -/
theorem wrappedGaussianPulse_nonneg (K σ x : ℝ) : 0 ≤ wrappedGaussianPulse K σ x :=
  tsum_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _

/-- For `0 < K` and `0 < σ`, the wrapped-Gaussian pulse is strictly positive everywhere. -/
theorem wrappedGaussianPulse_pos {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (x : ℝ) :
    0 < wrappedGaussianPulse K σ x := by
  have hsum := summable_wrappedGaussianPulse hK hσ x
  have h0 : 0 < gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + ((0 : ℤ) : ℝ) * K) := by
    rw [gaussianPDFReal_zero_sq_eq hσ]
    positivity
  exact h0.trans_le (hsum.le_tsum (0 : ℤ) fun ℓ _ ↦ gaussianPDFReal_nonneg _ _ _)

/-- The wrapped-Gaussian pulse is periodic with period `K`. -/
theorem wrappedGaussianPulse_periodic (K σ : ℝ) :
    Function.Periodic (wrappedGaussianPulse K σ) K := by
  intro x
  rw [wrappedGaussianPulse_apply, wrappedGaussianPulse_apply]
  have hshift := Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
    (fun ℓ : ℤ ↦ gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (x + (ℓ : ℝ) * K))
  refine (tsum_congr fun ℓ ↦ ?_).trans hshift
  congr 1
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring

/-! ### 4. Regularity (`ContDiff ℝ 3`) -/

/-- First derivative of `z ↦ φ_σ(z)` for `v = σ²`. -/
private lemma hasDerivAt_gauss0 (σ z : ℝ) :
    HasDerivAt (fun x ↦ gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x)
      (-(z / σ ^ 2) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ z) z := by
  have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ z
  change HasDerivAt (fun x ↦ gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x)
    (-(z - 0) / σ ^ 2 * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ z) z at h
  simpa [sub_zero, neg_div] using h

/-- Second derivative formula for `z ↦ φ_σ(z)`. -/
private lemma hasDerivAt_gauss1 {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    HasDerivAt
      (fun x ↦ -(x / σ ^ 2) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x)
      ((z ^ 2 / σ ^ 4 - 1 / σ ^ 2) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ z) z := by
  have h1 : HasDerivAt (fun x ↦ -(x / σ ^ 2)) (-(1 / σ ^ 2)) z := by
    simpa using ((hasDerivAt_id z).div_const (σ ^ 2)).fun_neg
  have h2 := hasDerivAt_gauss0 σ z
  convert h1.mul h2 using 1
  have hv : σ ≠ 0 := hσ.ne'
  field_simp
  ring

/-- Third derivative formula for `z ↦ φ_σ(z)`. -/
private lemma hasDerivAt_gauss2 {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    HasDerivAt
      (fun x ↦ (x ^ 2 / σ ^ 4 - 1 / σ ^ 2) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x)
      ((-z ^ 3 / σ ^ 6 + 3 * z / σ ^ 4) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ z) z := by
  have h1 : HasDerivAt (fun x ↦ x ^ 2 / σ ^ 4 - 1 / σ ^ 2) (2 * z / σ ^ 4) z := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by
      simpa [pow_one] using hasDerivAt_pow 2 z
    simpa using (hsq.div_const (σ ^ 4)).sub_const (1 / σ ^ 2)
  have h2 := hasDerivAt_gauss0 σ z
  convert h1.mul h2 using 1
  have hv : σ ≠ 0 := hσ.ne'
  field_simp
  ring

/-- Helper: three successive derivatives with continuous third derivative on an open set `s`
imply `ContDiffOn ℝ 3 f₀ s`. -/
private lemma contDiffOn_three_of_hasDerivAt {s : Set ℝ} (hs : IsOpen s)
    {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h01 : ∀ x ∈ s, HasDerivAt f₀ (f₁ x) x)
    (h12 : ∀ x ∈ s, HasDerivAt f₁ (f₂ x) x)
    (h23 : ∀ x ∈ s, HasDerivAt f₂ (f₃ x) x)
    (h3 : ContinuousOn f₃ s) : ContDiffOn ℝ 3 f₀ s := by
  have hc3 : ContDiffOn ℝ (0 : ℕ) f₃ s := contDiffOn_zero.mpr h3
  have hc2 : ContDiffOn ℝ (1 : ℕ) f₂ s := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx ↦ (h23 x hx).differentiableAt.differentiableWithinAt,
      by simp, hc3.congr fun x hx ↦ (h23 x hx).deriv⟩
  have hc1 : ContDiffOn ℝ (2 : ℕ) f₁ s := by
    rw [show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx ↦ (h12 x hx).differentiableAt.differentiableWithinAt,
      by simp, hc2.congr fun x hx ↦ (h12 x hx).deriv⟩
  rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨fun x hx ↦ (h01 x hx).differentiableAt.differentiableWithinAt,
    by simp, hc1.congr fun x hx ↦ (h01 x hx).deriv⟩

/-- For `0 < K` and `0 < σ`, the wrapped-Gaussian pulse is `C³` on `ℝ`. -/
theorem contDiff_wrappedGaussianPulse {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    ContDiff ℝ 3 (wrappedGaussianPulse K σ) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  set s : Set ℝ := Metric.ball x₀ 1
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_conn : IsPreconnected s := (convex_ball x₀ 1).isPreconnected
  have hx₀ : x₀ ∈ s := Metric.mem_ball_self zero_lt_one
  let φ : ℝ → ℝ := gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let g₀ : ℤ → ℝ → ℝ := fun ℓ x ↦ φ (x + (ℓ : ℝ) * K)
  let g₁ : ℤ → ℝ → ℝ := fun ℓ x ↦ -((x + (ℓ : ℝ) * K) / σ ^ 2) * φ (x + (ℓ : ℝ) * K)
  let g₂ : ℤ → ℝ → ℝ := fun ℓ x ↦
    ((x + (ℓ : ℝ) * K) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * φ (x + (ℓ : ℝ) * K)
  let g₃ : ℤ → ℝ → ℝ := fun ℓ x ↦
    (-(x + (ℓ : ℝ) * K) ^ 3 / σ ^ 6 + 3 * (x + (ℓ : ℝ) * K) / σ ^ 4) * φ (x + (ℓ : ℝ) * K)
  obtain ⟨u₀, hu₀, hb₀⟩ :=
    exists_summable_bound_pow_mul_gaussianPDFReal hK hσ x₀ (j := 0) (by decide)
  obtain ⟨u₁, hu₁, hb₁⟩ :=
    exists_summable_bound_pow_mul_gaussianPDFReal hK hσ x₀ (j := 1) (by decide)
  obtain ⟨u₂, hu₂, hb₂⟩ :=
    exists_summable_bound_pow_mul_gaussianPDFReal hK hσ x₀ (j := 2) (by decide)
  obtain ⟨u₃, hu₃, hb₃⟩ :=
    exists_summable_bound_pow_mul_gaussianPDFReal hK hσ x₀ (j := 3) (by decide)
  let v₁ : ℤ → ℝ := fun ℓ ↦ (σ ^ 2)⁻¹ * u₁ ℓ
  let v₂ : ℤ → ℝ := fun ℓ ↦ (σ ^ 4)⁻¹ * u₂ ℓ + (σ ^ 2)⁻¹ * u₀ ℓ
  let v₃ : ℤ → ℝ := fun ℓ ↦ (σ ^ 6)⁻¹ * u₃ ℓ + 3 * (σ ^ 4)⁻¹ * u₁ ℓ
  have hv₁ : Summable v₁ := hu₁.mul_left _
  have hv₂ : Summable v₂ := (hu₂.mul_left _).add (hu₀.mul_left _)
  have hv₃ : Summable v₃ := (hu₃.mul_left _).add (hu₁.mul_left _)
  have hbv₁ : ∀ ℓ : ℤ, ∀ x ∈ s, ‖g₁ ℓ x‖ ≤ v₁ ℓ := by
    intro ℓ x hx
    have h1 := hb₁ ℓ x hx
    simp only [pow_one] at h1
    calc
      ‖g₁ ℓ x‖ = (σ ^ 2)⁻¹ * ‖(x + (ℓ : ℝ) * K) * φ (x + (ℓ : ℝ) * K)‖ := by
        simp only [g₁, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
          abs_of_pos (by positivity : 0 < σ ^ 2)]
        ring
      _ ≤ (σ ^ 2)⁻¹ * u₁ ℓ := by gcongr
  have hbv₂ : ∀ ℓ : ℤ, ∀ x ∈ s, ‖g₂ ℓ x‖ ≤ v₂ ℓ := by
    intro ℓ x hx
    have h0 := hb₀ ℓ x hx
    have h2 := hb₂ ℓ x hx
    simp only [pow_zero, one_mul] at h0
    have hsplit : g₂ ℓ x =
        (σ ^ 4)⁻¹ * ((x + (ℓ : ℝ) * K) ^ 2 * φ (x + (ℓ : ℝ) * K)) -
        (σ ^ 2)⁻¹ * φ (x + (ℓ : ℝ) * K) := by
      simp only [g₂]
      ring
    rw [hsplit]
    calc
      ‖(σ ^ 4)⁻¹ * ((x + (ℓ : ℝ) * K) ^ 2 * φ (x + (ℓ : ℝ) * K)) -
          (σ ^ 2)⁻¹ * φ (x + (ℓ : ℝ) * K)‖
          ≤ ‖(σ ^ 4)⁻¹ * ((x + (ℓ : ℝ) * K) ^ 2 * φ (x + (ℓ : ℝ) * K))‖ +
            ‖(σ ^ 2)⁻¹ * φ (x + (ℓ : ℝ) * K)‖ := norm_sub_le _ _
      _ = (σ ^ 4)⁻¹ * ‖(x + (ℓ : ℝ) * K) ^ 2 * φ (x + (ℓ : ℝ) * K)‖ +
            (σ ^ 2)⁻¹ * ‖φ (x + (ℓ : ℝ) * K)‖ := by
          rw [norm_mul (σ ^ 4)⁻¹, norm_mul (σ ^ 2)⁻¹,
            Real.norm_of_nonneg (by positivity : 0 ≤ (σ ^ 4)⁻¹),
            Real.norm_of_nonneg (by positivity : 0 ≤ (σ ^ 2)⁻¹)]
      _ ≤ v₂ ℓ :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
            (mul_le_mul_of_nonneg_left h0 (by positivity))
  have hbv₃ : ∀ ℓ : ℤ, ∀ x ∈ s, ‖g₃ ℓ x‖ ≤ v₃ ℓ := by
    intro ℓ x hx
    have h1 := hb₁ ℓ x hx
    have h3 := hb₃ ℓ x hx
    simp only [pow_one] at h1
    have hsplit : g₃ ℓ x =
        -((σ ^ 6)⁻¹ * ((x + (ℓ : ℝ) * K) ^ 3 * φ (x + (ℓ : ℝ) * K))) +
        (3 * (σ ^ 4)⁻¹) * ((x + (ℓ : ℝ) * K) * φ (x + (ℓ : ℝ) * K)) := by
      simp only [g₃]
      ring
    rw [hsplit]
    calc
      ‖-((σ ^ 6)⁻¹ * ((x + (ℓ : ℝ) * K) ^ 3 * φ (x + (ℓ : ℝ) * K))) +
          (3 * (σ ^ 4)⁻¹) * ((x + (ℓ : ℝ) * K) * φ (x + (ℓ : ℝ) * K))‖
          ≤ ‖-((σ ^ 6)⁻¹ * ((x + (ℓ : ℝ) * K) ^ 3 * φ (x + (ℓ : ℝ) * K)))‖ +
            ‖(3 * (σ ^ 4)⁻¹) * ((x + (ℓ : ℝ) * K) * φ (x + (ℓ : ℝ) * K))‖ := norm_add_le _ _
      _ = (σ ^ 6)⁻¹ * ‖(x + (ℓ : ℝ) * K) ^ 3 * φ (x + (ℓ : ℝ) * K)‖ +
            (3 * (σ ^ 4)⁻¹) * ‖(x + (ℓ : ℝ) * K) * φ (x + (ℓ : ℝ) * K)‖ := by
          rw [norm_neg, norm_mul (σ ^ 6)⁻¹, norm_mul (3 * (σ ^ 4)⁻¹),
            Real.norm_of_nonneg (by positivity : 0 ≤ (σ ^ 6)⁻¹),
            Real.norm_of_nonneg (by positivity : 0 ≤ 3 * (σ ^ 4)⁻¹)]
      _ ≤ v₃ ℓ :=
          add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
            (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hd01 : ∀ ℓ : ℤ, ∀ x ∈ s, HasDerivAt (g₀ ℓ) (g₁ ℓ x) x := by
    intro ℓ x _
    have hshift : HasDerivAt (fun y : ℝ ↦ y + (ℓ : ℝ) * K) 1 x :=
      (hasDerivAt_id x).add_const ((ℓ : ℝ) * K)
    simpa [Function.comp_def, g₀, g₁, φ] using
      (hasDerivAt_gauss0 σ (x + (ℓ : ℝ) * K)).comp x hshift
  have hd12 : ∀ ℓ : ℤ, ∀ x ∈ s, HasDerivAt (g₁ ℓ) (g₂ ℓ x) x := by
    intro ℓ x _
    have hshift : HasDerivAt (fun y : ℝ ↦ y + (ℓ : ℝ) * K) 1 x :=
      (hasDerivAt_id x).add_const ((ℓ : ℝ) * K)
    simpa [Function.comp_def, g₁, g₂, φ] using
      (hasDerivAt_gauss1 hσ (x + (ℓ : ℝ) * K)).comp x hshift
  have hd23 : ∀ ℓ : ℤ, ∀ x ∈ s, HasDerivAt (g₂ ℓ) (g₃ ℓ x) x := by
    intro ℓ x _
    have hshift : HasDerivAt (fun y : ℝ ↦ y + (ℓ : ℝ) * K) 1 x :=
      (hasDerivAt_id x).add_const ((ℓ : ℝ) * K)
    simpa [Function.comp_def, g₂, g₃, φ] using
      (hasDerivAt_gauss2 hσ (x + (ℓ : ℝ) * K)).comp x hshift
  have hs0 : Summable (fun ℓ : ℤ ↦ g₀ ℓ x₀) := summable_wrappedGaussianPulse hK hσ x₀
  have hs1 : Summable (fun ℓ : ℤ ↦ g₁ ℓ x₀) :=
    Summable.of_norm_bounded hv₁ (fun ℓ ↦ hbv₁ ℓ x₀ hx₀)
  have hs2 : Summable (fun ℓ : ℤ ↦ g₂ ℓ x₀) :=
    Summable.of_norm_bounded hv₂ (fun ℓ ↦ hbv₂ ℓ x₀ hx₀)
  have hD01 : ∀ x ∈ s, HasDerivAt (wrappedGaussianPulse K σ) (∑' ℓ, g₁ ℓ x) x :=
    fun x hx ↦ hasDerivAt_tsum_of_isPreconnected hv₁ hs_open hs_conn hd01 hbv₁ hx₀ hs0 hx
  have hD12 : ∀ x ∈ s, HasDerivAt (fun y ↦ ∑' ℓ, g₁ ℓ y) (∑' ℓ, g₂ ℓ x) x :=
    fun x hx ↦ hasDerivAt_tsum_of_isPreconnected hv₂ hs_open hs_conn hd12 hbv₂ hx₀ hs1 hx
  have hD23 : ∀ x ∈ s, HasDerivAt (fun y ↦ ∑' ℓ, g₂ ℓ y) (∑' ℓ, g₃ ℓ x) x :=
    fun x hx ↦ hasDerivAt_tsum_of_isPreconnected hv₃ hs_open hs_conn hd23 hbv₃ hx₀ hs2 hx
  have hcont3 : ContinuousOn (fun y ↦ ∑' ℓ, g₃ ℓ y) s := by
    refine continuousOn_tsum (fun ℓ ↦ ?_) hv₃ hbv₃
    have hφ_cont : Continuous φ := by
      have hdiff : Differentiable ℝ φ := fun z ↦ (hasDerivAt_gauss0 σ z).differentiableAt
      exact hdiff.continuous
    refine Continuous.continuousOn ?_
    dsimp [g₃]
    fun_prop
  exact (contDiffOn_three_of_hasDerivAt hs_open hD01 hD12 hD23 hcont3).contDiffAt
    (hs_open.mem_nhds hx₀)

/-! ### 5. Normalization (`∫ x in 0..K, f(x) = 1`) -/

/-- The wrapped-Gaussian pulse integrates to `1` over a single period `[0, K]`. -/
theorem integral_wrappedGaussianPulse_eq_one {K σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) :
    ∫ x in (0 : ℝ)..K, wrappedGaussianPulse K σ x = 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg Subtype.val h
    nlinarith
  let φ : ℝ → ℝ := gaussianPDFReal 0 v
  let s : ℤ → Set ℝ := fun ℓ ↦ Set.Ioc ((ℓ : ℝ) * K) (((ℓ + 1 : ℤ) : ℝ) * K)
  have hm : ∀ ℓ : ℤ, MeasurableSet (s ℓ) := fun _ ↦ measurableSet_Ioc
  have hdisj : Pairwise (Disjoint on s) := by
    intro ℓ₁ ℓ₂ hne
    wlog hlt : ℓ₁ < ℓ₂ generalizing ℓ₁ ℓ₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    have hle : ((ℓ₁ + 1 : ℤ) : ℝ) * K ≤ (ℓ₂ : ℝ) * K := by
      have h1 : (ℓ₁ + 1 : ℤ) ≤ ℓ₂ := Int.add_one_le_iff.mpr hlt
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hK.le
    exact Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ not_lt_of_ge (hy₁.2.trans hle) hy₂.1
  have hunion : (⋃ ℓ : ℤ, s ℓ) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⌈y / K⌉ - 1, ?_⟩
    simp only [s, Set.mem_Ioc, sub_add_cancel, Int.cast_sub, Int.cast_one]
    constructor
    · have h1 : (⌈y / K⌉ : ℝ) - 1 < y / K := Int.ceil_lt_add_one (y / K) |> fun h ↦ by linarith
      exact (lt_div_iff₀ hK).mp h1
    · exact (div_le_iff₀ hK).mp (Int.le_ceil (y / K))
  have hfi : IntegrableOn φ (⋃ ℓ : ℤ, s ℓ) volume := by
    rw [hunion]
    exact integrableOn_univ.mpr (integrable_gaussianPDFReal 0 v)
  have hhasSum_s : HasSum (fun ℓ : ℤ ↦ ∫ y in s ℓ, φ y) 1 := by
    have h := hasSum_integral_iUnion hm hdisj hfi
    rw [hunion, setIntegral_univ, integral_gaussianPDFReal_eq_one (μ := 0) hv] at h
    exact h
  have hshift : ∀ ℓ : ℤ,
      ∫ x in Set.Ioc (0 : ℝ) K, φ (x + (ℓ : ℝ) * K) = ∫ y in s ℓ, φ y := by
    intro ℓ
    have hle : (ℓ : ℝ) * K ≤ ((ℓ + 1 : ℤ) : ℝ) * K := by
      simp only [Int.cast_add, Int.cast_one]
      nlinarith
    rw [← intervalIntegral.integral_of_le hK.le,
      intervalIntegral.integral_comp_add_right φ ((ℓ : ℝ) * K),
      zero_add, show K + (ℓ : ℝ) * K = ((ℓ + 1 : ℤ) : ℝ) * K by
        simp only [Int.cast_add, Int.cast_one]; ring,
      intervalIntegral.integral_of_le hle]
  have hhasSum : HasSum (fun ℓ : ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) K, φ (x + (ℓ : ℝ) * K)) 1 :=
    hhasSum_s.congr_fun fun ℓ ↦ hshift ℓ
  have hnorm_sum : Summable (fun ℓ : ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) K, ‖φ (x + (ℓ : ℝ) * K)‖) := by
    refine hhasSum.summable.congr fun ℓ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  have hint : ∀ ℓ : ℤ, Integrable (fun x ↦ φ (x + (ℓ : ℝ) * K))
      (volume.restrict (Set.Ioc (0 : ℝ) K)) :=
    fun ℓ ↦ ((integrable_gaussianPDFReal 0 v).comp_add_right ((ℓ : ℝ) * K)).integrableOn
  rw [intervalIntegral.integral_of_le hK.le]
  have hswap := integral_tsum_of_summable_integral_norm hint hnorm_sum
  simpa only [wrappedGaussianPulse_apply, v, φ, hhasSum.tsum_eq] using hswap.symm

end Papers.arxiv_2605_23210
