module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06386.SignalKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Continuity, Uniqueness, Goursat PDE, and Constant-Coefficient Series

This module continues the deterministic signal-kernel theory from Section 3 of `arXiv:2407.06386`:

1. **Continuity and uniqueness**: `continuousOn_riemannKernel`, `continuous_riemannKernel_zero`,
   and Gronwall-style uniqueness `pde_integral_eq_unique_on` / `pde_integral_eq_unique` for the
   two-parameter Goursat integral equation (Lemma `\ref{pde0}`(i)).
2. **Mixed-partial Goursat PDE**: first partial derivatives `hasDerivWithinAt_riemannKernel_snd`,
   `hasDerivWithinAt_riemannKernel_fst`, `hasDerivAt_riemannKernel_snd`,
   `hasDerivAt_riemannKernel_fst`, and the mixed-partial PDE `∂_t ∂_x y = h y` in
   `hasDerivWithinAt_derivWithin_riemannKernel`, `hasDerivAt_riemannKernel`, and
   `deriv_deriv_riemannKernel`.
3. **Constant-coefficient closed form**: `iteratedKernel_const_one` and the Bessel-type series
   representation `riemannKernel_eq_bessel_const_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2407_06386

section GoursatPDE

private def rect (ζ z : ℝ≥0 × ℝ≥0) : Set (ℝ × ℝ) :=
  Icc (ζ.1 : ℝ) (z.1 : ℝ) ×ˢ Icc (ζ.2 : ℝ) (z.2 : ℝ)

private def toNN (p : ℝ × ℝ) : ℝ≥0 × ℝ≥0 :=
  (p.1.toNNReal, p.2.toNNReal)

private lemma rect_measurableSet (ζ z : ℝ≥0 × ℝ≥0) : MeasurableSet (rect ζ z) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma measurable_toNN : Measurable toNN :=
  (continuous_real_toNNReal.prodMap continuous_real_toNNReal).measurable

private lemma toNN_mem_Icc {ζ z : ℝ≥0 × ℝ≥0} {p : ℝ × ℝ} (hp : p ∈ rect ζ z) :
    ζ ≤ toNN p ∧ toNN p ≤ z := by
  rcases hp with ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [toNN] using Real.toNNReal_mono hp1l
  · simpa [toNN] using Real.toNNReal_mono hp2l
  · simpa [toNN] using Real.toNNReal_mono hp1u
  · simpa [toNN] using Real.toNNReal_mono hp2u

private lemma coe_toNN_of_mem {ζ z : ℝ≥0 × ℝ≥0} {p : ℝ × ℝ} (hp : p ∈ rect ζ z) :
    ((toNN p).1 : ℝ) = p.1 ∧ ((toNN p).2 : ℝ) = p.2 := by
  rcases hp with ⟨⟨hp1l, _⟩, ⟨hp2l, _⟩⟩
  exact ⟨Real.coe_toNNReal _ (le_trans ζ.1.2 hp1l),
    Real.coe_toNNReal _ (le_trans ζ.2.2 hp2l)⟩

private lemma volume_rect_lt_top (ζ z : ℝ≥0 × ℝ≥0) : volume (rect ζ z) < ⊤ := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma setIntegral_Icc_sub_pow (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    ∫ u in Icc a b, (u - a) ^ n ∂volume = (b - a) ^ (n + 1) / (n + 1 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ n) a, sub_self, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma integrableOn_prod_sub_pow (ζ z : ℝ≥0 × ℝ≥0) (n : ℕ) (C : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ C * ((p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n)) (rect ζ z)
      volume := by
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
  exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    C * ((p.1 - ζ.1) ^ n * (p.2 - ζ.2) ^ n)).continuousOn

private lemma fact_le_fact_sq (n : ℕ) :
    (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  nlinarith

/-- Continuity of `riemannKernel F ζ` on `Icc ζ Z` for measurable `F` bounded on `Iic Z`. -/
theorem continuousOn_riemannKernel {F : ℝ≥0 × ℝ≥0 → ℝ} {ζ Z : ℝ≥0 × ℝ≥0} {M : ℝ}
    (hζZ : ζ ≤ Z) (hFm : Measurable F) (hFb : ∀ u ≤ Z, |F u| ≤ M) :
    ContinuousOn (riemannKernel F ζ) (Icc ζ Z) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (F Z)) (hFb Z le_rfl)
  let r : ℝ := M * ((Z.1 : ℝ) - ζ.1) * ((Z.2 : ℝ) - ζ.2)
  have hr : 0 ≤ r :=
    mul_nonneg (mul_nonneg hM (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζZ.1)))
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hζZ.2))
  have hK_sum : Summable (fun n : ℕ ↦
      M ^ (n + 1) * ((Z.1 : ℝ) - ζ.1) ^ n * ((Z.2 : ℝ) - ζ.2) ^ n /
        (Nat.factorial n : ℝ) ^ 2) := by
    have hrew : (fun n : ℕ ↦
        M ^ (n + 1) * ((Z.1 : ℝ) - ζ.1) ^ n * ((Z.2 : ℝ) - ζ.2) ^ n /
          (Nat.factorial n : ℝ) ^ 2) =
        fun n ↦ M * (r ^ n / (Nat.factorial n : ℝ) ^ 2) := by
      ext n; simp [r, mul_pow, pow_succ']; ring
    rw [hrew]
    refine Summable.mul_left M <| Summable.of_nonneg_of_le
      (fun n ↦ div_nonneg (pow_nonneg hr n) (by positivity)) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial r)
    exact div_le_div_of_nonneg_left (pow_nonneg hr n) (by positivity) (fact_le_fact_sq n)
  let K : ℝ := ∑' n : ℕ,
    M ^ (n + 1) * ((Z.1 : ℝ) - ζ.1) ^ n * ((Z.2 : ℝ) - ζ.2) ^ n /
      (Nat.factorial n : ℝ) ^ 2
  have hLip : ∀ z ∈ Icc ζ Z, ∀ w ∈ Icc ζ Z,
      |riemannKernel F ζ w - riemannKernel F ζ z| ≤
        K * (|(w.1 : ℝ) - z.1| * Z.2 + Z.1 * |(w.2 : ℝ) - z.2|) := by
    intro z hz w hw
    have hsz : Summable (fun n ↦ iteratedKernel F ζ n z) :=
      summable_iteratedKernel fun u hu ↦ hFb u (le_trans hu hz.2)
    have hsw : Summable (fun n ↦ iteratedKernel F ζ n w) :=
      summable_iteratedKernel fun u hu ↦ hFb u (le_trans hu hw.2)
    have hsub : Summable (fun n ↦ iteratedKernel F ζ n w - iteratedKernel F ζ n z) :=
      hsw.sub hsz
    have hnorm : Summable (fun n ↦ ‖iteratedKernel F ζ n w - iteratedKernel F ζ n z‖) :=
      ((summable_norm_iteratedKernel fun u hu ↦ hFb u (le_trans hu hw.2)).add
        (summable_norm_iteratedKernel fun u hu ↦ hFb u (le_trans hu hz.2))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ norm_sub_le _ _
    rw [riemannKernel_def, riemannKernel_def, ← hsw.tsum_sub hsz]
    rw [hsub.tsum_eq_zero_add, iteratedKernel_zero_of_le F hw.1,
      iteratedKernel_zero_of_le F hz.1, sub_self, zero_add]
    have hnorm1 : Summable (fun n ↦
        ‖iteratedKernel F ζ (n + 1) w - iteratedKernel F ζ (n + 1) z‖) :=
      (summable_nat_add_iff 1).mpr hnorm
    refine (norm_tsum_le_tsum_norm hnorm1).trans ?_
    rw [← tsum_mul_right]
    refine hnorm1.tsum_le_tsum (fun n ↦ ?_)
      (hK_sum.mul_right (|(w.1 : ℝ) - z.1| * Z.2 + Z.1 * |(w.2 : ℝ) - z.2|))
    rw [Real.norm_eq_abs]
    exact abs_iteratedKernel_sub_le hζZ hFm hFb n hw hz
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ≥0 × ℝ≥0 → ℝ :=
    fun w ↦ K * (|(w.1 : ℝ) - z.1| * Z.2 + Z.1 * |(w.2 : ℝ) - z.2|)
  refine squeeze_zero' (g := g) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun w hw ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hLip z hz w hw
  · have hlim : Tendsto g (𝓝 z) (𝓝 (g z)) :=
      (by fun_prop : Continuous g).continuousAt
    simp only [g, sub_self, abs_zero, zero_mul, mul_zero, add_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

/-- Global continuity of `riemannKernel F (0, 0)` when `F` is continuous. -/
theorem continuous_riemannKernel_zero {F : ℝ≥0 × ℝ≥0 → ℝ} (hF : Continuous F) :
    Continuous (riemannKernel F (0, 0)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let Z : ℝ≥0 × ℝ≥0 := (z.1 + 1, z.2 + 1)
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) Z) := by
    have : Icc (0 : ℝ≥0 × ℝ≥0) Z = Icc (0 : ℝ≥0) Z.1 ×ˢ Icc (0 : ℝ≥0) Z.2 := by
      ext u; simp [Prod.le_def]
    rw [this]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
  have hFb : ∀ u ≤ Z, |F u| ≤ M := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hM u ⟨⟨bot_le, bot_le⟩, hu⟩
  have hcont : ContinuousOn (riemannKernel F (0, 0)) (Icc (0, 0) Z) :=
    continuousOn_riemannKernel ⟨bot_le, bot_le⟩ hF.measurable hFb
  refine hcont.continuousAt ?_
  have hopen : IsOpen (Iio Z.1 ×ˢ Iio Z.2) := isOpen_Iio.prod isOpen_Iio
  have hz_mem : z ∈ Iio Z.1 ×ˢ Iio Z.2 := ⟨lt_add_one z.1, lt_add_one z.2⟩
  refine mem_nhds_iff.mpr ⟨Iio Z.1 ×ˢ Iio Z.2, ?_, hopen, hz_mem⟩
  rintro u ⟨hu1, hu2⟩
  exact ⟨⟨bot_le, bot_le⟩, ⟨hu1.le, hu2.le⟩⟩

/-- Uniqueness on `Iic z` of bounded `AEStronglyMeasurable` solutions to the integral
equation `y u = y₀ + ∫ p in [0, u.1] × [0, u.2], h(p) y(p) dp`. -/
theorem pde_integral_eq_unique_on {h y₁ y₂ : ℝ≥0 × ℝ≥0 → ℝ} {y₀ M C : ℝ} {z : ℝ≥0 × ℝ≥0}
    (hhm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h (p.1.toNNReal, p.2.toNNReal))
      (volume.restrict (Icc (0 : ℝ) z.1 ×ˢ Icc (0 : ℝ) z.2)))
    (hy₁m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ y₁ (p.1.toNNReal, p.2.toNNReal))
      (volume.restrict (Icc (0 : ℝ) z.1 ×ˢ Icc (0 : ℝ) z.2)))
    (hy₂m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ y₂ (p.1.toNNReal, p.2.toNNReal))
      (volume.restrict (Icc (0 : ℝ) z.1 ×ˢ Icc (0 : ℝ) z.2)))
    (hhb : ∀ u ≤ z, |h u| ≤ M) (hy₁b : ∀ u ≤ z, |y₁ u| ≤ C) (hy₂b : ∀ u ≤ z, |y₂ u| ≤ C)
    (hy₁ : ∀ u ≤ z, y₁ u = y₀ + ∫ p in Icc (0 : ℝ) (u.1 : ℝ) ×ˢ Icc (0 : ℝ) (u.2 : ℝ),
      h (p.1.toNNReal, p.2.toNNReal) * y₁ (p.1.toNNReal, p.2.toNNReal) ∂volume)
    (hy₂ : ∀ u ≤ z, y₂ u = y₀ + ∫ p in Icc (0 : ℝ) (u.1 : ℝ) ×ˢ Icc (0 : ℝ) (u.2 : ℝ),
      h (p.1.toNNReal, p.2.toNNReal) * y₂ (p.1.toNNReal, p.2.toNNReal) ∂volume) :
    ∀ u ≤ z, y₁ u = y₂ u := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (h z)) (hhb z le_rfl)
  have hC : 0 ≤ C := le_trans (abs_nonneg (y₁ z)) (hy₁b z le_rfl)
  let d : ℝ≥0 × ℝ≥0 → ℝ := fun u ↦ y₁ u - y₂ u
  have hd_bd : ∀ u ≤ z, |d u| ≤ 2 * C := fun u hu ↦ by
    calc
      |y₁ u - y₂ u| ≤ |y₁ u| + |y₂ u| := abs_sub _ _
      _ ≤ C + C := add_le_add (hy₁b u hu) (hy₂b u hu)
      _ = 2 * C := by ring
  have hd_eq : ∀ u ≤ z, d u =
      ∫ p in rect (0, 0) u, h (toNN p) * d (toNN p) ∂volume := by
    intro u hu
    have hsub : rect (0, 0) u ⊆ rect (0, 0) z := by
      rintro ⟨p1, p2⟩ ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩
      exact ⟨⟨hp1l, le_trans hp1u (NNReal.coe_le_coe.mpr hu.1)⟩,
        ⟨hp2l, le_trans hp2u (NNReal.coe_le_coe.mpr hu.2)⟩⟩
    have hfin : HasFiniteIntegral (fun _ : ℝ × ℝ ↦ M * C) (volume.restrict (rect (0, 0) u)) :=
      (integrableOn_const (C := M * C) (volume_rect_lt_top (0, 0) u).ne).hasFiniteIntegral
    have hint1 : IntegrableOn (fun p : ℝ × ℝ ↦ h (toNN p) * y₁ (toNN p)) (rect (0, 0) u)
        volume := by
      refine ⟨(hhm.mul hy₁m).mono_set hsub, hfin.mono' ?_⟩
      filter_upwards [ae_restrict_mem (rect_measurableSet (0, 0) u)] with p hp
      rcases toNN_mem_Icc hp with ⟨_, hpu⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hhb _ (le_trans hpu hu)) (hy₁b _ (le_trans hpu hu)) (abs_nonneg _) hM
    have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ h (toNN p) * y₂ (toNN p)) (rect (0, 0) u)
        volume := by
      refine ⟨(hhm.mul hy₂m).mono_set hsub, hfin.mono' ?_⟩
      filter_upwards [ae_restrict_mem (rect_measurableSet (0, 0) u)] with p hp
      rcases toNN_mem_Icc hp with ⟨_, hpu⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hhb _ (le_trans hpu hu)) (hy₂b _ (le_trans hpu hu)) (abs_nonneg _) hM
    dsimp only [d]
    rw [hy₁ u hu, hy₂ u hu]
    simp only [rect, toNN, NNReal.coe_zero] at hint1 hint2 ⊢
    have hdiff :
        (y₀ + ∫ p in Icc (0 : ℝ) (u.1 : ℝ) ×ˢ Icc (0 : ℝ) (u.2 : ℝ),
            h (p.1.toNNReal, p.2.toNNReal) * y₁ (p.1.toNNReal, p.2.toNNReal) ∂volume) -
          (y₀ + ∫ p in Icc (0 : ℝ) (u.1 : ℝ) ×ˢ Icc (0 : ℝ) (u.2 : ℝ),
            h (p.1.toNNReal, p.2.toNNReal) * y₂ (p.1.toNNReal, p.2.toNNReal) ∂volume) =
        (∫ p in Icc (0 : ℝ) (u.1 : ℝ) ×ˢ Icc (0 : ℝ) (u.2 : ℝ),
            h (p.1.toNNReal, p.2.toNNReal) * y₁ (p.1.toNNReal, p.2.toNNReal) ∂volume) -
          (∫ p in Icc (0 : ℝ) (u.1 : ℝ) ×ˢ Icc (0 : ℝ) (u.2 : ℝ),
            h (p.1.toNNReal, p.2.toNNReal) * y₂ (p.1.toNNReal, p.2.toNNReal) ∂volume) := by
      ring
    rw [hdiff, ← integral_sub hint1 hint2]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
    ring
  have hiter : ∀ (n : ℕ) (u : ℝ≥0 × ℝ≥0), u ≤ z →
      |d u| ≤ (2 * C) * M ^ n * (u.1 : ℝ) ^ n * (u.2 : ℝ) ^ n /
        ((Nat.factorial n : ℝ) ^ 2) := by
    intro n
    induction n with
    | zero =>
        intro u hu
        simpa using hd_bd u hu
    | succ n ih =>
        intro u hu
        rw [hd_eq u hu]
        let K : ℝ := (2 * C) * M ^ (n + 1) / ((Nat.factorial n : ℝ) ^ 2)
        have hK_int : IntegrableOn
            (fun p : ℝ × ℝ ↦ K * ((p.1 - (0 : ℝ)) ^ n * (p.2 - (0 : ℝ)) ^ n))
            (rect (0, 0) u) volume := integrableOn_prod_sub_pow (0, 0) u n K
        have hint_le :
            ‖∫ p in rect (0, 0) u, h (toNN p) * d (toNN p) ∂volume‖ ≤
              ∫ p in rect (0, 0) u, K * ((p.1 - (0 : ℝ)) ^ n * (p.2 - (0 : ℝ)) ^ n) ∂volume := by
          refine norm_integral_le_of_norm_le hK_int ?_
          filter_upwards [ae_restrict_mem (rect_measurableSet (0, 0) u)] with p hp
          rcases toNN_mem_Icc hp with ⟨_, hpu⟩
          rcases coe_toNN_of_mem hp with ⟨hp1, hp2⟩
          have ih_p : |d (toNN p)| ≤
              (2 * C) * M ^ n * p.1 ^ n * p.2 ^ n / ((Nat.factorial n : ℝ) ^ 2) := by
            simpa [hp1, hp2] using ih (toNN p) (le_trans hpu hu)
          rw [Real.norm_eq_abs, abs_mul]
          calc
            |h (toNN p)| * |d (toNN p)|
                ≤ M * ((2 * C) * M ^ n * p.1 ^ n * p.2 ^ n /
                    ((Nat.factorial n : ℝ) ^ 2)) :=
                  mul_le_mul (hhb _ (le_trans hpu hu)) ih_p (abs_nonneg _) hM
            _ = K * ((p.1 - (0 : ℝ)) ^ n * (p.2 - (0 : ℝ)) ^ n) := by
                  simp [K, pow_succ']; ring
        have heval :
            ∫ p in rect (0, 0) u, K * ((p.1 - (0 : ℝ)) ^ n * (p.2 - (0 : ℝ)) ^ n) ∂volume =
              (2 * C) * M ^ (n + 1) * (u.1 : ℝ) ^ (n + 1) * (u.2 : ℝ) ^ (n + 1) /
                ((Nat.factorial (n + 1) : ℝ) ^ 2) := by
          rw [integral_const_mul, rect, Measure.volume_eq_prod,
            setIntegral_prod_mul (fun a ↦ (a - (0 : ℝ)) ^ n) (fun b ↦ (b - (0 : ℝ)) ^ n)]
          simp only [NNReal.coe_zero]
          rw [setIntegral_Icc_sub_pow 0 u.1 u.1.2 n, setIntegral_Icc_sub_pow 0 u.2 u.2.2 n]
          have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          rw [hfac]
          simp only [K, sub_zero]
          field_simp
        rw [← Real.norm_eq_abs]
        exact hint_le.trans_eq heval
  intro u hu
  let r : ℝ := M * (u.1 : ℝ) * (u.2 : ℝ)
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg hM u.1.2) u.2.2
  have htend : Tendsto (fun n : ℕ ↦ (2 * C) * r ^ n / (Nat.factorial n : ℝ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ r ^ n / (Nat.factorial n : ℝ)) atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial r).tendsto_atTop_zero
    simpa [mul_zero, mul_div_assoc] using h0.const_mul (2 * C)
  have hle0 : |d u| ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun n ↦ ?_)
    refine (hiter n u hu).trans ?_
    have hrn : (2 * C) * M ^ n * (u.1 : ℝ) ^ n * (u.2 : ℝ) ^ n = (2 * C) * r ^ n := by
      simp [r, mul_pow]; ring
    rw [hrn]
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (pow_nonneg hr n))
      (by positivity) (fact_le_fact_sq n)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Uniqueness of bounded measurable solutions to the integral version of Lemma `\ref{pde0}`(i).
-/
theorem pde_integral_eq_unique {h y₁ y₂ : ℝ≥0 × ℝ≥0 → ℝ} {y₀ M C : ℝ} {z : ℝ≥0 × ℝ≥0}
    (hhm : Measurable h) (hy₁m : Measurable y₁) (hy₂m : Measurable y₂)
    (hhb : ∀ u ≤ z, |h u| ≤ M) (hy₁b : ∀ u ≤ z, |y₁ u| ≤ C) (hy₂b : ∀ u ≤ z, |y₂ u| ≤ C)
    (hy₁ : ∀ u ≤ z, y₁ u = y₀ + ∫ p in Icc (0 : ℝ) (u.1 : ℝ) ×ˢ Icc (0 : ℝ) (u.2 : ℝ),
      h (p.1.toNNReal, p.2.toNNReal) * y₁ (p.1.toNNReal, p.2.toNNReal) ∂volume)
    (hy₂ : ∀ u ≤ z, y₂ u = y₀ + ∫ p in Icc (0 : ℝ) (u.1 : ℝ) ×ˢ Icc (0 : ℝ) (u.2 : ℝ),
      h (p.1.toNNReal, p.2.toNNReal) * y₂ (p.1.toNNReal, p.2.toNNReal) ∂volume) :
    y₁ z = y₂ z :=
  pde_integral_eq_unique_on
    (hhm.comp measurable_toNN).aestronglyMeasurable.restrict
    (hy₁m.comp measurable_toNN).aestronglyMeasurable.restrict
    (hy₂m.comp measurable_toNN).aestronglyMeasurable.restrict
    hhb hy₁b hy₂b hy₁ hy₂ z le_rfl

private lemma riemannKernel_integral_iterated_fst {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    y₀ * riemannKernel h (0, 0) (t.toNNReal, x.toNNReal) =
      y₀ + ∫ s in (0 : ℝ)..t, ∫ a in (0 : ℝ)..x,
        h (s.toNNReal, a.toNNReal) *
          (y₀ * riemannKernel h (0, 0) (s.toNNReal, a.toNNReal)) := by
  let z : ℝ≥0 × ℝ≥0 := (t.toNNReal, x.toNNReal)
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) z) := by
    have : Icc (0 : ℝ≥0 × ℝ≥0) z = Icc (0 : ℝ≥0) z.1 ×ˢ Icc (0 : ℝ≥0) z.2 := by
      ext u; simp [Prod.le_def]
    rw [this]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hh.continuousOn
  have hhb : ∀ u ≤ z, |h u| ≤ M := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hM u ⟨⟨bot_le, bot_le⟩, hu⟩
  have heq := riemannKernel_integral_eq hh.measurable hhb y₀
  have hcont_g : Continuous (fun p : ℝ × ℝ ↦
      h (p.1.toNNReal, p.2.toNNReal) *
        (y₀ * riemannKernel h (0, 0) (p.1.toNNReal, p.2.toNNReal))) := by
    have hcont_R := continuous_riemannKernel_zero hh
    exact (hh.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)).mul
      (continuous_const.mul
        (hcont_R.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)))
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦
      h (p.1.toNNReal, p.2.toNNReal) *
        (y₀ * riemannKernel h (0, 0) (p.1.toNNReal, p.2.toNNReal)))
      (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) x) volume :=
    hcont_g.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [heq]
  have hz1 : (z.1 : ℝ) = t := Real.coe_toNNReal t ht
  have hz2 : (z.2 : ℝ) = x := Real.coe_toNNReal x hx
  rw [hz1, hz2, Measure.volume_eq_prod,
    setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hint)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]

private lemma riemannKernel_integral_iterated_snd {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    y₀ * riemannKernel h (0, 0) (t.toNNReal, x.toNNReal) =
      y₀ + ∫ a in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t,
        h (s.toNNReal, a.toNNReal) *
          (y₀ * riemannKernel h (0, 0) (s.toNNReal, a.toNNReal)) := by
  let z : ℝ≥0 × ℝ≥0 := (t.toNNReal, x.toNNReal)
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) z) := by
    have : Icc (0 : ℝ≥0 × ℝ≥0) z = Icc (0 : ℝ≥0) z.1 ×ˢ Icc (0 : ℝ≥0) z.2 := by
      ext u; simp [Prod.le_def]
    rw [this]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hh.continuousOn
  have hhb : ∀ u ≤ z, |h u| ≤ M := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hM u ⟨⟨bot_le, bot_le⟩, hu⟩
  have heq := riemannKernel_integral_eq hh.measurable hhb y₀
  have hcont_g : Continuous (fun p : ℝ × ℝ ↦
      h (p.1.toNNReal, p.2.toNNReal) *
        (y₀ * riemannKernel h (0, 0) (p.1.toNNReal, p.2.toNNReal))) := by
    have hcont_R := continuous_riemannKernel_zero hh
    exact (hh.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)).mul
      (continuous_const.mul
        (hcont_R.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)))
  have hint_swap : IntegrableOn (fun q : ℝ × ℝ ↦
      h (q.2.toNNReal, q.1.toNNReal) *
        (y₀ * riemannKernel h (0, 0) (q.2.toNNReal, q.1.toNNReal)))
      (Icc (0 : ℝ) x ×ˢ Icc (0 : ℝ) t) volume :=
    (hcont_g.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [heq]
  have hz1 : (z.1 : ℝ) = t := Real.coe_toNNReal t ht
  have hz2 : (z.2 : ℝ) = x := Real.coe_toNNReal x hx
  rw [hz1, hz2, Measure.volume_eq_prod, ← setIntegral_prod_swap,
    setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hint_swap)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  rfl

/-- First partial `x`-derivative within `[0, ∞)` of `y(t, x) = y₀ * riemannKernel h (0, 0) (t, x)`
for continuous `h`. -/
theorem hasDerivWithinAt_riemannKernel_snd {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) (t₀ x₀ : ℝ≥0) :
    HasDerivWithinAt (fun x : ℝ ↦ y₀ * riemannKernel h (0, 0) (t₀, x.toNNReal))
      (∫ s in (0 : ℝ)..(t₀ : ℝ),
        h (s.toNNReal, x₀) * (y₀ * riemannKernel h (0, 0) (s.toNNReal, x₀)))
      (Ici (0 : ℝ)) (x₀ : ℝ) := by
  let g : ℝ → ℝ → ℝ := fun s a ↦
    h (s.toNNReal, a.toNNReal) *
      (y₀ * riemannKernel h (0, 0) (s.toNNReal, a.toNNReal))
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.2 p.1) := by
    have hcont_R := continuous_riemannKernel_zero hh
    refine (hh.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)
      |>.comp continuous_swap).mul ?_
    exact continuous_const.mul
      ((hcont_R.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)).comp
        continuous_swap)
  let Φ : ℝ → ℝ := fun a ↦ ∫ s in (0 : ℝ)..(t₀ : ℝ), g s a
  have hΦ_cont : Continuous Φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 t₀
  have hderiv : HasDerivAt (fun x : ℝ ↦ y₀ + ∫ a in (0 : ℝ)..x, Φ a) (Φ x₀) (x₀ : ℝ) := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hΦ_cont.intervalIntegrable 0 x₀) (hΦ_cont.stronglyMeasurableAtFilter _ _)
      hΦ_cont.continuousAt).const_add y₀
  have hderiv' : HasDerivAt (fun x : ℝ ↦ y₀ + ∫ a in (0 : ℝ)..x, Φ a)
      (∫ s in (0 : ℝ)..(t₀ : ℝ),
        h (s.toNNReal, x₀) * (y₀ * riemannKernel h (0, 0) (s.toNNReal, x₀))) (x₀ : ℝ) := by
    simpa [Φ, g, Real.toNNReal_coe] using hderiv
  refine hderiv'.hasDerivWithinAt.congr ?_ ?_
  · intro x hx
    simpa [g, Φ, Real.toNNReal_coe] using
      riemannKernel_integral_iterated_snd hh y₀ t₀.2 hx
  · simpa [g, Φ, Real.toNNReal_coe] using
      riemannKernel_integral_iterated_snd hh y₀ t₀.2 x₀.2

/-- First partial `t`-derivative within `[0, ∞)` of `y(t, x) = y₀ * riemannKernel h (0, 0) (t, x)`
for continuous `h`. -/
theorem hasDerivWithinAt_riemannKernel_fst {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) (t₀ x₀ : ℝ≥0) :
    HasDerivWithinAt (fun t : ℝ ↦ y₀ * riemannKernel h (0, 0) (t.toNNReal, x₀))
      (∫ a in (0 : ℝ)..(x₀ : ℝ),
        h (t₀, a.toNNReal) * (y₀ * riemannKernel h (0, 0) (t₀, a.toNNReal)))
      (Ici (0 : ℝ)) (t₀ : ℝ) := by
  let g : ℝ → ℝ → ℝ := fun s a ↦
    h (s.toNNReal, a.toNNReal) *
      (y₀ * riemannKernel h (0, 0) (s.toNNReal, a.toNNReal))
  have hg_cont : Continuous (Function.uncurry g) := by
    have hcont_R := continuous_riemannKernel_zero hh
    exact (hh.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)).mul
      (continuous_const.mul
        (hcont_R.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)))
  let Ψ : ℝ → ℝ := fun s ↦ ∫ a in (0 : ℝ)..(x₀ : ℝ), g s a
  have hΨ_cont : Continuous Ψ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 x₀
  have hderiv : HasDerivAt (fun t : ℝ ↦ y₀ + ∫ s in (0 : ℝ)..t, Ψ s) (Ψ t₀) (t₀ : ℝ) := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hΨ_cont.intervalIntegrable 0 t₀) (hΨ_cont.stronglyMeasurableAtFilter _ _)
      hΨ_cont.continuousAt).const_add y₀
  have hderiv' : HasDerivAt (fun t : ℝ ↦ y₀ + ∫ s in (0 : ℝ)..t, Ψ s)
      (∫ a in (0 : ℝ)..(x₀ : ℝ),
        h (t₀, a.toNNReal) * (y₀ * riemannKernel h (0, 0) (t₀, a.toNNReal))) (t₀ : ℝ) := by
    simpa [Ψ, g, Real.toNNReal_coe] using hderiv
  refine hderiv'.hasDerivWithinAt.congr ?_ ?_
  · intro t ht
    simpa [g, Ψ, Real.toNNReal_coe] using
      riemannKernel_integral_iterated_fst hh y₀ ht x₀.2
  · simpa [g, Ψ, Real.toNNReal_coe] using
      riemannKernel_integral_iterated_fst hh y₀ t₀.2 x₀.2

/-- First partial `x`-derivative of `y(t, x)` at `x₀ > 0`. -/
theorem hasDerivAt_riemannKernel_snd {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) (t₀ : ℝ≥0) {x₀ : ℝ≥0} (hx₀ : 0 < x₀) :
    HasDerivAt (fun x : ℝ ↦ y₀ * riemannKernel h (0, 0) (t₀, x.toNNReal))
      (∫ s in (0 : ℝ)..(t₀ : ℝ),
        h (s.toNNReal, x₀) * (y₀ * riemannKernel h (0, 0) (s.toNNReal, x₀)))
      (x₀ : ℝ) :=
  (hasDerivWithinAt_riemannKernel_snd hh y₀ t₀ x₀).hasDerivAt
    (Ici_mem_nhds (NNReal.coe_pos.mpr hx₀))

/-- First partial `t`-derivative of `y(t, x)` at `t₀ > 0`. -/
theorem hasDerivAt_riemannKernel_fst {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (x₀ : ℝ≥0) :
    HasDerivAt (fun t : ℝ ↦ y₀ * riemannKernel h (0, 0) (t.toNNReal, x₀))
      (∫ a in (0 : ℝ)..(x₀ : ℝ),
        h (t₀, a.toNNReal) * (y₀ * riemannKernel h (0, 0) (t₀, a.toNNReal)))
      (t₀ : ℝ) :=
  (hasDerivWithinAt_riemannKernel_fst hh y₀ t₀ x₀).hasDerivAt
    (Ici_mem_nhds (NNReal.coe_pos.mpr ht₀))

/-- Mixed partial derivative within `[0, ∞)²` (`∂_t ∂_x y = h y`) for continuous `h`. -/
theorem hasDerivWithinAt_derivWithin_riemannKernel {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) (t₀ x₀ : ℝ≥0) :
    HasDerivWithinAt
      (fun t : ℝ ↦
        derivWithin (fun x : ℝ ↦ y₀ * riemannKernel h (0, 0) (t.toNNReal, x.toNNReal))
          (Ici (0 : ℝ)) (x₀ : ℝ))
      (h (t₀, x₀) * (y₀ * riemannKernel h (0, 0) (t₀, x₀)))
      (Ici (0 : ℝ)) (t₀ : ℝ) := by
  let g : ℝ → ℝ := fun s ↦
    h (s.toNNReal, x₀) * (y₀ * riemannKernel h (0, 0) (s.toNNReal, x₀))
  have hg_cont : Continuous g := by
    have hcont_R := continuous_riemannKernel_zero hh
    exact (hh.comp (continuous_real_toNNReal.prodMk continuous_const)).mul
      (continuous_const.mul
        (hcont_R.comp (continuous_real_toNNReal.prodMk continuous_const)))
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (g t₀) (t₀ : ℝ) :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t₀)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hval : g t₀ = h (t₀, x₀) * (y₀ * riemannKernel h (0, 0) (t₀, x₀)) := by
    simp [g, Real.toNNReal_coe]
  rw [← hval]
  refine hderiv.hasDerivWithinAt.congr ?_ ?_
  · intro t ht
    have hsub := hasDerivWithinAt_riemannKernel_snd hh y₀ t.toNNReal x₀
    rw [hsub.derivWithin (uniqueDiffOn_Ici 0 (x₀ : ℝ) x₀.2)]
    simp [g, Real.coe_toNNReal t ht]
  · have hsub := hasDerivWithinAt_riemannKernel_snd hh y₀ t₀ x₀
    rw [Real.toNNReal_coe, hsub.derivWithin (uniqueDiffOn_Ici 0 (x₀ : ℝ) x₀.2)]

/-- Mixed partial derivative `HasDerivAt` for `∂_t ∂_x y = h y` on `(0, ∞)²`. -/
theorem hasDerivAt_riemannKernel {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) {t₀ x₀ : ℝ≥0} (ht₀ : 0 < t₀) (hx₀ : 0 < x₀) :
    HasDerivAt
      (fun t : ℝ ↦
        deriv (fun x : ℝ ↦ y₀ * riemannKernel h (0, 0) (t.toNNReal, x.toNNReal)) (x₀ : ℝ))
      (h (t₀, x₀) * (y₀ * riemannKernel h (0, 0) (t₀, x₀))) (t₀ : ℝ) := by
  let g : ℝ → ℝ := fun s ↦
    h (s.toNNReal, x₀) * (y₀ * riemannKernel h (0, 0) (s.toNNReal, x₀))
  have hg_cont : Continuous g := by
    have hcont_R := continuous_riemannKernel_zero hh
    exact (hh.comp (continuous_real_toNNReal.prodMk continuous_const)).mul
      (continuous_const.mul
        (hcont_R.comp (continuous_real_toNNReal.prodMk continuous_const)))
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (g t₀) (t₀ : ℝ) :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t₀)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hval : g t₀ = h (t₀, x₀) * (y₀ * riemannKernel h (0, 0) (t₀, x₀)) := by
    simp [g, Real.toNNReal_coe]
  rw [← hval]
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds (NNReal.coe_pos.mpr ht₀)] with t ht
  have hsub := hasDerivAt_riemannKernel_snd hh y₀ t.toNNReal hx₀
  rw [hsub.deriv]
  simp [g, Real.coe_toNNReal t ht]

/-- PDE identity `∂_t ∂_x y = h y` in `deriv` form for `t₀, x₀ > 0` (Lemma `\ref{pde0}`(i)). -/
theorem deriv_deriv_riemannKernel {h : ℝ≥0 × ℝ≥0 → ℝ} (hh : Continuous h)
    (y₀ : ℝ) {t₀ x₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : 0 < x₀) :
    deriv (fun t ↦ deriv (fun x ↦ y₀ * riemannKernel h (0, 0) (t.toNNReal, x.toNNReal)) x₀) t₀ =
      h (t₀.toNNReal, x₀.toNNReal) *
        (y₀ * riemannKernel h (0, 0) (t₀.toNNReal, x₀.toNNReal)) := by
  have h1 := hasDerivAt_riemannKernel hh y₀ (Real.toNNReal_pos.mpr ht₀)
    (Real.toNNReal_pos.mpr hx₀)
  simpa [Real.coe_toNNReal t₀ ht₀.le, Real.coe_toNNReal x₀ hx₀.le] using h1.deriv

/-- Closed form of `iteratedKernel` for constant kernel `h ≡ 1`. -/
theorem iteratedKernel_const_one {s a t x : ℝ≥0} (hst : s ≤ t) (hax : a ≤ x) :
    ∀ n : ℕ, iteratedKernel (fun _ ↦ 1) (s, a) n (t, x) =
      (((t : ℝ) - s) * ((x : ℝ) - a)) ^ n / (Nat.factorial n : ℝ) ^ 2 := by
  suffices h : ∀ (n : ℕ) (t' x' : ℝ≥0), s ≤ t' → a ≤ x' →
      iteratedKernel (fun _ ↦ 1) (s, a) n (t', x') =
        (((t' : ℝ) - s) * ((x' : ℝ) - a)) ^ n / (Nat.factorial n : ℝ) ^ 2 from
    fun n ↦ h n t x hst hax
  intro n
  induction n with
  | zero =>
      intro t' x' ht' hx'
      rw [iteratedKernel_zero_of_le _ ⟨ht', hx'⟩]
      simp
  | succ n ih =>
      intro t' x' ht' hx'
      rw [iteratedKernel_succ_of_le _ ⟨ht', hx'⟩ n]
      have heq : EqOn
          (fun p : ℝ × ℝ ↦ (1 : ℝ) * iteratedKernel (fun _ ↦ 1) (s, a) n (toNN p))
          (fun p : ℝ × ℝ ↦ (1 / (Nat.factorial n : ℝ) ^ 2) *
            ((p.1 - s) ^ n * (p.2 - a) ^ n))
          (rect (s, a) (t', x')) := by
        intro p hp
        rcases toNN_mem_Icc hp with ⟨hsp, _⟩
        rcases coe_toNN_of_mem hp with ⟨hp1, hp2⟩
        dsimp only
        rw [one_mul, ih _ _ hsp.1 hsp.2, hp1, hp2, mul_pow]
        ring
      simp only [rect, toNN] at heq
      rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) heq,
        integral_const_mul, Measure.volume_eq_prod,
        setIntegral_prod_mul (fun u ↦ (u - (s : ℝ)) ^ n) (fun v ↦ (v - (a : ℝ)) ^ n),
        setIntegral_Icc_sub_pow _ _ (NNReal.coe_le_coe.mpr ht') n,
        setIntegral_Icc_sub_pow _ _ (NNReal.coe_le_coe.mpr hx') n]
      have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hfac, mul_pow]
      field_simp

/-- Bessel-type power series representation of `riemannKernel (fun _ ↦ 1) (0, 0) (t, x)`. -/
theorem riemannKernel_eq_bessel_const_one (t x : ℝ≥0) :
    riemannKernel (fun _ ↦ 1) (0, 0) (t, x) =
      ∑' n : ℕ, ((t : ℝ) * (x : ℝ)) ^ n / (Nat.factorial n : ℝ) ^ 2 := by
  rw [riemannKernel_def]
  refine tsum_congr fun n ↦ ?_
  simpa using iteratedKernel_const_one bot_le bot_le n

end GoursatPDE

end Papers.arxiv_2407_06386
