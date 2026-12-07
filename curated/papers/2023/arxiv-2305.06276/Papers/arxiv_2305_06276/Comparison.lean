/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot, Yi Liu, Olivier Rioul, Wei
   Cheng, Sylvain Guilley, "Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma
   for Min-Entropy", arXiv:2305.06276 (v1), https://arxiv.org/abs/2305.06276. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06276.Defs
public import Papers.arxiv_2305_06276.BinaryGerber
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Comparison with Shannon-Entropy Bounds (Proposition 2 and Toy Example)

Formalizes Section 5 (Proposition 2 and toy example) and Appendix F of Béguinot, Liu, Rioul,
Cheng, and Guilley (`arXiv:2305.06276v1`) under standard Lean axioms: Fano's inequality, exact
second-order Taylor expansion of binary entropy at $1/M$, $\chi^2$-convolution submultiplicativity,
Proposition 2 (general finite abelian groups and unconditional $\mathbb{Z}_2$), and the toy example.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter Asymptotics

namespace Papers.arxiv_2305_06276

private theorem two_le_cast {M : ℕ} (hM : 2 ≤ M) : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
private theorem inv_mem_Ioo {M : ℕ} (hM : 2 ≤ M) : (M : ℝ)⁻¹ ∈ Ioo (0 : ℝ) 1 := by
  have := two_le_cast hM; exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-! ### Part 1: Classical Fano's Inequality for Shannon Entropy -/

/-- Binary Shannon entropy in bits: $h_2(p) = h(p) / \ln 2$. -/
noncomputable def h2 (p : ℝ) : ℝ := toBits (Real.binEntropy p)
theorem h2_def (p : ℝ) : h2 p = toBits (Real.binEntropy p) := by rw [h2]

/-- Fano entropy gap in nats: $\ln M - h(p) - (1 - p) \ln(M - 1)$. -/
noncomputable def fanoGapNats (M : ℕ) (p : ℝ) : ℝ :=
  Real.log M - Real.binEntropy p - (1 - p) * Real.log ((M : ℝ) - 1)
theorem fanoGapNats_def (M : ℕ) (p : ℝ) :
    fanoGapNats M p = Real.log M - Real.binEntropy p - (1 - p) * Real.log ((M : ℝ) - 1) := by
  rw [fanoGapNats]

/-- Fano entropy gap in bits: $\log_2 M - h_2(p) - (1 - p) \log_2(M - 1)$. -/
noncomputable def fanoGapBits (M : ℕ) (p : ℝ) : ℝ :=
  Real.logb 2 M - h2 p - (1 - p) * Real.logb 2 ((M : ℝ) - 1)
theorem fanoGapBits_def (M : ℕ) (p : ℝ) :
    fanoGapBits M p = Real.logb 2 M - h2 p - (1 - p) * Real.logb 2 ((M : ℝ) - 1) := by
  rw [fanoGapBits]

theorem fanoGapBits_eq_toBits (M : ℕ) (p : ℝ) : fanoGapBits M p = toBits (fanoGapNats M p) := by
  rw [fanoGapBits_def, fanoGapNats_def, h2_def, toBits_def, toBits_def, Real.logb, Real.logb]; ring

theorem shannonEntropy_nonneg {G : Type*} [Fintype G] (p : PMF G) : 0 ≤ shannonEntropy p := by
  rw [shannonEntropy_eq_toReal_pmfShannonEntropy]; exact ENNReal.toReal_nonneg

theorem shannonEntropy_le_log_card {G : Type*} [Fintype G] (p : PMF G) :
    shannonEntropy p ≤ Real.log (Fintype.card G) := by
  rw [shannonEntropy_eq_toReal_pmfShannonEntropy, ← InformationTheory.pmfRenyiEntropy_one]
  exact ENNReal.toReal_le_of_le_ofReal (Real.log_natCast_nonneg _)
    (InformationTheory.pmfRenyiEntropy_le_log_card 1 p)

/-- Pointwise Fano inequality for a single PMF on a finite alphabet of size $M \ge 2$. -/
theorem shannonEntropy_le_fano {G : Type*} [Fintype G] [Nonempty G]
    (hM : 2 ≤ Fintype.card G) (p : PMF G) :
    shannonEntropy p ≤ Real.binEntropy (maxProb p) +
      (1 - maxProb p) * Real.log ((Fintype.card G : ℝ) - 1) := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_eq_maxProb p
  set q : ℝ := 1 - maxProb p; set M' : ℝ := (Fintype.card G : ℝ) - 1
  have hM' : 0 < M' := by linarith [two_le_cast hM]
  have hsum_r : ∑ x ∈ Finset.univ.erase x₀, (p x).toReal = q := by
    have h := sum_pmf_toReal p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hx₀] at h; linarith
  have hcard_r : ((Finset.univ.erase x₀).card : ℝ) = M' := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one]
  rw [shannonEntropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hx₀,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [Real.negMulLog_def]
  rcases (sub_nonneg.mpr (maxProb_le_one p) : 0 ≤ q).eq_or_lt with hq0 | hqpos
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
      (hsum_r.trans hq0.symm)
    rw [Finset.sum_eq_zero fun x hx ↦ by simp [hz x hx],
      show maxProb p = 1 by linarith]; simp [show q = 0 from hq0.symm]
  · have hsi : ∑ x ∈ Finset.univ.erase x₀,
        (-(p x).toReal * Real.log (p x).toReal + (p x).toReal * Real.log (q / M')) ≤
        ∑ x ∈ Finset.univ.erase x₀, (q / M' - (p x).toReal) := Finset.sum_le_sum fun x _ ↦ by
      rcases (ENNReal.toReal_nonneg (a := p x)).eq_or_lt with ha0 | hapos
      · rw [← ha0]; simp only [neg_zero, zero_mul, add_zero, sub_zero]; exact (div_pos hqpos hM').le
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hqpos hM') hapos)
        rw [Real.log_div (div_pos hqpos hM').ne' hapos.ne'] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog hapos.le
        rw [show (p x).toReal * (q / M' / (p x).toReal - 1) = q / M' - (p x).toReal by
          field_simp] at hm; linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_r, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hcard_r, mul_div_cancel₀ _ hM'.ne', hsum_r, sub_self,
      Real.log_div hqpos.ne' hM'.ne'] at hsi; linarith

private theorem integrable_shannonEntropy {G Y : Type*} [Fintype G]
    [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF G)
    (hpost : ∀ x : G, Measurable fun y ↦ (post y x).toReal) :
    Integrable (fun y ↦ shannonEntropy (post y)) μ :=
  Integrable.of_bound (show Measurable fun y ↦ shannonEntropy (post y) by
    simp_rw [shannonEntropy_def]
    exact Finset.measurable_sum _ fun x _ ↦
      (hpost x).neg.mul (Real.measurable_log.comp (hpost x))).aestronglyMeasurable
    (Real.log (Fintype.card G)) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (shannonEntropy_nonneg _)]; exact shannonEntropy_le_log_card _)

private theorem integral_const_sub_shannon {G Y : Type*} [Fintype G]
    [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (post : Y → PMF G)
    (hpost : ∀ x : G, Measurable fun y ↦ (post y x).toReal) :
    ∫ y, ((fun _ : Y ↦ Real.log (Fintype.card G)) - fun z ↦ shannonEntropy (post z)) y ∂μ =
      Real.log (Fintype.card G) - condShannonEntropy μ post := by
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (integrable_shannonEntropy μ post hpost), integral_const,
    smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul, condShannonEntropy_def]

/-- Conditional Fano's inequality from pointwise Fano and concavity of `Real.binEntropy`. -/
theorem condShannonEntropy_le_fano {G Y : Type*} [Fintype G] [Nonempty G] [MeasurableSpace Y]
    (hM : 2 ≤ Fintype.card G) (μ : Measure Y) [IsProbabilityMeasure μ]
    (post : Y → PMF G) (hpost : ∀ x : G, Measurable fun y ↦ (post y x).toReal) :
    condShannonEntropy μ post ≤ Real.binEntropy (mapSuccessProb μ post) +
      (1 - mapSuccessProb μ post) * Real.log ((Fintype.card G : ℝ) - 1) := by
  have hm_P : Measurable fun y ↦ maxProb (post y) := by
    convert Finset.measurable_sup' (s := (Finset.univ : Finset G)) Finset.univ_nonempty
      (f := fun x y ↦ (post y x).toReal) (fun x _ ↦ hpost x) using 1
    ext y; rw [maxProb_def, Finset.sup'_apply]
  have hint_P : Integrable (fun y ↦ maxProb (post y)) μ := Integrable.of_bound
    hm_P.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (maxProb_pos _).le]; exact maxProb_le_one _)
  have hint_bin : Integrable (fun y ↦ Real.binEntropy (maxProb (post y))) μ := Integrable.of_bound
    (Real.binEntropy_continuous.measurable.comp hm_P).aestronglyMeasurable (Real.log 2)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (Real.binEntropy_nonneg (maxProb_pos _).le (maxProb_le_one _))]
      exact Real.binEntropy_le_log_two)
  have hint_lin : Integrable
      (fun y ↦ (1 - maxProb (post y)) * Real.log ((Fintype.card G : ℝ) - 1)) μ :=
    ((integrable_const 1).sub hint_P).mul_const _
  have hjensen := Real.strictConcave_binEntropy.concaveOn.le_map_integral
    Real.binEntropy_continuous.continuousOn isClosed_Icc
    (Eventually.of_forall fun y ↦ ⟨(maxProb_pos (post y)).le, maxProb_le_one (post y)⟩)
    hint_P hint_bin
  have hmono := integral_mono (integrable_shannonEntropy μ post hpost) (hint_bin.add hint_lin)
    fun y ↦ shannonEntropy_le_fano hM (post y)
  simp only [Pi.add_apply] at hmono
  rw [integral_add hint_bin hint_lin, integral_mul_const,
    integral_sub (integrable_const 1) hint_P, integral_const, smul_eq_mul, Measure.real,
    measure_univ, ENNReal.toReal_one, one_mul] at hmono
  rw [condShannonEntropy_def, mapSuccessProb_def]; linarith

/-- Linear Fano bound of de Chérisey et al. in nats. -/
theorem shannon_fano_linear_bound {G Y : Type*} [Fintype G] [Nonempty G] [MeasurableSpace Y]
    (hM : 2 ≤ Fintype.card G) (μ : Measure Y) [IsProbabilityMeasure μ]
    (post : Y → PMF G) (hpost : ∀ x : G, Measurable fun y ↦ (post y x).toReal) {m : ℕ} {I_nat : ℝ}
    (hI : Real.log (Fintype.card G) - condShannonEntropy μ post ≤ (m : ℝ) * I_nat) :
    fanoGapNats (Fintype.card G) (mapSuccessProb μ post) ≤ (m : ℝ) * I_nat := by
  rw [fanoGapNats_def]; linarith [condShannonEntropy_le_fano hM μ post hpost]

/-- Linear Fano bound of de Chérisey et al. in bits. -/
theorem shannon_fano_linear_bound_bits {G Y : Type*} [Fintype G] [Nonempty G] [MeasurableSpace Y]
    (hM : 2 ≤ Fintype.card G) (μ : Measure Y) [IsProbabilityMeasure μ]
    (post : Y → PMF G) (hpost : ∀ x : G, Measurable fun y ↦ (post y x).toReal) {m : ℕ} {I_nat : ℝ}
    (hI : Real.log (Fintype.card G) - condShannonEntropy μ post ≤ (m : ℝ) * I_nat) :
    fanoGapBits (Fintype.card G) (mapSuccessProb μ post) ≤ (m : ℝ) * toBits I_nat := by
  rw [fanoGapBits_eq_toBits, toBits_def, toBits_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (shannon_fano_linear_bound hM μ post hpost hI)
    (Real.log_pos (by norm_num)).le

/-! ### Part 2: Exact Second-Order Taylor Expansion of Binary Entropy at `1/M` -/

/-- Value of binary entropy at $1/M$. -/
theorem binEntropy_inv_card {M : ℕ} (hM : 2 ≤ M) :
    Real.binEntropy (M : ℝ)⁻¹ = Real.log M - (1 - (M : ℝ)⁻¹) * Real.log ((M : ℝ) - 1) := by
  have hM2 := two_le_cast hM
  have h1s : 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / M := by field_simp [show (M : ℝ) ≠ 0 by linarith]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [Real.negMulLog_def]
  rw [Real.log_inv, h1s, Real.log_div (by linarith) (by linarith), ← h1s]; ring

theorem h2_inv_card {M : ℕ} (hM : 2 ≤ M) :
    h2 (M : ℝ)⁻¹ = Real.logb 2 M - (1 - (M : ℝ)⁻¹) * Real.logb 2 ((M : ℝ) - 1) := by
  rw [h2_def, toBits_def, binEntropy_inv_card hM, Real.logb, Real.logb]; ring

theorem fanoGapNats_inv_card {M : ℕ} (hM : 2 ≤ M) : fanoGapNats M (M : ℝ)⁻¹ = 0 := by
  rw [fanoGapNats_def, binEntropy_inv_card hM]; ring

theorem fanoGapBits_inv_card {M : ℕ} (hM : 2 ≤ M) : fanoGapBits M (M : ℝ)⁻¹ = 0 := by
  rw [fanoGapBits_eq_toBits, fanoGapNats_inv_card hM, toBits_def, zero_div]

/-- First derivative of binary entropy at $1/M$. -/
theorem deriv_binEntropy_inv_card {M : ℕ} (hM : 2 ≤ M) :
    HasDerivAt Real.binEntropy (Real.log ((M : ℝ) - 1)) (M : ℝ)⁻¹ := by
  have hM2 := two_le_cast hM; have hm := inv_mem_Ioo hM
  have hd := Real.hasDerivAt_binEntropy hm.1.ne' hm.2.ne
  rwa [show Real.log (1 - (M : ℝ)⁻¹) - Real.log (M : ℝ)⁻¹ = Real.log ((M : ℝ) - 1) by
    rw [show 1 - (M : ℝ)⁻¹ = ((M : ℝ) - 1) / M by field_simp [show (M : ℝ) ≠ 0 by linarith],
      Real.log_div (by linarith) (by linarith), Real.log_inv]; ring] at hd

theorem deriv_h2_inv_card {M : ℕ} (hM : 2 ≤ M) :
    HasDerivAt h2 (Real.logb 2 ((M : ℝ) - 1)) (M : ℝ)⁻¹ := by
  rw [show h2 = fun p ↦ Real.binEntropy p / Real.log 2 from
    funext fun p ↦ by rw [h2_def, toBits_def], Real.logb]
  exact (deriv_binEntropy_inv_card hM).div_const (Real.log 2)

/-- Second derivative of binary entropy at $1/M$. -/
theorem deriv2_binEntropy_inv_card {M : ℕ} (hM : 2 ≤ M) :
    HasDerivAt (deriv Real.binEntropy) (-((M : ℝ) ^ 2 / ((M : ℝ) - 1))) (M : ℝ)⁻¹ := by
  have hM2 := two_le_cast hM; have hm := inv_mem_Ioo hM
  have hev : deriv Real.binEntropy =ᶠ[𝓝 (M : ℝ)⁻¹] fun p ↦ Real.log (1 - p) - Real.log p := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with p hp
    exact (Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne).deriv
  have hd := (show HasDerivAt (fun p : ℝ ↦ Real.log (1 - p)) ((-1) / (1 - (M : ℝ)⁻¹)) (M : ℝ)⁻¹ by
    simpa using ((hasDerivAt_id' (M : ℝ)⁻¹).const_sub 1).log (by linarith [hm.2])).fun_sub
      (Real.hasDerivAt_log hm.1.ne')
  rw [show (-1) / (1 - (M : ℝ)⁻¹) - ((M : ℝ)⁻¹)⁻¹ = -((M : ℝ) ^ 2 / ((M : ℝ) - 1)) by
    field_simp [show (M : ℝ) ≠ 0 by linarith, show (M : ℝ) - 1 ≠ 0 by linarith]; ring] at hd
  exact hd.congr_of_eventuallyEq hev

theorem deriv2_h2_inv_card {M : ℕ} (hM : 2 ≤ M) :
    HasDerivAt (deriv h2) (-((M : ℝ) ^ 2 / (((M : ℝ) - 1) * Real.log 2))) (M : ℝ)⁻¹ := by
  have hm := inv_mem_Ioo hM
  have hev : deriv h2 =ᶠ[𝓝 (M : ℝ)⁻¹] fun p ↦ deriv Real.binEntropy p / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with p hp
    have hd := Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne
    rw [show h2 = fun q ↦ Real.binEntropy q / Real.log 2 from
      funext fun q ↦ by rw [h2_def, toBits_def], (hd.div_const (Real.log 2)).deriv, hd.deriv]
  have hd := (deriv2_binEntropy_inv_card hM).div_const (Real.log 2)
  rw [neg_div, div_div] at hd; exact hd.congr_of_eventuallyEq hev

/-- Exact second-order Taylor expansion of `fanoGapNats` at $1/M$. -/
theorem fanoGapNats_isLittleO {M : ℕ} (hM : 2 ≤ M) :
    (fun p ↦ fanoGapNats M p -
      ((M : ℝ) ^ 2 / (2 * ((M : ℝ) - 1))) * (p - (M : ℝ)⁻¹) ^ 2)
    =o[𝓝 (M : ℝ)⁻¹] (fun p ↦ (p - (M : ℝ)⁻¹) ^ 2) := by
  set x₀ : ℝ := (M : ℝ)⁻¹; set c : ℝ := (M : ℝ) ^ 2 / ((M : ℝ) - 1)
  have hM2 := two_le_cast hM; have hx₀ := inv_mem_Ioo hM
  let g : ℝ → ℝ := fun p ↦ fanoGapNats M p - (c / 2) * (p - x₀) ^ 2
  let g' : ℝ → ℝ := fun p ↦ -(Real.log (1 - p) - Real.log p) + Real.log ((M : ℝ) - 1) - c * (p - x₀)
  have hg_x₀ : g x₀ = 0 := by simp [g, x₀, fanoGapNats_inv_card hM]
  have hg_d : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' p) p := fun p hp ↦ by
    rw [show g = fun t ↦ Real.log M - Real.binEntropy t -
      (1 - t) * Real.log ((M : ℝ) - 1) - (c / 2) * (t - x₀) ^ 2 from
      funext fun t ↦ by simp [g, fanoGapNats_def]]
    convert (((hasDerivAt_const p (Real.log M)).sub
      (Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne)).sub
      (((hasDerivAt_id' p).const_sub 1).mul_const (Real.log ((M : ℝ) - 1)))).sub
      ((((hasDerivAt_id' p).sub_const x₀).fun_pow 2).const_mul (c / 2)) using 1
    dsimp [g']; norm_num; ring
  have hg'_x₀ : g' x₀ = 0 := by
    have h1s : 1 - x₀ = ((M : ℝ) - 1) / M := by
      dsimp [x₀]; field_simp [show (M : ℝ) ≠ 0 by linarith]
    dsimp [g']; rw [sub_self, mul_zero, sub_zero, h1s, Real.log_div (by linarith) (by linarith)]
    dsimp [x₀]; rw [Real.log_inv]; ring
  have hg'_d : HasDerivAt g' 0 x₀ := by
    have hev : deriv Real.binEntropy =ᶠ[𝓝 x₀] fun p ↦ Real.log (1 - p) - Real.log p := by
      filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with p hp
      exact (Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne).deriv
    convert ((((deriv2_binEntropy_inv_card hM).congr_of_eventuallyEq hev.symm).neg).add_const
      (Real.log ((M : ℝ) - 1))).sub
      (by simpa using ((hasDerivAt_id x₀).sub_const x₀).const_mul c) using 1; ring
  have ho : g' =o[𝓝 x₀] fun p ↦ p - x₀ := by simpa [hg'_x₀] using hg'_d.isLittleO
  rw [show (fun p ↦ fanoGapNats M p -
      ((M : ℝ) ^ 2 / (2 * ((M : ℝ) - 1))) * (p - (M : ℝ)⁻¹) ^ 2) = g from
    funext fun p ↦ by dsimp [g, c, x₀]; rw [div_div, mul_comm ((M : ℝ) - 1) 2],
    Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((Asymptotics.isLittleO_iff.mp ho) hε).and (Ioo_mem_nhds hx₀.1 hx₀.2))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδpos, fun p hp ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := Metric.closedBall x₀ (dist p x₀)) (C := ε * |p - x₀|)
    (fun t ht ↦ (hg_d t (hδ (lt_of_le_of_lt
      (Metric.mem_closedBall.mp ht) hp)).2).hasDerivWithinAt)
    (fun t ht ↦ by
      have h1 := (hδ (lt_of_le_of_lt (Metric.mem_closedBall.mp ht) hp)).1
      have h2 : |t - x₀| ≤ |p - x₀| := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp ht
      rw [Real.norm_eq_abs] at h1 ⊢; exact h1.trans (mul_le_mul_of_nonneg_left h2 hε.le))
    (convex_closedBall x₀ _) (Metric.mem_closedBall_self dist_nonneg)
    (Metric.mem_closedBall.mpr le_rfl)
  rw [hg_x₀, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]
  exact hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

/-- Exact second-order Taylor expansion of `fanoGapBits` at $1/M$. -/
theorem fanoGapBits_isLittleO {M : ℕ} (hM : 2 ≤ M) :
    (fun p ↦ fanoGapBits M p -
      ((M : ℝ) ^ 2 / (2 * ((M : ℝ) - 1) * Real.log 2)) * (p - (M : ℝ)⁻¹) ^ 2)
    =o[𝓝 (M : ℝ)⁻¹] (fun p ↦ (p - (M : ℝ)⁻¹) ^ 2) := by
  have hM2 := two_le_cast hM
  refine ((fanoGapNats_isLittleO hM).const_mul_left (Real.log 2)⁻¹).congr_left fun p ↦ ?_
  rw [fanoGapBits_eq_toBits, toBits_def]
  field_simp [show (M : ℝ) - 1 ≠ 0 by linarith, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Asymptotic square-root bound on MAP success probability from the Fano gap in bits. -/
theorem shannon_fano_asymptotic_sqrt {M : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ps I_bits : ℝ} {m : ℕ},
      (M : ℝ)⁻¹ ≤ Ps → Ps ≤ (M : ℝ)⁻¹ + δ → fanoGapBits M Ps ≤ (m : ℝ) * I_bits →
      Ps ≤ (M : ℝ)⁻¹ +
        (1 + ε) * Real.sqrt (2 * Real.log 2 * ((M : ℝ) - 1) * (m : ℝ) / (M : ℝ) ^ 2 * I_bits) := by
  have hM2 := two_le_cast hM; have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := (M : ℝ) ^ 2 / (2 * ((M : ℝ) - 1) * Real.log 2)
  have hCpos : 0 < C := div_pos (sq_pos_of_pos (by linarith : (0 : ℝ) < M)) (by nlinarith)
  set η : ℝ := C * (1 - ((1 + ε) ^ 2)⁻¹)
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (fanoGapBits_isLittleO hM))
      (mul_pos hCpos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith : (1 : ℝ) < (1 + ε) ^ 2)))))
  refine ⟨δ₀ / 2, half_pos hδ₀pos, fun {Ps I_bits} {m} hlo hhi hgap ↦ ?_⟩
  have herr := hδ₀ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq] at herr
  have hlow : C / (1 + ε) ^ 2 * (Ps - (M : ℝ)⁻¹) ^ 2 ≤ fanoGapBits M Ps := by
    have := (abs_le.mp herr).1
    rw [show C / (1 + ε) ^ 2 = C - η by
      dsimp [η]; field_simp [show (1 + ε) ^ 2 ≠ 0 by positivity]; ring]; nlinarith
  have hm := mul_le_mul_of_nonneg_left (hlow.trans hgap)
    (div_pos (sq_pos_of_pos (by linarith : (0 : ℝ) < 1 + ε)) hCpos).le
  rw [show (1 + ε) ^ 2 / C * (C / (1 + ε) ^ 2 * (Ps - (M : ℝ)⁻¹) ^ 2) = (Ps - (M : ℝ)⁻¹) ^ 2 by
      field_simp [hCpos.ne', show (1 + ε) ^ 2 ≠ 0 by positivity],
    show (1 + ε) ^ 2 / C * ((m : ℝ) * I_bits) = (1 + ε) ^ 2 *
      (2 * Real.log 2 * ((M : ℝ) - 1) * (m : ℝ) / (M : ℝ) ^ 2 * I_bits) by
      dsimp [C]; field_simp [show (M : ℝ) - 1 ≠ 0 by linarith, show (M : ℝ) ≠ 0 by linarith]] at hm
  have hsqrt := Real.le_sqrt_of_sq_le hm
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)] at hsqrt
  exact sub_le_iff_le_add'.mp hsqrt

/-! ### Part 3: $\chi^2$-Convolution Bound and Proposition 2 -/

/-- $\chi^2$-divergence of `p` from uniform: $\chi^2(p \| U) = |G| \sum_x (p(x) - |G|^{-1})^2$. -/
noncomputable def chiSqUnif {G : Type*} [Fintype G] (p : PMF G) : ℝ :=
  (Fintype.card G : ℝ) * ∑ x : G, ((p x).toReal - (Fintype.card G : ℝ)⁻¹) ^ 2
theorem chiSqUnif_def {G : Type*} [Fintype G] (p : PMF G) :
    chiSqUnif p = (Fintype.card G : ℝ) * ∑ x : G, ((p x).toReal - (Fintype.card G : ℝ)⁻¹) ^ 2 := by
  rw [chiSqUnif]

theorem chiSqUnif_nonneg {G : Type*} [Fintype G] (p : PMF G) : 0 ≤ chiSqUnif p := by
  rw [chiSqUnif_def]; exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem pmfConv_sub_inv_card {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (p q : PMF G) (x : G) :
    (pmfConv p q x).toReal - (Fintype.card G : ℝ)⁻¹ =
      ∑ i : G, ((p (x + i)).toReal - (Fintype.card G : ℝ)⁻¹) *
        ((q (-i)).toReal - (Fintype.card G : ℝ)⁻¹) := by
  set M : ℝ := (Fintype.card G : ℝ); have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hsp : ∑ i : G, (p (x + i)).toReal = 1 :=
    (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).trans (sum_pmf_toReal p)
  have hsq : ∑ i : G, (q (-i)).toReal = 1 :=
    (Fintype.sum_equiv (Equiv.neg G) _ _ fun _ ↦ rfl).trans (sum_pmf_toReal q)
  rw [pmfConv_toReal, show ∑ i : G, ((p (x + i)).toReal - M⁻¹) * ((q (-i)).toReal - M⁻¹) =
      (∑ i : G, (p (x + i)).toReal * (q (-i)).toReal) - M⁻¹ * (∑ i : G, (p (x + i)).toReal) -
        M⁻¹ * (∑ i : G, (q (-i)).toReal) + ∑ _i : G, M⁻¹ * M⁻¹ by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring,
    hsp, hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ - M⁻¹ = _ - M⁻¹ * 1 - M⁻¹ * 1 + M * (M⁻¹ * M⁻¹); field_simp [hMpos.ne']; ring

/-- Submultiplicativity of $\chi^2$-divergence under convolution on any finite abelian group. -/
theorem chiSqUnif_pmfConv_le {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (p q : PMF G) : chiSqUnif (pmfConv p q) ≤ chiSqUnif p * chiSqUnif q := by
  set M : ℝ := (Fintype.card G : ℝ); rw [chiSqUnif_def, chiSqUnif_def, chiSqUnif_def]
  have hpt : ∀ x : G, ((pmfConv p q x).toReal - M⁻¹) ^ 2 ≤
      (∑ i : G, ((p i).toReal - M⁻¹) ^ 2) * (∑ i : G, ((q i).toReal - M⁻¹) ^ 2) := fun x ↦ by
    rw [pmfConv_sub_inv_card]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : G ↦ (p (x + i)).toReal - M⁻¹) (fun i : G ↦ (q (-i)).toReal - M⁻¹)
    rwa [Fintype.sum_equiv (Equiv.addLeft x) (fun i ↦ ((p (x + i)).toReal - M⁻¹) ^ 2)
        (fun i ↦ ((p i).toReal - M⁻¹) ^ 2) (fun _ ↦ rfl),
      Fintype.sum_equiv (Equiv.neg G) (fun i ↦ ((q (-i)).toReal - M⁻¹) ^ 2)
        (fun i ↦ ((q i).toReal - M⁻¹) ^ 2) (fun _ ↦ rfl)] at hcs
  have hsum : ∑ x : G, ((pmfConv p q x).toReal - M⁻¹) ^ 2 ≤
      M * ((∑ i : G, ((p i).toReal - M⁻¹) ^ 2) * (∑ i : G, ((q i).toReal - M⁻¹) ^ 2)) :=
    (Finset.sum_le_sum fun x _ ↦ hpt x).trans_eq (by simp [M])
  exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Iterated submultiplicativity of $\chi^2$-divergence for $d + 1$ independent summands. -/
theorem chiSqUnif_pmfConvFin_le {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {d : ℕ} (ps : Fin (d + 1) → PMF G) :
    chiSqUnif (pmfConvFin ps) ≤ ∏ i : Fin (d + 1), chiSqUnif (ps i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pmfConvFin_succ, Fin.prod_univ_castSucc]
    exact (chiSqUnif_pmfConv_le _ _).trans
      (mul_le_mul_of_nonneg_right (ih fun i ↦ ps i.castSucc) (chiSqUnif_nonneg _))

private theorem nonneg_of_deriv_mono {a b t : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (ht : t ∈ Icc a b)
    {f f' : ℝ → ℝ} (hf0 : f 0 = 0) (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf'm : ∀ s ∈ Ioo a b, (0 ≤ s → 0 ≤ f' s) ∧ (s ≤ 0 → f' s ≤ 0)) : 0 ≤ f t := by
  rw [← hf0]; rcases le_total 0 t with h0t | ht0
  · exact monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (hfc.mono (Icc_subset_Icc_left ha))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hfd s ⟨lt_of_le_of_lt ha hs.1, hs.2⟩).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; have hs' : s ∈ Ioo a b := ⟨lt_of_le_of_lt ha hs.1, hs.2⟩
        rw [(hfd s hs').deriv]; exact (hf'm s hs').1 hs.1.le)
      ⟨le_rfl, hb⟩ ⟨h0t, ht.2⟩ h0t
  · exact antitoneOn_of_deriv_nonpos (convex_Icc a 0) (hfc.mono (Icc_subset_Icc_right hb))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hfd s ⟨hs.1, lt_of_lt_of_le hs.2 hb⟩).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; have hs' : s ∈ Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 hb⟩
        rw [(hfd s hs').deriv]; exact (hf'm s hs').2 hs.2.le)
      ⟨ht.1, ht0⟩ ⟨ha, le_rfl⟩ ht0

private theorem scalar_kl_quad_bounds {η t : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (ht : |t| ≤ η) :
    t ^ 2 / (2 * (1 + η)) ≤ (1 + t) * Real.log (1 + t) - t ∧
      (1 + t) * Real.log (1 + t) - t ≤ t ^ 2 / (2 * (1 - η)) := by
  have h1d : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s := fun s ↦ by
    simpa using (hasDerivAt_id' s).const_add 1
  have hld : ∀ s ∈ Icc (-η) η, HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 + s)⁻¹ s :=
    fun s hs ↦ by simpa [one_div] using (h1d s).log (by linarith [hs.1] : 1 + s ≠ 0)
  have hφd : ∀ s ∈ Icc (-η) η,
      HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u) - u) (Real.log (1 + s)) s := fun s hs ↦ by
    convert ((h1d s).fun_mul (hld s hs)).fun_sub (hasDerivAt_id' s) using 1
    field_simp [show (1 : ℝ) + s ≠ 0 by linarith [hs.1]]; ring
  have hquad : ∀ (σ c : ℝ), (∀ s ∈ Ioo (-η) η, 0 ≤ σ * ((1 + s)⁻¹ - c)) →
      0 ≤ σ * ((1 + t) * Real.log (1 + t) - t - c / 2 * t ^ 2) := fun σ c hsign ↦ by
    let g : ℝ → ℝ := fun u ↦ σ * ((1 + u) * Real.log (1 + u) - u - c / 2 * u ^ 2)
    let g' : ℝ → ℝ := fun u ↦ σ * (Real.log (1 + u) - c * u)
    have hd : ∀ s ∈ Icc (-η) η, HasDerivAt g (g' s) s := fun s hs ↦ by
      have hq : HasDerivAt (fun u : ℝ ↦ c / 2 * u ^ 2) (c * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul (c / 2) using 1; norm_num; ring
      exact ((hφd s hs).fun_sub hq).const_mul σ
    have hd' : ∀ s ∈ Icc (-η) η, HasDerivAt g' (σ * ((1 + s)⁻¹ - c)) s := fun s hs ↦
      ((hld s hs).fun_sub (by simpa using (hasDerivAt_id' s).const_mul c)).const_mul σ
    have hm : MonotoneOn g' (Icc (-η) η) := monotoneOn_of_deriv_nonneg (convex_Icc (-η) η)
      (fun s hs ↦ (hd' s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd' s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hd' s (Ioo_subset_Icc_self hs)).deriv]
                     exact hsign s hs)
    exact nonneg_of_deriv_mono (by linarith) hη0 (abs_le.mp ht) (by simp [g])
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hd s (Ioo_subset_Icc_self hs)) fun s hs ↦
        ⟨fun h0s ↦ by simpa [g'] using hm ⟨by linarith, hη0⟩ (Ioo_subset_Icc_self hs) h0s,
         fun hs0 ↦ by simpa [g'] using hm (Ioo_subset_Icc_self hs) ⟨by linarith, hη0⟩ hs0⟩
  refine ⟨?_, ?_⟩
  · have := hquad 1 (1 + η)⁻¹ fun s hs ↦ by
      linarith [inv_anti₀ (by linarith [hs.1] : 0 < 1 + s) (by linarith [hs.2] : 1 + s ≤ 1 + η)]
    have : (1 + η)⁻¹ / 2 * t ^ 2 = t ^ 2 / (2 * (1 + η)) := by
      field_simp [show (1 : ℝ) + η ≠ 0 by linarith]
    linarith
  · have := hquad (-1) (1 - η)⁻¹ fun s hs ↦ by
      linarith [inv_anti₀ (by linarith : 0 < 1 - η) (by linarith [hs.1] : 1 - η ≤ 1 + s)]
    have : (1 - η)⁻¹ / 2 * t ^ 2 = t ^ 2 / (2 * (1 - η)) := by
      field_simp [show (1 : ℝ) - η ≠ 0 by linarith]
    linarith

/-- Sharp local quadratic equivalence between Kullback–Leibler divergence to uniform
$\ln |G| - H(p)$ and $\chi^2(p \| U)$ when $p$ is uniformly close to uniform. -/
theorem klUnif_bounds_of_close {G : Type*} [Fintype G] [Nonempty G]
    (p : PMF G) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hclose : ∀ x : G, |(Fintype.card G : ℝ) * (p x).toReal - 1| ≤ η) :
    (1 / (2 * (1 + η))) * chiSqUnif p ≤ Real.log (Fintype.card G) - shannonEntropy p ∧
      Real.log (Fintype.card G) - shannonEntropy p ≤ (1 / (2 * (1 - η))) * chiSqUnif p := by
  set M : ℝ := (Fintype.card G : ℝ); have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let t : G → ℝ := fun x ↦ M * (p x).toReal - 1
  have hsum_t : ∑ x : G, t x = 0 := by
    simp only [t, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pmf_toReal, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]; dsimp [M]; ring
  have hchi : chiSqUnif p = M⁻¹ * ∑ x : G, t x ^ 2 := by
    rw [chiSqUnif_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp [t]; field_simp [hMpos.ne']; ring
  have hkl : Real.log M - shannonEntropy p =
      M⁻¹ * ∑ x : G, ((1 + t x) * Real.log (1 + t x) - t x) := by
    have hpt : ∀ x : G, -(p x).toReal * Real.log (p x).toReal =
        (p x).toReal * Real.log M - M⁻¹ * ((1 + t x) * Real.log (1 + t x)) := fun x ↦ by
      have h1t : 0 < 1 + t x := by linarith [(abs_le.mp (hclose x)).1]
      rw [show (p x).toReal = (1 + t x) / M by dsimp [t]; field_simp [hMpos.ne']; ring,
        Real.log_div h1t.ne' hMpos.ne']; field_simp [hMpos.ne']; ring
    rw [shannonEntropy_def]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pmf_toReal, one_mul,
      ← Finset.mul_sum]; rw [hsum_t, sub_zero]; ring
  rw [hchi, hkl]
  refine ⟨?_, ?_⟩ <;> (
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hMpos).le
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_)
  · linarith [(scalar_kl_quad_bounds hη0 hη1 (hclose x)).1,
      show 1 / (2 * (1 + η)) * t x ^ 2 = t x ^ 2 / (2 * (1 + η)) by ring]
  · linarith [(scalar_kl_quad_bounds hη0 hη1 (hclose x)).2,
      show 1 / (2 * (1 - η)) * t x ^ 2 = t x ^ 2 / (2 * (1 - η)) by ring]

private theorem pmfConvFin_close {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {d : ℕ} (ps : Fin (d + 1) → PMF G) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hclose : ∀ i x, |(Fintype.card G : ℝ) * (ps i x).toReal - 1| ≤ η) :
    ∀ x : G, |(Fintype.card G : ℝ) * (pmfConvFin ps x).toReal - 1| ≤ η := by
  have hstep : ∀ (p q : PMF G), (∀ x, |(Fintype.card G : ℝ) * (p x).toReal - 1| ≤ η) →
      (∀ x, |(Fintype.card G : ℝ) * (q x).toReal - 1| ≤ η) →
      ∀ x, |(Fintype.card G : ℝ) * (pmfConv p q x).toReal - 1| ≤ η := fun p q hp hq x ↦ by
    set M : ℝ := (Fintype.card G : ℝ); have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
    have hb : ∀ (r : PMF G), (∀ z, |M * (r z).toReal - 1| ≤ η) →
        ∀ z, |(r z).toReal - M⁻¹| ≤ η / M := fun r hr z ↦ by
      rw [le_div_iff₀' hMpos, ← abs_of_pos hMpos, ← abs_mul, abs_of_pos hMpos,
        show M * ((r z).toReal - M⁻¹) = M * (r z).toReal - 1 by field_simp [hMpos.ne']]; exact hr z
    rw [show M * (pmfConv p q x).toReal - 1 = M * ((pmfConv p q x).toReal - M⁻¹) by
      field_simp [hMpos.ne'], abs_mul, abs_of_pos hMpos, pmfConv_sub_inv_card]
    have hsum : |∑ i : G, ((p (x + i)).toReal - M⁻¹) * ((q (-i)).toReal - M⁻¹)| ≤
        ∑ _i : G, (η / M) * (η / M) := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hb p hp _) (hb q hq _) (abs_nonneg _)
          (div_nonneg hη0 hMpos.le))
    have hle := (mul_le_mul_of_nonneg_left hsum hMpos.le).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change M * (M * _) = η * η; field_simp [hMpos.ne']); nlinarith
  induction d with
  | zero => simpa using hclose 0
  | succ d ih =>
    rw [pmfConvFin_succ]
    exact hstep _ _ (ih (fun i ↦ ps i.castSucc) (fun i ↦ hclose i.castSucc)) (hclose (Fin.last _))

private theorem measurable_pmfConvFin {G : Type*} [AddCommGroup G] [Finite G]
    {d : ℕ} {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
    (post : ∀ i, Y i → PMF G) (hmeas : ∀ i x, Measurable fun y ↦ (post i y x).toReal) :
    ∀ x : G, Measurable fun y : ∀ i, Y i ↦ (pmfConvFin (fun i ↦ post i (y i)) x).toReal := by
  let _ : Fintype G := Fintype.ofFinite G
  induction d with
  | zero => intro x; simp_rw [pmfConvFin_zero]; exact (hmeas 0 x).comp (measurable_pi_apply 0)
  | succ d ih =>
    intro x; simp_rw [pmfConvFin_succ, pmfConv_toReal]
    exact Finset.measurable_sum _ fun i _ ↦
      ((ih (Y := fun j : Fin (d + 1) ↦ Y j.castSucc) (fun j ↦ post j.castSucc)
        (fun j ↦ hmeas j.castSucc) (x + i)).comp
        (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)).mul
        ((hmeas (Fin.last _) (-i)).comp (measurable_pi_apply (Fin.last _)))

/-- High-noise mutual information bound for $d + 1$ masked shares in bits. -/
theorem mutualInfo_pmfConvFin_le_of_close {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {d : ℕ} {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
    (post : ∀ i, Y i → PMF G) (hmeas : ∀ i x, Measurable fun y ↦ (post i y x).toReal)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hclose : ∀ i y x, |(Fintype.card G : ℝ) * (post i y x).toReal - 1| ≤ η) :
    toBits (Real.log (Fintype.card G) -
        condShannonEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))) ≤
      ((2 * Real.log 2) ^ d * (1 + η) ^ (d + 1) / (1 - η)) *
        ∏ i : Fin (d + 1),
          toBits (Real.log (Fintype.card G) - condShannonEntropy (μ i) (post i)) := by
  set M : ℝ := (Fintype.card G : ℝ); have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcb : ∀ p : PMF G, chiSqUnif p ≤ M * M * 4 := fun p ↦ by
    rw [chiSqUnif_def]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun x _ ↦ ?_)
      (Nat.cast_nonneg _)).trans_eq (by simp [M, mul_assoc])
    have := ENNReal.toReal_nonneg (a := p x); have := pmf_toReal_le_one p x
    have := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card G))
    have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos); nlinarith
  have hm_all := measurable_pmfConvFin post hmeas
  have hm_chi : ∀ i, Measurable fun y : Y i ↦ chiSqUnif (post i y) := fun i ↦ by
    simp_rw [chiSqUnif_def]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun x _ ↦ ((hmeas i x).sub measurable_const).pow_const 2)
  have hint_prod : Integrable
      (fun y : ∀ i, Y i ↦ ∏ i : Fin (d + 1), chiSqUnif (post i (y i))) (Measure.pi μ) :=
    Integrable.of_bound (Finset.measurable_prod _ fun i _ ↦
      (hm_chi i).comp (measurable_pi_apply i)).aestronglyMeasurable ((M * M * 4) ^ (d + 1))
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ chiSqUnif_nonneg _)]
        exact (Finset.prod_le_prod₀ (fun i _ ↦ chiSqUnif_nonneg _)
          (fun i _ ↦ hcb _)).trans_eq (by simp))
  have hstep1 : Real.log M - condShannonEntropy (Measure.pi μ)
      (fun y ↦ pmfConvFin fun i ↦ post i (y i)) ≤
      (1 / (2 * (1 - η))) * ∏ i : Fin (d + 1), ∫ y_i, chiSqUnif (post i y_i) ∂(μ i) := by
    have h1 := integral_mono
      ((integrable_const (Real.log M)).sub (integrable_shannonEntropy _ _ hm_all))
      (hint_prod.const_mul (1 / (2 * (1 - η)))) fun y ↦
      (klUnif_bounds_of_close _ hη0 hη1 (pmfConvFin_close (fun i ↦ post i (y i)) hη0 hη1.le
        (fun i ↦ hclose i (y i)))).2.trans
        (mul_le_mul_of_nonneg_left (chiSqUnif_pmfConvFin_le _) (by positivity))
    rwa [integral_const_sub_shannon (Measure.pi μ) _ hm_all, integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (fun i y_i ↦ chiSqUnif (post i y_i))] at h1
  have hfactor : ∀ i : Fin (d + 1), ∫ y_i, chiSqUnif (post i y_i) ∂(μ i) ≤
      2 * (1 + η) * (Real.log M - condShannonEntropy (μ i) (post i)) := fun i ↦ by
    have h1 := integral_mono (Integrable.of_bound (hm_chi i).aestronglyMeasurable (M * M * 4)
      (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (chiSqUnif_nonneg _)]; exact hcb _))
      (((integrable_const (Real.log M)).sub
        (integrable_shannonEntropy (μ i) (post i) (hmeas i))).const_mul (2 * (1 + η))) fun y_i ↦ by
        have h := mul_le_mul_of_nonneg_left
          (klUnif_bounds_of_close (post i y_i) hη0 hη1 (hclose i y_i)).1
          (by linarith : 0 ≤ 2 * (1 + η))
        rwa [show 2 * (1 + η) * (1 / (2 * (1 + η)) * chiSqUnif (post i y_i)) =
          chiSqUnif (post i y_i) by field_simp [show (2 : ℝ) * (1 + η) ≠ 0 by linarith]] at h
    rwa [integral_const_mul, integral_const_sub_shannon (μ i) (post i) (hmeas i)] at h1
  have hprod_le : ∏ i : Fin (d + 1), ∫ y_i, chiSqUnif (post i y_i) ∂(μ i) ≤
      (2 * (1 + η)) ^ (d + 1) *
        ∏ i : Fin (d + 1), (Real.log M - condShannonEntropy (μ i) (post i)) :=
    (Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ chiSqUnif_nonneg _)
      fun i _ ↦ hfactor i).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hprod_bits : ∏ i : Fin (d + 1), (Real.log M - condShannonEntropy (μ i) (post i)) =
      (Real.log 2) ^ (d + 1) *
        ∏ i : Fin (d + 1), toBits (Real.log M - condShannonEntropy (μ i) (post i)) := by
    simp_rw [toBits_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; field_simp [hlog2.ne']
  rw [toBits_def]
  refine (div_le_div_of_nonneg_right
    (hstep1.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))) hlog2.le).trans_eq ?_
  rw [hprod_bits, mul_pow, pow_succ (2 : ℝ) d, pow_succ (Real.log 2) d, mul_pow]
  field_simp [show (1 : ℝ) - η ≠ 0 by linarith, hlog2.ne']

/-- Exact algebraic identity matching the asymptotic Fano–$\chi^2$ product to `cosadeConst M d`. -/
theorem cosadeConst_sqrt_eq {M d m : ℕ} (hM : 2 ≤ M) {P : ℝ} (hP : 0 ≤ P) :
    Real.sqrt (2 * Real.log 2 * ((M - 1 : ℕ) : ℝ) * (m : ℝ) / (M : ℝ) ^ 2 *
      ((2 * Real.log 2) ^ d * P)) = Real.sqrt (m : ℝ) * cosadeConst M d * Real.sqrt P := by
  have hMpos : (0 : ℝ) < M := by linarith [two_le_cast hM]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2l : (0 : ℝ) < 2 * Real.log 2 := by positivity
  have hcos0 : 0 ≤ cosadeConst M d := by rw [cosadeConst_def]; positivity
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hcos_sq : cosadeConst M d * cosadeConst M d =
      ((M - 1 : ℕ) : ℝ) * (2 * Real.log 2) ^ (d + 1) / (M : ℝ) ^ 2 := by
    rw [cosadeConst_def]
    set a := Real.sqrt ((M - 1 : ℕ) : ℝ); set b := (2 * Real.log 2) ^ (((d + 1 : ℕ) : ℝ) / 2)
    rw [show a * b / M * (a * b / M) = (a * a) * (b * b) / (M : ℝ) ^ 2 by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg _), show b * b = (2 * Real.log 2) ^ (d + 1) by
        dsimp [b]; rw [← Real.rpow_add h2l, add_halves, Real.rpow_natCast]]
  symm
  calc
    _ = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (cosadeConst M d * cosadeConst M d) *
          (Real.sqrt P * Real.sqrt P) := by ring
    _ = (m : ℝ) * (((M - 1 : ℕ) : ℝ) * (2 * Real.log 2) ^ (d + 1) / (M : ℝ) ^ 2) * P := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _), hcos_sq, Real.mul_self_sqrt hP]
    _ = _ := by rw [pow_succ]; ring

private theorem prop2_delta {M d : ℕ} (hM : 2 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {m : ℕ} {c Iall P Ps : ℝ},
      0 ≤ c → c ≤ 1 + ε → 0 ≤ P → Iall ≤ c * ((2 * Real.log 2) ^ d * P) →
      (M : ℝ)⁻¹ ≤ Ps → Ps ≤ (M : ℝ)⁻¹ + δ → fanoGapBits M Ps ≤ (m : ℝ) * Iall →
      Ps ≤ (M : ℝ)⁻¹ + (1 + ε) * Real.sqrt (m : ℝ) * cosadeConst M d * Real.sqrt P := by
  set ε₁ : ℝ := Real.sqrt (1 + ε) - 1
  have hε₁ : 0 < ε₁ := by
    have : (1 : ℝ) < Real.sqrt (1 + ε) := by rw [Real.lt_sqrt zero_le_one]; linarith
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := shannon_fano_asymptotic_sqrt hM hε₁
  refine ⟨δ, hδpos, fun {m c Iall P Ps} hc0 hc hP0 hIall hlo hhi hgap ↦ ?_⟩
  have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcos0 : 0 ≤ cosadeConst M d := by rw [cosadeConst_def]; positivity
  have hrad : 2 * Real.log 2 * ((M : ℝ) - 1) * (m : ℝ) / (M : ℝ) ^ 2 * Iall ≤
      c * (2 * Real.log 2 * ((M - 1 : ℕ) : ℝ) * (m : ℝ) / (M : ℝ) ^ 2 *
        ((2 * Real.log 2) ^ d * P)) := by
    rw [← hMsub]; linarith [mul_le_mul_of_nonneg_left hIall (by positivity :
      0 ≤ 2 * Real.log 2 * ((M - 1 : ℕ) : ℝ) * (m : ℝ) / (M : ℝ) ^ 2)]
  have hle : Real.sqrt (2 * Real.log 2 * ((M : ℝ) - 1) * (m : ℝ) / (M : ℝ) ^ 2 * Iall) ≤
      Real.sqrt (1 + ε) * (Real.sqrt (m : ℝ) * cosadeConst M d * Real.sqrt P) :=
    ((Real.sqrt_le_sqrt hrad).trans_eq
      (by rw [Real.sqrt_mul hc0, cosadeConst_sqrt_eq hM hP0])).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc) (by positivity))
  have hsqrt := hδ hlo hhi hgap
  rw [show 1 + ε₁ = Real.sqrt (1 + ε) by dsimp [ε₁]; ring] at hsqrt
  have hsq : Real.sqrt (1 + ε) * (Real.sqrt (1 + ε) *
      (Real.sqrt (m : ℝ) * cosadeConst M d * Real.sqrt P)) =
      (1 + ε) * Real.sqrt (m : ℝ) * cosadeConst M d * Real.sqrt P := by
    rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]; ring
  linarith [mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (1 + ε))]

/-- **Proposition 2**: high-noise asymptotic bound on the MAP success probability $\mathbb{P}_s$
from Shannon mutual information across $d + 1$ independent masked shares. -/
theorem prop2_cosade_comparison {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {d : ℕ} {Y : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
    (hM : 2 ≤ Fintype.card G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
      (post : ∀ i, Y i → PMF G),
      (∀ i x, Measurable fun y ↦ (post i y x).toReal) →
      (∀ i y x, |(Fintype.card G : ℝ) * (post i y x).toReal - 1| ≤ η) →
      ∀ {m : ℕ} {Ps : ℝ},
        (Fintype.card G : ℝ)⁻¹ ≤ Ps → Ps ≤ (Fintype.card G : ℝ)⁻¹ + δ →
        fanoGapBits (Fintype.card G) Ps ≤
          (m : ℝ) * toBits (Real.log (Fintype.card G) -
            condShannonEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))) →
        Ps ≤ (Fintype.card G : ℝ)⁻¹ +
          (1 + ε) * Real.sqrt (m : ℝ) * cosadeConst (Fintype.card G) d *
            Real.sqrt (∏ i : Fin (d + 1),
              toBits (Real.log (Fintype.card G) - condShannonEntropy (μ i) (post i))) := by
  obtain ⟨δ, hδpos, hδ⟩ := prop2_delta (d := d) hM hε
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (d + 1) / (1 - t)) 0 :=
    ((continuous_const.add continuous_id).pow (d + 1)).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds (by simp [hε] : (1 + (0 : ℝ)) ^ (d + 1) / (1 - 0) < 1 + ε)))
  set η : ℝ := min (r / 2) (1 / 2)
  have hηpos : 0 < η := lt_min (half_pos hrpos) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη_b : (1 + η) ^ (d + 1) / (1 - η) ≤ 1 + ε :=
    (hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hηpos]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrpos))).le
  refine ⟨δ, hδpos, η, hηpos, fun μ _ post hmeas hclose {m Ps} hlo hhi hgap ↦
    hδ (by positivity) hη_b (Finset.prod_nonneg fun i _ ↦ ?_) ?_ hlo hhi hgap⟩
  · rw [toBits_def]; refine div_nonneg ?_ (Real.log_pos (by norm_num)).le
    have hle : condShannonEntropy (μ i) (post i) ≤ Real.log (Fintype.card G) := by
      rw [condShannonEntropy_def]
      exact (integral_mono (integrable_shannonEntropy (μ i) (post i) (hmeas i))
        (integrable_const _) fun y ↦ shannonEntropy_le_log_card (post i y)).trans_eq (by simp)
    linarith
  · convert mutualInfo_pmfConvFin_le_of_close μ post hmeas hηpos.le hη1 hclose using 1; ring

/-! #### Unconditional Binary ($M = 2$) Version via Wyner–Ziv Mrs. Gerber's Lemma -/

private theorem binary_pinsker_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 2 ≤ Real.log 2 - Real.binEntropy ((1 - x) / 2) := by
  let f : ℝ → ℝ := fun t ↦ Real.log 2 - Real.binEntropy ((1 - t) / 2) - t ^ 2 / 2
  let f' : ℝ → ℝ := fun t ↦ (1 / 2) * (Real.log (1 + t) - Real.log (1 - t)) - t
  have hfd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hbin : HasDerivAt (fun s : ℝ ↦ Real.binEntropy ((1 - s) / 2))
        ((Real.log (1 - (1 - t) / 2) - Real.log ((1 - t) / 2)) * (-1 / 2)) t :=
      (Real.hasDerivAt_binEntropy (by linarith [ht.2]) (by linarith [ht.1])).comp t
        (by simpa using ((hasDerivAt_id' t).const_sub 1).div_const 2)
    convert ((hasDerivAt_const t (Real.log 2)).fun_sub hbin).fun_sub
      (by convert (hasDerivAt_pow 2 t).div_const 2 using 1; norm_num :
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t) using 1
    rw [show 1 - (1 - t) / 2 = (1 + t) / 2 by ring,
      Real.log_div (by linarith [ht.1]) (by norm_num),
      Real.log_div (by linarith [ht.2]) (by norm_num)]; dsimp [f']; ring
  have hf'd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt f' (s ^ 2 / (1 - s ^ 2)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id' s).const_add 1).log (by linarith [hs.1] : 1 + s ≠ 0)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((-1) / (1 - s)) s := by
      simpa using ((hasDerivAt_id' s).const_sub 1).log (by linarith [hs.2] : 1 - s ≠ 0)
    have htot := ((h1.fun_sub h2).const_mul (1 / 2)).fun_sub (hasDerivAt_id' s)
    rwa [show 1 / 2 * (1 / (1 + s) - (-1) / (1 - s)) - 1 = s ^ 2 / (1 - s ^ 2) by
      field_simp [show 1 + s ≠ 0 by linarith [hs.1], show 1 - s ≠ 0 by linarith [hs.2],
        show 1 - s ^ 2 ≠ 0 by nlinarith [hs.1, hs.2]]; ring] at htot
  have h0 : 0 ≤ f x := nonneg_of_deriv_mono le_rfl zero_le_one ⟨hx0, hx1⟩
    (by dsimp [f]; rw [sub_zero, zero_pow two_ne_zero, zero_div, sub_zero,
          show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv, sub_self])
    (((continuous_const.sub (Real.binEntropy_continuous.comp
      ((continuous_const.sub continuous_id).div_const 2))).sub
      ((continuous_pow 2).div_const 2)).continuousOn) hfd fun s hs ↦
      ⟨fun _ ↦ by
        have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun u hu ↦ (hf'd u ⟨hu.1, hu.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt)
          (fun u hu ↦ by
            rw [interior_Icc] at hu
            exact (hf'd u ⟨hu.1.le, hu.2.trans hs.2⟩).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            rw [interior_Icc] at hu; rw [(hf'd u ⟨hu.1.le, hu.2.trans hs.2⟩).deriv]
            exact div_nonneg (sq_nonneg u) (by nlinarith [hu.1, hu.2, hs.2]))
        simpa [f'] using hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le,
       fun hs0 ↦ by linarith [hs.1]⟩
  dsimp [f] at h0; linarith

private theorem thm4_wynerZiv_mgl_fin {d : ℕ} {Y : Fin (d + 1) → Type*}
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
    (post : ∀ i, Y i → PMF (ZMod 2)) (hmeas : ∀ i, Measurable fun y ↦ (post i y 0).toReal) :
    Real.binEntropy ((1 - ∏ i : Fin (d + 1),
        (1 - 2 * binEntropyInv (condShannonEntropy (μ i) (post i)))) / 2) ≤
      condShannonEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) := by
  induction d with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    have hcond : condShannonEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) =
        condShannonEntropy (μ 0) (post 0) := by
      rw [condShannonEntropy_def, condShannonEntropy_def]
      simpa using (MeasureTheory.measurePreserving_piUnique μ).integral_comp'
        (g := fun y₀ ↦ shannonEntropy (post default y₀))
    rw [hcond, Fin.prod_univ_one,
      show (1 - (1 - 2 * binEntropyInv (condShannonEntropy (μ 0) (post 0)))) / 2 =
        binEntropyInv (condShannonEntropy (μ 0) (post 0)) by ring,
      binEntropy_binEntropyInv (condShannonEntropy_zmod2_mem (μ 0) (post 0) (hmeas 0))]
  | succ d ih =>
    set l : Fin (d + 2) := Fin.last (d + 1)
    set μInit := Measure.pi fun j : Fin (d + 1) ↦ μ (l.succAbove j)
    set postInit : (∀ j : Fin (d + 1), Y (l.succAbove j)) → PMF (ZMod 2) :=
      fun y ↦ pmfConvFin fun j ↦ post (l.succAbove j) (y j)
    have hmeas_all : ∀ i x, Measurable fun y ↦ (post i y x).toReal := fun i x ↦ by
      fin_cases x
      · exact hmeas i
      · have heq : (fun y ↦ (post i y 1).toReal) = fun y ↦ 1 - (post i y 0).toReal :=
          funext fun y ↦ by
            have hsum := sum_pmf_toReal (post i y)
            rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
              Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum; linarith
        simpa [Fin.mk_one] using (heq ▸ measurable_const.sub (hmeas i))
    have hmeas_init := measurable_pmfConvFin (fun j ↦ post (l.succAbove j))
      (fun j ↦ hmeas_all (l.succAbove j)) 0
    have hcond_eq : condShannonEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i)) =
        condShannonEntropy ((μ l).prod μInit) (fun p ↦ pmfConv (post l p.1) (postInit p.2)) := by
      rw [condShannonEntropy_def, condShannonEntropy_def,
        ← (MeasureTheory.measurePreserving_piFinSuccAbove μ l).integral_comp'
          (g := fun p ↦ shannonEntropy (pmfConv (post l p.1) (postInit p.2)))]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have harg : (fun j : Fin (d + 1) ↦ post j.castSucc (y j.castSucc)) =
          fun j ↦ post (l.succAbove j) (y (l.succAbove j)) := funext fun j ↦
        (show ∀ a b : Fin (d + 2), a = b → post a (y a) = post b (y b) from by
          rintro a _ rfl; rfl) _ _ (Fin.succAbove_last_apply j).symm
      simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk,
        Fin.removeNth, pmfConvFin_succ, postInit, shannonEntropy_pmfConv_zmod2, binaryConv_comm,
        harg, l]
    rw [hcond_eq]
    have hmgl := thm4_wynerZiv_mgl (μ l) μInit (post l) postInit (hmeas l) hmeas_init
    have hih := ih (fun j ↦ μ (l.succAbove j)) (fun j ↦ post (l.succAbove j))
      (fun j ↦ hmeas (l.succAbove j))
    set p : Fin (d + 2) → ℝ := fun i ↦ binEntropyInv (condShannonEntropy (μ i) (post i))
    set xInit := ∏ j : Fin (d + 1), (1 - 2 * p (l.succAbove j))
    have hp_m : ∀ i, p i ∈ Icc (0 : ℝ) (1 / 2) := fun i ↦
      binEntropyInv_mem (condShannonEntropy_zmod2_mem (μ i) (post i) (hmeas i))
    have hxI : xInit ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun j _ ↦ by linarith [(hp_m (l.succAbove j)).2],
        (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ))
          (fun j _ ↦ by linarith [(hp_m (l.succAbove j)).2])
          (fun j _ ↦ by linarith [(hp_m (l.succAbove j)).1])).trans_eq (by simp)⟩
    have hmono := monotoneOn_gerberShannon ⟨(hp_m l).1, by linarith [(hp_m l).2]⟩
      ⟨Real.binEntropy_nonneg (by linarith [hxI.2]) (by linarith [hxI.1]),
        Real.binEntropy_le_log_two⟩ (condShannonEntropy_zmod2_mem μInit postInit hmeas_init) hih
    have hgerb : gerberShannon (p l) (Real.binEntropy ((1 - xInit) / 2)) =
        Real.binEntropy ((1 - ∏ i : Fin (d + 2), (1 - 2 * p i)) / 2) := by
      rw [gerberShannon_binEntropy _ ⟨by linarith [hxI.2], by linarith [hxI.1]⟩, binaryConv_def,
        Fin.prod_univ_castSucc, show xInit = ∏ j : Fin (d + 1), (1 - 2 * p j.castSucc) from
          Finset.prod_congr rfl fun j _ ↦ by simp only [l, Fin.succAbove_last_apply]]
      congr 1; dsimp only [l]; ring
    rw [← hgerb]
    exact hmono.trans (Eq.trans_le (by rw [gerberShannon_def, binaryConv_comm]) hmgl)

/-- Unconditional binary ($M = 2$) Proposition 2 via Wyner–Ziv Mrs. Gerber's Lemma
(`thm4_wynerZiv_mgl`), requiring no pointwise uniform closeness hypothesis on posteriors. -/
theorem prop2_cosade_comparison_zmod2 {d : ℕ} {Y : Fin (d + 1) → Type*}
    [∀ i, MeasurableSpace (Y i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ γ > 0, ∀ (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]
      (post : ∀ i, Y i → PMF (ZMod 2)),
      (∀ i, Measurable fun y ↦ (post i y 0).toReal) →
      (∏ i : Fin (d + 1), toBits (Real.log 2 - condShannonEntropy (μ i) (post i))) ≤ γ →
      ∀ {m : ℕ} {Ps : ℝ},
        (2 : ℝ)⁻¹ ≤ Ps → Ps ≤ (2 : ℝ)⁻¹ + δ →
        fanoGapBits 2 Ps ≤
          (m : ℝ) * toBits (Real.log 2 -
            condShannonEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))) →
        Ps ≤ (2 : ℝ)⁻¹ +
          (1 + ε) * Real.sqrt (m : ℝ) * cosadeConst 2 d *
            Real.sqrt (∏ i : Fin (d + 1),
              toBits (Real.log 2 - condShannonEntropy (μ i) (post i))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨δ, hδpos, hδ⟩ := prop2_delta (M := 2) (d := d) le_rfl hε
  set η : ℝ := ε / (1 + ε)
  have hηpos : 0 < η := div_pos hε (by linarith)
  have hη1 : η < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set γ : ℝ := η ^ 2 / (2 * Real.log 2) ^ (d + 1)
  refine ⟨δ, hδpos, γ, div_pos (sq_pos_of_pos hηpos) (by positivity),
    fun μ _ post hmeas hPsmall {m Ps} hlo hhi hgap ↦ ?_⟩
  set P := ∏ i : Fin (d + 1), toBits (Real.log 2 - condShannonEntropy (μ i) (post i))
  set p : Fin (d + 1) → ℝ := fun i ↦ binEntropyInv (condShannonEntropy (μ i) (post i))
  set xAll := ∏ i : Fin (d + 1), (1 - 2 * p i)
  have hxAll0 : 0 ≤ xAll := Finset.prod_nonneg fun i _ ↦ by
    linarith [(binEntropyInv_mem (condShannonEntropy_zmod2_mem (μ i) (post i) (hmeas i))).2]
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ by
    rw [toBits_def]
    exact div_nonneg (sub_nonneg.mpr (condShannonEntropy_zmod2_mem (μ i) (post i) (hmeas i)).2)
      hlog2.le
  have hxAll_sq : xAll ^ 2 ≤ (2 * Real.log 2) ^ (d + 1) * P := by
    have hfac : ∀ i, (1 - 2 * p i) ^ 2 ≤
        (2 * Real.log 2) * toBits (Real.log 2 - condShannonEntropy (μ i) (post i)) := fun i ↦ by
      have hH := condShannonEntropy_zmod2_mem (μ i) (post i) (hmeas i)
      have hp := binEntropyInv_mem hH
      have hpin := binary_pinsker_lower (x := 1 - 2 * p i) (by linarith [hp.2]) (by linarith [hp.1])
      rw [show (1 - (1 - 2 * p i)) / 2 = p i by ring, binEntropy_binEntropyInv hH] at hpin
      rw [toBits_def, show 2 * Real.log 2 * ((Real.log 2 - condShannonEntropy (μ i) (post i)) /
        Real.log 2) = 2 * (Real.log 2 - condShannonEntropy (μ i) (post i)) by
        field_simp [hlog2.ne']]; linarith
    dsimp only [xAll]; rw [← Finset.prod_pow]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ hfac i).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hxAll_le : xAll ≤ η := by
    have hmul := mul_le_mul_of_nonneg_left hPsmall (by positivity : 0 ≤ (2 * Real.log 2) ^ (d + 1))
    rw [show (2 * Real.log 2) ^ (d + 1) * γ = η ^ 2 by dsimp [γ]; field_simp] at hmul; nlinarith
  have hup : Real.log 2 - Real.binEntropy ((1 - xAll) / 2) ≤ xAll ^ 2 / (2 * (1 - η)) := by
    have h1 := (scalar_kl_quad_bounds hηpos.le hη1 (t := -xAll)
      (by rwa [abs_neg, abs_of_nonneg hxAll0])).2
    have h2 := (scalar_kl_quad_bounds hηpos.le hη1 (t := xAll) (by rwa [abs_of_nonneg hxAll0])).2
    have hbin : Real.log 2 - Real.binEntropy ((1 - xAll) / 2) =
        (((1 - xAll) * Real.log (1 - xAll) + xAll) +
          ((1 + xAll) * Real.log (1 + xAll) - xAll)) / 2 := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [Real.negMulLog_def]
      rw [show 1 - (1 - xAll) / 2 = (1 + xAll) / 2 by ring,
        Real.log_div (by linarith : 1 - xAll ≠ 0) (by norm_num),
        Real.log_div (by linarith : 1 + xAll ≠ 0) (by norm_num)]; ring
    rw [show 1 + -xAll = 1 - xAll by ring, show (-xAll) ^ 2 = xAll ^ 2 by ring,
      sub_neg_eq_add] at h1; linarith
  have hIall : toBits (Real.log 2 -
      condShannonEntropy (Measure.pi μ) (fun y ↦ pmfConvFin fun i ↦ post i (y i))) ≤
      (1 + ε) * ((2 * Real.log 2) ^ d * P) := by
    have hmgl := thm4_wynerZiv_mgl_fin μ post hmeas; rw [toBits_def]
    refine (div_le_div_of_nonneg_right ((show Real.log 2 - condShannonEntropy (Measure.pi μ)
      (fun y ↦ pmfConvFin fun i ↦ post i (y i)) ≤ xAll ^ 2 / (2 * (1 - η)) by linarith).trans
      (div_le_div_of_nonneg_right hxAll_sq (by linarith))) hlog2.le).trans_eq ?_
    rw [pow_succ, show 1 - η = (1 + ε)⁻¹ by
      dsimp [η]; field_simp [show (1 : ℝ) + ε ≠ 0 by linarith]; ring]
    field_simp [hlog2.ne', show (1 : ℝ) + ε ≠ 0 by linarith]
  simpa using hδ (by linarith) le_rfl hP0 hIall (by simpa using hlo) (by simpa using hhi) hgap

/-! ### Part 4: Toy Example -/

/-- Uniform PMF on a finite nonempty alphabet `G`. -/
noncomputable def toyUniformPmf (G : Type*) [Fintype G] [Nonempty G] : PMF G :=
  PMF.ofFintype (fun _ : G ↦ (Fintype.card G : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))
theorem toyUniformPmf_toReal {G : Type*} [Fintype G] [Nonempty G] (x : G) :
    (toyUniformPmf G x).toReal = (Fintype.card G : ℝ)⁻¹ := by
  rw [toyUniformPmf, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Transition probabilities $p_{Y|X}(y \mid x)$ of the toy channel. -/
noncomputable def toyChannel {G : Type*} [Fintype G] [DecidableEq G] (x y : G) : ℝ :=
  if y = x then 0 else ((Fintype.card G : ℝ) - 1)⁻¹
theorem toyChannel_def {G : Type*} [Fintype G] [DecidableEq G] (x y : G) :
    toyChannel x y = if y = x then 0 else ((Fintype.card G : ℝ) - 1)⁻¹ := by rw [toyChannel]

/-- Posterior distribution $P_{X|Y}(\cdot \mid y)$ of the toy channel under a uniform prior. -/
noncomputable def toyPosterior {G : Type*} [Fintype G] [DecidableEq G]
    (hM : 2 ≤ Fintype.card G) (y : G) : PMF G :=
  PMF.ofFintype (fun x : G ↦ if x = y then 0 else (((Fintype.card G - 1 : ℕ) : ℝ≥0∞))⁻¹) (by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]; simp only [ite_true, zero_add]
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right_iff.mpr (Finset.ne_of_mem_erase hx).elim,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (by omega : Fintype.card G - 1 ≠ 0))
      (ENNReal.natCast_ne_top _))
theorem toyPosterior_toReal {G : Type*} [Fintype G] [DecidableEq G]
    (hM : 2 ≤ Fintype.card G) (y x : G) :
    (toyPosterior hM y x).toReal = if x = y then 0 else ((Fintype.card G : ℝ) - 1)⁻¹ := by
  rw [toyPosterior, PMF.ofFintype_apply]; split_ifs
  · simp
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one]

/-- Bayes' rule verification for the toy channel under a uniform prior on `G`. -/
theorem toyChannel_bayes {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
    (hM : 2 ≤ Fintype.card G) (x y : G) :
    (toyUniformPmf G x).toReal * toyChannel x y =
      (toyUniformPmf G y).toReal * (toyPosterior hM y x).toReal := by
  rw [toyChannel_def, toyPosterior_toReal hM, toyUniformPmf_toReal, toyUniformPmf_toReal]
  by_cases hxy : x = y <;> simp [hxy, Ne.symm]

/-- **Toy example**: for uniform $X$ on a finite alphabet `G` of size $M \ge 2$ and $Y$ uniform on
$\{y \in G \mid y \ne X\}$, both Shannon mutual information and max-information equal
$\log(M / (M - 1))$. -/
theorem toyExample_mutualInfo_eq_maxInfo {G : Type*} [Fintype G] [Nonempty G]
    [DecidableEq G] [MeasurableSpace G] (hM : 2 ≤ Fintype.card G) :
    Real.log (Fintype.card G) -
        condShannonEntropy (toyUniformPmf G).toMeasure (toyPosterior hM) =
      Real.log ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) ∧
    maxInfoDiscrete (toyUniformPmf G) toyChannel =
      Real.log ((Fintype.card G : ℝ) / ((Fintype.card G : ℝ) - 1)) := by
  have hM2 := two_le_cast hM; have hMpos : (0 : ℝ) < Fintype.card G := by linarith
  have hM1pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by linarith
  have hH_c : ∀ y : G, shannonEntropy (toyPosterior hM y) = Real.log ((Fintype.card G : ℝ) - 1) :=
    fun y ↦ by
      rw [shannonEntropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      simp only [toyPosterior_toReal hM y y, ↓reduceIte, neg_zero, zero_mul, zero_add]
      rw [Finset.sum_congr rfl fun x hx ↦ (by
          rw [toyPosterior_toReal hM y x,
            ite_eq_right_iff.mpr (Finset.ne_of_mem_erase hx).elim, Real.log_inv]; ring :
          -(toyPosterior hM y x).toReal * Real.log (toyPosterior hM y x).toReal =
            ((Fintype.card G : ℝ) - 1)⁻¹ * Real.log ((Fintype.card G : ℝ) - 1)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one,
        ← mul_assoc, mul_inv_cancel₀ hM1pos.ne', one_mul]
  constructor
  · rw [condShannonEntropy_def]; simp_rw [hH_c]
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      Real.log_div hMpos.ne' hM1pos.ne']
  · rw [maxInfoDiscrete_def]
    have hsup : ∀ y : G, Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ if 0 < (toyUniformPmf G x).toReal then toyChannel x y else 0) =
        ((Fintype.card G : ℝ) - 1)⁻¹ := fun y ↦ by
      have hp : ∀ x : G, 0 < (toyUniformPmf G x).toReal := fun x ↦ by
        rw [toyUniformPmf_toReal]; exact inv_pos.mpr hMpos
      refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (hp x)).elim, toyChannel_def]
        split_ifs
        · exact (inv_pos.mpr hM1pos).le
        · exact le_rfl
      · obtain ⟨x, hx⟩ : (Finset.univ.erase y).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          omega
        refine (show ((Fintype.card G : ℝ) - 1)⁻¹ =
            if 0 < (toyUniformPmf G x).toReal then toyChannel x y else 0 by
          rw [ite_eq_left_iff.mpr fun h ↦ (h (hp x)).elim, toyChannel_def,
            ite_eq_right_iff.mpr (Finset.ne_of_mem_erase hx).symm.elim]).trans_le
          (Finset.le_sup' (f := fun z ↦
            if 0 < (toyUniformPmf G z).toReal then toyChannel z y else 0) (Finset.mem_univ x))
    simp_rw [hsup, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]

end Papers.arxiv_2305_06276
