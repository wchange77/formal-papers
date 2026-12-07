module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability",
   arXiv:2511.12803 (v1), https://arxiv.org/abs/2511.12803. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2511_12803.ProblemFormulation

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Universal Lower Bound on Finite-Horizon Quickest Change Detection Latency

This module formalizes, under standard Lean axioms, divergence strictness inequalities,
false-alarm window pigeonhole bounds, finite-window change-of-measure and Markov bounds, latency
divergence with horizon, and the universal asymptotic latency lower bound.

## Main declarations

* `toReal_klDiv_densityMeasure`, `one_lt_integral_lrRatio_densityMeasure`, `kConst_pos`,
  `klDivergenceDensity_pos`, `klDivergenceDensity_lt_kConst`: `klDiv` bridge and `0 < D < K`.
* `exists_window_measureReal_le_div_floor`, `exists_pos_window_measureReal_le`: window pigeonhole.
* `eventHighLLR`, `eventLowLLR`, `one_sub_probInfty_sub_le_delay`, `probChange_eventLowLLR_le`,
  `probChange_eventHighLLR_le`, `nonasymptotic_delay_tradeoff`, `latency_ge_div_tilde_c`:
  detection-window events and non-asymptotic trade-off bounds.
* `tendsto_latency_atTop`, `tendsto_latency_const_atTop`, `asymptotic_lower_bound_latency`,
  `asymptotic_lower_bound_latency_const`, `eventually_latency_ge_mul_log`,
  `log_isBigO_latency_of_poly`: universal lower bound and polynomial-decay scaling.

## Source correspondence

* Section 3 (`\label{sec:low_bound}`, lines 144–156) and Section 4.1, Remark 1 (lines 276–277):
  Equation (4) (`\label{eq:C_const}`), `K > D(f₁ ‖ f₀) > 0` (`toReal_klDiv_densityMeasure`,
  `kConst_pos`, `klDivergenceDensity_pos`, `klDivergenceDensity_lt_kConst`), Theorem 1
  (`\label{thm:low_bound_latency}`, `\label{eq:d_lower}`, `asymptotic_lower_bound_latency`,
  `asymptotic_lower_bound_latency_const`, `eventually_latency_ge_mul_log`), and Remark 1
  polynomial-decay `Ω(log T)` lower bound (`log_isBigO_latency_of_poly`).
* Appendix B (`\label{sec:thm1}`, lines 701–840): Equations (15)–(17) (`\label{eq:Bc}`,
  `\label{eq:thm_1_sketch_1}`, `eventHighLLR`, `eventLowLLR`, `one_sub_probInfty_sub_le_delay`),
  Lemma 2 (`\label{lem:LowBoundFA}`, `\label{eq:FA_window}`,
  `exists_window_measureReal_le_div_floor`, `exists_pos_window_measureReal_le`), Equations
  (21)–(28) (`\label{eq:thm_1_sketch_2}`, `\label{eq:thm_1_sketch_3}`,
  `\label{eq:thm_1_sketch_4}`, `\label{eq:thm_1_sketch_6}`, `\label{eq:thm_1_sketch_7}`,
  `probChange_eventLowLLR_le`, `probChange_eventHighLLR_le`, `nonasymptotic_delay_tradeoff`,
  `latency_ge_div_tilde_c`), and Lemma 3 (`\label{lem:d_inf}`, `tendsto_latency_atTop`,
  `tendsto_latency_const_atTop`).
-/

public section

namespace Papers.arxiv_2511_12803

open MeasureTheory hiding llr
open Measure ProbabilityTheory Filtration Finset Filter Asymptotics
open scoped ENNReal NNReal Topology

/-! ### Canonical Kullback–Leibler Bridge and Strict Positivity of `D(f₁ ‖ f₀)` and `K` -/

section DivergenceStrictness

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {lam : Measure 𝓧} {f₀ f₁ : 𝓧 → ℝ}

private theorem integral_pos_densityMeasure_of_nonneg (hf : IsPositiveDensity lam f₁)
    {g : 𝓧 → ℝ} (hg_nn : 0 ≤ g) (hg_int : Integrable g (densityMeasure lam f₁))
    (hg_ne : ¬ (g =ᵐ[lam] 0)) : 0 < ∫ x, g x ∂(densityMeasure lam f₁) := by
  refine lt_of_le_of_ne (integral_nonneg hg_nn) fun h_zero ↦ hg_ne ?_
  have h_ac : lam ≪ densityMeasure lam f₁ := by
    rw [densityMeasure_def]
    exact withDensity_absolutelyContinuous' hf.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hf.pos x)).ne')
  exact h_ac.ae_le ((integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp h_zero.symm)

/-- Bridge from `InformationTheory.klDiv` to `klDivergenceDensity` for positive densities. -/
theorem toReal_klDiv_densityMeasure (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) :
    (InformationTheory.klDiv (densityMeasure lam f₁) (densityMeasure lam f₀)).toReal =
      klDivergenceDensity lam f₀ f₁ := by
  have := hf₀.isProbabilityMeasure; have := hf₁.isProbabilityMeasure
  have h_wd := hf₀.densityMeasure_eq_withDensity_lrRatio f₁
  have h_ac : densityMeasure lam f₁ ≪ densityMeasure lam f₀ :=
    h_wd ▸ withDensity_absolutelyContinuous (densityMeasure lam f₀) _
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac (by rw [measure_univ, measure_univ]),
    klDivergenceDensity_def]
  have h_rn₀ := Measure.rnDeriv_withDensity (densityMeasure lam f₀)
    (measurable_lrRatio hf₀ hf₁).ennreal_ofReal
  rw [← h_wd] at h_rn₀; refine integral_congr_ae ?_; filter_upwards [h_ac.ae_le h_rn₀] with x hx
  rw [MeasureTheory.llr_def]; dsimp only
  rw [hx, ENNReal.toReal_ofReal (lrRatio_nonneg hf₀ hf₁ x), ← llr_eq_log_lrRatio]

/-- Strict second-moment inequality `1 < ∫ x, lrRatio f₀ f₁ x ∂(densityMeasure lam f₁)`. -/
theorem one_lt_integral_lrRatio_densityMeasure (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀))
    (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁)) :
    1 < ∫ x, lrRatio f₀ f₁ x ∂(densityMeasure lam f₁) := by
  have := hf₁.isProbabilityMeasure
  let g : 𝓧 → ℝ := fun x ↦ (lrRatio f₀ f₁ x - 1) ^ 2 / lrRatio f₀ f₁ x
  have hg_nn : 0 ≤ g := fun x ↦ div_nonneg (sq_nonneg _) (lrRatio_nonneg hf₀ hf₁ x)
  have h_inv_int := hf₁.integrable_lrRatio_densityMeasure hf₀
  have h_sub2 : Integrable (fun x ↦ 2 - lrRatio f₁ f₀ x) (densityMeasure lam f₁) :=
    (integrable_const (2 : ℝ)).sub h_inv_int
  have hg_pt : ∀ x, g x = lrRatio f₀ f₁ x - (2 - lrRatio f₁ f₀ x) := fun x ↦ by
    have hu : 0 < lrRatio f₀ f₁ x := lrRatio_pos hf₀ hf₁ x
    have h_mul : lrRatio f₀ f₁ x * lrRatio f₁ f₀ x = 1 := by
      simp only [lrRatio_apply]
      rw [div_mul_div_cancel₀ (hf₀.ne_zero x), div_self (hf₁.ne_zero x)]
    dsimp only [g]; rw [div_eq_iff hu.ne']; nlinarith
  have hg_int := (h_lr.sub h_sub2).congr (Eventually.of_forall fun x ↦ (hg_pt x).symm)
  have hg_val : ∫ x, g x ∂(densityMeasure lam f₁) =
      (∫ x, lrRatio f₀ f₁ x ∂(densityMeasure lam f₁)) - 1 := by
    rw [integral_congr_ae (Eventually.of_forall hg_pt), integral_sub h_lr h_sub2,
      integral_sub (integrable_const (2 : ℝ)) h_inv_int, integral_const, probReal_univ, one_smul,
      hf₁.integral_lrRatio_densityMeasure hf₀]; ring
  have hg_pos : 0 < ∫ x, g x ∂(densityMeasure lam f₁) := by
    refine integral_pos_densityMeasure_of_nonneg hf₁ hg_nn hg_int fun h_ae ↦ h_neq ?_
    filter_upwards [h_ae] with x hx
    have h_sq := (div_eq_zero_iff.mp hx).resolve_right (lrRatio_ne_zero hf₀ hf₁ x)
    have h_one : lrRatio f₀ f₁ x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h_sq)
    rwa [lrRatio_apply, div_eq_one_iff_eq (hf₀.ne_zero x)] at h_one
  linarith

/-- Strict positivity of `K = \log 𝔼_{f₁}[f₁(X) / f₀(X)]` when `¬ (f₁ =ᵐ[lam] f₀)`. -/
theorem kConst_pos (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁)) :
    0 < kConst lam f₀ f₁ := by
  rw [kConst_def]; exact Real.log_pos (one_lt_integral_lrRatio_densityMeasure hf₀ hf₁ h_neq h_lr)

/-- Strict positivity of `D(f₁ ‖ f₀) > 0` when `¬ (f₁ =ᵐ[lam] f₀)`. -/
theorem klDivergenceDensity_pos (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (h_neq : ¬ (f₁ =ᵐ[lam] f₀)) (h_llr : Integrable (llr f₀ f₁) (densityMeasure lam f₁)) :
    0 < klDivergenceDensity lam f₀ f₁ := by
  have := hf₁.isProbabilityMeasure; let φ : 𝓧 → ℝ := fun x ↦ llr f₀ f₁ x - (1 - lrRatio f₁ f₀ x)
  have h_log_inv : ∀ x, Real.log (lrRatio f₁ f₀ x) = -llr f₀ f₁ x := fun x ↦ by
    rw [lrRatio_apply, llr_apply, ← inv_div, Real.log_inv]
  have hφ_nn : 0 ≤ φ := fun x ↦ by
    change 0 ≤ llr f₀ f₁ x - (1 - lrRatio f₁ f₀ x)
    linarith [Real.log_le_sub_one_of_pos (lrRatio_pos hf₁ hf₀ x), h_log_inv x]
  have h_inv_int := hf₁.integrable_lrRatio_densityMeasure hf₀
  have h_sub1 : Integrable (fun x ↦ 1 - lrRatio f₁ f₀ x) (densityMeasure lam f₁) :=
    (integrable_const (1 : ℝ)).sub h_inv_int
  have hφ_val : ∫ x, φ x ∂(densityMeasure lam f₁) = klDivergenceDensity lam f₀ f₁ := by
    rw [klDivergenceDensity_def]; dsimp only [φ]
    rw [integral_sub h_llr h_sub1, integral_sub (integrable_const (1 : ℝ)) h_inv_int,
      integral_const, probReal_univ, one_smul, hf₁.integral_lrRatio_densityMeasure hf₀,
      sub_self, sub_zero]
  rw [← hφ_val]
  refine integral_pos_densityMeasure_of_nonneg hf₁ hφ_nn (h_llr.sub h_sub1) fun h_ae ↦ h_neq ?_
  filter_upwards [h_ae] with x hx; dsimp only [φ, Pi.zero_apply] at hx
  have h_one : lrRatio f₁ f₀ x = 1 := by
    by_contra hne; linarith [Real.log_lt_sub_one_of_pos (lrRatio_pos hf₁ hf₀ x) hne, h_log_inv x]
  exact ((div_eq_one_iff_eq (hf₁.ne_zero x)).mp h_one).symm

/-- Strict Jensen inequality `D(f₁ ‖ f₀) < K` when `¬ (f₁ =ᵐ[lam] f₀)`. -/
theorem klDivergenceDensity_lt_kConst (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀))
    (h_llr : Integrable (llr f₀ f₁) (densityMeasure lam f₁))
    (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁)) :
    klDivergenceDensity lam f₀ f₁ < kConst lam f₀ f₁ := by
  have := hf₁.isProbabilityMeasure; set I := ∫ x, lrRatio f₀ f₁ x ∂(densityMeasure lam f₁)
  have hI_gt : 1 < I := one_lt_integral_lrRatio_densityMeasure hf₀ hf₁ h_neq h_lr
  have hI_pos : 0 < I := zero_lt_one.trans hI_gt
  let ψ : 𝓧 → ℝ := fun x ↦ (1 / I) * lrRatio f₀ f₁ x + (Real.log I - 1) - llr f₀ f₁ x
  have h_log_div : ∀ x, Real.log (lrRatio f₀ f₁ x / I) = llr f₀ f₁ x - Real.log I := fun x ↦ by
    rw [llr_eq_log_lrRatio]; exact Real.log_div (lrRatio_ne_zero hf₀ hf₁ x) hI_pos.ne'
  have hψ_nn : 0 ≤ ψ := fun x ↦ by
    have h_ub := Real.log_le_sub_one_of_pos (div_pos (lrRatio_pos hf₀ hf₁ x) hI_pos)
    rw [h_log_div x, div_eq_inv_mul, ← one_div] at h_ub
    change 0 ≤ (1 / I) * lrRatio f₀ f₁ x + (Real.log I - 1) - llr f₀ f₁ x; linarith
  have h_cm : Integrable (fun x ↦ (1 / I) * lrRatio f₀ f₁ x) (densityMeasure lam f₁) :=
    h_lr.const_mul (1 / I)
  have h_lin :
      Integrable (fun x ↦ (1 / I) * lrRatio f₀ f₁ x + (Real.log I - 1)) (densityMeasure lam f₁) :=
    h_cm.add (integrable_const (Real.log I - 1))
  have hψ_val : ∫ x, ψ x ∂(densityMeasure lam f₁) =
      kConst lam f₀ f₁ - klDivergenceDensity lam f₀ f₁ := by
    rw [kConst_def, klDivergenceDensity_def]
    change ∫ x, ((1 / I) * lrRatio f₀ f₁ x + (Real.log I - 1) - llr f₀ f₁ x)
      ∂(densityMeasure lam f₁) = Real.log I - ∫ x, llr f₀ f₁ x ∂(densityMeasure lam f₁)
    rw [integral_sub h_lin h_llr, integral_add h_cm (integrable_const (Real.log I - 1)),
      integral_const_mul, integral_const, probReal_univ, one_smul, one_div_mul_cancel hI_pos.ne']
    ring
  have hψ_pos : 0 < ∫ x, ψ x ∂(densityMeasure lam f₁) := by
    refine integral_pos_densityMeasure_of_nonneg hf₁ hψ_nn (h_lin.sub h_llr) fun h_ae ↦ ?_
    have h_ae_eq : f₁ =ᵐ[lam] fun x ↦ I * f₀ x := by
      filter_upwards [h_ae] with x hx; dsimp only [ψ, Pi.zero_apply] at hx
      have h_div_one : lrRatio f₀ f₁ x / I = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (div_pos (lrRatio_pos hf₀ hf₁ x) hI_pos) hne
        rw [h_log_div x, div_eq_inv_mul, ← one_div] at hlt; linarith
      have h_lr_eq : lrRatio f₀ f₁ x = I := (div_eq_one_iff_eq hI_pos.ne').mp h_div_one
      rwa [lrRatio_apply, div_eq_iff (hf₀.ne_zero x)] at h_lr_eq
    have h_int_eq : ∫ x, f₁ x ∂lam = ∫ x, I * f₀ x ∂lam := integral_congr_ae h_ae_eq
    rw [hf₁.integral_self_eq_one, integral_const_mul, hf₀.integral_self_eq_one,
      mul_one] at h_int_eq; linarith
  linarith

end DivergenceStrictness

/-! ### Stopping-Time Window Measurability and False-Alarm Window Pigeonhole Bounds -/

private theorem withTop_lt_coe_iff_le_sub_one {x : WithTop ℕ} {b : ℕ} (hb : 1 ≤ b) :
    x < (b : WithTop ℕ) ↔ x ≤ ((b - 1 : ℕ) : WithTop ℕ) := by
  cases x with
  | top => simp
  | coe n =>
    rw [Nat.cast_withTop, Nat.cast_withTop]
    simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]; omega

section WindowPigeonhole

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}

private theorem measurableSet_lt_filtration {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {b : ℕ} (hb : 1 ≤ b) : MeasurableSet[ℱ (b - 1)] {ω | τ ω < (b : WithTop ℕ)} := by
  have h_eq : {ω | τ ω < (b : WithTop ℕ)} = {ω | τ ω ≤ ((b - 1 : ℕ) : WithTop ℕ)} := by
    ext ω; exact withTop_lt_coe_iff_le_sub_one hb
  exact h_eq ▸ hτ.measurableSet_le (b - 1)

private theorem measurableSet_window_filtration {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (ν : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    MeasurableSet[ℱ (ν + d - 1)]
      {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} := by
  have h_upper := measurableSet_lt_filtration hτ (by omega : 1 ≤ ν + d)
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have h_all : {ω | ((0 : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω < ((0 + d : ℕ) : WithTop ℕ)} =
        {ω | τ ω < ((0 + d : ℕ) : WithTop ℕ)} := by ext ω; simp
    exact h_all ▸ h_upper
  · have h_compl : {ω | (ν : WithTop ℕ) ≤ τ ω} = {ω | τ ω < (ν : WithTop ℕ)}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    rw [show {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} =
      {ω | (ν : WithTop ℕ) ≤ τ ω} ∩ {ω | τ ω < ((ν + d : ℕ) : WithTop ℕ)} from rfl, h_compl]
    exact ((ℱ.mono (by omega : ν - 1 ≤ ν + d - 1) _
      (measurableSet_lt_filtration hτ hν)).compl).inter h_upper

private theorem exists_offset_window_measureReal_le
    (P_infty : Measure Ω) [IsFiniteMeasure P_infty] {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {a d q T : ℕ} (hd1 : 1 ≤ d) (hq1 : 1 ≤ q)
    (haq : a + d * q ≤ T) {δ_F : ℝ} (hFA : P_infty.real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F) :
    ∃ i ∈ range q, P_infty.real
      {ω | ((a + d * i : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω < ((a + d * i + d : ℕ) : WithTop ℕ)} ≤
        δ_F / (q : ℝ) := by
  let W : ℕ → Set Ω := fun i ↦
    {ω | ((a + d * i : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω < ((a + d * i + d : ℕ) : WithTop ℕ)}
  have h_disj_lt : ∀ {i j : ℕ}, i < j → Disjoint (W i) (W j) := fun {i j} hij ↦ by
    rw [Set.disjoint_left]; intro ω hωi hωj
    have hm := Nat.mul_le_mul_left d hij; rw [Nat.mul_succ] at hm
    have h_le : a + d * i + d ≤ a + d * j := by omega
    exact absurd (lt_of_lt_of_le hωi.2 (WithTop.coe_le_coe.mpr h_le)) (not_lt.mpr hωj.1)
  have h_disj : Set.PairwiseDisjoint (↑(range q)) W := fun i _ j _ hij ↦
    (lt_or_gt_of_ne hij).elim h_disj_lt fun hgt ↦ (h_disj_lt hgt).symm
  have h_meas : ∀ i ∈ range q, MeasurableSet (W i) := fun i _ ↦
    ℱ.le (a + d * i + d - 1) _ (measurableSet_window_filtration hτ (a + d * i) hd1)
  have h_sub : (⋃ i ∈ range q, W i) ⊆ {ω | τ ω ≤ (T : WithTop ℕ)} := by
    intro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨i, hi, _, h_lt⟩
    have hm := Nat.mul_le_mul_left d (mem_range.mp hi); rw [Nat.mul_succ] at hm
    exact (lt_of_lt_of_le h_lt (WithTop.coe_le_coe.mpr (by omega : a + d * i + d ≤ T))).le
  have h_sum_le : ∑ i ∈ range q, P_infty.real (W i) ≤ δ_F := by
    rw [← measureReal_biUnion_finset h_disj h_meas]; exact (measureReal_mono h_sub).trans hFA
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  by_contra! h_all
  have h_sum_gt : δ_F < ∑ i ∈ range q, P_infty.real (W i) :=
    calc δ_F = ∑ _i ∈ range q, δ_F / (q : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hq_pos.ne']
      _ < ∑ i ∈ range q, P_infty.real (W i) :=
          sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) h_all
  linarith

/-- False-alarm window pigeonhole bound over `ν ∈ Finset.Icc 0 (T - d)` for `1 ≤ d ≤ T`. -/
theorem exists_window_measureReal_le_div_floor
    (P_infty : Measure Ω) [IsFiniteMeasure P_infty] {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {T d : ℕ} (hd1 : 1 ≤ d) (hdT : d ≤ T) {δ_F : ℝ}
    (hFA : P_infty.real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F) : ∃ ν ∈ Finset.Icc 0 (T - d),
      P_infty.real {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} ≤
        δ_F / ((T / d : ℕ) : ℝ) := by
  have h_mul : 0 + d * (T / d) ≤ T := by simpa only [zero_add] using Nat.mul_div_le T d
  obtain ⟨i, hi, hi_le⟩ :=
    exists_offset_window_measureReal_le P_infty hτ hd1 (Nat.div_pos hdT hd1) h_mul hFA
  have hm := Nat.mul_le_mul_left d (mem_range.mp hi); rw [Nat.mul_succ] at hm
  exact ⟨d * i, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by simpa only [zero_add] using hi_le⟩

/-- Positive change-point pigeonhole bound over `ν ∈ Finset.Icc 1 (T - d)` for `1 ≤ d < T`. -/
theorem exists_pos_window_measureReal_le
    (P_infty : Measure Ω) [IsFiniteMeasure P_infty] {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {T d : ℕ} (hd1 : 1 ≤ d) (hdT : d < T) {δ_F : ℝ}
    (hFA : P_infty.real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F) : ∃ ν ∈ Finset.Icc 1 (T - d),
      P_infty.real {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} ≤
        (d : ℝ) * δ_F / ((T - d : ℕ) : ℝ) := by
  have hδF_nn : 0 ≤ δ_F := measureReal_nonneg.trans hFA
  have hq1 : 1 ≤ (T - 1) / d := Nat.div_pos (by omega) hd1
  have h_div_le : d * ((T - 1) / d) ≤ T - 1 := Nat.mul_div_le (T - 1) d
  obtain ⟨i, hi, hi_le⟩ :=
    exists_offset_window_measureReal_le (a := 1) P_infty hτ hd1 hq1 (by omega) hFA
  have hm := Nat.mul_le_mul_left d (mem_range.mp hi); rw [Nat.mul_succ] at hm
  refine ⟨1 + d * i, mem_Icc.mpr ⟨by omega, by omega⟩, hi_le.trans ?_⟩
  have hq_pos : (0 : ℝ) < (((T - 1) / d : ℕ) : ℝ) := by positivity
  have h_Td_pos : (0 : ℝ) < ((T - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_nat_le : T - d ≤ d * ((T - 1) / d) := by
    have := Nat.div_add_mod (T - 1) d; have := Nat.mod_lt (T - 1) (by omega : 0 < d); omega
  have h_real_le : ((T - d : ℕ) : ℝ) ≤ (d : ℝ) * (((T - 1) / d : ℕ) : ℝ) := by
    exact_mod_cast h_nat_le
  rw [div_le_div_iff₀ hq_pos h_Td_pos]; linarith [mul_le_mul_of_nonneg_left h_real_le hδF_nn]

end WindowPigeonhole

/-! ### High/Low Log-Likelihood Events, Change of Measure, and Non-Asymptotic Trade-Off -/

/-- High log-likelihood window event `{ω | ν ≤ τ ω < ν + d ∧ d * c ≤ ∑_{i=ν}^{ν+d-1} llr}`. -/
def eventHighLLR {𝓧 : Type*} (f₀ f₁ : 𝓧 → ℝ) (τ : (ℕ → 𝓧) → WithTop ℕ)
    (ν d : ℕ) (c : ℝ) : Set (ℕ → 𝓧) :=
  {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ) ∧
    (d : ℝ) * c ≤ ∑ i ∈ Ico ν (ν + d), llr f₀ f₁ (ω i)}

theorem eventHighLLR_def {𝓧 : Type*} (f₀ f₁ : 𝓧 → ℝ) (τ : (ℕ → 𝓧) → WithTop ℕ)
    (ν d : ℕ) (c : ℝ) :
    eventHighLLR f₀ f₁ τ ν d c = {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ) ∧
      (d : ℝ) * c ≤ ∑ i ∈ Ico ν (ν + d), llr f₀ f₁ (ω i)} := by rfl

@[simp, grind =]
theorem mem_eventHighLLR_iff {𝓧 : Type*} {f₀ f₁ : 𝓧 → ℝ} {τ : (ℕ → 𝓧) → WithTop ℕ}
    {ν d : ℕ} {c : ℝ} {ω : ℕ → 𝓧} :
    ω ∈ eventHighLLR f₀ f₁ τ ν d c ↔ (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ) ∧
      (d : ℝ) * c ≤ ∑ i ∈ Ico ν (ν + d), llr f₀ f₁ (ω i) := by rfl

/-- Low log-likelihood window event `{ω | ν ≤ τ ω < ν + d ∧ ∑_{i=ν}^{ν+d-1} llr < d * c}`. -/
def eventLowLLR {𝓧 : Type*} (f₀ f₁ : 𝓧 → ℝ) (τ : (ℕ → 𝓧) → WithTop ℕ)
    (ν d : ℕ) (c : ℝ) : Set (ℕ → 𝓧) :=
  {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ) ∧
    ∑ i ∈ Ico ν (ν + d), llr f₀ f₁ (ω i) < (d : ℝ) * c}

theorem eventLowLLR_def {𝓧 : Type*} (f₀ f₁ : 𝓧 → ℝ) (τ : (ℕ → 𝓧) → WithTop ℕ)
    (ν d : ℕ) (c : ℝ) :
    eventLowLLR f₀ f₁ τ ν d c = {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ) ∧
      ∑ i ∈ Ico ν (ν + d), llr f₀ f₁ (ω i) < (d : ℝ) * c} := by rfl

@[simp, grind =]
theorem mem_eventLowLLR_iff {𝓧 : Type*} {f₀ f₁ : 𝓧 → ℝ} {τ : (ℕ → 𝓧) → WithTop ℕ}
    {ν d : ℕ} {c : ℝ} {ω : ℕ → 𝓧} :
    ω ∈ eventLowLLR f₀ f₁ τ ν d c ↔ (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ) ∧
      ∑ i ∈ Ico ν (ν + d), llr f₀ f₁ (ω i) < (d : ℝ) * c := by rfl

/-- The events `eventHighLLR` and `eventLowLLR` are disjoint. -/
theorem disjoint_eventHighLLR_eventLowLLR {𝓧 : Type*} (f₀ f₁ : 𝓧 → ℝ)
    (τ : (ℕ → 𝓧) → WithTop ℕ) (ν d : ℕ) (c : ℝ) :
    Disjoint (eventHighLLR f₀ f₁ τ ν d c) (eventLowLLR f₀ f₁ τ ν d c) :=
  Set.disjoint_left.mpr fun _ hA hB ↦
    not_lt_of_ge (mem_eventHighLLR_iff.mp hA).2.2 (mem_eventLowLLR_iff.mp hB).2.2

/-- The union of `eventHighLLR` and `eventLowLLR` partitions `{ω | ν ≤ τ ω < ν + d}`. -/
theorem eventHighLLR_union_eventLowLLR {𝓧 : Type*} (f₀ f₁ : 𝓧 → ℝ)
    (τ : (ℕ → 𝓧) → WithTop ℕ) (ν d : ℕ) (c : ℝ) :
    eventHighLLR f₀ f₁ τ ν d c ∪ eventLowLLR f₀ f₁ τ ν d c =
      {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} := by
  ext ω; simp only [Set.mem_union, mem_eventHighLLR_iff, mem_eventLowLLR_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h1 ↦ ⟨h1.1, h1.2.1⟩),
    fun ⟨h1, h2⟩ ↦ (le_or_gt ((d : ℝ) * c) _).imp (fun h3 ↦ ⟨h1, h2, h3⟩) (fun h3 ↦ ⟨h1, h2, h3⟩)⟩

section NonAsymptoticBounds

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {lam : Measure 𝓧} {f₀ f₁ : 𝓧 → ℝ}

/-- Pre-change false-alarm measurability `{ω | τ ω < ν} ∈ obsFiltration 𝓧 (ν - 1)` for `1 ≤ ν`. -/
theorem measurableSet_lt_obsFiltration {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime (obsFiltration 𝓧) τ) {ν : ℕ} (hν : 1 ≤ ν) :
    MeasurableSet[obsFiltration 𝓧 (ν - 1)] {ω | τ ω < (ν : WithTop ℕ)} :=
  measurableSet_lt_filtration hτ hν

/-- For `1 ≤ ν`, `eventLowLLR f₀ f₁ τ ν d c` is measurable in `obsFiltration 𝓧 (ν + d - 1)`. -/
theorem measurableSet_eventLowLLR_obsFiltration (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime (obsFiltration 𝓧) τ) {ν : ℕ} (hν : 1 ≤ ν) (d : ℕ) (c : ℝ) :
    MeasurableSet[obsFiltration 𝓧 (ν + d - 1)] (eventLowLLR f₀ f₁ τ ν d c) := by
  have h_lt := measurableSet_lt_filtration hτ (by omega : 1 ≤ ν + d)
  have h_compl : {ω | (ν : WithTop ℕ) ≤ τ ω} = {ω | τ ω < (ν : WithTop ℕ)}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  have h_ge : MeasurableSet[obsFiltration 𝓧 (ν + d - 1)] {ω | (ν : WithTop ℕ) ≤ τ ω} :=
    h_compl ▸ ((obsFiltration 𝓧).mono (by omega : ν - 1 ≤ ν + d - 1) _
      (measurableSet_lt_filtration hτ hν)).compl
  have h_sum_meas : Measurable[obsFiltration 𝓧 (ν + d - 1)]
      (fun ω : ℕ → 𝓧 ↦ ∑ i ∈ Ico ν (ν + d), llr f₀ f₁ (ω i)) :=
    Finset.measurable_sum (Ico ν (ν + d)) fun i hi ↦ by
      rw [mem_Ico] at hi; exact (measurable_llr hf₀ hf₁).comp
        (measurable_obsCoord_obsFiltration (by omega) (by omega))
  rw [eventLowLLR_def]; exact h_ge.inter (h_lt.inter (h_sum_meas measurableSet_Iio))

/-- Partition lower bound on `ℙ_ν(τ ≥ ν + d)` for `1 ≤ ν ≤ T + 1` and any `c : ℝ`. -/
theorem one_sub_probInfty_sub_le_delay (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime (obsFiltration 𝓧) τ) {ν T : ℕ} (hν : 1 ≤ ν) (hνT : ν ≤ T + 1)
    (d : ℕ) (c : ℝ) : 1 - (probInfty lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} -
      (probChange lam f₀ f₁ ν).real (eventLowLLR f₀ f₁ τ ν d c) -
      (probChange lam f₀ f₁ ν).real (eventHighLLR f₀ f₁ τ ν d c) ≤
      (probChange lam f₀ f₁ ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} := by
  have := hf₀.isProbabilityMeasure_probInfty; have := hf₀.isProbabilityMeasure_probChange hf₁ ν
  let Pν := probChange lam f₀ f₁ ν
  have h_lt_meas : MeasurableSet {ω | τ ω < ((ν + d : ℕ) : WithTop ℕ)} :=
    (obsFiltration 𝓧).le (ν + d - 1) _ (measurableSet_lt_filtration hτ (by omega))
  have h_compl_eq :
      {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} = {ω | τ ω < ((ν + d : ℕ) : WithTop ℕ)}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  have h_step1 : Pν.real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} =
      1 - Pν.real {ω | τ ω < ((ν + d : ℕ) : WithTop ℕ)} := by
    rw [h_compl_eq, probReal_compl_eq_one_sub h_lt_meas]
  have h_union_pre : {ω | τ ω < ((ν + d : ℕ) : WithTop ℕ)} = {ω | τ ω < (ν : WithTop ℕ)} ∪
      {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun h ↦ (lt_or_ge (τ ω) (ν : WithTop ℕ)).imp id fun hge ↦ ⟨hge, h⟩, fun h ↦ h.elim
      (fun hlt ↦ lt_of_lt_of_le hlt (WithTop.coe_le_coe.mpr (Nat.le_add_right ν d))) And.right⟩
  have h_ub_lt : Pν.real {ω | τ ω < ((ν + d : ℕ) : WithTop ℕ)} ≤
      Pν.real {ω | τ ω < (ν : WithTop ℕ)} +
        Pν.real {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} :=
    h_union_pre ▸ measureReal_union_le _ _
  have h_pre_eq :=
    probChange_real_eq_probInfty_of_obsFiltration hf₀ hf₁ ν (measurableSet_lt_obsFiltration hτ hν)
  have h_pre_le : (probInfty lam f₀).real {ω | τ ω < (ν : WithTop ℕ)} ≤
      (probInfty lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} := by
    refine measureReal_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, withTop_lt_coe_iff_le_sub_one hν] at hω
    exact hω.trans (WithTop.coe_le_coe.mpr (by omega : ν - 1 ≤ T))
  have h_ab : Pν.real {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} ≤
      Pν.real (eventHighLLR f₀ f₁ τ ν d c) + Pν.real (eventLowLLR f₀ f₁ τ ν d c) :=
    eventHighLLR_union_eventLowLLR f₀ f₁ τ ν d c ▸ measureReal_union_le _ _
  linarith

/-- Change-of-measure upper bound `ℙ_ν(eventLowLLR) ≤ \exp(d * c) * ℙ_∞(ν ≤ τ < ν + d)`. -/
theorem probChange_eventLowLLR_le (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime (obsFiltration 𝓧) τ) {ν : ℕ} (hν : 1 ≤ ν) (d : ℕ) (c : ℝ) :
    (probChange lam f₀ f₁ ν).real (eventLowLLR f₀ f₁ τ ν d c) ≤ Real.exp ((d : ℝ) * c) *
      (probInfty lam f₀).real {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + d : ℕ) : WithTop ℕ)} := by
  have := hf₀.isProbabilityMeasure_probInfty
  have h_cm := probChange_real_le_exp_mul_probInfty_of_sum_llr_lt hf₀ hf₁ hν
    (measurableSet_eventLowLLR_obsFiltration hf₀ hf₁ hτ hν d c)
    (fun _ hω ↦ (mem_eventLowLLR_iff.mp hω).2.2)
  refine h_cm.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le)
  exact fun _ hω ↦ ⟨(mem_eventLowLLR_iff.mp hω).1, (mem_eventLowLLR_iff.mp hω).2.1⟩

/-- Markov inequality upper bound `ℙ_ν(eventHighLLR) ≤ \exp(-d * (c - K))`. -/
theorem probChange_eventHighLLR_le (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    (τ : (ℕ → 𝓧) → WithTop ℕ) (ν d : ℕ) (c : ℝ) :
    (probChange lam f₀ f₁ ν).real (eventHighLLR f₀ f₁ τ ν d c) ≤
      Real.exp (-(d : ℝ) * (c - kConst lam f₀ f₁)) := by
  have := hf₀.isProbabilityMeasure_probChange hf₁ ν
  let Z : (ℕ → 𝓧) → ℝ := fun ω ↦ ∏ i ∈ Ico ν (ν + d), lrRatio f₀ f₁ (ω i)
  have h_sub : eventHighLLR f₀ f₁ τ ν d c ⊆ {ω | Real.exp ((d : ℝ) * c) ≤ Z ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq]; dsimp only [Z]; rw [← exp_sum_llr hf₀ hf₁]
    exact Real.exp_le_exp.mpr (mem_eventHighLLR_iff.mp hω).2.2
  have h_markov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ prod_nonneg fun i _ ↦ lrRatio_nonneg hf₀ hf₁ (ω i))
    (integrable_prod_lrRatio_probChange hf₀ hf₁ h_lr ν d) (Real.exp ((d : ℝ) * c))
  rw [integral_prod_lrRatio_probChange_eq_exp_mul_kConst hf₀ hf₁ h_lr ν d] at h_markov
  have h_div := (le_div_iff₀' (Real.exp_pos ((d : ℝ) * c))).mpr h_markov
  have h_exp : Real.exp ((d : ℝ) * kConst lam f₀ f₁) / Real.exp ((d : ℝ) * c) =
      Real.exp (-(d : ℝ) * (c - kConst lam f₀ f₁)) := by rw [← Real.exp_sub]; congr 1; ring
  exact (measureReal_mono h_sub).trans (h_exp ▸ h_div)

/-- Non-asymptotic delay–false-alarm trade-off for any causal `τ` and admissible delay `d < T`. -/
theorem nonasymptotic_delay_tradeoff (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    {τ : (ℕ → 𝓧) → WithTop ℕ} (hτ : IsStoppingTime (obsFiltration 𝓧) τ)
    {T d : ℕ} {δ_F δ_D : ℝ} (hFA : (probInfty lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F)
    (hd : d ∈ admissibleDelays (probChange lam f₀ f₁) τ T 0 δ_D) (hdT : d < T) (c : ℝ) :
    1 - δ_F - (d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F / ((T - d : ℕ) : ℝ) -
      Real.exp (-(d : ℝ) * (c - kConst lam f₀ f₁)) ≤ δ_D := by
  have := hf₀.isProbabilityMeasure_probInfty
  rcases mem_admissibleDelays_iff.mp hd with ⟨hd1, _, hd_adm⟩
  obtain ⟨ν, hν_mem, hν_win⟩ :=
    exists_pos_window_measureReal_le (probInfty lam f₀) hτ hd1 hdT hFA
  rw [mem_Icc] at hν_mem; have h_adm_ν := hd_adm ν (by omega) (by omega)
  have h_part := one_sub_probInfty_sub_le_delay (T := T) hf₀ hf₁ hτ hν_mem.1 (by omega) d c
  have h_low : (probChange lam f₀ f₁ ν).real (eventLowLLR f₀ f₁ τ ν d c) ≤
      (d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F / ((T - d : ℕ) : ℝ) :=
    (probChange_eventLowLLR_le hf₀ hf₁ hτ hν_mem.1 d c).trans
      ((mul_le_mul_of_nonneg_left hν_win (Real.exp_pos _).le).trans_eq (by ring))
  linarith [probChange_eventHighLLR_le hf₀ hf₁ h_lr τ ν d c]

/-- Non-asymptotic logarithmic latency lower bound when `0 < δ_F`, `ℓ < T`, `0 < c`, and
`\exp(-ℓ * (c - K)) < 1 - δ_F - δ_D`. -/
theorem latency_ge_div_tilde_c (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    {τ : (ℕ → 𝓧) → WithTop ℕ} (hτ : IsStoppingTime (obsFiltration 𝓧) τ)
    {T : ℕ} {δ_F δ_D : ℝ} (c : ℝ) (hδF : 0 < δ_F)
    (hFA : (probInfty lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F)
    (hℓT : latency (probChange lam f₀ f₁) τ T 0 δ_D < T) (hc : 0 < c)
    (h_rem : Real.exp (-(latency (probChange lam f₀ f₁) τ T 0 δ_D : ℝ) * (c - kConst lam f₀ f₁)) <
      1 - δ_F - δ_D) : let ℓ := latency (probChange lam f₀ f₁) τ T 0 δ_D
    (1 / (c + Real.log (ℓ : ℝ) / (ℓ : ℝ))) *
      (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (((T - ℓ : ℕ) : ℝ) / (T : ℝ)) +
        Real.log (1 - δ_F - δ_D - Real.exp (-(ℓ : ℝ) * (c - kConst lam f₀ f₁)))) ≤ (ℓ : ℝ) := by
  intro ℓ; have hT1 : 1 ≤ T := by omega
  have hℓ1 : 1 ≤ ℓ := one_le_latency hT1; have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hTℓ_pos : (0 : ℝ) < ((T - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let c_tilde := c + Real.log (ℓ : ℝ) / (ℓ : ℝ)
  have hc_tilde_pos : 0 < c_tilde :=
    add_pos_of_pos_of_nonneg hc (div_nonneg (Real.log_nonneg (by exact_mod_cast hℓ1)) hℓ_pos.le)
  let s := ((T - ℓ : ℕ) : ℝ) / (T : ℝ); have hs_pos : 0 < s := div_pos hTℓ_pos hT_pos
  let ε := Real.exp (-(ℓ : ℝ) * (c - kConst lam f₀ f₁))
  have h_gap_pos : 0 < 1 - δ_F - δ_D - ε := sub_pos.mpr h_rem
  have h_trade :=
    nonasymptotic_delay_tradeoff hf₀ hf₁ h_lr hτ hFA (latency_mem_admissibleDelays hT1) hℓT c
  change 1 - δ_F - (ℓ : ℝ) * Real.exp ((ℓ : ℝ) * c) * δ_F / ((T - ℓ : ℕ) : ℝ) - ε ≤ δ_D at h_trade
  have h_exp_tilde : Real.exp (c_tilde * (ℓ : ℝ)) = (ℓ : ℝ) * Real.exp ((ℓ : ℝ) * c) := by
    have h_mul : c_tilde * (ℓ : ℝ) = Real.log (ℓ : ℝ) + (ℓ : ℝ) * c := by
      dsimp only [c_tilde]; field_simp [hℓ_pos.ne']; ring
    rw [h_mul, Real.exp_add, Real.exp_log hℓ_pos]
  have h_rearr : 1 - δ_F - δ_D - ε ≤ Real.exp (c_tilde * (ℓ : ℝ)) * δ_F / (s * (T : ℝ)) := by
    rw [div_mul_cancel₀ _ hT_pos.ne', h_exp_tilde]; linarith
  have h_prod_le_exp :
      (T : ℝ) * (1 / δ_F) * s * (1 - δ_F - δ_D - ε) ≤ Real.exp (c_tilde * (ℓ : ℝ)) := by
    have h_mul := mul_le_mul_of_nonneg_left h_rearr (by positivity : 0 ≤ s * (T : ℝ) / δ_F)
    have h_rhs : s * (T : ℝ) / δ_F * (Real.exp (c_tilde * (ℓ : ℝ)) * δ_F / (s * (T : ℝ))) =
        Real.exp (c_tilde * (ℓ : ℝ)) := by field_simp [hs_pos.ne', hT_pos.ne', hδF.ne']
    have h_lhs : s * (T : ℝ) / δ_F * (1 - δ_F - δ_D - ε) =
        (T : ℝ) * (1 / δ_F) * s * (1 - δ_F - δ_D - ε) := by ring
    rwa [h_lhs, h_rhs] at h_mul
  have h_log := Real.log_le_log (by positivity) h_prod_le_exp
  rw [Real.log_exp, Real.log_mul (by positivity) h_gap_pos.ne',
    Real.log_mul (by positivity) hs_pos.ne',
    Real.log_mul hT_pos.ne' (one_div_pos.mpr hδF).ne'] at h_log
  have h_div := mul_le_mul_of_nonneg_left h_log (one_div_pos.mpr hc_tilde_pos).le
  have h_cancel : 1 / c_tilde * (c_tilde * (ℓ : ℝ)) = (ℓ : ℝ) := by field_simp [hc_tilde_pos.ne']
  rwa [h_cancel] at h_div

/-! ### Divergence of Latency as `T → ∞` and Universal Asymptotic Latency Lower Bound -/

private theorem tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun _ hx ↦
    (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm ▸ Real.sqrt_le_sqrt hx)⟩

private theorem tendsto_log_div_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (nhds 0) := by
  have h_log_id : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h_comp : Tendsto (fun x : ℝ ↦ 2 * (Real.log (Real.sqrt x) / Real.sqrt x)) atTop (nhds 0) :=
    by simpa using (h_log_id.comp tendsto_sqrt_atTop).const_mul (2 : ℝ)
  refine h_comp.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h_log_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; ring
  rw [h_log_sq, mul_div_assoc]

private theorem one_lt_sqrt_and_sqrt_lt_of_ge_two {T : ℕ} (hT2 : 2 ≤ T) :
    1 < Real.sqrt (T : ℝ) ∧ Real.sqrt (T : ℝ) < (T : ℝ) := by
  have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have h1 : 1 < Real.sqrt (T : ℝ) := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt (by positivity)
  exact ⟨h1, by nlinarith⟩

/-- Divergence of finite-horizon latency as `T → ∞` whenever `δ_F + δ_D < 1`. -/
theorem tendsto_latency_atTop (hf₀ : IsPositiveDensity lam f₀) (hf₁ : IsPositiveDensity lam f₁)
    (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    {δ_F δ_D : ℝ} (hsum : δ_F + δ_D < 1) {τ : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ T : ℕ, 1 ≤ T → IsStoppingTime (obsFiltration 𝓧) (τ T))
    (hFA : ∀ T : ℕ, 1 ≤ T → (probInfty lam f₀).real {ω | τ T ω ≤ (T : WithTop ℕ)} ≤ δ_F) :
    Filter.Tendsto
      (fun T : ℕ ↦ latency (probChange lam f₀ f₁) (τ T) T 0 δ_D) Filter.atTop Filter.atTop := by
  have : ∀ ν : ℕ, IsFiniteMeasure (probChange lam f₀ f₁ ν) := fun ν ↦ by
    have := hf₀.isProbabilityMeasure_probChange hf₁ ν; infer_instance
  have := hf₀.isProbabilityMeasure_probInfty
  let η := (1 - δ_F - δ_D) / 2; have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hη))
  let x₀ := max 1 M; have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hx₀_exp : Real.exp (-x₀) < η := hM x₀ (le_max_right 1 M)
  let c := kConst lam f₀ f₁ + x₀; rw [tendsto_atTop_atTop]; intro b
  let L := max 1 b; let A := (L : ℝ) * Real.exp ((L : ℝ) * c) * δ_F
  obtain ⟨N, hN⟩ := exists_nat_gt (A / η + (L : ℝ) + 1); refine ⟨max (L + 1) N, fun T hT ↦ ?_⟩
  have hLT : L < T := (by omega); have hT1 : 1 ≤ T := by omega
  by_contra h_not_le; push Not at h_not_le
  have hL_adm : L ∈ admissibleDelays (probChange lam f₀ f₁) (τ T) T 0 δ_D :=
    mem_admissibleDelays_mono_delay (latency_mem_admissibleDelays hT1)
      ((le_of_lt h_not_le).trans (le_max_right 1 b)) hLT.le
  have h_trade := nonasymptotic_delay_tradeoff hf₀ hf₁ h_lr (hτ T hT1) (hFA T hT1) hL_adm hLT c
  have h_exp_le : Real.exp (-(L : ℝ) * (c - kConst lam f₀ f₁)) < η := by
    have hL_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_left 1 b
    rw [show c - kConst lam f₀ f₁ = x₀ by dsimp only [c]; ring]
    exact (Real.exp_le_exp.mpr (by nlinarith : -(L : ℝ) * x₀ ≤ -x₀)).trans_lt hx₀_exp
  have h_frac_lt : A / ((T - L : ℕ) : ℝ) < η := by
    have hTL_pos : (0 : ℝ) < ((T - L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNT : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_right (L + 1) N).trans hT
    rw [div_lt_iff₀ hTL_pos, Nat.cast_sub hLT.le]
    have h_mul := mul_lt_mul_of_pos_right (by linarith : A / η < (T : ℝ) - (L : ℝ)) hη
    rw [div_mul_cancel₀ A hη.ne'] at h_mul; linarith
  change 1 - δ_F - A / ((T - L : ℕ) : ℝ) -
    Real.exp (-(L : ℝ) * (c - kConst lam f₀ f₁)) ≤ δ_D at h_trade
  have : 1 - δ_F - 2 * η = δ_D := by dsimp only [η]; ring
  linarith

/-- Divergence of finite-horizon latency for a single horizon-oblivious stopping time `τ`. -/
theorem tendsto_latency_const_atTop (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    {δ_F δ_D : ℝ} (hsum : δ_F + δ_D < 1) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime (obsFiltration 𝓧) τ)
    (hFA : ∀ T : ℕ, 1 ≤ T → (probInfty lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F) :
    Filter.Tendsto
      (fun T : ℕ ↦ latency (probChange lam f₀ f₁) τ T 0 δ_D) Filter.atTop Filter.atTop :=
  tendsto_latency_atTop hf₀ hf₁ h_lr hsum (fun _ _ ↦ hτ) hFA

/-- Universal asymptotic lower bound on finite-horizon quickest change detection latency for any
family of causal stopping times `(τ T)` satisfying `ℙ_∞(τ_T ≤ T) ≤ δ_F`. -/
theorem asymptotic_lower_bound_latency (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀))
    (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    {δ_F δ_D : ℝ} (hδF0 : 0 < δ_F) (hsum : δ_F + δ_D < 1) {τ : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ T : ℕ, 1 ≤ T → IsStoppingTime (obsFiltration 𝓧) (τ T))
    (hFA : ∀ T : ℕ, 1 ≤ T → (probInfty lam f₀).real {ω | τ T ω ≤ (T : WithTop ℕ)} ≤ δ_F) :
    ∃ u₁ u₂ : ℕ → ℝ, u₁ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      u₂ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧ ∀ᶠ T : ℕ in Filter.atTop,
        (1 / kConst lam f₀ f₁ + u₁ T) *
          (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) + u₂ T) ≤
          ((latency (probChange lam f₀ f₁) (τ T) T 0 δ_D : ℕ) : ℝ) := by
  classical
  let K := kConst lam f₀ f₁; have hK : 0 < K := kConst_pos hf₀ hf₁ h_neq h_lr
  let Δ := 1 - δ_F - δ_D; have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
  let ℓ : ℕ → ℕ := fun T ↦ latency (probChange lam f₀ f₁) (τ T) T 0 δ_D
  have hℓ_real_top :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_latency_atTop hf₀ hf₁ h_lr hsum hτ hFA)
  have h_sqrt_ℓ_top := tendsto_sqrt_atTop.comp hℓ_real_top
  let c_val : ℕ → ℝ := fun T ↦ K + 1 / Real.sqrt (ℓ T : ℝ)
  let c_tilde : ℕ → ℝ := fun T ↦ c_val T + Real.log (ℓ T : ℝ) / (ℓ T : ℝ)
  let s_val : ℕ → ℝ := fun T ↦ ((T - ℓ T : ℕ) : ℝ) / (T : ℝ)
  let eps_val : ℕ → ℝ := fun T ↦ Real.exp (-Real.sqrt (ℓ T : ℝ))
  let P : ℕ → Prop := fun T ↦
    2 ≤ T ∧ 1 ≤ ℓ T ∧ (ℓ T : ℝ) ≤ Real.sqrt (T : ℝ) ∧ eps_val T ≤ Δ / 2
  let v₁ := fun T ↦ 1 / c_tilde T - 1 / K; let u₁ := fun T ↦ if P T then v₁ T else 0
  let u₂ : ℕ → ℝ := fun T ↦
    if P T then Real.log (s_val T) + Real.log (Δ - eps_val T) - Real.log Δ else 0
  have hv₁_zero : Tendsto v₁ atTop (nhds 0) := by
    have h_inv_sqrt := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_sqrt_ℓ_top
    have h_base : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto c_val atTop (nhds K) := by
      simpa [c_val] using (tendsto_const_nhds (x := K)).add h_inv_sqrt
    have hc_tilde : Tendsto c_tilde atTop (nhds K) := by
      simpa [c_tilde] using h1.add (h_base.comp hℓ_real_top)
    have h_inv_c : Tendsto (fun T : ℕ ↦ 1 / c_tilde T) atTop (nhds (1 / K)) := by
      simpa only [one_div] using hc_tilde.inv₀ hK.ne'
    simpa [v₁] using h_inv_c.sub_const (1 / K)
  have hu₁_zero : Tendsto u₁ atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ ?_) (by simpa using hv₁_zero.norm)
    dsimp only [u₁]; split_ifs <;> simp
  have heps_zero := Real.tendsto_exp_neg_atTop_nhds_zero.comp h_sqrt_ℓ_top
  have hu₂_zero : Tendsto u₂ atTop (nhds 0) := by
    let g₁ : ℕ → ℝ := fun T ↦ Real.log (1 - 1 / Real.sqrt (T : ℝ))
    let g₂ : ℕ → ℝ := fun T ↦ Real.log (Δ - eps_val T) - Real.log Δ
    have hg₁_zero : Tendsto g₁ atTop (nhds 0) := by
      have h_sqrt_T := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h_in : Tendsto (fun T : ℕ ↦ 1 - 1 / Real.sqrt (T : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_sqrt_T)
      have h_comp := (Real.continuousAt_log one_ne_zero).tendsto.comp h_in
      rwa [Real.log_one] at h_comp
    have hg₂_zero : Tendsto g₂ atTop (nhds 0) := by
      have h_in : Tendsto (fun T : ℕ ↦ Δ - eps_val T) atTop (nhds Δ) := by
        simpa using (tendsto_const_nhds (x := Δ)).sub heps_zero
      simpa [g₂] using ((Real.continuousAt_log hΔ.ne').tendsto.comp h_in).sub_const (Real.log Δ)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hg₁_zero.norm.add hg₂_zero.norm)
    filter_upwards [eventually_ge_atTop 2] with T _; dsimp only [u₂]; split_ifs with hP
    · rcases hP with ⟨hT2, _, hℓ_sqrt, _⟩
      obtain ⟨h_sqrt_gt1, h_sqrt_lt_T⟩ := one_lt_sqrt_and_sqrt_lt_of_ge_two hT2
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      have hℓ_lt_T : ℓ T < T := by exact_mod_cast hℓ_sqrt.trans_lt h_sqrt_lt_T
      have hs_eq : s_val T = 1 - (ℓ T : ℝ) / (T : ℝ) := by
        dsimp only [s_val]; rw [Nat.cast_sub hℓ_lt_T.le, sub_div, div_self hT_pos.ne']
      have hs_le1 : s_val T ≤ 1 := by
        rw [hs_eq]; linarith [show 0 ≤ (ℓ T : ℝ) / (T : ℝ) by positivity]
      have hs_ge : 1 - 1 / Real.sqrt (T : ℝ) ≤ s_val T := by
        rw [hs_eq]; have h_eq_inv : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
          have h_ne : Real.sqrt (T : ℝ) ≠ 0 := by positivity
          rw [div_eq_div_iff hT_pos.ne' h_ne, one_mul, Real.mul_self_sqrt hT_pos.le]
        linarith [h_eq_inv ▸ div_le_div_of_nonneg_right hℓ_sqrt hT_pos.le]
      have h_lb_pos : 0 < 1 - 1 / Real.sqrt (T : ℝ) := by
        linarith [(div_lt_one (by positivity)).mpr h_sqrt_gt1]
      have hlog_le0 := Real.log_nonpos (lt_of_lt_of_le h_lb_pos hs_ge).le hs_le1
      have hlog_ge : g₁ T ≤ Real.log (s_val T) := Real.log_le_log h_lb_pos hs_ge
      have h_norm_s : ‖Real.log (s_val T)‖ ≤ ‖g₁ T‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hlog_le0,
          abs_of_nonpos (hlog_ge.trans hlog_le0)]; linarith
      rw [add_sub_assoc]; exact (norm_add_le _ _).trans (add_le_add h_norm_s le_rfl)
    · rw [norm_zero]; positivity
  refine ⟨u₁, u₂, (isLittleO_one_iff ℝ).mpr hu₁_zero, (isLittleO_one_iff ℝ).mpr hu₂_zero, ?_⟩
  let C_const := Real.log (1 / δ_F) + Real.log Δ
  have h_log_sub_sqrt :
      ∀ᶠ T : ℕ in atTop, (1 / K) * (Real.log (T : ℝ) + C_const) ≤ Real.sqrt (T : ℝ) := by
    have h1 := tendsto_log_div_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 := (tendsto_const_nhds (x := C_const)).div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h_lim : Tendsto (fun T : ℕ ↦ (1 / K) *
        (Real.log (T : ℝ) / Real.sqrt (T : ℝ) + C_const / Real.sqrt (T : ℝ))) atTop (nhds 0) :=
      by simpa using (h1.add h2).const_mul (1 / K)
    filter_upwards [eventually_ge_atTop 1,
      h_lim.eventually (gt_mem_nhds zero_lt_one)] with T _ hlt
    have h_sqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h_mul := mul_lt_mul_of_pos_right hlt h_sqrt_pos
    have h_simp : (1 / K) * (Real.log (T : ℝ) / Real.sqrt (T : ℝ) + C_const / Real.sqrt (T : ℝ)) *
        Real.sqrt (T : ℝ) = (1 / K) * (Real.log (T : ℝ) + C_const) := by
      field_simp [h_sqrt_pos.ne']
    rw [h_simp, one_mul] at h_mul; exact h_mul.le
  filter_upwards [eventually_ge_atTop 2,
    heps_zero.eventually (gt_mem_nhds (half_pos hΔ)), h_log_sub_sqrt] with T hT2 heps_lt h_sqrt_bd
  have hT1 : 1 ≤ T := (by omega); have hℓ1 : 1 ≤ ℓ T := one_le_latency hT1
  by_cases h_le_sqrt : (ℓ T : ℝ) ≤ Real.sqrt (T : ℝ)
  · have hP : P T := ⟨hT2, hℓ1, h_le_sqrt, heps_lt.le⟩
    have hu₁_eq : 1 / K + u₁ T = 1 / c_tilde T := by
      simp only [u₁, ite_eq_left_iff.mpr fun h ↦ absurd hP h, v₁]; ring
    have hu₂_eq : Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log Δ + u₂ T =
        Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (s_val T) +
          Real.log (Δ - eps_val T) := by
      simp only [u₂, ite_eq_left_iff.mpr fun h ↦ absurd hP h]; ring
    rw [hu₁_eq, hu₂_eq]; obtain ⟨_, h_sqrt_lt_T⟩ := one_lt_sqrt_and_sqrt_lt_of_ge_two hT2
    have hℓ_lt_T : ℓ T < T := by exact_mod_cast h_le_sqrt.trans_lt h_sqrt_lt_T
    have hc_pos : 0 < c_val T := by
      dsimp only [c_val]; linarith [show 0 ≤ 1 / Real.sqrt (ℓ T : ℝ) by positivity]
    have h_exp_eq : Real.exp (-(ℓ T : ℝ) * (c_val T - kConst lam f₀ f₁)) = eps_val T := by
      dsimp only [eps_val, c_val, K]; congr 1
      have h_sqrt_pos : 0 < Real.sqrt (ℓ T : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h_sq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (ℓ T : ℝ))
      rw [add_sub_cancel_left]; field_simp [h_sqrt_pos.ne']; linarith
    have h_rem : Real.exp (-(ℓ T : ℝ) * (c_val T - kConst lam f₀ f₁)) < 1 - δ_F - δ_D :=
      h_exp_eq.symm ▸ heps_lt.trans (half_lt_self hΔ)
    have h_main := latency_ge_div_tilde_c hf₀ hf₁ h_lr (hτ T hT1) (c_val T) hδF0 (hFA T hT1)
      hℓ_lt_T hc_pos h_rem
    dsimp only [ℓ, c_tilde, s_val, Δ] at h_main h_exp_eq ⊢; rwa [h_exp_eq] at h_main
  · have h_not_P : ¬ P T := fun hP ↦ h_le_sqrt hP.2.2.1
    rw [show u₁ T = 0 from ite_eq_right_iff.mpr fun hP ↦ absurd hP h_not_P,
      show u₂ T = 0 from ite_eq_right_iff.mpr fun hP ↦ absurd hP h_not_P, add_zero, add_zero,
      add_assoc]
    exact h_sqrt_bd.trans (lt_of_not_ge h_le_sqrt).le

/-- Horizon-oblivious single-stopping-time version of `asymptotic_lower_bound_latency`. -/
theorem asymptotic_lower_bound_latency_const (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀))
    (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    {δ_F δ_D : ℝ} (hδF0 : 0 < δ_F) (hsum : δ_F + δ_D < 1)
    {τ : (ℕ → 𝓧) → WithTop ℕ} (hτ : IsStoppingTime (obsFiltration 𝓧) τ)
    (hFA : ∀ T : ℕ, 1 ≤ T → (probInfty lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F) :
    ∃ u₁ u₂ : ℕ → ℝ, u₁ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      u₂ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧ ∀ᶠ T : ℕ in Filter.atTop,
        (1 / kConst lam f₀ f₁ + u₁ T) *
          (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) + u₂ T) ≤
          ((latency (probChange lam f₀ f₁) τ T 0 δ_D : ℕ) : ℝ) :=
  asymptotic_lower_bound_latency hf₀ hf₁ h_neq h_lr hδF0 hsum (fun _ _ ↦ hτ) hFA

/-- Leading-order corollary: for every `ε > 0`, eventually `(1 / K - ε) * \log T ≤ ℓ_T`. -/
theorem eventually_latency_ge_mul_log (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀))
    (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    {δ_F δ_D : ℝ} (hδF0 : 0 < δ_F) (hsum : δ_F + δ_D < 1) {τ : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ T : ℕ, 1 ≤ T → IsStoppingTime (obsFiltration 𝓧) (τ T))
    (hFA : ∀ T : ℕ, 1 ≤ T → (probInfty lam f₀).real {ω | τ T ω ≤ (T : WithTop ℕ)} ≤ δ_F)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℕ in Filter.atTop,
      (1 / kConst lam f₀ f₁ - ε) * Real.log (T : ℝ) ≤
        ((latency (probChange lam f₀ f₁) (τ T) T 0 δ_D : ℕ) : ℝ) := by
  obtain ⟨u₁, u₂, hu₁, hu₂, h_ev⟩ :=
    asymptotic_lower_bound_latency hf₀ hf₁ h_neq h_lr hδF0 hsum hτ hFA
  let K := kConst lam f₀ f₁; let C := Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D)
  have hu₁_lim := (isLittleO_one_iff ℝ).mp hu₁; have hu₂_lim := (isLittleO_one_iff ℝ).mp hu₂
  have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_num : Tendsto (fun T : ℕ ↦ C + u₂ T) atTop (nhds C) := by
    simpa using (tendsto_const_nhds (x := C)).add hu₂_lim
  have h1 : Tendsto (fun T : ℕ ↦ 1 / K + u₁ T) atTop (nhds (1 / K)) := by
    simpa using (tendsto_const_nhds (x := 1 / K)).add hu₁_lim
  have h2 : Tendsto (fun T : ℕ ↦ 1 + (C + u₂ T) / Real.log (T : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h_num.div_atTop hlog_top)
  have h_fac : Tendsto (fun T : ℕ ↦ (1 / K + u₁ T) * (1 + (C + u₂ T) / Real.log (T : ℝ)))
      atTop (nhds (1 / K)) := by simpa using h1.mul h2
  filter_upwards [eventually_ge_atTop 2, h_ev,
    h_fac.eventually (lt_mem_nhds (sub_lt_self (1 / K) hε))] with T hT2 h_bd h_gt
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h_mul := mul_le_mul_of_nonneg_right h_gt.le hlog_pos.le
  have h_eq : (1 / K + u₁ T) * (1 + (C + u₂ T) / Real.log (T : ℝ)) * Real.log (T : ℝ) =
      (1 / K + u₁ T) * (Real.log (T : ℝ) + Real.log (1 / δ_F) +
        Real.log (1 - δ_F - δ_D) + u₂ T) := by dsimp only [C]; field_simp [hlog_pos.ne']; ring
  exact (h_eq ▸ h_mul).trans h_bd

/-- Under polynomially decaying error levels `δ_F(T) = O(T^{-p})` and `δ_D(T) = O(T^{-q})`
(`p, q > 0`), any causal stopping-time family satisfying `ℙ_∞(τ_T ≤ T) ≤ δ_F(T)` has latency
growing at least logarithmically (`\log T = O(ℓ_T)`). -/
theorem log_isBigO_latency_of_poly (hf₀ : IsPositiveDensity lam f₀)
    (hf₁ : IsPositiveDensity lam f₁) (h_neq : ¬ (f₁ =ᵐ[lam] f₀))
    (h_lr : Integrable (lrRatio f₀ f₁) (densityMeasure lam f₁))
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {δ_F δ_D : ℕ → ℝ}
    (hδF : δ_F =O[Filter.atTop] (fun T : ℕ ↦ (T : ℝ) ^ (-p)))
    (hδD : δ_D =O[Filter.atTop] (fun T : ℕ ↦ (T : ℝ) ^ (-q)))
    {τ : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ T : ℕ, 1 ≤ T → IsStoppingTime (obsFiltration 𝓧) (τ T))
    (hFA : ∀ᶠ T : ℕ in Filter.atTop,
      (probInfty lam f₀).real {ω | τ T ω ≤ (T : WithTop ℕ)} ≤ δ_F T) :
    (fun T : ℕ ↦ Real.log (T : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ ((latency (probChange lam f₀ f₁) (τ T) T 0 (δ_D T) : ℕ) : ℝ)) := by
  classical
  have hF0 : Tendsto δ_F atTop (nhds 0) :=
    hδF.trans_tendsto ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop)
  have hD0 : Tendsto δ_D atTop (nhds 0) :=
    hδD.trans_tendsto ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop)
  have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
  have hgood : ∀ᶠ T : ℕ in atTop,
      (probInfty lam f₀).real {ω | τ T ω ≤ (T : WithTop ℕ)} ≤ 1 / 4 ∧ δ_D T ≤ 1 / 4 := by
    filter_upwards [hFA, hF0.eventually (gt_mem_nhds hquarter),
      hD0.eventually (gt_mem_nhds hquarter)] with T hFA_T hFT hDT
    exact ⟨hFA_T.trans hFT.le, hDT.le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hgood
  let τ' : ℕ → (ℕ → 𝓧) → WithTop ℕ := fun T ↦ if N₀ ≤ T then τ T else fun _ ↦ ⊤
  have hτ' : ∀ T : ℕ, 1 ≤ T → IsStoppingTime (obsFiltration 𝓧) (τ' T) := fun T hT1 ↦ by
    dsimp only [τ']
    split_ifs
    · exact hτ T hT1
    · intro N
      have hempty : {ω : ℕ → 𝓧 | (⊤ : WithTop ℕ) ≤ (N : WithTop ℕ)} = ∅ := by ext ω; simp
      change MeasurableSet[obsFiltration 𝓧 N] {ω : ℕ → 𝓧 | (⊤ : WithTop ℕ) ≤ (N : WithTop ℕ)}
      rw [hempty]
      exact @MeasurableSet.empty _ (obsFiltration 𝓧 N)
  have hFA' : ∀ T : ℕ, 1 ≤ T →
      (probInfty lam f₀).real {ω | τ' T ω ≤ (T : WithTop ℕ)} ≤ 1 / 4 := fun T _ ↦ by
    dsimp only [τ']
    split_ifs with hge
    · exact (hN₀ T hge).1
    · have hempty : {ω : ℕ → 𝓧 | (⊤ : WithTop ℕ) ≤ (T : WithTop ℕ)} = ∅ := by ext ω; simp
      rw [hempty, measureReal_empty]
      linarith
  have hK : 0 < kConst lam f₀ f₁ := kConst_pos hf₀ hf₁ h_neq h_lr
  have hε : 0 < 1 / (2 * kConst lam f₀ f₁) := by positivity
  have hev := eventually_latency_ge_mul_log hf₀ hf₁ h_neq h_lr hquarter
    (by norm_num : (1 / 4 : ℝ) + 1 / 4 < 1) hτ' hFA' hε
  refine IsBigO.of_bound (2 * kConst lam f₀ f₁) ?_
  filter_upwards [eventually_ge_atTop (max 2 N₀), hev] with T hT hlb
  have hT2 : 2 ≤ T := (le_max_left 2 N₀).trans hT
  have hTN₀ : N₀ ≤ T := (le_max_right 2 N₀).trans hT
  have hτ'_eq : τ' T = τ T := ite_eq_left hTN₀
  rw [hτ'_eq] at hlb
  have hmono : latency (probChange lam f₀ f₁) (τ T) T 0 (1 / 4) ≤
      latency (probChange lam f₀ f₁) (τ T) T 0 (δ_D T) := by
    refine latency_le_of_mem_admissibleDelays ?_
    rcases latency_mem_admissibleDelays (P := probChange lam f₀ f₁) (τ := τ T) (m := 0)
      (δ_D := δ_D T) (by omega : 1 ≤ T) with ⟨hd1, hdT, hd_adm⟩
    exact ⟨hd1, hdT, fun ν hν1 hνd ↦ (hd_adm ν hν1 hνd).trans (hN₀ T hTN₀).2⟩
  have hlb' : (1 / (2 * kConst lam f₀ f₁)) * Real.log (T : ℝ) ≤
      ((latency (probChange lam f₀ f₁) (τ T) T 0 (δ_D T) : ℕ) : ℝ) := by
    have hcoef : 1 / kConst lam f₀ f₁ - 1 / (2 * kConst lam f₀ f₁) =
        1 / (2 * kConst lam f₀ f₁) := by field_simp [hK.ne']; ring
    rw [← hcoef]
    exact hlb.trans (by exact_mod_cast hmono)
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_left hlb' (by positivity : 0 ≤ 2 * kConst lam f₀ f₁)
  have hcancel : (2 * kConst lam f₀ f₁) *
      ((1 / (2 * kConst lam f₀ f₁)) * Real.log (T : ℝ)) = Real.log (T : ℝ) := by
    field_simp [hK.ne']
  rwa [hcancel] at hmul

end NonAsymptoticBounds

end Papers.arxiv_2511_12803
