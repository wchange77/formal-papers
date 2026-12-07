module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Giuseppe Caire, Sławomir
   Stańczak, "Robust mmWave/sub-THz multi-connectivity using minimal coordination and coarse
   synchronization", arXiv:2308.02324 (v1), https://arxiv.org/abs/2308.02324. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02324.CoarseSync

import PaperLib.Probability.Concentration.Hoeffding
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Worst-Case OFDM NCJT, Phase Diversity Concentration, and Outage Rates

Formalization of Section IV.B and Appendices E–F (`prop:R_worstcase`, `prop:hoeffding`, and
`prop:R_out_worstcase`) of Miretti, Caire, and Stańczak (`arXiv:2308.02324v1`), under standard Lean
axioms.

* `counterexample_prop_R_worstcase_of_lt_half`, `counterexample_prop_R_worstcase`,
  `counterexample_prop_R_out_worstcase_of_lt_half`, `counterexample_prop_R_out_worstcase`: Case-1
  counterexamples showing why `τ_max > 0` alone is insufficient when `0 < τ_max < 1 / 2`.
* `rBarSubcarrier_half_le`, `prop_R_worstcase_finite`, `prop_R_worstcase_tendsto`: coordinatewise
  phase-invariance minimization and repaired worst-case OFDM NCJT ergodic rate under
  `1 / 2 ≤ τ_max`.
* `prop_hoeffding_tail_le`, `prop_hoeffding_tendstoInProbability`: conditional Hoeffding
  concentration in probability of the OFDM phase-diversity instantaneous rate for all `τ ≥ 0`.
* `prop_R_out_worstcase_finite`, `prop_R_out_worstcase_tendsto`: repaired worst-case OFDM
  phase-diversity outage rate under `1 ≤ L` and `1 / 2 ≤ τ_max`.
-/

public section

namespace Papers.arxiv_2308_02324

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Private measurability, shift-invariance, and counterexample helpers -/

private lemma sInf_Icc_eq_half {L : ℕ} {F : (Fin L → ℝ) → ℝ} {τ_max : ℝ} (hτ : 1 / 2 ≤ τ_max)
    (hmin : ∀ τ : Fin L → ℝ, F (fun _ ↦ 1 / 2) ≤ F τ) :
    sInf { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧ R = F τ } =
      F (fun _ ↦ 1 / 2) :=
  let hmem : F (fun _ ↦ 1 / 2) ∈
      { R : ℝ | ∃ τ : Fin L → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧ R = F τ } :=
    ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, hτ⟩, rfl⟩
  le_antisymm (csInf_le ⟨_, fun _ ⟨τ, _, hR⟩ ↦ hR ▸ hmin τ⟩ hmem)
    (le_csInf ⟨_, hmem⟩ fun _ ⟨τ, _, hR⟩ ↦ hR ▸ hmin τ)

private lemma one_add_cos_nonneg (x : ℝ) : 0 ≤ 1 + Real.cos x := by
  linarith [Real.neg_one_le_cos x]

private lemma inv_add_mul_le_one (K D : ℕ) : ((K + D : ℝ)⁻¹) * (K : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (K + D) with h0 | hpos
  · simp [show K = 0 by omega]
  · rw [← div_eq_inv_mul, div_le_one (by exact_mod_cast hpos)]; exact_mod_cast Nat.le_add_right K D

private lemma norm_channelCoeff_le_one (β : Bool) (θ : ℝ) : ‖channelCoeff β θ‖ ≤ 1 := by
  have hsq : ‖channelCoeff β θ‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_channelCoeff]; split_ifs <;> norm_num
  nlinarith [norm_nonneg (channelCoeff β θ)]

private lemma normSq_fracDelayDFT_two_zero (δ : ℝ) : ‖fracDelayDFT δ 2 0‖ ^ 2 = 1 := by
  rw [normSq_fracDelayDFT]; simp; ring

private lemma normSq_fracDelayDFT_two_one (δ : ℝ) : ‖fracDelayDFT δ 2 1‖ ^ 2 = (1 - 2 * δ) ^ 2 := by
  rw [normSq_fracDelayDFT]; simp; ring

private lemma berHalf_fin1_singleton (x : Bool) :
    (Measure.pi fun _ : Fin 1 ↦ Ber(false, true, (⟨1 / 2, by norm_num⟩ : unitInterval))).real
      {fun _ : Fin 1 ↦ x} = 1 / 2 := by
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  cases x <;> [simp; (simp; norm_num)]

private lemma berHalf_fin1_integral (f : Bool → ℝ) :
    ∫ b : Fin 1 → Bool, f (b 0) ∂(Measure.pi fun _ : Fin 1 ↦
        Ber(false, true, (⟨1 / 2, by norm_num⟩ : unitInterval))) =
      (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  let μb := Measure.pi fun _ : Fin 1 ↦ Ber(false, true, (⟨1 / 2, by norm_num⟩ : unitInterval))
  rw [integral_fintype Integrable.of_finite, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm,
    Fintype.sum_bool]
  change μb.real {fun _ ↦ true} * f true + μb.real {fun _ ↦ false} * f false = _
  rw [berHalf_fin1_singleton true, berHalf_fin1_singleton false]

private lemma outageRate_finOne_bool (g : Bool → ℝ) (hg0 : g false = 0) (hg1 : 0 ≤ g true) :
    outageRate (fun b : Fin 1 → Bool ↦ g (b 0)) (Measure.pi fun _ : Fin 1 ↦
        Ber(false, true, (⟨1 / 2, by norm_num⟩ : unitInterval))) = (1 / 2 : ℝ) * g true := by
  let h : ℕ → ℝ := fun i ↦ if i = 0 then 0 else g true
  have hmono : Monotone h := fun m n hmn ↦ by
    dsimp [h]; split_ifs <;> first | exact le_rfl | exact hg1 | omega
  rw [show (fun b : Fin 1 → Bool ↦ g (b 0)) = fun b ↦ h (activeCount b) from funext fun b ↦ by
      rw [activeCount_apply]; cases hb : b 0 <;> simp [h, hb, hg0],
    outageRate_comp_activeCount (le_refl 1) hmono (by simp [h]) activeCount_le]
  simp only [Finset.Icc_self, Finset.sup'_singleton]
  rw [show ({b : Fin 1 → Bool | 1 ≤ activeCount b} : Set (Fin 1 → Bool)) = {fun _ ↦ true} by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]
      rw [activeCount_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      cases b 0 <;> simp,
    berHalf_fin1_singleton true]; simp [h, mul_comm]

private lemma tendsto_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (fun K ↦ f K i) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun K ↦ s.sup' hs (f K)) Filter.atTop (𝓝 (s.sup' hs g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s' ha ih =>
      by_cases hs' : s'.Nonempty
      · simp_rw [Finset.sup'_insert hs']
        exact (hf a (Finset.mem_insert_self a s')).max
          (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs'
        simpa using hf a (Finset.mem_insert_self a ∅)

private lemma outageRate_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ) :
    outageRate X μ ≤ outageRate Y μ := by
  rw [outageRate_apply]; refine ciSup_le fun r ↦ ?_
  by_cases hr0 : r ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hr0 ENNReal.toReal_nonneg).trans (outageRate_nonneg Y μ)
  · have hbdd : BddAbove (Set.range fun t : ℝ ↦ t * μ.real {ω | t ≤ Y ω}) :=
      ⟨∫ ω, Y ω ∂μ, Set.forall_mem_range.mpr fun t ↦ mul_meas_ge_le_integral_of_nonneg hY_nn
        hY_int t⟩
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (s₁ := {ω | r ≤ X ω})
        (s₂ := {ω | r ≤ Y ω}) (fun _ hω ↦ hω.trans (hXY _)) (measure_ne_top _ _))
      (lt_of_not_ge hr0).le).trans (by rw [outageRate_apply]; exact le_ciSup hbdd r)

private lemma avg_log_one_add_half_cos_bound {a B P : ℝ} (ha0 : 0 ≤ a) (haB : a ≤ B)
    (hP : 0 ≤ P) (K D : ℕ) : ‖((K + D : ℝ)⁻¹) * ∑ k : Fin K, Real.log (1 + a * (P / 2) *
      (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))‖ ≤ Real.log (1 + B * P) := by
  have hB0 : 0 ≤ B := ha0.trans haB
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg
    fun k _ ↦ Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg ha0 (by positivity)) (one_add_cos_nonneg _)))))]
  have hsum : ∑ k : Fin K, Real.log (1 + a * (P / 2) *
        (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ≤ (K : ℝ) * Real.log (1 + B * P) :=
    (Finset.sum_le_sum fun k _ ↦ by
      have hcos : 1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) ≤ 2 := by
        linarith [Real.cos_le_one (2 * Real.pi * (k : ℝ) / (K : ℝ))]
      have hcos0 := one_add_cos_nonneg (2 * Real.pi * (k : ℝ) / (K : ℝ))
      exact Real.log_le_log (by positivity) (by calc
        1 + a * (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))
            ≤ 1 + B * (P / 2) * 2 := by gcongr
        _ = 1 + B * P := by ring)).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity))).trans
    (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (inv_add_mul_le_one K D)
      (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hB0 hP)))).trans_eq (one_mul _))

private lemma measurable_log_one_add_normSq {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : Measurable f) (P : ℝ) : Measurable fun x ↦ Real.log (1 + ‖f x‖ ^ 2 * P) :=
  Real.measurable_log.comp (measurable_const.add
    (((continuous_norm.measurable.comp hf).pow_const 2).mul measurable_const))

private lemma integrable_log_one_add_norm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℂ} (hm : Measurable f) {B P : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hB0 : 0 ≤ B) (hP : 0 ≤ P) : Integrable (fun x ↦ Real.log (1 + ‖f x‖ ^ 2 * P)) μ := by
  refine Integrable.of_bound (measurable_log_one_add_normSq hm P).aestronglyMeasurable
    (Real.log (1 + B ^ 2 * P)) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hsq : ‖f x‖ ^ 2 ≤ B ^ 2 := by nlinarith [norm_nonneg (f x), hB x]
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
  exact Real.log_le_log (by positivity) (by nlinarith)

private lemma tendsto_integral_avg_log_one_add_half_cos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {h : α → ℂ} (hm : Measurable h)
    {B P : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hB0 : 0 ≤ B) (hP : 0 ≤ P) (D : ℕ) :
    Filter.Tendsto (fun K : ℕ ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ x, Real.log (1 + ‖h x‖ ^ 2 *
        (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ∂μ) Filter.atTop
      (𝓝 (∫ x, Real.log (1 + ‖h x‖ ^ 2 * (P / 4) +
        (Real.sqrt (1 + ‖h x‖ ^ 2 * P) - 1) / 2) ∂μ)) := by
  rw [show (fun K : ℕ ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ x, Real.log (1 + ‖h x‖ ^ 2 * (P / 2) *
      (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ∂μ) = fun K : ℕ ↦ ∫ x, ((K + D : ℝ)⁻¹) *
        ∑ k : Fin K, Real.log (1 + ‖h x‖ ^ 2 * (P / 2) *
          (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ∂μ from funext fun K ↦ by
      rw [← integral_finsetSum Finset.univ (fun k _ ↦ by
          simp_rw [mul_assoc (‖h _‖ ^ 2)]
          exact integrable_log_one_add_norm_sq μ hm hB hB0
            (mul_nonneg (div_nonneg hP zero_le_two) (one_add_cos_nonneg _))),
        ← integral_const_mul]]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ Real.log (1 + B ^ 2 * P))
    (fun K ↦ (Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ Real.measurable_log.comp
      (measurable_const.add ((((continuous_norm.measurable.comp hm).pow_const 2).mul
        measurable_const).mul measurable_const))) _).aestronglyMeasurable)
    (integrable_const _) (fun K ↦ Filter.Eventually.of_forall fun x ↦
      avg_log_one_add_half_cos_bound (sq_nonneg _) (by nlinarith [norm_nonneg (h x), hB x]) hP K D)
    (Filter.Eventually.of_forall fun x ↦ tendsto_avg_log_one_add_half_cos (sq_nonneg _) hP D)

private lemma integral_comp_phaseShift_cexp {L : ℕ} (α : Fin L → ℝ)
    {F : (Fin L → ℂ) → ℝ} (hF_meas : Measurable F) :
    ∫ t : Fin L → ℝ, F (fun l ↦ Complex.exp (Complex.I * (t l + α l)))
        ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) =
      ∫ t : Fin L → ℝ, F (fun l ↦ Complex.exp (Complex.I * t l))
        ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) := by
  let μL := Measure.pi fun _ : Fin L ↦ phaseMeasure
  let ν := phaseMeasure.map (fun θ : ℝ ↦ Complex.exp (Complex.I * θ))
  have hν_prob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hind : iIndepFun (fun l (t : Fin L → ℝ) ↦ t l) μL :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let X : (Fin L → ℝ) → (Fin L → ℂ) := fun t l ↦ Complex.exp (Complex.I * (t l + α l))
  let Y : (Fin L → ℝ) → (Fin L → ℂ) := fun t l ↦ Complex.exp (Complex.I * t l)
  have hX_pi := (hind.comp (fun l θ ↦ Complex.exp (Complex.I * (θ + α l)))
    fun _ ↦ by fun_prop).hasLaw_pi fun l ↦ (HasLaw.mk (by fun_prop : Measurable fun θ : ℝ ↦
      Complex.exp (Complex.I * (θ + α l))).aemeasurable
      (map_phaseShift_cexp_phaseMeasure (α l))).fun_comp
      (measurePreserving_eval (fun _ : Fin L ↦ phaseMeasure) l).hasLaw
  have hY_pi := (hind.comp (fun _ θ ↦ Complex.exp (Complex.I * θ))
    fun _ ↦ by fun_prop).hasLaw_pi fun l ↦ (HasLaw.mk (by fun_prop : Measurable fun θ : ℝ ↦
      Complex.exp (Complex.I * θ)).aemeasurable rfl).fun_comp
      (measurePreserving_eval (fun _ : Fin L ↦ phaseMeasure) l).hasLaw
  rw [show ∫ t : Fin L → ℝ, F (X t) ∂μL = ∫ z, F z ∂(Measure.pi fun _ : Fin L ↦ ν) by
      rw [← hX_pi.map_eq]; exact (integral_map hX_pi.aemeasurable
        (by rw [hX_pi.map_eq]; exact hF_meas.aestronglyMeasurable)).symm, ← hY_pi.map_eq]
  exact integral_map hY_pi.aemeasurable (by rw [hY_pi.map_eq]; exact hF_meas.aestronglyMeasurable)

private lemma integral_subcarrier_phaseShift {L : ℕ} (b : Fin L → Bool) (K : ℕ) (k : Fin K)
    (P : ℝ) (τ α : Fin L → ℝ) :
    ∫ t : Fin L → ℝ, Real.log (1 + ‖∑ l : Fin L,
        channelCoeff (b l) (t l + α l) * fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
        ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) = rBarSubcarrier b K k P τ := by
  let F : (Fin L → ℂ) → ℝ := fun z ↦ Real.log (1 + ‖∑ l : Fin L,
    (if b l then (1 : ℂ) else 0) * z l * fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
  have hF_meas : Measurable F := measurable_log_one_add_normSq (Finset.measurable_sum _ fun l _ ↦
    (measurable_const.mul (measurable_pi_apply l)).mul measurable_const) P
  simp_rw [rBarSubcarrier_apply, channelCoeff_apply, Complex.ofReal_add]
  exact integral_comp_phaseShift_cexp α hF_meas

private lemma rBarSubcarrier_coord_le {L : ℕ} (b : Fin L → Bool) (K : ℕ) (k : Fin K)
    {P : ℝ} (hP : 0 ≤ P) (τ : Fin L → ℝ) (l' : Fin L) :
    rBarSubcarrier b K k P (Function.update τ l' (1 / 2)) ≤ rBarSubcarrier b K k P τ := by
  cases L with
  | zero => exact l'.elim0
  | succ n =>
      by_cases hbl : b l' = false
      · rw [rBarSubcarrier_apply, rBarSubcarrier_apply]
        refine (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ congrArg
          (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2 * P)) (Finset.sum_congr rfl fun l _ ↦ by
            by_cases hl : l = l'
            · subst hl; simp [hbl, channelCoeff_apply]
            · simp [Function.update_of_ne hl]))).le
      · have hbl_true : b l' = true := Bool.eq_true_of_not_eq_false hbl
        let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ phaseMeasure
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) l'
        have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ phaseMeasure) l'
        let X : (Fin n → ℝ) → ℂ := fun u ↦ ∑ j : Fin n, channelCoeff (b (l'.succAbove j)) (u j) *
          fracDelayDFT (delayFrac (τ (l'.succAbove j))) K k
        let y := fracDelayDFT (delayFrac (τ l')) K k
        let y' := fracDelayDFT (delayFrac (1 / 2 : ℝ)) K k
        let F (w : ℂ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
          Real.log (1 + ‖X p.2 + Complex.exp (Complex.I * p.1) * w‖ ^ 2 * P)
        have hcomp (z : ℝ) : (fun t : Fin (n + 1) → ℝ ↦ Real.log (1 + ‖∑ l : Fin (n + 1),
            channelCoeff (b l) (t l) *
              fracDelayDFT (delayFrac (Function.update τ l' z l)) K k‖ ^ 2 * P)) =
            fun t ↦ F (fracDelayDFT (delayFrac z) K k) (e t) := funext fun t ↦ by
          dsimp [F, X, e]
          rw [Fin.sum_univ_succAbove _ l', add_comm (channelCoeff _ _ * _), hbl_true,
            channelCoeff_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
            Function.update_self, MeasurableEquiv.piFinSuccAbove_apply,
            Fin.insertNthEquiv_symm_apply]
          simp_rw [Fin.removeNth_apply, Function.update_of_ne (l'.succAbove_ne _)]
        have hX_meas : Measurable X := Finset.measurable_sum _ fun j _ ↦
          (measurable_channelCoeff.comp (f := fun u : Fin n → ℝ ↦ (b (l'.succAbove j), u j))
            (measurable_const.prodMk (measurable_pi_apply j))).mul measurable_const
        have hX_bd (u : Fin n → ℝ) : ‖X u‖ ≤
            ∑ j : Fin n, ‖fracDelayDFT (delayFrac (τ (l'.succAbove j))) K k‖ :=
          (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
              (norm_channelCoeff_le_one _ _))
        have hF_int (w : ℂ) : Integrable (F w) (phaseMeasure.prod μn) :=
          integrable_log_one_add_norm_sq _ ((hX_meas.comp measurable_snd).add
              ((Complex.continuous_exp.measurable.comp (measurable_const.mul
                (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
                measurable_const))
            (B := (∑ j : Fin n,
              ‖fracDelayDFT (delayFrac (τ (l'.succAbove j))) K k‖) + ‖w‖)
            (fun p ↦ (norm_add_le (X p.2) (Complex.exp (Complex.I * p.1) * w)).trans (by
              rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
              exact add_le_add (hX_bd p.2) le_rfl))
            (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg w)) hP
        have hinner (w : ℂ) (u : Fin n → ℝ) : (∫ θ : ℝ, F w (θ, u) ∂phaseMeasure) =
            closedFormGain (‖X u‖ ^ 2 * P) (‖w‖ ^ 2 * P) := by
          dsimp [F]; rw [phaseMeasure_def]
          exact expected_log_one_add_mul_norm_sq_phaseShift (X u) w P hP
        have hint_outer (w : ℂ) : Integrable
            (fun u : Fin n → ℝ ↦ closedFormGain (‖X u‖ ^ 2 * P) (‖w‖ ^ 2 * P)) μn :=
          (hF_int w).integral_prod_right.congr (Filter.Eventually.of_forall (hinner w))
        rw [rBarSubcarrier_apply, rBarSubcarrier_apply, hcomp (1 / 2)]
        conv_rhs => rw [← Function.update_eq_self l' τ, hcomp (τ l')]
        rw [he.integral_comp' (F y'), he.integral_comp' (F y),
          integral_prod_symm (F y') (hF_int y'), integral_prod_symm (F y) (hF_int y)]
        simp_rw [hinner]
        refine integral_mono (hint_outer y') (hint_outer y) fun u ↦
          (strictMonoOn_closedFormGain (mul_nonneg (sq_nonneg ‖X u‖) hP)).monotoneOn
            (mul_nonneg (sq_nonneg _) hP) (mul_nonneg (sq_nonneg _) hP)
            (mul_le_mul_of_nonneg_right ?_ hP)
        dsimp [y', y]; rw [delayFrac_of_nonneg_lt_one (by norm_num)]
        exact normSq_fracDelayDFT_half_le (delayFrac (τ l')) K k

/-! ### Half-sample minimality, evaluations, and Case-1 counterexamples -/

/-- Half-sample delays minimize `rBarSubcarrier` over all delay vectors `τ : Fin L → ℝ`. -/
theorem rBarSubcarrier_half_le {L : ℕ} (b : Fin L → Bool) (K : ℕ) (k : Fin K)
    {P : ℝ} (hP : 0 ≤ P) (τ : Fin L → ℝ) :
    rBarSubcarrier b K k P (fun _ ↦ 1 / 2) ≤ rBarSubcarrier b K k P τ := by
  let delaySeq : ℕ → Fin L → ℝ := fun m l ↦ if l.1 < m then 1 / 2 else τ l
  have hstep : ∀ m : ℕ, m ≤ L → rBarSubcarrier b K k P (delaySeq m) ≤ rBarSubcarrier b K k P τ := by
    intro m hm; induction m with
    | zero => simp [delaySeq]
    | succ m ih =>
        have hupd : delaySeq (m + 1) = Function.update (delaySeq m) ⟨m, hm⟩ (1 / 2) := by
          funext l; by_cases hl : l = ⟨m, hm⟩
          · subst hl; simp [delaySeq]
          · have hne : l.1 ≠ m := fun h ↦ hl (Fin.ext h)
            simp only [delaySeq, Function.update_of_ne hl]
            by_cases hlt : l.1 < m <;> simp [hlt, show l.1 < m + 1 ↔ l.1 < m by omega]
        rw [hupd]; exact (rBarSubcarrier_coord_le b K k hP (delaySeq m) ⟨m, hm⟩).trans
          (ih (Nat.le_of_lt hm))
  rw [← show delaySeq L = fun _ ↦ 1 / 2 from funext fun l ↦ by simp [delaySeq, l.isLt]]
  exact hstep L le_rfl

/-- Evaluation of `ofdmNCJTRateAtDelay` at half-sample delays `τ = fun _ ↦ 1 / 2`. -/
theorem ofdmNCJTRateAtDelay_half (L K D : ℕ) (p_B : unitInterval) (P : ℝ) :
    ofdmNCJTRateAtDelay L K D p_B P (fun _ ↦ 1 / 2) = halfDelayNCJTRate L K D p_B P := by
  rw [ofdmNCJTRateAtDelay_apply, halfDelayNCJTRate_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hfac : ∑ l : Fin L, subcarrierChannelCoeff (ω.1 l) (ω.2 l) (1 / 2) K k =
      ncjtEffChannel ω.1 ω.2 * fracDelayDFT (1 / 2) K k := by
    rw [ncjtEffChannel_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [subcarrierChannelCoeff_apply, delayInt_of_nonneg_lt_one (by norm_num),
      delayFrac_of_nonneg_lt_one (by norm_num)]; simp
  dsimp only; rw [hfac, norm_mul, mul_pow, normSq_fracDelayDFT_half]; congr 2; ring

/-- Evaluation of `ofdmPhaseDivOutageAtDelay` at half-sample delays `τ = fun _ ↦ 1 / 2`. -/
theorem ofdmPhaseDivOutageAtDelay_half {L : ℕ} (hL : 1 ≤ L) (K D : ℕ)
    (p_B : unitInterval) {P : ℝ} (hP : 0 ≤ P) :
    ofdmPhaseDivOutageAtDelay L K D p_B P (fun _ ↦ 1 / 2) =
      halfDelayPhaseDivOutage L K D p_B P := by
  let g : ℕ → ℝ := fun i ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrierHalf i K k P
  have hg_mono : Monotone g := fun m n hmn ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ by
      rw [rBarSubcarrierHalf_eq_rBar, rBarSubcarrierHalf_eq_rBar]
      exact rBar_mono (mul_nonneg (div_nonneg hP zero_le_two) (one_add_cos_nonneg _)) hmn)
    (inv_nonneg.mpr (by positivity))
  rw [ofdmPhaseDivOutageAtDelay_apply, halfDelayPhaseDivOutage_of_one_le hL,
    show (fun b : Fin L → Bool ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, rBarSubcarrier b K k P
        (fun _ ↦ 1 / 2)) = fun b ↦ g (activeCount b) from funext fun b ↦ by
      dsimp [g]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ rBarSubcarrier_half_eq_rBar b K k hP,
    outageRate_comp_activeCount hL hg_mono (by simp [g, rBarSubcarrierHalf_apply]) activeCount_le]
  congr 1; funext i; exact mul_comm _ _

private lemma quarter_ncjt_eval (τ : Fin 1 → ℝ) (h1 : τ 0 < 1) :
    let pB : unitInterval := ⟨1 / 2, by norm_num⟩
    let S := (1 / 8 : ℝ) * (Real.log 2 + Real.log (1 + (1 - 2 * τ 0) ^ 2))
    ofdmNCJTRateAtDelay 1 2 2 pB 1 τ = S ∧ ofdmPhaseDivOutageAtDelay 1 2 2 pB 1 τ = S := by
  intro pB S; have hfrac : delayFrac (τ 0) = τ 0 := delayFrac_of_nonneg_lt_one h1
  let g : Bool → ℝ := fun b ↦
    if b then (1 / 4 : ℝ) * (Real.log 2 + Real.log (1 + (1 - 2 * τ 0) ^ 2)) else 0
  have hc : ofdmCapacityRateAtDelay 1 2 2 pB 1 τ = S := by
    rw [ofdmCapacityRateAtDelay_apply, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [berHalf_fin1_integral (fun x ↦ Real.log (1 + (if x then (1 : ℝ) else 0) *
        ‖fracDelayDFT (delayFrac (τ 0)) 2 0‖ ^ 2 * 1)),
      berHalf_fin1_integral (fun x ↦ Real.log (1 + (if x then (1 : ℝ) else 0) *
        ‖fracDelayDFT (delayFrac (τ 0)) 2 1‖ ^ 2 * 1)),
      hfrac, normSq_fracDelayDFT_two_zero, normSq_fracDelayDFT_two_one]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, zero_mul, add_zero, Real.log_one, mul_zero]
    dsimp [S]; norm_num; ring
  have ho : ofdmOutageCapAtDelay 1 2 2 pB 1 τ = S := by
    rw [ofdmOutageCapAtDelay_apply, show (fun b : Fin 1 → Bool ↦ (((2 : ℕ) + (2 : ℕ) : ℝ)⁻¹) *
        ∑ k : Fin 2, Real.log (1 + ∑ l : Fin 1, (if b l then (1 : ℝ) else 0) *
          ‖fracDelayDFT (delayFrac (τ l)) 2 k‖ ^ 2 * 1)) = fun b ↦ g (b 0) from funext fun b ↦ by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        cases b 0 <;> [simp [g]; (dsimp [g]; rw [Fin.sum_univ_two, hfrac,
          normSq_fracDelayDFT_two_zero, normSq_fracDelayDFT_two_one]; norm_num)],
      outageRate_finOne_bool g rfl (mul_nonneg (by norm_num) (add_nonneg
        (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith [sq_nonneg (1 - 2 * τ 0)]))))]
    dsimp [g, S]; ring
  have hr : ofdmNCJTRateAtDelay 1 2 2 pB 1 τ = S := by
    rw [← hc, ofdmNCJTRateAtDelay_apply, ofdmCapacityRateAtDelay_eq_integral_modelMeasure]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      normSq_subcarrierChannelCoeff]
  have hpo : ofdmPhaseDivOutageAtDelay 1 2 2 pB 1 τ = S := by
    rw [← ho, ofdmPhaseDivOutageAtDelay_apply, ofdmOutageCapAtDelay_apply]
    congr 1; funext b; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rBarSubcarrier_apply]; simp_rw [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, normSq_channelCoeff,
      integral_const, probReal_univ, one_smul]
  exact ⟨hr, hpo⟩

private lemma quarter_halfDelay_ncjt_eval :
    let pB : unitInterval := ⟨1 / 2, by norm_num⟩
    let H := (1 / 8 : ℝ) * Real.log 2
    halfDelayNCJTRate 1 2 2 pB 1 = H ∧ halfDelayPhaseDivOutage 1 2 2 pB 1 = H := by
  intro pB H; have hq := quarter_ncjt_eval (fun _ ↦ 1 / 2) (by norm_num)
  rw [show (1 / 8 : ℝ) * (Real.log 2 + Real.log (1 + (1 - 2 * (1 / 2 : ℝ)) ^ 2)) = H by
    norm_num [H]] at hq
  rw [← ofdmNCJTRateAtDelay_half, ← ofdmPhaseDivOutageAtDelay_half le_rfl 2 2 pB zero_le_one]
  exact hq

private lemma counterexample_sInf_strict_gt {F : (Fin 1 → ℝ) → ℝ} {τ_max : ℝ}
    (h0 : 0 < τ_max) (h1 : τ_max < 1 / 2)
    (hF : ∀ τ : Fin 1 → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) →
      F τ = (1 / 8 : ℝ) * (Real.log 2 + Real.log (1 + (1 - 2 * τ 0) ^ 2))) :
    (1 / 8 : ℝ) * Real.log 2 <
      sInf { R : ℝ | ∃ τ : Fin 1 → ℝ, (∀ l, τ l ∈ Set.Icc 0 τ_max) ∧ R = F τ } := by
  let lb : ℝ := (1 / 8 : ℝ) * (Real.log 2 + Real.log (1 + (1 - 2 * τ_max) ^ 2))
  have hlog_pos : 0 < Real.log (1 + (1 - 2 * τ_max) ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_ne_zero (by linarith : 1 - 2 * τ_max ≠ 0)])
  have hlt : (1 / 8 : ℝ) * Real.log 2 < lb := by dsimp [lb]; linarith
  refine lt_of_lt_of_le hlt (le_csInf ⟨F (fun _ ↦ 0), fun _ ↦ 0, fun _ ↦ ⟨le_rfl, h0.le⟩, rfl⟩ ?_)
  rintro R ⟨τ, hτ, rfl⟩; rw [hF τ hτ]
  have hsq : (1 - 2 * τ_max) ^ 2 ≤ (1 - 2 * τ 0) ^ 2 := by nlinarith [(hτ 0).2]
  have hlog := Real.log_le_log (by positivity) (add_le_add_right hsq 1)
  dsimp [lb]; linarith

/-- Counterexample for worst-case NCJT ergodic rate when `0 < τ_max < 1 / 2`. -/
theorem counterexample_prop_R_worstcase_of_lt_half {τ_max : ℝ} (h0 : 0 < τ_max)
    (h1 : τ_max < 1 / 2) : halfDelayNCJTRate 1 2 2 ⟨1 / 2, by norm_num⟩ 1 <
      ofdmWorstCaseNCJTRate 1 2 2 ⟨1 / 2, by norm_num⟩ 1 τ_max := by
  rw [quarter_halfDelay_ncjt_eval.1, ofdmWorstCaseNCJTRate_apply]
  exact counterexample_sInf_strict_gt h0 h1 fun τ hτ ↦
    (quarter_ncjt_eval τ (lt_of_le_of_lt (hτ 0).2 (by linarith))).1

/-- Concrete counterexample for worst-case NCJT ergodic rate at `τ_max = 1 / 4`. -/
theorem counterexample_prop_R_worstcase : halfDelayNCJTRate 1 2 2 ⟨1 / 2, by norm_num⟩ 1 <
    ofdmWorstCaseNCJTRate 1 2 2 ⟨1 / 2, by norm_num⟩ 1 (1 / 4) :=
  counterexample_prop_R_worstcase_of_lt_half (by norm_num) (by norm_num)

/-- Counterexample for worst-case phase-diversity outage rate when `0 < τ_max < 1 / 2`. -/
theorem counterexample_prop_R_out_worstcase_of_lt_half {τ_max : ℝ} (h0 : 0 < τ_max)
    (h1 : τ_max < 1 / 2) : halfDelayPhaseDivOutage 1 2 2 ⟨1 / 2, by norm_num⟩ 1 <
      ofdmWorstCasePhaseDivOutage 1 2 2 ⟨1 / 2, by norm_num⟩ 1 τ_max := by
  rw [quarter_halfDelay_ncjt_eval.2, ofdmWorstCasePhaseDivOutage_apply]
  exact counterexample_sInf_strict_gt h0 h1 fun τ hτ ↦
    (quarter_ncjt_eval τ (lt_of_le_of_lt (hτ 0).2 (by linarith))).2

/-- Concrete counterexample for worst-case phase-diversity outage rate at `τ_max = 1 / 4`. -/
theorem counterexample_prop_R_out_worstcase :
    halfDelayPhaseDivOutage 1 2 2 ⟨1 / 2, by norm_num⟩ 1 <
      ofdmWorstCasePhaseDivOutage 1 2 2 ⟨1 / 2, by norm_num⟩ 1 (1 / 4) :=
  counterexample_prop_R_out_worstcase_of_lt_half (by norm_num) (by norm_num)

/-! ### Repaired NCJT worst-case rate (`prop:R_worstcase`) -/

private lemma ofdmNCJTRateAtDelay_eq_rBarSubcarrier (L K D : ℕ) (p_B : unitInterval) {P : ℝ}
    (hP : 0 ≤ P) (τ : Fin L → ℝ) :
    ofdmNCJTRateAtDelay L K D p_B P τ =
      ((K + D : ℝ)⁻¹) * ∑ k : Fin K, ∫ b : Fin L → Bool, rBarSubcarrier b K k P τ
        ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by
  rw [ofdmNCJTRateAtDelay_apply]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm : Measurable (fun ω : (Fin L → Bool) × (Fin L → ℝ) ↦
      ∑ l : Fin L, subcarrierChannelCoeff (ω.1 l) (ω.2 l) (τ l) K k) :=
    Finset.measurable_sum _ fun l _ ↦ (measurable_subcarrierChannelCoeff (τ l) K k).comp
      (f := fun ω : (Fin L → Bool) × (Fin L → ℝ) ↦ (ω.1 l, ω.2 l))
      (((measurable_pi_apply l).comp measurable_fst).prodMk
        ((measurable_pi_apply l).comp measurable_snd))
  have hint_prod := integrable_log_one_add_norm_sq (modelMeasure L p_B) hm
    (fun ω ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
      rw [subcarrierChannelCoeff_apply, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_channelCoeff_le_one _ _)))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hP
  rw [modelMeasure_def] at hint_prod ⊢; rw [integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_); dsimp only
  let α : Fin L → ℝ := fun l ↦ -(2 * Real.pi * (k : ℝ) * (delayInt (τ l) : ℝ) / (K : ℝ))
  rw [show (fun t : Fin L → ℝ ↦ Real.log (1 + ‖∑ l : Fin L,
        subcarrierChannelCoeff (b l) (t l) (τ l) K k‖ ^ 2 * P)) =
      fun t ↦ Real.log (1 + ‖∑ l : Fin L,
        channelCoeff (b l) (t l + α l) * fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P) from
      funext fun t ↦ congrArg (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2 * P))
        (Finset.sum_congr rfl fun l _ ↦ by rw [subcarrierChannelCoeff_apply, sub_eq_add_neg])]
  exact integral_subcarrier_phaseShift b K k P τ α

/-- Repaired finite-`K` worst-case OFDM NCJT ergodic rate under `1 / 2 ≤ τ_max`. -/
theorem prop_R_worstcase_finite (L K D : ℕ) (p_B : unitInterval) {P τ_max : ℝ}
    (hP : 0 ≤ P) (hτ : 1 / 2 ≤ τ_max) :
    ofdmWorstCaseNCJTRate L K D p_B P τ_max = halfDelayNCJTRate L K D p_B P := by
  rw [ofdmWorstCaseNCJTRate_apply, sInf_Icc_eq_half hτ fun τ ↦ by
    rw [ofdmNCJTRateAtDelay_eq_rBarSubcarrier L K D p_B hP (fun _ ↦ 1 / 2),
      ofdmNCJTRateAtDelay_eq_rBarSubcarrier L K D p_B hP τ]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ integral_mono
      Integrable.of_finite Integrable.of_finite fun b ↦ rBarSubcarrier_half_le b K k hP τ)
      (inv_nonneg.mpr (by positivity)), ofdmNCJTRateAtDelay_half]

/-- Repaired large-`K` limit of the worst-case OFDM NCJT ergodic rate under `1 / 2 ≤ τ_max`. -/
theorem prop_R_worstcase_tendsto (L D : ℕ) (p_B : unitInterval) {P τ_max : ℝ}
    (hP : 0 ≤ P) (hτ : 1 / 2 ≤ τ_max) :
    Filter.Tendsto (fun K : ℕ ↦ ofdmWorstCaseNCJTRate L K D p_B P τ_max) Filter.atTop
      (𝓝 (halfDelayNCJTRateLimit L p_B P)) := by
  have hncjt_bd : ∀ ω : (Fin L → Bool) × (Fin L → ℝ), ‖ncjtEffChannel ω.1 ω.2‖ ≤ (L : ℝ) := by
    intro ω; rw [ncjtEffChannel_apply]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦
      norm_channelCoeff_le_one _ _).trans_eq (by simp))
  have hncjt_meas : Measurable (fun ω : (Fin L → Bool) × (Fin L → ℝ) ↦ ncjtEffChannel ω.1 ω.2) :=
    ncjtEffChannel_def ▸ Finset.measurable_sum _ fun l _ ↦ measurable_channelCoeff.comp
      (f := fun ω : (Fin L → Bool) × (Fin L → ℝ) ↦ (ω.1 l, ω.2 l))
      (((measurable_pi_apply l).comp measurable_fst).prodMk
        ((measurable_pi_apply l).comp measurable_snd))
  simp_rw [prop_R_worstcase_finite L _ D p_B hP hτ, halfDelayNCJTRate_apply]
  rw [halfDelayNCJTRateLimit_apply]
  exact tendsto_integral_avg_log_one_add_half_cos (modelMeasure L p_B) hncjt_meas hncjt_bd
    (Nat.cast_nonneg _) hP D

/-! ### Hoeffding concentration (`prop:hoeffding`) and worst-case outage (`prop:R_out_worstcase`) -/

private lemma measurable_ofdmPhaseDivSubcarrierRate_prod {L K : ℕ} (P : ℝ) (τ : Fin L → ℝ)
    (k : Fin K) :
    Measurable (fun q : ((Fin L → Bool) × (Fin L → ℝ)) × (Fin K → Fin L → ℝ) ↦
      ofdmPhaseDivSubcarrierRate P q.1.1 q.1.2 (fun l j ↦ q.2 j l) τ k) := by
  simp_rw [ofdmPhaseDivSubcarrierRate_apply]
  exact measurable_log_one_add_normSq (Finset.measurable_sum _ fun l _ ↦
    (measurable_subcarrierChannelCoeff (τ l) K k).comp
      (f := fun q : ((Fin L → Bool) × (Fin L → ℝ)) × (Fin K → Fin L → ℝ) ↦
        (q.1.1 l, q.1.2 l + q.2 k l))
      (((measurable_pi_apply l).comp (measurable_fst.comp measurable_fst)).prodMk
        (((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst)).add
          ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp measurable_snd))))) P

private lemma integral_ofdmPhaseDivSubcarrierRate {L K : ℕ} (P : ℝ)
    (b : Fin L → Bool) (t : Fin L → ℝ) (τ : Fin L → ℝ) (k : Fin K) :
    ∫ y : Fin K → Fin L → ℝ, ofdmPhaseDivSubcarrierRate P b t (fun l j ↦ y j l) τ k
        ∂(Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin L ↦ phaseMeasure) =
      rBarSubcarrier b K k P τ := by
  let μL := Measure.pi fun _ : Fin L ↦ phaseMeasure
  let α : Fin L → ℝ := fun l ↦ t l - 2 * Real.pi * (k : ℝ) * (delayInt (τ l) : ℝ) / (K : ℝ)
  let g : (Fin L → ℝ) → ℝ := fun u ↦ Real.log (1 + ‖∑ l : Fin L,
    channelCoeff (b l) (u l + α l) * fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P)
  have hg_meas : Measurable g := measurable_log_one_add_normSq (Finset.measurable_sum _ fun l _ ↦
    (measurable_channelCoeff.comp (f := fun u : Fin L → ℝ ↦ (b l, u l + α l))
      (measurable_const.prodMk ((measurable_pi_apply l).add measurable_const))).mul
      measurable_const) P
  have hlaw := (measurePreserving_eval (fun _ : Fin K ↦ μL) k).hasLaw
  rw [show (fun y : Fin K → Fin L → ℝ ↦
        ofdmPhaseDivSubcarrierRate P b t (fun l j ↦ y j l) τ k) =
      fun y ↦ g (Function.eval k y) from funext fun y ↦ by
        dsimp [g, α]; rw [ofdmPhaseDivSubcarrierRate_apply]
        refine congrArg (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2 * P)) (Finset.sum_congr rfl
          fun l _ ↦ ?_)
        rw [subcarrierChannelCoeff_apply]; congr 2; ring]
  calc ∫ y, g (Function.eval k y) ∂(Measure.pi fun _ : Fin K ↦ μL)
      = ∫ u, g u ∂((Measure.pi fun _ : Fin K ↦ μL).map (Function.eval k)) :=
          (integral_map hlaw.aemeasurable
            (by rw [hlaw.map_eq]; exact hg_meas.aestronglyMeasurable)).symm
    _ = rBarSubcarrier b K k P τ := by
          rw [hlaw.map_eq]; exact integral_subcarrier_phaseShift b K k P τ α

private lemma hoeffding_fixed_bt {L K D : ℕ} {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (b : Fin L → Bool) (t : Fin L → ℝ) {τ : Fin L → ℝ} (hτ : ∀ l, 0 ≤ τ l) :
    (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin L ↦ phaseMeasure).real
        {y : Fin K → Fin L → ℝ | ε ≤ |((K + D : ℝ)⁻¹) * ∑ k : Fin K,
          (ofdmPhaseDivSubcarrierRate P b t (fun l j ↦ y j l) τ k - rBarSubcarrier b K k P τ)|} ≤
      2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / (Real.log (1 + (L : ℝ) ^ 2 * P)) ^ 2) := by
  let μL := Measure.pi fun _ : Fin L ↦ phaseMeasure; let μK := Measure.pi fun _ : Fin K ↦ μL
  let B : ℝ := Real.log (1 + (L : ℝ) ^ 2 * P)
  have hB0 : 0 ≤ B := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simpa using (measureReal_le_one (μ := μK)).trans (by norm_num)
  · by_cases hB_zero : B = 0
    · simp only [B] at hB_zero; rw [hB_zero]; norm_num
      exact (measureReal_le_one (μ := μK)).trans (by norm_num)
    · have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_zero)
      let g : (k : Fin K) → (Fin L → ℝ) → ℝ := fun k u ↦ ((K + D : ℝ)⁻¹) * Real.log (1 +
        ‖∑ l : Fin L, subcarrierChannelCoeff (b l) (t l + u l) (τ l) K k‖ ^ 2 * P)
      have hg_meas : ∀ k, Measurable (g k) := fun k ↦ Measurable.const_mul
        (measurable_log_one_add_normSq (Finset.measurable_sum _ fun l _ ↦
          (measurable_subcarrierChannelCoeff (τ l) K k).comp
            (f := fun u : Fin L → ℝ ↦ (b l, t l + u l))
            (measurable_const.prodMk (measurable_const.add (measurable_pi_apply l)))) P) _
      let Z : Fin K → (Fin K → Fin L → ℝ) → ℝ := fun k y ↦ g k (y k)
      have hZ_mem : ∀ k ∈ (Finset.univ : Finset (Fin K)),
          ∀ᵐ y ∂μK, Z k y ∈ Set.Icc (0 : ℝ) (((K + D : ℝ)⁻¹) * B) := fun k _ ↦
        Filter.Eventually.of_forall fun y ↦ by
          have hnorm : ‖∑ l : Fin L, subcarrierChannelCoeff (b l) (t l + y k l) (τ l) K k‖ ≤ L :=
            (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦
              norm_subcarrierChannelCoeff_le_one (b l) _ (hτ l) K k).trans_eq (by simp))
          have hsq : ‖∑ l : Fin L, subcarrierChannelCoeff (b l) (t l + y k l) (τ l) K k‖ ^ 2 ≤
              (L : ℝ) ^ 2 := by nlinarith [norm_nonneg (∑ l,
            subcarrierChannelCoeff (b l) (t l + y k l) (τ l) K k)]
          exact ⟨mul_nonneg (inv_nonneg.mpr (by positivity))
              (Real.log_nonneg (le_add_of_nonneg_right (by positivity))),
            mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by nlinarith))
              (inv_nonneg.mpr (by positivity))⟩
      have hhoeff := hoeffding_sum_abs_sub_integral_ge_le (s := Finset.univ)
        (iIndepFun_pi (X := g) fun k ↦ (hg_meas k).aemeasurable)
        (fun k _ ↦ (hg_meas k).comp (measurable_pi_apply k) |>.aemeasurable)
        hZ_mem (mul_nonneg (inv_nonneg.mpr (by positivity)) hB0) hε
      have hsum_eq (y : Fin K → Fin L → ℝ) : ∑ k : Fin K, (Z k y - ∫ y', Z k y' ∂μK) =
          ((K + D : ℝ)⁻¹) * ∑ k : Fin K, (ofdmPhaseDivSubcarrierRate P b t
            (fun l j ↦ y j l) τ k - rBarSubcarrier b K k P τ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show ∫ y', Z k y' ∂μK = ((K + D : ℝ)⁻¹) * rBarSubcarrier b K k P τ by
          simp_rw [show ∀ y', Z k y' = ((K + D : ℝ)⁻¹) *
              ofdmPhaseDivSubcarrierRate P b t (fun l j ↦ y' j l) τ k from fun y' ↦ by
            dsimp [Z, g]; rw [ofdmPhaseDivSubcarrierRate_apply]]
          rw [integral_const_mul, integral_ofdmPhaseDivSubcarrierRate]]
        dsimp [Z, g]; rw [ofdmPhaseDivSubcarrierRate_apply]; ring
      rw [show {y : Fin K → Fin L → ℝ | ε ≤ |∑ k : Fin K, (Z k y - ∫ y', Z k y' ∂μK)|} =
          {y : Fin K → Fin L → ℝ | ε ≤ |((K + D : ℝ)⁻¹) * ∑ k : Fin K,
            (ofdmPhaseDivSubcarrierRate P b t (fun l j ↦ y j l) τ k - rBarSubcarrier b K k P τ)|}
        from by ext y; simp only [Set.mem_ofPred_eq]; rw [hsum_eq y]] at hhoeff
      refine hhoeff.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      simp only [Finset.card_univ, Fintype.card_fin, sub_zero]
      have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have hK_le : (K : ℝ) ≤ (K + D : ℝ) := by exact_mod_cast Nat.le_add_right K D
      have hKD_pos : (0 : ℝ) < (K + D : ℝ) := by linarith
      have hden_le : (K : ℝ) * (((K + D : ℝ)⁻¹) * B) ^ 2 ≤ B ^ 2 / (K : ℝ) := by
        have hsq_le : (K : ℝ) ^ 2 ≤ (K + D : ℝ) ^ 2 := by nlinarith
        rw [mul_pow, inv_pow, ← div_eq_inv_mul, mul_div_assoc',
          div_le_div_iff₀ (by positivity) hK_real]; nlinarith [sq_nonneg B, hsq_le]
      have hle : 2 * (K : ℝ) * ε ^ 2 / B ^ 2 ≤
          2 * ε ^ 2 / ((K : ℝ) * (((K + D : ℝ)⁻¹) * B) ^ 2) := by
        rw [show 2 * (K : ℝ) * ε ^ 2 / B ^ 2 = (2 * ε ^ 2) / (B ^ 2 / (K : ℝ)) by
          field_simp [hK_real.ne', hB_pos.ne']]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      calc -2 * ε ^ 2 / ((K : ℝ) * (((K + D : ℝ)⁻¹) * B) ^ 2)
          = -(2 * ε ^ 2 / ((K : ℝ) * (((K + D : ℝ)⁻¹) * B) ^ 2)) := by ring
        _ ≤ -(2 * (K : ℝ) * ε ^ 2 / B ^ 2) := neg_le_neg hle
        _ = -2 * (K : ℝ) * ε ^ 2 / B ^ 2 := by ring

/-- Conditional Hoeffding tail bound for OFDM phase diversity for any nonnegative delay vector
`τ : Fin L → ℝ`. -/
theorem prop_hoeffding_tail_le {L K D : ℕ} {P ε : ℝ} {τ : Fin L → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ} {φ : Fin L → Fin K → Ω → ℝ}
    (hP : 0 ≤ P) (hε : 0 ≤ ε) (hτ : ∀ l, 0 ≤ τ l)
    (hβ_meas : ∀ l, AEMeasurable (β l) Pr) (hθ_meas : ∀ l, AEMeasurable (θ l) Pr)
    (hφ_ind : iIndepFun (fun (p : Fin L × Fin K) ω ↦ φ p.1 p.2 ω) Pr)
    (hφ_law : ∀ l k, HasLaw (φ l k) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω))
      (fun ω (p : Fin L × Fin K) ↦ φ p.1 p.2 ω) Pr) :
    Pr.real {ω | ε ≤ |((K + D : ℝ)⁻¹) * ∑ k : Fin K,
        (ofdmPhaseDivSubcarrierRate P (fun l ↦ β l ω) (fun l ↦ θ l ω)
          (fun l j ↦ φ l j ω) τ k - rBarSubcarrier (fun l ↦ β l ω) K k P τ)|} ≤
      2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / (Real.log (1 + (L : ℝ) ^ 2 * P)) ^ 2) := by
  have : IsProbabilityMeasure Pr := hφ_ind.isProbabilityMeasure
  let μL := Measure.pi fun _ : Fin L ↦ phaseMeasure; let μK := Measure.pi fun _ : Fin K ↦ μL
  let e : (Fin L × Fin K → ℝ) ≃ᵐ (Fin K → Fin L → ℝ) :=
    { toFun := fun f k l ↦ f (l, k), invFun := fun g p ↦ g p.2 p.1
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun k ↦
        measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (l, k)
      measurable_invFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.1).comp (measurable_pi_apply p.2) }
  have he_pi : (Measure.pi fun _ : Fin L × Fin K ↦ phaseMeasure).map e = μK := by
    have hsymm : Measure.pi (fun _ : Fin L × Fin K ↦ phaseMeasure) = μK.map e.symm :=
      Measure.pi_eq fun s hs ↦ by
        rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs),
          show e.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun k ↦ Set.univ.pi fun l ↦ s (l, k)) by
            ext g; simp only [Set.mem_preimage, Set.mem_univ_pi, e]
            exact ⟨fun h k l ↦ h (l, k), fun h p ↦ h p.2 p.1⟩,
          Measure.pi_pi, Finset.prod_congr rfl fun k _ ↦ Measure.pi_pi _ _, Finset.prod_comm]
        exact (Fintype.prod_prod_type' (fun l k ↦ phaseMeasure (s (l, k)))).symm
    rw [hsymm, Measure.map_map e.measurable e.symm.measurable,
      show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  let X : Ω → (Fin L → Bool) × (Fin L → ℝ) := fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω)
  let Y : Ω → (Fin K → Fin L → ℝ) := fun ω k l ↦ φ l k ω
  have hX_meas : AEMeasurable X Pr :=
    (aemeasurable_pi_iff.mpr hβ_meas).prodMk (aemeasurable_pi_iff.mpr hθ_meas)
  have hφ_all : AEMeasurable (fun ω (p : Fin L × Fin K) ↦ φ p.1 p.2 ω) Pr :=
    aemeasurable_pi_iff.mpr fun p ↦ (hφ_law p.1 p.2).aemeasurable
  have hY_law : HasLaw Y μK Pr := ⟨e.measurable.comp_aemeasurable hφ_all, by
    change Pr.map (⇑e ∘ fun ω (p : Fin L × Fin K) ↦ φ p.1 p.2 ω) = μK
    rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hφ_all,
      iIndepFun.map_fun_eq_pi_map (f := fun (p : Fin L × Fin K) ω ↦ φ p.1 p.2 ω)
        (fun p ↦ (hφ_law p.1 p.2).aemeasurable) hφ_ind,
      show (fun p : Fin L × Fin K ↦ Pr.map (φ p.1 p.2)) = fun _ ↦ phaseMeasure from
        funext fun p ↦ (hφ_law p.1 p.2).map_eq, he_pi]⟩
  have hJoint : HasLaw (fun ω ↦ (X ω, Y ω)) ((Pr.map X).prod μK) Pr :=
    (h_ind.comp measurable_id e.measurable).hasLaw_prod ⟨hX_meas, rfl⟩ hY_law
  have hPrX_prob : IsProbabilityMeasure (Pr.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_meas .univ, Set.preimage_univ, measure_univ]⟩
  let S : Set (((Fin L → Bool) × (Fin L → ℝ)) × (Fin K → Fin L → ℝ)) :=
    {q | ε ≤ |((K + D : ℝ)⁻¹) * ∑ k : Fin K,
      (ofdmPhaseDivSubcarrierRate P q.1.1 q.1.2 (fun l j ↦ q.2 j l) τ k -
        rBarSubcarrier q.1.1 K k P τ)|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦
      (measurable_ofdmPhaseDivSubcarrierRate_prod P τ k).sub ((Measurable.of_discrete
        (f := fun b : Fin L → Bool ↦ rBarSubcarrier b K k P τ)).comp
        (measurable_fst.comp measurable_fst))) _))
  change Pr.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) ≤ _
  rw [show Pr.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) = ((Pr.map X).prod μK).real S by
      rw [Measure.real, Measure.real, ← hJoint.map_eq,
        Measure.map_apply_of_aemeasurable hJoint.aemeasurable hS_meas], Measure.real]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Measure.prod_apply hS_meas]
  calc ∫⁻ x, μK (Prod.mk x ⁻¹' S) ∂(Pr.map X)
      ≤ ∫⁻ _ : (Fin L → Bool) × (Fin L → ℝ), ENNReal.ofReal (2 * Real.exp
          (-2 * (K : ℝ) * ε ^ 2 / (Real.log (1 + (L : ℝ) ^ 2 * P)) ^ 2)) ∂(Pr.map X) :=
        lintegral_mono fun x ↦ (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (by positivity)).mpr (hoeffding_fixed_bt hP hε x.1 x.2 hτ)
    _ = _ := by simp

/-- Convergence in probability of the OFDM phase-diversity instantaneous rate to the
conditional subcarrier mean `((K + D)⁻¹) ∑ k rBarSubcarrier β K k P (τ K)` for arbitrary
nonnegative delay sequences `τ K`. -/
theorem prop_hoeffding_tendstoInProbability {L D : ℕ} {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 < ε)
    (τ : (K : ℕ) → Fin L → ℝ) (hτ : ∀ K l, 0 ≤ τ K l)
    (Ω : ℕ → Type*) [∀ K, MeasurableSpace (Ω K)] (Pr : ∀ K, Measure (Ω K))
    (β : ∀ K, Fin L → Ω K → Bool) (θ : ∀ K, Fin L → Ω K → ℝ)
    (φ : ∀ K, Fin L → Fin K → Ω K → ℝ)
    (hβ_meas : ∀ K l, AEMeasurable (β K l) (Pr K))
    (hθ_meas : ∀ K l, AEMeasurable (θ K l) (Pr K))
    (hφ_ind : ∀ K, iIndepFun (fun (p : Fin L × Fin K) ω ↦ φ K p.1 p.2 ω) (Pr K))
    (hφ_law : ∀ K l k, HasLaw (φ K l k) phaseMeasure (Pr K))
    (h_ind : ∀ K, IndepFun (fun ω ↦ (fun l ↦ β K l ω, fun l ↦ θ K l ω))
      (fun ω (p : Fin L × Fin K) ↦ φ K p.1 p.2 ω) (Pr K)) :
    Filter.Tendsto (fun K : ℕ ↦ (Pr K).real {ω | ε ≤ |((K + D : ℝ)⁻¹) * ∑ k : Fin K,
        (ofdmPhaseDivSubcarrierRate P (fun l ↦ β K l ω) (fun l ↦ θ K l ω)
          (fun l j ↦ φ K l j ω) (τ K) k - rBarSubcarrier (fun l ↦ β K l ω) K k P (τ K))|})
      Filter.atTop (𝓝 0) := by
  let B : ℝ := Real.log (1 + (L : ℝ) ^ 2 * P)
  by_cases hB0 : B = 0
  · have hLP0 : (L : ℝ) ^ 2 * P = 0 := by
      have hexp := congrArg Real.exp hB0
      dsimp [B] at hexp; rw [Real.exp_log (by positivity), Real.exp_zero] at hexp; linarith
    refine Filter.Tendsto.congr (fun K ↦ Eq.symm ?_) tendsto_const_nhds
    rw [show {ω | ε ≤ |((K + D : ℝ)⁻¹) * ∑ k : Fin K,
        (ofdmPhaseDivSubcarrierRate P (fun l ↦ β K l ω) (fun l ↦ θ K l ω)
          (fun l j ↦ φ K l j ω) (τ K) k - rBarSubcarrier (fun l ↦ β K l ω) K k P (τ K))|} =
        ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hsum0 : ∑ k : Fin K, (ofdmPhaseDivSubcarrierRate P (fun l ↦ β K l ω)
          (fun l ↦ θ K l ω) (fun l j ↦ φ K l j ω) (τ K) k -
          rBarSubcarrier (fun l ↦ β K l ω) K k P (τ K)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rcases mul_eq_zero.mp hLP0 with hL0 | hP0
          · have hL : L = 0 := by exact_mod_cast sq_eq_zero_iff.mp hL0
            subst hL; simp [ofdmPhaseDivSubcarrierRate_apply, rBarSubcarrier_apply]
          · simp [ofdmPhaseDivSubcarrierRate_apply, rBarSubcarrier_apply, hP0]
      rw [hsum0, mul_zero, abs_zero]; exact hε, measureReal_empty]
  · have hB_pos : 0 < B :=
      lt_of_le_of_ne (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (Ne.symm hB0)
    have hupper : Filter.Tendsto
        (fun K : ℕ ↦ 2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / B ^ 2)) Filter.atTop (𝓝 0) := by
      rw [show (fun K : ℕ ↦ 2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / B ^ 2)) = fun K : ℕ ↦
          2 * Real.exp (-(2 * ε ^ 2 / B ^ 2 * (K : ℝ))) from funext fun K ↦ by ring_nf]
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop
          (by positivity : 0 < 2 * ε ^ 2 / B ^ 2) tendsto_natCast_atTop_atTop)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ measureReal_nonneg) (fun K ↦ prop_hoeffding_tail_le hP hε.le (hτ K)
        (hβ_meas K) (hθ_meas K) (hφ_ind K) (hφ_law K) (h_ind K))

/-- Repaired finite-`K` worst-case OFDM phase-diversity outage rate under `1 ≤ L` and
`1 / 2 ≤ τ_max`. -/
theorem prop_R_out_worstcase_finite {L : ℕ} (hL : 1 ≤ L) (K D : ℕ) (p_B : unitInterval)
    {P τ_max : ℝ} (hP : 0 ≤ P) (hτ : 1 / 2 ≤ τ_max) :
    ofdmWorstCasePhaseDivOutage L K D p_B P τ_max = halfDelayPhaseDivOutage L K D p_B P := by
  rw [ofdmWorstCasePhaseDivOutage_apply, sInf_Icc_eq_half hτ fun τ ↦ by
    rw [ofdmPhaseDivOutageAtDelay_apply, ofdmPhaseDivOutageAtDelay_apply]
    refine outageRate_mono (fun b ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ rBarSubcarrier_half_le b K k hP τ)
        (inv_nonneg.mpr (by positivity)))
      (Filter.Eventually.of_forall fun b ↦ mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun k _ ↦ by
          rw [rBarSubcarrier_apply]
          exact integral_nonneg fun t ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
      Integrable.of_finite, ofdmPhaseDivOutageAtDelay_half hL K D p_B hP]

/-- Repaired large-`K` limit of the worst-case OFDM phase-diversity outage rate under `1 ≤ L`
and `1 / 2 ≤ τ_max`. -/
theorem prop_R_out_worstcase_tendsto {L : ℕ} (hL : 1 ≤ L) (D : ℕ) (p_B : unitInterval)
    {P τ_max : ℝ} (hP : 0 ≤ P) (hτ : 1 / 2 ≤ τ_max) :
    Filter.Tendsto (fun K : ℕ ↦ ofdmWorstCasePhaseDivOutage L K D p_B P τ_max) Filter.atTop
      (𝓝 (halfDelayPhaseDivOutageLimit L p_B P)) := by
  simp_rw [prop_R_out_worstcase_finite hL _ D p_B hP hτ, halfDelayPhaseDivOutage_of_one_le hL,
    halfDelayPhaseDivOutageLimit_of_one_le hL]
  refine tendsto_finset_sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ _ _
    fun i _ ↦ tendsto_const_nhds.mul ?_
  have hsum_meas : Measurable (fun t : Fin i → ℝ ↦ ∑ l : Fin i, Complex.exp (Complex.I * t l)) :=
    Finset.measurable_sum _ fun l _ ↦ Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply l)))
  have hsum_bd : ∀ t : Fin i → ℝ, ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ≤ (i : ℝ) :=
    fun t ↦ (norm_sum_le _ _).trans (by simp [Complex.norm_exp_I_mul_ofReal])
  simp_rw [rBarSubcarrierHalf_apply, rBarAsync_apply]
  exact tendsto_integral_avg_log_one_add_half_cos (Measure.pi fun _ : Fin i ↦ phaseMeasure)
    hsum_meas hsum_bd (Nat.cast_nonneg _) hP D

/-- Joint non-vacuity witness for `prop_hoeffding_tail_le`, `prop_R_worstcase_finite`, and
`prop_R_out_worstcase_finite` on the canonical product space `(modelMeasure 2 (1/2)).prod
(phaseMeasure^(2 × 2))` with `L = 2, K = 2, D = 2, P = 1, τ_max = 1 / 2, ε = 1 / 2`. -/
theorem prop_hoeffding_nonvacuity_productMeasure :
    let pB : unitInterval := ⟨1 / 2, by norm_num⟩
    let Ω := ((Fin 2 → Bool) × (Fin 2 → ℝ)) × (Fin 2 × Fin 2 → ℝ)
    let Pr : Measure Ω := (modelMeasure 2 pB).prod (Measure.pi fun _ : Fin 2 × Fin 2 ↦ phaseMeasure)
    let τ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    (Pr.real {ω : Ω | (1 / 2 : ℝ) ≤ |((2 + 2 : ℝ)⁻¹) * ∑ k : Fin 2,
          (ofdmPhaseDivSubcarrierRate 1 (fun l ↦ ω.1.1 l) (fun l ↦ ω.1.2 l)
            (fun l j ↦ ω.2 (l, j)) τ k - rBarSubcarrier (fun l ↦ ω.1.1 l) 2 k 1 τ)|} ≤
        2 * Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 /
          (Real.log (1 + (2 : ℝ) ^ 2 * 1)) ^ 2)) ∧
      (ofdmWorstCaseNCJTRate 2 2 2 pB 1 (1 / 2) = halfDelayNCJTRate 2 2 2 pB 1) ∧
      (ofdmWorstCasePhaseDivOutage 2 2 2 pB 1 (1 / 2) = halfDelayPhaseDivOutage 2 2 2 pB 1) := by
  intro pB Ω Pr τ
  let β : Fin 2 → Ω → Bool := fun l ω ↦ ω.1.1 l
  let θ : Fin 2 → Ω → ℝ := fun l ω ↦ ω.1.2 l
  let φ : Fin 2 → Fin 2 → Ω → ℝ := fun l k ω ↦ ω.2 (l, k)
  have hβ_meas (l : Fin 2) : AEMeasurable (β l) Pr :=
    ((measurable_pi_apply l).comp (measurable_fst.comp measurable_fst)).aemeasurable
  have hθ_meas (l : Fin 2) : AEMeasurable (θ l) Pr :=
    ((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst)).aemeasurable
  have hφ_law (l k : Fin 2) : HasLaw (φ l k) phaseMeasure Pr :=
    ((measurePreserving_eval (fun _ : Fin 2 × Fin 2 ↦ phaseMeasure) (l, k)).comp
      measurePreserving_snd).hasLaw
  have hφ_ind : iIndepFun (fun (p : Fin 2 × Fin 2) ω ↦ φ p.1 p.2 ω) Pr :=
    (iIndepFun_iff_hasLaw_pi_pi (fun (p : Fin 2 × Fin 2) ↦ hφ_law p.1 p.2)).mpr
      measurePreserving_snd.hasLaw
  have h_ind : IndepFun (fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω))
      (fun ω (p : Fin 2 × Fin 2) ↦ φ p.1 p.2 ω) Pr :=
    (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw).mpr (MeasurePreserving.id _).hasLaw
  exact ⟨prop_hoeffding_tail_le (D := 2) zero_le_one (by norm_num) (fun _ ↦ by norm_num)
      hβ_meas hθ_meas hφ_ind hφ_law h_ind,
    prop_R_worstcase_finite 2 2 2 pB zero_le_one (le_refl (1 / 2)),
    prop_R_out_worstcase_finite (L := 2) (by omega) 2 2 pB zero_le_one (le_refl (1 / 2))⟩

end Papers.arxiv_2308_02324
