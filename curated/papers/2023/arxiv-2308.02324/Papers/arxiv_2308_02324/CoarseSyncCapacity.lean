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

/-!
# Worst-Case OFDM Ergodic and Outage Capacity

Formalization of Section IV.A (`prop:C_worstcase`, `prop:C_out_worstcase`, and the `6 dB` margin
remark) of Miretti, Caire, and Stańczak (`arXiv:2308.02324v1`), under standard Lean axioms.

* `counterexample_prop_C_worstcase_of_lt_half`, `counterexample_prop_C_worstcase`,
  `counterexample_prop_C_out_worstcase_of_lt_half`, `counterexample_prop_C_out_worstcase`: Case-1
  counterexamples showing why `τ_max > 0` alone is insufficient when `0 < τ_max < 1 / 2`.
* `halfDelayCapacityRate_le_ergodicCapacity`, `prop_C_worstcase_finite`,
  `prop_C_worstcase_tendsto`, `prop_C_out_worstcase_finite`, `prop_C_out_worstcase_tendsto`,
  `snr_margin_six_dB`: repaired worst-case capacity theorems under `1 / 2 ≤ τ_max`.
-/

public section

namespace Papers.arxiv_2308_02324

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Private half-sample and counterexample helpers -/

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

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (fun K ↦ f K i) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun K ↦ ∑ i ∈ s, f K i) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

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

private lemma subcarrier_half_delay_log_le {L : ℕ} (b : Fin L → Bool) (K : ℕ) (k : Fin K)
    {P : ℝ} (hP : 0 ≤ P) (τ : Fin L → ℝ) :
    Real.log (1 + ∑ l : Fin L, (if b l then (1 : ℝ) else 0) *
        ‖fracDelayDFT (delayFrac (1 / 2 : ℝ)) K k‖ ^ 2 * P) ≤
      Real.log (1 + ∑ l : Fin L, (if b l then (1 : ℝ) else 0) *
        ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 * P) := by
  refine Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)) hP))
    (add_le_add_right (Finset.sum_le_sum fun l _ ↦ ?_) 1)
  have hnorm : ‖fracDelayDFT (delayFrac (1 / 2 : ℝ)) K k‖ ^ 2 ≤
      ‖fracDelayDFT (delayFrac (τ l)) K k‖ ^ 2 := by
    rw [delayFrac_of_nonneg_lt_one (by norm_num)]
    exact normSq_fracDelayDFT_half_le (delayFrac (τ l)) K k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm
    (by split_ifs <;> norm_num)) hP

/-! ### Half-sample evaluations and Case-1 counterexamples (`0 < τ_max < 1 / 2`) -/

/-- Evaluation of `ofdmCapacityRateAtDelay` at half-sample delays `τ = fun _ ↦ 1 / 2`. -/
theorem ofdmCapacityRateAtDelay_half (L K D : ℕ) (p_B : unitInterval) (P : ℝ) :
    ofdmCapacityRateAtDelay L K D p_B P (fun _ ↦ 1 / 2) = halfDelayCapacityRate L K D p_B P := by
  rw [ofdmCapacityRateAtDelay_apply, halfDelayCapacityRate_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  simp_rw [delayFrac_of_nonneg_lt_one (by norm_num : (1 / 2 : ℝ) < 1), normSq_fracDelayDFT_half,
    mul_assoc, ← Finset.sum_mul, ← activeCount_cast_real]; congr 2; ring

/-- Evaluation of `ofdmOutageCapAtDelay` at half-sample delays `τ = fun _ ↦ 1 / 2`. -/
theorem halfDelayOutageCap_eq_outageRate {L : ℕ} (hL : 1 ≤ L) (K D : ℕ)
    (p_B : unitInterval) {P : ℝ} (hP : 0 ≤ P) :
    ofdmOutageCapAtDelay L K D p_B P (fun _ ↦ 1 / 2) = halfDelayOutageCap L K D p_B P := by
  let g : ℕ → ℝ := fun i ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K,
    Real.log (1 + (i : ℝ) * (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))))
  have hg_mono : Monotone g := fun m n hmn ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ Real.log_le_log (by
      have := one_add_cos_nonneg (2 * Real.pi * (k : ℝ) / (K : ℝ)); positivity) (by
      have := one_add_cos_nonneg (2 * Real.pi * (k : ℝ) / (K : ℝ))
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      nlinarith [mul_nonneg (div_nonneg hP zero_le_two) this])) (inv_nonneg.mpr (by positivity))
  rw [ofdmOutageCapAtDelay_apply, halfDelayOutageCap_of_one_le hL,
    show (fun b : Fin L → Bool ↦ ((K + D : ℝ)⁻¹) * ∑ k : Fin K, Real.log (1 + ∑ l : Fin L,
      (if b l then (1 : ℝ) else 0) * ‖fracDelayDFT (delayFrac (1 / 2 : ℝ)) K k‖ ^ 2 * P)) =
      fun b ↦ g (activeCount b) from funext fun b ↦ by
        dsimp [g]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [delayFrac_of_nonneg_lt_one (by norm_num : (1 / 2 : ℝ) < 1),
          normSq_fracDelayDFT_half, mul_assoc, ← Finset.sum_mul, ← activeCount_cast_real]
        congr 2; ring,
    outageRate_comp_activeCount hL hg_mono (by simp [g]) activeCount_le]
  congr 1; funext i; exact mul_comm _ _

private lemma quarter_cap_eval (τ : Fin 1 → ℝ) (h1 : τ 0 < 1) :
    let pB : unitInterval := ⟨1 / 2, by norm_num⟩
    let S := (1 / 8 : ℝ) * (Real.log 2 + Real.log (1 + (1 - 2 * τ 0) ^ 2))
    ofdmCapacityRateAtDelay 1 2 2 pB 1 τ = S ∧ ofdmOutageCapAtDelay 1 2 2 pB 1 τ = S := by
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
  exact ⟨hc, ho⟩

private lemma quarter_halfDelay_cap_eval :
    let pB : unitInterval := ⟨1 / 2, by norm_num⟩
    let H := (1 / 8 : ℝ) * Real.log 2
    halfDelayCapacityRate 1 2 2 pB 1 = H ∧ halfDelayOutageCap 1 2 2 pB 1 = H := by
  intro pB H; have hq := quarter_cap_eval (fun _ ↦ 1 / 2) (by norm_num)
  rw [show (1 / 8 : ℝ) * (Real.log 2 + Real.log (1 + (1 - 2 * (1 / 2 : ℝ)) ^ 2)) = H by
    norm_num [H]] at hq
  rw [← ofdmCapacityRateAtDelay_half, ← halfDelayOutageCap_eq_outageRate le_rfl 2 2 pB zero_le_one]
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

/-- Counterexample for worst-case ergodic capacity when `0 < τ_max < 1 / 2`. -/
theorem counterexample_prop_C_worstcase_of_lt_half {τ_max : ℝ} (h0 : 0 < τ_max)
    (h1 : τ_max < 1 / 2) : halfDelayCapacityRate 1 2 2 ⟨1 / 2, by norm_num⟩ 1 <
      ofdmWorstCaseErgodicCap 1 2 2 ⟨1 / 2, by norm_num⟩ 1 τ_max := by
  rw [quarter_halfDelay_cap_eval.1, ofdmWorstCaseErgodicCap_apply]
  exact counterexample_sInf_strict_gt h0 h1 fun τ hτ ↦
    (quarter_cap_eval τ (lt_of_le_of_lt (hτ 0).2 (by linarith))).1

/-- Concrete counterexample for worst-case ergodic capacity at `τ_max = 1 / 4`. -/
theorem counterexample_prop_C_worstcase : halfDelayCapacityRate 1 2 2 ⟨1 / 2, by norm_num⟩ 1 <
    ofdmWorstCaseErgodicCap 1 2 2 ⟨1 / 2, by norm_num⟩ 1 (1 / 4) :=
  counterexample_prop_C_worstcase_of_lt_half (by norm_num) (by norm_num)

/-- Counterexample for worst-case outage capacity when `0 < τ_max < 1 / 2`. -/
theorem counterexample_prop_C_out_worstcase_of_lt_half {τ_max : ℝ} (h0 : 0 < τ_max)
    (h1 : τ_max < 1 / 2) : halfDelayOutageCap 1 2 2 ⟨1 / 2, by norm_num⟩ 1 <
      ofdmWorstCaseOutageCap 1 2 2 ⟨1 / 2, by norm_num⟩ 1 τ_max := by
  rw [quarter_halfDelay_cap_eval.2, ofdmWorstCaseOutageCap_apply]
  exact counterexample_sInf_strict_gt h0 h1 fun τ hτ ↦
    (quarter_cap_eval τ (lt_of_le_of_lt (hτ 0).2 (by linarith))).2

/-- Concrete counterexample for worst-case outage capacity at `τ_max = 1 / 4`. -/
theorem counterexample_prop_C_out_worstcase : halfDelayOutageCap 1 2 2 ⟨1 / 2, by norm_num⟩ 1 <
    ofdmWorstCaseOutageCap 1 2 2 ⟨1 / 2, by norm_num⟩ 1 (1 / 4) :=
  counterexample_prop_C_out_worstcase_of_lt_half (by norm_num) (by norm_num)

/-! ### Repaired worst-case ergodic and outage capacity propositions (`1 / 2 ≤ τ_max`) -/

/-- Half-sample OFDM ergodic capacity never exceeds the synchronous ergodic capacity. -/
theorem halfDelayCapacityRate_le_ergodicCapacity (L K D : ℕ) (p_B : unitInterval) {P : ℝ}
    (hP : 0 ≤ P) : halfDelayCapacityRate L K D p_B P ≤ ergodicCapacity L p_B P := by
  let μb := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  rw [halfDelayCapacityRate_apply, ergodicCapacity_apply]
  have hsum : ∑ k : Fin K, ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) * (P / 2) *
        (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ∂μb ≤
      (K : ℝ) * ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) * P) ∂μb :=
    (Finset.sum_le_sum fun k _ ↦ integral_mono Integrable.of_finite Integrable.of_finite
      fun b ↦ by
        have hcos : 1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) ≤ 2 := by
          linarith [Real.cos_le_one (2 * Real.pi * (k : ℝ) / (K : ℝ))]
        have hcos0 := one_add_cos_nonneg (2 * Real.pi * (k : ℝ) / (K : ℝ))
        exact Real.log_le_log (by positivity) (by calc
          1 + (activeCount b : ℝ) * (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))
            ≤ 1 + (activeCount b : ℝ) * (P / 2) * 2 := by gcongr
          _ = 1 + (activeCount b : ℝ) * P := by ring)).trans_eq (by simp)
  have hC_nn : 0 ≤ ∫ b : Fin L → Bool, Real.log (1 + (activeCount b : ℝ) * P) ∂μb := by
    simpa [ergodicCapacity_apply] using ergodicCapacity_nonneg (L := L) (p_B := p_B) hP
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity))).trans
    (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (inv_add_mul_le_one K D)
      hC_nn).trans_eq (one_mul _))

/-- Repaired finite-`K` worst-case OFDM ergodic capacity under `1 / 2 ≤ τ_max`. -/
theorem prop_C_worstcase_finite (L K D : ℕ) (p_B : unitInterval) {P τ_max : ℝ}
    (hP : 0 ≤ P) (hτ : 1 / 2 ≤ τ_max) :
    ofdmWorstCaseErgodicCap L K D p_B P τ_max = halfDelayCapacityRate L K D p_B P := by
  rw [ofdmWorstCaseErgodicCap_apply, sInf_Icc_eq_half hτ fun τ ↦ by
    rw [ofdmCapacityRateAtDelay_apply, ofdmCapacityRateAtDelay_apply]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ integral_mono
      Integrable.of_finite Integrable.of_finite fun b ↦ subcarrier_half_delay_log_le b K k hP τ)
      (inv_nonneg.mpr (by positivity)), ofdmCapacityRateAtDelay_half]

/-- Repaired large-`K` limit of the worst-case OFDM ergodic capacity under `1 / 2 ≤ τ_max`. -/
theorem prop_C_worstcase_tendsto (L D : ℕ) (p_B : unitInterval) {P τ_max : ℝ}
    (hP : 0 ≤ P) (hτ : 1 / 2 ≤ τ_max) :
    Filter.Tendsto (fun K : ℕ ↦ ofdmWorstCaseErgodicCap L K D p_B P τ_max) Filter.atTop
      (𝓝 (halfDelayCapacityLimit L p_B P)) := by
  let μb := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  rw [show (fun K : ℕ ↦ ofdmWorstCaseErgodicCap L K D p_B P τ_max) = fun K : ℕ ↦
      ∫ b : Fin L → Bool, ((K + D : ℝ)⁻¹) * ∑ k : Fin K, Real.log (1 + (activeCount b : ℝ) *
        (P / 2) * (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)))) ∂μb from funext fun K ↦ by
      rw [prop_C_worstcase_finite L K D p_B hP hτ, halfDelayCapacityRate_apply,
        ← integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite), ← integral_const_mul],
    halfDelayCapacityLimit_apply]
  change Filter.Tendsto (fun K : ℕ ↦ ∫ b : Fin L → Bool, _ ∂μb) Filter.atTop
    (𝓝 (∫ b : Fin L → Bool, _ ∂μb))
  simp_rw [integral_fintype Integrable.of_finite]
  exact tendsto_finset_sum_real Finset.univ _ _ fun b _ ↦ Filter.Tendsto.smul tendsto_const_nhds
    (tendsto_avg_log_one_add_half_cos (Nat.cast_nonneg _) hP D)

/-- Repaired finite-`K` worst-case OFDM outage capacity under `1 ≤ L` and `1 / 2 ≤ τ_max`. -/
theorem prop_C_out_worstcase_finite {L : ℕ} (hL : 1 ≤ L) (K D : ℕ) (p_B : unitInterval)
    {P τ_max : ℝ} (hP : 0 ≤ P) (hτ : 1 / 2 ≤ τ_max) :
    ofdmWorstCaseOutageCap L K D p_B P τ_max = halfDelayOutageCap L K D p_B P := by
  rw [ofdmWorstCaseOutageCap_apply, sInf_Icc_eq_half hτ fun τ ↦ by
    rw [ofdmOutageCapAtDelay_apply, ofdmOutageCapAtDelay_apply]
    refine outageRate_mono (fun b ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ subcarrier_half_delay_log_le b K k hP τ)
        (inv_nonneg.mpr (by positivity)))
      (Filter.Eventually.of_forall fun b ↦ mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun k _ ↦ Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg
          fun l _ ↦ mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)) hP))))
      Integrable.of_finite, halfDelayOutageCap_eq_outageRate hL K D p_B hP]

/-- Repaired large-`K` limit of the worst-case OFDM outage capacity under `1 ≤ L` and
`1 / 2 ≤ τ_max`. -/
theorem prop_C_out_worstcase_tendsto {L : ℕ} (hL : 1 ≤ L) (D : ℕ) (p_B : unitInterval)
    {P τ_max : ℝ} (hP : 0 ≤ P) (hτ : 1 / 2 ≤ τ_max) :
    Filter.Tendsto (fun K : ℕ ↦ ofdmWorstCaseOutageCap L K D p_B P τ_max) Filter.atTop
      (𝓝 (halfDelayOutageCapLimit L p_B P)) := by
  simp_rw [prop_C_out_worstcase_finite hL _ D p_B hP hτ, halfDelayOutageCap_of_one_le hL,
    halfDelayOutageCapLimit_of_one_le hL]
  exact tendsto_finset_sup' (Finset.Icc 1 L) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ _ _
    fun i _ ↦ tendsto_const_nhds.mul (tendsto_avg_log_one_add_half_cos (Nat.cast_nonneg _) hP D)

/-- Remark on the 6 dB effective-SNR lower bound
`a * (P / 4) ≤ a * (P / 4) + (√(1 + a P) - 1) / 2` for `a ≥ 0` and `P ≥ 0`. -/
theorem snr_margin_six_dB (a P : ℝ) (ha : 0 ≤ a) (hP : 0 ≤ P) :
    a * (P / 4) ≤ a * (P / 4) + (Real.sqrt (1 + a * P) - 1) / 2 := by
  have h1 : 1 ≤ Real.sqrt (1 + a * P) := Real.one_le_sqrt.mpr (by linarith [mul_nonneg ha hP])
  linarith

/-- Non-vacuity witness for `prop_C_worstcase_finite` and `prop_C_out_worstcase_finite` at
`L = 1, K = 2, D = 2, p_B = 1 / 2, P = 1, τ_max = 1 / 2` (with `⌈1 / 2⌉₊ + 1 ≤ 2`). -/
theorem prop_C_worstcase_nonvacuity :
    let pB : unitInterval := ⟨1 / 2, by norm_num⟩
    Nat.ceil (1 / 2 : ℝ) + 1 ≤ 2 ∧
      0 < ofdmWorstCaseErgodicCap 1 2 2 pB 1 (1 / 2) ∧
      ofdmWorstCaseErgodicCap 1 2 2 pB 1 (1 / 2) = halfDelayCapacityRate 1 2 2 pB 1 ∧
      ofdmWorstCaseOutageCap 1 2 2 pB 1 (1 / 2) = halfDelayOutageCap 1 2 2 pB 1 := by
  intro pB
  have hc := prop_C_worstcase_finite 1 2 2 pB zero_le_one (le_refl (1 / 2))
  have ho := prop_C_out_worstcase_finite (L := 1) le_rfl 2 2 pB zero_le_one (le_refl (1 / 2))
  have hpos : 0 < ofdmWorstCaseErgodicCap 1 2 2 pB 1 (1 / 2) := by
    rw [hc, quarter_halfDelay_cap_eval.1]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨cp_length_two_sufficient_of_le_one (by norm_num), hpos, hc, ho⟩

end Papers.arxiv_2308_02324
