module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.CompactBallStopping

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Trajectorial Propagation of Chaos for the Diffusion Map Feedback Particle Filter

This module formalizes Section 4.2 and Theorem 2 (trajectorial propagation of chaos up to the
compact-ball exit stopping time `ζ_R^N`) for the exact finite-`N` diffusion map feedback particle
filter system on `EuclideanSpace ℝ (Fin d)`:

1. `theorem_propagation_of_chaos_of_stoppingTime`: the `O(N⁻¹)` trajectorial mean-square
   convergence bound up to any ball-bounded `ℱ`-stopping time `τ ≤ T`.
2. `theorem_propagation_of_chaos`: Theorem 2 specialized to the compact-ball exit stopping time
   `ζ_R^N = compactBallStopTime T R X Xbar`.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### Private Helpers for the Propagation-of-Chaos Proof -/

private lemma exists_le_of_stoppedProcess {Ω E : Type*} (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    ∃ u : ℝ≥0, u ≤ s ∧ (u : WithTop ℝ≥0) ≤ τ ω ∧
      ∀ f : ℝ≥0 → Ω → E, stoppedProcess f τ s ω = f u ω := by
  cases hτ : τ ω with
  | top => exact ⟨s, le_rfl, le_top, fun f ↦ stoppedProcess_eq_of_le (by rw [hτ]; exact le_top)⟩
  | coe v =>
    rcases le_total s v with hsv | hvs
    · exact ⟨s, le_rfl, WithTop.coe_le_coe.mpr hsv,
        fun f ↦ stoppedProcess_eq_of_le (by rw [hτ]; exact WithTop.coe_le_coe.mpr hsv)⟩
    · refine ⟨v, hvs, le_rfl, fun f ↦ ?_⟩
      rw [stoppedProcess_eq_of_ge (by rw [hτ]; exact WithTop.coe_le_coe.mpr hvs), hτ]; rfl

private lemma avg_le_const [NeZero N] {f : Fin N → ℝ} {C : ℝ} (hC : ∀ i, f i ≤ C) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, f i ≤ C := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, f i
      ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hC i) (inv_nonneg.mpr hN.le)
    _ = C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN.ne']

private lemma abs_empMeanUnif_le [NeZero N] {M_h : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_bdd : ∀ x, |h x| ≤ M_h) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    |empMeanUnif X h| ≤ M_h := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [empMeanUnif_apply, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN.le)).trans
    (avg_le_const fun m ↦ hh_bdd (X m))

private lemma continuous_finsetSum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_of_lip_real_poc {L_h : ℝ} (hLh : 0 ≤ L_h)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖) :
    Continuous h := by
  rw [Metric.continuous_iff]
  intro x δ hδ
  refine ⟨δ / (L_h + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hy
  have h1 := hh_lip y x
  have h2 : (L_h + 1) * ‖y - x‖ < δ :=
    (mul_lt_mul_of_pos_left hy (by positivity)).trans_eq (mul_div_cancel₀ δ (by positivity))
  nlinarith [norm_nonneg (y - x)]

private lemma continuous_stoppedProcess {Ω E : Type*} [TopologicalSpace E]
    {f : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hf : Continuous (fun s ↦ f s ω)) :
    Continuous (fun s ↦ stoppedProcess f τ s ω) := by
  cases hτ : τ ω with
  | top =>
    have heq : (fun s ↦ stoppedProcess f τ s ω) = fun s ↦ f s ω := by
      ext s; exact stoppedProcess_eq_of_le (by rw [hτ]; exact le_top)
    rw [heq]; exact hf
  | coe u =>
    have heq : (fun s ↦ stoppedProcess f τ s ω) = fun s ↦ f (min s u) ω := by
      ext s
      rcases le_total s u with hsu | hus
      · rw [min_eq_left hsu,
          stoppedProcess_eq_of_le (by rw [hτ]; exact WithTop.coe_le_coe.mpr hsu)]
      · rw [min_eq_right hus,
          stoppedProcess_eq_of_ge (by rw [hτ]; exact WithTop.coe_le_coe.mpr hus), hτ]
        rfl
    rw [heq]
    exact hf.comp (continuous_id.min continuous_const)

private lemma sSup_Icc_eq_ciSup_rat {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    sSup (g '' Set.Icc (0 : ℝ≥0) t) = ⨆ q : ℚ, g (min (q : ℝ).toNNReal t) := by
  have hne : (g '' Set.Icc (0 : ℝ≥0) t).Nonempty := ⟨g 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hbdd : BddAbove (g '' Set.Icc (0 : ℝ≥0) t) := (isCompact_Icc.image hg).bddAbove
  have hbdd_q : BddAbove (Set.range fun q : ℚ ↦ g (min (q : ℝ).toNNReal t)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hM ⟨min (q : ℝ).toNNReal t, ⟨zero_le, min_le_right _ _⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.eq_or_lt with hst | hst
    · have hmin : min ((⌈(t : ℝ)⌉₊ : ℚ) : ℝ).toNNReal t = t := by
        refine min_eq_right ?_
        rw [Real.le_toNNReal_iff_coe_le (by positivity)]
        exact_mod_cast Nat.le_ceil (t : ℝ)
      calc g s = g (min ((⌈(t : ℝ)⌉₊ : ℚ) : ℝ).toNNReal t) := by rw [hst, hmin]
        _ ≤ ⨆ q : ℚ, g (min (q : ℝ).toNNReal t) := le_ciSup hbdd_q (⌈(t : ℝ)⌉₊ : ℚ)
    · have htend : Tendsto (fun n : ℕ ↦ g s - 1 / ((n : ℝ) + 1)) atTop (𝓝 (g s)) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := g s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_of_tendsto htend (.of_forall fun n ↦ ?_)
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.mp hg s (1 / ((n : ℝ) + 1)) hδ
      obtain ⟨r, hsr, hrm⟩ := exists_rat_btwn
        (lt_min (NNReal.coe_lt_coe.mpr hst) (lt_add_of_pos_right (s : ℝ) hη_pos))
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := s.coe_nonneg.trans hsr.le
      have hqr : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr_nn
      have hqt : (r : ℝ).toNNReal ≤ t :=
        Real.toNNReal_le_iff_le_coe.mpr (lt_of_lt_of_le hrm (min_le_left _ _)).le
      have hdist : dist (r : ℝ).toNNReal s < η := by
        rw [NNReal.dist_eq, hqr, abs_of_nonneg (sub_nonneg.mpr hsr.le)]
        linarith [lt_of_lt_of_le hrm (min_le_right _ _)]
      have hclose := hη (r : ℝ).toNNReal hdist
      rw [Real.dist_eq, abs_lt] at hclose
      have hle_q : g s - 1 / ((n : ℝ) + 1) ≤ g (min (r : ℝ).toNNReal t) := by
        rw [min_eq_left hqt]; linarith
      exact hle_q.trans (le_ciSup hbdd_q r)
  · exact ciSup_le fun q ↦
      le_csSup hbdd ⟨min (q : ℝ).toNNReal t, ⟨zero_le, min_le_right _ _⟩, rfl⟩

private lemma measurableSet_le_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by
  have heq : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} =
      ⋂ q : ℚ, ({p : ℝ≥0 × Ω | (q : ℝ).toNNReal < p.1}ᶜ ∪
        {p : ℝ≥0 × Ω | τ p.2 ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0)}ᶜ) := by
    ext ⟨r, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro hle q
      by_cases hqr : (q : ℝ).toNNReal < r
      · exact Or.inr (not_le_of_gt ((WithTop.coe_lt_coe.mpr hqr).trans_le hle))
      · exact Or.inl hqr
    · intro hall
      by_contra hlt
      push Not at hlt
      cases hτw : τ ω with
      | top => rw [hτw] at hlt; exact not_top_lt hlt
      | coe u =>
        rw [hτw, WithTop.coe_lt_coe] at hlt
        obtain ⟨q, huq, hqr⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := u.coe_nonneg.trans huq.le
        have hqr' : (q : ℝ).toNNReal < r := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq_nn]; exact hqr
        have huq' : u ≤ (q : ℝ).toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_nn]; exact huq.le
        rcases hall q with h1 | h2
        · exact h1 hqr'
        · exact h2 (by rw [hτw]; exact WithTop.coe_le_coe.mpr huq')
  rw [heq]
  refine MeasurableSet.iInter fun q ↦ ?_
  have h1 : MeasurableSet {p : ℝ≥0 × Ω | (q : ℝ).toNNReal < p.1} :=
    measurable_fst isOpen_Ioi.measurableSet
  have h2 : MeasurableSet {p : ℝ≥0 × Ω | τ p.2 ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0)} :=
    measurable_snd (ℱ.le _ _ (hτ.measurableSet_le (q : ℝ).toNNReal))
  exact h1.compl.union h2.compl

private lemma measurableSet_toNNReal_le_withTop (x : WithTop ℝ≥0) :
    MeasurableSet {r : ℝ | (r.toNNReal : WithTop ℝ≥0) ≤ x} := by
  cases x with
  | top =>
    have : {r : ℝ | (r.toNNReal : WithTop ℝ≥0) ≤ ⊤} = Set.univ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_top
    rw [this]; exact MeasurableSet.univ
  | coe u =>
    have heq : {r : ℝ | (r.toNNReal : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} = Set.Iic (u : ℝ) := by
      ext r; simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_Iic,
        Real.toNNReal_le_iff_le_coe]
    rw [heq]; exact measurableSet_Iic

private lemma integral_timeMeasure_eq_intervalIntegral_poc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ≥0 → E) (t : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure t) = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

private lemma intervalIntegrable_toNNReal_of_integrable_poc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} {t : ℝ≥0} (hf : Integrable f (timeMeasure t)) :
    IntervalIntegrable (fun r : ℝ ↦ f r.toNNReal) volume 0 (t : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg, IntegrableOn,
    ← map_coe_timeMeasure t, NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  simpa only [Function.comp_def, Real.toNNReal_coe] using hf

private lemma integral_prod_timeMeasure_le_of_slice {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {t : ℝ≥0} {F : ℝ≥0 × Ω → ℝ} {g : ℝ → ℝ}
    (hF : Integrable F ((timeMeasure t).prod P))
    (hg : IntervalIntegrable g volume 0 (t : ℝ))
    (hslice : ∀ r ∈ Set.Ioc (0 : ℝ) (t : ℝ), ∫ ω, F (r.toNNReal, ω) ∂P ≤ g r) :
    ∫ p, F p ∂((timeMeasure t).prod P) ≤ ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  rw [integral_prod F hF, integral_timeMeasure_eq_intervalIntegral_poc,
    intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
  exact setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
      (intervalIntegrable_toNNReal_of_integrable_poc hF.integral_prod_left))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp hg)
    measurableSet_Ioc hslice

private lemma intervalIntegral_const_add_mul_le {A B : ℝ} {t T : ℝ≥0} {u : ℝ → ℝ}
    (hA : 0 ≤ A) (htT : t ≤ T) (hu : IntervalIntegrable u volume 0 (t : ℝ)) :
    ∫ r in (0 : ℝ)..(t : ℝ), (A + B * u r) ≤
      A * (T : ℝ) + B * ∫ r in (0 : ℝ)..(t : ℝ), u r := by
  rw [intervalIntegral.integral_add intervalIntegrable_const (hu.const_mul B),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
  have h1 : (t : ℝ) * A ≤ (T : ℝ) * A :=
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr htT) hA
  linarith

private lemma sq_intervalIntegral_le_poc {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t)
    (hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 t) :
    (∫ s in (0 : ℝ)..t, f s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · set c : ℝ := (∫ s in (0 : ℝ)..t, f s) / t
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s - c) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    rw [show (fun s ↦ (f s - c) ^ 2) = fun s ↦ f s ^ 2 - (2 * c) * f s + c ^ 2 by ext; ring,
      intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnn
    have hct : c * t = ∫ s in (0 : ℝ)..t, f s := div_mul_cancel₀ _ ht_pos.ne'
    nlinarith [mul_le_mul_of_nonneg_left hnn ht_pos.le,
      show t * (c ^ 2 * t) = (c * t) ^ 2 by ring]

private lemma drift_diff_norm_le {ε R L_M L_h M_h : ℝ}
    (hε : 0 < ε) (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM_lip : ∀ x y, ‖M x - M y‖ ≤ L_M * ‖x - y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖)
    (hh_bdd : ∀ x, |h x| ≤ M_h)
    {X Xbar : Fin N → EuclideanSpace ℝ (Fin d)} (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    {s_vec Kbar : EuclideanSpace ℝ (Fin d)} {hbar : ℝ} (hhbar : |hbar| ≤ M_h) (i : Fin N) :
    ‖(M (Xbar i) + (h s_vec - (1 / 2 : ℝ) * (h (Xbar i) + hbar)) • Kbar) -
      (M (X i) + (h s_vec - (1 / 2 : ℝ) * (h (X i) + empMeanUnif X h)) •
        empGainInf ε X h i)‖ ≤
      (L_M + (1 / 2 : ℝ) * L_h * ((R / ε) * cGammaBall ε R M_h)) * ‖Xbar i - X i‖ +
      (2 * M_h) * ‖Kbar - empGainInf ε X h i‖ +
      ((1 / 2 : ℝ) * ((R / ε) * cGammaBall ε R M_h)) * |hbar - empMeanUnif X h| := by
  set K := empGainInf ε X h i
  set Kb := (R / ε) * cGammaBall ε R M_h
  have hK_le : ‖K‖ ≤ Kb := norm_empGainInf_le_of_bound_on_ball hε hX hMh hh_bdd i
  have hKb_nn : 0 ≤ Kb := (norm_nonneg K).trans hK_le
  have hsplit :
      (M (Xbar i) + (h s_vec - (1 / 2 : ℝ) * (h (Xbar i) + hbar)) • Kbar) -
        (M (X i) + (h s_vec - (1 / 2 : ℝ) * (h (X i) + empMeanUnif X h)) • K) =
      (M (Xbar i) - M (X i)) +
        (h s_vec - (1 / 2 : ℝ) * (h (Xbar i) + hbar)) • (Kbar - K) +
        (-(1 / 2 : ℝ) * (h (Xbar i) - h (X i))) • K +
        (-(1 / 2 : ℝ) * (hbar - empMeanUnif X h)) • K := by module
  rw [hsplit]
  have h1 : ‖M (Xbar i) - M (X i)‖ ≤ L_M * ‖Xbar i - X i‖ := hM_lip (Xbar i) (X i)
  have h2 : ‖(h s_vec - (1 / 2 : ℝ) * (h (Xbar i) + hbar)) • (Kbar - K)‖ ≤
      (2 * M_h) * ‖Kbar - K‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hb : |(1 / 2 : ℝ) * (h (Xbar i) + hbar)| ≤ M_h := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le (h (Xbar i)) hbar, hh_bdd (Xbar i), hhbar]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hh_bdd s_vec])) (norm_nonneg _)
  have h3 : ‖(-(1 / 2 : ℝ) * (h (Xbar i) - h (X i))) • K‖ ≤
      ((1 / 2 : ℝ) * L_h * Kb) * ‖Xbar i - X i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |h (Xbar i) - h (X i)| * ‖K‖
        ≤ (1 / 2 : ℝ) * (L_h * ‖Xbar i - X i‖) * Kb :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hh_lip (Xbar i) (X i)) (by positivity))
            hK_le (norm_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ) * L_h * Kb) * ‖Xbar i - X i‖ := by ring
  have h4 : ‖(-(1 / 2 : ℝ) * (hbar - empMeanUnif X h)) • K‖ ≤
      ((1 / 2 : ℝ) * Kb) * |hbar - empMeanUnif X h| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |hbar - empMeanUnif X h| * ‖K‖
        ≤ (1 / 2 : ℝ) * |hbar - empMeanUnif X h| * Kb :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = ((1 / 2 : ℝ) * Kb) * |hbar - empMeanUnif X h| := by ring
  linarith [norm_add_le
      ((M (Xbar i) - M (X i)) + (h s_vec - (1 / 2 : ℝ) * (h (Xbar i) + hbar)) • (Kbar - K) +
        (-(1 / 2 : ℝ) * (h (Xbar i) - h (X i))) • K)
      ((-(1 / 2 : ℝ) * (hbar - empMeanUnif X h)) • K),
    norm_add_le
      ((M (Xbar i) - M (X i)) + (h s_vec - (1 / 2 : ℝ) * (h (Xbar i) + hbar)) • (Kbar - K))
      ((-(1 / 2 : ℝ) * (h (Xbar i) - h (X i))) • K),
    norm_add_le (M (Xbar i) - M (X i))
      ((h s_vec - (1 / 2 : ℝ) * (h (Xbar i) + hbar)) • (Kbar - K))]

private lemma sq_empMeanUnif_sub_le [NeZero N] {L_h : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖)
    (X Xbar : Fin N → EuclideanSpace ℝ (Fin d)) :
    (empMeanUnif Xbar h - empMeanUnif X h) ^ 2 ≤
      L_h ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Xbar i - X i‖ ^ 2) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have habs : |empMeanUnif Xbar h - empMeanUnif X h| ≤
      L_h * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Xbar i - X i‖) := by
    rw [empMeanUnif_apply, empMeanUnif_apply, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.mpr hN)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, (h (Xbar i) - h (X i))|
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |h (Xbar i) - h (X i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, L_h * ‖Xbar i - X i‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hh_lip (Xbar i) (X i))
            (inv_nonneg.mpr hN.le)
      _ = L_h * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Xbar i - X i‖) := by rw [← Finset.mul_sum]; ring
  calc (empMeanUnif Xbar h - empMeanUnif X h) ^ 2
      = |empMeanUnif Xbar h - empMeanUnif X h| ^ 2 := (sq_abs _).symm
    _ ≤ (L_h * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Xbar i - X i‖)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = L_h ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Xbar i - X i‖) ^ 2 := by ring
    _ ≤ L_h ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Xbar i - X i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (cauchy_schwarz_avg_sq' fun i ↦ ‖Xbar i - X i‖) (sq_nonneg _)

private lemma abs_integral_h_le {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {M_h : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ M_h) :
    |∫ y, h y ∂μ| ≤ M_h := by
  have hint : Integrable h μ :=
    Integrable.of_bound hh_meas.aestronglyMeasurable M_h (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hh_bdd x)
  calc |∫ y, h y ∂μ| ≤ ∫ y, |h y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, M_h ∂μ := integral_mono hint.abs (integrable_const M_h) hh_bdd
    _ = M_h := by simp [measureReal_def]

private lemma three_add_sq_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma two_add_sq_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-! ### Main Theorem 2 — Trajectorial Propagation of Chaos -/

section PropagationOfChaos

/-- **Trajectorial Propagation of Chaos for an Arbitrary Ball-Bounded Stopping Time**:
for any `ℱ`-stopping time `τ ≤ T` up to which all particles of `X` and `Xbar` remain in
`B(0, R)` (for `s > 0`), the expected running mean-square particle discrepancy stopped at `τ` over
`[0, T]` is bounded by `pocBoundConst ε R c₀ T L_M L_h M_h M_φ / N`. -/
theorem theorem_propagation_of_chaos_of_stoppingTime [NeZero N]
    {Ω_Z Ω_V : Type*} [MeasurableSpace Ω_Z] [MeasurableSpace Ω_V]
    {P_Z : Measure Ω_Z} {P_V : Measure Ω_V}
    [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_V]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω_Z × Ω_V))}
    {W : ℝ≥0 → Ω_Z × Ω_V → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W (P_Z.prod P_V))
    (hWc : ∀ᵐ ω ∂(P_Z.prod P_V), Continuous (fun t ↦ W t ω))
    {ε R c₀ L_M L_h M_h M_φ : ℝ} {T : ℝ≥0}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hLM : 0 ≤ L_M) (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) (hMφ : 0 ≤ M_φ)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM_lip : ∀ x y, ‖M x - M y‖ ≤ L_M * ‖x - y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖)
    (hh_bdd : ∀ x, |h x| ≤ M_h)
    {μ : ℝ≥0 → Ω_Z → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ s ω_Z, IsProbabilityMeasure (μ s ω_Z)]
    {φ : ℝ≥0 → Ω_Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {V : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {X₀ : Fin N → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {X Xbar : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesExactFiniteNFPF hW ε M h S V X₀ X)
    (hXbar : SolvesCoupledMeanFieldFPF hW ε M h μ φ S V X₀ Xbar)
    (hc₀ : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z, c₀ ≤ (μ s ω_Z (Metric.closedBall 0 R)).toReal)
    (hindep : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z,
      iIndepFun (fun m ω_V ↦ Xbar m s (ω_Z, ω_V)) P_V)
    (hlaw : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z m,
      P_V.map (fun ω_V ↦ Xbar m s (ω_Z, ω_V)) = μ s ω_Z)
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z,
      Measurable (φ s ω_Z) ∧ (∀ x, |φ s ω_Z x| ≤ M_φ) ∧
        IsMeanFieldFixedPointMeas ε (μ s ω_Z) h (φ s ω_Z))
    (hmean_meas : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, Measurable (fun ω_Z ↦ ∫ y, h y ∂(μ s ω_Z)))
    {τ : Ω_Z × Ω_V → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (_hτ_le : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0))
    (hτ_ball : ∀ᵐ ω ∂(P_Z.prod P_V), ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      ∀ i : Fin N, ‖X i s ω‖ ≤ R ∧ ‖Xbar i s ω‖ ≤ R) :
    ∫ ω, sSup ((fun s : ℝ≥0 ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖stoppedProcess (fun r ω' ↦ Xbar i r ω' - X i r ω') τ s ω‖ ^ 2) '' Set.Icc 0 T)
      ∂(P_Z.prod P_V) ≤
      pocBoundConst ε R c₀ (T : ℝ) L_M L_h M_h M_φ / (N : ℝ) := by
  classical
  set P : Measure (Ω_Z × Ω_V) := P_Z.prod P_V
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hh_meas : Measurable h := (continuous_of_lip_real_poc hLh hh_lip).measurable
  rcases solvesExactFiniteNFPF_iff.mp hX with ⟨hX_sa, hX_cont, hKX_bi, hbX_ii, hX_eq⟩
  rcases solvesCoupledMeanFieldFPF_iff.mp hXbar with
    ⟨hXb_sa, hXb_cont, hKXb_bi, hbXb_ii, hXb_eq⟩
  set Kb : ℝ := (R / ε) * cGammaBall ε R M_h
  have hKb_nn : 0 ≤ Kb := mul_nonneg (div_nonneg hR hε.le) (cGammaBall_nonneg hε hMh)
  set α₁ : ℝ := L_M + (1 / 2 : ℝ) * L_h * Kb
  set α₂ : ℝ := 2 * M_h
  set α₃ : ℝ := (1 / 2 : ℝ) * Kb
  have hα₁_nn : 0 ≤ α₁ := by positivity
  have hα₂_nn : 0 ≤ α₂ := by positivity
  have hα₃_nn : 0 ≤ α₃ := by positivity
  let 𝒟 : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d) :=
    fun i r ω ↦ Xbar i r ω - X i r ω
  let 𝒟τ : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ stoppedProcess (𝒟 i) τ
  let ΔK : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d) := fun i r ω ↦
    meanFieldGainMeas ε (μ r ω.1) h (φ r ω.1) (Xbar i r ω) -
      empGainInf ε (fun m ↦ X m r ω) h i
  have hΔK_bi : ∀ i, BrownianIntegrableVec ℱ P (ΔK i) := fun i ↦ (hKXb_bi i).sub (hKX_bi i)
  let Mproc : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ itoIntegralVec hW (ΔK i)
  let Mτ : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ stoppedProcess (Mproc i) τ
  let avgSq (s : ℝ≥0) (ω : Ω_Z × Ω_V) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, ‖𝒟τ i s ω‖ ^ 2
  let supAvg (t : ℝ≥0) (ω : Ω_Z × Ω_V) : ℝ := sSup ((fun s : ℝ≥0 ↦ avgSq s ω) '' Set.Icc 0 t)
  have hinit_ae : ∀ᵐ ω ∂P, ∀ i : Fin N, Xbar i 0 ω = X i 0 ω := ae_all_iff.mpr fun i ↦ by
    filter_upwards [hX_eq i, hXb_eq i, itoIntegralVec_zero_ae_eq hW hWc (hKX_bi i),
      itoIntegralVec_zero_ae_eq hW hWc (hKXb_bi i)] with ω hx hxb hI1 hI2
    have hx0 := hx 0; have hxb0 := hxb 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at hx0 hxb0
    simp only [Pi.zero_apply] at hI1 hI2
    rw [hI1, add_zero] at hx0; rw [hI2, add_zero] at hxb0; rw [hxb0, hx0]
  have h𝒟_cont : ∀ i ω, Continuous (fun s ↦ 𝒟 i s ω) := fun i ω ↦ (hXb_cont i ω).sub (hX_cont i ω)
  have h𝒟τ_cont : ∀ i ω, Continuous (fun s ↦ 𝒟τ i s ω) := fun i ω ↦
    continuous_stoppedProcess (h𝒟_cont i ω)
  have h𝒟τ_sa : ∀ i, StronglyAdapted ℱ (𝒟τ i) := fun i ↦
    MeasureTheory.StronglyAdapted.stoppedProcess
      (fun t ↦ (hXb_sa i t).sub (hX_sa i t)) (h𝒟_cont i) hτ
  have havgSq_cont : ∀ ω, Continuous (fun s ↦ avgSq s ω) := fun ω ↦
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ (h𝒟τ_cont i ω).norm.pow 2)
  have havgSq_nn : ∀ s ω, 0 ≤ avgSq s ω := fun s ω ↦
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsupAvg_nn : ∀ t ω, 0 ≤ supAvg t ω := fun t ω ↦
    (havgSq_nn 0 ω).trans (le_csSup (isCompact_Icc.image (havgSq_cont ω)).bddAbove
      ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hsupAvg_meas : ∀ t : ℝ≥0, Measurable (supAvg t) := fun t ↦ by
    have heq : supAvg t = fun ω ↦ ⨆ q : ℚ, avgSq (min (q : ℝ).toNNReal t) ω := by
      ext ω; exact sSup_Icc_eq_ciSup_rat (havgSq_cont ω) t
    rw [heq]
    exact Measurable.iSup fun q ↦ measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (((h𝒟τ_sa i (min (q : ℝ).toNNReal t)).mono (ℱ.le _)).norm.pow 2).measurable)
  have hsupAvg_int : ∀ t : ℝ≥0, Integrable (supAvg t) P := fun t ↦ by
    refine Integrable.of_bound (hsupAvg_meas t).aestronglyMeasurable (4 * R ^ 2) ?_
    filter_upwards [hinit_ae, hτ_ball] with ω hinit hball
    rw [Real.norm_of_nonneg (hsupAvg_nn t ω)]
    refine csSup_le ⟨avgSq 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨s, -, rfl⟩
    refine avg_le_const fun i ↦ ?_
    obtain ⟨u, -, hu_le, hst⟩ :=
      exists_le_of_stoppedProcess (E := EuclideanSpace ℝ (Fin d)) τ s ω
    rw [show 𝒟τ i s ω = 𝒟 i u ω from hst (𝒟 i)]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with hu0 | hu_pos
    · dsimp only [𝒟]
      rw [← hu0, hinit i, sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · have hbi := hball u hu_pos hu_le i
      have htri : ‖𝒟 i u ω‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith only [hbi.1, hbi.2])
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
  have hX_jmeas : ∀ i, Measurable (fun p : ℝ≥0 × (Ω_Z × Ω_V) ↦ X i p.1 p.2) := fun i ↦
    (((hX_sa i).isStronglyPredictable_of_isLeftContinuous fun ω ↦
      (hX_cont i ω).isLeftContinuous).mono ℱ.predictable_le_prod).measurable
  have hXb_jmeas : ∀ i, Measurable (fun p : ℝ≥0 × (Ω_Z × Ω_V) ↦ Xbar i p.1 p.2) := fun i ↦
    (((hXb_sa i).isStronglyPredictable_of_isLeftContinuous fun ω ↦
      (hXb_cont i ω).isLeftContinuous).mono ℱ.predictable_le_prod).measurable
  have hle_meas : MeasurableSet {p : ℝ≥0 × (Ω_Z × Ω_V) | (p.1 : WithTop ℝ≥0) ≤ τ p.2} :=
    measurableSet_le_stoppingTime hτ
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let hbar' : ℝ≥0 → Ω_Z → ℝ := fun r ω_Z ↦ ∫ ω_V, h (Xbar i₀ r (ω_Z, ω_V)) ∂P_V
  have hhbar'_jmeas : Measurable (Function.uncurry hbar') :=
    (hh_meas.comp ((hXb_jmeas i₀).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hhbar'_eq : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z, hbar' s ω_Z = ∫ y, h y ∂(μ s ω_Z) := by
    intro s hs ω_Z
    have hslice : Measurable (fun ω_V ↦ Xbar i₀ s (ω_Z, ω_V)) :=
      ((hXb_sa i₀ s).mono (ℱ.le s)).measurable.comp (measurable_const.prodMk measurable_id)
    dsimp only [hbar']
    rw [← hlaw s hs ω_Z i₀, integral_map hslice.aemeasurable hh_meas.aestronglyMeasurable]
  let u : ℝ → ℝ := fun r ↦ ∫ ω, supAvg r.toNNReal ω ∂P
  have hu_nn : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), 0 ≤ u r := fun r _ ↦
    integral_nonneg fun ω ↦ hsupAvg_nn r.toNNReal ω
  have hu_mono : MonotoneOn u (Set.Icc (0 : ℝ) (T : ℝ)) := fun r₁ _ r₂ _ hr ↦
    integral_mono (hsupAvg_int r₁.toNNReal) (hsupAvg_int r₂.toNNReal) fun ω ↦
      csSup_le_csSup (isCompact_Icc.image (havgSq_cont ω)).bddAbove
        ⟨avgSq 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩
        (Set.image_mono (Set.Icc_subset_Icc_right (Real.toNNReal_le_toNNReal hr)))
  have hgronwall_step : ∀ t : ℝ≥0, t ≤ T →
      u (t : ℝ) ≤ pocSourceConst ε R c₀ (T : ℝ) M_h M_φ / (N : ℝ) +
        pocGronwallRate ε R (T : ℝ) L_M L_h M_h * ∫ r in (0 : ℝ)..(t : ℝ), u r := by
    intro t htT
    rw [show u (t : ℝ) = ∫ ω, supAvg t ω ∂P by simp only [u, Real.toNNReal_coe]]
    let F₁ : ℝ≥0 × (Ω_Z × Ω_V) → ℝ := fun p ↦
      if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then (N : ℝ)⁻¹ * ∑ i : Fin N, ‖𝒟 i p.1 p.2‖ ^ 2 else 0
    let F₂ : ℝ≥0 × (Ω_Z × Ω_V) → ℝ := fun p ↦
      if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then (N : ℝ)⁻¹ * ∑ i : Fin N, ‖ΔK i p.1 p.2‖ ^ 2 else 0
    let F₃ : ℝ≥0 × (Ω_Z × Ω_V) → ℝ := fun p ↦
      if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then
        (∫ y, h y ∂(μ p.1 p.2.1) - empMeanUnif (fun m ↦ X m p.1 p.2) h) ^ 2 else 0
    let F₃' : ℝ≥0 × (Ω_Z × Ω_V) → ℝ := fun p ↦
      if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then
        (hbar' p.1 p.2.1 - empMeanUnif (fun m ↦ X m p.1 p.2) h) ^ 2 else 0
    have hIoc_prod : ∀ᵐ p ∂((timeMeasure t).prod P), p.1 ∈ Set.Ioc (0 : ℝ≥0) t :=
      (Measure.quasiMeasurePreserving_fst (μ := timeMeasure t) (ν := P)).ae
        (by rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc)
    have hball_prod : ∀ᵐ p ∂((timeMeasure t).prod P),
        ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ τ p.2 →
          ∀ i : Fin N, ‖X i s p.2‖ ≤ R ∧ ‖Xbar i s p.2‖ ≤ R :=
      (Measure.quasiMeasurePreserving_snd (μ := timeMeasure t) (ν := P)).ae hτ_ball
    have hF₁_int : Integrable F₁ ((timeMeasure t).prod P) := by
      have hm : Measurable F₁ := Measurable.ite hle_meas
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          ((hXb_jmeas i).sub (hX_jmeas i)).norm.pow_const 2)) measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable (4 * R ^ 2) ?_
      filter_upwards [hIoc_prod, hball_prod] with p hp hbp
      have hnn : 0 ≤ F₁ p := by
        dsimp only [F₁]; split_ifs
        · exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · exact le_rfl
      rw [Real.norm_of_nonneg hnn]
      dsimp only [F₁]; split_ifs with hle
      · refine avg_le_const fun i ↦ ?_
        have hb := hbp p.1 hp.1 hle i
        have htri : ‖𝒟 i p.1 p.2‖ ≤ 2 * R :=
          (norm_sub_le _ _).trans (by linarith only [hb.1, hb.2])
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
      · positivity
    have hΔK_stop_int : ∀ i : Fin N,
        Integrable (fun p : ℝ≥0 × (Ω_Z × Ω_V) ↦
          if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then ‖ΔK i p.1 p.2‖ ^ 2 else 0)
          ((timeMeasure t).prod P) := fun i ↦
      (((hΔK_bi i).ite_le hτ).integrable_norm_sq t).congr
        (.of_forall fun p ↦ by dsimp only; split_ifs <;> simp)
    have hF₂_int : Integrable F₂ ((timeMeasure t).prod P) := by
      rw [show F₂ = fun p ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
          if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then ‖ΔK i p.1 p.2‖ ^ 2 else 0 from by
        ext p; dsimp only [F₂]; split_ifs <;> simp]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ hΔK_stop_int i).const_mul _
    have hF₃_int : Integrable F₃ ((timeMeasure t).prod P) := by
      have hm : Measurable F₃' := Measurable.ite hle_meas
        (((hhbar'_jmeas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
          (measurable_empMeanUnif hX_jmeas hh_meas)).pow_const 2) measurable_const
      refine (Integrable.of_bound hm.aestronglyMeasurable (4 * M_h ^ 2) ?_).congr
        (hIoc_prod.mono fun p hp ↦ by
          dsimp only [F₃, F₃']; rw [hhbar'_eq p.1 ⟨zero_le, hp.2.trans htT⟩ p.2.1])
      filter_upwards [hIoc_prod] with p hp
      rw [Real.norm_of_nonneg (by dsimp only [F₃']; split_ifs <;> positivity)]
      dsimp only [F₃']; split_ifs
      · have h1 : |hbar' p.1 p.2.1| ≤ M_h := by
          rw [hhbar'_eq p.1 ⟨zero_le, hp.2.trans htT⟩ p.2.1]
          exact abs_integral_h_le hh_meas hh_bdd
        have h2 : |empMeanUnif (fun m ↦ X m p.1 p.2) h| ≤ M_h := abs_empMeanUnif_le hh_bdd _
        have h3 : |hbar' p.1 p.2.1 - empMeanUnif (fun m ↦ X m p.1 p.2) h| ≤ 2 * M_h :=
          (abs_sub _ _).trans (by linarith only [h1, h2])
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq (by ring)
      · positivity
    have hM_sub_all : ∀ᵐ ω ∂P, ∀ i : Fin N, ∀ r : ℝ≥0,
        Mproc i r ω =
          itoIntegralVec hW
            (fun s ω' ↦ meanFieldGainMeas ε (μ s ω'.1) h (φ s ω'.1) (Xbar i s ω')) r ω -
          itoIntegralVec hW (fun s ω' ↦ empGainInf ε (fun m ↦ X m s ω') h i) r ω :=
      ae_all_iff.mpr fun i ↦ itoIntegralVec_sub_indist hW hWc (hKXb_bi i) (hKX_bi i)
    have hM_cont_all : ∀ᵐ ω ∂P, ∀ i : Fin N, Continuous (fun r ↦ Mproc i r ω) :=
      ae_all_iff.mpr fun i ↦ ae_continuous_itoIntegralVec hW hWc (hΔK_bi i)
    have hΔK_sq_ae : ∀ᵐ ω ∂P, ∀ i : Fin N,
        Integrable (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i s ω‖ ^ 2 else 0)
          (timeMeasure t) := ae_all_iff.mpr fun i ↦ (hΔK_stop_int i).prod_left_ae
    have hM_runSup_int : ∀ i : Fin N,
        Integrable (fun ω ↦ (sSup ((fun s : ℝ≥0 ↦ ‖Mτ i s ω‖) '' Set.Icc 0 t)) ^ 2) P :=
      fun i ↦ (memLp_sSup_norm_stopped_itoIntegralVec hW hWc (hΔK_bi i) hτ t).integrable_sq
    have hpt : ∀ᵐ ω ∂P, supAvg t ω ≤
        (6 * (T : ℝ) * α₁ ^ 2) * (∫ s, F₁ (s, ω) ∂(timeMeasure t)) +
        (6 * (T : ℝ) * α₂ ^ 2) * (∫ s, F₂ (s, ω) ∂(timeMeasure t)) +
        (6 * (T : ℝ) * α₃ ^ 2) * (∫ s, F₃ (s, ω) ∂(timeMeasure t)) +
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          (sSup ((fun s : ℝ≥0 ↦ ‖Mτ i s ω‖) '' Set.Icc 0 t)) ^ 2) := by
      filter_upwards [ae_all_iff.mpr hX_eq, ae_all_iff.mpr hXb_eq, ae_all_iff.mpr hbX_ii,
        ae_all_iff.mpr hbXb_ii, hM_sub_all, hM_cont_all, hτ_ball, hΔK_sq_ae,
        hF₃_int.prod_left_ae] with ω hx hxb hbxi hxbii hMsub hMcont hball hΔKω hF₃ω
      rw [integral_timeMeasure_eq_intervalIntegral_poc (fun s ↦ F₁ (s, ω)) t,
        integral_timeMeasure_eq_intervalIntegral_poc (fun s ↦ F₂ (s, ω)) t,
        integral_timeMeasure_eq_intervalIntegral_poc (fun s ↦ F₃ (s, ω)) t]
      have h𝒟_sq_ii : ∀ i : Fin N, IntervalIntegrable
          (fun r : ℝ ↦ if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖𝒟 i r.toNNReal ω‖ ^ 2 else 0)
          volume 0 (t : ℝ) := fun i ↦ by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
        refine Integrable.of_bound
          (Measurable.ite (measurableSet_toNNReal_le_withTop (τ ω))
            (((h𝒟_cont i ω).norm.pow 2).measurable.comp measurable_real_toNNReal)
            measurable_const).aestronglyMeasurable (4 * R ^ 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        split_ifs with hle
        · have hb := hball r.toNNReal (Real.toNNReal_pos.mpr hr.1) hle i
          have htri : ‖𝒟 i r.toNNReal ω‖ ≤ 2 * R :=
            (norm_sub_le _ _).trans (by linarith only [hb.1, hb.2])
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
        · positivity
      refine csSup_le ⟨avgSq 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hper_i : ∀ i : Fin N, ‖𝒟τ i s ω‖ ^ 2 ≤
          (6 * (T : ℝ) * α₁ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ),
            if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖𝒟 i r.toNNReal ω‖ ^ 2 else 0) +
          (6 * (T : ℝ) * α₂ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ),
            if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i r.toNNReal ω‖ ^ 2 else 0) +
          (6 * (T : ℝ) * α₃ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ), F₃ (r.toNNReal, ω)) +
          2 * (sSup ((fun r : ℝ≥0 ↦ ‖Mτ i r ω‖) '' Set.Icc 0 t)) ^ 2 := fun i ↦ by
        obtain ⟨u_s, hu_le_s, hu_le_τ, hst⟩ :=
          exists_le_of_stoppedProcess (E := EuclideanSpace ℝ (Fin d)) τ s ω
        have hu_le_t : u_s ≤ t := hu_le_s.trans hs.2
        have h𝒟_st : 𝒟τ i s ω = 𝒟 i u_s ω := hst (𝒟 i)
        have hM_st : Mτ i s ω = Mproc i u_s ω := hst (Mproc i)
        let bbar_i (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
          M (Xbar i r.toNNReal ω) +
            (h (S r.toNNReal ω) - (1 / 2 : ℝ) *
              (h (Xbar i r.toNNReal ω) + ∫ y, h y ∂(μ r.toNNReal ω.1))) •
            meanFieldGainMeas ε (μ r.toNNReal ω.1) h (φ r.toNNReal ω.1) (Xbar i r.toNNReal ω)
        let b_i (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
          M (X i r.toNNReal ω) +
            (h (S r.toNNReal ω) - (1 / 2 : ℝ) *
              (h (X i r.toNNReal ω) + empMeanUnif (fun m ↦ X m r.toNNReal ω) h)) •
            empGainInf ε (fun m ↦ X m r.toNNReal ω) h i
        have hdecomp : 𝒟τ i s ω =
            (∫ r in (0 : ℝ)..(u_s : ℝ), (bbar_i r - b_i r)) + Mτ i s ω := by
          rw [h𝒟_st, hM_st]
          change Xbar i u_s ω - X i u_s ω =
            (∫ r in (0 : ℝ)..(u_s : ℝ), (bbar_i r - b_i r)) + Mproc i u_s ω
          rw [hxb i u_s, hx i u_s, hMsub i u_s,
            intervalIntegral.integral_sub (hxbii i u_s) (hbxi i u_s)]; abel
        let p₁ (r : ℝ) : ℝ :=
          if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then α₁ * ‖𝒟 i r.toNNReal ω‖ else 0
        let p₂ (r : ℝ) : ℝ :=
          if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then α₂ * ‖ΔK i r.toNNReal ω‖ else 0
        let p₃ (r : ℝ) : ℝ :=
          if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            α₃ * |∫ y, h y ∂(μ r.toNNReal ω.1) - empMeanUnif (fun m ↦ X m r.toNNReal ω) h|
          else 0
        let p₃' (r : ℝ) : ℝ :=
          if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            α₃ * |hbar' r.toNNReal ω.1 - empMeanUnif (fun m ↦ X m r.toNNReal ω) h| else 0
        have hp₁_sq_ii := h𝒟_sq_ii i
        have hp₂_sq_ii : IntervalIntegrable
            (fun r : ℝ ↦
              if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i r.toNNReal ω‖ ^ 2 else 0)
            volume 0 (t : ℝ) := intervalIntegrable_toNNReal_of_integrable_poc (hΔKω i)
        have hp₃_sq_ii : IntervalIntegrable (fun r : ℝ ↦ F₃ (r.toNNReal, ω)) volume 0 (t : ℝ) :=
          intervalIntegrable_toNNReal_of_integrable_poc hF₃ω
        have hp₁_ii : IntervalIntegrable p₁ volume 0 (t : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
          refine Integrable.of_bound
            (Measurable.ite (measurableSet_toNNReal_le_withTop (τ ω))
              (measurable_const.mul
                ((h𝒟_cont i ω).norm.measurable.comp measurable_real_toNNReal))
              measurable_const).aestronglyMeasurable (α₁ * (2 * R)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_of_nonneg (by dsimp only [p₁]; split_ifs <;> positivity)]
          dsimp only [p₁]; split_ifs with hle
          · have hb := hball r.toNNReal (Real.toNNReal_pos.mpr hr.1) hle i
            exact mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (by linarith only [hb.1, hb.2])) hα₁_nn
          · positivity
        have hp₂_ii : IntervalIntegrable p₂ volume 0 (t : ℝ) := by
          have hm : Measurable p₂ := Measurable.ite (measurableSet_toNNReal_le_withTop (τ ω))
            (measurable_const.mul
              (((((hΔK_bi i).isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
                (measurable_id.prodMk measurable_const)).norm.measurable).comp
                  measurable_real_toNNReal)) measurable_const
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
          refine (((integrable_const (1 : ℝ)).add
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
              hp₂_sq_ii)).const_mul α₂).mono' hm.aestronglyMeasurable (.of_forall fun r ↦ ?_)
          rw [Real.norm_of_nonneg (by dsimp only [p₂]; split_ifs <;> positivity)]
          dsimp only [p₂]; simp only [Pi.add_apply]; split_ifs
          · have hsq : 0 ≤ (‖ΔK i r.toNNReal ω‖ - 1) ^ 2 := sq_nonneg _
            have hle1 : ‖ΔK i r.toNNReal ω‖ ≤ 1 + ‖ΔK i r.toNNReal ω‖ ^ 2 := by
              nlinarith only [hsq, norm_nonneg (ΔK i r.toNNReal ω)]
            exact mul_le_mul_of_nonneg_left hle1 hα₂_nn
          · positivity
        have hp₃_ii : IntervalIntegrable p₃ volume 0 (t : ℝ) := by
          have hm' : Measurable p₃' := Measurable.ite (measurableSet_toNNReal_le_withTop (τ ω))
            (measurable_const.mul (continuous_abs.measurable.comp
              ((hhbar'_jmeas.comp (measurable_real_toNNReal.prodMk measurable_const)).sub
                (measurable_empMeanUnif
                  (fun m ↦ (hX_cont m ω).measurable.comp measurable_real_toNNReal) hh_meas))))
            measurable_const
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
          refine (Integrable.of_bound hm'.aestronglyMeasurable (α₃ * (2 * M_h)) ?_).congr ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            have hrt : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans htT
            rw [Real.norm_of_nonneg (by dsimp only [p₃']; split_ifs <;> positivity)]
            dsimp only [p₃']; split_ifs
            · refine mul_le_mul_of_nonneg_left ?_ hα₃_nn
              have h1 : |hbar' r.toNNReal ω.1| ≤ M_h := by
                rw [hhbar'_eq r.toNNReal ⟨zero_le, hrt⟩ ω.1]
                exact abs_integral_h_le hh_meas hh_bdd
              have h2 := abs_empMeanUnif_le hh_bdd (fun m ↦ X m r.toNNReal ω)
              exact (abs_sub _ _).trans (by linarith only [h1, h2])
            · positivity
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            dsimp only [p₃, p₃']
            have hrt : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans htT
            rw [hhbar'_eq r.toNNReal ⟨zero_le, hrt⟩ ω.1]
        let g (r : ℝ) : ℝ := p₁ r + p₂ r + p₃ r
        have hg_ii : IntervalIntegrable g volume 0 (t : ℝ) := (hp₁_ii.add hp₂_ii).add hp₃_ii
        have hg_sq_le : ∀ r : ℝ, g r ^ 2 ≤
            (3 * α₁ ^ 2) *
              (if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖𝒟 i r.toNNReal ω‖ ^ 2 else 0) +
            (3 * α₂ ^ 2) *
              (if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i r.toNNReal ω‖ ^ 2 else 0) +
            (3 * α₃ ^ 2) * F₃ (r.toNNReal, ω) := fun r ↦ by
          have h1 := three_add_sq_le (p₁ r) (p₂ r) (p₃ r)
          have hp1s : p₁ r ^ 2 = α₁ ^ 2 *
              (if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖𝒟 i r.toNNReal ω‖ ^ 2 else 0) := by
            dsimp only [p₁]; split_ifs <;> ring
          have hp2s : p₂ r ^ 2 = α₂ ^ 2 *
              (if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i r.toNNReal ω‖ ^ 2 else 0) := by
            dsimp only [p₂]; split_ifs <;> ring
          have hp3s : p₃ r ^ 2 = α₃ ^ 2 * F₃ (r.toNNReal, ω) := by
            dsimp only [p₃, F₃]; split_ifs <;> simp [mul_pow, sq_abs]
          rw [hp1s, hp2s, hp3s] at h1; linarith only [h1]
        have hg_sq_ii : IntervalIntegrable (fun r ↦ g r ^ 2) volume 0 (t : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
          refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
              (((hp₁_sq_ii.const_mul (3 * α₁ ^ 2)).add (hp₂_sq_ii.const_mul (3 * α₂ ^ 2))).add
                (hp₃_sq_ii.const_mul (3 * α₃ ^ 2))))).mono'
            (((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
              hg_ii).aestronglyMeasurable.pow 2)
            (.of_forall fun r ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_sq_le r)
        have hdrift_norm : ‖∫ r in (0 : ℝ)..(u_s : ℝ), (bbar_i r - b_i r)‖ ≤
            ∫ r in (0 : ℝ)..(t : ℝ), g r := by
          have h1 := intervalIntegral.norm_integral_le_integral_norm
            (μ := volume) (f := fun r ↦ bbar_i r - b_i r) u_s.coe_nonneg
          have h2 : ∫ r in (0 : ℝ)..(u_s : ℝ), ‖bbar_i r - b_i r‖ ≤
              ∫ r in (0 : ℝ)..(u_s : ℝ), g r := by
            rw [intervalIntegral.integral_of_le u_s.coe_nonneg,
              intervalIntegral.integral_of_le u_s.coe_nonneg]
            refine setIntegral_mono_on
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le u_s.coe_nonneg).mp
                ((hxbii i u_s).sub (hbxi i u_s)).norm)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le u_s.coe_nonneg).mp
                (hg_ii.mono_set (Set.uIcc_subset_uIcc_left
                  (Set.mem_uIcc_of_le u_s.coe_nonneg (NNReal.coe_le_coe.mpr hu_le_t)))))
              measurableSet_Ioc fun r hr ↦ ?_
            have hr_le_τ : (r.toNNReal : WithTop ℝ≥0) ≤ τ ω :=
              (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hr.2)).trans hu_le_τ
            have hpt_r := drift_diff_norm_le hε hLh hMh hM_lip hh_lip hh_bdd
              (Xbar := fun m ↦ Xbar m r.toNNReal ω)
              (fun m ↦ (hball r.toNNReal (Real.toNNReal_pos.mpr hr.1) hr_le_τ m).1)
              (s_vec := S r.toNNReal ω)
              (Kbar := meanFieldGainMeas ε (μ r.toNNReal ω.1) h (φ r.toNNReal ω.1)
                (Xbar i r.toNNReal ω))
              (abs_integral_h_le (μ := μ r.toNNReal ω.1) hh_meas hh_bdd) i
            dsimp only [g, p₁, p₂, p₃, α₁, α₂, α₃, Kb, bbar_i, b_i, 𝒟, ΔK]
            simp only [hr_le_τ, ↓reduceIte]; exact hpt_r
          have h3 : ∫ r in (0 : ℝ)..(u_s : ℝ), g r ≤ ∫ r in (0 : ℝ)..(t : ℝ), g r := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (hg_ii.mono_set (Set.uIcc_subset_uIcc_left
                (Set.mem_uIcc_of_le u_s.coe_nonneg (NNReal.coe_le_coe.mpr hu_le_t))))
              (hg_ii.mono_set (Set.uIcc_subset_uIcc_right
                (Set.mem_uIcc_of_le u_s.coe_nonneg (NNReal.coe_le_coe.mpr hu_le_t))))
            have hrest : 0 ≤ ∫ r in (u_s : ℝ)..(t : ℝ), g r :=
              intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hu_le_t) fun r _ ↦ by
                dsimp only [g, p₁, p₂, p₃]; split_ifs <;> positivity
            linarith
          exact h1.trans (h2.trans h3)
        have hdrift_sq : ‖∫ r in (0 : ℝ)..(u_s : ℝ), (bbar_i r - b_i r)‖ ^ 2 ≤
            (3 * (T : ℝ) * α₁ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ),
              if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖𝒟 i r.toNNReal ω‖ ^ 2 else 0) +
            (3 * (T : ℝ) * α₂ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ),
              if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i r.toNNReal ω‖ ^ 2 else 0) +
            (3 * (T : ℝ) * α₃ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ), F₃ (r.toNNReal, ω)) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hdrift_norm 2
          have hcs := sq_intervalIntegral_le_poc t.coe_nonneg hg_ii hg_sq_ii
          have hg2_nn : 0 ≤ ∫ r in (0 : ℝ)..(t : ℝ), g r ^ 2 :=
            intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _
          have htT_le : (t : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), g r ^ 2 ≤
              (T : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), g r ^ 2 :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr htT) hg2_nn
          have hint_le : ∫ r in (0 : ℝ)..(t : ℝ), g r ^ 2 ≤
              (3 * α₁ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ),
                if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖𝒟 i r.toNNReal ω‖ ^ 2 else 0) +
              (3 * α₂ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ),
                if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i r.toNNReal ω‖ ^ 2 else 0) +
              (3 * α₃ ^ 2) * (∫ r in (0 : ℝ)..(t : ℝ), F₃ (r.toNNReal, ω)) := by
            have hdom_ii := ((hp₁_sq_ii.const_mul (3 * α₁ ^ 2)).add
              (hp₂_sq_ii.const_mul (3 * α₂ ^ 2))).add (hp₃_sq_ii.const_mul (3 * α₃ ^ 2))
            refine (intervalIntegral.integral_mono_on t.coe_nonneg hg_sq_ii hdom_ii
              fun r _ ↦ hg_sq_le r).trans_eq ?_
            rw [intervalIntegral.integral_add
                ((hp₁_sq_ii.const_mul _).add (hp₂_sq_ii.const_mul _)) (hp₃_sq_ii.const_mul _),
              intervalIntegral.integral_add (hp₁_sq_ii.const_mul _) (hp₂_sq_ii.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
          linarith [mul_le_mul_of_nonneg_left hint_le T.coe_nonneg]
        have hM_sq : ‖Mτ i s ω‖ ^ 2 ≤
            (sSup ((fun r : ℝ≥0 ↦ ‖Mτ i r ω‖) '' Set.Icc 0 t)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (le_csSup (isCompact_Icc.image (continuous_stoppedProcess (hMcont i)).norm).bddAbove
              ⟨s, hs, rfl⟩) 2
        rw [hdecomp]
        linarith [norm_add_sq_le_two_mul
          (∫ r in (0 : ℝ)..(u_s : ℝ), (bbar_i r - b_i r)) (Mτ i s ω)]
      have havg_le := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hper_i i)
        (inv_nonneg.mpr hN_pos.le)
      have hsum₁ : (N : ℝ)⁻¹ * ∑ i : Fin N, (∫ r in (0 : ℝ)..(t : ℝ),
          if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖𝒟 i r.toNNReal ω‖ ^ 2 else 0) =
          ∫ r in (0 : ℝ)..(t : ℝ), F₁ (r.toNNReal, ω) := by
        rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ h𝒟_sq_ii i),
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [F₁]; split_ifs <;> simp
      have hsum₂ : (N : ℝ)⁻¹ * ∑ i : Fin N, (∫ r in (0 : ℝ)..(t : ℝ),
          if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i r.toNNReal ω‖ ^ 2 else 0) =
          ∫ r in (0 : ℝ)..(t : ℝ), F₂ (r.toNNReal, ω) := by
        rw [← intervalIntegral.integral_finsetSum
            (fun i _ ↦ intervalIntegrable_toNNReal_of_integrable_poc (hΔKω i)),
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [F₂]; split_ifs <;> simp
      refine havg_le.trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_add]
      have h1 : (N : ℝ)⁻¹ * (6 * (T : ℝ) * α₁ ^ 2 * ∑ i : Fin N,
            ∫ r in (0 : ℝ)..(t : ℝ),
              if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖𝒟 i r.toNNReal ω‖ ^ 2 else 0) =
          6 * (T : ℝ) * α₁ ^ 2 * ∫ r in (0 : ℝ)..(t : ℝ), F₁ (r.toNNReal, ω) := by
        rw [← hsum₁]; ring
      have h2 : (N : ℝ)⁻¹ * (6 * (T : ℝ) * α₂ ^ 2 * ∑ i : Fin N,
            ∫ r in (0 : ℝ)..(t : ℝ),
              if (r.toNNReal : WithTop ℝ≥0) ≤ τ ω then ‖ΔK i r.toNNReal ω‖ ^ 2 else 0) =
          6 * (T : ℝ) * α₂ ^ 2 * ∫ r in (0 : ℝ)..(t : ℝ), F₂ (r.toNNReal, ω) := by
        rw [← hsum₂]; ring
      have h3 : (N : ℝ)⁻¹ * ((N : ℝ) * ((6 * (T : ℝ) * α₃ ^ 2) *
            ∫ r in (0 : ℝ)..(t : ℝ), F₃ (r.toNNReal, ω))) =
          (6 * (T : ℝ) * α₃ ^ 2) * ∫ r in (0 : ℝ)..(t : ℝ), F₃ (r.toNNReal, ω) := by
        field_simp [hN_pos.ne']
      linarith [show (N : ℝ)⁻¹ * (2 * ∑ i : Fin N,
          (sSup ((fun r : ℝ≥0 ↦ ‖Mτ i r ω‖) '' Set.Icc 0 t)) ^ 2) =
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          (sSup ((fun r : ℝ≥0 ↦ ‖Mτ i r ω‖) '' Set.Icc 0 t)) ^ 2) by ring]
    have hM_avg_int : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        (sSup ((fun s : ℝ≥0 ↦ ‖Mτ i s ω‖) '' Set.Icc 0 t)) ^ 2) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hM_runSup_int i).const_mul _
    have hdoob_avg : 2 * ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N,
          (sSup ((fun s : ℝ≥0 ↦ ‖Mτ i s ω‖) '' Set.Icc 0 t)) ^ 2) ∂P ≤
        8 * ∫ p, F₂ p ∂((timeMeasure t).prod P) := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hM_runSup_int i]
      have hsum_le : ∑ i : Fin N,
            ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖Mτ i s ω‖) '' Set.Icc 0 t)) ^ 2 ∂P ≤
          ∑ i : Fin N, 4 * ∫ p,
            (if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then ‖ΔK i p.1 p.2‖ ^ 2 else 0)
            ∂((timeMeasure t).prod P) :=
        Finset.sum_le_sum fun i _ ↦
          integral_sq_sSup_norm_stopped_itoIntegralVec_le hW hWc (hΔK_bi i) hτ t
      calc 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
              ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖Mτ i s ω‖) '' Set.Icc 0 t)) ^ 2 ∂P)
          ≤ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, 4 * ∫ p,
              (if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then ‖ΔK i p.1 p.2‖ ^ 2 else 0)
                ∂((timeMeasure t).prod P)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)) zero_le_two
        _ = 8 * ((N : ℝ)⁻¹ * ∫ p, (∑ i : Fin N,
              if (p.1 : WithTop ℝ≥0) ≤ τ p.2 then ‖ΔK i p.1 p.2‖ ^ 2 else 0)
                ∂((timeMeasure t).prod P)) := by
            rw [← Finset.mul_sum, integral_finsetSum Finset.univ fun i _ ↦ hΔK_stop_int i]; ring
        _ = 8 * ∫ p, F₂ p ∂((timeMeasure t).prod P) := by
            rw [← integral_const_mul]; congr 2; ext p; dsimp only [F₂]; split_ifs <;> simp
    have hint_comb : ∫ ω, supAvg t ω ∂P ≤
        (6 * (T : ℝ) * α₁ ^ 2) * (∫ p, F₁ p ∂((timeMeasure t).prod P)) +
        (6 * (T : ℝ) * α₂ ^ 2 + 8) * (∫ p, F₂ p ∂((timeMeasure t).prod P)) +
        (6 * (T : ℝ) * α₃ ^ 2) * (∫ p, F₃ p ∂((timeMeasure t).prod P)) := by
      let I₁ : Ω_Z × Ω_V → ℝ := fun ω ↦ (6 * (T : ℝ) * α₁ ^ 2) * ∫ s, F₁ (s, ω) ∂(timeMeasure t)
      let I₂ : Ω_Z × Ω_V → ℝ := fun ω ↦ (6 * (T : ℝ) * α₂ ^ 2) * ∫ s, F₂ (s, ω) ∂(timeMeasure t)
      let I₃ : Ω_Z × Ω_V → ℝ := fun ω ↦ (6 * (T : ℝ) * α₃ ^ 2) * ∫ s, F₃ (s, ω) ∂(timeMeasure t)
      let I₄ : Ω_Z × Ω_V → ℝ := fun ω ↦ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (sSup ((fun s : ℝ≥0 ↦ ‖Mτ i s ω‖) '' Set.Icc 0 t)) ^ 2)
      have hI₁ : Integrable I₁ P := hF₁_int.integral_prod_right.const_mul _
      have hI₂ : Integrable I₂ P := hF₂_int.integral_prod_right.const_mul _
      have hI₃ : Integrable I₃ P := hF₃_int.integral_prod_right.const_mul _
      have hI₄ : Integrable I₄ P := hM_avg_int.const_mul 2
      have hmono := integral_mono_ae (hsupAvg_int t) (((hI₁.add hI₂).add hI₃).add hI₄) hpt
      have hadd : ∫ ω, (((I₁ + I₂) + I₃) + I₄) ω ∂P =
          (∫ ω, I₁ ω ∂P) + (∫ ω, I₂ ω ∂P) + (∫ ω, I₃ ω ∂P) + (∫ ω, I₄ ω ∂P) := by
        calc ∫ ω, (((I₁ + I₂) + I₃) + I₄) ω ∂P
            = (∫ ω, ((I₁ + I₂) + I₃) ω ∂P) + ∫ ω, I₄ ω ∂P :=
              integral_add ((hI₁.add hI₂).add hI₃) hI₄
          _ = ((∫ ω, (I₁ + I₂) ω ∂P) + ∫ ω, I₃ ω ∂P) + ∫ ω, I₄ ω ∂P := by
              have h123 : ∫ ω, ((I₁ + I₂) + I₃) ω ∂P =
                  (∫ ω, (I₁ + I₂) ω ∂P) + ∫ ω, I₃ ω ∂P :=
                integral_add (hI₁.add hI₂) hI₃
              rw [h123]
          _ = (∫ ω, I₁ ω ∂P) + (∫ ω, I₂ ω ∂P) + (∫ ω, I₃ ω ∂P) + (∫ ω, I₄ ω ∂P) := by
              have h12 : ∫ ω, (I₁ + I₂) ω ∂P = (∫ ω, I₁ ω ∂P) + ∫ ω, I₂ ω ∂P :=
                integral_add hI₁ hI₂
              rw [h12]
      rw [hadd] at hmono
      have hI₁_eq : ∫ ω, I₁ ω ∂P =
          (6 * (T : ℝ) * α₁ ^ 2) * ∫ p, F₁ p ∂((timeMeasure t).prod P) := by
        simp only [I₁, integral_const_mul, ← integral_prod_symm F₁ hF₁_int]
      have hI₂_eq : ∫ ω, I₂ ω ∂P =
          (6 * (T : ℝ) * α₂ ^ 2) * ∫ p, F₂ p ∂((timeMeasure t).prod P) := by
        simp only [I₂, integral_const_mul, ← integral_prod_symm F₂ hF₂_int]
      have hI₃_eq : ∫ ω, I₃ ω ∂P =
          (6 * (T : ℝ) * α₃ ^ 2) * ∫ p, F₃ p ∂((timeMeasure t).prod P) := by
        simp only [I₃, integral_const_mul, ← integral_prod_symm F₃ hF₃_int]
      have hI₄_eq : ∫ ω, I₄ ω ∂P =
          2 * ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N,
            (sSup ((fun s : ℝ≥0 ↦ ‖Mτ i s ω‖) '' Set.Icc 0 t)) ^ 2) ∂P :=
        integral_const_mul 2 _
      rw [hI₁_eq, hI₂_eq, hI₃_eq, hI₄_eq] at hmono
      linarith
    have hu_ii : IntervalIntegrable u volume 0 (t : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr
        ((hu_mono.mono
            (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT))).integrableOn_isCompact
          isCompact_Icc)
    have hF₁_bd : ∫ p, F₁ p ∂((timeMeasure t).prod P) ≤ ∫ r in (0 : ℝ)..(t : ℝ), u r := by
      refine integral_prod_timeMeasure_le_of_slice hF₁_int hu_ii fun r _ ↦ ?_
      have hpt₁ : ∀ ω, F₁ (r.toNNReal, ω) ≤ supAvg r.toNNReal ω := fun ω ↦ by
        dsimp only [F₁]; split_ifs with hle
        · have heq : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖𝒟 i r.toNNReal ω‖ ^ 2 = avgSq r.toNNReal ω := by
            dsimp only [avgSq, 𝒟τ]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [stoppedProcess_eq_of_le hle]
          rw [heq]
          exact le_csSup (isCompact_Icc.image (havgSq_cont ω)).bddAbove
            ⟨r.toNNReal, ⟨zero_le, le_rfl⟩, rfl⟩
        · exact hsupAvg_nn r.toNNReal ω
      have hm : Measurable (fun ω ↦ F₁ (r.toNNReal, ω)) :=
        Measurable.ite (measurable_const.prodMk measurable_id hle_meas)
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            (((hXb_sa i r.toNNReal).sub (hX_sa i r.toNNReal)).mono (ℱ.le _)).norm.pow 2
              |>.measurable)) measurable_const
      have hs_int : Integrable (fun ω ↦ F₁ (r.toNNReal, ω)) P :=
        (hsupAvg_int r.toNNReal).mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by
            dsimp only [F₁]; split_ifs
            · exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            · exact le_rfl)]
          exact hpt₁ ω)
      exact integral_mono hs_int (hsupAvg_int r.toNNReal) hpt₁
    have hF₂_bd : ∫ p, F₂ p ∂((timeMeasure t).prod P) ≤
        (2 * sllnGainConst ε R c₀ M_h M_φ / (N : ℝ)) * (T : ℝ) +
          (2 * cKBall ε R L_h M_h) * ∫ r in (0 : ℝ)..(t : ℝ), u r := by
      refine (integral_prod_timeMeasure_le_of_slice hF₂_int
        (intervalIntegrable_const.add (hu_ii.const_mul _)) fun r hr ↦ ?_).trans
        (intervalIntegral_const_add_mul_le (by
          have := sllnGainConst_nonneg (R := R) (M_h := M_h) (M_φ := M_φ) hε hc₀_pos
          positivity) htT hu_ii)
      set s : ℝ≥0 := r.toNNReal
      have hs_pos : 0 < s := Real.toNNReal_pos.mpr hr.1
      have hs_Icc : s ∈ Set.Icc (0 : ℝ≥0) T :=
        ⟨zero_le, (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans htT⟩
      have hXb_s_meas : ∀ m, Measurable (fun ω ↦ Xbar m s ω) := fun m ↦
        ((hXb_sa m s).mono (ℱ.le s)).measurable
      have hgain_s_meas : ∀ i : Fin N, Measurable (fun ω : Ω_Z × Ω_V ↦
          meanFieldGainMeas ε (μ s ω.1) h (φ s ω.1) (Xbar i s ω)) := fun i ↦
        ((hKXb_bi i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_const.prodMk measurable_id)
      let G₁ : Ω_Z × Ω_V → ℝ := fun ω ↦
        if ∀ m : Fin N, ‖Xbar m s ω‖ ≤ R then
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖empGainInf ε (fun m ↦ Xbar m s ω) h i -
              meanFieldGainMeas ε (μ s ω.1) h (φ s ω.1) (Xbar i s ω)‖ ^ 2
        else 0
      have hG₁_bd := lemma_slln_empGain_on_ball_prod (P_Z := P_Z) hε hR hc₀_pos (hc₀ s hs_Icc)
        hXb_s_meas (hindep s hs_Icc) (hlaw s hs_Icc) hMh hh_meas hh_bdd hMφ
        (fun ω_Z ↦ (hφ s hs_Icc ω_Z).1) (fun ω_Z ↦ (hφ s hs_Icc ω_Z).2.1)
        (fun ω_Z ↦ (hφ s hs_Icc ω_Z).2.2) hgain_s_meas
      have hG₁_int : Integrable G₁ P := by
        have hball_set : MeasurableSet {ω : Ω_Z × Ω_V | ∀ m : Fin N, ‖Xbar m s ω‖ ≤ R} := by
          rw [show {ω : Ω_Z × Ω_V | ∀ m : Fin N, ‖Xbar m s ω‖ ≤ R} =
              ⋂ m : Fin N, (fun ω ↦ ‖Xbar m s ω‖) ⁻¹' Set.Iic R by ext ω; simp]
          exact MeasurableSet.iInter fun m ↦ (hXb_s_meas m).norm measurableSet_Iic
        have hm : Measurable G₁ := Measurable.ite hball_set
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            ((measurable_empGainInf_apply ε hXb_s_meas hh_meas i).sub
              (hgain_s_meas i)).norm.pow_const 2)) measurable_const
        set Cg := Kb + ((M_φ + ε * M_h) / ε) * transMeanNormBound ε R c₀
        refine Integrable.of_bound hm.aestronglyMeasurable (Cg ^ 2) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by
          dsimp only [G₁]; split_ifs
          · exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          · exact le_rfl)]
        dsimp only [G₁]; split_ifs with hXb_b
        · refine avg_le_const fun i ↦ ?_
          have h1 := norm_empGainInf_le_of_bound_on_ball hε hXb_b hMh hh_bdd i
          have h2 := norm_meanFieldGainMeas_le_on_ball (μ s ω.1) hε hR hc₀_pos
            (hc₀ s hs_Icc ω.1) hMh hh_meas hh_bdd hMφ (hφ s hs_Icc ω.1).1
            (hφ s hs_Icc ω.1).2.1 (hXb_b i)
          have h3 : ‖empGainInf ε (fun m ↦ Xbar m s ω) h i -
              meanFieldGainMeas ε (μ s ω.1) h (φ s ω.1) (Xbar i s ω)‖ ≤ Cg :=
            (norm_sub_le _ _).trans (add_le_add h1 h2)
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
        · positivity
      have hF₂_slice_ae : ∀ᵐ ω ∂P,
          F₂ (s, ω) ≤ 2 * G₁ ω + 2 * cKBall ε R L_h M_h * supAvg s ω := by
        filter_upwards [hτ_ball] with ω hball
        dsimp only [F₂]; split_ifs with hle
        · have hX_b : ∀ m : Fin N, ‖X m s ω‖ ≤ R := fun m ↦ (hball s hs_pos hle m).1
          have hXb_b : ∀ m : Fin N, ‖Xbar m s ω‖ ≤ R := fun m ↦ (hball s hs_pos hle m).2
          have hsplit_i : ∀ i : Fin N, ‖ΔK i s ω‖ ^ 2 ≤
              2 * ‖empGainInf ε (fun m ↦ Xbar m s ω) h i -
                meanFieldGainMeas ε (μ s ω.1) h (φ s ω.1) (Xbar i s ω)‖ ^ 2 +
              2 * ‖empGainInf ε (fun m ↦ Xbar m s ω) h i -
                empGainInf ε (fun m ↦ X m s ω) h i‖ ^ 2 := fun i ↦ by
            have hrew : ΔK i s ω =
                -(empGainInf ε (fun m ↦ Xbar m s ω) h i -
                  meanFieldGainMeas ε (μ s ω.1) h (φ s ω.1) (Xbar i s ω)) +
                (empGainInf ε (fun m ↦ Xbar m s ω) h i -
                  empGainInf ε (fun m ↦ X m s ω) h i) := by dsimp only [ΔK]; abel
            rw [hrew]
            simpa only [norm_neg] using norm_add_sq_le_two_mul
              (-(empGainInf ε (fun m ↦ Xbar m s ω) h i -
                meanFieldGainMeas ε (μ s ω.1) h (φ s ω.1) (Xbar i s ω)))
              (empGainInf ε (fun m ↦ Xbar m s ω) h i - empGainInf ε (fun m ↦ X m s ω) h i)
          have havg_sum : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖ΔK i s ω‖ ^ 2 ≤
              2 * G₁ ω + 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
                ‖empGainInf ε (fun m ↦ Xbar m s ω) h i -
                  empGainInf ε (fun m ↦ X m s ω) h i‖ ^ 2) := by
            refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsplit_i i)
              (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
            dsimp only [G₁]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hXb_b hc]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
          have hlip := avg_norm_sq_empGainInf_sub_le_on_ball hε hX_b hXb_b hMh hh_bdd hLh hh_lip
          have hnorm_symm : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖X i s ω - Xbar i s ω‖ ^ 2 = avgSq s ω := by
            dsimp only [avgSq, 𝒟τ, 𝒟]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [stoppedProcess_eq_of_le hle, norm_sub_rev]
          rw [hnorm_symm] at hlip
          have hle_sup : avgSq s ω ≤ supAvg s ω :=
            le_csSup (isCompact_Icc.image (havgSq_cont ω)).bddAbove ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
          have hck_nn := cKBall_nonneg (R := R) hε hLh hMh
          have hstep := mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul_of_nonneg_left hle_sup hck_nn)) zero_le_two
          linarith only [havg_sum, hstep]
        · have hG₁_nn : 0 ≤ G₁ ω := by
            dsimp only [G₁]; split_ifs
            · exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            · exact le_rfl
          have hck_nn := cKBall_nonneg (R := R) hε hLh hMh
          have hsup_nn := hsupAvg_nn s ω
          positivity
      have hF₂_s_int : Integrable (fun ω ↦ F₂ (s, ω)) P := by
        have hm : Measurable (fun ω ↦ F₂ (s, ω)) := Measurable.ite
          (measurable_const.prodMk measurable_id hle_meas)
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            (((hΔK_bi i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
              (measurable_const.prodMk measurable_id)).norm.pow_const 2)) measurable_const
        refine ((hG₁_int.const_mul 2).add
            ((hsupAvg_int s).const_mul (2 * cKBall ε R L_h M_h))).mono'
          hm.aestronglyMeasurable (hF₂_slice_ae.mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (by
              dsimp only [F₂]; split_ifs
              · exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              · exact le_rfl)]
            exact hω)
      have hmono_s := integral_mono_ae hF₂_s_int
        ((hG₁_int.const_mul 2).add ((hsupAvg_int s).const_mul (2 * cKBall ε R L_h M_h)))
        hF₂_slice_ae
      simp only [Pi.add_apply] at hmono_s
      rw [integral_add (hG₁_int.const_mul 2) ((hsupAvg_int s).const_mul _),
        integral_const_mul, integral_const_mul] at hmono_s
      have h2 := mul_le_mul_of_nonneg_left hG₁_bd zero_le_two
      rw [← mul_div_assoc] at h2
      exact hmono_s.trans (add_le_add h2 le_rfl)
    have hF₃_bd : ∫ p, F₃ p ∂((timeMeasure t).prod P) ≤
        (2 * M_h ^ 2 / (N : ℝ)) * (T : ℝ) + (2 * L_h ^ 2) * ∫ r in (0 : ℝ)..(t : ℝ), u r := by
      refine (integral_prod_timeMeasure_le_of_slice hF₃_int
        (intervalIntegrable_const.add (hu_ii.const_mul _)) fun r hr ↦ ?_).trans
        (intervalIntegral_const_add_mul_le (by positivity) htT hu_ii)
      set s : ℝ≥0 := r.toNNReal
      have hs_Icc : s ∈ Set.Icc (0 : ℝ≥0) T :=
        ⟨zero_le, (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans htT⟩
      have hXb_s_meas : ∀ m, Measurable (fun ω ↦ Xbar m s ω) := fun m ↦
        ((hXb_sa m s).mono (ℱ.le s)).measurable
      have hX_s_meas : ∀ m, Measurable (fun ω ↦ X m s ω) := fun m ↦
        ((hX_sa m s).mono (ℱ.le s)).measurable
      let G₃ : Ω_Z × Ω_V → ℝ := fun ω ↦
        (empMeanUnif (fun m ↦ Xbar m s ω) h - ∫ y, h y ∂(μ s ω.1)) ^ 2
      have hG₃_bd := lemma_slln_empMeanUnif_prod (P_Z := P_Z) hXb_s_meas (hindep s hs_Icc)
        (hlaw s hs_Icc) hMh hh_meas hh_bdd (hmean_meas s hs_Icc)
      have hG₃_int : Integrable G₃ P := by
        have hm : Measurable G₃ := ((measurable_empMeanUnif hXb_s_meas hh_meas).sub
          ((hmean_meas s hs_Icc).comp measurable_fst)).pow_const 2
        refine Integrable.of_bound hm.aestronglyMeasurable (4 * M_h ^ 2) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := abs_empMeanUnif_le hh_bdd (fun m ↦ Xbar m s ω)
        have h2 := abs_integral_h_le hh_meas hh_bdd (μ := μ s ω.1)
        have h3 : |empMeanUnif (fun m ↦ Xbar m s ω) h - ∫ y, h y ∂(μ s ω.1)| ≤ 2 * M_h :=
          (abs_sub _ _).trans (by linarith only [h1, h2])
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq (by ring)
      have hpt₃ : ∀ ω, F₃ (s, ω) ≤ 2 * G₃ ω + 2 * L_h ^ 2 * supAvg s ω := fun ω ↦ by
        dsimp only [F₃]; split_ifs with hle
        · have hsplit := two_add_sq_le
            (∫ y, h y ∂(μ s ω.1) - empMeanUnif (fun m ↦ Xbar m s ω) h)
            (empMeanUnif (fun m ↦ Xbar m s ω) h - empMeanUnif (fun m ↦ X m s ω) h)
          rw [show (∫ y, h y ∂(μ s ω.1) - empMeanUnif (fun m ↦ Xbar m s ω) h) +
              (empMeanUnif (fun m ↦ Xbar m s ω) h - empMeanUnif (fun m ↦ X m s ω) h) =
              ∫ y, h y ∂(μ s ω.1) - empMeanUnif (fun m ↦ X m s ω) h by ring] at hsplit
          have hsym : (∫ y, h y ∂(μ s ω.1) - empMeanUnif (fun m ↦ Xbar m s ω) h) ^ 2 = G₃ ω := by
            dsimp only [G₃]; ring
          have hlip := sq_empMeanUnif_sub_le hh_lip (fun m ↦ X m s ω) (fun m ↦ Xbar m s ω)
          have havg_eq : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Xbar i s ω - X i s ω‖ ^ 2 = avgSq s ω := by
            dsimp only [avgSq, 𝒟τ, 𝒟]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [stoppedProcess_eq_of_le hle]
          rw [havg_eq] at hlip
          have hle_sup : avgSq s ω ≤ supAvg s ω :=
            le_csSup (isCompact_Icc.image (havgSq_cont ω)).bddAbove ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
          have hstep := mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul_of_nonneg_left hle_sup (sq_nonneg L_h))) zero_le_two
          linarith only [hsplit, hsym, hstep]
        · have hsup_nn := hsupAvg_nn s ω; have hG₃_nn : 0 ≤ G₃ ω := sq_nonneg _; positivity
      have hF₃_s_int : Integrable (fun ω ↦ F₃ (s, ω)) P :=
        ((hG₃_int.const_mul 2).add ((hsupAvg_int s).const_mul (2 * L_h ^ 2))).mono'
          (Measurable.ite (measurable_const.prodMk measurable_id hle_meas)
            ((((hmean_meas s hs_Icc).comp measurable_fst).sub
              (measurable_empMeanUnif hX_s_meas hh_meas)).pow_const 2)
            measurable_const).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (by dsimp only [F₃]; split_ifs <;> positivity)]
            exact hpt₃ ω)
      have hmono_s := integral_mono hF₃_s_int
        ((hG₃_int.const_mul 2).add ((hsupAvg_int s).const_mul (2 * L_h ^ 2))) hpt₃
      simp only [Pi.add_apply] at hmono_s
      rw [integral_add (hG₃_int.const_mul 2) ((hsupAvg_int s).const_mul _),
        integral_const_mul, integral_const_mul] at hmono_s
      have h2 := mul_le_mul_of_nonneg_left hG₃_bd zero_le_two
      rw [← mul_div_assoc] at h2
      exact hmono_s.trans (add_le_add h2 le_rfl)
    have h1 := mul_le_mul_of_nonneg_left hF₁_bd (by positivity : 0 ≤ 6 * (T : ℝ) * α₁ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hF₂_bd (by positivity : 0 ≤ 6 * (T : ℝ) * α₂ ^ 2 + 8)
    have h3 := mul_le_mul_of_nonneg_left hF₃_bd (by positivity : 0 ≤ 6 * (T : ℝ) * α₃ ^ 2)
    have hsum : ∫ ω, supAvg t ω ∂P ≤
        ((6 * (T : ℝ) * α₂ ^ 2 + 8) * ((2 * sllnGainConst ε R c₀ M_h M_φ / (N : ℝ)) * (T : ℝ)) +
          (6 * (T : ℝ) * α₃ ^ 2) * ((2 * M_h ^ 2 / (N : ℝ)) * (T : ℝ))) +
        (6 * (T : ℝ) * α₁ ^ 2 + (6 * (T : ℝ) * α₂ ^ 2 + 8) * (2 * cKBall ε R L_h M_h) +
          (6 * (T : ℝ) * α₃ ^ 2) * (2 * L_h ^ 2)) * ∫ r in (0 : ℝ)..(t : ℝ), u r := by
      linarith only [hint_comb, h1, h2, h3]
    refine hsum.trans_eq ?_
    rw [pocSourceConst_apply, pocGronwallRate_apply]; dsimp only [α₁, α₂, α₃, Kb]; ring
  have hfinal := gronwall_integral_le_of_monotoneOn
    (a := pocSourceConst ε R c₀ (T : ℝ) M_h M_φ / (N : ℝ))
    (b := pocGronwallRate ε R (T : ℝ) L_M L_h M_h) T.coe_nonneg
    (pocGronwallRate_nonneg hε T.coe_nonneg hLh hMh) hu_mono hu_nn
    (fun r hr ↦ by
      have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
      simpa only [hcoe] using hgronwall_step r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  rw [pocBoundConst_apply, mul_div_right_comm]
  simpa only [u, Real.toNNReal_coe, supAvg, avgSq, 𝒟τ, 𝒟, P] using hfinal

/-- **Main Theorem 2 (Trajectorial Propagation of Chaos on Compact Balls)**:
for `N ≥ 1`, `ε > 0`, `R ≥ 0`, `c₀ > 0`, globally Lipschitz `M`, bounded globally Lipschitz `h`,
exact finite-`N` FPF particles `X`, and coupled conditionally i.i.d. mean-field FPF particles `Xbar`
whose conditional law `μ_s(ω_Z)` puts mass at least `c₀` on `B(0, R)` and whose potential `φ_s`
solves the mean-field fixed-point equation, the expected running mean-square particle discrepancy
stopped at `ζ_R^N = compactBallStopTime T R X Xbar` satisfies the `O(N⁻¹)` bound
`pocBoundConst ε R c₀ T L_M L_h M_h M_φ / N`. -/
theorem theorem_propagation_of_chaos [NeZero N]
    {Ω_Z Ω_V : Type*} [MeasurableSpace Ω_Z] [MeasurableSpace Ω_V]
    {P_Z : Measure Ω_Z} {P_V : Measure Ω_V}
    [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_V]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω_Z × Ω_V))}
    {W : ℝ≥0 → Ω_Z × Ω_V → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W (P_Z.prod P_V))
    (hWc : ∀ᵐ ω ∂(P_Z.prod P_V), Continuous (fun t ↦ W t ω))
    {ε R c₀ L_M L_h M_h M_φ : ℝ} {T : ℝ≥0}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hLM : 0 ≤ L_M) (hLh : 0 ≤ L_h) (hMh : 0 ≤ M_h) (hMφ : 0 ≤ M_φ)
    {M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM_lip : ∀ x y, ‖M x - M y‖ ≤ L_M * ‖x - y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_lip : ∀ x y, |h x - h y| ≤ L_h * ‖x - y‖)
    (hh_bdd : ∀ x, |h x| ≤ M_h)
    {μ : ℝ≥0 → Ω_Z → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ s ω_Z, IsProbabilityMeasure (μ s ω_Z)]
    {φ : ℝ≥0 → Ω_Z → EuclideanSpace ℝ (Fin d) → ℝ}
    {S : ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {V : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {X₀ : Fin N → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    {X Xbar : Fin N → ℝ≥0 → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesExactFiniteNFPF hW ε M h S V X₀ X)
    (hXbar : SolvesCoupledMeanFieldFPF hW ε M h μ φ S V X₀ Xbar)
    (hc₀ : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z, c₀ ≤ (μ s ω_Z (Metric.closedBall 0 R)).toReal)
    (hindep : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z,
      iIndepFun (fun m ω_V ↦ Xbar m s (ω_Z, ω_V)) P_V)
    (hlaw : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z m,
      P_V.map (fun ω_V ↦ Xbar m s (ω_Z, ω_V)) = μ s ω_Z)
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, ∀ ω_Z,
      Measurable (φ s ω_Z) ∧ (∀ x, |φ s ω_Z x| ≤ M_φ) ∧
        IsMeanFieldFixedPointMeas ε (μ s ω_Z) h (φ s ω_Z))
    (hmean_meas : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, Measurable (fun ω_Z ↦ ∫ y, h y ∂(μ s ω_Z))) :
    ∫ ω, sSup ((fun s : ℝ≥0 ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖stoppedProcess (fun r ω' ↦ Xbar i r ω' - X i r ω')
          (compactBallStopTime T R X Xbar) s ω‖ ^ 2) '' Set.Icc 0 T)
      ∂(P_Z.prod P_V) ≤
      pocBoundConst ε R c₀ (T : ℝ) L_M L_h M_h M_φ / (N : ℝ) := by
  have hX' := solvesExactFiniteNFPF_iff.mp hX
  have hXb' := solvesCoupledMeanFieldFPF_iff.mp hXbar
  exact theorem_propagation_of_chaos_of_stoppingTime hW hWc hε hR hc₀_pos hLM hLh hMh hMφ hM_lip
    hh_lip hh_bdd hX hXbar hc₀ hindep hlaw hφ hmean_meas
    (isStoppingTime_compactBallStopTime T hX'.1 hX'.2.1 hXb'.1 hXb'.2.1)
    (fun ω ↦ by rw [compactBallStopTime_apply]; exact min_le_left _ _)
    (.of_forall fun ω _ hs_pos hs_le ↦
      norm_le_of_le_ballExitTime (fun i ↦ hX'.2.1 i ω) (fun i ↦ hXb'.2.1 i ω) hs_pos
        (hs_le.trans (by rw [compactBallStopTime_apply]; exact min_le_right _ _)))

end PropagationOfChaos

end
end
end Papers.arxiv_2109_02761
