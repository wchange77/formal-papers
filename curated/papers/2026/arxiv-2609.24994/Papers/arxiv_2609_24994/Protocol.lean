module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Sajani Vithana, Atefeh Gilani,
   Lalitha Sankar, Oliver Kosut, Flavio P. Calmon, "Feedback Coding Enables Inference-Time
   Covert Agentic Communication", arXiv:2609.24994 (v1), https://arxiv.org/abs/2609.24994.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2609_24994.OptimalTransport

import Mathlib.Data.Finset.Sort

/-!
# Posterior Matching, Threshold Decoding, and the Two-Phase BAM Protocol

This module formalizes Section 4.2.1 (*Codebook Generation*, equation (7) and `figure.tex`),
Sections 4.2.3–4.2.4 (*Belief Computation and Encoding* and *Decoding*, equation (12)),
Section 4.3 (*The BAM Protocol*, equation (13)), Appendix D.2 (*Ablation Study on BAM*,
equations (30)–(31)), and Appendix E (*Algorithm Pseudocode and Visualization*,
Algorithms 1 and 2) of Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar, Oliver Kosut,
and Flavio P. Calmon, *"Feedback Coding Enables Inference-Time Covert Agentic Communication"*
(`arXiv:2609.24994v1`).

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `megatheorem` dependencies.

## Main declarations

- **Uniform message prior, canonical MAP decoding, and threshold uniqueness**:
  `uniformMessagePrior`, `isProbDist_uniformMessagePrior`, `uniformMessagePrior_pos`,
  `mapDecode`, `le_mapDecode`, `lt_mapDecode_of_lt`, `unique_gt_of_isProbDist_of_half_le`, and
  `mapDecode_eq_of_gt_threshold`.
- **Posterior-matching codebook generation and dither uniformity**:
  `cumulativeBelief`, `cumulativeBelief_nonneg`, `cumulativeBelief_le_one`,
  `cumulativeBelief_lt_one`, `cumulativeBelief_lt_of_lt`, `pmCodeword`, `coe_pmCodeword_eq_floor`,
  `pmDitherMass`, `sum_mul_pmDitherMass_eq`, and `sum_mul_pmCodeword_prob_eq_inv`.
- **Bayesian belief updates, antipodal confirmation symbols, and NACK attenuation**:
  `posteriorUpdate`, `posteriorUpdate_denom_pos`, `isProbDist_posteriorUpdate`,
  `posteriorUpdate_pos`, `codewordAngle_two_zero`, `codewordAngle_two_one`,
  `not_ack_and_nack_gt`, `nackAttenuate`, `isProbDist_nackAttenuate`, `nackAttenuate_pos`, and
  `nackAttenuate_cand_lt`.
- **Two-phase BAM protocol, marginal preservation, bounded stopping, synchronization, and
  ablation baselines**:
  `BAMCodeSym`, `bamOTStegoSampler`, `bind_bamOTStegoSampler_eq_base`, `BAMProtocol`,
  `BAMProtocol.WellFormed`, `BAMTracker`, `BAMTracker.WellFormed`, `initBAMTracker`,
  `bamSelectSymbol`, `stepBAMTracker`, `runBAMTracker`, `bamDecodeTracker`, `deriveSideInfo`,
  `stepBAMTracker_wellFormed`, `runBAMTracker_wellFormed`, `bamTracker_committed_of_horizon_le`,
  `bamEncoder_tracker_eq_decoder_tracker`, `bamOnePhaseStep`, `bamOnePhaseDecode`, and
  `bamFixedLengthDecode`.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

/-! ### 1. Uniform Message Prior, Deterministic MAP Decoding, and Threshold Uniqueness -/

/-- Uniform initial belief `1 / |M|` over a finite message space `M`. -/
noncomputable def uniformMessagePrior (M : Type*) [Fintype M] : M → ℝ :=
  fun _ ↦ 1 / (Fintype.card M : ℝ)

/-- Unapplied definitional unfolding of `uniformMessagePrior`. -/
theorem uniformMessagePrior_def (M : Type*) [Fintype M] :
    uniformMessagePrior M = fun _ ↦ 1 / (Fintype.card M : ℝ) := by rfl

/-- Pointwise evaluation of `uniformMessagePrior`. -/
@[simp] theorem uniformMessagePrior_apply (M : Type*) [Fintype M] (m : M) :
    uniformMessagePrior M m = 1 / (Fintype.card M : ℝ) := by rfl

/-- Every message has strictly positive uniform prior probability when `M` is nonempty. -/
theorem uniformMessagePrior_pos {M : Type*} [Fintype M] [Nonempty M] (m : M) :
    0 < uniformMessagePrior M m := by
  rw [uniformMessagePrior_apply]; exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)

/-- The uniform message prior on a nonempty finite type is a valid probability distribution. -/
theorem isProbDist_uniformMessagePrior (M : Type*) [Fintype M] [Nonempty M] :
    ProbabilityTheory.IsProbDist (uniformMessagePrior M) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun m ↦ (uniformMessagePrior_pos m).le, ?_⟩
  simp only [uniformMessagePrior_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Every real-valued belief on a nonempty finite message space attains its global maximum. -/
private theorem filter_forall_le_nonempty {M : Type*} [Fintype M] [Nonempty M] (π : M → ℝ) :
    (Finset.univ.filter (fun m : M ↦ ∀ m', π m' ≤ π m)).Nonempty := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ π Finset.univ_nonempty
  exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun m' ↦ hm m' (Finset.mem_univ m')⟩⟩

/-- Canonical deterministic maximum a posteriori (MAP) decoder returning the least message in
`LinearOrder M` that maximizes `π`. -/
noncomputable def mapDecode {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    (π : M → ℝ) : M :=
  (Finset.univ.filter (fun m : M ↦ ∀ m', π m' ≤ π m)).min' (filter_forall_le_nonempty π)

/-- `mapDecode π` equals the least element of the nonempty subset of global maximizers of `π`. -/
theorem mapDecode_eq_min' {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M] (π : M → ℝ)
    (h : (Finset.univ.filter (fun m : M ↦ ∀ m', π m' ≤ π m)).Nonempty) :
    mapDecode π = (Finset.univ.filter (fun m : M ↦ ∀ m', π m' ≤ π m)).min' h := by rfl

/-- The MAP estimate maximizes `π` over all candidate messages. -/
theorem le_mapDecode {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M] (π : M → ℝ) (m' : M) :
    π m' ≤ π (mapDecode π) := by
  rw [mapDecode_eq_min' π (filter_forall_le_nonempty π)]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (filter_forall_le_nonempty π))).2 m'

/-- Any global maximizer of `π` is greater than or equal to `mapDecode π` in `LinearOrder M`. -/
theorem mapDecode_le_of_forall_le {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {π : M → ℝ} {m : M} (hm : ∀ m', π m' ≤ π m) : mapDecode π ≤ m := by
  rw [mapDecode_eq_min' π (filter_forall_le_nonempty π)]
  exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)

/-- Every message strictly preceding `mapDecode π` has strictly smaller belief value. -/
theorem lt_mapDecode_of_lt {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {π : M → ℝ} {m' : M} (h : m' < mapDecode π) : π m' < π (mapDecode π) := by
  by_contra hnot
  have hge : π (mapDecode π) ≤ π m' := le_of_not_gt hnot
  exact not_le_of_gt h (mapDecode_le_of_forall_le fun m'' ↦ (le_mapDecode π m'').trans hge)

/-- **Threshold Uniqueness**: under any probability distribution `π` and threshold `γ ≥ 1 / 2`,
at most one message can strictly exceed `γ`. -/
theorem unique_gt_of_isProbDist_of_half_le {M : Type*} [Fintype M]
    {π : M → ℝ} {γ : ℝ} {m₁ m₂ : M}
    (hπ : ProbabilityTheory.IsProbDist π) (hγ : 1 / 2 ≤ γ)
    (hm₁ : γ < π m₁) (hm₂ : γ < π m₂) : m₁ = m₂ := by
  classical
  by_contra hne
  have hpair : ∑ m ∈ ({m₁, m₂} : Finset M), π m ≤ ∑ m : M, π m :=
    Finset.sum_le_univ_sum_of_nonneg hπ.nonneg
  rw [Finset.sum_pair hne, hπ.sum_eq_one] at hpair; linarith

/-- If `γ < π m` for `γ ≥ 1 / 2` under `π`, `mapDecode π` uniquely selects `m`. -/
theorem mapDecode_eq_of_gt_threshold {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {π : M → ℝ} {γ : ℝ} {m : M}
    (hπ : ProbabilityTheory.IsProbDist π) (hγ : 1 / 2 ≤ γ) (hm : γ < π m) :
    mapDecode π = m :=
  unique_gt_of_isProbDist_of_half_le hπ hγ (hm.trans_le (le_mapDecode π m)) hm

/-! ### 2. Posterior-Matching Codebook Generation and Uniformity -/

/-- Continuous cumulative belief statistic `V(m) = ∑_{m' < m} π(m') + R · π(m)`. -/
noncomputable def cumulativeBelief {M : Type*} [Fintype M] [LinearOrder M]
    (π : M → ℝ) (R : ℝ) (m : M) : ℝ :=
  (∑ m' ∈ Finset.univ.filter (· < m), π m') + R * π m

/-- Unapplied definitional unfolding of `cumulativeBelief`. -/
theorem cumulativeBelief_def {M : Type*} [Fintype M] [LinearOrder M] (π : M → ℝ) (R : ℝ) :
    cumulativeBelief π R = fun m ↦ (∑ m' ∈ Finset.univ.filter (· < m), π m') + R * π m := by rfl

/-- Pointwise evaluation of `cumulativeBelief`. -/
@[simp] theorem cumulativeBelief_apply {M : Type*} [Fintype M] [LinearOrder M]
    (π : M → ℝ) (R : ℝ) (m : M) :
    cumulativeBelief π R m = (∑ m' ∈ Finset.univ.filter (· < m), π m') + R * π m := by rfl

private theorem sum_lt_add_self_le_sum_univ {M : Type*} [Fintype M] [LinearOrder M]
    {π : M → ℝ} (hπ : ∀ m', 0 ≤ π m') (m : M) :
    (∑ m' ∈ Finset.univ.filter (· < m), π m') + π m ≤ ∑ m' : M, π m' := by
  have hnotmem : m ∉ Finset.univ.filter (· < m) := by simp
  have hins : (∑ m' ∈ Finset.univ.filter (· < m), π m') + π m =
      ∑ m' ∈ insert m (Finset.univ.filter (· < m)), π m' := by
    rw [Finset.sum_insert hnotmem, add_comm]
  rw [hins]; exact Finset.sum_le_univ_sum_of_nonneg hπ

/-- Cumulative belief is nonnegative for nonnegative belief weights and nonnegative dither. -/
theorem cumulativeBelief_nonneg {M : Type*} [Fintype M] [LinearOrder M]
    {π : M → ℝ} {R : ℝ} (hπ : ∀ m', 0 ≤ π m') (hR : 0 ≤ R) (m : M) :
    0 ≤ cumulativeBelief π R m := by
  rw [cumulativeBelief_apply]
  exact add_nonneg (Finset.sum_nonneg fun m' _ ↦ hπ m') (mul_nonneg hR (hπ m))

/-- Cumulative belief never exceeds `1` when `π` is a probability distribution and `R ≤ 1`. -/
theorem cumulativeBelief_le_one {M : Type*} [Fintype M] [LinearOrder M]
    {π : M → ℝ} {R : ℝ} (hπ : ProbabilityTheory.IsProbDist π) (hR : R ≤ 1) (m : M) :
    cumulativeBelief π R m ≤ 1 := by
  rw [cumulativeBelief_apply]
  have hmul : R * π m ≤ π m := by simpa using mul_le_mul_of_nonneg_right hR (hπ.nonneg m)
  have hsum := sum_lt_add_self_le_sum_univ hπ.nonneg m
  rw [hπ.sum_eq_one] at hsum; linarith

/-- Cumulative belief is strictly less than `1` when `π` is a probability distribution,
`0 < π m`, and `R < 1`. -/
theorem cumulativeBelief_lt_one {M : Type*} [Fintype M] [LinearOrder M]
    {π : M → ℝ} {R : ℝ} {m : M}
    (hπ : ProbabilityTheory.IsProbDist π) (hm : 0 < π m) (hR : R < 1) :
    cumulativeBelief π R m < 1 := by
  rw [cumulativeBelief_apply]
  have hmul : R * π m < π m := by simpa using mul_lt_mul_of_pos_right hR hm
  have hsum := sum_lt_add_self_le_sum_univ hπ.nonneg m
  rw [hπ.sum_eq_one] at hsum; linarith

/-- Sub-intervals assigned to distinct messages `m₁ < m₂` are strictly ordered and disjoint for
`R₁ < 1` and `0 ≤ R₂` whenever `0 < π m₁`. -/
theorem cumulativeBelief_lt_of_lt {M : Type*} [Fintype M] [LinearOrder M]
    {π : M → ℝ} {R₁ R₂ : ℝ} {m₁ m₂ : M}
    (hm : m₁ < m₂) (hπ : ∀ m', 0 ≤ π m') (hm₁ : 0 < π m₁) (hR₁ : R₁ < 1) (hR₂ : 0 ≤ R₂) :
    cumulativeBelief π R₁ m₁ < cumulativeBelief π R₂ m₂ := by
  rw [cumulativeBelief_apply, cumulativeBelief_apply]
  have hnotmem : m₁ ∉ Finset.univ.filter (· < m₁) := by simp
  have hsub : insert m₁ (Finset.univ.filter (· < m₁)) ⊆ Finset.univ.filter (· < m₂) := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_filter] at hx; rw [Finset.mem_filter]
    rcases hx with rfl | ⟨_, hxm₁⟩
    · exact ⟨Finset.mem_univ _, hm⟩
    · exact ⟨Finset.mem_univ _, hxm₁.trans hm⟩
  have hsum : (∑ m' ∈ Finset.univ.filter (· < m₁), π m') + π m₁ ≤
      ∑ m' ∈ Finset.univ.filter (· < m₂), π m' := by
    rw [← add_comm (π m₁), ← Finset.sum_insert hnotmem]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hπ x
  have hmul₁ : R₁ * π m₁ < π m₁ := by simpa using mul_lt_mul_of_pos_right hR₁ hm₁
  have hmul₂ : 0 ≤ R₂ * π m₂ := mul_nonneg hR₂ (hπ m₂)
  linarith

/-- Posterior-matching `p`-ary codeword symbol `u = ⌊p · V(m)⌋` clamped to `Fin p`. -/
noncomputable def pmCodeword {M : Type*} [Fintype M] [LinearOrder M] {p : ℕ} (hp : 0 < p)
    (π : M → ℝ) (R : ℝ) (m : M) : Fin p :=
  ⟨min ⌊(p : ℝ) * cumulativeBelief π R m⌋₊ (p - 1), by omega⟩

/-- Unapplied definitional unfolding of `pmCodeword`. -/
theorem pmCodeword_def {M : Type*} [Fintype M] [LinearOrder M] {p : ℕ} (hp : 0 < p)
    (π : M → ℝ) (R : ℝ) : pmCodeword hp π R =
      fun m ↦ ⟨min ⌊(p : ℝ) * cumulativeBelief π R m⌋₊ (p - 1), by omega⟩ := by rfl

/-- Pointwise evaluation of `pmCodeword`. -/
@[simp] theorem pmCodeword_apply {M : Type*} [Fintype M] [LinearOrder M] {p : ℕ} (hp : 0 < p)
    (π : M → ℝ) (R : ℝ) (m : M) :
    pmCodeword hp π R m = ⟨min ⌊(p : ℝ) * cumulativeBelief π R m⌋₊ (p - 1), by omega⟩ := by rfl

/-- For dither `R ∈ [0, 1)` and `0 < π m`, `pmCodeword` equals `⌊p · cumulativeBelief π R m⌋₊`. -/
theorem coe_pmCodeword_eq_floor {M : Type*} [Fintype M] [LinearOrder M] {p : ℕ} (hp : 0 < p)
    {π : M → ℝ} {R : ℝ} {m : M}
    (hπ : ProbabilityTheory.IsProbDist π) (hm : 0 < π m) (hR₀ : 0 ≤ R) (hR₁ : R < 1) :
    (pmCodeword hp π R m : ℕ) = ⌊(p : ℝ) * cumulativeBelief π R m⌋₊ := by
  rw [pmCodeword_apply]
  change min ⌊(p : ℝ) * cumulativeBelief π R m⌋₊ (p - 1) = ⌊(p : ℝ) * cumulativeBelief π R m⌋₊
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hnonneg : 0 ≤ (p : ℝ) * cumulativeBelief π R m :=
    mul_nonneg hp_pos.le (cumulativeBelief_nonneg hπ.nonneg hR₀ m)
  have hlt : ⌊(p : ℝ) * cumulativeBelief π R m⌋₊ < p := by
    rw [Nat.floor_lt hnonneg]
    simpa using mul_lt_mul_of_pos_left (cumulativeBelief_lt_one hπ hm hR₁) hp_pos
  exact Nat.min_eq_left (by omega)

/-- Conditional Lebesgue measure of dither `r ∈ [0, 1]` with `cumulativeBelief π r m ≤ v`. -/
noncomputable def pmDitherMass {M : Type*} [Fintype M] [LinearOrder M]
    (π : M → ℝ) (v : ℝ) (m : M) : ℝ :=
  ∫ r in (0 : ℝ)..1, Set.indicator {r : ℝ | cumulativeBelief π r m ≤ v} 1 r

/-- Unapplied definitional unfolding of `pmDitherMass`. -/
theorem pmDitherMass_def {M : Type*} [Fintype M] [LinearOrder M] (π : M → ℝ) (v : ℝ) :
    pmDitherMass π v = fun m ↦
      ∫ r in (0 : ℝ)..1, Set.indicator {r : ℝ | cumulativeBelief π r m ≤ v} 1 r := by rfl

/-- Pointwise evaluation of `pmDitherMass`. -/
@[simp] theorem pmDitherMass_apply {M : Type*} [Fintype M] [LinearOrder M]
    (π : M → ℝ) (v : ℝ) (m : M) : pmDitherMass π v m =
      ∫ r in (0 : ℝ)..1, Set.indicator {r : ℝ | cumulativeBelief π r m ≤ v} 1 r := by rfl

private theorem intervalIntegrable_indicator_Iic (a : ℝ) :
    IntervalIntegrable (Set.indicator (Set.Iic a) (1 : ℝ → ℝ)) volume 0 1 := by
  by_cases ha0 : a ≤ 0
  · exact (intervalIntegrable_const (c := (0 : ℝ))).congr fun r hr ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hr
      exact (Set.indicator_of_notMem
        (mt Set.mem_Iic.mp (not_le.mpr (ha0.trans_lt hr.1))) (1 : ℝ → ℝ)).symm
  · push Not at ha0
    by_cases ha1 : 1 ≤ a
    · exact (intervalIntegrable_const (c := (1 : ℝ))).congr fun r hr ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hr
        exact (Set.indicator_of_mem (Set.mem_Iic.mpr (hr.2.trans ha1)) (1 : ℝ → ℝ)).symm
    · push Not at ha1
      have hl : IntervalIntegrable (Set.indicator (Set.Iic a) (1 : ℝ → ℝ)) volume 0 a :=
        (intervalIntegrable_const (c := (1 : ℝ))).congr fun r hr ↦ by
          rw [Set.uIoc_of_le ha0.le] at hr
          exact (Set.indicator_of_mem (Set.mem_Iic.mpr hr.2) (1 : ℝ → ℝ)).symm
      have hr : IntervalIntegrable (Set.indicator (Set.Iic a) (1 : ℝ → ℝ)) volume a 1 :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr fun r hr ↦ by
          rw [Set.uIoc_of_le ha1.le] at hr
          exact (Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le.mpr hr.1)) (1 : ℝ → ℝ)).symm
      exact hl.trans hr

private theorem integral_indicator_Iic_zero_one (a : ℝ) :
    (∫ r in (0 : ℝ)..1, Set.indicator (Set.Iic a) (1 : ℝ → ℝ) r) = min (max a 0) 1 := by
  by_cases ha0 : a ≤ 0
  · rw [max_eq_right ha0, min_eq_left zero_le_one]
    have hc : (∫ r in (0 : ℝ)..1, Set.indicator (Set.Iic a) (1 : ℝ → ℝ) r) =
        ∫ r in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hr
      exact Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le.mpr (ha0.trans_lt hr.1))) _
    rw [hc, intervalIntegral.integral_zero]
  · push Not at ha0
    by_cases ha1 : 1 ≤ a
    · rw [max_eq_left ha0.le, min_eq_right ha1]
      have hc : (∫ r in (0 : ℝ)..1, Set.indicator (Set.Iic a) (1 : ℝ → ℝ) r) =
          ∫ r in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
        rw [Set.uIoc_of_le zero_le_one] at hr
        exact Set.indicator_of_mem (Set.mem_Iic.mpr (hr.2.trans ha1)) _
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
    · push Not at ha1
      rw [max_eq_left ha0.le, min_eq_left ha1.le]
      have heq_l : ∀ r ∈ Set.uIoc (0 : ℝ) a,
          Set.indicator (Set.Iic a) (1 : ℝ → ℝ) r = (1 : ℝ) := fun r hr ↦ by
        rw [Set.uIoc_of_le ha0.le] at hr; exact Set.indicator_of_mem (Set.mem_Iic.mpr hr.2) _
      have heq_r : ∀ r ∈ Set.uIoc a (1 : ℝ),
          Set.indicator (Set.Iic a) (1 : ℝ → ℝ) r = (0 : ℝ) := fun r hr ↦ by
        rw [Set.uIoc_of_le ha1.le] at hr
        exact Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le.mpr hr.1)) _
      have hint_l : IntervalIntegrable (Set.indicator (Set.Iic a) (1 : ℝ → ℝ)) volume 0 a :=
        (intervalIntegrable_const (c := (1 : ℝ))).congr fun r hr ↦ (heq_l r hr).symm
      have hint_r : IntervalIntegrable (Set.indicator (Set.Iic a) (1 : ℝ → ℝ)) volume a 1 :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr fun r hr ↦ (heq_r r hr).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
      have hc_l : (∫ r in (0 : ℝ)..a, Set.indicator (Set.Iic a) (1 : ℝ → ℝ) r) =
          ∫ r in (0 : ℝ)..a, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq_l)
      have hc_r : (∫ r in a..(1 : ℝ), Set.indicator (Set.Iic a) (1 : ℝ → ℝ) r) =
          ∫ r in a..(1 : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq_r)
      rw [hc_l, hc_r, intervalIntegral.integral_const, intervalIntegral.integral_zero,
        smul_eq_mul]; ring

private theorem setOf_cumulativeBelief_le {M : Type*} [Fintype M] [LinearOrder M]
    {π : M → ℝ} {m : M} (hpos : 0 < π m) (v : ℝ) :
    {r : ℝ | cumulativeBelief π r m ≤ v} =
      Set.Iic ((v - ∑ m' ∈ Finset.univ.filter (· < m), π m') / π m) := by
  ext r
  change cumulativeBelief π r m ≤ v ↔ r ≤ (v - ∑ m' ∈ Finset.univ.filter (· < m), π m') / π m
  rw [cumulativeBelief_apply, le_div_iff₀ hpos]; constructor <;> intro h <;> linarith

private theorem mul_pmDitherMass_eq_min_sub {M : Type*} [Fintype M] [LinearOrder M]
    {π : M → ℝ} (hπ : ∀ m', 0 ≤ π m') (v : ℝ) (m : M) :
    π m * pmDitherMass π v m =
      min v ((∑ m' ∈ Finset.univ.filter (· < m), π m') + π m) -
        min v (∑ m' ∈ Finset.univ.filter (· < m), π m') := by
  set L : ℝ := ∑ m' ∈ Finset.univ.filter (· < m), π m'
  rcases eq_or_lt_of_le (hπ m) with hzero | hpos
  · rw [← hzero, zero_mul, add_zero, sub_self]
  · rw [pmDitherMass_apply, setOf_cumulativeBelief_le hpos v, integral_indicator_Iic_zero_one]
    rw [mul_min_of_nonneg (max ((v - L) / π m) 0) 1 hpos.le,
      mul_max_of_nonneg ((v - L) / π m) 0 hpos.le, mul_div_cancel₀ _ hpos.ne', mul_zero, mul_one]
    rcases le_total v L with hvL | hLv
    · rw [max_eq_right (by linarith : v - L ≤ 0), min_eq_left hpos.le,
        min_eq_left (hvL.trans (by linarith)), min_eq_left hvL, sub_self]
    · rw [max_eq_left (by linarith : 0 ≤ v - L), min_eq_right hLv]
      rcases le_total v (L + π m) with hvLP | hLPv
      · rw [min_eq_left (by linarith : v - L ≤ π m), min_eq_left hvLP]
      · rw [min_eq_right (by linarith : π m ≤ v - L), min_eq_right hLPv]; ring

/-- **Continuous CDF Uniformity of Posterior Matching**: under any message distribution `π` and
uniform dither `R ∈ [0, 1]`, the marginal cumulative belief `V(M)` has exact uniform CDF `v` at
every `v ∈ [0, 1]`. -/
theorem sum_mul_pmDitherMass_eq {M : Type*} [Fintype M] [LinearOrder M]
    {π : M → ℝ} (hπ : ProbabilityTheory.IsProbDist π) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∑ m : M, π m * pmDitherMass π v m = v := by
  let N : ℕ := Fintype.card M
  let e₀ : Fin N ≃o ↥(Finset.univ : Finset M) :=
    (Finset.univ : Finset M).orderIsoOfFin Finset.card_univ
  let e : Fin N ≃o M :=
    { toFun := fun i ↦ (e₀ i).1, invFun := fun m ↦ e₀.symm ⟨m, Finset.mem_univ m⟩,
      left_inv := fun i ↦ by simp, right_inv := fun m ↦ by simp,
      map_rel_iff' := by intro i j; exact e₀.le_iff_le }
  let L : ℕ → ℝ := fun k ↦
    ∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < k), π (e j)
  rw [(Fintype.sum_equiv e.toEquiv (fun i ↦ π (e i) * pmDitherMass π v (e i))
    (fun m ↦ π m * pmDitherMass π v m) fun _ ↦ rfl).symm]
  have hL_filter : ∀ i : Fin N, (∑ m' ∈ Finset.univ.filter (· < e i), π m') = L i.1 := fun i ↦ by
    symm
    refine Finset.sum_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ fun _ _ ↦ rfl
    · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, e.lt_iff_lt.mpr hj.2⟩
    · intro m' hm'; rw [Finset.mem_filter] at hm'
      exact ⟨e.symm m', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        e.lt_iff_lt.mp (by simpa using hm'.2)⟩, e.apply_symm_apply m'⟩
  have hL_succ : ∀ i : Fin N, L (i.1 + 1) = L i.1 + π (e i) := fun i ↦ by
    have hfilt : (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < i.1 + 1) =
        insert i ((Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < i.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : i ∉ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < i.1) := by
      simp
    change (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < i.1 + 1),
      π (e j)) = L i.1 + π (e i)
    rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  have hterm : ∀ i : Fin N,
      π (e i) * pmDitherMass π v (e i) = min v (L (i.1 + 1)) - min v (L i.1) := fun i ↦ by
    rw [mul_pmDitherMass_eq_min_sub hπ.nonneg v (e i), hL_filter i, hL_succ i]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ min v (L (k + 1)) - min v (L k)) N,
    Finset.sum_range_sub (fun k ↦ min v (L k)) N]
  have hL0 : L 0 = 0 := by
    change (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < 0), π (e j)) = 0
    simp
  have hLN : L N = 1 := by
    have huniv : (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < N) = Finset.univ := by
      ext j; simp
    change (∑ j ∈ (Finset.univ : Finset (Fin N)).filter (fun j : Fin N ↦ j.1 < N), π (e j)) = 1
    rw [huniv, Fintype.sum_equiv e.toEquiv (fun j ↦ π (e j)) π fun _ ↦ rfl]; exact hπ.sum_eq_one
  rw [hLN, hL0, min_eq_left hv.2, min_eq_right hv.1, sub_zero]

/-- **Discrete Codeword Uniformity of Posterior Matching**: under any message distribution `π` and
uniform dither `R ∈ [0, 1)`, each `p`-ary codeword symbol `u : Fin p` is emitted with exact
marginal probability `1 / p`. -/
theorem sum_mul_pmCodeword_prob_eq_inv {M : Type*} [Fintype M] [LinearOrder M]
    {p : ℕ} (hp : 0 < p) {π : M → ℝ} (hπ : ProbabilityTheory.IsProbDist π) (u : Fin p) :
    ∑ m : M, π m *
      (∫ r in (0 : ℝ)..1, Set.indicator {r : ℝ | r < 1 ∧ pmCodeword hp π r m = u} 1 r) =
      1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let v₁ : ℝ := ((u : ℕ) : ℝ) / (p : ℝ)
  let v₂ : ℝ := (((u : ℕ) : ℝ) + 1) / (p : ℝ)
  have hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hp_pos.le, (div_le_one hp_pos).mpr (Nat.cast_le.mpr u.2.le)⟩
  have hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) hp_pos.le,
      (div_le_one hp_pos).mpr (by exact_mod_cast (u.2 : (u : ℕ) + 1 ≤ p))⟩
  have hv12 : v₁ < v₂ := div_lt_div_of_pos_right (by linarith) hp_pos
  have hterm : ∀ m : M,
      π m * (∫ r in (0 : ℝ)..1, Set.indicator {r : ℝ | r < 1 ∧ pmCodeword hp π r m = u} 1 r) =
        π m * pmDitherMass π v₂ m - π m * pmDitherMass π v₁ m := fun m ↦ by
    rcases eq_or_lt_of_le (hπ.nonneg m) with hzero | hpos
    · rw [← hzero, zero_mul, zero_mul, zero_mul, sub_self]
    · rw [← mul_sub]; congr 1
      let L : ℝ := ∑ m' ∈ Finset.univ.filter (· < m), π m'
      let r₁ : ℝ := (v₁ - L) / π m
      let r₂ : ℝ := (v₂ - L) / π m
      have hint₂ : IntervalIntegrable
          (Set.indicator {r : ℝ | cumulativeBelief π r m ≤ v₂} (1 : ℝ → ℝ)) volume 0 1 := by
        rw [setOf_cumulativeBelief_le hpos v₂]; exact intervalIntegrable_indicator_Iic r₂
      have hint₁ : IntervalIntegrable
          (Set.indicator {r : ℝ | cumulativeBelief π r m ≤ v₁} (1 : ℝ → ℝ)) volume 0 1 := by
        rw [setOf_cumulativeBelief_le hpos v₁]; exact intervalIntegrable_indicator_Iic r₁
      rw [pmDitherMass_apply, pmDitherMass_apply, ← intervalIntegral.integral_sub hint₂ hint₁]
      refine intervalIntegral.integral_congr_ae ?_
      have hfin : ({1, r₁, r₂} : Set ℝ).Finite :=
        (Set.finite_singleton r₂).insert r₁ |>.insert 1
      have hae : ∀ᵐ r ∂volume, r ∉ ({1, r₁, r₂} : Set ℝ) := by
        rw [ae_iff]; exact measure_mono_null (fun r hr ↦ not_not.mp hr) (hfin.measure_zero volume)
      filter_upwards [hae] with r hrnot hrIoc
      rw [Set.uIoc_of_le zero_le_one] at hrIoc
      have hr_lt_one : r < 1 := lt_of_le_of_ne hrIoc.2 fun h1 ↦ hrnot (by simp [h1])
      have hcb_ne_v₁ : cumulativeBelief π r m ≠ v₁ := fun heq ↦ hrnot <| by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; right; left; dsimp [r₁]
        rw [← heq, cumulativeBelief_apply]
        change r = (L + r * π m - L) / π m; field_simp [hpos.ne']; ring
      have hcb_ne_v₂ : cumulativeBelief π r m ≠ v₂ := fun heq ↦ hrnot <| by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; right; right; dsimp [r₂]
        rw [← heq, cumulativeBelief_apply]
        change r = (L + r * π m - L) / π m; field_simp [hpos.ne']; ring
      have hcode_iff : pmCodeword hp π r m = u ↔
          v₁ ≤ cumulativeBelief π r m ∧ cumulativeBelief π r m < v₂ := by
        have hnn := mul_nonneg hp_pos.le (cumulativeBelief_nonneg hπ.nonneg hrIoc.1.le m)
        rw [Fin.ext_iff, coe_pmCodeword_eq_floor hp hπ hpos hrIoc.1.le hr_lt_one,
          Nat.floor_eq_iff hnn]
        dsimp [v₁, v₂]; rw [div_le_iff₀ hp_pos, lt_div_iff₀ hp_pos]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hc₁ : cumulativeBelief π r m ≤ v₁
      · have hc₂ : cumulativeBelief π r m ≤ v₂ := ((lt_of_le_of_ne hc₁ hcb_ne_v₁).trans hv12).le
        have hnotu : ¬ (r < 1 ∧ pmCodeword hp π r m = u) := by
          rw [hcode_iff]; intro ⟨_, hge, _⟩; linarith [lt_of_le_of_ne hc₁ hcb_ne_v₁]
        rw [Set.indicator_of_notMem hnotu, Set.indicator_of_mem hc₂, Set.indicator_of_mem hc₁]
        simp
      · push Not at hc₁
        by_cases hc₂ : cumulativeBelief π r m ≤ v₂
        · have hu_mem : r < 1 ∧ pmCodeword hp π r m = u :=
            ⟨hr_lt_one, hcode_iff.mpr ⟨hc₁.le, lt_of_le_of_ne hc₂ hcb_ne_v₂⟩⟩
          rw [Set.indicator_of_mem hu_mem, Set.indicator_of_mem hc₂,
            Set.indicator_of_notMem (not_le.mpr hc₁)]; simp
        · push Not at hc₂
          have hnotu : ¬ (r < 1 ∧ pmCodeword hp π r m = u) := by
            rw [hcode_iff]; intro ⟨_, _, hlt₂⟩; linarith
          rw [Set.indicator_of_notMem hnotu, Set.indicator_of_notMem (not_le.mpr hc₂),
            Set.indicator_of_notMem (not_le.mpr hc₁)]; simp
  simp_rw [hterm, Finset.sum_sub_distrib, sum_mul_pmDitherMass_eq hπ hv₂,
    sum_mul_pmDitherMass_eq hπ hv₁]
  dsimp [v₁, v₂]; field_simp [hp_pos.ne']; ring

/-! ### 3. Bayesian Belief Update, Antipodal Confirmation, and NACK Attenuation -/

/-- Normalized Bayesian posterior belief update `π'(m) = π(m) · lik(m) / ∑_j π(j) · lik(j)`. -/
noncomputable def posteriorUpdate {M : Type*} [Fintype M] (π lik : M → ℝ) (m : M) : ℝ :=
  (π m * lik m) / ∑ j : M, π j * lik j

/-- Unapplied definitional unfolding of `posteriorUpdate`. -/
theorem posteriorUpdate_def {M : Type*} [Fintype M] (π lik : M → ℝ) :
    posteriorUpdate π lik = fun m ↦ (π m * lik m) / ∑ j : M, π j * lik j := by rfl

/-- Pointwise evaluation of `posteriorUpdate`. -/
@[simp] theorem posteriorUpdate_apply {M : Type*} [Fintype M] (π lik : M → ℝ) (m : M) :
    posteriorUpdate π lik m = (π m * lik m) / ∑ j : M, π j * lik j := by rfl

/-- The normalization denominator of `posteriorUpdate` is strictly positive whenever `π` is a
probability distribution and all likelihood scores are strictly positive. -/
theorem posteriorUpdate_denom_pos {M : Type*} [Fintype M] {π lik : M → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (hlik : ∀ j, 0 < lik j) :
    0 < ∑ j : M, π j * lik j := by
  obtain ⟨j₀, hj₀⟩ := hπ.exists_pos
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hπ.nonneg j) (hlik j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hlik j₀)⟩

/-- `posteriorUpdate` preserves `IsProbDist` under strictly positive likelihoods. -/
theorem isProbDist_posteriorUpdate {M : Type*} [Fintype M] {π lik : M → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (hlik : ∀ j, 0 < lik j) :
    ProbabilityTheory.IsProbDist (posteriorUpdate π lik) := by
  have hden : 0 < ∑ j : M, π j * lik j := posteriorUpdate_denom_pos hπ hlik
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun m ↦ div_nonneg (mul_nonneg (hπ.nonneg m) (hlik m).le) hden.le, ?_⟩
  simp_rw [posteriorUpdate_apply, ← Finset.sum_div]; exact div_self hden.ne'

/-- `posteriorUpdate` preserves strict positivity on every message with `0 < π m` under strictly
positive likelihoods. -/
theorem posteriorUpdate_pos {M : Type*} [Fintype M] {π lik : M → ℝ} {m : M}
    (hπ : ProbabilityTheory.IsProbDist π) (hlik : ∀ j, 0 < lik j) (hm : 0 < π m) :
    0 < posteriorUpdate π lik m := by
  rw [posteriorUpdate_apply]
  exact div_pos (mul_pos hm (hlik m)) (posteriorUpdate_denom_pos hπ hlik)

/-- Binary confirmation symbol `u_ACK = 0` embeds at circular angle `0`. -/
theorem codewordAngle_two_zero : codewordAngle 2 0 0 = (0 : CircleAngle) := by
  rw [codewordAngle_apply]; simp

/-- Binary confirmation symbol `u_NACK = 1` embeds at antipodal circular angle `π`. -/
theorem codewordAngle_two_one : codewordAngle 2 0 1 = (↑Real.pi : CircleAngle) := by
  rw [codewordAngle_apply]; congr 1; norm_num

/-- **Confirmation Threshold Mutual Exclusivity**: for any binary confirmation posterior `cb` on
`Fin 2` and thresholds `γACK, γNACK ≥ 1 / 2`, acceptance (`γACK < cb 0`) and rejection
(`γNACK < cb 1`) cannot occur simultaneously. -/
theorem not_ack_and_nack_gt {cb : Fin 2 → ℝ} {γACK γNACK : ℝ}
    (hcb : ProbabilityTheory.IsProbDist cb) (hACK : 1 / 2 ≤ γACK) (hNACK : 1 / 2 ≤ γNACK) :
    ¬ (γACK < cb 0 ∧ γNACK < cb 1) := by
  rintro ⟨h0, h1⟩
  have hsum : cb 0 + cb 1 = 1 := by simpa [Fin.sum_univ_two] using hcb.sum_eq_one
  linarith

/-- Post-NACK message belief attenuation multiplying the rejected candidate's mass by
`(1 - γNACK) / γNACK` and renormalizing over `M`. -/
noncomputable def nackAttenuate {M : Type*} [Fintype M] [DecidableEq M]
    (γNACK : ℝ) (cand : M) (π : M → ℝ) (m : M) : ℝ :=
  posteriorUpdate π (fun j ↦ if j = cand then (1 - γNACK) / γNACK else 1) m

/-- Unapplied definitional unfolding of `nackAttenuate`. -/
theorem nackAttenuate_def {M : Type*} [Fintype M] [DecidableEq M]
    (γNACK : ℝ) (cand : M) (π : M → ℝ) :
    nackAttenuate γNACK cand π =
      posteriorUpdate π (fun j ↦ if j = cand then (1 - γNACK) / γNACK else 1) := by rfl

/-- Pointwise evaluation of `nackAttenuate`. -/
@[simp] theorem nackAttenuate_apply {M : Type*} [Fintype M] [DecidableEq M]
    (γNACK : ℝ) (cand : M) (π : M → ℝ) (m : M) :
    nackAttenuate γNACK cand π m =
      posteriorUpdate π (fun j ↦ if j = cand then (1 - γNACK) / γNACK else 1) m := by rfl

private theorem nackMultiplier_pos {M : Type*} [DecidableEq M]
    {γNACK : ℝ} (hγ₀ : 1 / 2 ≤ γNACK) (hγ₁ : γNACK < 1) (cand j : M) :
    0 < (if j = cand then (1 - γNACK) / γNACK else 1) := by
  split_ifs
  · exact div_pos (by linarith) (by linarith)
  · exact one_pos

/-- `nackAttenuate` preserves `ProbabilityTheory.IsProbDist` whenever `1 / 2 ≤ γNACK < 1`. -/
theorem isProbDist_nackAttenuate {M : Type*} [Fintype M] [DecidableEq M]
    {γNACK : ℝ} (cand : M) {π : M → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (hγ₀ : 1 / 2 ≤ γNACK) (hγ₁ : γNACK < 1) :
    ProbabilityTheory.IsProbDist (nackAttenuate γNACK cand π) := by
  rw [nackAttenuate_def]; exact isProbDist_posteriorUpdate hπ (nackMultiplier_pos hγ₀ hγ₁ cand)

/-- `nackAttenuate` preserves strict positivity whenever `1 / 2 ≤ γNACK < 1`. -/
theorem nackAttenuate_pos {M : Type*} [Fintype M] [DecidableEq M]
    {γNACK : ℝ} (cand : M) {m : M} {π : M → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (hγ₀ : 1 / 2 ≤ γNACK) (hγ₁ : γNACK < 1)
    (hm : 0 < π m) : 0 < nackAttenuate γNACK cand π m := by
  rw [nackAttenuate_apply]; exact posteriorUpdate_pos hπ (nackMultiplier_pos hγ₀ hγ₁ cand) hm

/-- When `1 / 2 < γNACK < 1` and `0 < π cand < 1`, NACK attenuation strictly decreases the
rejected candidate's posterior probability. -/
theorem nackAttenuate_cand_lt {M : Type*} [Fintype M] [DecidableEq M]
    {γNACK : ℝ} {cand : M} {π : M → ℝ}
    (hγ₀ : 1 / 2 < γNACK) (hγ₁ : γNACK < 1)
    (hπ : ProbabilityTheory.IsProbDist π) (hcand₀ : 0 < π cand) (hcand₁ : π cand < 1) :
    nackAttenuate γNACK cand π cand < π cand := by
  let α : ℝ := (1 - γNACK) / γNACK
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hα_lt_one : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have herase_π : π cand + ∑ j ∈ Finset.univ.erase cand, π j = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ cand)]; exact hπ.sum_eq_one
  have hden_eq : (∑ j : M, π j * (if j = cand then α else 1)) = π cand * α + (1 - π cand) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cand)]; simp only [↓reduceIte]
    have hrest : (∑ j ∈ Finset.univ.erase cand, π j * (if j = cand then α else 1)) =
        ∑ j ∈ Finset.univ.erase cand, π j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [hrest]; linarith
  have hden_pos : 0 < π cand * α + (1 - π cand) := add_pos (mul_pos hcand₀ hα_pos) (by linarith)
  rw [nackAttenuate_apply, posteriorUpdate_apply]
  change (π cand * (if cand = cand then α else 1)) /
    (∑ j : M, π j * (if j = cand then α else 1)) < π cand
  simp only [↓reduceIte, hden_eq]; rw [div_lt_iff₀ hden_pos]
  have hprod : 0 < π cand * (1 - π cand) * (1 - α) :=
    mul_pos (mul_pos hcand₀ (by linarith)) (by linarith)
  nlinarith

/-! ### 4. Two-Phase BAM Protocol, Synchronization, and Ablation Baselines -/

/-- Two-phase BAM channel input symbol: `Sum.inl u` for `p`-ary communication `u : Fin p`,
or `Sum.inr b` for binary confirmation `b : Fin 2`. -/
abbrev BAMCodeSym (p : ℕ) : Type := Fin p ⊕ Fin 2

/-- Circular optimal-transport stegotext sampler dispatching `p`-ary communication symbols and
binary confirmation symbols to `otStegoSampler`. -/
noncomputable def bamOTStegoSampler {X : Type*} [Fintype X] {V : ℕ}
    (p r : ℕ) [NeZero r] (ϕ : ℝ) (tok : X ≃ Fin V) (sym : BAMCodeSym p)
    (k : OTKey X r) (μ : PMF X) : PMF X :=
  match sym with
  | Sum.inl u => otStegoSampler p r ϕ tok u k μ
  | Sum.inr b => otStegoSampler 2 r ϕ tok b k μ

/-- Unapplied definitional unfolding of `bamOTStegoSampler`. -/
theorem bamOTStegoSampler_def {X : Type*} [Fintype X] {V : ℕ}
    (p r : ℕ) [NeZero r] (ϕ : ℝ) (tok : X ≃ Fin V) (sym : BAMCodeSym p) :
    bamOTStegoSampler p r ϕ tok sym = fun k μ ↦ match sym with
      | Sum.inl u => otStegoSampler p r ϕ tok u k μ
      | Sum.inr b => otStegoSampler 2 r ϕ tok b k μ := by rfl

/-- Evaluation of `bamOTStegoSampler` on a `p`-ary communication symbol. -/
@[simp] theorem bamOTStegoSampler_inl {X : Type*} [Fintype X] {V : ℕ}
    (p r : ℕ) [NeZero r] (ϕ : ℝ) (tok : X ≃ Fin V) (u : Fin p)
    (k : OTKey X r) (μ : PMF X) :
    bamOTStegoSampler p r ϕ tok (Sum.inl u) k μ = otStegoSampler p r ϕ tok u k μ := by rfl

/-- Evaluation of `bamOTStegoSampler` on a binary confirmation symbol. -/
@[simp] theorem bamOTStegoSampler_inr {X : Type*} [Fintype X] {V : ℕ}
    (p r : ℕ) [NeZero r] (ϕ : ℝ) (tok : X ≃ Fin V) (b : Fin 2)
    (k : OTKey X r) (μ : PMF X) :
    bamOTStegoSampler p r ϕ tok (Sum.inr b) k μ = otStegoSampler 2 r ϕ tok b k μ := by rfl

/-- **Exact Marginal Preservation Across Both BAM Phases**: for every `sym : BAMCodeSym p` and
every permutation distribution `Qperm`, marginalizing `bamOTStegoSampler` over a uniform key index
`Fin r` reproduces `μ` identically. -/
theorem bind_bamOTStegoSampler_eq_base {X : Type*} [Fintype X] {V : ℕ}
    (p r : ℕ) [NeZero r] (ϕ : ℝ) (tok : X ≃ Fin V) (sym : BAMCodeSym p)
    (μ : PMF X) (Qperm : PMF (Equiv.Perm X)) :
    ((PMF.uniformFintype (Fin r)).prod Qperm).bind
      (fun k ↦ bamOTStegoSampler p r ϕ tok sym k μ) = μ := by
  cases sym with
  | inl u => rw [bamOTStegoSampler_def]; exact bind_otStegoSampler_eq_base p r ϕ tok u μ Qperm
  | inr b => rw [bamOTStegoSampler_def]; exact bind_otStegoSampler_eq_base 2 r ϕ tok b μ Qperm

/-- Marginalizing `bamOTStegoSampler` over `PMF.uniformFintype (OTKey X r)` reproduces `μ`
identically for every `sym : BAMCodeSym p`. -/
theorem bind_uniformFintype_bamOTStegoSampler_eq_base {X : Type*} [Fintype X] [DecidableEq X]
    {V : ℕ} (p r : ℕ) [NeZero r] (ϕ : ℝ) (tok : X ≃ Fin V) (sym : BAMCodeSym p) (μ : PMF X) :
    (PMF.uniformFintype (OTKey X r)).bind (fun k ↦ bamOTStegoSampler p r ϕ tok sym k μ) = μ := by
  cases sym with
  | inl u =>
    rw [bamOTStegoSampler_def]; exact bind_uniformFintype_otStegoSampler_eq_base p r ϕ tok u μ
  | inr b =>
    rw [bamOTStegoSampler_def]; exact bind_uniformFintype_otStegoSampler_eq_base 2 r ϕ tok b μ

/-- Public policy parameters defining an instance of the Burnashev Adaptive Posterior Matching
(BAM) feedback coding protocol. -/
structure BAMProtocol where
  /-- Cardinality `p = |U|` of the communication codeword alphabet. -/
  p : ℕ
  /-- Cardinality `r = |K^(1)|` of the circular shift key alphabet. -/
  r : ℕ
  /-- Public constellation phase offset `ϕ`. -/
  ϕ : ℝ
  /-- Context window length `h` for transcript-dependent side-information derivation. -/
  h : ℕ
  /-- Communication-phase posterior threshold `γ ∈ [1/2, 1)`. -/
  γ : ℝ
  /-- Confirmation-phase acceptance threshold `γ_ACK ∈ [1/2, 1)`. -/
  γACK : ℝ
  /-- Confirmation-phase rejection threshold `γ_NACK ∈ [1/2, 1)`. -/
  γNACK : ℝ
  /-- Mixture-Laplace contamination parameter `ε ∈ [0, 1)` during communication. -/
  ε : ℝ
  /-- Mixture-Laplace contamination parameter `ε_ACK ∈ [0, 1)` during confirmation. -/
  εACK : ℝ
  /-- Timeout horizon `T*` bounding internal codeword commitment. -/
  horizon : ℕ

/-- Domain well-formedness predicate for public BAM policy parameters. -/
def BAMProtocol.WellFormed (bam : BAMProtocol) : Prop :=
  0 < bam.p ∧ 0 < bam.r ∧ 1 / 2 ≤ bam.γ ∧ bam.γ < 1 ∧ 1 / 2 ≤ bam.γACK ∧ bam.γACK < 1 ∧
    1 / 2 ≤ bam.γNACK ∧ bam.γNACK < 1 ∧ 0 ≤ bam.ε ∧ bam.ε < 1 ∧ 0 ≤ bam.εACK ∧ bam.εACK < 1

/-- Definitional characterization of `BAMProtocol.WellFormed`. -/
@[simp] theorem BAMProtocol.wellFormed_iff (bam : BAMProtocol) :
    bam.WellFormed ↔
      0 < bam.p ∧ 0 < bam.r ∧ 1 / 2 ≤ bam.γ ∧ bam.γ < 1 ∧ 1 / 2 ≤ bam.γACK ∧ bam.γACK < 1 ∧
        1 / 2 ≤ bam.γNACK ∧ bam.γNACK < 1 ∧ 0 ≤ bam.ε ∧ bam.ε < 1 ∧
        0 ≤ bam.εACK ∧ bam.εACK < 1 := by rfl

/-- Synchronized encoder-decoder belief tracker for the two-phase BAM protocol. -/
structure BAMTracker (M : Type*) where
  /-- Number of observed generated tokens `t`. -/
  step : ℕ
  /-- Current message posterior distribution `π_t : M → ℝ`. -/
  belief : M → ℝ
  /-- Active confirmation candidate and binary ACK/NACK belief `(m', cb)`, if in confirmation. -/
  activeConf : Option (M × (Fin 2 → ℝ))
  /-- Internally committed message estimate `m̂` once accepted or timed out at `horizon`. -/
  committed : Option M
  /-- Internal stopping time `n ≤ horizon` at which `committed` was first set. -/
  commitStep : Option ℕ

/-- Structural and probabilistic invariant preserved at every token by `BAMTracker`. -/
def BAMTracker.WellFormed {M : Type*} [Fintype M] (bam : BAMProtocol) (tr : BAMTracker M) : Prop :=
  ProbabilityTheory.IsProbDist tr.belief ∧ (∀ m : M, 0 < tr.belief m) ∧
    (∀ cand cb, tr.activeConf = some (cand, cb) →
      ProbabilityTheory.IsProbDist cb ∧ ∀ b : Fin 2, 0 < cb b) ∧
    (tr.committed.isSome = true ↔ tr.commitStep.isSome = true) ∧
    (∀ n ∈ tr.commitStep, n ≤ tr.step ∧ n ≤ bam.horizon) ∧
    (bam.horizon ≤ tr.step → tr.committed.isSome = true)

/-- Definitional characterization of `BAMTracker.WellFormed`. -/
@[simp] theorem BAMTracker.wellFormed_iff {M : Type*} [Fintype M] (bam : BAMProtocol)
    (tr : BAMTracker M) :
    tr.WellFormed bam ↔
      ProbabilityTheory.IsProbDist tr.belief ∧ (∀ m : M, 0 < tr.belief m) ∧
        (∀ cand cb, tr.activeConf = some (cand, cb) →
          ProbabilityTheory.IsProbDist cb ∧ ∀ b : Fin 2, 0 < cb b) ∧
        (tr.committed.isSome = true ↔ tr.commitStep.isSome = true) ∧
        (∀ n ∈ tr.commitStep, n ≤ tr.step ∧ n ≤ bam.horizon) ∧
        (bam.horizon ≤ tr.step → tr.committed.isSome = true) := by rfl

/-- Initial BAM tracker at `step = 0` with uniform message prior, committing immediately via MAP
decoding when `bam.horizon = 0` and immediately entering confirmation if `bam.γ < 1 / |M|`. -/
noncomputable def initBAMTracker (M : Type*) [Fintype M] [LinearOrder M] [Nonempty M]
    (bam : BAMProtocol) : BAMTracker M :=
  if bam.horizon = 0 then
    { step := 0, belief := uniformMessagePrior M, activeConf := none,
      committed := some (mapDecode (uniformMessagePrior M)), commitStep := some 0 }
  else
    let π₀ := uniformMessagePrior M
    let cand := mapDecode π₀
    { step := 0, belief := π₀,
      activeConf := if bam.γ < π₀ cand then some (cand, uniformMessagePrior (Fin 2)) else none,
      committed := none, commitStep := none }

/-- Unapplied definitional unfolding of `initBAMTracker`. -/
theorem initBAMTracker_def (M : Type*) [Fintype M] [LinearOrder M] [Nonempty M] :
    initBAMTracker M = fun bam : BAMProtocol ↦
      if bam.horizon = 0 then
        { step := 0, belief := uniformMessagePrior M, activeConf := none,
          committed := some (mapDecode (uniformMessagePrior M)), commitStep := some 0 }
      else
        let π₀ := uniformMessagePrior M
        let cand := mapDecode π₀
        { step := 0, belief := π₀,
          activeConf := if bam.γ < π₀ cand then some (cand, uniformMessagePrior (Fin 2)) else none,
          committed := none, commitStep := none } := by rfl

/-- `initBAMTracker` starts at token count `0`. -/
@[simp] theorem initBAMTracker_step (M : Type*) [Fintype M] [LinearOrder M] [Nonempty M]
    (bam : BAMProtocol) : (initBAMTracker M bam).step = 0 := by
  rw [initBAMTracker_def]; dsimp only; split_ifs <;> rfl

/-- `initBAMTracker` initializes the message belief to `uniformMessagePrior M`. -/
@[simp] theorem initBAMTracker_belief (M : Type*) [Fintype M] [LinearOrder M] [Nonempty M]
    (bam : BAMProtocol) : (initBAMTracker M bam).belief = uniformMessagePrior M := by
  rw [initBAMTracker_def]; dsimp only; split_ifs <;> rfl

/-- On any nontrivial message set with `1 / 2 ≤ bam.γ`, `initBAMTracker` starts in the
communication phase (`activeConf = none`). -/
theorem initBAMTracker_activeConf (M : Type*) [Fintype M] [LinearOrder M] [Nontrivial M]
    {bam : BAMProtocol} (hγ : 1 / 2 ≤ bam.γ) : (initBAMTracker M bam).activeConf = none := by
  rw [initBAMTracker_def]; dsimp only
  split_ifs with h0 hlt
  · rfl
  · exfalso
    have hcard : (2 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.one_lt_card
    rw [uniformMessagePrior_apply] at hlt
    have hle : (1 : ℝ) / Fintype.card M ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hcard
    linarith
  · rfl

/-- `initBAMTracker` satisfies `BAMTracker.WellFormed` for every `bam : BAMProtocol`. -/
theorem initBAMTracker_wellFormed (M : Type*) [Fintype M] [LinearOrder M] [Nonempty M]
    (bam : BAMProtocol) : (initBAMTracker M bam).WellFormed bam := by
  rw [BAMTracker.wellFormed_iff, initBAMTracker_def]; dsimp only
  split_ifs with h0 hγ
  · refine ⟨isProbDist_uniformMessagePrior M, uniformMessagePrior_pos,
      (fun _ _ h ↦ by cases h), by simp, ?_, fun _ ↦ rfl⟩
    intro n hn; simp only [Option.mem_def, Option.some.injEq] at hn; subst hn; omega
  · refine ⟨isProbDist_uniformMessagePrior M, uniformMessagePrior_pos, ?_, by simp,
      (fun _ hn ↦ by cases hn), fun hle ↦ by dsimp only at hle; omega⟩
    intro _ cb' heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨_, rfl⟩
    exact ⟨isProbDist_uniformMessagePrior (Fin 2), uniformMessagePrior_pos⟩
  · refine ⟨isProbDist_uniformMessagePrior M, uniformMessagePrior_pos,
      (fun _ _ h ↦ by cases h), by simp, (fun _ hn ↦ by cases hn), ?_⟩
    intro hle; dsimp only at hle; omega

/-- Encoder symbol selection rule: transmits binary ACK (`0` iff `cand = m`, else `1`) during an
active pre-commit confirmation phase before `horizon`, and transmits `pmCodeword` otherwise. -/
noncomputable def bamSelectSymbol {M : Type*} [Fintype M] [LinearOrder M]
    (bam : BAMProtocol) (hp : 0 < bam.p) (tr : BAMTracker M) (m : M) (R_t : ℝ) :
    BAMCodeSym bam.p :=
  if tr.committed.isNone && decide (tr.step < bam.horizon) then
    match tr.activeConf with
    | some (cand, _) => Sum.inr (if cand = m then (0 : Fin 2) else 1)
    | none => Sum.inl (pmCodeword hp tr.belief R_t m)
  else Sum.inl (pmCodeword hp tr.belief R_t m)

/-- Unapplied definitional unfolding of `bamSelectSymbol`. -/
theorem bamSelectSymbol_def {M : Type*} [Fintype M] [LinearOrder M]
    (bam : BAMProtocol) (hp : 0 < bam.p) :
    bamSelectSymbol (M := M) bam hp = fun tr m R_t ↦
      if tr.committed.isNone && decide (tr.step < bam.horizon) then
        match tr.activeConf with
        | some (cand, _) => Sum.inr (if cand = m then (0 : Fin 2) else 1)
        | none => Sum.inl (pmCodeword hp tr.belief R_t m)
      else Sum.inl (pmCodeword hp tr.belief R_t m) := by rfl

/-- Pointwise evaluation of `bamSelectSymbol`. -/
@[simp] theorem bamSelectSymbol_apply {M : Type*} [Fintype M] [LinearOrder M]
    (bam : BAMProtocol) (hp : 0 < bam.p) (tr : BAMTracker M) (m : M) (R_t : ℝ) :
    bamSelectSymbol bam hp tr m R_t =
      if tr.committed.isNone && decide (tr.step < bam.horizon) then
        match tr.activeConf with
        | some (cand, _) => Sum.inr (if cand = m then (0 : Fin 2) else 1)
        | none => Sum.inl (pmCodeword hp tr.belief R_t m)
      else Sum.inl (pmCodeword hp tr.belief R_t m) := by rfl

/-- Posterior-matching single-token belief update over `M` from `(k_t, R_t, x_t)`. -/
noncomputable def bamCommBeliefUpdate {M X : Type*} [Fintype M] [LinearOrder M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) (π : M → ℝ) : M → ℝ :=
  posteriorUpdate π (fun m' ↦
    symbolLikelihood bam.p bam.r bam.ϕ bam.ε tok k_t x_t (pmCodeword hp π R_t m'))

/-- Unapplied definitional unfolding of `bamCommBeliefUpdate`. -/
theorem bamCommBeliefUpdate_def {M X : Type*} [Fintype M] [LinearOrder M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) (π : M → ℝ) :
    bamCommBeliefUpdate bam hp tok k_t R_t x_t π =
      posteriorUpdate π (fun m' ↦
        symbolLikelihood bam.p bam.r bam.ϕ bam.ε tok k_t x_t (pmCodeword hp π R_t m')) := by rfl

/-- Pointwise evaluation of `bamCommBeliefUpdate`. -/
@[simp] theorem bamCommBeliefUpdate_apply {M X : Type*} [Fintype M] [LinearOrder M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) (π : M → ℝ) (m : M) :
    bamCommBeliefUpdate bam hp tok k_t R_t x_t π m =
      posteriorUpdate π (fun m' ↦
        symbolLikelihood bam.p bam.r bam.ϕ bam.ε tok k_t x_t (pmCodeword hp π R_t m')) m := by rfl

/-- Confirmation-phase single-token transition for candidate `cand` and binary belief `cb`. -/
noncomputable def bamConfirmStep {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (tok : X ≃ Fin V) (k_t : OTKey X bam.r) (x_t : X)
    (t' : ℕ) (π : M → ℝ) (cand : M) (cb : Fin 2 → ℝ) : BAMTracker M :=
  let cb' := posteriorUpdate cb (fun b ↦ symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b)
  if bam.γACK < cb' 0 then
    { step := t', belief := π, activeConf := none, committed := some cand, commitStep := some t' }
  else if bam.γNACK < cb' 1 then
    let πNack := nackAttenuate bam.γNACK cand π
    let cand' := mapDecode πNack
    if t' < bam.horizon then
      if bam.γ < πNack cand' then
        { step := t', belief := πNack, activeConf := some (cand', uniformMessagePrior (Fin 2)),
          committed := none, commitStep := none }
      else
        { step := t', belief := πNack, activeConf := none, committed := none, commitStep := none }
    else
      { step := t', belief := πNack, activeConf := none,
        committed := some cand', commitStep := some t' }
  else if t' < bam.horizon then
    { step := t', belief := π, activeConf := some (cand, cb'), committed := none,
      commitStep := none }
  else
    { step := t', belief := π, activeConf := none,
      committed := some (mapDecode π), commitStep := some t' }

/-- Applied definitional unfolding of `bamConfirmStep`. -/
theorem bamConfirmStep_def {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (tok : X ≃ Fin V) (k_t : OTKey X bam.r) (x_t : X)
    (t' : ℕ) (π : M → ℝ) (cand : M) (cb : Fin 2 → ℝ) :
    bamConfirmStep bam tok k_t x_t t' π cand cb =
      let cb' := posteriorUpdate cb
        (fun b ↦ symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b)
      if bam.γACK < cb' 0 then
        { step := t', belief := π, activeConf := none, committed := some cand,
          commitStep := some t' }
      else if bam.γNACK < cb' 1 then
        let πNack := nackAttenuate bam.γNACK cand π
        let cand' := mapDecode πNack
        if t' < bam.horizon then
          if bam.γ < πNack cand' then
            { step := t', belief := πNack,
              activeConf := some (cand', uniformMessagePrior (Fin 2)),
              committed := none, commitStep := none }
          else
            { step := t', belief := πNack, activeConf := none, committed := none,
              commitStep := none }
        else
          { step := t', belief := πNack, activeConf := none,
            committed := some cand', commitStep := some t' }
      else if t' < bam.horizon then
        { step := t', belief := π, activeConf := some (cand, cb'), committed := none,
          commitStep := none }
      else
        { step := t', belief := π, activeConf := none,
          committed := some (mapDecode π), commitStep := some t' } := by rfl

/-- Single-token deterministic BAM tracker update driven solely by shared side information
`(k_t, R_t)` and the observed token `x_t`, continuing posterior-matching belief updates after
internal commitment up to natural end-of-sequence. -/
noncomputable def stepBAMTracker {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) (tr : BAMTracker M) : BAMTracker M :=
  let t' := tr.step + 1
  let π' := bamCommBeliefUpdate bam hp tok k_t R_t x_t tr.belief
  match tr.committed with
  | some c =>
    { step := t', belief := π', activeConf := none, committed := some c,
      commitStep := tr.commitStep }
  | none =>
    if tr.step < bam.horizon then
      match tr.activeConf with
      | none =>
        let cand := mapDecode π'
        if t' < bam.horizon then
          if bam.γ < π' cand then
            { step := t', belief := π', activeConf := some (cand, uniformMessagePrior (Fin 2)),
              committed := none, commitStep := none }
          else
            { step := t', belief := π', activeConf := none, committed := none, commitStep := none }
        else
          { step := t', belief := π', activeConf := none, committed := some cand,
            commitStep := some t' }
      | some (cand, cb) => bamConfirmStep bam tok k_t x_t t' tr.belief cand cb
    else
      { step := t', belief := π', activeConf := none, committed := some (mapDecode π'),
        commitStep := some bam.horizon }

/-- Applied definitional unfolding of `stepBAMTracker`. -/
theorem stepBAMTracker_def {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) (tr : BAMTracker M) :
    stepBAMTracker bam hp tok k_t R_t x_t tr =
      let t' := tr.step + 1
      let π' := bamCommBeliefUpdate bam hp tok k_t R_t x_t tr.belief
      match tr.committed with
      | some c =>
        { step := t', belief := π', activeConf := none, committed := some c,
          commitStep := tr.commitStep }
      | none =>
        if tr.step < bam.horizon then
          match tr.activeConf with
          | none =>
            let cand := mapDecode π'
            if t' < bam.horizon then
              if bam.γ < π' cand then
                { step := t', belief := π',
                  activeConf := some (cand, uniformMessagePrior (Fin 2)),
                  committed := none, commitStep := none }
              else
                { step := t', belief := π', activeConf := none, committed := none,
                  commitStep := none }
            else
              { step := t', belief := π', activeConf := none, committed := some cand,
                commitStep := some t' }
          | some (cand, cb) => bamConfirmStep bam tok k_t x_t t' tr.belief cand cb
        else
          { step := t', belief := π', activeConf := none, committed := some (mapDecode π'),
            commitStep := some bam.horizon } := by rfl

/-- `stepBAMTracker` increments `step` by `1` on every token. -/
@[simp] theorem stepBAMTracker_step {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) (tr : BAMTracker M) :
    (stepBAMTracker bam hp tok k_t R_t x_t tr).step = tr.step + 1 := by
  rw [stepBAMTracker_def]; dsimp only
  cases tr.committed with
  | some c => rfl
  | none =>
    by_cases hlt : tr.step < bam.horizon
    · simp only [hlt, ↓reduceIte]
      cases tr.activeConf with
      | none => dsimp only; split_ifs <;> rfl
      | some pair => rcases pair with ⟨cand, cb⟩; dsimp only; rw [bamConfirmStep_def]; dsimp only
                     split_ifs <;> rfl
    · simp [hlt]

/-- Once `committed` is `some c`, `stepBAMTracker` preserves `committed = some c`. -/
theorem stepBAMTracker_committed_of_some {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) {tr : BAMTracker M} {c : M}
    (hc : tr.committed = some c) :
    (stepBAMTracker bam hp tok k_t R_t x_t tr).committed = some c := by
  rw [stepBAMTracker_def, hc]

/-- `stepBAMTracker` preserves `BAMTracker.WellFormed` across every communication, confirmation,
NACK-attenuation, timeout, and post-commit token. -/
theorem stepBAMTracker_wellFormed {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} {bam : BAMProtocol} (hbam : bam.WellFormed) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) {tr : BAMTracker M} (htr : tr.WellFormed bam) :
    (stepBAMTracker bam hp tok k_t R_t x_t tr).WellFormed bam := by
  rcases hbam with ⟨_, _, _, _, _, _, hNACK₀, hNACK₁, hε₀, hε₁, hεACK₀, hεACK₁⟩
  rcases htr with ⟨hπ, hπ_pos, hconf, hiff, hbound, hhor⟩
  have hcomm_pos : ∀ m' : M,
      0 < symbolLikelihood bam.p bam.r bam.ϕ bam.ε tok k_t x_t
        (pmCodeword hp tr.belief R_t m') := fun _ ↦ symbolLikelihood_pos hp hε₀ hε₁ tok k_t x_t _
  have hπ' : ProbabilityTheory.IsProbDist
      (bamCommBeliefUpdate bam hp tok k_t R_t x_t tr.belief) := by
    rw [bamCommBeliefUpdate_def]; exact isProbDist_posteriorUpdate hπ hcomm_pos
  have hπ'_pos : ∀ m : M, 0 < bamCommBeliefUpdate bam hp tok k_t R_t x_t tr.belief m :=
    fun m ↦ by rw [bamCommBeliefUpdate_apply]; exact posteriorUpdate_pos hπ hcomm_pos (hπ_pos m)
  rw [stepBAMTracker_def]; dsimp only
  cases hcomm : tr.committed with
  | some c =>
    dsimp only; rw [BAMTracker.wellFormed_iff]; dsimp only
    have hcs : tr.commitStep.isSome = true := hiff.mp (by simp [hcomm])
    refine ⟨hπ', hπ'_pos, (fun _ _ h ↦ by cases h), by simp [hcs], ?_, fun _ ↦ rfl⟩
    intro n hn; obtain ⟨h1, h2⟩ := hbound n hn; exact ⟨by omega, h2⟩
  | none =>
    dsimp only
    by_cases hlt : tr.step < bam.horizon
    · simp only [hlt, ↓reduceIte]
      cases hac : tr.activeConf with
      | none =>
        dsimp only; split_ifs with ht' hγ
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          refine ⟨hπ', hπ'_pos, ?_, by simp, (fun _ hn ↦ by cases hn), by omega⟩
          intro _ cb' heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩
          exact ⟨isProbDist_uniformMessagePrior (Fin 2), uniformMessagePrior_pos⟩
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          exact ⟨hπ', hπ'_pos, (fun _ _ h ↦ by cases h), by simp,
            (fun _ hn ↦ by cases hn), by omega⟩
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          refine ⟨hπ', hπ'_pos, (fun _ _ h ↦ by cases h), by simp, ?_, fun _ ↦ rfl⟩
          intro n hn; simp only [Option.mem_def, Option.some.injEq] at hn; subst hn; omega
      | some pair =>
        rcases pair with ⟨cand, cb⟩
        obtain ⟨hcb, hcb_pos⟩ := hconf cand cb hac
        have hconf_lik : ∀ b : Fin 2, 0 < symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b :=
          fun b ↦ symbolLikelihood_pos two_pos hεACK₀ hεACK₁ tok k_t x_t b
        have hcb' := isProbDist_posteriorUpdate hcb hconf_lik
        have hcb'_pos : ∀ b : Fin 2,
            0 < posteriorUpdate cb
              (fun b ↦ symbolLikelihood 2 bam.r bam.ϕ bam.εACK tok k_t x_t b) b :=
          fun b ↦ posteriorUpdate_pos hcb hconf_lik (hcb_pos b)
        have hπ_nack := isProbDist_nackAttenuate cand hπ hNACK₀ hNACK₁
        have hπ_nack_pos : ∀ m : M, 0 < nackAttenuate bam.γNACK cand tr.belief m :=
          fun m ↦ nackAttenuate_pos cand hπ hNACK₀ hNACK₁ (hπ_pos m)
        dsimp only; rw [bamConfirmStep_def]; dsimp only
        split_ifs with hack hnack ht'₁ hγn ht'₂
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          refine ⟨hπ, hπ_pos, (fun _ _ h ↦ by cases h), by simp, ?_, fun _ ↦ rfl⟩
          intro n hn; simp only [Option.mem_def, Option.some.injEq] at hn; subst hn; omega
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          refine ⟨hπ_nack, hπ_nack_pos, ?_, by simp, (fun _ hn ↦ by cases hn), by omega⟩
          intro _ cb'' heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩
          exact ⟨isProbDist_uniformMessagePrior (Fin 2), uniformMessagePrior_pos⟩
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          exact ⟨hπ_nack, hπ_nack_pos, (fun _ _ h ↦ by cases h), by simp,
            (fun _ hn ↦ by cases hn), by omega⟩
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          refine ⟨hπ_nack, hπ_nack_pos, (fun _ _ h ↦ by cases h), by simp, ?_, fun _ ↦ rfl⟩
          intro n hn; simp only [Option.mem_def, Option.some.injEq] at hn; subst hn; omega
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          refine ⟨hπ, hπ_pos, ?_, by simp, (fun _ hn ↦ by cases hn), by omega⟩
          intro _ cb'' heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩; exact ⟨hcb', hcb'_pos⟩
        · rw [BAMTracker.wellFormed_iff]; dsimp only
          refine ⟨hπ, hπ_pos, (fun _ _ h ↦ by cases h), by simp, ?_, fun _ ↦ rfl⟩
          intro n hn; simp only [Option.mem_def, Option.some.injEq] at hn; subst hn; omega
    · have habs : tr.committed.isSome = true := hhor (not_lt.mp hlt); simp [hcomm] at habs

/-- Multi-token fold updating a `BAMTracker` over a sequence of `(k_t, R_t, x_t)` observations. -/
noncomputable def runBAMTracker {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) (tr : BAMTracker M) : BAMTracker M :=
  obs.foldl (fun cur item ↦ stepBAMTracker bam hp tok item.1 item.2.1 item.2.2 cur) tr

/-- Unapplied definitional unfolding of `runBAMTracker`. -/
theorem runBAMTracker_def {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) (tr : BAMTracker M) :
    runBAMTracker bam hp tok obs tr = obs.foldl
      (fun cur item ↦ stepBAMTracker bam hp tok item.1 item.2.1 item.2.2 cur) tr := by rfl

/-- `runBAMTracker` on the empty observation list is the identity. -/
@[simp] theorem runBAMTracker_nil {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V) (tr : BAMTracker M) :
    runBAMTracker bam hp tok [] tr = tr := by rfl

/-- `runBAMTracker` on `item :: obs` performs one `stepBAMTracker` update followed by `obs`. -/
@[simp] theorem runBAMTracker_cons {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (item : OTKey X bam.r × ℝ × X) (obs : List (OTKey X bam.r × ℝ × X)) (tr : BAMTracker M) :
    runBAMTracker bam hp tok (item :: obs) tr =
      runBAMTracker bam hp tok obs (stepBAMTracker bam hp tok item.1 item.2.1 item.2.2 tr) := by rfl

/-- `runBAMTracker` composes sequentially over concatenated observation lists. -/
theorem runBAMTracker_append {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs₁ obs₂ : List (OTKey X bam.r × ℝ × X)) (tr : BAMTracker M) :
    runBAMTracker bam hp tok (obs₁ ++ obs₂) tr =
      runBAMTracker bam hp tok obs₂ (runBAMTracker bam hp tok obs₁ tr) := by
  rw [runBAMTracker_def, List.foldl_append, ← runBAMTracker_def, ← runBAMTracker_def]

/-- `runBAMTracker` advances `step` by `obs.length`. -/
@[simp] theorem runBAMTracker_step {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) (tr : BAMTracker M) :
    (runBAMTracker bam hp tok obs tr).step = tr.step + obs.length := by
  induction obs generalizing tr with
  | nil => simp
  | cons item rest ih => rw [runBAMTracker_cons, ih, stepBAMTracker_step, List.length_cons]; omega

/-- `runBAMTracker` preserves `BAMTracker.WellFormed` over any finite observation sequence. -/
theorem runBAMTracker_wellFormed {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} {bam : BAMProtocol} (hbam : bam.WellFormed) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) {tr : BAMTracker M} (htr : tr.WellFormed bam) :
    (runBAMTracker bam hp tok obs tr).WellFormed bam := by
  induction obs generalizing tr with
  | nil => exact htr
  | cons item rest ih =>
    exact ih (stepBAMTracker_wellFormed hbam hp tok item.1 item.2.1 item.2.2 htr)

/-- **Bounded Internal Stopping Time**: whenever a well-formed BAM tracker has observed at least
`bam.horizon` tokens, its internal commitment is populated and its commitment step never exceeds
`bam.horizon`. -/
theorem bamTracker_committed_of_horizon_le {M : Type*} [Fintype M]
    {bam : BAMProtocol} {tr : BAMTracker M} (htr : tr.WellFormed bam)
    (hstep : bam.horizon ≤ tr.step) :
    tr.committed.isSome = true ∧ ∀ n ∈ tr.commitStep, n ≤ bam.horizon := by
  rcases htr with ⟨_, _, _, _, hbound, hhor⟩; exact ⟨hhor hstep, fun n hn ↦ (hbound n hn).2⟩

/-- Starting from `initBAMTracker M bam`, any observation list of length at least `bam.horizon`
produces a committed tracker with internal stopping time `n ≤ bam.horizon`. -/
theorem runBAMTracker_committed_of_horizon_le {M X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} {bam : BAMProtocol} (hbam : bam.WellFormed) (hp : 0 < bam.p)
    (tok : X ≃ Fin V) (obs : List (OTKey X bam.r × ℝ × X)) (hlen : bam.horizon ≤ obs.length) :
    (runBAMTracker bam hp tok obs (initBAMTracker M bam)).committed.isSome = true ∧
      ∀ n ∈ (runBAMTracker bam hp tok obs (initBAMTracker M bam)).commitStep, n ≤ bam.horizon :=
  bamTracker_committed_of_horizon_le
    (runBAMTracker_wellFormed hbam hp tok obs (initBAMTracker_wellFormed M bam))
    (by simpa using hlen)

/-- Final message estimate extracted from `tr : BAMTracker M`: returns the committed estimate if
present, or falls back to `mapDecode tr.belief` if terminated early before commitment. -/
noncomputable def bamDecodeTracker {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    (tr : BAMTracker M) : M :=
  tr.committed.getD (mapDecode tr.belief)

/-- Unapplied definitional unfolding of `bamDecodeTracker`. -/
theorem bamDecodeTracker_def {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M] :
    bamDecodeTracker (M := M) = fun tr ↦ tr.committed.getD (mapDecode tr.belief) := by rfl

/-- Pointwise evaluation of `bamDecodeTracker`. -/
@[simp] theorem bamDecodeTracker_apply {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    (tr : BAMTracker M) : bamDecodeTracker tr = tr.committed.getD (mapDecode tr.belief) := by rfl

/-- Domain-separated PRF query tuple `(ν, x^{t-h:t-1}, t)` combining session nonce, zero-padded
`h`-token context window, and 1-indexed token position `xs.length + 1`. -/
def prfQueryInput {X Nonce : Type*} (pad : X) (h : ℕ) (ν : Nonce) (xs : List X) :
    Nonce × (Fin h → X) × ℕ :=
  (ν, contextWindow pad h xs, xs.length + 1)

/-- Unapplied definitional unfolding of `prfQueryInput`. -/
theorem prfQueryInput_def {X Nonce : Type*} (pad : X) (h : ℕ) (ν : Nonce) :
    prfQueryInput pad h ν = fun xs : List X ↦ (ν, contextWindow pad h xs, xs.length + 1) := by rfl

/-- Pointwise evaluation of `prfQueryInput`. -/
@[simp] theorem prfQueryInput_apply {X Nonce : Type*} (pad : X) (h : ℕ) (ν : Nonce)
    (xs : List X) :
    prfQueryInput pad h ν xs = (ν, contextWindow pad h xs, xs.length + 1) := by rfl

/-- Distinct session nonces or distinct within-session token positions always produce distinct
`prfQueryInput` values, preventing PRF input collisions across and within sessions. -/
theorem prfQueryInput_eq_imp {X Nonce : Type*} {pad : X} {h : ℕ}
    {ν₁ ν₂ : Nonce} {xs₁ xs₂ : List X}
    (heq : prfQueryInput pad h ν₁ xs₁ = prfQueryInput pad h ν₂ xs₂) :
    ν₁ = ν₂ ∧ xs₁.length = xs₂.length := by
  simp only [prfQueryInput_apply, Prod.mk.injEq] at heq; exact ⟨heq.1, by omega⟩

/-- Per-token side-information derivation `(k_t, R_t)` obtained by evaluating an oracle or keyed
PRF on `(ν, contextWindow pad h xs, xs.length + 1)` and expanding the 3-block digest. -/
def deriveSideInfo {X Nonce B₁ B₂ B₃ : Type*} {r h : ℕ}
    (toIdx : B₁ → Fin r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (oracle : Nonce × (Fin h → X) × ℕ → (B₁ × B₂) × B₃)
    (ν : Nonce) (xs : List X) : OTKey X r × ℝ :=
  expandDigest toIdx toPerm toRand (oracle (prfQueryInput pad h ν xs))

/-- Unapplied definitional unfolding of `deriveSideInfo`. -/
theorem deriveSideInfo_def {X Nonce B₁ B₂ B₃ : Type*} {r h : ℕ}
    (toIdx : B₁ → Fin r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (oracle : Nonce × (Fin h → X) × ℕ → (B₁ × B₂) × B₃) (ν : Nonce) :
    deriveSideInfo toIdx toPerm toRand pad oracle ν =
      fun xs ↦ expandDigest toIdx toPerm toRand (oracle (prfQueryInput pad h ν xs)) := by rfl

/-- Pointwise evaluation of `deriveSideInfo`. -/
@[simp] theorem deriveSideInfo_apply {X Nonce B₁ B₂ B₃ : Type*} {r h : ℕ}
    (toIdx : B₁ → Fin r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (oracle : Nonce × (Fin h → X) × ℕ → (B₁ × B₂) × B₃) (ν : Nonce) (xs : List X) :
    deriveSideInfo toIdx toPerm toRand pad oracle ν xs =
      expandDigest toIdx toPerm toRand (oracle (prfQueryInput pad h ν xs)) := by rfl

/-- Reconstructs the per-token `(k_t, R_t, x_t)` observation stream from a transcript `xs` and a
prefix-indexed side-information derivation schedule `sideInfoAtStep`. -/
def transcriptObservations {X : Type*} {r : ℕ}
    (sideInfoAtStep : List X → OTKey X r × ℝ) (pref xs : List X) : List (OTKey X r × ℝ × X) :=
  match xs with
  | [] => []
  | x :: rest =>
    let kr := sideInfoAtStep pref
    (kr.1, kr.2, x) :: transcriptObservations sideInfoAtStep (pref ++ [x]) rest

/-- `transcriptObservations` on the empty token suffix is empty. -/
@[simp] theorem transcriptObservations_nil {X : Type*} {r : ℕ}
    (sideInfoAtStep : List X → OTKey X r × ℝ) (pref : List X) :
    transcriptObservations sideInfoAtStep pref [] = [] := by rfl

/-- `transcriptObservations` on `x :: rest` pairs `sideInfoAtStep pref` with `x` and extends the
transcript prefix to `pref ++ [x]`. -/
@[simp] theorem transcriptObservations_cons {X : Type*} {r : ℕ}
    (sideInfoAtStep : List X → OTKey X r × ℝ) (pref : List X) (x : X) (rest : List X) :
    transcriptObservations sideInfoAtStep pref (x :: rest) =
      let kr := sideInfoAtStep pref
      (kr.1, kr.2, x) :: transcriptObservations sideInfoAtStep (pref ++ [x]) rest := by rfl

/-- `transcriptObservations` preserves token count. -/
@[simp] theorem transcriptObservations_length {X : Type*} {r : ℕ}
    (sideInfoAtStep : List X → OTKey X r × ℝ) (pref xs : List X) :
    (transcriptObservations sideInfoAtStep pref xs).length = xs.length := by
  induction xs generalizing pref with
  | nil => simp
  | cons x rest ih => simp [ih]

/-- Incremental encoder transcript-and-tracker update upon emitting token `x_t`. -/
noncomputable def bamEncoderAdvance {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (sideInfoAtStep : List X → OTKey X bam.r × ℝ)
    (cur : List X × BAMTracker M) (x_t : X) : List X × BAMTracker M :=
  let kr := sideInfoAtStep cur.1
  (cur.1 ++ [x_t], stepBAMTracker bam hp tok kr.1 kr.2 x_t cur.2)

/-- Unapplied definitional unfolding of `bamEncoderAdvance`. -/
theorem bamEncoderAdvance_def {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (sideInfoAtStep : List X → OTKey X bam.r × ℝ) :
    bamEncoderAdvance (M := M) bam hp tok sideInfoAtStep = fun cur x_t ↦
      let kr := sideInfoAtStep cur.1
      (cur.1 ++ [x_t], stepBAMTracker bam hp tok kr.1 kr.2 x_t cur.2) := by rfl

/-- Pointwise evaluation of `bamEncoderAdvance`. -/
@[simp] theorem bamEncoderAdvance_apply {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (sideInfoAtStep : List X → OTKey X bam.r × ℝ)
    (cur : List X × BAMTracker M) (x_t : X) :
    bamEncoderAdvance bam hp tok sideInfoAtStep cur x_t =
      let kr := sideInfoAtStep cur.1
      (cur.1 ++ [x_t], stepBAMTracker bam hp tok kr.1 kr.2 x_t cur.2) := by rfl

/-- **Exact Encoder-Decoder Synchronization**: for any shared side-information schedule
`sideInfoAtStep` and emitted stegotext `xs`, the belief tracker maintained incrementally during
encoding coincides identically with `runBAMTracker` reconstructed solely from
`(sideInfoAtStep, xs)` by the black-box decoder. -/
theorem bamEncoder_tracker_eq_decoder_tracker {M X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (sideInfoAtStep : List X → OTKey X bam.r × ℝ) (pref xs : List X) (tr : BAMTracker M) :
    xs.foldl (bamEncoderAdvance bam hp tok sideInfoAtStep) (pref, tr) =
      (pref ++ xs,
        runBAMTracker bam hp tok (transcriptObservations sideInfoAtStep pref xs) tr) := by
  induction xs generalizing pref tr with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, bamEncoderAdvance_apply, transcriptObservations_cons,
      runBAMTracker_cons]
    rw [ih]; simp [List.append_assoc]

/-! ### 5. Single-Phase and Fixed-Length Ablation Baselines -/

/-- Single-phase posterior-matching stopping threshold `1 - L⁻¹`. -/
noncomputable def onePhaseThreshold (L : ℝ) : ℝ := 1 - L⁻¹

/-- Unapplied definitional unfolding of `onePhaseThreshold`. -/
theorem onePhaseThreshold_def : onePhaseThreshold = fun L : ℝ ↦ 1 - L⁻¹ := by rfl

/-- Pointwise evaluation of `onePhaseThreshold`. -/
@[simp] theorem onePhaseThreshold_apply (L : ℝ) : onePhaseThreshold L = 1 - L⁻¹ := by rfl

/-- For `2 ≤ L`, the single-phase threshold `1 - L⁻¹` lies in `[1 / 2, 1)`, guaranteeing unique
candidate selection upon threshold crossing. -/
theorem onePhaseThreshold_mem_Ico {L : ℝ} (hL : 2 ≤ L) :
    onePhaseThreshold L ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  rw [onePhaseThreshold_apply, Set.mem_Ico]
  have hinv_pos : 0 < L⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : L⁻¹ ≤ (1 / 2 : ℝ) := by rw [one_div]; exact inv_anti₀ two_pos hL
  exact ⟨by linarith, by linarith⟩

/-- Belief tracker for the single-phase posterior-matching ablation baseline (`BAM-one-phase`). -/
structure BAMOnePhaseTracker (M : Type*) where
  /-- Number of observed generated tokens `t`. -/
  step : ℕ
  /-- Current message posterior distribution `π_t : M → ℝ`. -/
  belief : M → ℝ
  /-- Committed message estimate at the first `t > 0` with `∃ m̂, π_t(m̂) > 1 - L⁻¹`. -/
  committed : Option M
  /-- Stopping time `t > 0` at which `committed` was first set. -/
  commitStep : Option ℕ

/-- Probabilistic invariant for `BAMOnePhaseTracker`. -/
def BAMOnePhaseTracker.WellFormed {M : Type*} [Fintype M] (tr : BAMOnePhaseTracker M) : Prop :=
  ProbabilityTheory.IsProbDist tr.belief ∧ ∀ m : M, 0 < tr.belief m

/-- Definitional characterization of `BAMOnePhaseTracker.WellFormed`. -/
@[simp] theorem BAMOnePhaseTracker.wellFormed_iff {M : Type*} [Fintype M]
    (tr : BAMOnePhaseTracker M) :
    tr.WellFormed ↔ ProbabilityTheory.IsProbDist tr.belief ∧ ∀ m : M, 0 < tr.belief m := by rfl

/-- Initial `BAMOnePhaseTracker` at `t = 0` with uniform prior and `committed = none`. -/
noncomputable def initBAMOnePhaseTracker (M : Type*) [Fintype M] : BAMOnePhaseTracker M :=
  { step := 0, belief := uniformMessagePrior M, committed := none, commitStep := none }

/-- Definitional unfolding of `initBAMOnePhaseTracker`. -/
theorem initBAMOnePhaseTracker_def (M : Type*) [Fintype M] : initBAMOnePhaseTracker M =
    { step := 0, belief := uniformMessagePrior M, committed := none, commitStep := none } := by rfl

/-- Single-token update for the `BAM-one-phase` ablation baseline: updates the posterior via
posterior matching and commits at the first `t > 0` where `max_m π_t(m) > 1 - L⁻¹`. -/
noncomputable def bamOnePhaseStep {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (L : ℝ) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) (tr : BAMOnePhaseTracker M) :
    BAMOnePhaseTracker M :=
  let t' := tr.step + 1
  let π' := bamCommBeliefUpdate bam hp tok k_t R_t x_t tr.belief
  match tr.committed with
  | some c => { step := t', belief := π', committed := some c, commitStep := tr.commitStep }
  | none =>
    let cand := mapDecode π'
    if onePhaseThreshold L < π' cand then
      { step := t', belief := π', committed := some cand, commitStep := some t' }
    else
      { step := t', belief := π', committed := none, commitStep := none }

/-- Applied definitional unfolding of `bamOnePhaseStep`. -/
theorem bamOnePhaseStep_def {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (L : ℝ) (tok : X ≃ Fin V)
    (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X) (tr : BAMOnePhaseTracker M) :
    bamOnePhaseStep bam hp L tok k_t R_t x_t tr =
      let t' := tr.step + 1
      let π' := bamCommBeliefUpdate bam hp tok k_t R_t x_t tr.belief
      match tr.committed with
      | some c => { step := t', belief := π', committed := some c, commitStep := tr.commitStep }
      | none =>
        let cand := mapDecode π'
        if onePhaseThreshold L < π' cand then
          { step := t', belief := π', committed := some cand, commitStep := some t' }
        else
          { step := t', belief := π', committed := none, commitStep := none } := by rfl

/-- `bamOnePhaseStep` preserves `BAMOnePhaseTracker.WellFormed` whenever `0 ≤ bam.ε < 1`. -/
theorem bamOnePhaseStep_wellFormed {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} {bam : BAMProtocol} (hp : 0 < bam.p) (hε₀ : 0 ≤ bam.ε) (hε₁ : bam.ε < 1)
    (L : ℝ) (tok : X ≃ Fin V) (k_t : OTKey X bam.r) (R_t : ℝ) (x_t : X)
    {tr : BAMOnePhaseTracker M} (htr : tr.WellFormed) :
    (bamOnePhaseStep bam hp L tok k_t R_t x_t tr).WellFormed := by
  rcases htr with ⟨hπ, hπ_pos⟩
  have hlik : ∀ m' : M,
      0 < symbolLikelihood bam.p bam.r bam.ϕ bam.ε tok k_t x_t
        (pmCodeword hp tr.belief R_t m') := fun _ ↦ symbolLikelihood_pos hp hε₀ hε₁ tok k_t x_t _
  have hπ' : ProbabilityTheory.IsProbDist
      (bamCommBeliefUpdate bam hp tok k_t R_t x_t tr.belief) := by
    rw [bamCommBeliefUpdate_def]; exact isProbDist_posteriorUpdate hπ hlik
  have hπ'_pos : ∀ m : M, 0 < bamCommBeliefUpdate bam hp tok k_t R_t x_t tr.belief m :=
    fun m ↦ by rw [bamCommBeliefUpdate_apply]; exact posteriorUpdate_pos hπ hlik (hπ_pos m)
  rw [BAMOnePhaseTracker.wellFormed_iff, bamOnePhaseStep_def]; dsimp only
  cases tr.committed with
  | some _ => exact ⟨hπ', hπ'_pos⟩
  | none => split_ifs <;> exact ⟨hπ', hπ'_pos⟩

/-- Multi-token fold of `bamOnePhaseStep` over an observation sequence. -/
noncomputable def runBAMOnePhase {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (L : ℝ) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) (tr : BAMOnePhaseTracker M) : BAMOnePhaseTracker M :=
  obs.foldl (fun cur item ↦ bamOnePhaseStep bam hp L tok item.1 item.2.1 item.2.2 cur) tr

/-- Definitional unfolding of `runBAMOnePhase`. -/
theorem runBAMOnePhase_def {M X : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (L : ℝ) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) (tr : BAMOnePhaseTracker M) :
    runBAMOnePhase bam hp L tok obs tr = obs.foldl
      (fun cur item ↦ bamOnePhaseStep bam hp L tok item.1 item.2.1 item.2.2 cur) tr := by rfl

/-- Decoder for the `BAM-one-phase` ablation baseline starting from `initBAMOnePhaseTracker M`. -/
noncomputable def bamOnePhaseDecode (M : Type*) {X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (L : ℝ) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) : M :=
  let tr := runBAMOnePhase bam hp L tok obs (initBAMOnePhaseTracker M)
  tr.committed.getD (mapDecode tr.belief)

/-- Pointwise evaluation of `bamOnePhaseDecode`. -/
@[simp] theorem bamOnePhaseDecode_apply (M : Type*) {X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (L : ℝ) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) :
    bamOnePhaseDecode M bam hp L tok obs =
      let tr := runBAMOnePhase bam hp L tok obs (initBAMOnePhaseTracker M)
      tr.committed.getD (mapDecode tr.belief) := by rfl

/-- Posterior distribution `π_{t'}` after `t'` pure posterior-matching steps without threshold
stopping or confirmation. -/
noncomputable def bamFixedLengthBelief (M : Type*) {X : Type*} [Fintype M] [LinearOrder M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (t' : ℕ) (obs : List (OTKey X bam.r × ℝ × X)) : M → ℝ :=
  (obs.take t').foldl
    (fun π item ↦ bamCommBeliefUpdate bam hp tok item.1 item.2.1 item.2.2 π)
    (uniformMessagePrior M)

/-- Definitional unfolding of `bamFixedLengthBelief`. -/
theorem bamFixedLengthBelief_def (M : Type*) {X : Type*} [Fintype M] [LinearOrder M]
    {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (t' : ℕ) (obs : List (OTKey X bam.r × ℝ × X)) :
    bamFixedLengthBelief M bam hp tok t' obs = (obs.take t').foldl
      (fun π item ↦ bamCommBeliefUpdate bam hp tok item.1 item.2.1 item.2.2 π)
      (uniformMessagePrior M) := by rfl

/-- Decoder for the `BAM-fixed-length` ablation baseline committing via MAP decoding
`m̂ = argmax_m π_{t'}(m)` at fixed token length `t'`. -/
noncomputable def bamFixedLengthDecode (M : Type*) {X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (t' : ℕ) (obs : List (OTKey X bam.r × ℝ × X)) : M :=
  mapDecode (bamFixedLengthBelief M bam hp tok t' obs)

/-- Pointwise evaluation of `bamFixedLengthDecode`. -/
@[simp] theorem bamFixedLengthDecode_apply (M : Type*) {X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (t' : ℕ) (obs : List (OTKey X bam.r × ℝ × X)) :
    bamFixedLengthDecode M bam hp tok t' obs =
      mapDecode (bamFixedLengthBelief M bam hp tok t' obs) := by rfl

private theorem runBAMOnePhase_belief_eq_foldl {M X : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (L : ℝ) (tok : X ≃ Fin V)
    (obs : List (OTKey X bam.r × ℝ × X)) (tr : BAMOnePhaseTracker M) :
    (runBAMOnePhase bam hp L tok obs tr).belief =
      obs.foldl (fun π item ↦ bamCommBeliefUpdate bam hp tok item.1 item.2.1 item.2.2 π)
        tr.belief := by
  induction obs generalizing tr with
  | nil => rfl
  | cons item rest ih =>
    have hstep_belief : (bamOnePhaseStep bam hp L tok item.1 item.2.1 item.2.2 tr).belief =
        bamCommBeliefUpdate bam hp tok item.1 item.2.1 item.2.2 tr.belief := by
      rw [bamOnePhaseStep_def]; dsimp only
      cases tr.committed with | some _ => rfl | none => split_ifs <;> rfl
    change (runBAMOnePhase bam hp L tok rest
      (bamOnePhaseStep bam hp L tok item.1 item.2.1 item.2.2 tr)).belief = _
    rw [ih, hstep_belief]; rfl

/-- Whenever `BAM-one-phase` does not cross `1 - L⁻¹` within the first `t'` tokens, its fallback
estimate on `obs.take t'` coincides identically with `bamFixedLengthDecode` at length `t'`. -/
theorem bamOnePhaseDecode_take_eq_bamFixedLengthDecode (M : Type*) {X : Type*} [Fintype M]
    [LinearOrder M] [Nonempty M] {V : ℕ} (bam : BAMProtocol) (hp : 0 < bam.p) (L : ℝ)
    (tok : X ≃ Fin V) (t' : ℕ) (obs : List (OTKey X bam.r × ℝ × X))
    (hnone : (runBAMOnePhase bam hp L tok (obs.take t') (initBAMOnePhaseTracker M)).committed =
      none) :
    bamOnePhaseDecode M bam hp L tok (obs.take t') = bamFixedLengthDecode M bam hp tok t' obs := by
  rw [bamOnePhaseDecode_apply, bamFixedLengthDecode_apply]; dsimp only
  rw [hnone, Option.getD_none, runBAMOnePhase_belief_eq_foldl]; rfl

end Papers.arxiv_2609_24994
