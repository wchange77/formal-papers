module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Tyler Kann, Teodora Baluta,
   Matthieu R. Bloch, "Covert Multi-bit LLM Watermarking: An Information Theory and Coding
   Approach", arXiv:2605.16709 (v1), https://arxiv.org/abs/2605.16709. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16709.ConverseBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse Proof and Single-Letter Capacity Attainment for Covert Multi-Bit Watermarking

Formalization of the time-sharing step, Carathéodory support reduction, simplex compactness,
joint `(R, R_K)` converse theorem (`exists_covertSingleLetter_of_isAchievableRatePair`),
operational-to-single-letter capacity upper bound
(`covertWatermarkCapacity_le_singleLetterCapacity`), and attainment of `singleLetterCapacity`
(`exists_maximizer_singleLetterCapacity`) from `appendix.tex`
(Section B, lines 85–149) and `Twocolumn.tex` (Theorem 1, lines 210–231). All results in this
module are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

/-! ### 1. Cardinality bounds, uniform time-sharing law, and TV bounds -/

section TimeSharing

/-- Carathéodory-reduced auxiliary alphabet size `|X| |S| + 3` for the joint `(R, R_K)` converse.
-/
def reducedAuxCard (X S : Type*) [Fintype X] [Fintype S] : ℕ :=
  Fintype.card X * Fintype.card S + 3

/-- Definitional unfolding of `reducedAuxCard`. -/
lemma reducedAuxCard_def (X S : Type*) [Fintype X] [Fintype S] :
    reducedAuxCard X S = Fintype.card X * Fintype.card S + 3 := by rfl

/-- Carathéodory-reduced auxiliary alphabet size `|X| |S| + 2` for `singleLetterCapacity`. -/
def capAuxCard (X S : Type*) [Fintype X] [Fintype S] : ℕ :=
  Fintype.card X * Fintype.card S + 2

/-- Definitional unfolding of `capAuxCard`. -/
lemma capAuxCard_def (X S : Type*) [Fintype X] [Fintype S] :
    capAuxCard X S = Fintype.card X * Fintype.card S + 2 := by rfl

/-- Time-shared joint distribution over `((Q, U_Q), (X_Q, S_Q))` for blocklength `n > 0`. -/
def timeSharedJointPMF {X S U : Type*} {n ℓ r : ℕ} (hn : 0 < n) (pS : PMF S)
    (C : WatermarkBlockCode X S U n ℓ r) :
    PMF ((Fin n × UTime n ℓ r S X) × X × S) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (PMF.uniformFintype (Fin n)).bind fun q ↦
    (inducedCodeJointPMF pS C).map fun ω ↦ ((q, uVar q ω), (xVar q ω, sVar q ω))

/-- Definitional unfolding of `timeSharedJointPMF`. -/
lemma timeSharedJointPMF_def {X S U : Type*} {n ℓ r : ℕ} (hn : 0 < n) (pS : PMF S)
    (C : WatermarkBlockCode X S U n ℓ r) :
    timeSharedJointPMF hn pS C =
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      (PMF.uniformFintype (Fin n)).bind fun q ↦
        (inducedCodeJointPMF pS C).map fun ω ↦ ((q, uVar q ω), (xVar q ω, sVar q ω)) := by rfl

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma pmfTVDist_bind_bind_le {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f g : α → PMF β) :
    pmfTVDist (μ.bind f) (μ.bind g) ≤ ∑ a : α, (μ a).toReal * pmfTVDist (f a) (g a) := by
  have hl1 : pmfL1Dist (μ.bind f) (μ.bind g) ≤
      ∑ a : α, (μ a).toReal * pmfL1Dist (f a) (g a) := by
    rw [pmfL1Dist_def]
    have hpt (b : β) : |((μ.bind f) b).toReal - ((μ.bind g) b).toReal| ≤
        ∑ a : α, (μ a).toReal * |(f a b).toReal - (g a b).toReal| := by
      have hbind (h : α → PMF β) :
          ((μ.bind h) b).toReal = ∑ a : α, (μ a).toReal * (h a b).toReal := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦
          ENNReal.mul_ne_top (μ.apply_ne_top a) ((h a).apply_ne_top b)]
        exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
      rw [hbind f, hbind g, ← Finset.sum_sub_distrib]
      calc |∑ a : α, ((μ a).toReal * (f a b).toReal - (μ a).toReal * (g a b).toReal)|
          ≤ ∑ a : α, |(μ a).toReal * (f a b).toReal - (μ a).toReal * (g a b).toReal| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : α, (μ a).toReal * |(f a b).toReal - (g a b).toReal| :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc ∑ b : β, |((μ.bind f) b).toReal - ((μ.bind g) b).toReal|
        ≤ ∑ b : β, ∑ a : α, (μ a).toReal * |(f a b).toReal - (g a b).toReal| :=
          Finset.sum_le_sum fun b _ ↦ hpt b
      _ = ∑ a : α, (μ a).toReal * pmfL1Dist (f a) (g a) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, pmfL1Dist_def]
  simp only [pmfTVDist_eq_pmfL1Dist_div_two]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hl1 (by norm_num)

private lemma map_eval_pmf_pi {α : Type*} [Finite α] (μ₀ : PMF α) {n : ℕ} (i : Fin n) :
    (PMF.pi fun _ : Fin n ↦ μ₀).map (fun f ↦ f i) = μ₀ := by
  classical
  let _ := Fintype.ofFinite α
  ext a
  rw [PMF.map_apply, tsum_fintype]
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm (a₀ : α) (g : ∀ j : {j : Fin n // j ≠ i}, α) :
      (if a = eqv (a₀, g) i then PMF.pi (fun _ : Fin n ↦ μ₀) (eqv (a₀, g)) else 0) =
        if a = a₀ then μ₀ a₀ * ∏ j : {j : Fin n // j ≠ i}, μ₀ (g j) else 0 := by
    have hi : eqv (a₀, g) i = a₀ := by simp [eqv]
    rw [hi]; split_ifs with ha
    · rw [PMF.pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi]
      congr 1
      let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
        ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
          fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Finset.prod_coe_sort (Finset.univ.erase i), ← esub.symm.prod_comp]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [eqv, esub, j.2]
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, ← Finset.mul_sum]
    have hrest : (∑ g : ∀ j : {j : Fin n // j ≠ i}, α,
        ∏ j : {j : Fin n // j ≠ i}, μ₀ (g j)) = 1 := by
      have hpi : ∀ g : ∀ j : {j : Fin n // j ≠ i}, α,
          ∏ j : {j : Fin n // j ≠ i}, μ₀ (g j) =
            PMF.pi (fun _ : {j : Fin n // j ≠ i} ↦ μ₀) g := fun g ↦ (PMF.pi_apply _ g).symm
      simp_rw [hpi]
      simpa [tsum_fintype] using (PMF.pi fun _ : {j : Fin n // j ≠ i} ↦ μ₀).tsum_coe
    rw [hrest, mul_one]
  · intro a₀ _ ha₀; simp [Ne.symm ha₀]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma map_sVar_inducedCodeJointPMF {X S U : Type*} [Finite S] {n ℓ r : ℕ}
    (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) (i : Fin n) :
    (inducedCodeJointPMF pS C).map (sVar i) = pS := by
  have hscomp : (sVar i : CodeSpace X S n ℓ r → S) =
      (fun sSeq : Fin n → S ↦ sSeq i) ∘ fun z ↦ z.2.2.1 :=
    funext fun ω ↦ sVar_def i ω
  rw [hscomp, ← PMF.map_comp, inducedCodeJointPMF_map_state, stateSeqPMF_def, map_eval_pmf_pi]

private lemma map_coord_baseJointPMF {X S : Type*} [Finite X] [Finite S] {n : ℕ}
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) (i : Fin n) :
    (baseJointPMF pS pXGivenS n).map (fun p ↦ (p.2 i, p.1 i)) =
      (channelJointPMF pS pXGivenS).map Prod.swap := by
  have hcomp : (fun p : (Fin n → S) × (Fin n → X) ↦ (p.2 i, p.1 i)) =
      Prod.swap ∘ (fun f : Fin n → S × X ↦ f i) ∘ seqProdEquiv S X n :=
    funext fun p ↦ by simp
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, baseJointPMF_map_seqProdEquiv, map_eval_pmf_pi]

private lemma map_state_timeSharedJointPMF {X S U : Type*} [Finite S] {n ℓ r : ℕ}
    (hn : 0 < n) (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (timeSharedJointPMF hn pS C).map (fun z ↦ z.2.2) = pS := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [timeSharedJointPMF_def]; dsimp only; rw [PMF.map_bind]
  have hrow (q : Fin n) : ((inducedCodeJointPMF pS C).map
      fun ω ↦ ((q, uVar q ω), (xVar q ω, sVar q ω))).map (fun z ↦ z.2.2) = pS := by
    rw [PMF.map_comp]; exact map_sVar_inducedCodeJointPMF pS C q
  simp_rw [hrow]; exact PMF.bind_const _ pS

private def timeSharedBase {X S : Type*} {n : ℕ} (hn : 0 < n) (pS : PMF S)
    (pXGivenS : DiscreteChannel S X) : PMF (Fin n × X × S) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (PMF.uniformFintype (Fin n)).bind fun q ↦
    ((channelJointPMF pS pXGivenS).map Prod.swap).map (Prod.mk q)

private lemma pmfTVDist_timeShared_qx_base {X S U : Type*} [Fintype X] [Fintype S]
    {n ℓ r : ℕ} (hn : 0 < n) (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (C : WatermarkBlockCode X S U n ℓ r) :
    pmfTVDist ((timeSharedJointPMF hn pS C).map (fun z ↦ (z.1.1, z.2)))
        (timeSharedBase hn pS pXGivenS) ≤
      watermarkMaxCovertTV pS pXGivenS C := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlhs : (timeSharedJointPMF hn pS C).map (fun z ↦ (z.1.1, z.2)) =
      (PMF.uniformFintype (Fin n)).bind fun q ↦
        ((inducedCodeJointPMF pS C).map (fun z ↦ (z.2.2.1, z.2.2.2))).map
          fun p ↦ (q, (p.2 q, p.1 q)) := by
    rw [timeSharedJointPMF_def]; dsimp only; rw [PMF.map_bind]
    congr 1; funext q; rw [PMF.map_comp, PMF.map_comp]
    congr 1; funext ω; simp [xVar_def, sVar_def]
  have hrhs : timeSharedBase hn pS pXGivenS =
      (PMF.uniformFintype (Fin n)).bind fun q ↦
        (baseJointPMF pS pXGivenS n).map fun p ↦ (q, (p.2 q, p.1 q)) := by
    dsimp only [timeSharedBase]
    congr 1; funext q; rw [← map_coord_baseJointPMF pS pXGivenS q, PMF.map_comp]; rfl
  rw [hlhs, hrhs]
  refine (pmfTVDist_bind_bind_le _ _ _).trans ?_
  calc ∑ q : Fin n, ((PMF.uniformFintype (Fin n) q).toReal *
        pmfTVDist (((inducedCodeJointPMF pS C).map (fun z ↦ (z.2.2.1, z.2.2.2))).map
            fun p ↦ (q, (p.2 q, p.1 q)))
          ((baseJointPMF pS pXGivenS n).map fun p ↦ (q, (p.2 q, p.1 q))))
      ≤ ∑ q : Fin n, ((PMF.uniformFintype (Fin n) q).toReal *
          pmfTVDist ((inducedCodeJointPMF pS C).map (fun z ↦ (z.2.2.1, z.2.2.2)))
            (baseJointPMF pS pXGivenS n)) :=
        Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (pmfTVDist_map_contraction _ _ _) ENNReal.toReal_nonneg
    _ ≤ ∑ q : Fin n,
          ((PMF.uniformFintype (Fin n) q).toReal * watermarkMaxCovertTV pS pXGivenS C) :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (pmfTVDist_inducedCodeSX_le_watermarkMaxCovertTV pS pXGivenS C) ENNReal.toReal_nonneg
    _ = watermarkMaxCovertTV pS pXGivenS C := by
        rw [← Finset.sum_mul, (PMF.uniformFintype (Fin n)).sum_toReal_eq_one, one_mul]

/-- Marginal total-variation distance between `(timeSharedJointPMF hn pS C).map Prod.snd` and
`(channelJointPMF pS pXGivenS).map Prod.swap` is bounded by `watermarkMaxCovertTV pS pXGivenS C`. -/
theorem pmfTVDist_timeShared_snd_le {X S U : Type*} [Fintype X] [Fintype S] {n ℓ r : ℕ}
    (hn : 0 < n) (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (C : WatermarkBlockCode X S U n ℓ r) :
    pmfTVDist ((timeSharedJointPMF hn pS C).map Prod.snd)
        ((channelJointPMF pS pXGivenS).map Prod.swap) ≤
      watermarkMaxCovertTV pS pXGivenS C := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : (timeSharedJointPMF hn pS C).map Prod.snd =
      ((timeSharedJointPMF hn pS C).map (fun z ↦ (z.1.1, z.2))).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have h2 : (timeSharedBase hn pS pXGivenS).map Prod.snd =
      (channelJointPMF pS pXGivenS).map Prod.swap := by
    dsimp only [timeSharedBase]; rw [PMF.map_bind]
    have hrow : ∀ q : Fin n,
        (((channelJointPMF pS pXGivenS).map Prod.swap).map (Prod.mk q)).map Prod.snd =
          (channelJointPMF pS pXGivenS).map Prod.swap := fun q ↦ by
      rw [PMF.map_comp]; exact PMF.map_id _
    simp_rw [hrow]; exact PMF.bind_const _ _
  rw [h1, ← h2]
  exact (pmfTVDist_map_contraction _ _ Prod.snd).trans
    (pmfTVDist_timeShared_qx_base hn pS pXGivenS C)

end TimeSharing

/-! ### 2. Time-sharing entropy identities and rate/covertness inequalities -/

section TimeSharingBounds

private lemma mixPMF_apply_eq {n : ℕ} [Nonempty (Fin n)] {γ : Type*} (G : Fin n → PMF γ)
    (q : Fin n) (c : γ) :
    ((PMF.uniformFintype (Fin n)).bind fun q' ↦ (G q').map (Prod.mk q')) (q, c) =
      (n : ℝ≥0∞)⁻¹ * G q c := by
  classical
  rw [PMF.bind_apply, tsum_eq_single q]
  · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_eq_single c]
    · simp
    · intro c' hc'; simp [Ne.symm hc']
  · intro q' hq'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun c' ↦ by simp [Ne.symm hq'], mul_zero]

private lemma pmfShannonEntropyReal_uniform_bind {n : ℕ} [Nonempty (Fin n)] {γ : Type*}
    [Fintype γ] (G : Fin n → PMF γ) :
    pmfShannonEntropyReal
        ((PMF.uniformFintype (Fin n)).bind fun q ↦ (G q).map (Prod.mk q)) =
      pmfShannonEntropyReal (PMF.uniformFintype (Fin n)) +
        ∑ q : Fin n, (n : ℝ)⁻¹ * pmfShannonEntropyReal (G q) := by
  classical
  have hn : 0 < n := by
    simpa [Fintype.card_fin] using Fintype.card_pos (α := Fin n)
  let mix := (PMF.uniformFintype (Fin n)).bind fun q ↦ (G q).map (Prod.mk q)
  have hfst : mix.map Prod.fst = PMF.uniformFintype (Fin n) := by
    rw [PMF.map_bind]
    have hrow : (fun q : Fin n ↦ ((G q).map (Prod.mk q)).map Prod.fst) = PMF.pure :=
      funext fun q ↦ by
        rw [PMF.map_comp, show Prod.fst ∘ Prod.mk q = Function.const γ q from rfl, PMF.map_const]
    rw [hrow, PMF.bind_pure]
  have hgrp := pmfShannonEntropyReal_grouping mix Prod.fst
  refine hgrp.trans ?_
  have hfst_ent : pmfShannonEntropyReal (mix.map Prod.fst) =
      pmfShannonEntropyReal (PMF.uniformFintype (Fin n)) := by rw [hfst]
  rw [hfst_ent]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq_ne : PMF.uniformFintype (Fin n) q ≠ 0 := by
    rw [PMF.uniformFintype_apply, Fintype.card_fin]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  have hq_mix : mix.map Prod.fst q ≠ 0 := by rw [hfst]; exact hq_ne
  rw [dite_eq_left hq_mix]
  have htoReal : (mix.map Prod.fst q).toReal = (n : ℝ)⁻¹ := by
    rw [hfst, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hfiber_snd : (mix.fiberCond Prod.fst q hq_mix).map Prod.snd = G q := by
    ext c
    rw [PMF.map_snd_apply_fintype, Finset.sum_eq_single q]
    · have hmem : (q, c) ∈ Prod.fst ⁻¹' ({q} : Set (Fin n)) := rfl
      rw [PMF.fiberCond_apply, Set.indicator_of_mem hmem, hfst, PMF.uniformFintype_apply,
        Fintype.card_fin, mixPMF_apply_eq G q c, inv_inv, mul_comm ((n : ℝ≥0∞)⁻¹), mul_assoc,
        ENNReal.inv_mul_cancel (by simp [hn.ne']) (ENNReal.natCast_ne_top n), mul_one]
    · intro q' _ hq'; simp [PMF.fiberCond_apply, hq']
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hent : pmfShannonEntropyReal (mix.fiberCond Prod.fst q hq_mix) =
      pmfShannonEntropyReal (G q) := by
    rw [← hfiber_snd]
    refine ((pmfShannonEntropyReal_map_eq_iff _ _).2 ?_).symm
    rintro ⟨q₁, c₁⟩ hc₁ ⟨q₂, c₂⟩ hc₂ heq
    rw [PMF.support_fiberCond] at hc₁ hc₂
    exact Prod.ext (hc₁.1.trans hc₂.1.symm) heq
  rw [htoReal, hent]

private lemma condEntropyRVReal_timeShared {X S U α β : Type*} [Finite X] [Finite S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {n ℓ r : ℕ} (hn : 0 < n) (pS : PMF S)
    (C : WatermarkBlockCode X S U n ℓ r)
    (fA : UTime n ℓ r S X × X × S → α) (fB : UTime n ℓ r S X × X × S → β) :
    condEntropyRVReal (fun z ↦ fA (z.1.2, z.2)) (fun z ↦ (z.1.1, fB (z.1.2, z.2)))
        (timeSharedJointPMF hn pS C).toMeasure =
      (1 / (n : ℝ)) * ∑ q : Fin n,
        condEntropyRVReal (fun ω ↦ fA (uVar q ω, xVar q ω, sVar q ω))
          (fun ω ↦ fB (uVar q ω, xVar q ω, sVar q ω)) (inducedCodeJointPMF pS C).toMeasure := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite S
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let pT := timeSharedJointPMF hn pS C
  let P := (inducedCodeJointPMF pS C).toMeasure
  let G₁ : Fin n → PMF (α × β) := fun q ↦
    (inducedCodeJointPMF pS C).map fun ω ↦
      (fA (uVar q ω, xVar q ω, sVar q ω), fB (uVar q ω, xVar q ω, sVar q ω))
  let G₂ : Fin n → PMF β := fun q ↦
    (inducedCodeJointPMF pS C).map fun ω ↦ fB (uVar q ω, xVar q ω, sVar q ω)
  have hmap1 : pT.map (fun z ↦ (z.1.1, (fA (z.1.2, z.2), fB (z.1.2, z.2)))) =
      (PMF.uniformFintype (Fin n)).bind fun q ↦ (G₁ q).map (Prod.mk q) := by
    dsimp only [pT]; rw [timeSharedJointPMF_def]; dsimp only; rw [PMF.map_bind]
    congr 1; funext q; rw [PMF.map_comp, PMF.map_comp]; rfl
  have hmap2 : pT.map (fun z ↦ (z.1.1, fB (z.1.2, z.2))) =
      (PMF.uniformFintype (Fin n)).bind fun q ↦ (G₂ q).map (Prod.mk q) := by
    dsimp only [pT]; rw [timeSharedJointPMF_def]; dsimp only; rw [PMF.map_bind]
    congr 1; funext q; rw [PMF.map_comp, PMF.map_comp]; rfl
  let U : ((Fin n × UTime n ℓ r S X) × X × S) → α := fun z ↦ fA (z.1.2, z.2)
  let V : ((Fin n × UTime n ℓ r S X) × X × S) → Fin n × β := fun z ↦ (z.1.1, fB (z.1.2, z.2))
  have hchain := shannonEntropyRVReal_prod_eq_right
    (measurable_of_finite U).aemeasurable (measurable_of_finite V).aemeasurable (P := pT.toMeasure)
  let e : α × (Fin n × β) ≃ᵐ Fin n × (α × β) :=
    ⟨⟨fun p ↦ (p.2.1, (p.1, p.2.2)), fun p ↦ (p.2.1, (p.1, p.2.2)),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩,
      measurable_of_finite _, measurable_of_finite _⟩
  have hH1 : shannonEntropyRVReal (fun z ↦ (U z, V z)) pT.toMeasure =
      pmfShannonEntropyReal (PMF.uniformFintype (Fin n)) +
        ∑ q : Fin n, (n : ℝ)⁻¹ * pmfShannonEntropyReal (G₁ q) := by
    rw [← shannonEntropyRVReal_comp_equiv e (measurable_of_finite _).aemeasurable,
      shannonEntropyRVReal_def, show (e ∘ fun z ↦ (U z, V z)) =
        fun z ↦ (z.1.1, (fA (z.1.2, z.2), fB (z.1.2, z.2))) from rfl,
      PMF.toMeasure_map _ _ (measurable_of_finite _), hmap1, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_uniform_bind G₁]
  have hH2 : shannonEntropyRVReal V pT.toMeasure =
      pmfShannonEntropyReal (PMF.uniformFintype (Fin n)) +
        ∑ q : Fin n, (n : ℝ)⁻¹ * pmfShannonEntropyReal (G₂ q) := by
    rw [shannonEntropyRVReal_def, show V = fun z ↦ (z.1.1, fB (z.1.2, z.2)) from rfl,
      PMF.toMeasure_map _ _ (measurable_of_finite _), hmap2, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_uniform_bind G₂]
  have hq_eq (q : Fin n) :
      pmfShannonEntropyReal (G₁ q) - pmfShannonEntropyReal (G₂ q) =
        condEntropyRVReal (fun ω ↦ fA (uVar q ω, xVar q ω, sVar q ω))
          (fun ω ↦ fB (uVar q ω, xVar q ω, sVar q ω)) P := by
    have hcq := shannonEntropyRVReal_prod_eq_right
      (measurable_of_finite (fun ω ↦ fA (uVar q ω, xVar q ω, sVar q ω))).aemeasurable
      (measurable_of_finite (fun ω ↦ fB (uVar q ω, xVar q ω, sVar q ω))).aemeasurable (P := P)
    have hg1 : pmfShannonEntropyReal (G₁ q) =
        shannonEntropyRVReal (fun ω ↦
          (fA (uVar q ω, xVar q ω, sVar q ω), fB (uVar q ω, xVar q ω, sVar q ω))) P := by
      rw [shannonEntropyRVReal_def,
        PMF.toMeasure_map _ _ (measurable_of_finite _), shannonEntropyReal_toMeasure]
    have hg2 : pmfShannonEntropyReal (G₂ q) =
        shannonEntropyRVReal (fun ω ↦ fB (uVar q ω, xVar q ω, sVar q ω)) P := by
      rw [shannonEntropyRVReal_def,
        PMF.toMeasure_map _ _ (measurable_of_finite _), shannonEntropyReal_toMeasure]
    rw [hg1, hg2]; linarith
  have hdiff : condEntropyRVReal U V pT.toMeasure =
      (1 / (n : ℝ)) * ∑ q : Fin n,
        (pmfShannonEntropyReal (G₁ q) - pmfShannonEntropyReal (G₂ q)) := by
    rw [show condEntropyRVReal U V pT.toMeasure =
        shannonEntropyRVReal (fun z ↦ (U z, V z)) pT.toMeasure - shannonEntropyRVReal V pT.toMeasure
      by linarith, hH1, hH2]
    have h0 : pmfShannonEntropyReal (PMF.uniformFintype (Fin n)) +
        (∑ q : Fin n, (n : ℝ)⁻¹ * pmfShannonEntropyReal (G₁ q)) -
        (pmfShannonEntropyReal (PMF.uniformFintype (Fin n)) +
        ∑ q : Fin n, (n : ℝ)⁻¹ * pmfShannonEntropyReal (G₂ q)) =
        ∑ q : Fin n, (n : ℝ)⁻¹ *
          (pmfShannonEntropyReal (G₁ q) - pmfShannonEntropyReal (G₂ q)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ (mul_sub _ _ _).symm
    exact h0.trans (by rw [one_div, Finset.mul_sum])
  rw [hdiff]
  exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ hq_eq q)

private lemma condEntropyRVReal_comp_injective_right' {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {g : β → γ} (hg : Function.Injective g) :
    condEntropyRVReal U (g ∘ V) P = condEntropyRVReal U V P := by
  have hgm : Measurable g := measurable_of_finite g
  have hp := shannonEntropyRVReal_prod_eq_right hU (hgm.comp_aemeasurable hV)
  have hq := shannonEntropyRVReal_prod_eq_right hU hV
  have hsnd : shannonEntropyRVReal (g ∘ V) P = shannonEntropyRVReal V P := by
    have hV_prob : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV).2 ‹_›
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      ← AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hV]
    conv_lhs => rw [← (P.map V).toPMF_toMeasure, PMF.toMeasure_map _ _ hgm,
      shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hg]
    conv_rhs => rw [← (P.map V).toPMF_toMeasure, shannonEntropyReal_toMeasure]
  have hprod : shannonEntropyRVReal (fun ω ↦ (U ω, (g ∘ V) ω)) P =
      shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P := by
    have hinj : Function.Injective (Prod.map (id : α → α) g) := Function.injective_id.prodMap hg
    have hm : Measurable (Prod.map (id : α → α) g) := measurable_of_finite _
    have hUV_prob : IsProbabilityMeasure (P.map fun ω ↦ (U ω, V ω)) :=
      (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV)).2 ‹_›
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
      show (fun ω ↦ (U ω, (g ∘ V) ω)) = Prod.map id g ∘ fun ω ↦ (U ω, V ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hU.prodMk hV)]
    conv_lhs => rw [← (P.map fun ω ↦ (U ω, V ω)).toPMF_toMeasure, PMF.toMeasure_map _ _ hm,
      shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hinj]
    conv_rhs => rw [← (P.map fun ω ↦ (U ω, V ω)).toPMF_toMeasure, shannonEntropyReal_toMeasure]
  linarith

private lemma timeShared_gp_le {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (hn : 0 < n) (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (1 / (n : ℝ)) * ∑ i : Fin n,
        ((mutualInfoRV (uVar i) (xVar i) (inducedCodeJointPMF pS C).toMeasure).toReal -
          (mutualInfoRV (uVar i) (sVar i) (inducedCodeJointPMF pS C).toMeasure).toReal) /
          Real.log 2 ≤
      miUX (timeSharedJointPMF hn pS C) - miUS (timeSharedJointPMF hn pS C) := by
  let pT := timeSharedJointPMF hn pS C
  let μT := pT.toMeasure
  let P := (inducedCodeJointPMF pS C).toMeasure
  have hQ_ae : AEMeasurable (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ z.1.1) μT :=
    (measurable_of_finite _).aemeasurable
  have hU_ae : AEMeasurable (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ z.1) μT :=
    (measurable_of_finite _).aemeasurable
  have hX_ae : AEMeasurable (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ z.2.1) μT :=
    (measurable_of_finite _).aemeasurable
  have hS_ae : AEMeasurable (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ z.2.2) μT :=
    (measurable_of_finite _).aemeasurable
  have hHX_Q : condEntropyRVReal (fun z ↦ z.2.1) (fun z ↦ z.1.1) μT =
      (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropyRVReal (xVar i) P := by
    have h1 := condEntropyRVReal_timeShared hn pS C (fun p ↦ p.2.1) (fun _ ↦ ())
    have hunit : (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ (z.1.1, ())) =
        (fun q : Fin n ↦ (q, ())) ∘ fun z ↦ z.1.1 := rfl
    rw [hunit, condEntropyRVReal_comp_injective_right' hX_ae hQ_ae (fun _ _ h ↦ (Prod.mk.inj h).1)]
      at h1
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact condEntropyRVReal_const_right () (measurable_of_finite (xVar i)).aemeasurable
  have hHX_QU : condEntropyRVReal (fun z ↦ z.2.1) (fun z ↦ z.1) μT =
      (1 / (n : ℝ)) * ∑ i : Fin n, condEntropyRVReal (xVar i) (uVar i) P :=
    condEntropyRVReal_timeShared hn pS C (fun p ↦ p.2.1) (fun p ↦ p.1)
  have hHS_Q : condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1.1) μT =
      (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropyRVReal (sVar i) P := by
    have h1 := condEntropyRVReal_timeShared hn pS C (fun p ↦ p.2.2) (fun _ ↦ ())
    have hunit : (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ (z.1.1, ())) =
        (fun q : Fin n ↦ (q, ())) ∘ fun z ↦ z.1.1 := rfl
    rw [hunit, condEntropyRVReal_comp_injective_right' hS_ae hQ_ae (fun _ _ h ↦ (Prod.mk.inj h).1)]
      at h1
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact condEntropyRVReal_const_right () (measurable_of_finite (sVar i)).aemeasurable
  have hHS_QU : condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1) μT =
      (1 / (n : ℝ)) * ∑ i : Fin n, condEntropyRVReal (sVar i) (uVar i) P :=
    condEntropyRVReal_timeShared hn pS C (fun p ↦ p.2.2) (fun p ↦ p.1)
  have hHS_eq : condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1.1) μT =
      shannonEntropyRVReal (fun z ↦ z.2.2) μT := by
    have hSi (i : Fin n) : shannonEntropyRVReal (sVar i) P = pmfShannonEntropyReal pS := by
      rw [shannonEntropyRVReal_def, show P.map (sVar i) = pS.toMeasure by
        rw [PMF.toMeasure_map _ _ (measurable_of_finite _), map_sVar_inducedCodeJointPMF],
        shannonEntropyReal_toMeasure]
    have hST : shannonEntropyRVReal (fun z ↦ z.2.2) μT = pmfShannonEntropyReal pS := by
      rw [shannonEntropyRVReal_def, show μT.map (fun z ↦ z.2.2) = pS.toMeasure by
        rw [PMF.toMeasure_map _ _ (measurable_of_finite _), map_state_timeSharedJointPMF],
        shannonEntropyReal_toMeasure]
    rw [hHS_Q, hST]
    simp_rw [hSi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  have hHX_le : condEntropyRVReal (fun z ↦ z.2.1) (fun z ↦ z.1.1) μT ≤
      shannonEntropyRVReal (fun z ↦ z.2.1) μT :=
    condEntropyRVReal_le_shannonEntropyRVReal hX_ae hQ_ae
  have hmi_x (i : Fin n) :
      (mutualInfoRV (uVar i) (xVar i) P).toReal =
        shannonEntropyRVReal (xVar i) P - condEntropyRVReal (xVar i) (uVar i) P := by
    rw [mutualInfoRV_comm (measurable_of_finite (uVar i)).aemeasurable
        (measurable_of_finite (xVar i)).aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        (measurable_of_finite (xVar i)).aemeasurable (measurable_of_finite (uVar i)).aemeasurable]
  have hmi_s (i : Fin n) :
      (mutualInfoRV (uVar i) (sVar i) P).toReal =
        shannonEntropyRVReal (sVar i) P - condEntropyRVReal (sVar i) (uVar i) P := by
    rw [mutualInfoRV_comm (measurable_of_finite (uVar i)).aemeasurable
        (measurable_of_finite (sVar i)).aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        (measurable_of_finite (sVar i)).aemeasurable (measurable_of_finite (uVar i)).aemeasurable]
  have hmiUX : miUX pT =
      (shannonEntropyRVReal (fun z ↦ z.2.1) μT -
        condEntropyRVReal (fun z ↦ z.2.1) (fun z ↦ z.1) μT) / Real.log 2 := by
    rw [miUX_eq_toReal_mutualInfoRV, mutualInfoRV_comm hU_ae hX_ae,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX_ae hU_ae]
  have hmiUS : miUS pT =
      (shannonEntropyRVReal (fun z ↦ z.2.2) μT -
        condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1) μT) / Real.log 2 := by
    rw [miUS_eq_toReal_mutualInfoRV, mutualInfoRV_comm hU_ae hS_ae,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS_ae hU_ae]
  have hsum_eq : (1 / (n : ℝ)) * ∑ i : Fin n,
      ((mutualInfoRV (uVar i) (xVar i) P).toReal -
        (mutualInfoRV (uVar i) (sVar i) P).toReal) / Real.log 2 =
      ((condEntropyRVReal (fun z ↦ z.2.1) (fun z ↦ z.1.1) μT -
        condEntropyRVReal (fun z ↦ z.2.1) (fun z ↦ z.1) μT) -
        (condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1.1) μT -
        condEntropyRVReal (fun z ↦ z.2.2) (fun z ↦ z.1) μT)) / Real.log 2 := by
    simp_rw [hmi_x, hmi_s, ← Finset.sum_div, ← mul_div_assoc]
    congr 1; simp only [Finset.sum_sub_distrib, mul_sub]; rw [hHX_Q, hHX_QU, hHS_Q, hHS_QU]
  rw [hsum_eq, hmiUX, hmiUS, ← sub_div, hHS_eq]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le

private lemma condMutualInfoRVReal_timeSharedBase_eq_zero {X S : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n : ℕ} (hn : 0 < n) (pS : PMF S) (pXGivenS : DiscreteChannel S X) :
    condMutualInfoRVReal (fun w : Fin n × X × S ↦ w.1) (fun w ↦ w.2.1) (fun w ↦ w.2.2)
      (timeSharedBase hn pS pXGivenS).toMeasure = 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bPMF := timeSharedBase hn pS pXGivenS
  let B := bPMF.toMeasure
  have hprod : B = (PMF.uniformFintype (Fin n)).toMeasure.prod
      ((channelJointPMF pS pXGivenS).map Prod.swap).toMeasure := by
    rw [Measure.ext_iff_singleton]
    rintro ⟨q, x, s⟩
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    classical
    dsimp only [bPMF, timeSharedBase]
    rw [PMF.bind_apply, tsum_eq_single q]
    · rw [PMF.map_apply, tsum_eq_single (x, s)]
      · simp
      · intro p hp; simp [Ne.symm hp]
    · intro q' hq'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun p ↦ by simp [Ne.symm hq'], mul_zero]
  have hind_xs : (fun w : Fin n × X × S ↦ w.1) ⟂ᵢ[B] (fun w ↦ w.2) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable,
      show (fun w : Fin n × X × S ↦ (w.1, w.2)) = id from funext fun ⟨_, _⟩ ↦ rfl,
      Measure.map_id, hprod]
    simp [Measure.map_fst_prod, Measure.map_snd_prod]
  have hind_s : (fun w : Fin n × X × S ↦ w.1) ⟂ᵢ[B] (fun w ↦ w.2.2) :=
    hind_xs.comp (measurable_of_finite id) (measurable_of_finite Prod.snd)
  have hQ : AEMeasurable (fun w : Fin n × X × S ↦ w.1) B := (measurable_of_finite _).aemeasurable
  have hX : AEMeasurable (fun w : Fin n × X × S ↦ w.2.1) B := (measurable_of_finite _).aemeasurable
  have hS : AEMeasurable (fun w : Fin n × X × S ↦ w.2.2) B := (measurable_of_finite _).aemeasurable
  have hident : condMutualInfoRVReal (fun w : Fin n × X × S ↦ w.1) (fun w ↦ w.2.1)
      (fun w ↦ w.2.2) B =
      (mutualInfoRV (fun w : Fin n × X × S ↦ w.1) (fun w ↦ w.2) B).toReal -
        (mutualInfoRV (fun w : Fin n × X × S ↦ w.1) (fun w ↦ w.2.2) B).toReal := by
    rw [condMutualInfoRVReal_eq_joint hQ hX hS,
      toReal_mutualInfoRV_eq_add_sub_joint hQ (hX.prodMk hS),
      toReal_mutualInfoRV_eq_add_sub_joint hQ hS]
    let e : (Fin n × X) × S ≃ᵐ Fin n × X × S := MeasurableEquiv.prodAssoc
    have he : shannonEntropyRVReal (fun w : Fin n × X × S ↦ ((w.1, w.2.1), w.2.2)) B =
        shannonEntropyRVReal (fun w : Fin n × X × S ↦ (w.1, w.2)) B := by
      have hid : (e ∘ fun w : Fin n × X × S ↦ ((w.1, w.2.1), w.2.2)) =
          fun w : Fin n × X × S ↦ (w.1, w.2) := rfl
      rw [← hid, shannonEntropyRVReal_comp_equiv e ((hQ.prodMk hX).prodMk hS)]
    rw [he]; ring
  rw [hident, (mutualInfoRV_eq_zero_iff_indepFun hQ (hX.prodMk hS)).2 hind_xs,
    (mutualInfoRV_eq_zero_iff_indepFun hQ hS).2 hind_s, ENNReal.toReal_zero, sub_self]

private lemma timeShared_covert_le {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (hn : 0 < n) (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (C : WatermarkBlockCode X S U n ℓ r) :
    miUXGivenS (timeSharedJointPMF hn pS C) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n,
          condMutualInfoRVReal (uVar i) (xVar i) (sVar i)
            (inducedCodeJointPMF pS C).toMeasure / Real.log 2 +
        2 * (watermarkMaxCovertTV pS pXGivenS C * Real.logb 2 (Fintype.card X) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) / Real.log 2) := by
  let pT := timeSharedJointPMF hn pS C
  let μT := pT.toMeasure
  let P := (inducedCodeJointPMF pS C).toMeasure
  let qVar : (Fin n × UTime n ℓ r S X) × X × S → Fin n := fun z ↦ z.1.1
  let uQVar : (Fin n × UTime n ℓ r S X) × X × S → UTime n ℓ r S X := fun z ↦ z.1.2
  let xQVar : (Fin n × UTime n ℓ r S X) × X × S → X := fun z ↦ z.2.1
  let sQVar : (Fin n × UTime n ℓ r S X) × X × S → S := fun z ↦ z.2.2
  have hQ : AEMeasurable qVar μT := (measurable_of_finite _).aemeasurable
  have hUQ : AEMeasurable uQVar μT := (measurable_of_finite _).aemeasurable
  have hU : AEMeasurable (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ z.1) μT :=
    (measurable_of_finite _).aemeasurable
  have hX : AEMeasurable xQVar μT := (measurable_of_finite _).aemeasurable
  have hS : AEMeasurable sQVar μT := (measurable_of_finite _).aemeasurable
  have hmi : miUXGivenS pT * Real.log 2 =
      condMutualInfoRVReal xQVar (fun z ↦ z.1) sQVar μT := by
    rw [miUXGivenS_eq_condMutualInfoRVReal, div_mul_cancel₀ _ log_two_pos.ne',
      condMutualInfoRVReal_comm hU hX hS]
  have hsplit := condMutualInfoRVReal_eq_cond_sub hX hU hS (P := μT)
  have hQ_split := condMutualInfoRVReal_eq_cond_sub hX hQ hS (P := μT)
  have hrearr1 : condEntropyRVReal xQVar (fun z ↦ (z.1, sQVar z)) μT =
      condEntropyRVReal xQVar (fun z ↦ (uQVar z, (qVar z, sQVar z))) μT := by
    let e : (Fin n × UTime n ℓ r S X) × S → UTime n ℓ r S X × Fin n × S :=
      fun p ↦ (p.1.2, (p.1.1, p.2))
    have hinj : Function.Injective e := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      simp only [e, Prod.mk.injEq] at h ⊢; tauto
    exact (condEntropyRVReal_comp_injective_right' hX (hU.prodMk hS) hinj).symm
  have hrearr2 : condEntropyRVReal xQVar (fun z ↦ (qVar z, (uQVar z, sQVar z))) μT =
      condEntropyRVReal xQVar (fun z ↦ (uQVar z, (qVar z, sQVar z))) μT := by
    let e : Fin n × UTime n ℓ r S X × S → UTime n ℓ r S X × Fin n × S :=
      fun p ↦ (p.2.1, (p.1, p.2.2))
    have hinj : Function.Injective e := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      simp only [e, Prod.mk.injEq] at h ⊢; tauto
    exact (condEntropyRVReal_comp_injective_right' hX (hQ.prodMk (hUQ.prodMk hS)) hinj).symm
  have hcmi_avg : condEntropyRVReal xQVar (fun z ↦ (qVar z, sQVar z)) μT -
      condEntropyRVReal xQVar (fun z ↦ (qVar z, (uQVar z, sQVar z))) μT =
      (1 / (n : ℝ)) * ∑ i : Fin n, condMutualInfoRVReal (uVar i) (xVar i) (sVar i) P := by
    have hA := condEntropyRVReal_timeShared hn pS C (fun p ↦ p.2.1) (fun p ↦ p.2.2)
    have hB := condEntropyRVReal_timeShared hn pS C (fun p ↦ p.2.1) (fun p ↦ (p.1, p.2.2))
    change condEntropyRVReal xQVar (fun z ↦ (qVar z, sQVar z)) μT = _ at hA
    change condEntropyRVReal xQVar (fun z ↦ (qVar z, (uQVar z, sQVar z))) μT = _ at hB
    rw [hA, hB, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condMutualInfoRVReal_comm (measurable_of_finite (uVar i)).aemeasurable
        (measurable_of_finite (xVar i)).aemeasurable (measurable_of_finite (sVar i)).aemeasurable,
      condMutualInfoRVReal_eq_cond_sub (measurable_of_finite (xVar i)).aemeasurable
        (measurable_of_finite (uVar i)).aemeasurable (measurable_of_finite (sVar i)).aemeasurable]
  have hQ_bd : condMutualInfoRVReal xQVar qVar sQVar μT ≤
      2 * (watermarkMaxCovertTV pS pXGivenS C * Real.log (Fintype.card X) +
        Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2))) := by
    let P_qxs := (pT.map (fun z ↦ (z.1.1, z.2))).toMeasure
    let P_base := (timeSharedBase hn pS pXGivenS).toMeasure
    have hpush : μT.map (fun z ↦ (z.1.1, z.2)) = P_qxs :=
      PMF.toMeasure_map _ _ (measurable_of_finite _)
    have hcond1 : condEntropyRVReal xQVar sQVar μT =
        condEntropyRVReal (fun w : Fin n × X × S ↦ w.2.1) (fun w ↦ w.2.2) P_qxs := by
      have h1 : (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ (xQVar z, sQVar z)) =
          (fun w : Fin n × X × S ↦ (w.2.1, w.2.2)) ∘ fun z ↦ (z.1.1, z.2) := rfl
      rw [condEntropyRVReal_def, condEntropyRVReal_def, h1,
        ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hpush]
    have hcond2 : condEntropyRVReal xQVar (fun z ↦ (qVar z, sQVar z)) μT =
        condEntropyRVReal (fun w : Fin n × X × S ↦ w.2.1) (fun w ↦ (w.1, w.2.2)) P_qxs := by
      have h1 : (fun z : (Fin n × UTime n ℓ r S X) × X × S ↦ (xQVar z, (qVar z, sQVar z))) =
          (fun w : Fin n × X × S ↦ (w.2.1, (w.1, w.2.2))) ∘ fun z ↦ (z.1.1, z.2) := rfl
      rw [condEntropyRVReal_def, condEntropyRVReal_def, h1,
        ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hpush]
    have hbase0 := condMutualInfoRVReal_timeSharedBase_eq_zero hn pS pXGivenS
    have hbase_split := condMutualInfoRVReal_eq_cond_sub
      (measurable_of_finite (fun w : Fin n × X × S ↦ w.2.1)).aemeasurable
      (measurable_of_finite (fun w : Fin n × X × S ↦ w.1)).aemeasurable
      (measurable_of_finite (fun w : Fin n × X × S ↦ w.2.2)).aemeasurable (P := P_base)
    rw [condMutualInfoRVReal_comm (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable] at hbase_split
    have htv_le : tvDist P_qxs P_base / 2 ≤ watermarkMaxCovertTV pS pXGivenS C := by
      rw [← pmfTVDist_eq_tvDist_div_two]
      exact pmfTVDist_timeShared_qx_base hn pS pXGivenS C
    have hmon := monotoneOn_mul_add_binEntropy_min (Real.log_natCast_nonneg (Fintype.card X))
      (div_nonneg tvDist_nonneg (by norm_num)) (watermarkMaxCovertTV_nonneg pS pXGivenS C) htv_le
    have hd1 := (abs_condEntropyRVReal_sub_le_tvDist (P₁ := P_qxs) (P₂ := P_base)
      (measurable_of_finite fun w : Fin n × X × S ↦ w.2.1)
      (measurable_of_finite fun w : Fin n × X × S ↦ w.2.2)).trans hmon
    have hd2 := (abs_condEntropyRVReal_sub_le_tvDist (P₁ := P_qxs) (P₂ := P_base)
      (measurable_of_finite fun w : Fin n × X × S ↦ w.2.1)
      (measurable_of_finite fun w : Fin n × X × S ↦ (w.1, w.2.2))).trans hmon
    rcases abs_le.mp hd1 with ⟨_, h1_hi⟩; rcases abs_le.mp hd2 with ⟨h2_lo, _⟩
    linarith
  have hlog_bd : miUXGivenS pT * Real.log 2 ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, condMutualInfoRVReal (uVar i) (xVar i) (sVar i) P +
        2 * (watermarkMaxCovertTV pS pXGivenS C * Real.log (Fintype.card X) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2))) := by linarith
  have hdiv := div_le_div_of_nonneg_right hlog_bd log_two_pos.le
  rw [mul_div_cancel_right₀ _ log_two_pos.ne', add_div, mul_div_assoc, Finset.sum_div,
    mul_div_assoc] at hdiv
  have hlogb : (watermarkMaxCovertTV pS pXGivenS C * Real.log (Fintype.card X) +
      Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2))) / Real.log 2 =
      watermarkMaxCovertTV pS pXGivenS C * Real.logb 2 (Fintype.card X) +
        Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) / Real.log 2 := by
    rw [Real.logb]; ring
  rwa [hlogb] at hdiv

end TimeSharingBounds

/-! ### 3. Carathéodory support reduction and disintegration -/

section SupportReductionAndDisintegration

private lemma pmfEntropyBase_two_eq_div {α : Type*} [Fintype α] (p : PMF α) :
    pmfEntropyBase 2 p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def, Nat.cast_ofNat]

private lemma miUX_eq_fiber_sum {U X S : Type*} [Fintype U] [Fintype X] [Finite S]
    (p : PMF (U × X × S)) :
    miUX p = pmfEntropyBase 2 ((p.map Prod.snd).map Prod.fst) -
      ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
        (p.map Prod.fst u).toReal *
          pmfEntropyBase 2 (((p.fiberCond Prod.fst u hu).map Prod.snd).map Prod.fst)
      else 0 := by
  classical
  let _ := Fintype.ofFinite S
  let pUX := p.map (fun z ↦ (z.1, z.2.1))
  have hfst : pUX.map Prod.fst = p.map Prod.fst := by rw [PMF.map_comp]; rfl
  have hsnd : pUX.map Prod.snd = (p.map Prod.snd).map Prod.fst := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hgrp := pmfShannonEntropyReal_grouping pUX Prod.fst
  have hfst_ent : pmfShannonEntropyReal (pUX.map Prod.fst) =
      pmfShannonEntropyReal (p.map Prod.fst) := by rw [hfst]
  have hsum_eq : (∑ u : U, if hu : pUX.map Prod.fst u ≠ 0 then
      (pUX.map Prod.fst u).toReal * pmfShannonEntropyReal (pUX.fiberCond Prod.fst u hu) else 0) =
      ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
        (p.map Prod.fst u).toReal *
          pmfShannonEntropyReal (((p.fiberCond Prod.fst u hu).map Prod.snd).map Prod.fst)
      else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : p.map Prod.fst u ≠ 0
    · have hux_ne : pUX.map Prod.fst u ≠ 0 := by rwa [hfst]
      rw [dite_eq_left hux_ne, dite_eq_left hu, hfst]
      congr 1
      have hfib : (pUX.fiberCond Prod.fst u hux_ne).map Prod.snd =
          ((p.fiberCond Prod.fst u hu).map Prod.snd).map Prod.fst := by
        ext x
        have hLHS : ((pUX.fiberCond Prod.fst u hux_ne).map Prod.snd) x =
            pUX (u, x) * (p.map Prod.fst u)⁻¹ := by
          rw [PMF.map_snd_apply_fintype, Finset.sum_eq_single u]
          · simp [PMF.fiberCond_apply, hfst]
          · intro _ _ hu'; simp [PMF.fiberCond_apply, hu']
          · intro hu'; exact absurd (Finset.mem_univ u) hu'
        have hRHS : (((p.fiberCond Prod.fst u hu).map Prod.snd).map Prod.fst) x =
            (∑ s : S, p (u, x, s)) * (p.map Prod.fst u)⁻¹ := by
          rw [PMF.map_fst_apply_fintype]
          simp_rw [PMF.map_snd_apply_fintype]
          have hterm (s : S) : ∑ u' : U, (p.fiberCond Prod.fst u hu) (u', x, s) =
              p (u, x, s) * (p.map Prod.fst u)⁻¹ := by
            rw [Finset.sum_eq_single u]
            · simp [PMF.fiberCond_apply]
            · intro _ _ hu'; simp [PMF.fiberCond_apply, hu']
            · intro hu'; exact absurd (Finset.mem_univ u) hu'
          simp_rw [hterm, ← Finset.sum_mul]
        have hpUX : pUX (u, x) = ∑ s : S, p (u, x, s) := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · simp
            · intro x' _ hx'; simp [Ne.symm hx']
            · intro hx; exact absurd (Finset.mem_univ x) hx
          · intro _ _ hu'; simp [Ne.symm hu']
          · intro hu'; exact absurd (Finset.mem_univ u) hu'
        rw [hLHS, hRHS, hpUX]
      have hinj : Set.InjOn (Prod.snd : U × X → X) (pUX.fiberCond Prod.fst u hux_ne).support := by
        rintro ⟨u₁, x₁⟩ hx₁ ⟨u₂, x₂⟩ hx₂ heq
        rw [PMF.support_fiberCond] at hx₁ hx₂
        exact Prod.ext (hx₁.1.trans hx₂.1.symm) heq
      rw [← (pmfShannonEntropyReal_map_eq_iff _ _).2 hinj, hfib]
    · have hux_eq : ¬(pUX.map Prod.fst u ≠ 0) := by rwa [hfst]
      rw [dite_eq_right hux_eq, dite_eq_right hu]
  rw [miUX_def, pmfEntropyBase_two_eq_div, pmfEntropyBase_two_eq_div, pmfEntropyBase_two_eq_div,
    pmfEntropyBase_two_eq_div, ← show pUX.map Prod.snd = p.map (fun z ↦ z.2.1) by
      rw [PMF.map_comp]; rfl, hsnd, hgrp, hfst_ent, hsum_eq]
  rw [← add_div, ← sub_div, add_sub_add_left_eq_sub, sub_div]
  have hs : (∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
      (p.map Prod.fst u).toReal *
        pmfShannonEntropyReal (((p.fiberCond Prod.fst u hu).map Prod.snd).map Prod.fst)
      else 0) / Real.log 2 =
      ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
        (p.map Prod.fst u).toReal *
          pmfEntropyBase 2 (((p.fiberCond Prod.fst u hu).map Prod.snd).map Prod.fst) else 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> [rw [mul_div_assoc, pmfEntropyBase_two_eq_div]; exact zero_div _]
  rw [hs]

private lemma miUS_eq_fiber_sum {U X S : Type*} [Fintype U] [Finite X] [Fintype S]
    (p : PMF (U × X × S)) :
    miUS p = pmfEntropyBase 2 ((p.map Prod.snd).map Prod.snd) -
      ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
        (p.map Prod.fst u).toReal *
          pmfEntropyBase 2 (((p.fiberCond Prod.fst u hu).map Prod.snd).map Prod.snd)
      else 0 := by
  classical
  let _ := Fintype.ofFinite X
  let e : U × X × S ≃ U × S × X := ⟨fun z ↦ (z.1, z.2.2, z.2.1), fun z ↦ (z.1, z.2.2, z.2.1),
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  let q := p.map e
  have hmi : miUS p = miUX q := by
    rw [miUS_def, miUX_def]
    have h1 : q.map Prod.fst = p.map Prod.fst := by rw [PMF.map_comp]; rfl
    have h2 : q.map (fun z ↦ z.2.1) = p.map (fun z ↦ z.2.2) := by rw [PMF.map_comp]; rfl
    have h3 : q.map (fun z ↦ (z.1, z.2.1)) = p.map (fun z ↦ (z.1, z.2.2)) := by
      rw [PMF.map_comp]; rfl
    rw [h1, h2, h3]
  have hsnd : (q.map Prod.snd).map Prod.fst = (p.map Prod.snd).map Prod.snd := by
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  have hfst_q : q.map Prod.fst = p.map Prod.fst := by rw [PMF.map_comp]; rfl
  rw [hmi, miUX_eq_fiber_sum q, hsnd]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hif : (q.map Prod.fst u ≠ 0) ↔ (p.map Prod.fst u ≠ 0) := by rw [hfst_q]
  by_cases hu : p.map Prod.fst u ≠ 0
  · have hu' : q.map Prod.fst u ≠ 0 := hif.mpr hu
    rw [dite_eq_left hu', dite_eq_left hu, hfst_q]
    congr 2; ext s
    rw [PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
      ← e.sum_comp]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hqe : q (e z) = p z := by
      rw [PMF.map_apply, tsum_eq_single z]
      · simp
      · intro z' hz'; have hne : e z ≠ e z' := fun h ↦ hz' (e.injective h.symm); simp [hne]
    simp only [Function.comp_apply, PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage,
      Set.mem_singleton_iff, hfst_q, hqe]
    rfl
  · rw [dite_eq_right (mt hif.mp hu), dite_eq_right hu]

private lemma miUXS_eq_fiber_sum {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (p : PMF (U × X × S)) :
    miUXS p = pmfEntropyBase 2 (p.map Prod.snd) -
      ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
        (p.map Prod.fst u).toReal * pmfEntropyBase 2 ((p.fiberCond Prod.fst u hu).map Prod.snd)
      else 0 := by
  have hgrp := pmfShannonEntropyReal_grouping p Prod.fst
  have hsum_eq : (∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
      (p.map Prod.fst u).toReal * pmfShannonEntropyReal (p.fiberCond Prod.fst u hu) else 0) =
      ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
        (p.map Prod.fst u).toReal *
          pmfShannonEntropyReal ((p.fiberCond Prod.fst u hu).map Prod.snd) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hu
    · congr 1
      have hinj : Set.InjOn (Prod.snd : U × X × S → X × S)
          (p.fiberCond Prod.fst u hu).support := by
        rintro ⟨u₁, z₁⟩ hz₁ ⟨u₂, z₂⟩ hz₂ heq
        rw [PMF.support_fiberCond] at hz₁ hz₂
        exact Prod.ext (hz₁.1.trans hz₂.1.symm) heq
      exact ((pmfShannonEntropyReal_map_eq_iff _ _).2 hinj).symm
    · rfl
  have hdiv_sum : (∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
      (p.map Prod.fst u).toReal *
        pmfShannonEntropyReal ((p.fiberCond Prod.fst u hu).map Prod.snd) else 0) / Real.log 2 =
      ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
        (p.map Prod.fst u).toReal *
          pmfEntropyBase 2 ((p.fiberCond Prod.fst u hu).map Prod.snd) else 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> [rw [mul_div_assoc, pmfEntropyBase_two_eq_div]; exact zero_div _]
  rw [miUXS_def, pmfEntropyBase_two_eq_div, pmfEntropyBase_two_eq_div, pmfEntropyBase_two_eq_div,
    hgrp, hsum_eq, ← hdiv_sum]
  ring

private lemma exists_supportReduction_fin {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    [Nonempty X] [Nonempty S] (p : PMF (U × X × S)) (k : ℕ) (F : PMF (X × S) → Fin k → ℝ) :
    ∃ q : PMF (Fin (Fintype.card X * Fintype.card S + k) × X × S),
      q.map Prod.snd = p.map Prod.snd ∧
      ∀ j : Fin k,
        (∑ u, if hu : q.map Prod.fst u ≠ 0 then
          (q.map Prod.fst u).toReal * F ((q.fiberCond Prod.fst u hu).map Prod.snd) j else 0) =
        ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
          (p.map Prod.fst u).toReal * F ((p.fiberCond Prod.fst u hu).map Prod.snd) j else 0 := by
  obtain ⟨qU, V, hV_out, hV_fun⟩ := exists_pmf_supportReduction_prod p F
  let eFin : Fin (Fintype.card (X × S) + k) ≃ Fin (Fintype.card X * Fintype.card S + k) :=
    finCongr (by rw [Fintype.card_prod])
  let qU' : PMF (Fin (Fintype.card X * Fintype.card S + k)) := qU.map eFin
  let V' : DiscreteChannel (Fin (Fintype.card X * Fintype.card S + k)) (X × S) := V ∘ eFin.symm
  let q := channelJointPMF qU' V'
  have hqU' (u : Fin (Fintype.card (X × S) + k)) : qU' (eFin u) = qU u := by
    classical
    rw [PMF.map_apply, tsum_eq_single u]
    · simp
    · intro u' hu'; have hne : eFin u ≠ eFin u' := fun h ↦ hu' (eFin.injective h.symm); simp [hne]
  have hchan : channelOutputPMF qU' V' = p.map Prod.snd := by
    rw [← hV_out]; ext a
    rw [channelOutputPMF_apply_fintype, channelOutputPMF_apply_fintype, ← eFin.sum_comp]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [hqU', V']
  have hfun (j : Fin k) :
      ∑ u : Fin (Fintype.card X * Fintype.card S + k), (qU' u).toReal * F (V' u) j =
        ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
          (p.map Prod.fst u).toReal * F ((p.fiberCond Prod.fst u hu).map Prod.snd) j else 0 := by
    rw [← eFin.sum_comp, ← hV_fun j]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [hqU', V']
  have hfib (u : Fin (Fintype.card X * Fintype.card S + k)) (hu : q.map Prod.fst u ≠ 0) :
      (q.fiberCond Prod.fst u hu).map Prod.snd = V' u := by
    have hqfst : q.map Prod.fst = qU' := map_fst_channelJointPMF qU' V'
    have hu' : qU' u ≠ 0 := by rwa [← hqfst]
    ext ⟨x, s⟩
    rw [PMF.map_snd_apply_fintype, Finset.sum_eq_single u]
    · simp only [PMF.fiberCond_apply, hqfst]
      rw [Set.indicator_of_mem (rfl : (u, (x, s)) ∈ Prod.fst ⁻¹' ({u} : Set _)),
        show q (u, (x, s)) = qU' u * V' u (x, s) from channelJointPMF_apply qU' V' u (x, s),
        mul_comm (qU' u), mul_assoc, ENNReal.mul_inv_cancel hu' (qU'.apply_ne_top u), mul_one]
    · intro u' _ hu'; simp [PMF.fiberCond_apply, hu']
    · intro hu'; exact absurd (Finset.mem_univ u) hu'
  refine ⟨q, show q.map Prod.snd = p.map Prod.snd by
    rw [← hchan, ← map_snd_channelJointPMF qU' V'], fun j ↦ ?_⟩
  rw [← hfun j]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hqfst : q.map Prod.fst = qU' := map_fst_channelJointPMF qU' V'
  by_cases hu : q.map Prod.fst u ≠ 0
  · rw [dite_eq_left hu, hqfst, hfib u hu]
  · have hqu0 : qU' u = 0 := by rw [← hqfst, not_not.mp hu]
    rw [dite_eq_right hu, hqu0]; simp

private lemma exists_supportReduction_joint {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    [Nonempty X] [Nonempty S] (p : PMF (U × X × S)) :
    ∃ q : PMF (Fin (Fintype.card X * Fintype.card S + 3) × X × S),
      q.map Prod.snd = p.map Prod.snd ∧
      miUX q = miUX p ∧ miUS q = miUS p ∧ miUXGivenS q = miUXGivenS p := by
  let F : PMF (X × S) → (Fin 3 → ℝ) := fun r j ↦
    if j = 0 then pmfEntropyBase 2 (r.map Prod.fst)
    else if j = 1 then pmfEntropyBase 2 (r.map Prod.snd) else pmfEntropyBase 2 r
  obtain ⟨q, hqsnd, hF⟩ := exists_supportReduction_fin p 3 F
  have h0 := hF 0; have h1 := hF 1; have h2 := hF 2
  simp only [F, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
  have hmux : miUX q = miUX p := by rw [miUX_eq_fiber_sum q, miUX_eq_fiber_sum p, hqsnd, h0]
  have hmus : miUS q = miUS p := by rw [miUS_eq_fiber_sum q, miUS_eq_fiber_sum p, hqsnd, h1]
  have hmuxs : miUXS q = miUXS p := by rw [miUXS_eq_fiber_sum q, miUXS_eq_fiber_sum p, hqsnd, h2]
  exact ⟨q, hqsnd, hmux, hmus, by
    linarith [miUXS_eq_miUS_add_miUXGivenS q, miUXS_eq_miUS_add_miUXGivenS p]⟩

private lemma exists_supportReduction_cap {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    [Nonempty X] [Nonempty S] (p : PMF (U × X × S)) :
    ∃ q : PMF (Fin (Fintype.card X * Fintype.card S + 2) × X × S),
      q.map Prod.snd = p.map Prod.snd ∧ miUX q = miUX p ∧ miUS q = miUS p := by
  let F : PMF (X × S) → (Fin 2 → ℝ) := fun r j ↦
    if j = 0 then pmfEntropyBase 2 (r.map Prod.fst) else pmfEntropyBase 2 (r.map Prod.snd)
  obtain ⟨q, hqsnd, hF⟩ := exists_supportReduction_fin p 2 F
  have h0 := hF 0; have h1 := hF 1
  simp only [F, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1
  exact ⟨q, hqsnd, by rw [miUX_eq_fiber_sum q, miUX_eq_fiber_sum p, hqsnd, h0],
    by rw [miUS_eq_fiber_sum q, miUS_eq_fiber_sum p, hqsnd, h1]⟩

private lemma exists_channels_of_joint {U X S : Type*} [Fintype U] [Nonempty U] [Finite X]
    [Finite S] (pS : PMF S) (pXGivenS : DiscreteChannel S X) (q : PMF (U × X × S))
    (hmarg : q.map (fun z ↦ (z.2.2, z.2.1)) = channelJointPMF pS pXGivenS) :
    ∃ (pUGivenS : DiscreteChannel S U) (W : DiscreteChannel (U × S) X),
      singleLetterJointPMF pS pUGivenS W = q ∧ IsCovertSingleLetter pS pXGivenS pUGivenS W := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite S
  let qUS : PMF (U × S) := q.map (fun z ↦ (z.1, z.2.2))
  have hqUS_snd : qUS.map Prod.snd = pS := by
    have h1 : qUS.map Prod.snd = (q.map (fun z ↦ (z.2.2, z.2.1))).map Prod.fst := by
      dsimp only [qUS]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [h1, hmarg, map_fst_channelJointPMF]
  let pUGivenS : DiscreteChannel S U := fun s ↦
    if hs : qUS.map Prod.snd s ≠ 0 then (qUS.fiberCond Prod.snd s hs).map Prod.fst
    else PMF.pure (Classical.arbitrary U)
  let W : DiscreteChannel (U × S) X := fun p ↦
    if hp : qUS p ≠ 0 then (q.fiberCond (fun z ↦ (z.1, z.2.2)) p hp).map (fun z ↦ z.2.1)
    else pXGivenS p.2
  have hpUGivenS_mul (u : U) (s : S) : pS s * pUGivenS s u = qUS (u, s) := by
    dsimp only [pUGivenS]; split_ifs with hs
    · rw [← hqUS_snd, PMF.map_fst_apply_fintype, Finset.sum_eq_single s]
      · simp only [PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage,
          Set.mem_singleton_iff, ↓reduceIte]
        rw [mul_comm (qUS (u, s)), ← mul_assoc,
          ENNReal.mul_inv_cancel hs ((qUS.map Prod.snd).apply_ne_top s), one_mul]
      · intro s' _ hs'; simp [PMF.fiberCond_apply, hs']
      · intro hs'; exact absurd (Finset.mem_univ s) hs'
    · have hs0 : qUS.map Prod.snd s = 0 := not_not.mp hs
      have hq0 : qUS (u, s) = 0 := by
        refine le_antisymm ?_ zero_le
        rw [← hs0, PMF.map_snd_apply_fintype]
        exact Finset.single_le_sum (f := fun u' ↦ qUS (u', s)) (fun _ _ ↦ zero_le)
          (Finset.mem_univ u)
      rw [← hqUS_snd, hs0, zero_mul, hq0]
  have hsingle : singleLetterJointPMF pS pUGivenS W = q := by
    ext ⟨u, x, s⟩
    rw [singleLetterJointPMF_apply, hpUGivenS_mul u s]
    dsimp only [W]; split_ifs with hp
    · have hW : ((q.fiberCond (fun z ↦ (z.1, z.2.2)) (u, s) hp).map (fun z ↦ z.2.1)) x =
          q (u, x, s) * (qUS (u, s))⁻¹ := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (u, x, s)]
        · simp [PMF.fiberCond_apply, qUS]
        · rintro ⟨u', x', s'⟩ _ hne
          by_cases hx' : x = x'
          · subst hx'
            have hus : (u', s') ≠ (u, s) := fun h ↦ by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact hne rfl
            simp only [↓reduceIte, PMF.fiberCond_apply]
            rw [Set.indicator_of_notMem hus, zero_mul]
          · simp [hx']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hW, mul_comm (q (u, x, s)), ← mul_assoc,
        ENNReal.mul_inv_cancel hp (qUS.apply_ne_top (u, s)), one_mul]
    · have hp0 : qUS (u, s) = 0 := not_not.mp hp
      have hq0 : q (u, x, s) = 0 := by
        refine le_antisymm ?_ zero_le
        rw [← hp0]
        change q (u, x, s) ≤ (q.map (fun z ↦ (z.1, z.2.2))) (u, s)
        rw [PMF.map_apply, tsum_fintype]
        exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (u, x, s))).trans_eq'
          (by simp)
      rw [hp0, zero_mul, hq0]
  exact ⟨pUGivenS, W, hsingle, isCovertSingleLetter_iff_map.mpr (hsingle ▸ hmarg)⟩

end SupportReductionAndDisintegration

/-! ### 4. Simplex sequential compactness and continuous limits -/

section Compactness

private lemma exists_subseq_tendsto_pmf {α : Type*} [Finite α] (q : ℕ → PMF α) :
    ∃ (q₀ : PMF α) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ a : α, Tendsto (fun k ↦ (q (φ k) a).toReal) atTop (nhds (q₀ a).toReal) := by
  let _ := Fintype.ofFinite α
  let Δ : Set (α → ℝ) := {w : α → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a : α, w a = 1}
  have hΔ_eq : Δ = (⋂ a : α, {w : α → ℝ | 0 ≤ w a}) ∩ {w : α → ℝ | ∑ a : α, w a = 1} := by
    ext w; simp [Δ]
  have hΔ_closed : IsClosed Δ := by
    rw [hΔ_eq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_sub : Δ ⊆ Set.Icc (0 : α → ℝ) 1 := fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun a ↦ (Finset.single_le_sum (fun a' _ ↦ hw0 a') (Finset.mem_univ a)).trans_eq hw1⟩
  have hΔ_comp : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
  let wseq : ℕ → α → ℝ := fun n a ↦ (q n a).toReal
  have hwseq_mem (n : ℕ) : wseq n ∈ Δ := ⟨fun _ ↦ ENNReal.toReal_nonneg, (q n).sum_toReal_eq_one⟩
  obtain ⟨w₀, ⟨hw₀_nn, hw₀_sum⟩, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.isSeqCompact hwseq_mem
  let q₀ : PMF α := PMF.ofFintype (fun a ↦ ENNReal.ofReal (w₀ a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hw₀_nn a, hw₀_sum, ENNReal.ofReal_one])
  refine ⟨q₀, φ, hφ_mono, fun a ↦ ?_⟩
  have hq₀ (a : α) : (q₀ a).toReal = w₀ a := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀_nn a)]
  rw [hq₀ a]
  exact (continuous_apply a).continuousAt.tendsto.comp hφ_lim

private lemma tendsto_map_toReal {α β : Type*} [Finite α] (q : ℕ → PMF α) (q₀ : PMF α)
    (hlim : ∀ a : α, Tendsto (fun k ↦ (q k a).toReal) atTop (nhds (q₀ a).toReal))
    (f : α → β) (b : β) :
    Tendsto (fun k ↦ ((q k).map f b).toReal) atTop (nhds ((q₀.map f) b).toReal) := by
  classical
  let _ := Fintype.ofFinite α
  have hmap (r : PMF α) : (r.map f b).toReal = ∑ a with f a = b, (r a).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> [exact r.apply_ne_top a; simp],
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases ha : b = f a <;> [simp [ha]; simp [ha, Ne.symm ha]]
  simp_rw [hmap]
  exact tendsto_finsetSum _ fun a _ ↦ hlim a

private lemma tendsto_pmfEntropyBase_two {α : Type*} [Fintype α] (q : ℕ → PMF α) (q₀ : PMF α)
    (hlim : ∀ a : α, Tendsto (fun k ↦ (q k a).toReal) atTop (nhds (q₀ a).toReal)) :
    Tendsto (fun k ↦ pmfEntropyBase 2 (q k)) atTop (nhds (pmfEntropyBase 2 q₀)) := by
  simp_rw [pmfEntropyBase_def, Nat.cast_ofNat]
  refine Tendsto.div_const (tendsto_finsetSum _ fun a _ ↦ ?_) _
  exact (Real.continuous_negMulLog.tendsto _).comp (hlim a)

private lemma tendsto_map_pmfEntropyBase_two {α β : Type*} [Finite α] [Fintype β]
    (q : ℕ → PMF α) (q₀ : PMF α)
    (hlim : ∀ a : α, Tendsto (fun k ↦ (q k a).toReal) atTop (nhds (q₀ a).toReal)) (f : α → β) :
    Tendsto (fun k ↦ pmfEntropyBase 2 ((q k).map f)) atTop
      (nhds (pmfEntropyBase 2 (q₀.map f))) :=
  tendsto_pmfEntropyBase_two _ _ (tendsto_map_toReal q q₀ hlim f)

private lemma tendsto_pmfTVDist {α : Type*} [Fintype α] (q : ℕ → PMF α) (q₀ target : PMF α)
    (hlim : ∀ a : α, Tendsto (fun k ↦ (q k a).toReal) atTop (nhds (q₀ a).toReal)) :
    Tendsto (fun k ↦ pmfTVDist (q k) target) atTop (nhds (pmfTVDist q₀ target)) := by
  simp_rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def]
  refine Tendsto.div_const (tendsto_finsetSum _ fun a _ ↦ ?_) _
  exact (continuous_abs.tendsto _).comp ((hlim a).sub tendsto_const_nhds)

private lemma tendsto_mi_tri {U X S : Type*} [Fintype U] [Fintype X] [Fintype S]
    (q : ℕ → PMF (U × X × S)) (q₀ : PMF (U × X × S))
    (hlim : ∀ z : U × X × S, Tendsto (fun k ↦ (q k z).toReal) atTop (nhds (q₀ z).toReal)) :
    Tendsto (fun k ↦ miUX (q k)) atTop (nhds (miUX q₀)) ∧
    Tendsto (fun k ↦ miUS (q k)) atTop (nhds (miUS q₀)) ∧
    Tendsto (fun k ↦ miUXGivenS (q k)) atTop (nhds (miUXGivenS q₀)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [miUX_def]
    exact ((tendsto_map_pmfEntropyBase_two q q₀ hlim Prod.fst).add
        (tendsto_map_pmfEntropyBase_two q q₀ hlim fun z ↦ z.2.1)).sub
      (tendsto_map_pmfEntropyBase_two q q₀ hlim fun z ↦ (z.1, z.2.1))
  · simp_rw [miUS_def]
    exact ((tendsto_map_pmfEntropyBase_two q q₀ hlim Prod.fst).add
        (tendsto_map_pmfEntropyBase_two q q₀ hlim fun z ↦ z.2.2)).sub
      (tendsto_map_pmfEntropyBase_two q q₀ hlim fun z ↦ (z.1, z.2.2))
  · simp_rw [miUXGivenS_def]
    exact (((tendsto_map_pmfEntropyBase_two q q₀ hlim fun z ↦ (z.1, z.2.2)).add
        (tendsto_map_pmfEntropyBase_two q q₀ hlim fun z ↦ (z.2.1, z.2.2))).sub
      (tendsto_map_pmfEntropyBase_two q q₀ hlim fun z ↦ z.2.2)).sub
      (tendsto_pmfEntropyBase_two q q₀ hlim)

end Compactness

/-! ### 5. Joint `(R, R_K)` converse, capacity upper bound, and attainment -/

section MainConverse

private lemma exists_singleStep_converse {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [Nonempty X] [Nonempty S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    {k ℓ r : ℕ} (C : WatermarkBlockCode X S U (k + 1) ℓ r) :
    ∃ q : PMF (Fin (Fintype.card X * Fintype.card S + 3) × X × S),
      pmfTVDist (q.map (fun z ↦ (z.2.2, z.2.1))) (channelJointPMF pS pXGivenS) ≤
        watermarkMaxCovertTV pS pXGivenS C ∧
      ((ℓ : ℝ) / (k + 1 : ℝ)) * (1 - watermarkAvgError pS C) ≤
        (miUX q - miUS q) +
          Real.binEntropy (watermarkAvgError pS C) / ((k + 1 : ℝ) * Real.log 2) ∧
      miUXGivenS q ≤
        (r : ℝ) / (k + 1 : ℝ) +
          2 * (watermarkMaxCovertTV pS pXGivenS C *
            Real.logb 2 (Fintype.card X * Fintype.card S) +
            Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) /
              ((k + 1 : ℝ) * Real.log 2)) +
          4 * (watermarkMaxCovertTV pS pXGivenS C * Real.logb 2 (Fintype.card X) +
            Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) /
              Real.log 2) := by
  let hn : 0 < k + 1 := Nat.succ_pos k
  let pT := timeSharedJointPMF hn pS C
  obtain ⟨q, hq_snd, hq_ux, hq_us, hq_uxgs⟩ := exists_supportReduction_joint pT
  refine ⟨q, ?_, ?_, ?_⟩
  · have hswap : q.map (fun z ↦ (z.2.2, z.2.1)) = (pT.map Prod.snd).map Prod.swap := by
      rw [← hq_snd, PMF.map_comp]; rfl
    have hswap2 : channelJointPMF pS pXGivenS =
        ((channelJointPMF pS pXGivenS).map Prod.swap).map Prod.swap := by
      rw [PMF.map_comp, show Prod.swap ∘ Prod.swap = (id : S × X → S × X) from rfl, PMF.map_id]
    rw [hswap, hswap2]
    exact (pmfTVDist_map_contraction _ _ _).trans
      (pmfTVDist_timeShared_snd_le hn pS pXGivenS C)
  · have hgp := converse_gp_bound pS C
    have hts := timeShared_gp_le hn pS C
    push_cast at hgp hts
    have hn_pos : (0 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast hn
    have hgp' : (ℓ : ℝ) * (1 - watermarkAvgError pS C) ≤
        (∑ i : Fin (k + 1),
          ((mutualInfoRV (uVar i) (xVar i)
              (inducedCodeJointPMF pS C).toMeasure).toReal -
            (mutualInfoRV (uVar i) (sVar i)
              (inducedCodeJointPMF pS C).toMeasure).toReal) / Real.log 2) +
          Real.binEntropy (watermarkAvgError pS C) / Real.log 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hgp' hn_pos.le
    have hlhs : ((ℓ : ℝ) * (1 - watermarkAvgError pS C)) / (k + 1 : ℝ) =
        ((ℓ : ℝ) / (k + 1 : ℝ)) * (1 - watermarkAvgError pS C) := by ring
    have hrhs : ((∑ i : Fin (k + 1),
          ((mutualInfoRV (uVar i) (xVar i)
              (inducedCodeJointPMF pS C).toMeasure).toReal -
            (mutualInfoRV (uVar i) (sVar i)
              (inducedCodeJointPMF pS C).toMeasure).toReal) / Real.log 2) +
          Real.binEntropy (watermarkAvgError pS C) / Real.log 2) / (k + 1 : ℝ) =
        (1 / (k + 1 : ℝ)) * (∑ i : Fin (k + 1),
          ((mutualInfoRV (uVar i) (xVar i)
              (inducedCodeJointPMF pS C).toMeasure).toReal -
            (mutualInfoRV (uVar i) (sVar i)
              (inducedCodeJointPMF pS C).toMeasure).toReal) / Real.log 2) +
          Real.binEntropy (watermarkAvgError pS C) / ((k + 1 : ℝ) * Real.log 2) := by
      rw [add_div, div_div, mul_comm (Real.log 2), one_div]; congr 1; ring
    rw [hlhs, hrhs] at hdiv
    rw [hq_ux, hq_us]; linarith
  · have hcov := converse_covert_bound pS pXGivenS C
    have hts := timeShared_covert_le hn pS pXGivenS C
    push_cast at hcov hts
    have hn_pos : (0 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast hn
    have hdiv := div_le_div_of_nonneg_right hcov hn_pos.le
    rw [div_eq_inv_mul, ← one_div, add_div, add_div] at hdiv
    have hn0 : (k + 1 : ℝ) ≠ 0 := hn_pos.ne'
    have ha : (2 * ((k + 1 : ℝ) * watermarkMaxCovertTV pS pXGivenS C *
        Real.logb 2 (Fintype.card X * Fintype.card S) +
        Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) /
          Real.log 2)) /
        (k + 1 : ℝ) =
        2 * (watermarkMaxCovertTV pS pXGivenS C *
          Real.logb 2 (Fintype.card X * Fintype.card S) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) /
            ((k + 1 : ℝ) * Real.log 2)) := by
      field_simp
    have hb : (2 * (k + 1 : ℝ) * (watermarkMaxCovertTV pS pXGivenS C *
        Real.logb 2 (Fintype.card X) +
        Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) /
          Real.log 2)) / (k + 1 : ℝ) =
        2 * (watermarkMaxCovertTV pS pXGivenS C * Real.logb 2 (Fintype.card X) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) /
            Real.log 2) := by
      field_simp
    rw [ha, hb] at hdiv
    rw [hq_uxgs]; linarith

/-- **Joint `(R, R_K)` converse theorem** (`appendix.tex`, Section B, lines 85–149;
`Twocolumn.tex`, Theorem 1): any operationally achievable rate pair `(R, R_K)` admits single-letter
channels `pUGivenS : DiscreteChannel S (Fin (|X| |S| + 3))` and `W` satisfying
`IsCovertSingleLetter pS pXGivenS pUGivenS W`, `R ≤ I(U; X) - I(U; S)`, and `I(U; X | S) ≤ R_K`. -/
theorem exists_covertSingleLetter_of_isAchievableRatePair {X S : Type*} [Fintype X] [Fintype S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) {R R_K : ℝ}
    (hach : IsAchievableRatePair pS pXGivenS R R_K) :
    ∃ (pUGivenS : DiscreteChannel S (Fin (Fintype.card X * Fintype.card S + 3)))
      (W : DiscreteChannel (Fin (Fintype.card X * Fintype.card S + 3) × S) X),
      IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
        R ≤ miUX (singleLetterJointPMF pS pUGivenS W) -
          miUS (singleLetterJointPMF pS pUGivenS W) ∧
        miUXGivenS (singleLetterJointPMF pS pUGivenS W) ≤ R_K := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty S := pS.support_nonempty.nonempty
  have _ : Nonempty X := (pXGivenS (Classical.arbitrary S)).support_nonempty.nonempty
  rcases (isAchievableRatePair_iff.mp hach) with
    ⟨_, _, U, ℓ, r, C, ⟨L, L_K, hℓ_lim, hRL, hr_lim, hLKR⟩, herr_lim, htv_lim⟩
  have hstep : ∀ k : ℕ, ∃ q : PMF (Fin (Fintype.card X * Fintype.card S + 3) × X × S),
      pmfTVDist (q.map (fun z ↦ (z.2.2, z.2.1))) (channelJointPMF pS pXGivenS) ≤
        watermarkMaxCovertTV pS pXGivenS (C (k + 1)) ∧
      ((ℓ (k + 1) : ℝ) / (k + 1 : ℝ)) * (1 - watermarkAvgError pS (C (k + 1))) ≤
        (miUX q - miUS q) +
          Real.binEntropy (watermarkAvgError pS (C (k + 1))) / ((k + 1 : ℝ) * Real.log 2) ∧
      miUXGivenS q ≤
        (r (k + 1) : ℝ) / (k + 1 : ℝ) +
          2 * (watermarkMaxCovertTV pS pXGivenS (C (k + 1)) *
            Real.logb 2 (Fintype.card X * Fintype.card S) +
            Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (k + 1))) (1 / 2)) /
              ((k + 1 : ℝ) * Real.log 2)) +
          4 * (watermarkMaxCovertTV pS pXGivenS (C (k + 1)) * Real.logb 2 (Fintype.card X) +
            Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (k + 1))) (1 / 2)) /
              Real.log 2) := fun k ↦ exists_singleStep_converse pS pXGivenS (C (k + 1))
  obtain ⟨q, hq_spec⟩ := Classical.axiomOfChoice hstep
  have hq_tv (k : ℕ) :
      pmfTVDist ((q k).map (fun z ↦ (z.2.2, z.2.1))) (channelJointPMF pS pXGivenS) ≤
        watermarkMaxCovertTV pS pXGivenS (C (k + 1)) := (hq_spec k).1
  have hq_gp (k : ℕ) :
      ((ℓ (k + 1) : ℝ) / (k + 1 : ℝ)) * (1 - watermarkAvgError pS (C (k + 1))) ≤
        (miUX (q k) - miUS (q k)) +
          Real.binEntropy (watermarkAvgError pS (C (k + 1))) / ((k + 1 : ℝ) * Real.log 2) :=
    (hq_spec k).2.1
  have hq_cov (k : ℕ) :
      miUXGivenS (q k) ≤
        (r (k + 1) : ℝ) / (k + 1 : ℝ) +
          2 * (watermarkMaxCovertTV pS pXGivenS (C (k + 1)) *
            Real.logb 2 (Fintype.card X * Fintype.card S) +
            Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (k + 1))) (1 / 2)) /
              ((k + 1 : ℝ) * Real.log 2)) +
          4 * (watermarkMaxCovertTV pS pXGivenS (C (k + 1)) * Real.logb 2 (Fintype.card X) +
            Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (k + 1))) (1 / 2)) /
              Real.log 2) := (hq_spec k).2.2
  obtain ⟨q₀, φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_pmf q
  have hshift : Tendsto (fun k : ℕ ↦ φ k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
  have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hshift)
  have herr_sub : Tendsto (fun k ↦ watermarkAvgError pS (C (φ k + 1))) atTop (nhds 0) :=
    herr_lim.comp hshift
  have htv_sub :
      Tendsto (fun k ↦ watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) atTop (nhds 0) :=
    htv_lim.comp hshift
  have hbin_err :
      Tendsto (fun k ↦ Real.binEntropy (watermarkAvgError pS (C (φ k + 1)))) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.binEntropy_zero] using
      (Real.binEntropy_continuous.tendsto 0).comp herr_sub
  have hbin_tv :
      Tendsto (fun k ↦
        Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) (1 / 2)))
        atTop (nhds 0) := by
    have hc : Continuous fun t : ℝ ↦ Real.binEntropy (min t (1 / 2)) :=
      Real.binEntropy_continuous.comp (continuous_id.min continuous_const)
    simpa only [Function.comp_def, min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.binEntropy_zero] using (hc.tendsto 0).comp htv_sub
  obtain ⟨hmi_x, hmi_s, hmi_xs⟩ := tendsto_mi_tri (fun k ↦ q (φ k)) q₀ hφ_lim
  have hmarg : q₀.map (fun z ↦ (z.2.2, z.2.1)) = channelJointPMF pS pXGivenS := by
    ext ⟨s, x⟩
    refine (ENNReal.toReal_eq_toReal_iff'
      ((q₀.map (fun z ↦ (z.2.2, z.2.1))).apply_ne_top (s, x))
      ((channelJointPMF pS pXGivenS).apply_ne_top (s, x))).mp ?_
    have ht1 : Tendsto (fun k ↦ ((q (φ k)).map (fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal)
        atTop (nhds ((q₀.map (fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal)) :=
      tendsto_map_toReal (fun k ↦ q (φ k)) q₀ hφ_lim (fun z ↦ (z.2.2, z.2.1)) (s, x)
    have ht2 : Tendsto (fun k ↦ ((q (φ k)).map (fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal)
        atTop (nhds ((channelJointPMF pS pXGivenS (s, x)).toReal)) := by
      have hdiff : Tendsto (fun k ↦ |((q (φ k)).map (fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal -
          (channelJointPMF pS pXGivenS (s, x)).toReal|) atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (by simpa using htv_sub.mul_const 2)
        have hle1 : |((q (φ k)).map (fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal -
            (channelJointPMF pS pXGivenS (s, x)).toReal| ≤
            pmfL1Dist ((q (φ k)).map (fun z ↦ (z.2.2, z.2.1))) (channelJointPMF pS pXGivenS) := by
          rw [pmfL1Dist_def]
          exact Finset.single_le_sum (f := fun z ↦
            |((q (φ k)).map (fun z ↦ (z.2.2, z.2.1)) z).toReal -
              (channelJointPMF pS pXGivenS z).toReal|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ (s, x))
        have hle2 : pmfL1Dist ((q (φ k)).map (fun z ↦ (z.2.2, z.2.1)))
            (channelJointPMF pS pXGivenS) ≤
            watermarkMaxCovertTV pS pXGivenS (C (φ k + 1)) * 2 := by
          have h := hq_tv (φ k)
          rw [pmfTVDist_eq_pmfL1Dist_div_two] at h
          linarith
        exact hle1.trans hle2
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff
    exact tendsto_nhds_unique ht1 ht2
  have hgp_lim : L ≤ miUX q₀ - miUS q₀ := by
    have hL : Tendsto (fun k ↦ ((ℓ (φ k + 1) : ℝ) / (φ k + 1 : ℝ)) *
        (1 - watermarkAvgError pS (C (φ k + 1)))) atTop (nhds L) := by
      simpa using (hℓ_lim.comp hshift).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub herr_sub)
    have hR_lim : Tendsto (fun k ↦ (miUX (q (φ k)) - miUS (q (φ k))) +
        Real.binEntropy (watermarkAvgError pS (C (φ k + 1))) /
          ((φ k + 1 : ℝ) * Real.log 2)) atTop (nhds (miUX q₀ - miUS q₀)) := by
      have hterm : Tendsto (fun k ↦ Real.binEntropy (watermarkAvgError pS (C (φ k + 1))) /
          ((φ k + 1 : ℝ) * Real.log 2)) atTop (nhds 0) := by
        have h1 : (fun k ↦ Real.binEntropy (watermarkAvgError pS (C (φ k + 1))) /
            ((φ k + 1 : ℝ) * Real.log 2)) =
            fun k ↦ Real.binEntropy (watermarkAvgError pS (C (φ k + 1))) *
              (((φ k : ℝ) + 1)⁻¹ / Real.log 2) := funext fun k ↦ by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
        rw [h1]; simpa using hbin_err.mul (hinv.div_const _)
      simpa using (hmi_x.sub hmi_s).add hterm
    exact le_of_tendsto_of_tendsto hL hR_lim (Eventually.of_forall fun k ↦ hq_gp (φ k))
  have hcov_lim : miUXGivenS q₀ ≤ L_K := by
    have hR_lim : Tendsto (fun k ↦ (r (φ k + 1) : ℝ) / (φ k + 1 : ℝ) +
        2 * (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1)) *
          Real.logb 2 (Fintype.card X * Fintype.card S) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) (1 / 2)) /
            ((φ k + 1 : ℝ) * Real.log 2)) +
        4 * (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1)) * Real.logb 2 (Fintype.card X) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) (1 / 2)) /
            Real.log 2)) atTop (nhds L_K) := by
      have ht1 : Tendsto (fun k ↦ watermarkMaxCovertTV pS pXGivenS (C (φ k + 1)) *
          Real.logb 2 (Fintype.card X * Fintype.card S) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) (1 / 2)) /
            ((φ k + 1 : ℝ) * Real.log 2)) atTop (nhds 0) := by
        have hbin2 : Tendsto (fun k ↦
            Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) (1 / 2)) /
              ((φ k + 1 : ℝ) * Real.log 2)) atTop (nhds 0) := by
          have h1 : (fun k ↦
              Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) (1 / 2)) /
                ((φ k + 1 : ℝ) * Real.log 2)) =
              fun k ↦ Real.binEntropy
                  (min (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) (1 / 2)) *
                (((φ k : ℝ) + 1)⁻¹ / Real.log 2) := funext fun k ↦ by
            simp only [div_eq_mul_inv, mul_inv]
          rw [h1]; simpa using hbin_tv.mul (hinv.div_const _)
        simpa using (htv_sub.mul_const _).add hbin2
      have ht2 : Tendsto (fun k ↦ watermarkMaxCovertTV pS pXGivenS (C (φ k + 1)) *
          Real.logb 2 (Fintype.card X) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS (C (φ k + 1))) (1 / 2)) /
            Real.log 2) atTop (nhds 0) := by
        simpa using (htv_sub.mul_const _).add (hbin_tv.div_const _)
      simpa using ((hr_lim.comp hshift).add (tendsto_const_nhds.mul ht1)).add
        (tendsto_const_nhds.mul ht2)
    exact le_of_tendsto_of_tendsto hmi_xs hR_lim (Eventually.of_forall fun k ↦ hq_cov (φ k))
  obtain ⟨pUGivenS, W, hsingle, hcov⟩ := exists_channels_of_joint pS pXGivenS q₀ hmarg
  exact ⟨pUGivenS, W, hcov, hRL.trans (hsingle ▸ hgp_lim), (hsingle ▸ hcov_lim).trans hLKR⟩

/-- **Converse capacity inequality** (`Twocolumn.tex`, Theorem 1; `appendix.tex`, Section B):
operational covert watermarking capacity is bounded above by `singleLetterCapacity pS pXGivenS`. -/
theorem covertWatermarkCapacity_le_singleLetterCapacity {X S : Type*} [Fintype X] [Fintype S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) :
    covertWatermarkCapacity pS pXGivenS ≤ singleLetterCapacity pS pXGivenS := by
  rw [covertWatermarkCapacity_def, singleLetterCapacity_def]
  refine csSup_le ⟨0, 0, isAchievableRatePair_zero pS pXGivenS⟩ ?_
  rintro R ⟨R_K, hach⟩
  obtain ⟨pUGivenS, W, hcov, hR, _⟩ :=
    exists_covertSingleLetter_of_isAchievableRatePair pS pXGivenS hach
  refine hR.trans (le_csSup (bddAbove_singleLetterFeasibleRates pS pXGivenS) ?_)
  exact (mem_singleLetterFeasibleRates_iff).2 ⟨_, inferInstance, pUGivenS, W, hcov, rfl⟩

/-- **Attainment of `singleLetterCapacity`** on a finite auxiliary alphabet of size
`|X| |S| + 2`. -/
theorem exists_maximizer_singleLetterCapacity {X S : Type*} [Fintype X] [Fintype S]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) :
    ∃ (pUGivenS : DiscreteChannel S (Fin (Fintype.card X * Fintype.card S + 2)))
      (W : DiscreteChannel (Fin (Fintype.card X * Fintype.card S + 2) × S) X),
      IsCovertSingleLetter pS pXGivenS pUGivenS W ∧
        miUX (singleLetterJointPMF pS pUGivenS W) -
          miUS (singleLetterJointPMF pS pUGivenS W) =
          singleLetterCapacity pS pXGivenS := by
  have _ : Nonempty S := pS.support_nonempty.nonempty
  have _ : Nonempty X := (pXGivenS (Classical.arbitrary S)).support_nonempty.nonempty
  let C := singleLetterCapacity pS pXGivenS
  have hstep (n : ℕ) :
      ∃ q : PMF (Fin (Fintype.card X * Fintype.card S + 2) × X × S),
        q.map (fun z ↦ (z.2.2, z.2.1)) = channelJointPMF pS pXGivenS ∧
        C - ((n : ℝ) + 1)⁻¹ < miUX q - miUS q ∧ miUX q - miUS q ≤ C := by
    have hlt : C - ((n : ℝ) + 1)⁻¹ < sSup (singleLetterFeasibleRates pS pXGivenS) := by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      rw [← singleLetterCapacity_def]; dsimp only [C]; linarith
    obtain ⟨r, hr_mem, hlt_r⟩ := (lt_csSup_iff (bddAbove_singleLetterFeasibleRates pS pXGivenS)
      ⟨0, zero_mem_singleLetterFeasibleRates pS pXGivenS⟩).mp hlt
    have hr_le : r ≤ C := by
      dsimp only [C]; rw [singleLetterCapacity_def]
      exact le_csSup (bddAbove_singleLetterFeasibleRates pS pXGivenS) hr_mem
    rcases mem_singleLetterFeasibleRates_iff.mp hr_mem with ⟨U, _, pUGivenS, W, hcov, rfl⟩
    obtain ⟨q, hq_snd, hq_ux, hq_us⟩ :=
      exists_supportReduction_cap (singleLetterJointPMF pS pUGivenS W)
    have hmarg : q.map (fun z ↦ (z.2.2, z.2.1)) = channelJointPMF pS pXGivenS := by
      rw [show q.map (fun z ↦ (z.2.2, z.2.1)) = (q.map Prod.snd).map Prod.swap by
        rw [PMF.map_comp]; rfl, hq_snd, PMF.map_comp]
      exact isCovertSingleLetter_iff_map.mp hcov
    exact ⟨q, hmarg, by rwa [hq_ux, hq_us], by rwa [hq_ux, hq_us]⟩
  choose q hq_marg hq_lt hq_le using hstep
  obtain ⟨q₀, φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_pmf q
  have hmarg : q₀.map (fun z ↦ (z.2.2, z.2.1)) = channelJointPMF pS pXGivenS := by
    ext ⟨s, x⟩
    refine (ENNReal.toReal_eq_toReal_iff'
      ((q₀.map (fun z ↦ (z.2.2, z.2.1))).apply_ne_top (s, x))
      ((channelJointPMF pS pXGivenS).apply_ne_top (s, x))).mp ?_
    have ht1 : Tendsto (fun k ↦ ((q (φ k)).map (fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal)
        atTop (nhds ((q₀.map (fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal)) :=
      tendsto_map_toReal (fun k ↦ q (φ k)) q₀ hφ_lim (fun z ↦ (z.2.2, z.2.1)) (s, x)
    have ht2 : Tendsto (fun k ↦ ((q (φ k)).map (fun z ↦ (z.2.2, z.2.1)) (s, x)).toReal)
        atTop (nhds ((channelJointPMF pS pXGivenS (s, x)).toReal)) := by
      simp_rw [hq_marg]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  obtain ⟨hmi_x, hmi_s, _⟩ := tendsto_mi_tri (fun k ↦ q (φ k)) q₀ hφ_lim
  have hC_lim : Tendsto (fun k ↦ miUX (q (φ k)) - miUS (q (φ k))) atTop (nhds C) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds
      (fun k ↦ (hq_lt (φ k)).le) (fun k ↦ hq_le (φ k))
  have hval : miUX q₀ - miUS q₀ = C := tendsto_nhds_unique (hmi_x.sub hmi_s) hC_lim
  obtain ⟨pUGivenS, W, hsingle, hcov⟩ := exists_channels_of_joint pS pXGivenS q₀ hmarg
  exact ⟨pUGivenS, W, hcov, hsingle ▸ hval⟩

end MainConverse

end Papers.arxiv_2605_16709

end

end
