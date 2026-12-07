module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.InformationTools

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Haystack Channel Reductions and Selection Enrichment Bound

Independence and mutual-information helpers, reductions of `IsGlobalTargetChannel` and
`IsDecoupledClaimChannel` to `IsHaystackChannel`, and the selection enrichment bound
(`lem:enrichment`, `eq:enrichment`) for `arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.indepFun_prod_right_of_indepFun`,
  `indepFun_cond_inter_preimage`, `indepFun_coord_compl_of_iIndepFun`,
  `klDiv_map_measurableEquiv`, `mutualInfoRV_prod_right_of_indepFun`: conditional independence and
  mutual-information invariance helpers.
- `Papers.arxiv_2602_09127.IsGlobalTargetChannel.toIsHaystackChannel`,
  `IsDecoupledClaimChannel.toIsHaystackChannel`: reductions of the global-target and
  decoupled-claim specializations to `IsHaystackChannel`.
- `Papers.arxiv_2602_09127.enrichment_bound`, `enrichment_bound_det`: selection enrichment bound
  on $\mathbb{P}(T = \mathrm{true} \mid S = \mathrm{true})$ for randomized and deterministic
  screening rules (`lem:enrichment`).

## Source correspondence

- `sections/system_model.tex`: channel specializations (`lines 99–106`).
- `sections/theory.tex`: Lemma `\label{lem:enrichment}`.
- `sections/appendices.tex`: proof of `lem:enrichment` (`lines 11–48`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ### 1. Independence, conditioning, and mutual-information helpers -/

section IndependenceAndKLHelpers

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private lemma indepFun_zero_measure (f : Ω → α) (g : Ω → β) :
    IndepFun f g (0 : Measure Ω) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _; simp

/-- Iterated conditional measure `cond (cond μ s) t` equals `cond μ (s ∩ t)` for measurable
`t`. -/
lemma cond_cond_eq_cond_inter_of_right (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Set Ω) {t : Set Ω} (ht : MeasurableSet t) :
    ProbabilityTheory.cond (ProbabilityTheory.cond μ s) t = ProbabilityTheory.cond μ (s ∩ t) := by
  by_cases hst : μ (s ∩ t) = 0
  · have hct : (ProbabilityTheory.cond μ s) t = 0 := by
      rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply ht,
        Set.inter_comm, hst, mul_zero]
    rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr hct),
      ProbabilityTheory.cond_eq_zero.2 (Or.inr hst)]
  · have hs0 : μ s ≠ 0 := fun hs ↦ hst (measure_mono_null Set.inter_subset_left hs)
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, ProbabilityTheory.cond, smul_apply,
      smul_eq_mul, Measure.restrict_apply ht, Set.inter_comm t s, Measure.restrict_smul,
      Measure.restrict_restrict ht, Set.inter_comm t s, smul_smul]
    congr 1
    rw [ENNReal.mul_inv (Or.inr (measure_ne_top μ _)) (Or.inl (ENNReal.inv_ne_top.2 hs0)),
      inv_inv, mul_comm (μ s), mul_assoc, ENNReal.mul_inv_cancel hs0 (measure_ne_top μ s), mul_one]

/-- If `(X, Y)` is independent of `Z` and `X` is independent of `Y`, then `X` is independent of
`(Y, Z)`. -/
lemma indepFun_prod_right_of_indepFun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY_Z : IndepFun (fun ω ↦ (X ω, Y ω)) Z μ) (hXY : IndepFun X Y μ) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) μ := by
  have hYZ : IndepFun Y Z μ := hXY_Z.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 hYZ]
  refine Measure.ext_prod fun {A D} hA hD ↦ ?_
  have heq : Measure.map Prod.snd ((μ.map fun ω ↦ (X ω, (Y ω, Z ω))).restrict (A ×ˢ Set.univ)) =
      μ (X ⁻¹' A) • ((μ.map Y).prod (μ.map Z)) := by
    refine Measure.ext_prod fun {B C} hB hC ↦ ?_
    rw [Measure.map_apply measurable_snd (hB.prod hC),
      Measure.restrict_apply (measurable_snd (hB.prod hC)),
      show Prod.snd ⁻¹' (B ×ˢ C) ∩ A ×ˢ (Set.univ : Set (β × γ)) = A ×ˢ (B ×ˢ C) by
        ext p; simp [and_comm],
      Measure.map_apply (hX.prodMk (hY.prodMk hZ)) (hA.prod (hB.prod hC)),
      show (fun ω ↦ (X ω, (Y ω, Z ω))) ⁻¹' (A ×ˢ (B ×ˢ C)) =
        (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ B) ∩ Z ⁻¹' C by ext ω; simp [and_assoc],
      hXY_Z.measure_inter_preimage_eq_mul (A ×ˢ B) C (hA.prod hB) hC,
      show (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ B) = X ⁻¹' A ∩ Y ⁻¹' B from rfl,
      hXY.measure_inter_preimage_eq_mul A B hA hB, smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.map_apply hY hB, Measure.map_apply hZ hC, mul_assoc]
  have h1 := congrArg (fun ν : Measure (β × γ) ↦ ν D) heq
  rwa [Measure.map_apply measurable_snd hD, Measure.restrict_apply (measurable_snd hD),
    show Prod.snd ⁻¹' D ∩ A ×ˢ (Set.univ : Set (β × γ)) = A ×ˢ D by ext p; simp [and_comm],
    smul_apply, smul_eq_mul, ← Measure.map_apply hX hA, ← Measure.prod_prod] at h1

/-- Independence between `X` and `Y` is preserved under conditioning on `X ⁻¹' A ∩ Y ⁻¹' B`. -/
lemma indepFun_cond_inter_preimage {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    IndepFun X Y (ProbabilityTheory.cond μ (X ⁻¹' A ∩ Y ⁻¹' B)) := by
  have hmAB : MeasurableSet (X ⁻¹' A ∩ Y ⁻¹' B) := (hX hA).inter (hY hB)
  by_cases h0 : μ (X ⁻¹' A ∩ Y ⁻¹' B) = 0
  · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure X Y
  · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) h0
    have hAB := hXY.measure_inter_preimage_eq_mul A B hA hB
    have hA0 : μ (X ⁻¹' A) ≠ 0 := fun h ↦ h0 (by simp [hAB, h])
    have hB0 : μ (Y ⁻¹' B) ≠ 0 := fun h ↦ h0 (by simp [hAB, h])
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
    rw [ProbabilityTheory.cond_apply hmAB, ProbabilityTheory.cond_apply hmAB,
      ProbabilityTheory.cond_apply hmAB,
      show (X ⁻¹' A ∩ Y ⁻¹' B) ∩ (X ⁻¹' s ∩ Y ⁻¹' t) = X ⁻¹' (A ∩ s) ∩ Y ⁻¹' (B ∩ t) by
        ext; simp; tauto,
      show (X ⁻¹' A ∩ Y ⁻¹' B) ∩ X ⁻¹' s = X ⁻¹' (A ∩ s) ∩ Y ⁻¹' B by ext; simp; tauto,
      show (X ⁻¹' A ∩ Y ⁻¹' B) ∩ Y ⁻¹' t = X ⁻¹' A ∩ Y ⁻¹' (B ∩ t) by ext; simp; tauto,
      hXY.measure_inter_preimage_eq_mul _ _ (hA.inter hs) (hB.inter ht),
      hXY.measure_inter_preimage_eq_mul _ _ (hA.inter hs) hB,
      hXY.measure_inter_preimage_eq_mul _ _ hA (hB.inter ht), hAB,
      ENNReal.mul_inv (Or.inl hA0) (Or.inl (measure_ne_top μ _))]
    calc (μ (X ⁻¹' A))⁻¹ * (μ (Y ⁻¹' B))⁻¹ * (μ (X ⁻¹' (A ∩ s)) * μ (Y ⁻¹' (B ∩ t)))
        = ((μ (X ⁻¹' A))⁻¹ * μ (X ⁻¹' (A ∩ s))) * ((μ (Y ⁻¹' B))⁻¹ * μ (Y ⁻¹' (B ∩ t))) := by ring
      _ = ((μ (X ⁻¹' A))⁻¹ * μ (X ⁻¹' (A ∩ s)) * (μ (Y ⁻¹' B) * (μ (Y ⁻¹' B))⁻¹)) *
            ((μ (Y ⁻¹' B))⁻¹ * μ (Y ⁻¹' (B ∩ t)) * (μ (X ⁻¹' A) * (μ (X ⁻¹' A))⁻¹)) := by
          rw [ENNReal.mul_inv_cancel hB0 (measure_ne_top μ _),
            ENNReal.mul_inv_cancel hA0 (measure_ne_top μ _), mul_one, mul_one]
      _ = _ := by ring

private lemma map_cond_inter_preimage_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h0 : μ (X ⁻¹' A ∩ Y ⁻¹' B) ≠ 0) :
    (ProbabilityTheory.cond μ (X ⁻¹' A ∩ Y ⁻¹' B)).map X =
      (ProbabilityTheory.cond μ (X ⁻¹' A)).map X := by
  have hAB := hXY.measure_inter_preimage_eq_mul A B hA hB
  have hA0 : μ (X ⁻¹' A) ≠ 0 := fun h ↦ h0 (by simp [hAB, h])
  have hB0 : μ (Y ⁻¹' B) ≠ 0 := fun h ↦ h0 (by simp [hAB, h])
  ext s hs
  rw [Measure.map_apply hX hs, Measure.map_apply hX hs,
    ProbabilityTheory.cond_apply ((hX hA).inter (hY hB)), ProbabilityTheory.cond_apply (hX hA),
    show (X ⁻¹' A ∩ Y ⁻¹' B) ∩ X ⁻¹' s = X ⁻¹' (A ∩ s) ∩ Y ⁻¹' B by ext; simp; tauto,
    show X ⁻¹' A ∩ X ⁻¹' s = X ⁻¹' (A ∩ s) from rfl,
    hXY.measure_inter_preimage_eq_mul (A ∩ s) B (hA.inter hs) hB, hAB,
    ENNReal.mul_inv (Or.inl hA0) (Or.inl (measure_ne_top μ _))]
  calc (μ (X ⁻¹' A))⁻¹ * (μ (Y ⁻¹' B))⁻¹ * (μ (X ⁻¹' (A ∩ s)) * μ (Y ⁻¹' B))
      = (μ (X ⁻¹' A))⁻¹ * μ (X ⁻¹' (A ∩ s)) * (μ (Y ⁻¹' B) * (μ (Y ⁻¹' B))⁻¹) := by ring
    _ = (μ (X ⁻¹' A))⁻¹ * μ (X ⁻¹' (A ∩ s)) := by
        rw [ENNReal.mul_inv_cancel hB0 (measure_ne_top μ _), mul_one]

/-- Under mutual independence `iIndepFun f μ` on a finite index type `ι`, coordinate `i` is
independent of the remaining coordinates `{j : ι // j ≠ i}`. -/
lemma indepFun_coord_compl_of_iIndepFun {ι : Type*} [Finite ι]
    {E : ι → Type*} [∀ k, MeasurableSpace (E k)] {μ : Measure Ω}
    {f : ∀ k, Ω → E k} (hf : iIndepFun f μ) (hm : ∀ k, Measurable (f k)) (i : ι) :
    IndepFun (f i) (fun ω (j : {j : ι // j ≠ i}) ↦ f j.1 ω) μ := by
  classical
  let _ := Fintype.ofFinite ι
  exact (hf.indepFun_finset ({i} : Finset ι) ({i}ᶜ : Finset ι) disjoint_compl_right hm).comp
    (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ι)))
    (measurable_pi_iff.2 fun (j : {j : ι // j ≠ i}) ↦ measurable_pi_apply
      (⟨j.1, Finset.mem_compl.2 (Finset.notMem_singleton.2 j.2)⟩ : ({i}ᶜ : Finset ι)))

/-- Kullback–Leibler divergence is invariant under pushforward by a measurable equivalence. -/
lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Dropping an independent component `Z` from the right argument of `mutualInfoRV` preserves
mutual information. -/
lemma mutualInfoRV_prod_right_of_indepFun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun (fun ω ↦ (X ω, Y ω)) Z μ) :
    mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) μ = mutualInfoRV X Y μ := by
  have hYZ : IndepFun Y Z μ := hind.comp measurable_snd measurable_id
  rw [mutualInfoRV_def, mutualInfo_def,
    Measure.fst_map_prodMk₀ hX.aemeasurable (hY.prodMk hZ).aemeasurable,
    Measure.snd_map_prodMk₀ hX.aemeasurable (hY.prodMk hZ).aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 hYZ,
    ← klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodAssoc.symm]
  have h1 : (μ.map fun ω ↦ (X ω, (Y ω, Z ω))).map MeasurableEquiv.prodAssoc.symm =
      (μ.map fun ω ↦ (X ω, Y ω)).prod (μ.map Z) := by
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hX.prodMk (hY.prodMk hZ))]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable
      hZ.aemeasurable).1 hind
  have h2 : ((μ.map X).prod ((μ.map Y).prod (μ.map Z))).map MeasurableEquiv.prodAssoc.symm =
      ((μ.map X).prod (μ.map Y)).prod (μ.map Z) :=
    (measurePreserving_prodAssoc (μ.map X) (μ.map Y) (μ.map Z)).symm.map_eq
  rw [h1, h2, Measure.klDiv_prod_left, measure_univ, one_mul, mutualInfoRV_def, mutualInfo_def,
    Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable,
    Measure.snd_map_prodMk₀ hX.aemeasurable hY.aemeasurable]

end IndependenceAndKLHelpers

/-! ### 2. Channel specialization bridges (`sections/system_model.tex:99-106`) -/

section ChannelBridges

variable {Ω 𝓣 𝓣₀ 𝓩 𝓥 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
  [MeasurableSpace 𝓣₀] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]

/-- Each record `(T i, Z i)` of an `IsHaystackChannel` satisfies `IsScreeningRecord`. -/
lemma isScreeningRecord_of_haystack {K : ℕ}
    {P : Measure Ω} {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {p J Iver : ℝ} (hchan : IsHaystackChannel P Θ T Z V p J Iver) (i : Fin K) :
    IsScreeningRecord P Θ (T i) (Z i) p :=
  isScreeningRecord_iff.2 ⟨hchan.hp, hchan.measurable_theta, hchan.measurable_type i,
    hchan.measurable_screen i, hchan.prob_type_true i,
    hchan.screen_indep_theta.comp (measurable_pi_apply i) measurable_id⟩

private lemma measurable_combine_screen_other {K : ℕ} (i : Fin K) :
    Measurable (fun p : 𝓩 × ({j : Fin K // j ≠ i} → Bool × 𝓩 × 𝓥) ↦
      (fun j : Fin K ↦ if hj : j = i then p.1 else (p.2 ⟨j, hj⟩).2.1,
       fun j : {j : Fin K // j ≠ i} ↦ ((p.2 j).1, (p.2 j).2.2))) := by
  refine (measurable_pi_iff.2 fun j ↦ ?_).prodMk (measurable_pi_iff.2 fun j ↦ ?_)
  · by_cases hj : j = i
    · simp only [hj, ↓reduceDIte]; exact measurable_fst
    · simp only [hj, ↓reduceDIte]
      exact measurable_snd.fst.comp
        ((measurable_pi_apply (⟨j, hj⟩ : {k : Fin K // k ≠ i})).comp measurable_snd)
  · exact (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
      (measurable_snd.snd.comp ((measurable_pi_apply j).comp measurable_snd))

/-- Every global-$\Theta$ haystack channel (`IsGlobalTargetChannel`) satisfies the unified
`IsHaystackChannel` interface (`sections/system_model.tex:99-106`). -/
theorem IsGlobalTargetChannel.toIsHaystackChannel {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩}
    {V : Fin K → Ω → 𝓥} {p J Iver : ℝ}
    (h : IsGlobalTargetChannel P Θ T Z V p J Iver) :
    IsHaystackChannel P Θ T Z V p J Iver where
  hp := h.hp
  measurable_theta := h.measurable_theta
  measurable_type i := (isScreeningRecord_iff.1 (h.screening i).1).2.2.1
  measurable_screen i := (isScreeningRecord_iff.1 (h.screening i).1).2.2.2.1
  measurable_verif i := (isVerificationChannel_iff.1 (h.verification i).1).1
  indep_records := h.indep_screen
  prob_type_true i := (isScreeningRecord_iff.1 (h.screening i).1).2.2.2.2.1
  screen_quality i := (h.screening i).2
  screen_indep_theta := h.screen_indep_theta
  verif_condIndep i θ b := by
    have hT : ∀ k, Measurable (T k) := fun k ↦ (isScreeningRecord_iff.1 (h.screening k).1).2.2.1
    have hZ : ∀ k, Measurable (Z k) :=
      fun k ↦ (isScreeningRecord_iff.1 (h.screening k).1).2.2.2.1
    have hV : ∀ k, Measurable (V k) :=
      fun k ↦ (isVerificationChannel_iff.1 (h.verification k).1).1
    have hcond : ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T i ω = b} =
        ProbabilityTheory.cond (ProbabilityTheory.cond P {ω | Θ ω = θ}) {ω | T i ω = b} :=
      (cond_cond_eq_cond_inter_of_right P {ω | Θ ω = θ}
        (hT i (measurableSet_singleton b))).symm
    by_cases h0 : P {ω | Θ ω = θ ∧ T i ω = b} = 0
    · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure _ _
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
      have _ : IsProbabilityMeasure
          (ProbabilityTheory.cond (ProbabilityTheory.cond P {ω | Θ ω = θ}) {ω | T i ω = b}) := by
        rw [← hcond]; infer_instance
      have _ : IsProbabilityMeasure (ProbabilityTheory.cond P {ω | Θ ω = θ}) :=
        ProbabilityTheory.cond_isProbabilityMeasure (μ := P)
          (fun hz ↦ h0 (measure_mono_null (fun (_ : Ω) hω ↦ hω.1) hz))
      let W : Ω → {j : Fin K // j ≠ i} → Bool × 𝓩 × 𝓥 :=
        fun ω j ↦ (T j.1 ω, Z j.1 ω, V j.1 ω)
      have hmW : Measurable W :=
        measurable_pi_iff.2 fun j ↦ (hT j.1).prodMk ((hZ j.1).prodMk (hV j.1))
      have hind_i := indepFun_coord_compl_of_iIndepFun (h.cond_iIndep_given_theta θ)
        (fun k ↦ (hT k).prodMk ((hZ k).prodMk (hV k))) i
      have hind_cond := indepFun_cond_inter_preimage
        ((hT i).prodMk ((hZ i).prodMk (hV i))) hmW hind_i
        (A := {b} ×ˢ Set.univ) (B := Set.univ)
        ((measurableSet_singleton b).prod MeasurableSet.univ) MeasurableSet.univ
      rw [show (fun ω ↦ (T i ω, Z i ω, V i ω)) ⁻¹' ({b} ×ˢ (Set.univ : Set (𝓩 × 𝓥))) ∩
            W ⁻¹' Set.univ = {ω | T i ω = b} by ext; simp] at hind_cond
      have hZV_W : IndepFun (fun ω ↦ (V i ω, Z i ω)) W
          (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T i ω = b}) := by
        rw [hcond]
        exact hind_cond.comp (measurable_snd.snd.prodMk measurable_snd.fst) measurable_id
      have hV_ZW := indepFun_prod_right_of_indepFun (hV i) (hZ i) hmW hZV_W
        ((isVerificationChannel_iff.1 (h.verification i).1).2.1 θ b)
      refine (hV_ZW.comp measurable_id (measurable_combine_screen_other i)).congr
        Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply, id_eq, W]; congr 1; ext j
      by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  verif_uninformative i := (isVerificationChannel_iff.1 (h.verification i).1).2.2
  verif_informative i := (h.verification i).2

private lemma decoupled_split {K : ℕ} {P : Measure Ω} {Θ : Fin K → Ω → 𝓣₀}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {p J Iver : ℝ}
    (h : IsDecoupledClaimChannel P Θ T Z V p J Iver) (i : Fin K) :
    Measurable (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ∧
      Measurable (fun ω (j : {j : Fin K // j ≠ i}) ↦
        (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ∧
      IndepFun (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω))
        (fun ω (j : {j : Fin K // j ≠ i}) ↦ (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) P :=
  ⟨(h.measurable_claim i).prodMk ((h.measurable_type i).prodMk
      ((h.measurable_screen i).prodMk (h.measurable_verif i))),
    measurable_pi_iff.2 fun j ↦ (h.measurable_claim j.1).prodMk
      ((h.measurable_type j.1).prodMk
        ((h.measurable_screen j.1).prodMk (h.measurable_verif j.1))),
    indepFun_coord_compl_of_iIndepFun h.indep_full_records
      (fun k ↦ (h.measurable_claim k).prodMk ((h.measurable_type k).prodMk
        ((h.measurable_screen k).prodMk (h.measurable_verif k)))) i⟩

private lemma measurable_comb_coord {K : ℕ} (i : Fin K) :
    Measurable (fun p : 𝓣₀ × ({j : Fin K // j ≠ i} → 𝓣₀) ↦
      fun k : Fin K ↦ if hk : k = i then p.1 else p.2 ⟨k, hk⟩) :=
  measurable_pi_iff.2 fun k ↦
    if hk : k = i then by simp only [hk, ↓reduceDIte]; exact measurable_fst
    else by
      simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k, hk⟩ : {j : Fin K // j ≠ i})).comp measurable_snd

/-- Every decoupled per-record claim channel (`IsDecoupledClaimChannel`) satisfies the unified
`IsHaystackChannel` interface with vector target $\Theta = (\Theta_1, \dots, \Theta_K)$
(`sections/system_model.tex:101-106`, `asmp:decoupled-claims`). -/
theorem IsDecoupledClaimChannel.toIsHaystackChannel [MeasurableSingletonClass 𝓣₀] {K : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin K → Ω → 𝓣₀}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {p J Iver : ℝ}
    (h : IsDecoupledClaimChannel P Θ T Z V p J Iver) :
    IsHaystackChannel P (fun ω i ↦ Θ i ω) T Z V p J Iver where
  hp := h.hp
  measurable_theta := measurable_pi_iff.2 h.measurable_claim
  measurable_type := h.measurable_type
  measurable_screen := h.measurable_screen
  measurable_verif := h.measurable_verif
  indep_records := h.indep_screen
  prob_type_true := h.prob_type_true
  screen_quality := h.screen_quality
  screen_indep_theta := h.claims_indep_screen.symm
  verif_condIndep i θ b := by
    rcases decoupled_split h i with ⟨hmU_i, hmU_rest, hind_split⟩
    let A : Set (𝓣₀ × Bool × 𝓩 × 𝓥) := {θ i} ×ˢ ({b} ×ˢ Set.univ)
    let B : Set ({j : Fin K // j ≠ i} → 𝓣₀ × Bool × 𝓩 × 𝓥) :=
      Set.pi Set.univ fun j ↦ {θ j.1} ×ˢ Set.univ
    have hA : MeasurableSet A :=
      (measurableSet_singleton (θ i)).prod ((measurableSet_singleton b).prod MeasurableSet.univ)
    have hB : MeasurableSet B := MeasurableSet.univ_pi fun j ↦
      (measurableSet_singleton (θ j.1)).prod MeasurableSet.univ
    have hev : {ω | (fun k ↦ Θ k ω) = θ ∧ T i ω = b} =
        (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
          (fun ω (j : {j : Fin K // j ≠ i}) ↦ (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B := by
      ext ω; simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_inter_iff, Set.mem_preimage, A, B,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, Set.mem_pi, forall_const,
        Subtype.forall]
      exact ⟨fun ⟨hθ, hb⟩ ↦ ⟨⟨hθ i, hb⟩, fun j _ ↦ hθ j⟩, fun ⟨⟨hθi, hb⟩, hθj⟩ ↦
        ⟨fun k ↦ if hk : k = i then hk ▸ hθi else hθj k hk, hb⟩⟩
    rw [hev]
    by_cases h0 : P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
        (fun ω (j : {j : Fin K // j ≠ i}) ↦ (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B) = 0
    · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure _ _
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
      have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P)
        (fun hz ↦ h0 (measure_mono_null Set.inter_subset_left hz))
      have hind_cond := indepFun_cond_inter_preimage hmU_i hmU_rest hind_split hA hB
      have hmap_eq := map_cond_inter_preimage_eq hmU_i hmU_rest hind_split hA hB h0
      have hevA : (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A =
          {ω | Θ i ω = θ i ∧ T i ω = b} := by ext ω; simp [A]
      have hVZ : IndepFun (V i) (Z i) (ProbabilityTheory.cond P
          ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
            (fun ω (j : {j : Fin K // j ≠ i}) ↦
              (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B)) := by
        rw [indepFun_iff_map_prod_eq_prod_map_map (h.measurable_verif i).aemeasurable
          (h.measurable_screen i).aemeasurable]
        have hm1 : Measurable (fun u : 𝓣₀ × Bool × 𝓩 × 𝓥 ↦ (u.2.2.2, u.2.2.1)) :=
          measurable_snd.snd.snd.prodMk measurable_snd.snd.fst
        have h_1 : (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
            (fun ω (j : {j : Fin K // j ≠ i}) ↦
              (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B)).map
              (fun ω ↦ (V i ω, Z i ω)) =
            (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A)).map
              (fun ω ↦ (V i ω, Z i ω)) := by
          rw [show (fun ω ↦ (V i ω, Z i ω)) =
              (fun u : 𝓣₀ × Bool × 𝓩 × 𝓥 ↦ (u.2.2.2, u.2.2.1)) ∘
                fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω) from rfl,
            ← Measure.map_map hm1 hmU_i, ← Measure.map_map hm1 hmU_i, hmap_eq]
        have h_2 : (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
            (fun ω (j : {j : Fin K // j ≠ i}) ↦
              (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B)).map (V i) =
            (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A)).map
              (V i) := calc
          (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
              (fun ω (j : {j : Fin K // j ≠ i}) ↦
                (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B)).map (V i)
            = ((ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
                (fun ω (j : {j : Fin K // j ≠ i}) ↦
                  (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B)).map
                (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω))).map
                (fun u : 𝓣₀ × Bool × 𝓩 × 𝓥 ↦ u.2.2.2) :=
              (Measure.map_map measurable_snd.snd.snd hmU_i).symm
          _ = ((ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A)).map
                (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω))).map
                (fun u : 𝓣₀ × Bool × 𝓩 × 𝓥 ↦ u.2.2.2) := by rw [hmap_eq]
          _ = (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A)).map
                (V i) := Measure.map_map measurable_snd.snd.snd hmU_i
        have h_3 : (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
            (fun ω (j : {j : Fin K // j ≠ i}) ↦
              (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B)).map (Z i) =
            (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A)).map
              (Z i) := calc
          (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
              (fun ω (j : {j : Fin K // j ≠ i}) ↦
                (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B)).map (Z i)
            = ((ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A ∩
                (fun ω (j : {j : Fin K // j ≠ i}) ↦
                  (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹' B)).map
                (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω))).map
                (fun u : 𝓣₀ × Bool × 𝓩 × 𝓥 ↦ u.2.2.1) :=
              (Measure.map_map measurable_snd.snd.fst hmU_i).symm
          _ = ((ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A)).map
                (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω))).map
                (fun u : 𝓣₀ × Bool × 𝓩 × 𝓥 ↦ u.2.2.1) := by rw [hmap_eq]
          _ = (ProbabilityTheory.cond P ((fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' A)).map
                (Z i) := Measure.map_map measurable_snd.snd.fst hmU_i
        rw [h_1, h_2, h_3]
        exact (indepFun_iff_map_prod_eq_prod_map_map (h.measurable_verif i).aemeasurable
          (h.measurable_screen i).aemeasurable).1
          (hevA ▸ (isVerificationChannel_iff.1 (h.record_verif_channel i).1).2.1 (θ i) b)
      have hmW : Measurable (fun ω (j : {j : Fin K // j ≠ i}) ↦
          (T j.1 ω, Z j.1 ω, V j.1 ω)) := measurable_pi_iff.2 fun j ↦
        (h.measurable_type j.1).prodMk ((h.measurable_screen j.1).prodMk (h.measurable_verif j.1))
      have hV_ZW := indepFun_prod_right_of_indepFun (h.measurable_verif i) (h.measurable_screen i)
        hmW (hind_cond.comp (measurable_snd.snd.snd.prodMk measurable_snd.snd.fst)
          (measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j))) hVZ
      refine (hV_ZW.comp measurable_id (measurable_combine_screen_other i)).congr
        Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply, id_eq]; congr 1; ext j
      by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  verif_uninformative i := by
    rcases decoupled_split h i with ⟨hmU_i, hmU_rest, hind_split⟩
    by_cases h0 : P {ω | T i ω = false} = 0
    · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure _ _
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
      have hev : {ω | T i ω = false} =
          (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' (Set.univ ×ˢ ({false} ×ˢ Set.univ)) ∩
            (fun ω (j : {j : Fin K // j ≠ i}) ↦ (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹'
              Set.univ := by ext ω; simp
      have hind_cond := hev ▸ indepFun_cond_inter_preimage hmU_i hmU_rest hind_split
        (MeasurableSet.univ.prod ((measurableSet_singleton false).prod MeasurableSet.univ))
        MeasurableSet.univ
      have hm_rest : Measurable (fun ω (j : {j : Fin K // j ≠ i}) ↦ Θ j.1 ω) :=
        measurable_pi_iff.2 fun (j : {j : Fin K // j ≠ i}) ↦ h.measurable_claim j.1
      have hV_all := indepFun_prod_right_of_indepFun (h.measurable_verif i) (h.measurable_claim i)
        hm_rest (hind_cond.comp (measurable_snd.snd.snd.prodMk measurable_fst)
          (measurable_pi_iff.2 fun j ↦ measurable_fst.comp (measurable_pi_apply j)))
        (isVerificationChannel_iff.1 (h.record_verif_channel i).1).2.2
      refine (hV_all.comp measurable_id (measurable_comb_coord i)).congr Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun ω ↦ funext fun k ↦ ?_)
      dsimp only [Function.comp_apply]; by_cases hk : k = i <;> [subst hk; skip] <;> simp [*]
  verif_informative i := by
    rcases decoupled_split h i with ⟨hmU_i, hmU_rest, hind_split⟩
    have hp_pos : P {ω | T i ω = true} ≠ 0 := fun h0 ↦ by
      have hr : P.real {ω | T i ω = true} = 0 := by simp [measureReal_def, h0]
      linarith [h.prob_type_true i, h.hp.1]
    have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hp_pos
    have hev : {ω | T i ω = true} =
        (fun ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) ⁻¹' (Set.univ ×ˢ ({true} ×ˢ Set.univ)) ∩
          (fun ω (j : {j : Fin K // j ≠ i}) ↦ (Θ j.1 ω, T j.1 ω, Z j.1 ω, V j.1 ω)) ⁻¹'
            Set.univ := by ext ω; simp
    have hind_cond := hev ▸ indepFun_cond_inter_preimage hmU_i hmU_rest hind_split
      (MeasurableSet.univ.prod ((measurableSet_singleton true).prod MeasurableSet.univ))
      MeasurableSet.univ
    have hm_rest : Measurable (fun ω (j : {j : Fin K // j ≠ i}) ↦ Θ j.1 ω) :=
      measurable_pi_iff.2 fun (j : {j : Fin K // j ≠ i}) ↦ h.measurable_claim j.1
    rw [verifInfo_def, ← (h.record_verif_channel i).2, verifInfo_def, mutualInfoBits_def,
      mutualInfoBits_def]
    congr 2; refine le_antisymm ?_ ?_
    · have heq_fn : (fun ω k ↦ Θ k ω) =
          (fun p : 𝓣₀ × ({j : Fin K // j ≠ i} → 𝓣₀) ↦
            fun k : Fin K ↦ if hk : k = i then p.1 else p.2 ⟨k, hk⟩) ∘
            (fun ω ↦ (Θ i ω, fun (j : {j : Fin K // j ≠ i}) ↦ Θ j.1 ω)) := by
        ext ω k; dsimp only [Function.comp_apply]
        by_cases hk : k = i <;> [subst hk; skip] <;> simp [*]
      rw [heq_fn]
      calc mutualInfoRV _ (V i) (ProbabilityTheory.cond P {ω | T i ω = true})
          ≤ mutualInfoRV (fun ω ↦ (Θ i ω, fun (j : {j : Fin K // j ≠ i}) ↦ Θ j.1 ω)) (V i) _ :=
            mutualInfoRV_comp_le ((h.measurable_claim i).prodMk hm_rest).aemeasurable
              (h.measurable_verif i).aemeasurable (measurable_comb_coord i) measurable_id
        _ = mutualInfoRV (V i) (fun ω ↦ (Θ i ω, fun (j : {j : Fin K // j ≠ i}) ↦ Θ j.1 ω)) _ :=
            mutualInfoRV_comm ((h.measurable_claim i).prodMk hm_rest).aemeasurable
              (h.measurable_verif i).aemeasurable
        _ = mutualInfoRV (V i) (Θ i) _ :=
            mutualInfoRV_prod_right_of_indepFun (h.measurable_verif i) (h.measurable_claim i)
              hm_rest (hind_cond.comp (measurable_snd.snd.snd.prodMk measurable_fst)
                (measurable_pi_iff.2 fun j ↦ measurable_fst.comp (measurable_pi_apply j)))
        _ = mutualInfoRV (Θ i) (V i) _ :=
            mutualInfoRV_comm (h.measurable_verif i).aemeasurable
              (h.measurable_claim i).aemeasurable
    · exact mutualInfoRV_comp_le (measurable_pi_iff.2 h.measurable_claim).aemeasurable
        (h.measurable_verif i).aemeasurable (measurable_pi_apply i) measurable_id

end ChannelBridges

/-! ### 3. Selection enrichment bound (`lem:enrichment`, `eq:enrichment`) -/

section EnrichmentBound

variable {Ω 𝓣 𝓩 𝓦 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
  [MeasurableSpace 𝓩] [MeasurableSpace 𝓦]

/-- **Lemma 4 (`lem:enrichment`, `eq:enrichment`)**: Selection enrichment bound for a randomized
selection rule $S = g(Z, W_{\mathrm{priv}}) \in \{\mathrm{false}, \mathrm{true}\}$ whose private
randomness $W_{\mathrm{priv}}$ is independent of $(T, Z)$. With
$\alpha := \mathbb{P}(S = \mathrm{true})$ and $J := \mathrm{I}(T; Z)$,
$\mathbb{P}(T = \mathrm{true} \mid S = \mathrm{true}) \le p + \sqrt{\frac{\ln 2}{2\alpha} J}$. -/
theorem enrichment_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Ω → Bool} {Z : Ω → 𝓩} {Wpriv : Ω → 𝓦} {S : Ω → Bool} {p : ℝ}
    (hscr : IsScreeningRecord P Θ T Z p) (hW : Measurable Wpriv)
    (hind : IndepFun Wpriv (fun ω ↦ (T ω, Z ω)) P)
    (hS : ∃ g : 𝓩 × 𝓦 → Bool, Measurable g ∧ ∀ ω, S ω = g (Z ω, Wpriv ω)) :
    (ProbabilityTheory.cond P {ω | S ω = true}).real {ω | T ω = true} ≤
      p + √((Real.log 2 / (2 * P.real {ω | S ω = true})) * screeningQuality T Z P) := by
  rcases isScreeningRecord_iff.1 hscr with ⟨hp, _, hT, hZ, hp_eq, _⟩
  rcases hS with ⟨g, hg, hSg⟩
  have hSm : Measurable S := by
    rw [show S = fun ω ↦ g (Z ω, Wpriv ω) from funext hSg]
    exact hg.comp (hZ.prodMk hW)
  by_cases hS0 : P {ω | S ω = true} = 0
  · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr hS0)]
    simp only [measureReal_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
    exact add_nonneg hp.1.le (Real.sqrt_nonneg _)
  · have _ : IsProbabilityMeasure (ProbabilityTheory.cond P {ω | S ω = true}) :=
      ProbabilityTheory.cond_isProbabilityMeasure hS0
    have hα_pos : 0 < P.real {ω | S ω = true} :=
      ENNReal.toReal_pos hS0 (measure_ne_top P _)
    have hdp : mutualInfoRV T S P ≤ mutualInfoRV T Z P := by
      have h1 : mutualInfoRV T S P ≤ mutualInfoRV T (fun ω ↦ (Z ω, Wpriv ω)) P := by
        rw [show S = g ∘ fun ω ↦ (Z ω, Wpriv ω) from funext hSg]
        change mutualInfoRV (id ∘ T) (g ∘ fun ω ↦ (Z ω, Wpriv ω)) P ≤ _
        exact mutualInfoRV_comp_le hT.aemeasurable (hZ.prodMk hW).aemeasurable
          measurable_id hg
      exact h1.trans_eq (mutualInfoRV_prod_right_of_indepFun hT hZ hW hind.symm)
    have hpost_eq : (bayesPosterior P T S true).toMeasure =
        (ProbabilityTheory.cond P {ω | S ω = true}).map T := by
      have hmS : MeasurableSet {ω | S ω = true} := hSm (measurableSet_singleton true)
      have hpmf : bayesPosterior P T S true =
          priorPMF (ProbabilityTheory.cond P {ω | S ω = true}) T hT := by
        ext b
        rw [priorPMF_apply]
        have hli := lintegral_bayesPosterior_eq P hT hSm (measurableSet_singleton true) b
        rw [lintegral_singleton, Measure.map_apply hSm (measurableSet_singleton true),
          show S ⁻¹' {true} = {ω | S ω = true} from rfl] at hli
        have hmul : bayesPosterior P T S true b * P {ω | S ω = true} =
            (ProbabilityTheory.cond P {ω | S ω = true}) {ω | T ω = b} *
              P {ω | S ω = true} := by
          rw [hli, ProbabilityTheory.cond_apply hmS P {ω | T ω = b},
            Set.inter_comm, mul_comm ((P {ω | S ω = true})⁻¹), mul_assoc,
            ENNReal.inv_mul_cancel hS0 (measure_ne_top P _), mul_one]
        exact (ENNReal.mul_left_inj hS0 (measure_ne_top P _)).1 hmul
      rw [hpmf, priorPMF_toMeasure]
    have hkl_le : klDiv ((ProbabilityTheory.cond P {ω | S ω = true}).map T) (P.map T) *
        P {ω | S ω = true} ≤ mutualInfoRV T Z P := by
      refine le_trans ?_ hdp
      rw [mutualInfoRV_eq_lintegral_klDiv_bayesPosterior P hT hSm, lintegral_fintype,
        Fintype.sum_bool, hpost_eq, priorPMF_toMeasure P T hT,
        Measure.map_apply hSm (measurableSet_singleton true),
        show S ⁻¹' {true} = {ω | S ω = true} from rfl]
      exact self_le_add_right _ _
    have hpin := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := (ProbabilityTheory.cond P {ω | S ω = true}).map T) (ν := P.map T)
      (measurableSet_singleton true)
    rw [map_measureReal_apply hT (measurableSet_singleton true),
      map_measureReal_apply hT (measurableSet_singleton true),
      show T ⁻¹' {true} = {ω | T ω = true} from rfl, hp_eq] at hpin
    set q₁ := (ProbabilityTheory.cond P {ω | S ω = true}).real {ω | T ω = true}
    set α := P.real {ω | S ω = true}
    have hofReal : ENNReal.ofReal (2 * α * (q₁ - p) ^ 2) ≤ mutualInfoRV T Z P := by
      have hα_enn : P {ω | S ω = true} = ENNReal.ofReal α :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      calc ENNReal.ofReal (2 * α * (q₁ - p) ^ 2)
          = ENNReal.ofReal (2 * (q₁ - p) ^ 2) * P {ω | S ω = true} := by
            rw [hα_enn, ← ENNReal.ofReal_mul (by positivity)]; ring_nf
        _ ≤ klDiv ((ProbabilityTheory.cond P {ω | S ω = true}).map T) (P.map T) *
              P {ω | S ω = true} := by gcongr
        _ ≤ mutualInfoRV T Z P := hkl_le
    have hreal : 2 * α * (q₁ - p) ^ 2 ≤ Real.log 2 * screeningQuality T Z P := by
      have hm := ENNReal.toReal_mono (mutualInfoRV_ne_top_left P hT hZ) hofReal
      rw [ENNReal.toReal_ofReal (by positivity)] at hm
      have hsq : (mutualInfoRV T Z P).toReal = Real.log 2 * screeningQuality T Z P := by
        rw [screeningQuality_def, mutualInfoBits_def,
          mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
      linarith
    have hsq_le : (q₁ - p) ^ 2 ≤ (Real.log 2 / (2 * α)) * screeningQuality T Z P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hsub_le : q₁ - p ≤ √((Real.log 2 / (2 * α)) * screeningQuality T Z P) := by
      calc q₁ - p ≤ √((q₁ - p) ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
        _ ≤ √((Real.log 2 / (2 * α)) * screeningQuality T Z P) := Real.sqrt_le_sqrt hsq_le
    linarith

/-- Deterministic specialization of Lemma 4 (`lem:enrichment`) for $S = g \circ Z$. -/
theorem enrichment_bound_det {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Ω → Bool} {Z : Ω → 𝓩} {S : Ω → Bool} {p : ℝ}
    (hscr : IsScreeningRecord P Θ T Z p)
    (hS : ∃ g : 𝓩 → Bool, Measurable g ∧ ∀ ω, S ω = g (Z ω)) :
    (ProbabilityTheory.cond P {ω | S ω = true}).real {ω | T ω = true} ≤
      p + √((Real.log 2 / (2 * P.real {ω | S ω = true})) * screeningQuality T Z P) := by
  rcases hS with ⟨g, hg, hSg⟩
  exact enrichment_bound hscr (Wpriv := fun _ : Ω ↦ ()) measurable_const
    (indepFun_const_left _ _) ⟨fun zw ↦ g zw.1, hg.comp measurable_fst, hSg⟩

end EnrichmentBound

end Papers.arxiv_2602_09127
