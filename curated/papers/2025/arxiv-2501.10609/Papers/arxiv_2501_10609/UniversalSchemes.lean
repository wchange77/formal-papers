module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10609.ExcessLossBounds
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.Ergodic.StationaryProcess

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Universal Filtering Schemes, Denoisability, and Asymptotic Optimality

Formalizes finite-uncertainty uniform mixtures (Section IV.A.1), `ℝ≥0∞`-valued universal SPAs
and constructive existence via countable mixtures of rational Markov SPAs (Section IV.B, Eq. (12)),
denoisability (Definition IV.1), and asymptotic optimality for every offset `k : ℤ` (Theorem IV.2)
from `main.tex`.

## Main declarations

- **Finite uncertainty set mixture (Section IV.A.1)**:
  `Papers.arxiv_2501_10609.uniformMixtureSPA`,
  `Papers.arxiv_2501_10609.jointPMF_uniformMixtureSPA`,
  `Papers.arxiv_2501_10609.klDiv_uniformMixtureSPA_le_log_card`,
  `Papers.arxiv_2501_10609.finite_uncertainty_causal_excess_loss_le`.
- **Universal SPAs and countable Bayes mixture (Section IV.B, Eq. (12))**:
  `Papers.arxiv_2501_10609.IsUniversalSPA`,
  `Papers.arxiv_2501_10609.IsUniversalSPA.eventually_klDiv_ne_top`,
  `Papers.arxiv_2501_10609.IsUniversalSPA.tendsto_toReal_klDiv_div`,
  `Papers.arxiv_2501_10609.countableMixtureSPA`,
  `Papers.arxiv_2501_10609.jointPMF_countableMixtureSPA`,
  `Papers.arxiv_2501_10609.exists_isUniversalSPA`.
- **Denoisability and asymptotic optimality (Definition IV.1 and Theorem IV.2)**:
  `Papers.arxiv_2501_10609.optOffsetStepLoss`,
  `Papers.arxiv_2501_10609.denoisability`,
  `Papers.arxiv_2501_10609.antitone_optOffsetStepLoss`,
  `Papers.arxiv_2501_10609.denoisability_eq_ciInf`,
  `Papers.arxiv_2501_10609.tendsto_optOffsetLoss_denoisability`,
  `Papers.arxiv_2501_10609.tendsto_spaOffsetLoss_denoisability`.

## Source correspondence

Corresponds to `main.tex` Section IV.A.1 (lines 475–487) and
Section IV.B (Eq. (12), Definition IV.1, Theorem IV.2, lines 507–568).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open Filter InformationTheory MeasureTheory ProbabilityTheory
open TauCeti.Probability (pathLaw pathLaw_def pathLaw_coord prefixLaw_def blockLaw_def)

namespace Papers.arxiv_2501_10609

private lemma sum_pmf_toReal_one {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 :=
  (ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _).symm.trans <| by
    rw [(tsum_fintype _).symm.trans p.tsum_coe, ENNReal.toReal_one]
private lemma pmf_toMeasure_eq_map {Ω α : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsFiniteMeasure μ] {p : PMF α} {f : Ω → α}
    (hf : AEMeasurable f μ) (hp : ∀ x, (p x).toReal = probVec μ f x) : p.toMeasure = μ.map f := by
  refine Measure.ext_of_singleton fun x ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (Measure.map_apply_of_aemeasurable hf (measurableSet_singleton x) ▸ measure_ne_top _ _)).mp ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hp x, probVec_apply,
    Measure.map_apply_of_aemeasurable hf (measurableSet_singleton x)]; rfl
private lemma sum_measureReal_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ρ : Measure α) [IsProbabilityMeasure ρ] :
    ∑ x : α, ρ.real {x} = 1 := by
  have h : ∑ x : α, ρ {x} = 1 := (sum_measure_singleton (μ := ρ) (s := Finset.univ)).trans (by simp)
  simp only [Measure.real, ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, h, ENNReal.toReal_one]
private lemma klDiv_le_add_of_mul_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ρ ν₁ ν₂ : Measure α) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {c : ℝ≥0∞} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hmul : ∀ x : α, c * ν₁ {x} ≤ ν₂ {x}) :
    klDiv ρ ν₂ ≤ klDiv ρ ν₁ + ENNReal.ofReal (-Real.log c.toReal) := by
  let _ := Fintype.ofFinite α; by_cases htop : klDiv ρ ν₁ = ⊤; · simp [htop]
  obtain ⟨h1, _⟩ := klDiv_ne_top_iff.mp htop
  have h2 : ρ ≪ ν₂ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← s.toFinite.coe_toFinset, ← sum_measure_singleton]; exact Finset.sum_eq_zero fun x hx ↦
      by_contra fun hx0 ↦ (mul_eq_zero.mp (le_antisymm ((measure_mono_null
        (Set.singleton_subset_iff.mpr (s.toFinite.mem_toFinset.mp hx)) hs) ▸ hmul x)
          zero_le)).elim hc0.ne' (hx0 ∘ (h1 ·))
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hc1)
  rw [klDiv_of_ac_of_integrable h1 .of_finite, klDiv_of_ac_of_integrable h2 .of_finite,
    ← ENNReal.ofReal_add (integral_llr_add_sub_measure_univ_nonneg h1 .of_finite)
      (neg_nonneg.mpr (Real.log_nonpos hcr.le (ENNReal.toReal_mono ENNReal.one_ne_top hc1)))]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [probReal_univ, add_sub_cancel_right, integral_fintype .of_finite, smul_eq_mul]
  rw [← one_mul (-Real.log c.toReal), ← sum_measureReal_univ ρ, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_; by_cases hx0 : ρ {x} = 0; · simp [Measure.real, hx0]
  have hpos (ν : Measure α) [IsFiniteMeasure ν] (h : ρ ≪ ν) : 0 < ν.real {x} :=
    ENNReal.toReal_pos (hx0 <| h ·) (measure_ne_top _ _)
  have hrp := hpos ρ .rfl; have h1p := hpos ν₁ h1; have h2p := hpos ν₂ h2
  rw [Measure.llr_eq_log_real_div_real_singleton ρ ν₂ x (hx0 <| h2 ·) (measure_ne_top _ _),
    Measure.llr_eq_log_real_div_real_singleton ρ ν₁ x (hx0 <| h1 ·) (measure_ne_top _ _)]
  have hle : ρ.real {x} / ν₂.real {x} ≤ ρ.real {x} / (c.toReal * ν₁.real {x}) :=
    (div_le_div_iff_of_pos_left hrp h2p (mul_pos hcr h1p)).mpr (by
      simpa [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono (measure_ne_top _ _)
        (hmul x))
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hrp h2p) hle) hrp.le).trans_eq ?_
  rw [Real.log_div hrp.ne' (mul_pos hcr h1p).ne', Real.log_mul hcr.ne' h1p.ne',
    Real.log_div hrp.ne' h1p.ne']; ring
private lemma klDiv_pmf_of_pos {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) (hq : ∀ a : α, 0 < q a) :
    klDiv p.toMeasure q.toMeasure ≠ ⊤ ∧ (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  have hpos (a : α) : q.toMeasure {a} ≠ 0 :=
    (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)).symm ▸ (hq a).ne'
  have hEq := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := p.toMeasure) (ν := q.toMeasure) hpos
  rw [probReal_univ, probReal_univ, add_sub_cancel_right] at hEq
  refine ⟨hEq ▸ ENNReal.ofReal_ne_top, ?_⟩; rw [hEq, ENNReal.toReal_ofReal (by
    simpa only [← discreteKLDiv_eq_sum] using discreteKLDiv_nonneg (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_nonneg) (sum_measureReal_univ _) (sum_measureReal_univ _)
      fun a ha ↦ absurd ha (ENNReal.toReal_pos (hpos a) (measure_ne_top _ _)).ne')]
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
private lemma weightedMixSPA_sum_le_one {ι AZ : Type*} (w : ι → ℝ≥0∞)
    (hw1 : ∑' i, w i = 1) (P : ι → SequentialProbAssignment AZ) (t : ℕ) (h : Fin t → AZ) :
    ∑' i : ι, w i * jointPMF (P i) t h ≤ 1 :=
  (tsum_le_tsum fun i ↦ mul_le_mul_right (PMF.coe_le_one _ _) _).trans_eq (by simp [hw1])
private def weightedMixSPA {ι AZ : Type*} [Fintype AZ] [Nonempty AZ] (w : ι → ℝ≥0∞)
    (hw1 : ∑' i, w i = 1) (P : ι → SequentialProbAssignment AZ) :
    SequentialProbAssignment AZ := fun t h ↦ by
  classical exact if hS : ∑' i : ι, w i * jointPMF (P i) t h = 0 then PMF.uniformFintype AZ else
    PMF.ofFintype (fun a ↦ (∑' i : ι, w i * jointPMF (P i) (t + 1) (Fin.snoc h a)) /
      (∑' i : ι, w i * jointPMF (P i) t h)) (by
      have hnum : (∑ a : AZ, ∑' i : ι, w i * jointPMF (P i) (t + 1) (Fin.snoc h a)) =
          ∑' i : ι, w i * jointPMF (P i) t h := ((tsum_fintype _).symm.trans tsum_comm).trans <|
        tsum_congr fun i ↦ by simp_rw [tsum_fintype, jointPMF_snoc, ← mul_assoc,
          ← Finset.mul_sum, (tsum_fintype _).symm.trans (P i t h).tsum_coe, mul_one]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hnum]; exact ENNReal.mul_inv_cancel hS
        (ne_top_of_le_ne_top ENNReal.one_ne_top (weightedMixSPA_sum_le_one w hw1 P t h)))
private lemma jointPMF_weightedMixSPA {ι AZ : Type*} [Fintype AZ] [Nonempty AZ] (w : ι → ℝ≥0∞)
    (hw1 : ∑' i, w i = 1) (P : ι → SequentialProbAssignment AZ) : ∀ (n : ℕ) (z : Fin n → AZ),
      jointPMF (weightedMixSPA w hw1 P) n z = ∑' i : ι, w i * jointPMF (P i) n z
  | 0, z => by simp_rw [jointPMF_zero_apply, mul_one, hw1]
  | n + 1, z => by
    rw [jointPMF_succ_apply, jointPMF_weightedMixSPA w hw1 P n (Fin.init z)]
    set S := ∑' i : ι, w i * jointPMF (P i) n (Fin.init z); rcases eq_or_ne S 0 with hS0 | hS
    · simp [S, hS0, fun i ↦ show w i * jointPMF (P i) (n + 1) z = 0 by
        rw [jointPMF_succ_apply, ← mul_assoc, tsum_eq_zero_iff.mp hS0 i, zero_mul]]
    · rw [show weightedMixSPA w hw1 P n (Fin.init z) (z (Fin.last n)) = (∑' i : ι, w i *
          jointPMF (P i) (n + 1) (Fin.snoc (Fin.init z) (z (Fin.last n)))) / S by
          classical unfold weightedMixSPA; rw [dite_eq_right hS, PMF.ofFintype_apply],
        Fin.snoc_init_self, ENNReal.mul_div_cancel hS
          (ne_top_of_le_ne_top ENNReal.one_ne_top (weightedMixSPA_sum_le_one w hw1 P n _))]

/-! ### 2. Finite uncertainty set mixture (Section IV.A.1) -/
/-- Uniform mixture SPA over a finite family `P : ι → SequentialProbAssignment AZ`. -/
def uniformMixtureSPA {ι AZ : Type*} [Fintype ι] [Nonempty ι] [Fintype AZ] [Nonempty AZ]
    (P : ι → SequentialProbAssignment AZ) : SequentialProbAssignment AZ :=
  weightedMixSPA (fun _ : ι ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) (by
    simpa [tsum_fintype] using ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)) P
lemma uniformMixtureSPA_def {ι AZ : Type*} [Fintype ι] [Nonempty ι] [Fintype AZ] [Nonempty AZ]
    (P : ι → SequentialProbAssignment AZ) (t : ℕ) (h : Fin t → AZ)
    (hS : ∑ i : ι, jointPMF (P i) t h ≠ 0) (a : AZ) : uniformMixtureSPA P t h a =
      (∑ i : ι, jointPMF (P i) (t + 1) (Fin.snoc h a)) / (∑ i : ι, jointPMF (P i) t h) := by
  have hc0 : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hS' : ∑' i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * jointPMF (P i) t h ≠ 0 := by
    rw [tsum_fintype, ← Finset.mul_sum]; exact mul_ne_zero hc0 hS
  classical unfold uniformMixtureSPA weightedMixSPA; rw [dite_eq_right hS', PMF.ofFintype_apply]
  simp_rw [tsum_fintype, ← Finset.mul_sum]; exact ENNReal.mul_div_mul_left _ _ hc0
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
/-- Joint PMF of `uniformMixtureSPA P` equals `(card ι)⁻¹ * ∑ i, jointPMF (P i)`. -/
theorem jointPMF_uniformMixtureSPA {ι AZ : Type*} [Fintype ι] [Nonempty ι] [Fintype AZ]
    [Nonempty AZ] (P : ι → SequentialProbAssignment AZ) (n : ℕ) (z : Fin n → AZ) :
    jointPMF (uniformMixtureSPA P) n z =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, jointPMF (P i) n z := by
  unfold uniformMixtureSPA; rw [jointPMF_weightedMixSPA, tsum_fintype, ← Finset.mul_sum]
/-- Relative entropy of any source `i : ι` matching `jointPMF (P i) n` against
`uniformMixtureSPA P` is at most `log (Fintype.card ι)` (and finite). -/
theorem klDiv_uniformMixtureSPA_le_log_card {ι Ω AZ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] [Fintype AZ] [Nonempty AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] (P : ι → SequentialProbAssignment AZ) (i : ι) (n : ℕ)
    (μ : Measure Ω) (Z : Fin n → Ω → AZ)
    (hLaw : μ.map (fun ω t ↦ Z t ω) = (jointPMF (P i) n).toMeasure) :
    klDiv (μ.map fun ω t ↦ Z t ω) (jointPMF (uniformMixtureSPA P) n).toMeasure ≤
      ENNReal.ofReal (Real.log (Fintype.card ι)) := by
  rw [hLaw]; simpa [ENNReal.toReal_inv, ENNReal.toReal_natCast] using klDiv_le_add_of_mul_le
    (jointPMF (P i) n).toMeasure (jointPMF (P i) n).toMeasure
    (jointPMF (uniformMixtureSPA P) n).toMeasure (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr Fintype.card_pos)) fun z ↦ by
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
        jointPMF_uniformMixtureSPA]
      exact mul_le_mul_right (Finset.single_le_sum (f := fun j ↦ jointPMF (P j) n z)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)) _
/-- Finite-uncertainty causal excess loss bound via the uniform mixture SPA `uniformMixtureSPA P`
over a finite family `P : ι → SequentialProbAssignment AZ`. -/
theorem finite_uncertainty_causal_excess_loss_le {ι : Type*} {Ω : ι → Type*} {AX AZ AHat : Type*}
    [Fintype ι] [Nonempty ι] [∀ i, MeasurableSpace (Ω i)] [Fintype AX] [MeasurableSpace AX]
    [MeasurableSingletonClass AX] [Fintype AZ] [Nonempty AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] [Fintype AHat] [Nonempty AHat] {μ : ∀ i, Measure (Ω i)}
    {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {n : ℕ} (hn : 0 < n) {X : ∀ i, Fin n → Ω i → AX} {Z : ∀ i, Fin n → Ω i → AZ} (i : ι)
    [IsProbabilityMeasure (μ i)] [hDMC : IsDMCSeq (μ i) M (X i) (Z i)]
    (P : ι → SequentialProbAssignment AZ) (hPi : P i = trueSeqSPA (μ i) (Z i)) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, (∫ ω, Λ (X i t ω) (spaCausalFilter Λ M (uniformMixtureSPA P) t.1
          (fun j : Fin (t.1 + 1) ↦ Z i ⟨j.1, by omega⟩ ω)) ∂(μ i) -
        ∫ ω, Λ (X i t ω) (optCausalFilter (μ i) Λ (X i) (Z i) t
          (fun j : Fin (t.1 + 1) ↦ Z i ⟨j.1, by omega⟩ ω)) ∂(μ i)) ≤
      Real.sqrt 2 * channelConstC1 M * lossMax Λ *
        Real.sqrt (Real.log (Fintype.card ι) / (n : ℝ)) := by
  have hkl := klDiv_uniformMixtureSPA_le_log_card P i n (μ i) (Z i) (hPi ▸ (pmf_toMeasure_eq_map
    (.of_eval hDMC.aemeasurable_Z) (jointPMF_trueSeqSPA_toReal hDMC.aemeasurable_Z le_rfl)).symm)
  refine (causal_excess_loss_le (μ := μ i) (M := M) (X := X i) (Z := Z i) hΛ
    (uniformMixtureSPA P) hn (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg 2) (channelConstC1_nonneg M)) (lossMax_nonneg hΛ)))
  rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal
    (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hkl) (Nat.cast_nonneg n)

/-! ### 3. Universal SPAs and constructive existence (Section IV.B, Eq. (12)) -/
/-- An SPA `Q` is **universal** for stationary coordinate probability laws `ρ` on `ℕ → AZ`
if `D(ρ_n ‖ Q_n) / n → 0` in `ℝ≥0∞`. -/
def IsUniversalSPA {AZ : Type*} [MeasurableSpace AZ] (Q : SequentialProbAssignment AZ) : Prop :=
  ∀ (ρ : Measure (ℕ → AZ)), IsProbabilityMeasure ρ →
    IsStationaryProcess (fun t (x : ℕ → AZ) ↦ x t) ρ → Tendsto (fun n : ℕ ↦
      klDiv (ρ.map fun x (i : Fin n) ↦ x i.1) (jointPMF Q n).toMeasure / (n : ℝ≥0∞))
      atTop (nhds 0)
lemma IsUniversalSPA_def {AZ : Type*} [MeasurableSpace AZ] (Q : SequentialProbAssignment AZ) :
    IsUniversalSPA Q ↔ ∀ (ρ : Measure (ℕ → AZ)), IsProbabilityMeasure ρ →
      IsStationaryProcess (fun t (x : ℕ → AZ) ↦ x t) ρ → Tendsto (fun n : ℕ ↦
        klDiv (ρ.map fun x (i : Fin n) ↦ x i.1) (jointPMF Q n).toMeasure / (n : ℝ≥0∞))
        atTop (nhds 0) := by unfold IsUniversalSPA; rfl
private lemma map_prefix_pathLaw {Ω AZ : Type*} [MeasurableSpace Ω] [MeasurableSpace AZ]
    {μ : Measure Ω} {Z : ℕ → Ω → AZ} (hZ : ∀ t, AEMeasurable (Z t) μ) (n : ℕ) :
    (pathLaw μ Z).map (fun x (i : Fin n) ↦ x i.1) = μ.map (fun ω (i : Fin n) ↦ Z i.1 ω) :=
  pathLaw_def μ Z ▸ AEMeasurable.map_map_of_aemeasurable
    (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.1).aemeasurable (.of_eval hZ)
private lemma pathLaw_stationary {Ω AZ : Type*} [MeasurableSpace Ω] [MeasurableSpace AZ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → AZ} (hZ : IsStationaryProcess Z μ) :
    IsProbabilityMeasure (pathLaw μ Z) ∧
      IsStationaryProcess (fun t (x : ℕ → AZ) ↦ x t) (pathLaw μ Z) :=
  ⟨pathLaw_def μ Z ▸ (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable_path).mpr inferInstance,
    ⟨fun t ↦ (measurable_pi_apply t).aemeasurable,
      (pathLaw_coord (pathLaw μ Z)).symm ▸ hZ.measurePreserving_shift⟩⟩
/-- For any stationary process `Z` and universal SPA `Q`, `D(P_{Z^n} ‖ Q_{Z^n})` is eventually
finite (`≠ ⊤`). -/
theorem IsUniversalSPA.eventually_klDiv_ne_top {Ω AZ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace AZ] {Q : SequentialProbAssignment AZ} (hQ : IsUniversalSPA Q) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → AZ} (hZ : IsStationaryProcess Z μ) : ∀ᶠ n in atTop,
      klDiv (μ.map fun ω (i : Fin n) ↦ Z i.1 ω) (jointPMF Q n).toMeasure ≠ ⊤ := by
  obtain ⟨hp, hs⟩ := pathLaw_stationary hZ
  filter_upwards [(hQ _ hp hs).eventually (eventually_lt_nhds zero_lt_one),
    eventually_ge_atTop 1] with n hlt _ htop
  rw [map_prefix_pathLaw hZ.aemeasurable, htop,
    ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)] at hlt; exact not_lt_of_ge le_top hlt
/-- Real-valued normalized KL divergence convergence `(klDiv ...).toReal / n → 0` for any
stationary process `Z` under a universal SPA `Q`. -/
theorem IsUniversalSPA.tendsto_toReal_klDiv_div {Ω AZ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace AZ] {Q : SequentialProbAssignment AZ} (hQ : IsUniversalSPA Q) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → AZ} (hZ : IsStationaryProcess Z μ) : Tendsto (fun n : ℕ ↦
      (klDiv (μ.map fun ω (i : Fin n) ↦ Z i.1 ω) (jointPMF Q n).toMeasure).toReal / (n : ℝ))
      atTop (nhds 0) := by
  obtain ⟨hp, hs⟩ := pathLaw_stationary hZ
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hQ _ hp hs)
  rw [ENNReal.toReal_zero] at ht; refine ht.congr fun n ↦ ?_
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    map_prefix_pathLaw hZ.aemeasurable]
/-- Countable Bayes mixture SPA with weights `w : ℕ → ℝ≥0∞` summing to `1`. -/
def countableMixtureSPA {AZ : Type*} [Fintype AZ] [Nonempty AZ] (w : ℕ → ℝ≥0∞)
    (hw1 : ∑' m : ℕ, w m = 1) (M : ℕ → SequentialProbAssignment AZ) :
    SequentialProbAssignment AZ := weightedMixSPA w hw1 M
lemma countableMixtureSPA_def {AZ : Type*} [Fintype AZ] [Nonempty AZ] (w : ℕ → ℝ≥0∞)
    (hw1 : ∑' m : ℕ, w m = 1) (M : ℕ → SequentialProbAssignment AZ) (t : ℕ) (h : Fin t → AZ)
    (hS : ∑' m : ℕ, w m * jointPMF (M m) t h ≠ 0) (a : AZ) : countableMixtureSPA w hw1 M t h a =
      (∑' m : ℕ, w m * jointPMF (M m) (t + 1) (Fin.snoc h a)) /
        (∑' m : ℕ, w m * jointPMF (M m) t h) := by
  classical unfold countableMixtureSPA weightedMixSPA; rw [dite_eq_right hS, PMF.ofFintype_apply]
/-- Joint PMF of `countableMixtureSPA w hw1 M` equals `∑' m, w m * jointPMF (M m)`. -/
theorem jointPMF_countableMixtureSPA {AZ : Type*} [Fintype AZ] [Nonempty AZ] (w : ℕ → ℝ≥0∞)
    (hw1 : ∑' m : ℕ, w m = 1) (M : ℕ → SequentialProbAssignment AZ) (n : ℕ) (z : Fin n → AZ) :
    jointPMF (countableMixtureSPA w hw1 M) n z = ∑' m : ℕ, w m * jointPMF (M m) n z := by
  unfold countableMixtureSPA; exact jointPMF_weightedMixSPA w hw1 M n z
private structure RatMarkovParam (AZ : Type*) [Fintype AZ] where
  order : ℕ
  trans : (Fin order → AZ) → AZ → ℚ
  pos : ∀ c a, 0 < trans c a
  sum_one : ∀ c, ∑ a : AZ, trans c a = 1
private instance (AZ : Type*) [Fintype AZ] : Countable (RatMarkovParam AZ) :=
  Function.Injective.countable (f := fun p : RatMarkovParam AZ ↦
    (⟨p.order, p.trans⟩ : Σ k : ℕ, (Fin k → AZ) → AZ → ℚ)) fun p₁ p₂ h ↦ by
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
      obtain ⟨rfl, htr⟩ := h; congr 1; exact eq_of_heq htr
private instance (AZ : Type*) [Fintype AZ] [Nonempty AZ] : Nonempty (RatMarkovParam AZ) :=
  ⟨⟨0, fun _ _ ↦ (Fintype.card AZ : ℚ)⁻¹, fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos),
    fun _ ↦ by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]⟩⟩
private def markovSPA {AZ : Type*} [Fintype AZ] [Nonempty AZ] (p : RatMarkovParam AZ) :
    SequentialProbAssignment AZ := fun t h ↦
  if ht : p.order ≤ t then PMF.ofFintype (fun a ↦ ENNReal.ofReal
      (p.trans (fun j : Fin p.order ↦ h ⟨t - p.order + j.1, by omega⟩) a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Rat.cast_nonneg.mpr (p.pos _ _).le),
      ← Rat.cast_sum, p.sum_one, Rat.cast_one, ENNReal.ofReal_one])
  else PMF.uniformFintype AZ
private lemma markovSPA_pos {AZ : Type*} [Fintype AZ] [Nonempty AZ] (p : RatMarkovParam AZ)
    (t : ℕ) (h : Fin t → AZ) (a : AZ) : 0 < markovSPA p t h a := by
  unfold markovSPA; split_ifs
  · exact ENNReal.ofReal_pos.mpr (Rat.cast_pos.mpr (p.pos _ a))
  · exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
private lemma spaStepKL_markov_uniform_le {AZ : Type*} [Fintype AZ] [Nonempty AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ] (P : SequentialProbAssignment AZ)
    (p : RatMarkovParam AZ) {t : ℕ} (ht : t < p.order) :
    spaStepKL P (markovSPA p) t ≤ ENNReal.ofReal (Real.log (Fintype.card AZ)) := by
  rw [spaStepKL_def]; refine (Finset.sum_le_sum fun h _ ↦ mul_le_mul_right ?_ _).trans_eq
    (by rw [← Finset.sum_mul, (tsum_fintype _).symm.trans (jointPMF P t).tsum_coe, one_mul])
  rw [show markovSPA p t h = PMF.uniformFintype AZ by
    unfold markovSPA; exact dite_eq_right_of_eq_false (eq_false (not_le.mpr ht))]
  refine (le_add_self.trans_eq
    (pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv _ _).symm).trans_eq ?_
  rw [pmfCrossEntropy_fintype (PMF.support_uniformFintype AZ ▸ Set.subset_univ _)]
  congr 1; simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Real.log_inv, mul_neg, neg_mul, neg_neg, ← Finset.sum_mul, sum_pmf_toReal_one, one_mul]
private lemma spaStepKL_markov_step {AZ : Type*} [Fintype AZ] [Nonempty AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] (ρ : Measure (ℕ → AZ)) [IsProbabilityMeasure ρ]
    (p : RatMarkovParam AZ) {s : ℕ} (hs : p.order ≤ s) :
    spaStepKL (trueProcessSPA ρ (fun u x ↦ x u)) (markovSPA p) s ≠ ⊤ ∧
      (spaStepKL (trueProcessSPA ρ (fun u x ↦ x u)) (markovSPA p) s).toReal =
        -condEntropyRVReal (fun x ↦ x s) (fun x (i : Fin s) ↦ x i.1) ρ - ∫ x, Real.log
          (p.trans (fun j : Fin p.order ↦ x (s - p.order + j.1)) (x s) : ℝ) ∂ρ := by
  let P := trueProcessSPA ρ (fun u x ↦ x u); let Q := markovSPA p
  have hZ (u : ℕ) : AEMeasurable (fun x : ℕ → AZ ↦ x u) ρ := (measurable_pi_apply u).aemeasurable
  have hZs : AEMeasurable (fun (x : ℕ → AZ) (i : Fin s) ↦ x i.1) ρ := .of_eval fun i ↦ hZ i.1
  have hφ := (hZ s).prodMk hZs; let σ := ρ.map fun x ↦ (x s, fun i : Fin s ↦ x i.1)
  have hQ_eq (h : Fin s → AZ) (a : AZ) : (Q s h a).toReal =
      (p.trans (fun j : Fin p.order ↦ h ⟨s - p.order + j.1, by omega⟩) a : ℝ) := by
    simp [Q, markovSPA, hs, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (p.pos _ a).le)]
  have hkl (h : Fin s → AZ) := klDiv_pmf_of_pos (P s h) (Q s h) (markovSPA_pos p s h)
  have hnt (h : Fin s → AZ) := ENNReal.mul_ne_top (PMF.apply_ne_top (jointPMF P s) h) (hkl h).1
  refine ⟨spaStepKL_def P Q s ▸ ne_top_of_lt (ENNReal.sum_lt_top.mpr fun h _ ↦ (hnt h).lt_top), ?_⟩
  have hJoint (h : Fin s → AZ) (a : AZ) :
      (jointPMF P s h).toReal * (P s h a).toReal = σ.real {(a, h)} := by
    rw [show σ.real {(a, h)} = ρ.real {x | x s = a ∧ (fun i : Fin s ↦ x i.1) = h} by
        simp only [σ, Measure.real, Measure.map_apply_of_aemeasurable hφ
          (measurableSet_singleton _)]; congr 2; ext x; simp [Prod.ext_iff],
      jointPMF_trueProcessSPA_toReal hZ s h, probVec_apply]
    rcases eq_or_ne (ρ.real {x | (fun i : Fin s ↦ x i.1) = h}) 0 with h0 | hne
    · rw [h0, zero_mul]; exact (le_antisymm ((measureReal_mono (Set.ofPred_subset_ofPred.mpr
        fun _ hx ↦ hx.2)).trans_eq h0) measureReal_nonneg).symm
    · rw [trueProcessSPA_toReal_of_ne_zero hZ s (by simpa [funext_iff] using hne) a,
        condProbVec_apply, mul_div_cancel₀ _ hne]
  have hsplit (h : Fin s → AZ) (a : AZ) : (jointPMF P s h).toReal * ((P s h a).toReal *
      Real.log ((P s h a).toReal / (Q s h a).toReal)) = -(σ.real {(a, h)} * Real.log
        (σ.snd.real {h} / σ.real {(a, h)})) - σ.real {(a, h)} * Real.log (Q s h a).toReal := by
    rw [← mul_assoc, hJoint h a, show σ.snd.real {h} = (jointPMF P s h).toReal by
      rw [Measure.snd_map_prodMk₀ (hZ s) hZs, jointPMF_trueProcessSPA_toReal hZ s h, probVec_apply,
        Measure.real, Measure.map_apply_of_aemeasurable hZs (measurableSet_singleton h)]; rfl]
    by_cases hs0 : σ.real {(a, h)} = 0
    · rcases mul_eq_zero.mp ((hJoint h a).trans hs0) with h0 | h0 <;> simp [hs0, h0]
    have hp0 : (jointPMF P s h).toReal ≠ 0 := fun h0 ↦ hs0 (by rw [← hJoint h a, h0, zero_mul])
    rw [show (P s h a).toReal = σ.real {(a, h)} / (jointPMF P s h).toReal by
        rw [← hJoint h a, mul_div_cancel_left₀ _ hp0], Real.log_div (div_ne_zero hs0 hp0)
      ((hQ_eq h a).symm ▸ (Rat.cast_pos.mpr (p.pos _ a)).ne'),
      Real.log_div hs0 hp0, Real.log_div hp0 hs0]; ring
  rw [spaStepKL_def, ENNReal.toReal_sum fun h _ ↦ hnt h]
  simp_rw [ENNReal.toReal_mul, fun h ↦ (hkl h).2, Finset.mul_sum, hsplit, Finset.sum_sub_distrib]
  refine congr_arg₂ (· - ·) (by
    dsimp only [σ]; rw [condEntropyRVReal_def, condEntropyReal_def]; simp) ?_
  let f : AZ × (Fin s → AZ) → ℝ := fun q ↦
    Real.log (p.trans (fun j : Fin p.order ↦ q.2 ⟨s - p.order + j.1, by omega⟩) q.1 : ℝ)
  rw [show (fun x : ℕ → AZ ↦ Real.log (p.trans (fun j ↦ x (s - p.order + j.1)) (x s) : ℝ)) =
      fun x ↦ f (x s, fun i : Fin s ↦ x i.1) from rfl, integral_comp_eq_sum hφ f,
    Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [hQ_eq, probVec_apply, Measure.real,
      Measure.map_apply_of_aemeasurable hφ (measurableSet_singleton _)]; rfl
private lemma spaStepKL_markov_eq {AZ : Type*} [Fintype AZ] [Nonempty AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] (ρ : Measure (ℕ → AZ)) [IsProbabilityMeasure ρ]
    (hStat : IsStationaryProcess (fun t (x : ℕ → AZ) ↦ x t) ρ) (p : RatMarkovParam AZ)
    {t : ℕ} (ht : p.order ≤ t) : spaStepKL (trueProcessSPA ρ (fun u x ↦ x u)) (markovSPA p) t ≠ ⊤
      ∧ (spaStepKL (trueProcessSPA ρ (fun u x ↦ x u)) (markovSPA p) t).toReal =
        (condEntropyRVReal (fun x ↦ x p.order) (fun x (j : Fin p.order) ↦ x j.1) ρ -
          condEntropyRVReal (fun x ↦ x t) (fun x (i : Fin t) ↦ x i.1) ρ) +
        (spaStepKL (trueProcessSPA ρ (fun u x ↦ x u)) (markovSPA p) p.order).toReal := by
  have hZ (u : ℕ) : AEMeasurable (fun x : ℕ → AZ ↦ x u) ρ := (measurable_pi_apply u).aemeasurable
  have hblk := hStat.blockLaw_add_eq_prefixLaw (p.order + 1) (t - p.order)
  rw [prefixLaw_def, blockLaw_def, blockLaw_def] at hblk
  let F : (Fin (p.order + 1) → AZ) → ℝ := fun u ↦
    Real.log (p.trans (fun j : Fin p.order ↦ u j.castSucc) (u (Fin.last p.order)) : ℝ)
  have hInt : ∫ x, Real.log (p.trans (fun j ↦ x (t - p.order + j.1)) (x t) : ℝ) ∂ρ =
      ∫ x, Real.log (p.trans (fun j ↦ x (p.order - p.order + j.1)) (x p.order) : ℝ) ∂ρ := by
    rw [show (fun x : ℕ → AZ ↦ Real.log (p.trans (fun j ↦ x (t - p.order + j.1)) (x t) : ℝ)) =
        fun x ↦ F (fun i ↦ x ((t - p.order) + i.1)) by ext x; simp [F, Nat.sub_add_cancel ht],
      show (fun x : ℕ → AZ ↦ Real.log (p.trans (fun j ↦ x (p.order - p.order + j.1))
          (x p.order) : ℝ)) = fun x ↦ F (fun i ↦ x i.1) by ext x; simp [F],
      ← integral_map (.of_eval fun i ↦ hZ ((t - p.order) + i.1))
        (measurable_of_finite F).aestronglyMeasurable,
      ← integral_map (.of_eval fun i ↦ hZ i.1) (measurable_of_finite F).aestronglyMeasurable, hblk]
  exact ⟨(spaStepKL_markov_step ρ p ht).1, by
    rw [(spaStepKL_markov_step ρ p ht).2, (spaStepKL_markov_step ρ p le_rfl).2, hInt]; ring⟩
private lemma exists_ratMarkovParam_stepKL_lt {AZ : Type*} [Fintype AZ] [Nonempty AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ] (ρ : Measure (ℕ → AZ)) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ p : RatMarkovParam AZ,
      p.order = k ∧ (spaStepKL (trueProcessSPA ρ (fun s x ↦ x s)) (markovSPA p) k).toReal < ε := by
  classical let P := trueProcessSPA ρ (fun s x ↦ x s); let N : ℝ := Fintype.card AZ
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := ε / (4 * N); have hδ : 0 < δ := by positivity
  choose r hr_gt hr_lt using fun c a ↦ exists_rat_btwn
    (show (P k c a).toReal + δ < (P k c a).toReal + 2 * δ by linarith)
  have hr_pos (c a) : 0 < r c a :=
    Rat.cast_pos.mp ((add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ).trans (hr_gt c a))
  let S : (Fin k → AZ) → ℚ := fun c ↦ ∑ a : AZ, r c a
  have hS_pos (c) : 0 < S c := Finset.sum_pos (fun a _ ↦ hr_pos c a) Finset.univ_nonempty
  let p : RatMarkovParam AZ := ⟨k, fun c a ↦ r c a / S c, fun c a ↦ div_pos (hr_pos c a)
    (hS_pos c), fun c ↦ by simp_rw [← Finset.sum_div]; exact div_self (hS_pos c).ne'⟩
  have hkl (c : Fin k → AZ) := klDiv_pmf_of_pos (P k c) (markovSPA p k c) (markovSPA_pos p k c)
  have hkl_le (c : Fin k → AZ) :
      (klDiv (P k c).toMeasure (markovSPA p k c).toMeasure).toReal ≤ 2 * N * δ := by
    have hS_le : (S c : ℝ) ≤ 1 + 2 * N * δ := (show (S c : ℝ) ≤ ∑ a : AZ, ((P k c a).toReal + 2 * δ)
      by push_cast [S]; exact Finset.sum_le_sum fun a _ ↦ (hr_lt c a).le).trans_eq (by
        rw [Finset.sum_add_distrib, sum_pmf_toReal_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]; simp only [N]; ring)
    rw [(hkl c).2]; refine (Finset.sum_le_sum (g := fun a ↦ (P k c a).toReal * (2 * N * δ))
      fun a _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, sum_pmf_toReal_one, one_mul])
    rw [show (markovSPA p k c a).toReal = (p.trans c a : ℝ) by
      rw [markovSPA, dite_eq_left le_rfl, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (p.pos _ a).le),
        show (fun j : Fin k ↦ c ⟨k - k + j.1, by omega⟩) = c from funext fun j ↦ by simp]]
    by_cases ha0 : (P k c a).toReal = 0; · simp [ha0]
    have ha_pos : 0 < (P k c a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)
    have hdiv : (P k c a).toReal / (p.trans c a : ℝ) ≤ 1 + 2 * N * δ := by
      rw [show (p.trans c a : ℝ) = (r c a : ℝ) / (S c : ℝ) by push_cast [p]; rfl,
        div_div_eq_mul_div]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le ha_pos.le) ha_pos
        (by linarith [hr_gt c a])).trans_eq (by field_simp [ha_pos.ne'])
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (div_pos ha_pos
      (Rat.cast_pos.mpr (p.pos c a))) hdiv).trans (by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * N * δ)])) ha_pos.le
  refine ⟨p, rfl, ?_⟩; rw [spaStepKL_def, ENNReal.toReal_sum fun c _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hkl c).1]; simp_rw [ENNReal.toReal_mul]
  exact ((Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hkl_le c)
    ENNReal.toReal_nonneg).trans_eq (by
      rw [← Finset.sum_mul, sum_pmf_toReal_one, one_mul])).trans_lt
      (by rw [show 2 * N * δ = ε / 2 by dsimp [δ]; field_simp [hN_pos.ne']; norm_num]; linarith)
/-- Constructive existence of a universal SPA over any finite nonempty measurable singleton
alphabet via a countable Bayes mixture over all strictly positive rational finite-order Markov
SPAs. -/
theorem exists_isUniversalSPA (AZ : Type*) [Finite AZ] [Nonempty AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] : ∃ Q : SequentialProbAssignment AZ, IsUniversalSPA Q := by
  let _ := Fintype.ofFinite AZ
  classical obtain ⟨enum, henum⟩ := exists_surjective_nat (RatMarkovParam AZ)
  let w : ℕ → ℝ≥0∞ := fun m ↦ (2⁻¹ : ℝ≥0∞) ^ (m + 1)
  have hw1 : ∑' m : ℕ, w m = 1 := by
    simp_rw [w, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top
  let Q := countableMixtureSPA w hw1 (fun m ↦ markovSPA (enum m))
  refine ⟨Q, fun ρ _ hStat ↦ ENNReal.tendsto_nhds_zero.mpr fun ε' hε' ↦ ?_⟩
  obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ε' :=
    if h : ε' = ⊤ then ⟨1, zero_lt_one, by simp [h]⟩ else
      ⟨min 1 ε'.toReal, lt_min zero_lt_one (ENNReal.toReal_pos hε'.ne' h),
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal h)⟩
  let P := trueProcessSPA ρ (fun s x ↦ x s)
  have hZ (s : ℕ) : AEMeasurable (fun x : ℕ → AZ ↦ x s) ρ := (measurable_pi_apply s).aemeasurable
  let H : ℕ → ℝ := fun t ↦ condEntropyRVReal (fun x ↦ x t) (fun x (i : Fin t) ↦ x i.1) ρ
  have hH_bdd : BddBelow (Set.range H) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact condEntropyRVReal_nonneg _ _ _⟩
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (show (⨅ t, H t) < (⨅ t, H t) + ε / 3 by linarith)
  obtain ⟨p, hp_ord, hp_kl⟩ := exists_ratMarkovParam_stepKL_lt ρ k (by linarith : 0 < ε / 3)
  obtain ⟨m, hm⟩ := henum p
  let C : ℝ := (k : ℝ) * Real.log (Fintype.card AZ) + ((m + 1 : ℕ) : ℝ) * Real.log 2
  have hlogAZ : 0 ≤ Real.log (Fintype.card AZ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / (ε / 3))
  refine (eventually_ge_atTop (max (max k 1) N₀)).mono fun n hn ↦ ?_
  have hpm : ρ.map (fun x (i : Fin n) ↦ x i.1) = (jointPMF P n).toMeasure :=
    (pmf_toMeasure_eq_map (.of_eval fun i : Fin n ↦ hZ i.1)
      (jointPMF_trueProcessSPA_toReal hZ n)).symm
  have : IsProbabilityMeasure (ρ.map fun x (i : Fin n) ↦ x i.1) :=
    (Measure.isProbabilityMeasure_map_iff (.of_eval fun i : Fin n ↦ hZ i.1)).mpr inferInstance
  have hkl1 := klDiv_le_add_of_mul_le (c := w m) (ρ.map fun x (i : Fin n) ↦ x i.1)
    (jointPMF (markovSPA p) n).toMeasure (jointPMF Q n).toMeasure
    (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _)
    (pow_le_one' (ENNReal.inv_le_one.mpr (by norm_num)) _) fun z ↦ by
      simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
        show Q = countableMixtureSPA w hw1 (fun j ↦ markovSPA (enum j)) from rfl,
        jointPMF_countableMixtureSPA, ← hm]
      exact le_tsum (fun j ↦ w j * jointPMF (markovSPA (enum j)) n z) m
  rw [show -Real.log (w m).toReal = ((m + 1 : ℕ) : ℝ) * Real.log 2 by
      simp [w, ENNReal.toReal_pow, ENNReal.toReal_inv, Real.log_pow, Real.log_inv],
    hpm, klDiv_jointPMF_eq_sum_spaStepKL P (markovSPA p) n] at hkl1
  have hsum_le : ∑ t : Fin n, spaStepKL P (markovSPA p) t.1 ≤
      ENNReal.ofReal ((k : ℝ) * Real.log (Fintype.card AZ) + (n : ℝ) * (2 * (ε / 3))) := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ spaStepKL P (markovSPA p) t) n,
      ← Finset.sum_range_add_sum_Ico _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)),
      ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) hlogAZ) (by positivity)]
    refine add_le_add ((Finset.sum_le_sum fun t ht ↦ spaStepKL_markov_uniform_le P p
        (hp_ord.symm ▸ Finset.mem_range.mp ht)).trans_eq (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]))
      ((Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (2 * (ε / 3))) fun t ht ↦ by
        obtain ⟨hnt, heq⟩ := spaStepKL_markov_eq ρ hStat p (hp_ord.symm ▸ (Finset.mem_Ico.mp ht).1)
        rw [← ENNReal.ofReal_toReal hnt]; exact ENNReal.ofReal_le_ofReal (by
          rw [heq, hp_ord]; linarith [ciInf_le hH_bdd t])).trans (by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le n k)) (by positivity))))
  refine le_trans (ENNReal.div_le_of_le_mul ((?_ : klDiv (ρ.map fun x (i : Fin n) ↦ x i.1)
      (jointPMF Q n).toMeasure ≤ ENNReal.ofReal ((n : ℝ) * ε)).trans_eq (by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, mul_comm]))) hε_le
  rw [hpm]; refine hkl1.trans ((add_le_add hsum_le le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hlogAZ) (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)]
  exact ENNReal.ofReal_le_ofReal (by
    have : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    have : C + (n : ℝ) * (2 * (ε / 3)) ≤ (n : ℝ) * ε := by
      nlinarith [(div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hN₀]
    dsimp [C] at this; linarith)

/-! ### 4. Denoisability and Theorem IV.2 (Definition IV.1 and Theorem IV.2) -/
/-- Expected Bayes-optimal step loss at time `t : ℕ` with signed offset `k : ℤ`. -/
def optOffsetStepLoss {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX] [Fintype AHat]
    [Nonempty AHat] (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ)
    (k : ℤ) (t : ℕ) : ℝ :=
  ∫ ω, Λ (X t ω) (optProcessOffsetFilter μ Λ X Z t k (fun i ↦ Z i.1 ω)) ∂μ
lemma optOffsetStepLoss_def {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX] [Fintype AHat]
    [Nonempty AHat] (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ)
    (k : ℤ) (t : ℕ) : optOffsetStepLoss μ Λ X Z k t =
      ∫ ω, Λ (X t ω) (optProcessOffsetFilter μ Λ X Z t k (fun i ↦ Z i.1 ω)) ∂μ := by
  unfold optOffsetStepLoss; rfl
/-- Asymptotic Bayes-optimal denoisability $\mathbb{D}(\mathbf{X}, \mathbf{Z}, k)$ of `(X, Z)`
at signed integer offset `k : ℤ`. -/
def denoisability {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX] [Fintype AHat]
    [Nonempty AHat] (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ)
    (k : ℤ) : ℝ := limUnder atTop
  (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, optOffsetStepLoss μ Λ X Z k t)
lemma denoisability_def {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX] [Fintype AHat]
    [Nonempty AHat] (μ : Measure Ω) (Λ : AX → AHat → ℝ) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ)
    (k : ℤ) : denoisability μ Λ X Z k = limUnder atTop
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, optOffsetStepLoss μ Λ X Z k t) := by
  unfold denoisability; rfl
/-- Monotonicity of `t ↦ optOffsetStepLoss μ Λ X Z k t` for jointly stationary `(X, Z)`. -/
theorem antitone_optOffsetStepLoss {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX]
    [MeasurableSpace AX] [MeasurableSingletonClass AX] [Finite AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] [Fintype AHat] [Nonempty AHat] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Λ : AX → AHat → ℝ) {X : ℕ → Ω → AX} {Z : ℕ → Ω → AZ}
    (hStat : IsStationaryProcess (fun t ω ↦ (X t ω, Z t ω)) μ) (k : ℤ) :
    Antitone (optOffsetStepLoss μ Λ X Z k) := by
  let _ := Fintype.ofFinite AZ; refine antitone_nat_of_succ_le fun t ↦ ?_
  let m := offsetWindowLen t k; let m1 := offsetWindowLen (t + 1) k
  let shiftWin : (Fin m1 → AZ) → (Fin m → AZ) := if hm : m = 0 then fun _ i ↦ Fin.elim0 (hm ▸ i)
    else fun w i ↦ w ⟨1 + i.1, by simp only [m, m1, offsetWindowLen_def] at hm ⊢; omega⟩
  let f := optProcessOffsetFilter μ Λ X Z t k
  have hopt_le : optOffsetStepLoss μ Λ X Z k (t + 1) ≤
      ∫ ω, Λ (X (t + 1) ω) (f (shiftWin (fun i : Fin m1 ↦ Z i.1 ω))) ∂μ := by
    simp only [optOffsetStepLoss_def, optProcessOffsetFilter_def]
    exact integral_bayesEstimator_condProbVec_le (measurable_fst.comp_aemeasurable
      (hStat.aemeasurable (t + 1))) (.of_eval fun i ↦
        measurable_snd.comp_aemeasurable (hStat.aemeasurable i.1)) (f ∘ shiftWin)
  have hwin (ω : Ω) : shiftWin (fun i : Fin m1 ↦ Z i.1 ω) = fun i : Fin m ↦ Z (1 + i.1) ω := by
    ext i; dsimp [shiftWin]; split_ifs with hm <;> [exact absurd i.2 (by omega); rfl]
  let N := max (t + 1) m; have hblk := hStat.blockLaw_add_eq_prefixLaw N 1
  rw [prefixLaw_def, blockLaw_def, blockLaw_def] at hblk
  let G : (Fin N → AX × AZ) → ℝ :=
    fun u ↦ Λ (u ⟨t, by omega⟩).1 (f (fun i : Fin m ↦ (u ⟨i.1, by omega⟩).2))
  refine hopt_le.trans_eq ?_; simp_rw [hwin]
  rw [show (fun ω ↦ Λ (X (t + 1) ω) (f (fun i : Fin m ↦ Z (1 + i.1) ω))) = fun ω ↦
        G (fun i : Fin N ↦ (X (1 + i.1) ω, Z (1 + i.1) ω)) by ext ω; simp [G, Nat.add_comm],
    optOffsetStepLoss_def, show (fun ω ↦ Λ (X t ω) (f fun i ↦ Z i.1 ω)) = fun ω ↦
        G (fun i : Fin N ↦ (X i.1 ω, Z i.1 ω)) by ext ω; dsimp [G],
    ← integral_map (.of_eval fun i : Fin N ↦ hStat.aemeasurable (1 + i.1))
      (measurable_of_finite G).aestronglyMeasurable,
    ← integral_map (.of_eval fun i : Fin N ↦ hStat.aemeasurable i.1)
      (measurable_of_finite G).aestronglyMeasurable, hblk]
/-- Existence and `ciInf` characterization of the Cesàro limit defining `denoisability`. -/
theorem denoisability_eq_ciInf {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX]
    [MeasurableSpace AX] [MeasurableSingletonClass AX] [Finite AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] [Fintype AHat] [Nonempty AHat] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : ℕ → Ω → AX} {Z : ℕ → Ω → AZ} (hStat : IsStationaryProcess (fun t ω ↦ (X t ω, Z t ω)) μ)
    (k : ℤ) : denoisability μ Λ X Z k = ⨅ t : ℕ, optOffsetStepLoss μ Λ X Z k t :=
  denoisability_def μ Λ X Z k ▸ (Tendsto.cesaro (tendsto_atTop_ciInf
    (antitone_optOffsetStepLoss Λ hStat k)
    ⟨0, by rintro _ ⟨t, rfl⟩; exact integral_nonneg fun ω ↦ hΛ _ _⟩)).limUnder_eq
/-- The normalized Cesàro averages of `optOffsetStepLoss` converge to `denoisability`. -/
theorem tendsto_optOffsetLoss_denoisability {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX]
    [MeasurableSpace AX] [MeasurableSingletonClass AX] [Finite AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] [Fintype AHat] [Nonempty AHat] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : ℕ → Ω → AX} {Z : ℕ → Ω → AZ} (hStat : IsStationaryProcess (fun t ω ↦ (X t ω, Z t ω)) μ)
    (k : ℤ) : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      optOffsetStepLoss μ Λ X Z k t) atTop (nhds (denoisability μ Λ X Z k)) :=
  (denoisability_eq_ciInf hΛ hStat k).symm ▸ Tendsto.cesaro (tendsto_atTop_ciInf
    (antitone_optOffsetStepLoss Λ hStat k)
    ⟨0, by rintro _ ⟨t, rfl⟩; exact integral_nonneg fun ω ↦ hΛ _ _⟩)
/-- Asymptotic optimality of universal SPA-induced filters: for any universal SPA `Q`, jointly
stationary `(X, Z)` connected via an invertible DMC `M`, and signed offset `k : ℤ`, the normalized
expected loss of `spaProcessOffsetFilter Λ M Q` converges to `denoisability μ Λ X Z k`. -/
theorem tendsto_spaOffsetLoss_denoisability {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX]
    [MeasurableSpace AX] [MeasurableSingletonClass AX] [Fintype AZ] [Nonempty AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ] [Fintype AHat] [Nonempty AHat]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Matrix AX AZ ℝ} [IsInvertibleChannel M]
    {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat) {X : ℕ → Ω → AX} {Z : ℕ → Ω → AZ}
    (hStat : IsStationaryProcess (fun t ω ↦ (X t ω, Z t ω)) μ) [hDMC : IsDMCProcess μ M X Z]
    {Q : SequentialProbAssignment AZ} (hQ : IsUniversalSPA Q) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      ∫ ω, Λ (X t ω) (spaProcessOffsetFilter Λ M Q t k
        (fun i : Fin (offsetWindowLen t k) ↦ Z i.1 ω)) ∂μ)
      atTop (nhds (denoisability μ Λ X Z k)) := by
  have hZ := hStat.comp_measurable measurable_snd
  have hne_top := hQ.eventually_klDiv_ne_top hZ; have hkl_lim := hQ.tendsto_toReal_klDiv_div hZ
  let B : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∑ t : Fin n, (∫ ω, Λ (X t.1 ω)
      (spaProcessOffsetFilter Λ M Q t.1 k (fun i : Fin (offsetWindowLen t.1 k) ↦ Z i.1 ω)) ∂μ -
    ∫ ω, Λ (X t.1 ω) (optProcessOffsetFilter μ Λ X Z t.1 k
      (fun i : Fin (offsetWindowLen t.1 k) ↦ Z i.1 ω)) ∂μ)
  have hB_nn (n : ℕ) : 0 ≤ B n := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr <| by
      simpa only [optProcessOffsetFilter_def] using integral_bayesEstimator_condProbVec_le
        (hDMC.aemeasurable_X t.1) (.of_eval fun i ↦ hDMC.aemeasurable_Z i.1)
        (spaProcessOffsetFilter Λ M Q t.1 k))
  suffices hB_lim : Tendsto B atTop (nhds 0) by
    simpa [B, optOffsetStepLoss_def, ← mul_add, ← Fin.sum_univ_eq_sum_range _ _,
      ← Finset.sum_add_distrib] using (tendsto_optOffsetLoss_denoisability hΛ hStat k).add hB_lim
  have hcast {t m₁ m₂ : ℕ} (hm : m₁ = m₂) (ω : Ω) :
      bayesEstimator Λ (condProbVec μ (X t) (fun ω' (i : Fin m₁) ↦ Z i.1 ω') (fun i ↦ Z i.1 ω)) =
      bayesEstimator Λ (condProbVec μ (X t) (fun ω' (i : Fin m₂) ↦ Z i.1 ω')
        (fun i ↦ Z i.1 ω)) := by subst hm; rfl
  have hsqrt (c : ℝ) {L : ℝ} {a b : ℕ → ℝ} (ha : Tendsto a atTop (nhds L))
      (hb : Tendsto b atTop (nhds 0)) :
      Tendsto (fun n ↦ c * Real.sqrt (a n * b n)) atTop (nhds 0) := by
    simpa [Real.sqrt_zero, mul_zero] using (tendsto_const_nhds (x := c)).mul
      ((Real.continuous_sqrt.tendsto 0).comp (by simpa [mul_zero] using ha.mul hb))
  by_cases hk : 0 ≤ k
  · let l := k.toNat; have hl : (l : ℤ) = k := Int.toNat_of_nonneg hk
    have hratio : Tendsto (fun n : ℕ ↦ ((n + l : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) :=
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))) : Tendsto (fun n : ℕ ↦ (1 : ℝ) +
        (l : ℝ) / (n : ℝ)) atTop (nhds 1)).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
          have : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; push_cast; field_simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hsqrt (Real.sqrt 2 * channelConstC1 M * lossMax Λ)
        ((tendsto_const_nhds (x := ((l + 1 : ℕ) : ℝ))).mul hratio)
        (hkl_lim.comp (tendsto_add_atTop_nat l))) (Eventually.of_forall hB_nn) ?_
    filter_upwards [eventually_ge_atTop 1, (tendsto_add_atTop_nat l).eventually hne_top]
      with n hn hnt
    have := hDMC.toIsDMCSeq (n + l)
    refine (le_of_eq <| congr_arg _ <| Finset.sum_congr rfl fun t _ ↦ congr_arg₂ (· - ·)
      (integral_congr_ae <| .of_forall fun ω ↦ congrArg (Λ (X t.1 ω))
        (spaProcessOffsetFilter_of_nonneg Λ M Q t.1 hk _))
      (integral_congr_ae <| .of_forall fun ω ↦ by
        rw [optProcessOffsetFilter_def, optLookaheadFilter_def]
        exact congrArg (Λ (X t.1 ω)) (hcast (by rw [← hl, offsetWindowLen_natCast]) ω))).trans
      ((lookahead_excess_loss_le (μ := μ) (M := M) (X := fun i : Fin (n + l) ↦ X i.1)
        (Z := fun i : Fin (n + l) ↦ Z i.1) hΛ Q hn hnt).trans_eq <| by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have : (0 : ℝ) < ((n + l : ℕ) : ℝ) := by
          positivity
        congr 2; dsimp [Function.comp_def]; field_simp)
  · have hkn : k < 0 := lt_of_not_ge hk; let d := (-k).toNat
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hd_eq : -(d : ℤ) = k := by dsimp [d]; omega
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hsqrt (Real.sqrt 2 * lossMax Λ * channelConstC1 M)
        (a := fun _ ↦ (d : ℝ)) tendsto_const_nhds hkl_lim) (Eventually.of_forall hB_nn) ?_
    filter_upwards [eventually_ge_atTop 1, hne_top] with n hn hnt
    have := hDMC.toIsDMCSeq n
    refine (le_of_eq <| congr_arg _ <| Finset.sum_congr rfl fun t _ ↦ congr_arg₂ (· - ·)
      (integral_congr_ae <| .of_forall fun ω ↦ congrArg (Λ (X t.1 ω))
        (spaProcessOffsetFilter_of_neg Λ M Q t.1 hkn _))
      (integral_congr_ae <| .of_forall fun ω ↦ by
        rw [optProcessOffsetFilter_def, optDelayFilter_def]
        exact congrArg (Λ (X t.1 ω))
          (hcast (by rw [← hd_eq, offsetWindowLen_neg_natCast]) ω))).trans
      ((delay_excess_loss_le (μ := μ) (M := M) (X := fun i : Fin n ↦ X i.1)
        (Z := fun i : Fin n ↦ Z i.1) hΛ Q hn hd hnt).trans_eq <| by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; congr 2; field_simp)

end Papers.arxiv_2501_10609
