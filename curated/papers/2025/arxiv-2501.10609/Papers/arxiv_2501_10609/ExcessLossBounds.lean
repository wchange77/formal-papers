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

public import Papers.arxiv_2501_10609.InducedFilters
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

/-!
# Mismatched Excess Loss Bounds and Mutual Information Upper Bounds

Finite-alphabet Pinsker inequality, sequential KL chain rules, delayed/lookahead sliding-window
KL bounds, mismatched excess-loss bounds (Theorems III.4, III.6, III.7), Corollary III.8, and
mutual-information upper bounds (Theorems III.9, III.10) from `arXiv:2501.10609`.
Source correspondence: `main.tex` Section III.B–C & Appendix A. Source discrepancies: None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_10609

/-! ### 1. Finite Pinsker inequality and positive-PMF KL finiteness -/

/-- Finite-alphabet Pinsker inequality: `∑ a, |μ.real {a} - ν.real {a}| ≤ √(2 D(μ ‖ ν))`. -/
theorem l1_prob_sub_le_sqrt_two_mul_klDiv {AZ : Type*} [Fintype AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] (μ ν : Measure AZ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ⊤) :
    ∑ a : AZ, |μ.real {a} - ν.real {a}| ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  classical let S : Finset AZ := Finset.univ.filter fun a : AZ ↦ ν.real {a} ≤ μ.real {a}
  have hF : ∀ (ρ : Measure AZ) [IsProbabilityMeasure ρ] (T : Finset AZ),
      ∑ a ∈ T, ρ.real {a} = ρ.real (T : Set AZ) := fun ρ _ T ↦ by
    rw [show (T : Set AZ) = ⋃ a ∈ T, ({a} : Set AZ) by ext a; simp, measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) fun a _ ↦ measurableSet_singleton a]
  have hpt : ∀ a : AZ, |μ.real {a} - ν.real {a}| + (μ.real {a} - ν.real {a}) =
      if ν.real {a} ≤ μ.real {a} then 2 * (μ.real {a} - ν.real {a}) else 0 := fun a ↦ by
    split_ifs with h <;> [rw [abs_of_nonneg (sub_nonneg.mpr h)];
      rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]] <;> ring
  have hmax : ∑ a : AZ, (|μ.real {a} - ν.real {a}| + (μ.real {a} - ν.real {a})) =
      2 * (μ.real (S : Set AZ) - ν.real (S : Set AZ)) := by
    simp_rw [hpt]; rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_sub_distrib, hF, hF]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hF μ Finset.univ, hF ν Finset.univ,
    Finset.coe_univ, probReal_univ, probReal_univ, sub_self, add_zero] at hmax
  have h := ENNReal.toReal_mono hkl (TauCeti.two_mul_sq_measureReal_sub_le_klDiv S.measurableSet)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact Real.sqrt_le_sqrt (by rw [hmax]; nlinarith)

/-- Strict positivity of `jointPMF Q n` implies `klDiv ρ (jointPMF Q n).toMeasure ≠ ⊤`. -/
theorem klDiv_jointPMF_ne_top_of_pos {AZ : Type*} [Finite AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] {Q : SequentialProbAssignment AZ} {n : ℕ}
    (hpos : ∀ z : Fin n → AZ, 0 < jointPMF Q n z) (ρ : Measure (Fin n → AZ)) [IsFiniteMeasure ρ] :
    klDiv ρ (jointPMF Q n).toMeasure ≠ ⊤ := by
  let _ := Fintype.ofFinite AZ; rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton fun z ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]; exact (hpos z).ne']
  exact ENNReal.ofReal_ne_top

/-! ### 2. Sequential KL chain rule and delayed/lookahead sliding-window bounds -/

/-- Single-step conditional KL divergence `∑_{h ∈ AZ^t} P(h) D(P(· | h) ‖ Q(· | h))` in `ℝ≥0∞`. -/
noncomputable def spaStepKL {AZ : Type*} [Fintype AZ] [MeasurableSpace AZ]
    (P Q : SequentialProbAssignment AZ) (t : ℕ) : ℝ≥0∞ :=
  ∑ h : Fin t → AZ, jointPMF P t h * klDiv (P t h).toMeasure (Q t h).toMeasure

lemma spaStepKL_def {AZ : Type*} [Fintype AZ] [MeasurableSpace AZ]
    (P Q : SequentialProbAssignment AZ) (t : ℕ) :
    spaStepKL P Q t = ∑ h, jointPMF P t h * klDiv (P t h).toMeasure (Q t h).toMeasure := by rfl
private lemma pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top p a, ← ENNReal.toReal_one]
  exact congrArg ENNReal.toReal (by simpa only [tsum_fintype] using p.tsum_coe)
private lemma compProd_singleton {U V : Type*} [Finite U] [MeasurableSpace U]
    [MeasurableSingletonClass U] [MeasurableSpace V] [MeasurableSingletonClass V] (μ : Measure U)
    (κ : U → Measure V) [IsMarkovKernel (Kernel.ofFunOfCountable κ)] (u : U) (v : V) :
    (μ ⊗ₘ Kernel.ofFunOfCountable κ) {(u, v)} = μ {u} * κ u {v} := by
  classical let _ := Fintype.ofFinite U
  rw [show ({(u, v)} : Set (U × V)) = ({u} : Set U) ×ˢ ({v} : Set V) by ext ⟨_, _⟩; simp,
    Measure.compProd_apply_prod (measurableSet_singleton u) (measurableSet_singleton v),
    lintegral_fintype, Finset.sum_eq_single u (fun u' _ hu' ↦ by
      rw [Measure.restrict_apply (measurableSet_singleton u'),
        show ({u'} ∩ {u} : Set U) = ∅ by ext x; simp [hu'], measure_empty, mul_zero]) (by simp)]
  change κ u {v} * (μ.restrict {u}) {u} = _; rw [Measure.restrict_apply_self, mul_comm]
private lemma klDiv_pmf_step {U V W : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Finite W] [MeasurableSpace W] [MeasurableSingletonClass W] (p₁ p₂ : PMF U) (κ₁ κ₂ : U → PMF V)
    (q₁ q₂ : PMF W) (e : U × V ≃ W) (hq₁ : ∀ u v, q₁ (e (u, v)) = p₁ u * κ₁ u v)
    (hq₂ : ∀ u v, q₂ (e (u, v)) = p₂ u * κ₂ u v) : klDiv q₁.toMeasure q₂.toMeasure =
      klDiv p₁.toMeasure p₂.toMeasure + ∑ u, p₁ u * klDiv (κ₁ u).toMeasure (κ₂ u).toMeasure := by
  let em : U × V ≃ᵐ W := ⟨e, measurable_of_finite _, measurable_of_finite _⟩
  let m (p : PMF U) (κ : U → PMF V) :=
    p.toMeasure ⊗ₘ Kernel.ofFunOfCountable fun u ↦ (κ u).toMeasure
  have hmk (κ : U → PMF V) : IsMarkovKernel (Kernel.ofFunOfCountable fun u ↦ (κ u).toMeasure) :=
    ⟨fun u ↦ by change IsProbabilityMeasure (κ u).toMeasure; infer_instance⟩
  have := hmk κ₁; have := hmk κ₂
  have hmap : ∀ p κ (q : PMF W), (∀ u v, q (e (u, v)) = p u * κ u v) →
      (m p κ).map em = q.toMeasure := fun p κ q hq ↦ by
    have := hmk κ; refine Measure.ext_of_singleton fun w ↦ ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := em.surjective w
    rw [Measure.map_apply em.measurable (measurableSet_singleton _),
      show em ⁻¹' {em (u, v)} = {(u, v)} by ext; simp [em.injective.eq_iff], compProd_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; exact (hq u v).symm
  have hle := klDiv_map_le ((m p₁ κ₁).map em) ((m p₂ κ₂).map em) em.symm.measurable
  rw [em.map_symm_map, em.map_symm_map] at hle; rw [← hmap p₁ κ₁ q₁ hq₁, ← hmap p₂ κ₂ q₂ hq₂,
    le_antisymm (klDiv_map_le (m p₁ κ₁) (m p₂ κ₂) em.measurable) hle,
    TauCeti.klDiv_compProd_eq_add_lintegral, lintegral_fintype]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun u _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u), mul_comm]; rfl)
private def finSnocEquiv (AZ : Type*) (n : ℕ) : (Fin n → AZ) × AZ ≃ (Fin (n + 1) → AZ) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun v ↦ (Fin.init v, v (.last n)), fun ⟨_, _⟩ ↦ by ext <;> simp,
    Fin.snoc_init_self⟩

section SeqKL
variable {AZ : Type*} [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]

/-- Chain rule for `n`-step sequential joint KL divergence. -/
theorem klDiv_jointPMF_eq_sum_spaStepKL (P Q : SequentialProbAssignment AZ) : ∀ n : ℕ,
    klDiv (jointPMF P n).toMeasure (jointPMF Q n).toMeasure = ∑ t : Fin n, spaStepKL P Q t.1
  | 0 => by simp
  | n + 1 => by
    rw [klDiv_pmf_step (jointPMF P n) (jointPMF Q n) (P n) (Q n) (jointPMF P (n + 1))
      (jointPMF Q (n + 1)) (finSnocEquiv AZ n) (jointPMF_snoc P n) (jointPMF_snoc Q n),
      klDiv_jointPMF_eq_sum_spaStepKL P Q n, Fin.sum_univ_castSucc, spaStepKL_def]; rfl

/-- Future-window chain rule for `condFuturePMF`. -/
theorem sum_condFuturePMF_klDiv_eq (P Q : SequentialProbAssignment AZ) (s : ℕ) : ∀ k : ℕ,
    (∑ h, jointPMF P s h * klDiv (condFuturePMF P s h k).toMeasure
      (condFuturePMF Q s h k).toMeasure) = ∑ j : Fin k, spaStepKL P Q (s + j.1)
  | 0 => by simp
  | k + 1 => by
    simp_rw [fun h ↦ klDiv_pmf_step (condFuturePMF P s h k) (condFuturePMF Q s h k)
        (fun u ↦ P (s + k) (Fin.append h u)) (fun u ↦ Q (s + k) (Fin.append h u))
        (condFuturePMF P s h (k + 1)) (condFuturePMF Q s h (k + 1)) (finSnocEquiv AZ k)
        (condFuturePMF_snoc P s h k) (condFuturePMF_snoc Q s h k),
      mul_add, Finset.sum_add_distrib, sum_condFuturePMF_klDiv_eq P Q s k, Fin.sum_univ_castSucc]
    congr 1; simp_rw [Finset.mul_sum, ← mul_assoc, ← jointPMF_append P s _ k]
    let eApp : (Fin s → AZ) × (Fin k → AZ) ≃ (Fin (s + k) → AZ) :=
      ⟨fun p ↦ Fin.append p.1 p.2, fun w ↦ (w ∘ Fin.castAdd k, w ∘ Fin.natAdd s),
        fun ⟨h, u⟩ ↦ Prod.ext (funext <| Fin.append_left h u) (funext <| Fin.append_right h u),
        fun w ↦ funext <| Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _)⟩
    rw [← Fintype.sum_prod_type', spaStepKL_def]
    exact eApp.sum_comp fun w ↦ jointPMF P (s + k) w * klDiv (P _ w).toMeasure (Q _ w).toMeasure
private lemma sum_window_spaStepKL_le (P Q : SequentialProbAssignment AZ) {n N w : ℕ}
    (s k : Fin n → ℕ) (hk : ∀ t, 0 < k t) (hend : ∀ t, s t + k t ≤ N) (hcard : ∀ m : Fin N,
      (Finset.univ.filter fun t : Fin n ↦ s t ≤ m.1 ∧ m.1 < s t + k t).card ≤ w) :
    (∑ t : Fin n, ∑ j : Fin (k t), spaStepKL P Q (s t + j.1)) ≤
      (w : ℝ≥0∞) * klDiv (jointPMF P N).toMeasure (jointPMF Q N).toMeasure := by
  classical
  have hbij : ∀ t : Fin n, (∑ j : Fin (k t), spaStepKL P Q (s t + j.1)) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ s t ≤ m.1 ∧ m.1 < s t + k t), spaStepKL P Q m.1 :=
    fun t ↦ Finset.sum_nbij' (fun j ↦ ⟨s t + j.1, by have := j.2; have := hend t; omega⟩)
      (fun m ↦ ⟨if m.1 < s t + k t then m.1 - s t else 0, by have := hk t; split_ifs <;> omega⟩)
      (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ ↦ Finset.mem_univ _) (fun j _ ↦ Fin.ext (by have := j.2; dsimp; split_ifs <;> omega))
      (fun m hm ↦ Fin.ext (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                              dsimp; rw [ite_eq_left hm.2]; omega)) fun _ _ ↦ rfl
  simp_rw [hbij, Finset.sum_filter]; rw [Finset.sum_comm, klDiv_jointPMF_eq_sum_spaStepKL]
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (hcard m)) _

/-- Sliding-window KL divergence bound for delay `1 ≤ d`. -/
theorem sum_delay_klDiv_le (P Q : SequentialProbAssignment AZ) {n d : ℕ} (hd : 1 ≤ d) :
    (∑ t : Fin n, ∑ h : Fin ((t.1 + 1) - d) → AZ, jointPMF P ((t.1 + 1) - d) h *
        klDiv (delayCondPMF P d t.1 h).toMeasure (delayCondPMF Q d t.1 h).toMeasure) ≤
      (d : ℝ≥0∞) * klDiv (jointPMF P n).toMeasure (jointPMF Q n).toMeasure := by
  classical let s (t : Fin n) := (t.1 + 1) - d; let k (t : Fin n) := t.1 - s t + 1
  refine (Finset.sum_le_sum fun t _ ↦ ?_).trans (sum_window_spaStepKL_le P Q s k
    (fun _ ↦ Nat.succ_pos _) (fun t ↦ by have := t.2; dsimp [s, k]; omega) fun m ↦ ?_)
  · let proj : (Fin (k t) → AZ) → AZ := fun v ↦ v (Fin.last (t.1 - s t))
    refine (Finset.sum_le_sum fun h _ ↦ mul_le_mul_right ?_ _).trans_eq
      (sum_condFuturePMF_klDiv_eq P Q (s t) (k t))
    rw [delayCondPMF_def, delayCondPMF_def]
    change klDiv ((condFuturePMF P (s t) h (k t)).map proj).toMeasure
      ((condFuturePMF Q (s t) h (k t)).map proj).toMeasure ≤ _
    rw [← PMF.toMeasure_map _ _ (measurable_of_finite proj),
      ← PMF.toMeasure_map _ _ (measurable_of_finite proj)]
    exact klDiv_map_le _ _ (measurable_of_finite proj)
  · refine (Finset.card_le_card_of_injOn Fin.val (s := _) (t := Finset.Ico m.1 (m.1 + d))
      (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (by rw [Nat.card_Ico]; omega)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, s, k] at ht
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- Sliding-window KL divergence bound for lookahead `l : ℕ`. -/
theorem sum_lookahead_klDiv_le [Nonempty AZ] (P Q : SequentialProbAssignment AZ) (n l : ℕ) :
    (∑ t : Fin n, ∑ h : Fin t.1 → AZ, ∑ fut : Fin l → AZ,
        (∑ b : AZ, jointPMF P (t.1 + (l + 1)) (Fin.append h (Fin.cons b fut))) *
          klDiv (lookaheadCondPMF P t.1 l h fut).toMeasure
            (lookaheadCondPMF Q t.1 l h fut).toMeasure) ≤
      ((l + 1 : ℕ) : ℝ≥0∞) *
        klDiv (jointPMF P (n + l)).toMeasure (jointPMF Q (n + l)).toMeasure := by
  classical let eCons : (Fin l → AZ) × AZ ≃ (Fin (l + 1) → AZ) :=
    ⟨fun p ↦ Fin.cons p.2 p.1, fun v ↦ (Fin.tail v, v 0), fun ⟨_, _⟩ ↦ by ext <;> simp,
      Fin.cons_self_tail⟩
  let pm (R : SequentialProbAssignment AZ) t h := (condFuturePMF R t h (l + 1)).map Fin.tail
  have htail : ∀ R t (h : Fin t → AZ) fut, pm R t h fut =
      ∑ b : AZ, R t h b * condFuturePMF R (t + 1) (Fin.snoc h b) l fut := fun R t h fut ↦ by
    rw [PMF.map_apply, tsum_fintype, ← eCons.sum_comp]
    simp only [eCons, Equiv.coe_fn_mk, Fin.tail_cons, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single fut (fun _ _ hne ↦ by simp [hne.symm]) (by simp)]
    simp [condFuturePMF_cons]
  have hfact : ∀ R t (h : Fin t → AZ) fut a, condFuturePMF R t h (l + 1) (Fin.cons a fut) =
      pm R t h fut * lookaheadCondPMF R t l h fut a := fun R t h fut a ↦ by
    rw [htail R t h fut, condFuturePMF_cons]
    set W := ∑ b : AZ, R t h b * condFuturePMF R (t + 1) (Fin.snoc h b) l fut
    rcases eq_or_ne W 0 with h0 | hW
    · rw [h0, zero_mul]; exact (Finset.sum_eq_zero_iff.mp h0) a (Finset.mem_univ a)
    · rw [lookaheadCondPMF_apply_of_ne_zero R t l h fut hW a]
      exact (ENNReal.mul_div_cancel hW (ne_top_of_lt (ENNReal.sum_lt_top.mpr fun b _ ↦
        ENNReal.mul_lt_top (PMF.apply_lt_top _ _) (PMF.apply_lt_top _ _)))).symm
  refine (Finset.sum_le_sum fun t _ ↦ ?_).trans (sum_window_spaStepKL_le P Q Fin.val
    (fun _ ↦ l + 1) (fun _ ↦ Nat.succ_pos _) (fun t ↦ by have := t.2; omega) fun m ↦ ?_)
  · have hstep (h : Fin t.1 → AZ) : (∑ fut, pm P t.1 h fut * klDiv
        (lookaheadCondPMF P t.1 l h fut).toMeasure (lookaheadCondPMF Q t.1 l h fut).toMeasure) ≤
        klDiv (condFuturePMF P t.1 h (l + 1)).toMeasure
          (condFuturePMF Q t.1 h (l + 1)).toMeasure := by
      rw [klDiv_pmf_step (pm P t.1 h) (pm Q t.1 h) (lookaheadCondPMF P t.1 l h)
        (lookaheadCondPMF Q t.1 l h) _ _ eCons (hfact P t.1 h) (hfact Q t.1 h)]; exact le_add_self
    refine (le_of_eq (Finset.sum_congr rfl fun h _ ↦ ?_)).trans ((Finset.sum_le_sum fun h _ ↦
      mul_le_mul_right (hstep h) _).trans_eq (sum_condFuturePMF_klDiv_eq P Q t.1 (l + 1)))
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun fut _ ↦ ?_
    simp_rw [jointPMF_append, condFuturePMF_cons, ← Finset.mul_sum, ← htail, mul_assoc]
  · refine (Finset.card_le_card_of_injOn Fin.val (s := _) (t := Finset.Icc (m.1 - l) m.1)
      (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)).trans (by rw [Nat.card_Icc]; omega)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, ht.1⟩)
end SeqKL

private lemma nonempty_of_prob {Ω AZ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (Z : Fin n → Ω → AZ) : Nonempty AZ := by
  have ⟨ω⟩ : Nonempty Ω := by
    by_contra! h; simpa [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)] using measure_univ (μ := μ)
  exact ⟨Z ⟨0, hn⟩ ω⟩
private lemma trueSeqSPA_toMeasure {Ω AZ : Type*} [MeasurableSpace Ω] [Fintype AZ] [Nonempty AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {Z : Fin N → Ω → AZ} (hZ : ∀ t, AEMeasurable (Z t) μ) :
    (jointPMF (trueSeqSPA μ Z) N).toMeasure = μ.map (fun ω i ↦ Z i ω) := by
  have hvec : AEMeasurable (fun ω i ↦ Z i ω) μ := AEMeasurable.of_eval hZ
  refine Measure.ext_of_singleton fun z ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
    rw [Measure.map_apply_of_aemeasurable hvec (measurableSet_singleton z)]
    exact measure_ne_top _ _)).mp ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    jointPMF_trueSeqSPA_toReal hZ le_rfl z, probVec_apply,
    Measure.map_apply_of_aemeasurable hvec (measurableSet_singleton z), Measure.real]; rfl
private lemma wsqrt_le {ι : Type*} [Fintype ι] (w k : ι → ℝ≥0∞) (d : ι → ℝ) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) {B : ℝ≥0∞} (hB : B ≠ ⊤) (hsum : ∑ i, w i * k i ≤ B)
    (hd : ∀ i, w i ≠ 0 → k i ≠ ⊤ → d i ≤ C * Real.sqrt (c * (k i).toReal)) :
    ∑ i, (w i).toReal * d i ≤ C * Real.sqrt (∑ i, (w i).toReal) * Real.sqrt (c * B.toReal) := by
  have hnt : ∀ i, w i * k i ≠ ⊤ := fun i ↦ ne_top_of_le_ne_top hB ((Finset.single_le_sum
    (f := fun j ↦ w j * k j) (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans hsum)
  have hterm : ∀ i, (w i).toReal * d i ≤
      C * (Real.sqrt (w i).toReal * Real.sqrt (c * (w i * k i).toReal)) := fun i ↦ by
    rcases eq_or_ne (w i) 0 with hw0 | hw0; · simp [hw0]
    have hk_nt : k i ≠ ⊤ := fun htop ↦ hnt i (by rw [htop, ENNReal.mul_top hw0])
    refine (mul_le_mul_of_nonneg_left (hd i hw0 hk_nt) ENNReal.toReal_nonneg).trans_eq ?_
    rw [ENNReal.toReal_mul, show c * ((w i).toReal * (k i).toReal) =
      (w i).toReal * (c * (k i).toReal) by ring, Real.sqrt_mul ENNReal.toReal_nonneg]
    conv_lhs => rw [← Real.mul_self_sqrt (x := (w i).toReal) ENNReal.toReal_nonneg]
    ring
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_; rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans ?_) hC
  have hnn : ∀ i, 0 ≤ c * (w i * k i).toReal := fun _ ↦ mul_nonneg hc ENNReal.toReal_nonneg
  simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, fun i ↦ Real.sq_sqrt (hnn i), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_left ?_ hc)
    (by positivity)
  rw [← ENNReal.toReal_sum fun i _ ↦ hnt i]; exact ENNReal.toReal_mono hB hsum
private lemma excess_sum_le {AZ : Type*} [Fintype AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    {H : Fin n → Type*} [∀ t, Fintype (H t)] (D : Fin n → ℝ) (w : ∀ t : Fin n, H t → ℝ≥0∞)
    (hw1 : ∀ t, ∑ h : H t, (w t h).toReal = 1) (p q : ∀ t : Fin n, H t → PMF AZ) {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (hsum : (∑ t, ∑ h, w t h * klDiv (p t h).toMeasure (q t h).toMeasure) ≤ B)
    (hstep : ∀ t, D t ≤ C * ∑ h, (w t h).toReal * ∑ a, |(p t h a).toReal - (q t h a).toReal|) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, D t ≤ Real.sqrt 2 * C * Real.sqrt ((n : ℝ)⁻¹ * B.toReal) := by
  classical
  have hcs : ∑ t, ∑ h, (w t h).toReal * (∑ a, |(p t h a).toReal - (q t h a).toReal|) ≤
      Real.sqrt (n : ℝ) * Real.sqrt (2 * B.toReal) := by
    rw [← Fintype.sum_sigma fun i : Sigma H ↦ (w i.1 i.2).toReal *
      ∑ a : AZ, |(p i.1 i.2 a).toReal - (q i.1 i.2 a).toReal|]
    refine (wsqrt_le (fun i : Sigma H ↦ w i.1 i.2) (fun i ↦ klDiv (p i.1 i.2).toMeasure
        (q i.1 i.2).toMeasure) _ (C := 1) (c := 2) zero_le_one (by positivity) hB
      (by rwa [Fintype.sum_sigma]) fun ⟨t, h⟩ _ hkl_nt ↦ ?_).trans_eq ?_
    · rw [one_mul]; simp_rw [fun (r : PMF AZ) (a : AZ) ↦ show (r a).toReal = r.toMeasure.real {a} by
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]]
      exact l1_prob_sub_le_sqrt_two_mul_klDiv _ _ hkl_nt
    · rw [one_mul, Fintype.sum_sigma]; simp [hw1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hsn := Real.sqrt_ne_zero'.mpr hn_pos
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep t) (by positivity)).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) hC).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv]
  conv_lhs => rw [← Real.mul_self_sqrt hn_pos.le]
  field_simp; rw [Real.sqrt_sq (Real.sqrt_nonneg _)]

/-- Expected time-averaged delayed $\ell_1$ distance bounded via KL divergence. -/
theorem avg_delay_l1_le_sqrt_klDiv {Ω AZ : Type*} {n : ℕ} [MeasurableSpace Ω] [Fintype AZ]
    [MeasurableSpace AZ] [MeasurableSingletonClass AZ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin n → Ω → AZ} (hZ : ∀ t, AEMeasurable (Z t) μ) (Q : SequentialProbAssignment AZ)
    (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d)
    (hkl : klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure ≠ ⊤) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, ∑ h : Fin ((t.1 + 1) - d) → AZ,
        μ.real {ω | (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω) = h} *
          (∑ a : AZ, |(delayCondPMF Q d t.1 h a).toReal -
            condProbVec μ (Z t) (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by omega⟩ ω) h a|) ≤
      Real.sqrt 2 * Real.sqrt ((d : ℝ) / (n : ℝ) *
        (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure).toReal) := by
  have : Nonempty AZ := nonempty_of_prob (μ := μ) hn Z
  let P := trueSeqSPA μ Z; have hPm := trueSeqSPA_toMeasure hZ
  have hLaw := jointPMF_trueSeqSPA_toReal hZ le_rfl; rw [← hPm] at hkl ⊢
  refine (excess_sum_le hn (C := 1) zero_le_one _ (fun t h ↦ jointPMF P ((t.1 + 1) - d) h)
    (fun _ ↦ pmf_sum_toReal _) (fun t h ↦ delayCondPMF P d t.1 h)
    (fun t h ↦ delayCondPMF Q d t.1 h) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hkl)
    (sum_delay_klDiv_le P Q hd) fun t ↦ le_of_eq ?_).trans_eq ?_
  · rw [one_mul]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    let Zd (ω : Ω) (i : Fin ((t.1 + 1) - d)) := Z ⟨i.1, by omega⟩ ω
    have hw : (jointPMF P ((t.1 + 1) - d) h).toReal = μ.real {ω | Zd ω = h} := by
      rw [map_jointPMF_toReal_eq_probVec hZ hLaw (by omega) h, probVec_apply]; rfl
    rw [hw]; rcases eq_or_ne (jointPMF P ((t.1 + 1) - d) h).toReal 0 with hh0 | hh
    · rw [← hw, hh0, zero_mul, zero_mul]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [delayCondPMF_toReal_eq_condProbVec hZ hLaw hd t.2 h
      (by rw [hw] at hh; simpa [Zd, funext_iff] using hh) a, abs_sub_comm]
  · rw [mul_one]; congr 2; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; ring

/-! ### 3. Mismatched excess-loss bounds (Theorems III.4, III.6, and III.7) -/

private lemma ae_cond_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure Ω} {G : Ω → β} (hG : AEMeasurable G μ) (y : β) :
    ∀ᵐ ω ∂(μ[|{ω | G ω = y}]), G ω = y := by
  have hE : NullMeasurableSet {ω | G ω = y} μ := hG.nullMeasurable (measurableSet_singleton y)
  rw [ae_iff, ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' hE,
    show ({a | ¬G a = y} ∩ {ω | G ω = y}) = ∅ by ext; simp, measure_empty, smul_zero]
private lemma cond_other_excess_le {Ω AX AZ β : Type*} {N : ℕ} [MeasurableSpace Ω] [Finite AX]
    [MeasurableSpace AX] [MeasurableSingletonClass AX] [Fintype AZ] [MeasurableSpace AZ]
    [MeasurableSingletonClass AZ] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : Matrix AX AZ ℝ) [IsChannelMatrix M]
    (X : Fin N → Ω → AX) (Z : Fin N → Ω → AZ) [hDMC : IsDMCSeq μ M X Z] (t₀ : Fin N)
    (g : ({s : Fin N // s ≠ t₀} → AZ) → β) {F₁ F₂ : Ω → ℝ} (hF₁ : Integrable F₁ μ)
    (hF₂ : Integrable F₂ μ) (C : ℝ) (B : β → ℝ) (hfib : ∀ y : β,
      let μy := μ[|{ω | g (fun s ↦ Z s.1 ω) = y}]; ∀ [IsProbabilityMeasure μy]
        [IsDMCPair μy M (X t₀) (Z t₀)], (∀ᵐ ω ∂μy, g (fun s ↦ Z s.1 ω) = y) →
        ∫ ω, F₁ ω ∂μy - ∫ ω, F₂ ω ∂μy ≤ C * B y) :
    ∫ ω, F₁ ω ∂μ - ∫ ω, F₂ ω ∂μ ≤ C * ∑ y : β, μ.real {ω | g (fun s ↦ Z s.1 ω) = y} * B y := by
  let G : Ω → β := fun ω ↦ g (fun s ↦ Z s.1 ω)
  have hG := (measurable_of_finite g).comp_aemeasurable
    (AEMeasurable.of_eval fun s ↦ hDMC.aemeasurable_Z s.1)
  rw [integral_eq_sum_cond_fiber hG hF₁, integral_eq_sum_cond_fiber hG hF₂,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_; rw [← mul_sub, probVec_apply, ← mul_assoc, mul_comm C]
  rw [mul_assoc]; rcases eq_or_ne (μ {ω | G ω = y}) 0 with hy0 | hy0; · simp [G, Measure.real, hy0]
  have := ProbabilityTheory.cond_isProbabilityMeasure hy0
  have := hDMC.cond_other_isDMCPair t₀ g y
  exact mul_le_mul_of_nonneg_left (hfib y (ae_cond_eq hG y)) measureReal_nonneg
private lemma cond_fn_isDMCSeq {Ω AX AZ γ : Type*} {N : ℕ} [MeasurableSpace Ω] [MeasurableSpace AX]
    [MeasurableSingletonClass AX] [MeasurableSpace AZ] [MeasurableSingletonClass AZ] {μ : Measure Ω}
    {M : Matrix AX AZ ℝ} {X : Fin N → Ω → AX} {Z : Fin N → Ω → AZ} [hDMC : IsDMCSeq μ M X Z]
    (f : (Fin N → AX) → γ) (y : γ) : IsDMCSeq (μ[|{ω | f (fun i ↦ X i ω) = y}]) M X Z where
  aemeasurable_X i := (hDMC.aemeasurable_X i).mono_ac cond_absolutelyContinuous
  aemeasurable_Z i := (hDMC.aemeasurable_Z i).mono_ac cond_absolutelyContinuous
  joint_prob x' z := by
    classical
    have hXn : NullMeasurableSet {ω | ∀ t, X t ω = x' t} μ := by
      simpa [funext_iff] using nullMeasurable_pi_eq hDMC.aemeasurable_X x'
    have hZn : NullMeasurableSet {ω | ∀ t, Z t ω = z t} μ := by
      simpa [funext_iff] using nullMeasurable_pi_eq hDMC.aemeasurable_Z z
    have hE {S : Set Ω} (hS : ∀ ω ∈ S, ∀ t, X t ω = x' t) :
        {ω | f (fun i ↦ X i ω) = y} ∩ S = if f x' = y then S else ∅ := by
      ext ω; by_cases hω : ω ∈ S <;> [simp [hω, funext (hS ω hω)]; (split_ifs <;> simp [hω])]
    have hXZn : NullMeasurableSet {ω | (∀ t, X t ω = x' t) ∧ ∀ t, Z t ω = z t} μ := hXn.inter hZn
    rw [cond_real_of_nullMeasurable μ hXZn, cond_real_of_nullMeasurable μ hXn,
      hE fun _ (h : _ ∧ _) ↦ h.1, hE fun _ h ↦ h, div_mul_eq_mul_div]
    congr 1; split_ifs <;> simp [hDMC.joint_prob]
private lemma isProb_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → α} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩
private lemma mutualInfoRV_eq_sum {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α} {V : Ω → β}
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) : mutualInfoRV U V μ ≠ ⊤ ∧
      mutualInfoRV U V μ = ∑ x : α, (μ.map U) {x} *
        klDiv (if μ {ω | U ω = x} = 0 then μ.map V else (μ[|{ω | U ω = x}]).map V) (μ.map V) := by
  classical
  have hUV := hU.prodMk hV; have := isProb_map hU; have := isProb_map hV; have := isProb_map hUV
  let κ (x : α) : Measure β := if μ {ω | U ω = x} = 0 then μ.map V else (μ[|{ω | U ω = x}]).map V
  have : IsMarkovKernel (Kernel.ofFunOfCountable κ) := ⟨fun x ↦ by
    change IsProbabilityMeasure (κ x); dsimp [κ]; split_ifs with hx0; · infer_instance
    have := ProbabilityTheory.cond_isProbabilityMeasure hx0
    exact isProb_map (hV.mono_ac cond_absolutelyContinuous)⟩
  have hcomp : (μ.map U) ⊗ₘ Kernel.ofFunOfCountable κ = μ.map (fun ω ↦ (U ω, V ω)) := by
    refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    rw [compProd_singleton, Measure.map_apply_of_aemeasurable hU (measurableSet_singleton x),
      Measure.map_apply_of_aemeasurable hUV (measurableSet_singleton (x, y)),
      show U ⁻¹' {x} = {ω | U ω = x} by ext; simp,
      show (fun ω ↦ (U ω, V ω)) ⁻¹' {(x, y)} = {ω | U ω = x ∧ V ω = y} by ext; simp]
    dsimp [κ]; split_ifs with hx0
    · rw [hx0, zero_mul]; exact (measure_mono_null (s := {ω | U ω = x ∧ V ω = y})
        (t := {ω | U ω = x}) (fun _ h ↦ h.1) hx0).symm
    have hUn : NullMeasurableSet {ω | U ω = x} μ := hU.nullMeasurable (measurableSet_singleton x)
    rw [Measure.map_apply_of_aemeasurable (hV.mono_ac cond_absolutelyContinuous)
        (measurableSet_singleton y), ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' hUn, ← mul_assoc, ENNReal.mul_inv_cancel hx0 (measure_ne_top μ _),
      one_mul]; congr 1; ext ω; simp [and_comm]
  have heq : mutualInfoRV U V μ = ∑ x : α, (μ.map U) {x} * klDiv (κ x) (μ.map V) := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hU hV,
      Measure.snd_map_prodMk₀ hU hV, ← hcomp, ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right, lintegral_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  refine ⟨heq ▸ ne_top_of_lt (ENNReal.sum_lt_top.mpr fun x _ ↦
    ENNReal.mul_lt_top (measure_lt_top _ _) ?_), heq⟩
  dsimp [κ]; split_ifs with hx0; · simp
  have := ProbabilityTheory.cond_isProbabilityMeasure hx0
  have := isProb_map (hV.mono_ac (ν := μ[|{ω | U ω = x}]) cond_absolutelyContinuous)
  refine (klDiv_ne_top (fun s hs ↦ ?_) Integrable.of_finite).lt_top
  rw [Measure.map_apply_of_aemeasurable hV s.toFinite.measurableSet] at hs
  simpa [Measure.map_apply_of_aemeasurable (hV.mono_ac cond_absolutelyContinuous)
    s.toFinite.measurableSet] using cond_absolutelyContinuous hs

section FilteringBounds
variable {Ω AX AZ AHat : Type*} [MeasurableSpace Ω] [Fintype AX] [MeasurableSpace AX]
  [MeasurableSingletonClass AX] [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]
  [Fintype AHat] [Nonempty AHat] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] {Λ : AX → AHat → ℝ}

private lemma step_channelBayes_excess_le {β γ : Type*} {N : ℕ} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (hΛ : ∀ x xHat, 0 ≤ Λ x xHat) (X : Fin N → Ω → AX) (Z : Fin N → Ω → AZ)
    [hDMC : IsDMCSeq μ M X Z] (t₀ : Fin N) (g : ({s : Fin N // s ≠ t₀} → AZ) → β)
    {W : Ω → γ} (hW : AEMeasurable W μ) (projG : γ → β) (projZ : γ → AZ) (rec : AZ → β → γ)
    (hWG : ∀ ω, projG (W ω) = g (fun s ↦ Z s.1 ω)) (hWZ : ∀ ω, projZ (W ω) = Z t₀ ω)
    (hW_rec : ∀ ω, W ω = rec (Z t₀ ω) (g (fun s ↦ Z s.1 ω))) {qCond : β → AZ → ℝ}
    (hq : ∀ y z, 0 ≤ qCond y z) :
    ∫ ω, Λ (X t₀ ω) (channelBayesEstimator Λ M (qCond (projG (W ω))) (projZ (W ω))) ∂μ -
      ∫ ω, Λ (X t₀ ω) (bayesEstimator Λ (condProbVec μ (X t₀) W (W ω))) ∂μ ≤
      channelConstC1 M * lossMax Λ * ∑ y : β, μ.real {ω | g (fun s ↦ Z s.1 ω) = y} *
        ∑ z : AZ, |condProbVec μ (Z t₀) (fun ω ↦ g (fun s ↦ Z s.1 ω)) y z - qCond y z| := by
  let G : Ω → β := fun ω ↦ g (fun s ↦ Z s.1 ω); simp_rw [hWG, hWZ]
  have hG : AEMeasurable G μ := (measurable_of_finite g).comp_aemeasurable
    (AEMeasurable.of_eval fun s ↦ hDMC.aemeasurable_Z s.1)
  refine cond_other_excess_le M X Z t₀ g (integrable_comp_of_aemeasurable
      ((hDMC.aemeasurable_X t₀).prodMk ((hDMC.aemeasurable_Z t₀).prodMk hG))
      fun p ↦ Λ p.1 (channelBayesEstimator Λ M (qCond p.2.2) p.2.1))
    (integrable_comp_of_aemeasurable ((hDMC.aemeasurable_X t₀).prodMk hW)
      fun p ↦ Λ p.1 (bayesEstimator Λ (condProbVec μ (X t₀) W p.2)))
    (channelConstC1 M * lossMax Λ) _ fun y _ hDy hae ↦ ?_
  let μy := μ[|{ω | g (fun s ↦ Z s.1 ω) = y}]
  have hlow : ∫ ω, Λ (X t₀ ω) (channelBayesEstimator Λ M (probVec μy (Z t₀)) (Z t₀ ω)) ∂μy ≤
      ∫ ω, Λ (X t₀ ω) (bayesEstimator Λ (condProbVec μ (X t₀) W (W ω))) ∂μy := by
    rw [integral_channelBayesEstimator_eq_opt (μ := μy) (M := M) Λ,
      integral_congr_ae (hae.mono fun ω hω ↦
        congrArg (fun u ↦ Λ (X t₀ ω) (bayesEstimator Λ (condProbVec μ (X t₀) W u)))
          ((hW_rec ω).trans (congrArg (rec (Z t₀ ω)) hω)))]
    exact integral_bayesEstimator_condProbVec_le (Λ := Λ) hDy.aemeasurable_X hDy.aemeasurable_Z
      (fun z ↦ bayesEstimator Λ (condProbVec μ (X t₀) W (rec z y)))
  dsimp only; rw [integral_congr_ae (hae.mono fun ω hω ↦
      congrArg (fun u ↦ Λ (X t₀ ω) (channelBayesEstimator Λ M (qCond u) (Z t₀ ω))) hω),
    ← probVec_cond_eq_condProbVec (hDMC.aemeasurable_Z t₀) G y]
  exact (sub_le_sub_left hlow _).trans
    (integral_channelBayesEstimator_sub_le (μ := μy) (M := M) (X := X t₀) (Z := Z t₀) hΛ (hq y))

/-- Causal mismatched excess-loss bound: normalized expected excess risk of `spaCausalFilter`
over `optCausalFilter` is at most
`√2 * channelConstC1 M * lossMax Λ * √((n : ℝ)⁻¹ * D(P_{Z^n} ‖ Q_{Z^n}))`. -/
theorem causal_excess_loss_le {n : ℕ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat) {X : Fin n → Ω → AX}
    {Z : Fin n → Ω → AZ} [hDMC : IsDMCSeq μ M X Z] (Q : SequentialProbAssignment AZ) (hn : 0 < n)
    (hkl : klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure ≠ ⊤) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, (∫ ω, Λ (X t ω) (spaCausalFilter Λ M Q t.1
          (fun i : Fin (t.1 + 1) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ -
        ∫ ω, Λ (X t ω) (optCausalFilter μ Λ X Z t
          (fun i : Fin (t.1 + 1) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) ≤
      Real.sqrt 2 * channelConstC1 M * lossMax Λ * Real.sqrt ((n : ℝ)⁻¹ *
        (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure).toReal) := by
  have : Nonempty AZ := nonempty_of_prob (μ := μ) hn Z; have hZ := hDMC.aemeasurable_Z
  let P := trueSeqSPA μ Z; have hPm := trueSeqSPA_toMeasure hZ; rw [← hPm] at hkl ⊢
  have hLaw := jointPMF_trueSeqSPA_toReal hZ le_rfl
  refine (excess_sum_le hn (mul_nonneg (channelConstC1_nonneg M) (lossMax_nonneg hΛ)) _
    (fun t h ↦ jointPMF P t.1 h) (fun _ ↦ pmf_sum_toReal _) (fun t h ↦ P t.1 h)
    (fun t h ↦ Q t.1 h) hkl (le_of_eq (klDiv_jointPMF_eq_sum_spaStepKL P Q n).symm)
    fun t ↦ ?_).trans_eq (by ring)
  let g : ({s : Fin n // s ≠ t} → AZ) → Fin t.1 → AZ := fun u i ↦
    u ⟨⟨i.1, by have := i.2; have := t.2; omega⟩, fun heq ↦ Nat.ne_of_lt i.2 (congrArg Fin.val heq)⟩
  simp_rw [spaCausalFilter_def, optCausalFilter_def]
  refine (step_channelBayes_excess_le (M := M) hΛ X Z t g
    (AEMeasurable.of_eval fun i : Fin (t.1 + 1) ↦ hZ ⟨i.1, by omega⟩) Fin.init
    (fun w ↦ w (Fin.last t.1)) (fun z h ↦ Fin.snoc h z) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun ω ↦ (Fin.snoc_init_self (fun i : Fin (t.1 + 1) ↦ Z ⟨i.1, by omega⟩ ω)).symm)
    (qCond := fun h a ↦ (Q t.1 h a).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hw : (jointPMF P t.1 h).toReal = μ.real {ω | g (fun s ↦ Z s.1 ω) = h} := by
    rw [map_jointPMF_toReal_eq_probVec hZ hLaw (by omega) h, probVec_apply]; rfl
  rw [← hw]; rcases eq_or_ne (jointPMF P t.1 h).toReal 0 with hh0 | hh; · simp [hh0]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [causalSPA_toReal_eq_condProbVec hZ hLaw t.2 h
    (by rw [hw] at hh; simpa [g, funext_iff] using hh) a]

/-- Delayed mismatched excess-loss bound (`1 ≤ d`): normalized expected excess risk of
`spaDelayFilter` over `optDelayFilter` is at most
`√2 * lossMax Λ * channelConstC1 M * √((d / n) * D(P_{Z^n} ‖ Q_{Z^n}))`. -/
theorem delay_excess_loss_le {n : ℕ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat) {X : Fin n → Ω → AX}
    {Z : Fin n → Ω → AZ} [hDMC : IsDMCSeq μ M X Z] (Q : SequentialProbAssignment AZ) (hn : 0 < n)
    {d : ℕ} (hd : 1 ≤ d) (hkl : klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure ≠ ⊤) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, (∫ ω, Λ (X t ω) (spaDelayFilter Λ M Q d t.1
          (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ -
        ∫ ω, Λ (X t ω) (optDelayFilter μ Λ X Z d t
          (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) ≤
      Real.sqrt 2 * lossMax Λ * channelConstC1 M * Real.sqrt ((d : ℝ) / (n : ℝ) *
        (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure).toReal) := by
  have hZ := hDMC.aemeasurable_Z
  have hl1 := mul_le_mul_of_nonneg_left (avg_delay_l1_le_sqrt_klDiv hZ Q hn hd hkl)
    (mul_nonneg (channelConstC1_nonneg M) (lossMax_nonneg hΛ))
  rw [← mul_assoc, mul_comm (_ * _) (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum] at hl1
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)).trans
    (hl1.trans_eq (by ring))
  let g : ({s : Fin n // s ≠ t} → AZ) → Fin ((t.1 + 1) - d) → AZ :=
    fun u i ↦ u ⟨⟨i.1, by have hi : i.1 < (t.1 + 1) - d := i.2; have := t.2; omega⟩, fun heq ↦ by
      have hval : i.1 = t.1 := congrArg Fin.val heq; have hi : i.1 < (t.1 + 1) - d := i.2; omega⟩
  have hG : AEMeasurable (fun ω ↦ g (fun s ↦ Z s.1 ω)) μ :=
    (measurable_of_finite g).comp_aemeasurable (AEMeasurable.of_eval fun s ↦ hZ s.1)
  have hφ := (hDMC.aemeasurable_X t).prodMk hG; refine cond_other_excess_le M X Z t g
    (integrable_comp_of_aemeasurable hφ fun p ↦ Λ p.1 (spaDelayFilter Λ M Q d t.1 p.2))
    (integrable_comp_of_aemeasurable hφ fun p ↦ Λ p.1 (optDelayFilter μ Λ X Z d t p.2))
    (channelConstC1 M * lossMax Λ) _ fun h _ _ hae ↦ ?_
  rw [integral_congr_ae (hae.mono fun ω hω ↦
        congrArg (fun u ↦ Λ (X t ω) (spaDelayFilter Λ M Q d t.1 u)) hω),
    integral_congr_ae (hae.mono fun ω hω ↦
        congrArg (fun u ↦ Λ (X t ω) (optDelayFilter μ Λ X Z d t u)) hω),
    spaDelayFilter_def, optDelayFilter_def,
    condProbVec_delay_eq_invTranspose_mulVec hDMC hd t h,
    ← probVec_cond_eq_condProbVec (hZ t) (fun ω ↦ g (fun s ↦ Z s.1 ω)) h]
  simpa only [abs_sub_comm] using integral_bayesEstimator_invTranspose_sub_le
    (μ := μ[|{ω | g (fun s ↦ Z s.1 ω) = h}]) (M := M) (X := X t) (Z := Z t) hΛ
    (fun a ↦ (delayCondPMF Q d t.1 h a).toReal)

/-- Lookahead mismatched excess-loss bound: normalized expected excess risk of
`spaLookaheadFilter` over `optLookaheadFilter` is at most
`√2 * channelConstC1 M * lossMax Λ * √(((l + 1) / n) * D(P_{Z^{n+l}} ‖ Q_{Z^{n+l}}))`. -/
theorem lookahead_excess_loss_le {n l : ℕ} [Nonempty AZ] (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    {X : Fin (n + l) → Ω → AX} {Z : Fin (n + l) → Ω → AZ} [hDMC : IsDMCSeq μ M X Z]
    (Q : SequentialProbAssignment AZ) (hn : 0 < n)
    (hkl : klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q (n + l)).toMeasure ≠ ⊤) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, (∫ ω, Λ (X (Fin.castAdd l t) ω) (spaLookaheadFilter Λ M Q t.1 l
          (fun i : Fin (t.1 + l + 1) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ -
        ∫ ω, Λ (X (Fin.castAdd l t) ω) (optLookaheadFilter μ Λ X Z t.1 l (by omega)
          (fun i : Fin (t.1 + l + 1) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ) ≤
      Real.sqrt 2 * channelConstC1 M * lossMax Λ * Real.sqrt (((l + 1 : ℕ) : ℝ) / (n : ℝ) *
        (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q (n + l)).toMeasure).toReal) := by
  have hZ := hDMC.aemeasurable_Z; let P := trueSeqSPA μ Z
  have hPm := trueSeqSPA_toMeasure hZ; have hLaw := jointPMF_trueSeqSPA_toReal hZ le_rfl
  let eL (m : ℕ) : ((Fin m → AZ) × (Fin l → AZ)) × AZ ≃ (Fin (m + (l + 1)) → AZ) :=
    ⟨fun q ↦ Fin.append q.1.1 (Fin.cons q.2 q.1.2), fun v ↦ ((v ∘ Fin.castAdd (l + 1),
      fun j ↦ v (Fin.natAdd m j.succ)), v (Fin.natAdd m 0)), fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp,
      fun v ↦ funext <| Fin.addCases (fun _ ↦ by simp) (Fin.cases (by simp) fun _ ↦ by simp)⟩
  let g (t : Fin n) : ({s : Fin (n + l) // s ≠ Fin.castAdd l t} → AZ) →
      (Fin t.1 → AZ) × (Fin l → AZ) := fun u ↦
    (fun i ↦ u ⟨⟨i.1, by have := i.2; have := t.2; omega⟩, fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; have := i.2; omega⟩,
      fun j ↦ u ⟨⟨t.1 + 1 + j.1, by have := j.2; have := t.2; omega⟩, fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega⟩)
  have hGt (t : Fin n) := (measurable_of_finite (g t)).comp_aemeasurable
    (AEMeasurable.of_eval fun s ↦ hZ s.1)
  let wP (t : Fin n) (p : (Fin t.1 → AZ) × (Fin l → AZ)) : ℝ≥0∞ :=
    ∑ b : AZ, jointPMF P (t.1 + (l + 1)) (Fin.append p.1 (Fin.cons b p.2))
  have hw (t : Fin n) : ∀ p, (wP t p).toReal = probVec μ (fun ω ↦ g t (fun s ↦ Z s.1 ω)) p :=
    fun ⟨h, fut⟩ ↦ by
      change (∑ b : AZ, jointPMF P (t.1 + (l + 1)) (eL t.1 ((h, fut), b))).toReal = _
      rw [ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, probVec_apply]
      simp_rw [map_jointPMF_toReal_eq_probVec hZ (Q := P) hLaw (by omega : t.1 + (l + 1) ≤ n + l),
        probVec_apply]
      have hcell (b : AZ) : {ω | (fun i : Fin (t.1 + (l + 1)) ↦ Z (Fin.castLE (by omega) i) ω) =
            eL t.1 ((h, fut), b)} =
          {ω | Z (Fin.castAdd l t) ω = b ∧ g t (fun s ↦ Z s.1 ω) = (h, fut)} := by
        ext ω; simp only [Set.mem_ofPred_eq, ← (eL t.1).symm_apply_eq]
        rw [show (eL t.1).symm (fun i ↦ Z (Fin.castLE (by omega) i) ω) =
            (g t (fun s ↦ Z s.1 ω), Z (Fin.castAdd l t) ω) from
          Prod.ext (Prod.ext rfl <| funext fun j ↦ congrArg (Z · ω) <| Fin.ext <| by dsimp; omega)
            rfl, Prod.ext_iff, and_comm]
      simp_rw [hcell]; symm
      rw [show {ω | g t (fun s ↦ Z s.1 ω) = (h, fut)} = ⋃ b ∈ (Finset.univ : Finset AZ),
          {ω | Z (Fin.castAdd l t) ω = b ∧ g t (fun s ↦ Z s.1 ω) = (h, fut)} by ext; simp]
      exact measureReal_biUnion_finset₀ (Set.PairwiseDisjoint.aedisjoint fun _ _ _ _ hb ↦
          Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hb (h₁.1.symm.trans h₂.1))
        fun b _ ↦ ((hZ _).nullMeasurable (measurableSet_singleton b)).inter
          ((hGt t).nullMeasurable (measurableSet_singleton (h, fut)))
  rw [← hPm] at hkl ⊢
  refine (excess_sum_le hn (mul_nonneg (channelConstC1_nonneg M) (lossMax_nonneg hΛ))
    (H := fun t ↦ (Fin t.1 → AZ) × (Fin l → AZ)) _ wP
    (fun t ↦ by simp_rw [hw t]; exact sum_probVec_eq_one (hGt t))
    (fun t p ↦ lookaheadCondPMF P t.1 l p.1 p.2) (fun t p ↦ lookaheadCondPMF Q t.1 l p.1 p.2)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (l + 1)) hkl)
    (by simpa only [Fintype.sum_prod_type] using sum_lookahead_klDiv_le P Q n l)
    fun t ↦ ?_).trans_eq (by
      rw [← mul_assoc]; congr 1; congr 1; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]; ring)
  let recL (z : AZ) (p : (Fin t.1 → AZ) × (Fin l → AZ)) (k : Fin (t.1 + l + 1)) : AZ :=
    if hk : k.1 < t.1 then p.1 ⟨k.1, hk⟩
    else if hk0 : k.1 = t.1 then z else p.2 ⟨k.1 - (t.1 + 1), by omega⟩
  simp_rw [spaLookaheadFilter_def, optLookaheadFilter_def,
    show (⟨t.1, by omega⟩ : Fin (n + l)) = Fin.castAdd l t from Fin.ext rfl]
  refine (step_channelBayes_excess_le (M := M) hΛ X Z (Fin.castAdd l t) (g t)
    (AEMeasurable.of_eval fun i : Fin (t.1 + l + 1) ↦ hZ ⟨i.1, by omega⟩)
    (fun w ↦ (fun i ↦ w ⟨i.1, by omega⟩, fun j ↦ w ⟨t.1 + 1 + j.1, by omega⟩))
    (fun w ↦ w ⟨t.1, by omega⟩) recL (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun ω ↦ funext fun k ↦ by
      dsimp [recL, g]; split_ifs with hk hk0 <;> congr 1 <;> ext <;> dsimp <;> omega)
    (qCond := fun p a ↦ (lookaheadCondPMF Q t.1 l p.1 p.2 a).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun ⟨h, fut⟩ _ ↦ ?_
  have hw_eq : (wP t (h, fut)).toReal = μ.real {ω | g t (fun s ↦ Z s.1 ω) = (h, fut)} := by
    rw [hw t (h, fut), probVec_apply]
  rw [← hw_eq]; rcases eq_or_ne (wP t (h, fut)).toReal 0 with hh0 | hh; · simp [hh0]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lookaheadCondPMF_toReal_eq_condProbVec hZ hLaw t.1 l (by omega) h fut
    (by rw [hw_eq] at hh; simpa [g, Prod.ext_iff, funext_iff] using hh) a]; rfl

/-! ### 4. Individual-sequence corollary and mutual-information upper bounds -/

private lemma opt_ae_const_nonpos {γ : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (hΛ0 : ∀ x, ∃ xHat, Λ x xHat = 0) {U : Ω → AX}
    (hU : AEMeasurable U μ) (x₀ : AX) (hae : ∀ᵐ ω ∂μ, U ω = x₀) {W : Ω → γ}
    (hW : AEMeasurable W μ) : ∫ ω, Λ (U ω) (bayesEstimator Λ (condProbVec μ U W (W ω))) ∂μ ≤ 0 := by
  obtain ⟨xHat₀, hx₀⟩ := hΛ0 x₀
  refine (integral_bayesEstimator_condProbVec_le (Λ := Λ) hU hW (fun _ ↦ xHat₀)).trans_eq ?_
  rw [integral_congr_ae (hae.mono fun ω hω ↦ (congrArg (Λ · xHat₀) hω).trans hx₀), integral_zero]

/-- Individual-sequence causal loss bound: when every input `x : AX` admits a zero-loss action
`Λ x xHat = 0`, normalized expected loss of `spaCausalFilter` against deterministic sequence
`xSeq` is at most
`√2 * channelConstC1 M * lossMax Λ * √((n : ℝ)⁻¹ * D(P_{Z^n|x^n} ‖ Q_{Z^n}))`. -/
theorem individual_seq_causal_loss_le {n : ℕ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    (hΛ0 : ∀ x : AX, ∃ xHat : AHat, Λ x xHat = 0) (xSeq : Fin n → AX)
    {Z : Fin n → Ω → AZ} [hDMC : IsDMCSeq μ M (fun t _ ↦ xSeq t) Z]
    (Q : SequentialProbAssignment AZ) (hn : 0 < n)
    (hkl : klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure ≠ ⊤) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, Λ (xSeq t) (spaCausalFilter Λ M Q t.1
          (fun i : Fin (t.1 + 1) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ ≤
      Real.sqrt 2 * channelConstC1 M * lossMax Λ * Real.sqrt ((n : ℝ)⁻¹ *
        (klDiv (μ.map fun ω i ↦ Z i ω) (jointPMF Q n).toMeasure).toReal) := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)).trans
    (causal_excess_loss_le (M := M) (X := fun t _ ↦ xSeq t) hΛ Q hn hkl)
  have h0 := opt_ae_const_nonpos (μ := μ) hΛ0 (U := fun _ ↦ xSeq t) aemeasurable_const (xSeq t)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
    (AEMeasurable.of_eval fun i : Fin (t.1 + 1) ↦ hDMC.aemeasurable_Z ⟨i.1, by omega⟩)
  simp_rw [optCausalFilter_def]; linarith
omit [IsInvertibleChannel M] in
private lemma opt_le_mi {n N : ℕ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    (hΛ0 : ∀ x : AX, ∃ xHat : AHat, Λ x xHat = 0) {X : Fin N → Ω → AX} {Z : Fin N → Ω → AZ}
    [hDMC : IsDMCSeq μ M X Z] (idx : Fin n → Fin N) {winLen : Fin n → ℕ}
    (winIdx : ∀ t : Fin n, Fin (winLen t) → Fin N)
    (spaEst : ∀ t : Fin n, (Fin (winLen t) → AZ) → AHat) {c : ℝ} (hc : 0 ≤ c)
    (hexcess : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] [IsDMCSeq ν M X Z],
      klDiv (ν.map fun ω i ↦ Z i ω) (μ.map fun ω i ↦ Z i ω) ≠ ⊤ →
      (n : ℝ)⁻¹ * ∑ t : Fin n, (∫ ω, Λ (X (idx t) ω) (spaEst t (fun i ↦ Z (winIdx t i) ω)) ∂ν -
          ∫ ω, Λ (X (idx t) ω) (bayesEstimator Λ (condProbVec ν (X (idx t))
            (fun ω i ↦ Z (winIdx t i) ω) (fun i ↦ Z (winIdx t i) ω))) ∂ν) ≤
        Real.sqrt 2 * channelConstC1 M * lossMax Λ *
          Real.sqrt (c * (klDiv (ν.map fun ω i ↦ Z i ω) (μ.map fun ω i ↦ Z i ω)).toReal)) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, Λ (X (idx t) ω) (bayesEstimator Λ (condProbVec μ (X (idx t))
        (fun ω i ↦ Z (winIdx t i) ω) (fun i ↦ Z (winIdx t i) ω))) ∂μ ≤
      Real.sqrt 2 * channelConstC1 M * lossMax Λ *
        Real.sqrt (c * (mutualInfoRV (fun ω t ↦ X (idx t) ω) (fun ω i ↦ Z i ω) μ).toReal) := by
  classical
  let XVec : Ω → Fin n → AX := fun ω t ↦ X (idx t) ω; let ZVec : Ω → Fin N → AZ := fun ω i ↦ Z i ω
  have hXV := AEMeasurable.of_eval fun t ↦ hDMC.aemeasurable_X (idx t)
  have hZV := AEMeasurable.of_eval hDMC.aemeasurable_Z
  obtain ⟨hMI_nt, hMI_eq⟩ := mutualInfoRV_eq_sum hXV hZV
  have hMX (xSeq : Fin n → AX) : (μ.map XVec) {xSeq} = μ {ω | XVec ω = xSeq} := by
    rw [Measure.map_apply_of_aemeasurable hXV (measurableSet_singleton xSeq)]; congr 1
  let κ (xSeq : Fin n → AX) : Measure (Fin N → AZ) :=
    if μ {ω | XVec ω = xSeq} = 0 then μ.map ZVec else (μ[|{ω | XVec ω = xSeq}]).map ZVec
  refine ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
        integral_bayesEstimator_condProbVec_le (Λ := Λ) (hDMC.aemeasurable_X (idx t))
          (AEMeasurable.of_eval fun i ↦ hDMC.aemeasurable_Z (winIdx t i)) (spaEst t))
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
    (c := ∑ xSeq : Fin n → AX, ((μ.map XVec) {xSeq}).toReal * ((n : ℝ)⁻¹ * ∑ t : Fin n,
      ∫ ω, Λ (X (idx t) ω) (spaEst t (fun i ↦ Z (winIdx t i) ω)) ∂(μ[|{ω | XVec ω = xSeq}])))
    ?_).trans ((wsqrt_le (fun xSeq ↦ (μ.map XVec) {xSeq}) (fun xSeq ↦ klDiv (κ xSeq) (μ.map ZVec)) _
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (channelConstC1_nonneg M)) (lossMax_nonneg hΛ))
      hc hMI_nt (le_of_eq hMI_eq.symm) fun xSeq hx_pos hkl_x ↦ ?_).trans_eq ?_)
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_eq_sum_cond_fiber hXV (integrable_comp_of_aemeasurable (hXV.prodMk hZV)
      fun p ↦ Λ (p.1 t) (spaEst t fun i ↦ p.2 (winIdx t i))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun xSeq _ ↦ by rw [hMX xSeq, probVec_apply, Measure.real]; ring
  · have hx0 : μ {ω | XVec ω = xSeq} ≠ 0 := by rwa [hMX xSeq] at hx_pos
    let μx := μ[|{ω | XVec ω = xSeq}]; have := ProbabilityTheory.cond_isProbabilityMeasure hx0
    have hDx : IsDMCSeq μx M X Z := cond_fn_isDMCSeq (fun x t ↦ x (idx t)) xSeq
    have hae := ae_cond_eq hXV xSeq
    rw [show κ xSeq = μx.map ZVec from ite_eq_right hx0] at hkl_x ⊢
    have h0 (t : Fin n) := opt_ae_const_nonpos (μ := μx) hΛ0 (hDx.aemeasurable_X (idx t)) (xSeq t)
      (hae.mono fun _ hω ↦ congrFun hω t)
      (AEMeasurable.of_eval fun i ↦ hDx.aemeasurable_Z (winIdx t i))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by linarith [h0 t])
      (by positivity)).trans (hexcess μx hkl_x)
  · have h1 : (∑ xSeq : Fin n → AX, ((μ.map XVec) {xSeq}).toReal) = 1 := by
      simpa [hMX, probVec_apply, Measure.real] using sum_probVec_eq_one hXV
    rw [h1, Real.sqrt_one, mul_one]

/-- Causal optimal-loss mutual information upper bound: when every input `x : AX` admits a
zero-loss action, normalized Bayes-optimal causal risk is at most
`√2 * channelConstC1 M * lossMax Λ * √((n : ℝ)⁻¹ * I(X^n ; Z^n))`. -/
theorem opt_causal_loss_le_mutualInfo {n : ℕ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    (hΛ0 : ∀ x : AX, ∃ xHat : AHat, Λ x xHat = 0) {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ}
    [hDMC : IsDMCSeq μ M X Z] (hn : 0 < n) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, Λ (X t ω) (optCausalFilter μ Λ X Z t
          (fun i : Fin (t.1 + 1) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ ≤
      Real.sqrt 2 * channelConstC1 M * lossMax Λ *
        Real.sqrt ((n : ℝ)⁻¹ * (mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Z i ω) μ).toReal) := by
  have : Nonempty AZ := nonempty_of_prob (μ := μ) hn Z; simp_rw [optCausalFilter_def]
  let PZ := trueSeqSPA μ Z; have hPZ := trueSeqSPA_toMeasure hDMC.aemeasurable_Z
  exact opt_le_mi (μ := μ) (M := M) hΛ hΛ0 id (fun t (i : Fin (t.1 + 1)) ↦ ⟨i.1, by omega⟩)
    (fun t ↦ spaCausalFilter Λ M PZ t.1) (by positivity) fun ν _ _ hkl ↦ by
      rw [← hPZ] at hkl ⊢; simpa only [id_eq, optCausalFilter_def] using
        causal_excess_loss_le (μ := ν) (M := M) (X := X) hΛ PZ hn hkl

/-- Delayed optimal-loss mutual information upper bound (`1 ≤ d`): when every input admits a
zero-loss action, normalized Bayes-optimal delayed risk is at most
`√2 * channelConstC1 M * lossMax Λ * √((d / n) * I(X^n ; Z^n))`. -/
theorem opt_delay_loss_le_mutualInfo {n : ℕ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    (hΛ0 : ∀ x : AX, ∃ xHat : AHat, Λ x xHat = 0) {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ}
    [hDMC : IsDMCSeq μ M X Z] (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, Λ (X t ω) (optDelayFilter μ Λ X Z d t
          (fun i : Fin ((t.1 + 1) - d) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ ≤
      Real.sqrt 2 * channelConstC1 M * lossMax Λ * Real.sqrt ((d : ℝ) / (n : ℝ) *
        (mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Z i ω) μ).toReal) := by
  have : Nonempty AZ := nonempty_of_prob (μ := μ) hn Z; simp_rw [optDelayFilter_def]
  let PZ := trueSeqSPA μ Z; have hPZ := trueSeqSPA_toMeasure hDMC.aemeasurable_Z
  exact opt_le_mi (μ := μ) (M := M) hΛ hΛ0 id
    (fun t (i : Fin ((t.1 + 1) - d)) ↦ ⟨i.1, by have := t.2; omega⟩)
    (fun t ↦ spaDelayFilter Λ M PZ d t.1) (by positivity) fun ν _ _ hkl ↦ by
      rw [← hPZ] at hkl ⊢; simpa only [id_eq, optDelayFilter_def] using
        (delay_excess_loss_le (μ := ν) (M := M) (X := X) hΛ PZ hn hd hkl).trans_eq (by ring)

/-- Lookahead optimal-loss mutual information upper bound (`l ≥ 0`): when every input admits a
zero-loss action, normalized Bayes-optimal lookahead risk is at most
`√2 * channelConstC1 M * lossMax Λ * √(((l + 1) / n) * I(X^n ; Z^{n+l}))`. -/
theorem opt_lookahead_loss_le_mutualInfo {n l : ℕ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat)
    (hΛ0 : ∀ x : AX, ∃ xHat : AHat, Λ x xHat = 0) {X : Fin (n + l) → Ω → AX}
    {Z : Fin (n + l) → Ω → AZ} [hDMC : IsDMCSeq μ M X Z] (hn : 0 < n) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, ∫ ω, Λ (X (Fin.castAdd l t) ω) (optLookaheadFilter μ Λ X Z t.1 l
          (by omega) (fun i : Fin (t.1 + l + 1) ↦ Z ⟨i.1, by omega⟩ ω)) ∂μ ≤
      Real.sqrt 2 * channelConstC1 M * lossMax Λ * Real.sqrt (((l + 1 : ℕ) : ℝ) / (n : ℝ) *
        (mutualInfoRV (fun ω (t : Fin n) ↦ X (Fin.castAdd l t) ω) (fun ω i ↦ Z i ω) μ).toReal) := by
  have : Nonempty AZ := nonempty_of_prob (μ := μ) (by omega) Z
  let PZ := trueSeqSPA μ Z; have hPZ := trueSeqSPA_toMeasure hDMC.aemeasurable_Z
  have hcast (t : Fin n) : (⟨t.1, by omega⟩ : Fin (n + l)) = Fin.castAdd l t := Fin.ext rfl
  simp_rw [optLookaheadFilter_def, hcast]; exact opt_le_mi (μ := μ) (M := M) hΛ hΛ0 (Fin.castAdd l)
    (fun t (i : Fin (t.1 + l + 1)) ↦ ⟨i.1, by have := t.2; omega⟩)
    (fun t ↦ spaLookaheadFilter Λ M PZ t.1 l) (by positivity) fun ν _ _ hkl ↦ by
      rw [← hPZ] at hkl ⊢; simpa only [optLookaheadFilter_def, hcast] using
        lookahead_excess_loss_le (μ := ν) (M := M) (X := X) hΛ PZ hn hkl
end FilteringBounds
end Papers.arxiv_2501_10609
