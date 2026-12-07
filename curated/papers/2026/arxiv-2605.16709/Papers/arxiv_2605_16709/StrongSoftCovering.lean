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

public import Papers.arxiv_2605_16709.TypicalityDecoding

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strong Soft-Covering Concentration for Watermarking Codebook Bins

Formalization of the conditional likelihood-ratio threshold concentration and Cuff-style
doubly-exponential concentration for the key-averaged watermarking output distribution `binAvgPMF`
around `baseJointPMF` (`appendix.tex`, Section A, lines 29–67). All results in this module are
proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

/-! ### 1. Private `PMF.pi`, measure, and variance helpers -/

section Helpers

private lemma piSplit_hetero_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} (μ : ι → PMF α) (i₀ : ι) (a : α) (rest : {k // k ≠ i₀} → α) :
    (PMF.pi μ ((Equiv.piSplitAt i₀ (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ i₀ a).toReal * (PMF.pi (fun k : {k // k ≠ i₀} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    show eqv (a, rest) i₀ = a by simp [eqv]]
  congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
  let esub : ↥(Finset.univ.erase i₀) ≃ {k : ι // k ≠ i₀} :=
    ⟨fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
      fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  exact congrArg (fun x ↦ (μ k.1 x).toReal) hk

private lemma sum_pi_eval_mul_fintype {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) (g : α → ℝ) (i₀ : ι) :
    (∑ x : ι → α, (PMF.pi μ x).toReal * g (x i₀)) = ∑ a : α, (μ i₀ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i₀ (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i₀} → α),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i₀) = ((μ i₀ a).toReal * g a) *
        (PMF.pi (fun k : {k : ι // k ≠ i₀} ↦ μ k.1) rest).toReal := fun a rest ↦ by
    rw [show eqv (a, rest) i₀ = a by simp [eqv], piSplit_hetero_toReal μ i₀ a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k : ι // k ≠ i₀} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_prod_mul_fintype {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) {i₁ i₂ : ι} (hne : i₂ ≠ i₁) (f g : α → ℝ) :
    (∑ x : ι → α, (PMF.pi μ x).toReal * (f (x i₁) * g (x i₂))) =
      (∑ a : α, (μ i₁ a).toReal * f a) * (∑ b : α, (μ i₂ b).toReal * g b) := by
  let eqv1 := (Equiv.piSplitAt i₁ (fun _ ↦ α)).symm
  let j₀ : {k : ι // k ≠ i₁} := ⟨i₂, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {k : ι // k ≠ i₁} → α),
      (PMF.pi μ (eqv1 (a, rest))).toReal * (f (eqv1 (a, rest) i₁) * g (eqv1 (a, rest) i₂)) =
        ((μ i₁ a).toReal * f a) *
          ((PMF.pi (fun k : {k : ι // k ≠ i₁} ↦ μ k.1) rest).toReal * g (rest j₀)) :=
    fun a rest ↦ by
      rw [show eqv1 (a, rest) i₁ = a by simp [eqv1],
        show eqv1 (a, rest) i₂ = rest j₀ by simp [eqv1, j₀, hne],
        piSplit_hetero_toReal μ i₁ a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum,
    sum_pi_eval_mul_fintype (fun k : {k : ι // k ≠ i₁} ↦ μ k.1) g j₀, ← Finset.sum_mul]
  dsimp [j₀]

private lemma sq_sum_pi_sub_mean_le {κ α : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype α] (μ : PMF α) (Y : α → ℝ) {C : ℝ} (h0 : ∀ a, 0 ≤ Y a) (hC : ∀ a, Y a ≤ C) :
    let m := ∑ a : α, (μ a).toReal * Y a
    (∑ bs : κ → α, (PMF.pi (fun _ : κ ↦ μ) bs).toReal *
      ((∑ k : κ, Y (bs k)) / (Fintype.card κ : ℝ) - m) ^ 2) ≤
      ((Fintype.card κ : ℝ))⁻¹ * C * m := by
  intro m
  let h : α → ℝ := fun a ↦ Y a - m
  have hm0 : ∑ a : α, (μ a).toReal * h a = 0 := by
    simp_rw [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
    exact sub_self m
  have hK : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∀ bs : κ → α,
      ((∑ k : κ, Y (bs k)) / (Fintype.card κ : ℝ) - m) ^ 2 =
        ((Fintype.card κ : ℝ))⁻¹ ^ 2 * ∑ k₁ : κ, ∑ k₂ : κ, h (bs k₁) * h (bs k₂) := by
    intro bs
    rw [show (∑ k : κ, Y (bs k)) / (Fintype.card κ : ℝ) - m =
        ((Fintype.card κ : ℝ))⁻¹ * ∑ k : κ, h (bs k) by
      dsimp [h]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hK]]
    rw [mul_pow, sq (∑ k, h (bs k)), Finset.sum_mul_sum]
  rw [show (∑ bs : κ → α, (PMF.pi (fun _ : κ ↦ μ) bs).toReal *
      ((∑ k : κ, Y (bs k)) / (Fintype.card κ : ℝ) - m) ^ 2) =
      ((Fintype.card κ : ℝ))⁻¹ ^ 2 * ∑ k₁ : κ, ∑ bs : κ → α, ∑ k₂ : κ,
        (PMF.pi (fun _ : κ ↦ μ) bs).toReal * (h (bs k₁) * h (bs k₂)) by
    simp_rw [hexp, mul_left_comm (PMF.pi _ _).toReal (((Fintype.card κ : ℝ))⁻¹ ^ 2),
      ← Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_comm]
  have hdiag : ∀ k₁ : κ, (∑ bs : κ → α, ∑ k₂ : κ, (PMF.pi (fun _ : κ ↦ μ) bs).toReal *
      (h (bs k₁) * h (bs k₂))) = ∑ a : α, (μ a).toReal * h a ^ 2 := fun k₁ ↦ by
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ ?_) (by simp)).trans ?_
    · rw [sum_pi_pair_prod_mul_fintype (fun _ ↦ μ) hne h h, hm0, mul_zero]
    · simp_rw [← sq]; exact sum_pi_eval_mul_fintype (fun _ ↦ μ) (fun a ↦ h a ^ 2) k₁
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, sq ((Fintype.card κ : ℝ))⁻¹,
    show ((Fintype.card κ : ℝ))⁻¹ * ((Fintype.card κ : ℝ))⁻¹ * (Fintype.card κ : ℝ) =
      ((Fintype.card κ : ℝ))⁻¹ by field_simp [hK], mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hvar : ∑ a : α, (μ a).toReal * h a ^ 2 = (∑ a : α, (μ a).toReal * Y a ^ 2) - m ^ 2 := by
    simp_rw [h, sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ a : α, (μ a).toReal * (2 * Y a * m) = 2 * m ^ 2 := by
      simp_rw [show ∀ a, (μ a).toReal * (2 * Y a * m) = (2 * m) * ((μ a).toReal * Y a) by
        intro a; ring, ← Finset.mul_sum]; dsimp [m]; ring
    have h3 : ∑ a : α, (μ a).toReal * m ^ 2 = m ^ 2 := by
      rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
    rw [h2, h3]; ring
  have hle : ∑ a : α, (μ a).toReal * Y a ^ 2 ≤ C * m := by
    rw [show C * m = ∑ a : α, C * ((μ a).toReal * Y a) by rw [← Finset.mul_sum]]
    exact Finset.sum_le_sum fun a _ ↦ by
      rw [mul_left_comm, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hC a) (h0 a)) ENNReal.toReal_nonneg
  linarith [sq_nonneg m]

private lemma toMeasure_pmfPi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    [∀ i, MeasurableSpace (α i)] (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi (fun i ↦ (p i).toMeasure) := by
  classical
  let _ := fun i ↦ Fintype.ofFinite (α i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [PMF.toMeasure_apply _ (MeasurableSet.univ_pi hs), tsum_fintype]
  have hpoint : ∀ x : ∀ i, α i,
      (Set.univ.pi s).indicator (PMF.pi p) x = ∏ i : ι, (s i).indicator (p i) (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, PMF.pi_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hpoint, ← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [PMF.toMeasure_apply _ (hs i), tsum_fintype]

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

private lemma memLp_of_finite_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (p : ℝ≥0∞) :
    MemLp f p μ := by
  let _ := Fintype.ofFinite α
  exact MemLp.of_bound (measurable_of_finite_singleton f).aestronglyMeasurable (∑ a : α, |f a|)
    (ae_of_all _ fun a ↦ by
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (fun b _ ↦ abs_nonneg (f b)) (Finset.mem_univ a))

private lemma integral_pi_eval {ι α : Type*} [Fintype ι] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν]
    (i : ι) (g : α → ℝ) :
    ∫ c : ι → α, g (c i) ∂Measure.pi (fun _ ↦ ν) = ∫ a : α, g a ∂ν := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite_singleton g).aestronglyMeasurable,
    (measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq]

private lemma pmf_toMeasure_real_pred {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    μ.toMeasure.real {a | P a} = ∑ a : α, if P a then (μ a).toReal else 0 := by
  rw [measureReal_def, PMF.toMeasure_apply _ ({a | P a}).toFinite.measurableSet, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by by_cases h : P a <;> simp [h, μ.apply_ne_top a]]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : P a <;> simp [h]

private lemma sq_sum_pmf_abs_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    (∑ a : α, (μ a).toReal * |f a|) ^ 2 ≤ ∑ a : α, (μ a).toReal * f a ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a ↦ Real.sqrt (μ a).toReal) (fun a ↦ Real.sqrt (μ a).toReal * |f a|)
  simp_rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg, mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg, μ.sum_toReal_eq_one, one_mul, sq_abs] at hcs
  exact hcs

private lemma tendsto_exp_neg_mul_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * n)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp <| by
    simp_rw [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

end Helpers

/-! ### 2. Conditional likelihood-ratio threshold and strong `binAvgPMF` concentration -/

section StrongSoftCovering

/-- Conditional upper likelihood-ratio threshold set (`S^n × U^n × X^n`). -/
def condThresholdSet {U S X : Type*} (n : ℕ) (pXGivenS : DiscreteChannel S X)
    (W_XUS : DiscreteChannel (U × S) X) (t : ℝ) :
    Set ((Fin n → S) × (Fin n → U) × (Fin n → X)) :=
  {z | (2 : ℝ) ^ t * (dmcExtend n pXGivenS z.1 z.2.2).toReal <
    (dmcExtend n W_XUS (fun i ↦ (z.2.1 i, z.1 i)) z.2.2).toReal}

/-- Definitional unfolding of `condThresholdSet`. -/
lemma condThresholdSet_def {U S X : Type*} (n : ℕ) (pXGivenS : DiscreteChannel S X)
    (W_XUS : DiscreteChannel (U × S) X) (t : ℝ) :
    condThresholdSet (U := U) n pXGivenS W_XUS t =
      {z | (2 : ℝ) ^ t * (dmcExtend n pXGivenS z.1 z.2.2).toReal <
        (dmcExtend n W_XUS (fun i ↦ (z.2.1 i, z.1 i)) z.2.2).toReal} := by rfl

private lemma map_toReal_eq_sum {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (p : PMF Ω) (f : Ω → α) (a : α) :
    ((p.map f) a).toReal = ∑ w : Ω, if f w = a then (p w).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun w _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun w _ ↦ by
    by_cases h : f w = a
    · simp [h]
    · simp [h, Ne.symm h]

private lemma map_negMulLog_sum {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (f : Ω → α) :
    (∑ a : α, Real.negMulLog ((p.map f) a).toReal) =
      ∑ w : Ω, -(p w).toReal * Real.log ((p.map f) (f w)).toReal := by
  classical
  calc ∑ a : α, Real.negMulLog ((p.map f) a).toReal
      = ∑ a : α, -((p.map f) a).toReal * Real.log ((p.map f) a).toReal :=
          Finset.sum_congr rfl fun a _ ↦ by dsimp only [Real.negMulLog]
    _ = ∑ a : α, -(∑ w : Ω, if f w = a then (p w).toReal else 0) *
          Real.log ((p.map f) a).toReal :=
          Finset.sum_congr rfl fun a _ ↦ by congr 2; exact map_toReal_eq_sum p f a
    _ = ∑ a : α, ∑ w : Ω,
          if f w = a then -(p w).toReal * Real.log ((p.map f) a).toReal else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
    _ = ∑ w : Ω, ∑ a : α,
          (if f w = a then -(p w).toReal * Real.log ((p.map f) a).toReal else 0) :=
          Finset.sum_comm
    _ = ∑ w : Ω, -(p w).toReal * Real.log ((p.map f) (f w)).toReal :=
          Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_ite_eq Finset.univ (f w)]; simp

private lemma sum_singleLetter_condLogRatio_eq_miUXGivenS {U S X : Type*} [Fintype U] [Fintype S]
    [Fintype X] (pS : PMF S) (pXGivenS : DiscreteChannel S X) (pUGivenS : DiscreteChannel S U)
    (W_XUS : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W_XUS) :
    let p := singleLetterJointPMF pS pUGivenS W_XUS
    (∑ w : U × X × S, (p w).toReal *
      (if p w = 0 then 0 else Real.logb 2 ((W_XUS (w.1, w.2.2) w.2.1).toReal /
        (pXGivenS w.2.2 w.2.1).toReal))) = miUXGivenS p := by
  classical
  intro p
  let pUS := p.map (fun z ↦ (z.1, z.2.2))
  let pXS := p.map (fun z ↦ (z.2.1, z.2.2))
  have hpUS_eq : ∀ u s, (pUS (u, s)).toReal = (pS s).toReal * (pUGivenS s u).toReal := fun u s ↦ by
    have h1 : pUS (u, s) = pS s * pUGivenS s u := by
      rw [show pUS = (channelJointPMF pS pUGivenS).map Prod.swap from
        map_fst_snd_snd_singleLetterJointPMF pS pUGivenS W_XUS,
        PMF.map_apply, tsum_eq_single (s, u) (fun ⟨s', u'⟩ hne ↦ by
          have : (u, s) ≠ (u', s') := fun h ↦ hne (by cases h; rfl)
          simp [this])]
      simp [channelJointPMF_apply]
    rw [h1, ENNReal.toReal_mul]
  have hpXS_eq : ∀ x s, (pXS (x, s)).toReal = (pS s).toReal * (pXGivenS s x).toReal := fun x s ↦ by
    have h1 : pXS (x, s) = pS s * pXGivenS s x := by
      have hm := congrArg (fun q : PMF (S × X) ↦ q (s, x)) (isCovertSingleLetter_iff_map.mp hcov)
      rw [PMF.map_apply, channelJointPMF_apply] at hm
      rw [← hm, PMF.map_apply]
      exact tsum_congr fun ⟨u, x', s'⟩ ↦ by
        have hiff : (x, s) = (x', s') ↔ (s, x) = (s', x') := by
          rw [Prod.ext_iff, Prod.ext_iff, and_comm]
        simp only [p, singleLetterJointPMF_apply, hiff]
    rw [h1, ENNReal.toReal_mul]
  have hUS_sum := map_negMulLog_sum p (fun z : U × X × S ↦ (z.1, z.2.2))
  have hXS_sum := map_negMulLog_sum p (fun z : U × X × S ↦ (z.2.1, z.2.2))
  have hS_sum := map_negMulLog_sum p (fun z : U × X × S ↦ z.2.2)
  have hS_map : p.map (fun z : U × X × S ↦ z.2.2) = pS := map_snd_snd_singleLetterJointPMF _ _ _
  have hp_sum : (∑ w : U × X × S, Real.negMulLog (p w).toReal) =
      ∑ w : U × X × S, -(p w).toReal * Real.log (p w).toReal :=
    Finset.sum_congr rfl fun w _ ↦ by dsimp only [Real.negMulLog]
  rw [miUXGivenS_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
    pmfEntropyBase_def]
  have hrhs : (∑ z : U × S, Real.negMulLog ((p.map fun z ↦ (z.1, z.2.2)) z).toReal) /
      Real.log (2 : ℕ) +
      (∑ z : X × S, Real.negMulLog ((p.map fun z ↦ (z.2.1, z.2.2)) z).toReal) /
      Real.log (2 : ℕ) -
      (∑ z : S, Real.negMulLog ((p.map fun z ↦ z.2.2) z).toReal) / Real.log (2 : ℕ) -
      (∑ z : U × X × S, Real.negMulLog (p z).toReal) / Real.log (2 : ℕ) =
      ((∑ w : U × X × S, -(p w).toReal * Real.log (pUS (w.1, w.2.2)).toReal) +
        (∑ w : U × X × S, -(p w).toReal * Real.log (pXS (w.2.1, w.2.2)).toReal) -
        (∑ w : U × X × S, -(p w).toReal * Real.log (pS w.2.2).toReal) -
        (∑ w : U × X × S, -(p w).toReal * Real.log (p w).toReal)) / Real.log 2 := by
    rw [Nat.cast_ofNat, ← hUS_sum, ← hXS_sum, hS_sum, hS_map, ← hp_sum]; ring
  rw [hrhs]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ⟨u, x, s⟩ _ ↦ ?_
  by_cases hp0 : p (u, x, s) = 0
  · simp [hp0]
  · have hp_pos : 0 < (pS s).toReal * (pUGivenS s u).toReal * (W_XUS (u, s) x).toReal := by
      rw [← toReal_singleLetterJointPMF_apply]
      exact ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)
    have hps_pos : 0 < (pS s).toReal := pos_of_mul_pos_left
      (pos_of_mul_pos_left hp_pos ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have hpu_pos : 0 < (pUGivenS s u).toReal := pos_of_mul_pos_right
      (pos_of_mul_pos_left hp_pos ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have hwx_pos : 0 < (W_XUS (u, s) x).toReal := pos_of_mul_pos_right hp_pos
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hpxs_pos : 0 < (pXGivenS s x).toReal := by
      have hle : (p (u, x, s)).toReal ≤ (pS s).toReal * (pXGivenS s x).toReal := by
        rw [← hpXS_eq, map_toReal_eq_sum]
        have hle' := Finset.single_le_sum (f := fun w : U × X × S ↦
            if (w.2.1, w.2.2) = (x, s) then (p w).toReal else 0)
          (fun w _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ (u, x, s))
        simpa only [↓reduceIte] using hle'
      exact pos_of_mul_pos_right ((ENNReal.toReal_pos hp0 (PMF.apply_ne_top _ _)).trans_le hle)
        ENNReal.toReal_nonneg
    rw [ite_eq_right_iff.mpr (fun h ↦ (hp0 h).elim), hpUS_eq, hpXS_eq,
      toReal_singleLetterJointPMF_apply, Real.log_mul hps_pos.ne' hpu_pos.ne',
      Real.log_mul hps_pos.ne' hpxs_pos.ne',
      Real.log_mul (mul_pos hps_pos hpu_pos).ne' hwx_pos.ne', Real.log_mul hps_pos.ne' hpu_pos.ne',
      Real.logb, Real.log_div hwx_pos.ne' hpxs_pos.ne']
    ring

private lemma condThreshold_prob_le_exp {U S X : Type*} [Fintype U] [Fintype S] [Fintype X]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) (pUGivenS : DiscreteChannel S U)
    (W_XUS : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W_XUS)
    {γ : ℝ} (hγ : miUXGivenS (singleLetterJointPMF pS pUGivenS W_XUS) < γ) :
    ∃ c > 0, ∀ n : ℕ,
      (∑ w : Fin n → U × X × S,
        ({w : Fin n → U × X × S |
          (fun i ↦ (w i).2.2, fun i ↦ (w i).1, fun i ↦ (w i).2.1) ∈
            condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
          (fun w ↦ (PMF.pi (fun _ : Fin n ↦ singleLetterJointPMF pS pUGivenS W_XUS) w).toReal)
          w) ≤ Real.exp (-c * n) := by
  classical
  let p := singleLetterJointPMF pS pUGivenS W_XUS
  let g : U × X × S → ℝ := fun w ↦ if p w = 0 then 0 else
    Real.logb 2 ((W_XUS (w.1, w.2.2) w.2.1).toReal / (pXGivenS w.2.2 w.2.1).toReal)
  let B : ℝ := max 1 (∑ v : U × X × S, 2 * |g v|)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := γ - miUXGivenS p
  have hδ_pos : 0 < δ := sub_pos.mpr hγ
  refine ⟨2 * δ ^ 2 / B ^ 2, by positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans_eq (PMF.pi fun _ : Fin 0 ↦ p).sum_toReal_eq_one
    exact Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) _
  · let _ : MeasurableSpace (U × X × S) := ⊤
    have _ : MeasurableSingletonClass (U × X × S) := ⟨fun _ ↦ trivial⟩
    let pₙ := PMF.pi fun _ : Fin n ↦ p
    let f : (Fin n → U × X × S) → ℝ := fun w ↦ ∑ i : Fin n, g (w i)
    have hf_int : (∫ w, f w ∂Measure.pi (fun _ : Fin n ↦ p.toMeasure)) =
        (n : ℝ) * miUXGivenS p := by
      have hint_i : ∀ i : Fin n, ∫ w : Fin n → U × X × S, g (w i)
          ∂Measure.pi (fun _ : Fin n ↦ p.toMeasure) = miUXGivenS p := fun i ↦ by
        rw [integral_pi_eval p.toMeasure i g, PMF.integral_eq_sum]
        simp only [smul_eq_mul]
        exact sum_singleLetter_condLogRatio_eq_miUXGivenS pS pXGivenS pUGivenS W_XUS hcov
      rw [integral_finsetSum _ fun i _ ↦ (memLp_of_finite_singleton _ _ 1).integrable le_rfl]
      simp_rw [hint_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hbd : HasBoundedDifferences f (fun _ : Fin n ↦ B) :=
      hasBoundedDifferences_sum_coord fun _ x y ↦ by
        refine ((abs_sub (g x) (g y)).trans ?_).trans (le_max_right 1 _)
        have hle1 : |g x| ≤ ∑ v, |g v| := Finset.single_le_sum (fun v _ ↦ abs_nonneg (g v))
          (Finset.mem_univ x)
        have hle2 : |g y| ≤ ∑ v, |g v| := Finset.single_le_sum (fun v _ ↦ abs_nonneg (g v))
          (Finset.mem_univ y)
        simp_rw [← Finset.mul_sum]; linarith
    have hmcd := hbd.measureReal_sub_integral_ge_le (fun _ : Fin n ↦ p.toMeasure)
      (measurable_of_finite_singleton f) (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le)
    rw [hf_int, ← toMeasure_pmfPi] at hmcd
    let E : Set (Fin n → U × X × S) := {w | pₙ w ≠ 0 ∧
      (fun i ↦ (w i).2.2, fun i ↦ (w i).1, fun i ↦ (w i).2.1) ∈
        condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}
    have hE_sub : E ⊆ {w | (n : ℝ) * δ ≤ f w - (n : ℝ) * miUXGivenS p} := by
      intro w ⟨hw0, hwmem⟩
      simp only [Set.mem_ofPred_eq, condThresholdSet, dmcExtend_apply, PMF.pi_apply,
        ENNReal.toReal_prod] at hwmem ⊢
      have hp_pos : ∀ i : Fin n, 0 < (p (w i)).toReal := fun i ↦ by
        have hpi : p (w i) ≠ 0 := fun h0 ↦ hw0 (by
          change PMF.pi (fun _ : Fin n ↦ p) w = 0
          rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
        exact ENNReal.toReal_pos hpi (PMF.apply_ne_top _ _)
      have hratio : ∀ i : Fin n, 0 < (W_XUS ((w i).1, (w i).2.2) (w i).2.1).toReal ∧
          0 < (pXGivenS (w i).2.2 (w i).2.1).toReal := fun i ↦ by
        have hwx : 0 < (W_XUS ((w i).1, (w i).2.2) (w i).2.1).toReal := by
          have := hp_pos i; dsimp [p] at this; rw [toReal_singleLetterJointPMF_apply] at this
          exact pos_of_mul_pos_right this (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hpx : 0 < (pXGivenS (w i).2.2 (w i).2.1).toReal := by
          have hcov_i := congrArg ENNReal.toReal
            (isCovertSingleLetter_iff.mp hcov (w i).2.1 (w i).2.2)
          rw [ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
            (PMF.apply_ne_top _ _), ENNReal.toReal_mul] at hcov_i
          have hle : (p (w i)).toReal ≤ (pS (w i).2.2).toReal *
              (pXGivenS (w i).2.2 (w i).2.1).toReal := by
            rw [← hcov_i]
            refine (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
              (Finset.mem_univ (w i).1)).trans_eq' ?_
            exact congrArg ENNReal.toReal
              (singleLetterJointPMF_apply pS pUGivenS W_XUS (w i).1 (w i).2.1 (w i).2.2).symm
          exact pos_of_mul_pos_right ((hp_pos i).trans_le hle) ENNReal.toReal_nonneg
        exact ⟨hwx, hpx⟩
      have hprod_pos : 0 < ∏ i : Fin n, (pXGivenS (w i).2.2 (w i).2.1).toReal :=
        Finset.prod_pos fun i _ ↦ (hratio i).2
      have hdiv_lt : (2 : ℝ) ^ ((n : ℝ) * γ) <
          ∏ i : Fin n, ((W_XUS ((w i).1, (w i).2.2) (w i).2.1).toReal /
            (pXGivenS (w i).2.2 (w i).2.1).toReal) := by
        rw [Finset.prod_div_distrib, lt_div_iff₀ hprod_pos]; exact hwmem
      have hlog : (n : ℝ) * γ < f w := by
        have h2pos : (1 : ℝ) < 2 := by norm_num
        have hlt := Real.logb_lt_logb h2pos (Real.rpow_pos_of_pos (by norm_num) _) hdiv_lt
        rw [Real.logb_rpow (by norm_num) (by norm_num),
          Real.logb_prod Finset.univ _ fun i _ ↦
            div_ne_zero (hratio i).1.ne' (hratio i).2.ne'] at hlt
        refine hlt.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ ((hp_pos i).ne' (by simp [h])).elim]
      dsimp [δ]; linarith
    have hsum_eq : (∑ w : Fin n → U × X × S,
        ({w : Fin n → U × X × S |
          (fun i ↦ (w i).2.2, fun i ↦ (w i).1, fun i ↦ (w i).2.1) ∈
            condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
          (fun w ↦ (pₙ w).toReal) w) = pₙ.toMeasure.real E := by
      rw [pmf_toMeasure_real_pred]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw0 : pₙ w = 0
      · simp [hw0]
      · by_cases hmem : (fun i ↦ (w i).2.2, fun i ↦ (w i).1, fun i ↦ (w i).2.1) ∈
            condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
        · simp [hw0, hmem]
        · simp [hw0, hmem]
    rw [hsum_eq]; refine (measureReal_mono hE_sub).trans (hmcd.trans (Real.exp_le_exp.mpr ?_))
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have heq : -2 * ((n : ℝ) * δ) ^ 2 / ((n : ℝ) * B ^ 2) = -(2 * δ ^ 2 / B ^ 2) * n := by
      field_simp [hn_r.ne', hB_pos.ne']
    exact heq.le

private lemma expected_binPMF_badSet_le_exp {U S X : Type*} [Fintype U] [Fintype S]
    [DecidableEq S] [Fintype X]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (pUGivenS : DiscreteChannel S U) (W_XUS : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W_XUS)
    {R₀ γ : ℝ} (hR₀ : miUS (singleLetterJointPMF pS pUGivenS W_XUS) < R₀)
    (hγ : miUXGivenS (singleLetterJointPMF pS pUGivenS W_XUS) < γ)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)]
    (hJ : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R₀) ≤ (J n : ℝ)) :
    let pU := channelOutputPMF pS pUGivenS
    let W_SU := singleLetterCondS pS pUGivenS
    ∃ c > 0, ∀ᶠ (n : ℕ) in atTop,
      (∑ b : (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
        (binPMF n (J := J n) pU W_SU b).toReal *
          ∑ p : (Fin n → S) × (Fin n → X),
            ({p : (Fin n → S) × (Fin n → X) |
              (p.1, b.1 (b.2 p.1), p.2) ∈
                condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
              (fun p ↦ (binJointPMF n pS W_XUS b p).toReal) p) ≤ Real.exp (-c * n) := by
  classical
  intro pU W_SU
  have hmiS : channelMutualInfo pU W_SU = miUS (singleLetterJointPMF pS pUGivenS W_XUS) :=
    (miUS_singleLetter pS pUGivenS W_XUS).symm
  obtain ⟨σ₁, hσ₁, htv⟩ := expected_pmfTVDist_tilde_ideal_le_exp (fun _ ↦ Unit) (fun _ ↦ Unit)
    pU pS W_SU W_XUS (channelOutputPMF_singleLetterCondS pS pUGivenS) (hmiS ▸ hR₀) J hJ
  obtain ⟨c_thr, hc_thr, hthr⟩ := condThreshold_prob_le_exp pS pXGivenS pUGivenS W_XUS hcov hγ
  let c := min c_thr σ₁ / 2
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  have h2le : ∀ᶠ (n : ℕ) in atTop, 2 * Real.exp (-(min c_thr σ₁) * n) ≤ Real.exp (-c * n) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / c)
    rw [eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
    have hn_r : Real.log 2 / c < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have hlog : Real.log 2 ≤ c * n := ((div_lt_iff₀ hc_pos).mp hn_r).le.trans_eq (mul_comm _ _)
    have h2 : (2 : ℝ) ≤ Real.exp (c * n) :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm.trans_le (Real.exp_le_exp.mpr hlog)
    calc 2 * Real.exp (-(min c_thr σ₁) * n)
        ≤ Real.exp (c * n) * Real.exp (-(2 * c) * n) :=
          mul_le_mul h2
            (Real.exp_le_exp.mpr (by dsimp [c]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
            (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (-c * n) := by rw [← Real.exp_add]; congr 1; ring
  filter_upwards [htv, Eventually.of_forall hthr, h2le] with n htv_n hthr_n h2le_n
  let E_unit : Set (Unit × Unit × Fin (J n) × (Fin n → S) × (Fin n → U) × (Fin n → X)) :=
    {z | (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}
  have hlhs_eq : (∑ b : (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
      (binPMF n (J := J n) pU W_SU b).toReal * ∑ p : (Fin n → S) × (Fin n → X),
        ({p : (Fin n → S) × (Fin n → X) |
          (p.1, b.1 (b.2 p.1), p.2) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
          (fun p ↦ (binJointPMF n pS W_XUS b p).toReal) p) =
      ∑ c_cb : Fin (J n) → (Fin n → U),
        (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
        ∑ z : Unit × Unit × Fin (J n) × (Fin n → S) × (Fin n → U) × (Fin n → X),
          E_unit.indicator (fun z ↦
            (tildeJointPMF n pS W_SU W_XUS (fun _ _ : Unit ↦ c_cb) z).toReal) z := by
    have hlhs1 : (∑ b : (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
        (binPMF n (J := J n) pU W_SU b).toReal * ∑ p : (Fin n → S) × (Fin n → X),
          ({p : (Fin n → S) × (Fin n → X) |
            (p.1, b.1 (b.2 p.1), p.2) ∈
              condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
            (fun p ↦ (binJointPMF n pS W_XUS b p).toReal) p) =
        ∑ sSeq : Fin n → S, ∑ b : (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
          (binPMF n (J := J n) pU W_SU b).toReal * ∑ xSeq : Fin n → X,
            if (sSeq, b.1 (b.2 sSeq), xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
            then (stateSeqPMF pS n sSeq *
              dmcExtend n W_XUS (fun i ↦ (b.1 (b.2 sSeq) i, sSeq i)) xSeq).toReal
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sSeq _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, binJointPMF_apply]
    have hs_eq : ∀ sSeq : Fin n → S,
        (∑ b : (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
          (binPMF n (J := J n) pU W_SU b).toReal * ∑ xSeq : Fin n → X,
            if (sSeq, b.1 (b.2 sSeq), xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
            then (stateSeqPMF pS n sSeq *
              dmcExtend n W_XUS (fun i ↦ (b.1 (b.2 sSeq) i, sSeq i)) xSeq).toReal else 0) =
        ∑ c_cb : Fin (J n) → (Fin n → U),
          (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
            ∑ j : Fin (J n), ∑ uSeq : Fin n → U, ∑ xSeq : Fin n → X,
              E_unit.indicator (fun z ↦
                (tildeJointPMF n pS W_SU W_XUS (fun _ _ : Unit ↦ c_cb) z).toReal)
                ((), (), j, sSeq, uSeq, xSeq) := fun sSeq ↦ by
      have hbin : (∑ b : (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
          (binPMF n (J := J n) pU W_SU b).toReal * ∑ xSeq : Fin n → X,
            if (sSeq, b.1 (b.2 sSeq), xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
            then (stateSeqPMF pS n sSeq *
              dmcExtend n W_XUS (fun i ↦ (b.1 (b.2 sSeq) i, sSeq i)) xSeq).toReal else 0) =
          ∑ c_cb : Fin (J n) → (Fin n → U),
            (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
              ∑ j : Fin (J n), (likelihoodEncPMF n W_SU c_cb sSeq j).toReal *
                ∑ xSeq : Fin n → X,
                  if (sSeq, c_cb j, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
                  then (stateSeqPMF pS n sSeq *
                    dmcExtend n W_XUS (fun i ↦ (c_cb j i, sSeq i)) xSeq).toReal else 0 := by
        convert sum_binPMF_mul_eval pU W_SU sSeq (fun c_cb j ↦ ∑ xSeq : Fin n → X,
          if (sSeq, c_cb j, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
          then (stateSeqPMF pS n sSeq *
            dmcExtend n W_XUS (fun i ↦ (c_cb j i, sSeq i)) xSeq).toReal else 0)
      rw [hbin]
      refine Finset.sum_congr rfl fun c_cb _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem (c_cb j) (Finset.mem_univ _) fun u' _ hu' ↦
        Finset.sum_eq_zero fun xSeq _ ↦ by
          by_cases hmem : ((), (), j, sSeq, u', xSeq) ∈ E_unit
          · rw [Set.indicator_of_mem hmem, tildeJointPMF_apply_ne n pS W_SU W_XUS
              (fun _ _ : Unit ↦ c_cb) () () j sSeq hu' xSeq, ENNReal.toReal_zero, mul_zero]
          · simp [hmem]]
      refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      by_cases hmem : (sSeq, c_cb j, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
      · simp only [hmem, ↓reduceIte]
        rw [Set.indicator_of_mem (by exact hmem), tildeJointPMF_apply_eq]
        simp only [Fintype.card_unit, Nat.cast_one, inv_one, one_mul, ENNReal.toReal_mul]
        ring
      · simp only [hmem, ↓reduceIte, mul_zero]
        rw [Set.indicator_of_notMem (by exact hmem), mul_zero]
    rw [hlhs1, Finset.sum_congr rfl fun sSeq _ ↦ hs_eq sSeq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c_cb _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    conv_rhs => simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    exact Finset.sum_comm
  have hideal_eq : (∑ c_cb : Fin (J n) → (Fin n → U),
      (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
        ∑ z : Unit × Unit × Fin (J n) × (Fin n → S) × (Fin n → U) × (Fin n → X),
          E_unit.indicator (fun z ↦
            (idealJointPMF n W_SU W_XUS (fun _ _ : Unit ↦ c_cb) z).toReal) z) =
      (∑ w : Fin n → U × X × S,
        ({w : Fin n → U × X × S |
          (fun i ↦ (w i).2.2, fun i ↦ (w i).1, fun i ↦ (w i).2.1) ∈
            condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
          (fun w ↦ (PMF.pi (fun _ : Fin n ↦ singleLetterJointPMF pS pUGivenS W_XUS) w).toReal)
          w) := by
    have hpt : ∀ c_cb : Fin (J n) → (Fin n → U),
        (∑ z : Unit × Unit × Fin (J n) × (Fin n → S) × (Fin n → U) × (Fin n → X),
          E_unit.indicator (fun z ↦
            (idealJointPMF n W_SU W_XUS (fun _ _ : Unit ↦ c_cb) z).toReal) z) =
        ((J n : ℝ))⁻¹ * ∑ j : Fin (J n), ∑ sSeq : Fin n → S, ∑ xSeq : Fin n → X,
          if (sSeq, c_cb j, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
          then (dmcExtend n W_SU (c_cb j) sSeq).toReal *
            (dmcExtend n W_XUS (fun i ↦ (c_cb j i, sSeq i)) xSeq).toReal else 0 := fun c_cb ↦ by
      rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_unique]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun sSeq _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem (c_cb j) (Finset.mem_univ _) fun u' _ hu' ↦
        Finset.sum_eq_zero fun xSeq _ ↦ by
          by_cases hmem : ((), (), j, sSeq, u', xSeq) ∈ E_unit
          · rw [Set.indicator_of_mem hmem, idealJointPMF_apply_ne n W_SU W_XUS
              (fun _ _ : Unit ↦ c_cb) () () j sSeq hu' xSeq, ENNReal.toReal_zero]
          · simp [hmem]]
      refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      by_cases hmem : (sSeq, c_cb j, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
      · simp only [hmem, ↓reduceIte]
        rw [Set.indicator_of_mem (by exact hmem), idealJointPMF_apply_eq]
        simp only [Fintype.card_unit, Nat.cast_one, inv_one, one_mul, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]; ring
      · simp only [hmem, ↓reduceIte, mul_zero]
        rw [Set.indicator_of_notMem (by exact hmem)]
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm _ ((J n : ℝ))⁻¹, ← Finset.mul_sum]
    have hj_eq : ∀ j : Fin (J n), (∑ c_cb : Fin (J n) → (Fin n → U),
        (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
          ∑ sSeq : Fin n → S, ∑ xSeq : Fin n → X,
            if (sSeq, c_cb j, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
            then (dmcExtend n W_SU (c_cb j) sSeq).toReal *
              (dmcExtend n W_XUS (fun i ↦ (c_cb j i, sSeq i)) xSeq).toReal else 0) =
        ∑ w : Fin n → U × X × S,
          ({w : Fin n → U × X × S |
            (fun i ↦ (w i).2.2, fun i ↦ (w i).1, fun i ↦ (w i).2.1) ∈
              condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
            (fun w ↦ (PMF.pi (fun _ : Fin n ↦ singleLetterJointPMF pS pUGivenS W_XUS) w).toReal)
            w := fun j ↦ by
      rw [sum_pi_eval_mul_fintype (fun _ ↦ stateSeqPMF pU n) (fun uSeq ↦ ∑ sSeq : Fin n → S,
        ∑ xSeq : Fin n → X,
          if (sSeq, uSeq, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
          then (dmcExtend n W_SU uSeq sSeq).toReal *
            (dmcExtend n W_XUS (fun i ↦ (uSeq i, sSeq i)) xSeq).toReal else 0) j]
      let eqv : (Fin n → U × X × S) ≃ (Fin n → U) × (Fin n → S) × (Fin n → X) :=
        { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2.2, fun i ↦ (w i).2.1)
          invFun := fun t i ↦ (t.1 i, t.2.2 i, t.2.1 i)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun uSeq _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun sSeq _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      by_cases hmem : (sSeq, uSeq, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
      · simp only [hmem, ↓reduceIte]
        rw [Set.indicator_of_mem (by simpa [eqv] using hmem)]
        simp only [eqv, Equiv.coe_fn_symm_mk, stateSeqPMF_apply, dmcExtend_apply, PMF.pi_apply,
          ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hus := congrArg (fun q : PMF (U × S) ↦ (q (uSeq i, sSeq i)).toReal)
          (channelJointPMF_singleLetterCondS pS pUGivenS)
        simp only [channelJointPMF_apply, ENNReal.toReal_mul] at hus
        have hswap : ((channelJointPMF pS pUGivenS).map Prod.swap (uSeq i, sSeq i)).toReal =
            (pS (sSeq i)).toReal * (pUGivenS (sSeq i) (uSeq i)).toReal := by
          have h1 : (channelJointPMF pS pUGivenS).map Prod.swap (uSeq i, sSeq i) =
              pS (sSeq i) * pUGivenS (sSeq i) (uSeq i) := by
            rw [PMF.map_apply, tsum_eq_single (sSeq i, uSeq i) (fun ⟨s', u'⟩ hne ↦ by
              have : (uSeq i, sSeq i) ≠ (u', s') := fun h ↦ hne (by cases h; rfl)
              simp [this])]
            simp [channelJointPMF_apply]
          rw [h1, ENNReal.toReal_mul]
        rw [toReal_singleLetterJointPMF_apply, ← mul_assoc,
          show (pU (uSeq i)).toReal * (W_SU (uSeq i) (sSeq i)).toReal =
            (pS (sSeq i)).toReal * (pUGivenS (sSeq i) (uSeq i)).toReal from hus.trans hswap]
      · simp only [hmem, ↓reduceIte, mul_zero]
        rw [Set.indicator_of_notMem (by simpa [eqv] using hmem)]
    dsimp only [pU, W_SU] at hj_eq
    have hj_eq' : ∀ j : Fin (J n),
        (∑ c_cb : Fin (J n) → (Fin n → U),
          (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
            ∑ sSeq : Fin n → S, ∑ xSeq : Fin n → X,
              if (sSeq, c_cb j, xSeq) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
              then (dmcExtend n W_SU (c_cb j) sSeq).toReal *
                (dmcExtend n W_XUS (fun i ↦ (c_cb j i, sSeq i)) xSeq).toReal else 0) =
        ∑ w : Fin n → U × X × S,
          ({w : Fin n → U × X × S |
            (fun i ↦ (w i).2.2, fun i ↦ (w i).1, fun i ↦ (w i).2.1) ∈
              condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
            (fun w ↦ (PMF.pi (fun _ : Fin n ↦ singleLetterJointPMF pS pUGivenS W_XUS) w).toReal)
            w := hj_eq
    simp_rw [hj_eq']
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (J n))), one_mul]
  rw [hlhs_eq]
  have h1 : (∑ c_cb : Fin (J n) → (Fin n → U),
      (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
        ∑ z, E_unit.indicator (fun z ↦
          (tildeJointPMF n pS W_SU W_XUS (fun _ _ : Unit ↦ c_cb) z).toReal) z) ≤
      (∑ c_cb : Fin (J n) → (Fin n → U),
        (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
          ∑ z, E_unit.indicator (fun z ↦
            (idealJointPMF n W_SU W_XUS (fun _ _ : Unit ↦ c_cb) z).toReal) z) +
        Real.exp (-σ₁ * n) := by
    calc _ ≤ ∑ c_cb : Fin (J n) → (Fin n → U),
            (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
              ((∑ z, E_unit.indicator (fun z ↦
                (idealJointPMF n W_SU W_XUS (fun _ _ : Unit ↦ c_cb) z).toReal) z) +
                pmfTVDist (tildeJointPMF n pS W_SU W_XUS (fun _ _ : Unit ↦ c_cb))
                  (idealJointPMF n W_SU W_XUS (fun _ _ : Unit ↦ c_cb))) :=
          Finset.sum_le_sum fun c_cb _ ↦ mul_le_mul_of_nonneg_left (by
            linarith [(abs_le.mp (abs_tilde_sub_ideal_event_le_tvDist
              (tildeJointPMF n pS W_SU W_XUS (fun _ _ : Unit ↦ c_cb))
              (idealJointPMF n W_SU W_XUS (fun _ _ : Unit ↦ c_cb)) E_unit)).2])
            ENNReal.toReal_nonneg
      _ = _ + ∑ c_cb : Fin (J n) → (Fin n → U),
            (PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c_cb).toReal *
              pmfTVDist (tildeJointPMF n pS W_SU W_XUS (fun _ _ : Unit ↦ c_cb))
                (idealJointPMF n W_SU W_XUS (fun _ _ : Unit ↦ c_cb)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add le_rfl (by
          let e : (Fin (J n) → (Fin n → U)) ≃ (Unit → Unit → Fin (J n) → (Fin n → U)) :=
            { toFun := fun c _ _ ↦ c
              invFun := fun f ↦ f () ()
              left_inv := fun _ ↦ rfl
              right_inv := fun f ↦ by ext _ _; rfl }
          calc _ = ∑ f : Unit → Unit → Fin (J n) → (Fin n → U),
                (PMF.pi (fun _ : Unit ↦ PMF.pi fun _ : Unit ↦
                  PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n) f).toReal *
                  pmfTVDist (tildeJointPMF n pS W_SU W_XUS f) (idealJointPMF n W_SU W_XUS f) := by
                rw [← e.sum_comp]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                have hpi : (PMF.pi (fun _ : Unit ↦ PMF.pi fun _ : Unit ↦
                    PMF.pi fun _ : Fin (J n) ↦ stateSeqPMF pU n) (e c)) =
                    PMF.pi (fun _ : Fin (J n) ↦ stateSeqPMF pU n) c := by
                  simp [PMF.pi_apply, e]
                rw [hpi]; rfl
            _ ≤ Real.exp (-σ₁ * n) := htv_n)
  refine h1.trans ((add_le_add (hideal_eq ▸ hthr_n) le_rfl).trans ?_)
  calc Real.exp (-c_thr * n) + Real.exp (-σ₁ * n)
      ≤ Real.exp (-(min c_thr σ₁) * n) + Real.exp (-(min c_thr σ₁) * n) :=
          add_le_add
            (Real.exp_le_exp.mpr
              (by nlinarith [min_le_left c_thr σ₁, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
            (Real.exp_le_exp.mpr
              (by nlinarith [min_le_right c_thr σ₁, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    _ = 2 * Real.exp (-(min c_thr σ₁) * n) := by ring
    _ ≤ Real.exp (-c * n) := h2le_n

/-- Expected total-variation decay of the key-averaged output `binAvgPMF` toward `baseJointPMF`
when `I(U; S) < R₀` and `I(U; X | S) < γ < γ + η ≤ r / n`. -/
theorem expected_binAvgPMF_tvDist_le_exp {U S X : Type*} [Fintype U] [Fintype S] [Fintype X]
    (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (pUGivenS : DiscreteChannel S U) (W_XUS : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W_XUS)
    {R₀ γ η : ℝ} (hR₀ : miUS (singleLetterJointPMF pS pUGivenS W_XUS) < R₀)
    (hγ : miUXGivenS (singleLetterJointPMF pS pUGivenS W_XUS) < γ) (hη : 0 < η)
    (J r : ℕ → ℕ) [∀ n, NeZero (J n)]
    (hJ : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R₀) ≤ (J n : ℝ))
    (hr : ∀ᶠ (n : ℕ) in atTop, (n : ℝ) * (γ + η) ≤ (r n : ℝ)) :
    let pU := channelOutputPMF pS pUGivenS
    let W_SU := singleLetterCondS pS pUGivenS
    ∃ α > 0, ∀ᶠ (n : ℕ) in atTop,
      (∑' bs : (Fin (r n) → Bool) → (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
        (PMF.pi (fun _ : Fin (r n) → Bool ↦ binPMF n (J := J n) pU W_SU) bs).toReal *
          pmfTVDist (binAvgPMF n (r n) pS W_XUS bs) (baseJointPMF pS pXGivenS n)) ≤
        Real.exp (-α * n) := by
  classical
  intro pU W_SU
  obtain ⟨σ₁, hσ₁, hexp_tv⟩ := expectedBinPMF_tvDist_le_exp pS pXGivenS pUGivenS W_XUS hcov
    hR₀ J hJ
  obtain ⟨c_b, hc_b, hbad⟩ := expected_binPMF_badSet_le_exp pS pXGivenS pUGivenS W_XUS hcov
    hR₀ hγ J hJ
  let c_g : ℝ := (η / 2) * Real.log 2
  have hc_g : 0 < c_g := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  let c_min := min (min σ₁ c_b) c_g
  have hc_min : 0 < c_min := lt_min (lt_min hσ₁ hc_b) hc_g
  let α := c_min / 2
  have hα : 0 < α := by positivity
  refine ⟨α, hα, ?_⟩
  have h4le : ∀ᶠ (n : ℕ) in atTop, 4 * Real.exp (-c_min * n) ≤ Real.exp (-α * n) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 4 / α)
    rw [eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
    have hn_r : Real.log 4 / α < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have hlog : Real.log 4 ≤ α * n := ((div_lt_iff₀ hα).mp hn_r).le.trans_eq (mul_comm _ _)
    have h4 : (4 : ℝ) ≤ Real.exp (α * n) :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 4)).symm.trans_le (Real.exp_le_exp.mpr hlog)
    calc 4 * Real.exp (-c_min * n)
        ≤ Real.exp (α * n) * Real.exp (-(2 * α) * n) :=
          mul_le_mul h4
            (Real.exp_le_exp.mpr (by dsimp [α]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
            (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (-α * n) := by rw [← Real.exp_add]; congr 1; ring
  filter_upwards [hexp_tv, hbad, hr, h4le] with n hexp_n hbad_n hr_n h4_n
  rw [tsum_fintype]
  let μ_bin := binPMF n (J := J n) pU W_SU
  let μ_key := PMF.pi fun _ : Fin (r n) → Bool ↦ μ_bin
  let expBin := expectedBinPMF n (J := J n) pU pS W_SU W_XUS
  let base := baseJointPMF pS pXGivenS n
  let goodVal : ((Fin n → S) × (Fin n → X)) →
      ((Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n))) → ℝ := fun z b ↦
    if (z.1, b.1 (b.2 z.1), z.2) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
    then 0 else (binJointPMF n pS W_XUS b z).toReal
  let badVal : ((Fin n → S) × (Fin n → X)) →
      ((Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n))) → ℝ := fun z b ↦
    if (z.1, b.1 (b.2 z.1), z.2) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
    then (binJointPMF n pS W_XUS b z).toReal else 0
  let m_good : ((Fin n → S) × (Fin n → X)) → ℝ := fun z ↦ ∑ b, (μ_bin b).toReal * goodVal z b
  let m_bad : ((Fin n → S) × (Fin n → X)) → ℝ := fun z ↦ ∑ b, (μ_bin b).toReal * badVal z b
  have hexpBin_eq : ∀ z, (expBin z).toReal = m_good z + m_bad z := fun z ↦ by
    dsimp [expBin, m_good, m_bad, goodVal, badVal, μ_bin]; rw [expectedBinPMF_def]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [ENNReal.toReal_mul]; split_ifs <;> ring
  have hcardK : (Fintype.card (Fin (r n) → Bool) : ℝ) = (2 : ℝ) ^ (r n) := by
    simp [Fintype.card_bool]
  have hdiff_le : ∀ bs z, |(binAvgPMF n (r n) pS W_XUS bs z).toReal - (expBin z).toReal| ≤
      |(∑ k : Fin (r n) → Bool, goodVal z (bs k)) / (2 : ℝ) ^ (r n) - m_good z| +
        ((∑ k : Fin (r n) → Bool, badVal z (bs k)) / (2 : ℝ) ^ (r n) + m_bad z) := fun bs z ↦ by
    have hsplit : (binAvgPMF n (r n) pS W_XUS bs z).toReal =
        (∑ k, goodVal z (bs k)) / (2 : ℝ) ^ (r n) + (∑ k, badVal z (bs k)) / (2 : ℝ) ^ (r n) := by
      rw [toReal_binAvgPMF_apply, ← add_div, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [goodVal, badVal]; split_ifs <;> ring
    rw [hsplit, hexpBin_eq]
    have hbad1 : 0 ≤ (∑ k : Fin (r n) → Bool, badVal z (bs k)) / (2 : ℝ) ^ (r n) :=
      div_nonneg (Finset.sum_nonneg fun k _ ↦ by
        dsimp [badVal]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (by positivity)
    have hbad2 : 0 ≤ m_bad z := Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (by dsimp [badVal]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    have habs : |(∑ k, badVal z (bs k)) / (2 : ℝ) ^ (r n) - m_bad z| ≤
        (∑ k, badVal z (bs k)) / (2 : ℝ) ^ (r n) + m_bad z := by
      rw [abs_le]; constructor <;> linarith
    calc _ = |((∑ k, goodVal z (bs k)) / (2 : ℝ) ^ (r n) - m_good z) +
              ((∑ k, badVal z (bs k)) / (2 : ℝ) ^ (r n) - m_bad z)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl habs)
  have hgood_bound : (∑ z, ∑ bs, (μ_key bs).toReal *
      |(∑ k : Fin (r n) → Bool, goodVal z (bs k)) / (2 : ℝ) ^ (r n) - m_good z|) ≤
      Real.exp (-c_g * n) := by
    have hz : ∀ z : (Fin n → S) × (Fin n → X),
        (∑ bs, (μ_key bs).toReal *
          |(∑ k : Fin (r n) → Bool, goodVal z (bs k)) / (2 : ℝ) ^ (r n) - m_good z|) ≤
          Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * γ - r n)) *
            (Real.sqrt (base z).toReal * Real.sqrt (m_good z)) := fun z ↦ by
      have h0 : ∀ b, 0 ≤ goodVal z b := fun b ↦ by
        dsimp [goodVal]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      have hC : ∀ b, goodVal z b ≤ (2 : ℝ) ^ ((n : ℝ) * γ) * (base z).toReal := fun b ↦ by
        dsimp [goodVal]
        by_cases hmem : (z.1, b.1 (b.2 z.1), z.2) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)
        · simp only [hmem, ↓reduceIte]; positivity
        · simp only [hmem, ↓reduceIte]
          rw [binJointPMF_apply, ENNReal.toReal_mul]
          dsimp [base]; rw [baseJointPMF_def, channelJointPMF_apply, ENNReal.toReal_mul]
          rw [condThresholdSet_def, Set.mem_ofPred_eq, not_lt] at hmem
          calc (stateSeqPMF pS n z.1).toReal *
                (dmcExtend n W_XUS (fun i ↦ (b.1 (b.2 z.1) i, z.1 i)) z.2).toReal
              ≤ (stateSeqPMF pS n z.1).toReal *
                  ((2 : ℝ) ^ ((n : ℝ) * γ) * (dmcExtend n pXGivenS z.1 z.2).toReal) :=
                mul_le_mul_of_nonneg_left hmem ENNReal.toReal_nonneg
            _ = _ := by ring
      have hvar := sq_sum_pi_sub_mean_le (κ := Fin (r n) → Bool) μ_bin (goodVal z) h0 hC
      rw [hcardK] at hvar
      have hsq : (∑ bs, (μ_key bs).toReal *
          |(∑ k : Fin (r n) → Bool, goodVal z (bs k)) / (2 : ℝ) ^ (r n) - m_good z|) ^ 2 ≤
          ((2 : ℝ) ^ ((n : ℝ) * γ - r n)) * ((base z).toReal * m_good z) := by
        refine (sq_sum_pmf_abs_le μ_key _).trans (hvar.trans_eq ?_)
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, div_eq_inv_mul]
        dsimp [m_good]; ring
      refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
      rw [Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _),
        Real.sqrt_mul ENNReal.toReal_nonneg]
    have hm_good_nn : ∀ z, 0 ≤ m_good z := fun z ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by
        dsimp [goodVal]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    have hm_sum : ∑ z, m_good z ≤ 1 := by
      calc ∑ z, m_good z ≤ ∑ z, (expBin z).toReal := Finset.sum_le_sum fun z _ ↦ by
            rw [hexpBin_eq]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg (by
                dsimp [badVal]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))
        _ = 1 := expBin.sum_toReal_eq_one
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin n → S) × (Fin n → X)))
      (fun z ↦ Real.sqrt (base z).toReal) (fun z ↦ Real.sqrt (m_good z))
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hm_good_nn _),
      base.sum_toReal_eq_one, one_mul] at hcs_sq
    have hcs1 : (∑ z, Real.sqrt (base z).toReal * Real.sqrt (m_good z)) ≤ 1 :=
      Real.le_sqrt_of_sq_le (hcs_sq.trans hm_sum) |>.trans_eq Real.sqrt_one
    calc _ ≤ ∑ z, Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * γ - r n)) *
              (Real.sqrt (base z).toReal * Real.sqrt (m_good z)) := Finset.sum_le_sum fun z _ ↦ hz z
      _ = Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * γ - r n)) *
            ∑ z, Real.sqrt (base z).toReal * Real.sqrt (m_good z) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt ((2 : ℝ) ^ ((n : ℝ) * γ - r n)) * 1 :=
            mul_le_mul_of_nonneg_left hcs1 (Real.sqrt_nonneg _)
      _ ≤ Real.exp (-c_g * n) := by
            rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine Real.exp_le_exp.mpr ?_
            have hle : ((n : ℝ) * γ - r n) * (1 / 2) ≤ -(η / 2) * n := by linarith
            dsimp [c_g]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hbad_bound : (∑ z, ∑ bs, (μ_key bs).toReal *
      ((∑ k : Fin (r n) → Bool, badVal z (bs k)) / (2 : ℝ) ^ (r n) + m_bad z)) =
      2 * (∑ b, (μ_bin b).toReal * ∑ p,
        ({p : (Fin n → S) × (Fin n → X) |
          (p.1, b.1 (b.2 p.1), p.2) ∈ condThresholdSet n pXGivenS W_XUS ((n : ℝ) * γ)}).indicator
          (fun p ↦ (binJointPMF n pS W_XUS b p).toReal) p) := by
    have h1 : ∀ z, (∑ bs, (μ_key bs).toReal *
        ((∑ k : Fin (r n) → Bool, badVal z (bs k)) / (2 : ℝ) ^ (r n))) = m_bad z := fun z ↦ by
      simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]; rw [Finset.sum_comm]
      dsimp only [μ_key]
      simp_rw [sum_pi_eval_mul_fintype (fun _ ↦ μ_bin) (badVal z)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardK,
        mul_div_cancel_left₀ _ (by positivity)]
    have h2 : ∀ z, (∑ bs, (μ_key bs).toReal * m_bad z) = m_bad z := fun z ↦ by
      rw [← Finset.sum_mul, μ_key.sum_toReal_eq_one, one_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, h1, h2, ← two_mul]
    congr 1; dsimp [m_bad]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    congr 1
  have htv_exp : (∑ bs, (μ_key bs).toReal * pmfTVDist (binAvgPMF n (r n) pS W_XUS bs) expBin) ≤
      Real.exp (-c_g * n) + Real.exp (-c_b * n) := by
    have hsplit_tv : (∑ bs, (μ_key bs).toReal * pmfTVDist (binAvgPMF n (r n) pS W_XUS bs) expBin) =
        (∑ z, ∑ bs, (μ_key bs).toReal *
          |(binAvgPMF n (r n) pS W_XUS bs z).toReal - (expBin z).toReal|) / 2 := by
      simp_rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def, mul_div_assoc', ← Finset.sum_div,
        Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsplit_tv, div_le_iff₀ (by norm_num)]
    calc ∑ z, ∑ bs, (μ_key bs).toReal *
            |(binAvgPMF n (r n) pS W_XUS bs z).toReal - (expBin z).toReal|
        ≤ (∑ z, ∑ bs, (μ_key bs).toReal *
            |(∑ k : Fin (r n) → Bool, goodVal z (bs k)) / (2 : ℝ) ^ (r n) - m_good z|) +
          (∑ z, ∑ bs, (μ_key bs).toReal *
            ((∑ k : Fin (r n) → Bool, badVal z (bs k)) / (2 : ℝ) ^ (r n) + m_bad z)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun z _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun bs _ ↦ ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hdiff_le bs z) ENNReal.toReal_nonneg
      _ ≤ Real.exp (-c_g * n) + 2 * Real.exp (-c_b * n) :=
            add_le_add hgood_bound (hbad_bound ▸ mul_le_mul_of_nonneg_left hbad_n (by norm_num))
      _ ≤ (Real.exp (-c_g * n) + Real.exp (-c_b * n)) * 2 := by
            linarith [Real.exp_pos (-c_g * n)]
  calc (∑ bs, (μ_key bs).toReal * pmfTVDist (binAvgPMF n (r n) pS W_XUS bs) base)
      ≤ (∑ bs, (μ_key bs).toReal *
          (pmfTVDist (binAvgPMF n (r n) pS W_XUS bs) expBin + pmfTVDist expBin base)) :=
          Finset.sum_le_sum fun bs _ ↦ mul_le_mul_of_nonneg_left
            (pmfTVDist_triangle _ _ _) ENNReal.toReal_nonneg
    _ = (∑ bs, (μ_key bs).toReal * pmfTVDist (binAvgPMF n (r n) pS W_XUS bs) expBin) +
          pmfTVDist expBin base := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ_key.sum_toReal_eq_one,
            one_mul]
    _ ≤ Real.exp (-c_g * n) + Real.exp (-c_b * n) + Real.exp (-σ₁ * n) :=
          add_le_add htv_exp hexp_n
    _ ≤ 4 * Real.exp (-c_min * n) := by
          have h1 : Real.exp (-c_g * n) ≤ Real.exp (-c_min * n) :=
            Real.exp_le_exp.mpr (by
              dsimp [c_min]
              nlinarith [min_le_right (min σ₁ c_b) c_g, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          have h2 : Real.exp (-c_b * n) ≤ Real.exp (-c_min * n) :=
            Real.exp_le_exp.mpr (by
              dsimp [c_min]
              nlinarith [(min_le_left (min σ₁ c_b) c_g).trans (min_le_right σ₁ c_b),
                (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          have h3 : Real.exp (-σ₁ * n) ≤ Real.exp (-c_min * n) :=
            Real.exp_le_exp.mpr (by
              dsimp [c_min]
              nlinarith [(min_le_left (min σ₁ c_b) c_g).trans (min_le_left σ₁ c_b),
                (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
          linarith [Real.exp_pos (-c_min * n)]
    _ ≤ Real.exp (-α * n) := h4_n

private lemma hasBoundedDifferences_binAvgPMF_tvDist {U S X : Type*} [Fintype S]
    [Fintype X] (n r : ℕ) {J : ℕ} (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (W_XUS : DiscreteChannel (U × S) X) :
    HasBoundedDifferences (fun bs : (Fin r → Bool) → (Fin J → (Fin n → U)) × ((Fin n → S) → Fin J) ↦
      pmfTVDist (binAvgPMF n r (J := J) pS W_XUS bs)
        (baseJointPMF pS pXGivenS n)) (fun _ : Fin r → Bool ↦ ((2 : ℝ) ^ r)⁻¹) := by
  classical
  rw [hasBoundedDifferences_iff_update]
  intro k bs b'
  rw [abs_sub_comm]
  let bs' := Function.update bs k b'
  have htri : |pmfTVDist (binAvgPMF n r pS W_XUS bs) (baseJointPMF pS pXGivenS n) -
      pmfTVDist (binAvgPMF n r pS W_XUS bs') (baseJointPMF pS pXGivenS n)| ≤
      pmfTVDist (binAvgPMF n r pS W_XUS bs) (binAvgPMF n r pS W_XUS bs') := by
    rw [abs_le]; constructor <;>
      linarith [pmfTVDist_triangle (binAvgPMF n r pS W_XUS bs) (binAvgPMF n r pS W_XUS bs')
        (baseJointPMF pS pXGivenS n),
        pmfTVDist_triangle (binAvgPMF n r pS W_XUS bs') (binAvgPMF n r pS W_XUS bs)
          (baseJointPMF pS pXGivenS n),
        pmfTVDist_comm (binAvgPMF n r pS W_XUS bs) (binAvgPMF n r pS W_XUS bs')]
  refine htri.trans ?_
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def]
  have hdiff : ∀ z, |(binAvgPMF n r pS W_XUS bs z).toReal -
      (binAvgPMF n r pS W_XUS bs' z).toReal| = ((2 : ℝ) ^ r)⁻¹ *
        |(binJointPMF n pS W_XUS (bs k) z).toReal - (binJointPMF n pS W_XUS b' z).toReal| :=
    fun z ↦ by
      rw [toReal_binAvgPMF_apply, toReal_binAvgPMF_apply, ← sub_div, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single k (fun k' _ hne ↦ by simp [bs', hne]) (by simp)]
      simp only [bs', Function.update_self, div_eq_inv_mul, abs_mul]
      rw [abs_of_nonneg (by positivity)]
  simp_rw [hdiff, ← Finset.mul_sum]
  have hL1 : (∑ z, |(binJointPMF n pS W_XUS (bs k) z).toReal -
      (binJointPMF n pS W_XUS b' z).toReal|) ≤ 2 := by
    calc _ ≤ ∑ z, ((binJointPMF n pS W_XUS (bs k) z).toReal +
            (binJointPMF n pS W_XUS b' z).toReal) :=
          Finset.sum_le_sum fun z _ ↦ (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
      _ = 2 := by
          rw [Finset.sum_add_distrib, (binJointPMF n pS W_XUS (bs k)).sum_toReal_eq_one,
            (binJointPMF n pS W_XUS b').sum_toReal_eq_one]; norm_num
  nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ by positivity]

/-- Doubly-exponential union bound for worst-case covertness TV distance over all messages `m`:
there exists `δ n → 0` (`0 ≤ δ n`) such that the probability a random bin array violates
`max_m V(binAvgPMF(bs m), P_{S^n X^n}) < δ n` is strictly less than `1 / 2` eventually. -/
theorem prob_binAvgPMF_tvDist_gt_le_exp_exp {U S X : Type*} [Fintype U] [Fintype S]
    [Fintype X] (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (pUGivenS : DiscreteChannel S U) (W_XUS : DiscreteChannel (U × S) X)
    (hcov : IsCovertSingleLetter pS pXGivenS pUGivenS W_XUS)
    {R₀ γ η R_rate : ℝ} (hR₀ : miUS (singleLetterJointPMF pS pUGivenS W_XUS) < R₀)
    (hγ : miUXGivenS (singleLetterJointPMF pS pUGivenS W_XUS) < γ) (hη : 0 < η)
    (J ℓ r : ℕ → ℕ) [∀ n, NeZero (J n)]
    (hJ : ∀ᶠ (n : ℕ) in atTop, (2 : ℝ) ^ ((n : ℝ) * R₀) ≤ (J n : ℝ))
    (hr : ∀ᶠ (n : ℕ) in atTop, (n : ℝ) * (γ + η) ≤ (r n : ℝ))
    (hℓ : ∀ᶠ (n : ℕ) in atTop, (ℓ n : ℝ) ≤ (n : ℝ) * R_rate) :
    let pU := channelOutputPMF pS pUGivenS
    let W_SU := singleLetterCondS pS pUGivenS
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ (∀ n, 0 ≤ δ n) ∧ ∀ᶠ (n : ℕ) in atTop,
      (∑' bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) →
          (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
        ({bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) →
            (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)) |
          ∃ m : Fin (ℓ n) → Bool,
            δ n ≤ pmfTVDist (binAvgPMF n (r n) pS W_XUS (bs m))
              (baseJointPMF pS pXGivenS n)}).indicator
          (fun bs ↦ (PMF.pi (fun _ : Fin (ℓ n) → Bool ↦
            PMF.pi fun _ : Fin (r n) → Bool ↦ binPMF n (J := J n) pU W_SU) bs).toReal)
          bs) < (1 / 2 : ℝ) := by
  classical
  intro pU W_SU
  obtain ⟨α, hα, hexp_avg⟩ := expected_binAvgPMF_tvDist_le_exp pS pXGivenS pUGivenS W_XUS hcov
    hR₀ hγ hη J r hJ hr
  let c_dev : ℝ := (η * Real.log 2) / 4
  have hc_dev : 0 < c_dev := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  let meanTV : ℕ → ℝ := fun n ↦
    ∑' bs : (Fin (r n) → Bool) → (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n)),
      (PMF.pi (fun _ : Fin (r n) → Bool ↦ binPMF n (J := J n) pU W_SU) bs).toReal *
        pmfTVDist (binAvgPMF n (r n) pS W_XUS bs) (baseJointPMF pS pXGivenS n)
  let δ : ℕ → ℝ := fun n ↦ meanTV n + Real.exp (-c_dev * n)
  have hmean_tendsto : Tendsto meanTV atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ tsum_nonneg fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _)) hexp_avg
      (tendsto_exp_neg_mul_nat hα)
  have hδ_tendsto : Tendsto δ atTop (nhds 0) := by
    simpa only [add_zero] using hmean_tendsto.add (tendsto_exp_neg_mul_nat hc_dev)
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ add_nonneg (tsum_nonneg fun _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _)) (Real.exp_nonneg _)
  refine ⟨δ, hδ_tendsto, hδ_nn, ?_⟩
  let c_rate := max 0 R_rate * Real.log 2 + 1
  have hc_rate : 0 < c_rate := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  let c_dbl := (η * Real.log 2) / 2
  have hc_dbl : 0 < c_dbl := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hdom : ∀ᶠ (n : ℕ) in atTop,
      (2 : ℝ) ^ (ℓ n) * Real.exp (-2 * Real.exp (c_dbl * n)) < (1 / 2 : ℝ) := by
    have hexp_dom : Tendsto (fun n : ℕ ↦ c_rate * n - 2 * Real.exp (c_dbl * n)) atTop atBot := by
      have hdiv : Tendsto (fun x : ℝ ↦ x / Real.exp (c_dbl * x)) atTop (nhds 0) := by
        simpa [mul_comm c_dbl] using
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_id.const_mul_atTop hc_dbl)).div_const c_dbl |>.congr (fun x ↦ by
            simp [pow_one, Real.exp_neg]; field_simp [hc_dbl.ne'])
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hdiv.eventually (gt_mem_nhds (show (0 : ℝ) <
        1 / c_rate by positivity)))
      have hlin : ∀ᶠ (n : ℕ) in atTop,
          c_rate * n - 2 * Real.exp (c_dbl * n) ≤ -Real.exp (c_dbl * n) := by
        rw [eventually_atTop]; refine ⟨Nat.ceil (max M 0), fun n hn ↦ ?_⟩
        have hM_le : M ≤ (n : ℝ) := (le_max_left M 0).trans (Nat.le_of_ceil_le hn)
        have hexp_ge : c_rate * n < Real.exp (c_dbl * n) := by
          have h1 := hM n hM_le
          have hpos : 0 < Real.exp (c_dbl * n) := Real.exp_pos _
          rw [div_lt_iff₀ hpos] at h1
          have := mul_lt_mul_of_pos_left h1 hc_rate
          simpa [c_rate, div_eq_mul_inv, hc_rate.ne'] using this
        linarith
      exact tendsto_atBot_mono' atTop hlin (tendsto_neg_atTop_atBot.comp
        (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc_dbl)))
    have hfin : Tendsto (fun n : ℕ ↦ Real.exp (c_rate * n - 2 * Real.exp (c_dbl * n)))
        atTop (nhds 0) := Real.tendsto_exp_atBot.comp hexp_dom
    filter_upwards [hℓ, hfin.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with
      n hℓn hlt
    have h2l : (2 : ℝ) ^ (ℓ n) ≤ Real.exp (c_rate * n) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by
        have h1 : (ℓ n : ℝ) ≤ (n : ℝ) * max 0 R_rate :=
          hℓn.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        dsimp [c_rate]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc (2 : ℝ) ^ (ℓ n) * Real.exp (-2 * Real.exp (c_dbl * n))
        ≤ Real.exp (c_rate * n) * Real.exp (-2 * Real.exp (c_dbl * n)) :=
          mul_le_mul_of_nonneg_right h2l (Real.exp_nonneg _)
      _ = Real.exp (c_rate * n - 2 * Real.exp (c_dbl * n)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ < 1 / 2 := hlt
  filter_upwards [hr, hdom] with n hr_n hdom_n
  let Bin := (Fin (J n) → (Fin n → U)) × ((Fin n → S) → Fin (J n))
  let _ : Fintype Bin := inferInstance
  let _ : MeasurableSpace Bin := ⊤
  have _ : MeasurableSingletonClass Bin := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace ((Fin (r n) → Bool) → Bin) := MeasurableSpace.pi
  have _ : MeasurableSingletonClass ((Fin (r n) → Bool) → Bin) := inferInstance
  let μ_bin := binPMF n (J := J n) pU W_SU
  let μ_key := PMF.pi fun _ : Fin (r n) → Bool ↦ μ_bin
  let μ_full := PMF.pi fun _ : Fin (ℓ n) → Bool ↦ μ_key
  let f : ((Fin (r n) → Bool) → Bin) → ℝ := fun bs ↦
    pmfTVDist (binAvgPMF n (r n) pS W_XUS bs) (baseJointPMF pS pXGivenS n)
  have hsingle : ∀ m : Fin (ℓ n) → Bool,
      (∑ bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) → Bin,
        ({bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) → Bin | δ n ≤ f (bs m)}).indicator
          (fun bs ↦ (μ_full bs).toReal) bs) ≤
      Real.exp (-2 * Real.exp (c_dbl * n)) := fun m ↦ by
    classical
    rw [show (∑ bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) → Bin,
          ({bs | δ n ≤ f (bs m)}).indicator (fun bs ↦ (μ_full bs).toReal) bs) =
        ∑ bs, (μ_full bs).toReal * (if δ n ≤ f (bs m) then (1 : ℝ) else 0) by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> ring]
    rw [sum_pi_eval_mul_fintype (fun _ ↦ μ_key)
      (fun bm ↦ if δ n ≤ f bm then (1 : ℝ) else 0) m]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← pmf_toMeasure_real_pred]
    have hbd := hasBoundedDifferences_binAvgPMF_tvDist (U := U) (S := S) (X := X)
      n (r n) (J := J n) pS pXGivenS W_XUS
    have hmcd := hbd.measureReal_sub_integral_ge_le (fun _ : Fin (r n) → Bool ↦ μ_bin.toMeasure)
      (measurable_of_finite_singleton f) (Real.exp_nonneg (-c_dev * n))
    have hint_eq : (∫ y, f y ∂Measure.pi (fun _ : Fin (r n) → Bool ↦ μ_bin.toMeasure)) =
        meanTV n := by
      dsimp only [meanTV]
      rw [← toMeasure_pmfPi, PMF.integral_eq_sum, tsum_fintype]
      simp only [smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hint_eq, ← toMeasure_pmfPi] at hmcd
    have hset : {bm | δ n ≤ f bm} = {bm | Real.exp (-c_dev * n) ≤ f bm - meanTV n} := by
      ext bm; simp [δ, sub_eq_add_neg, add_comm]
    rw [hset]; refine hmcd.trans (Real.exp_le_exp.mpr ?_)
    have hsum_sq : ∑ _k : Fin (r n) → Bool, (((2 : ℝ) ^ (r n))⁻¹) ^ 2 = ((2 : ℝ) ^ (r n))⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [hsum_sq, div_inv_eq_mul, mul_assoc (-2 : ℝ), sq, ← Real.exp_add]
    have hη_r : (n : ℝ) * η ≤ (r n : ℝ) := by
      have := miUXGivenS_nonneg (singleLetterJointPMF pS pUGivenS W_XUS)
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2r : (2 : ℝ) ^ (r n) ≥ Real.exp ((η * Real.log 2) * n) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    have heq_exp : Real.exp (-c_dev * n + -c_dev * n) * (2 : ℝ) ^ (r n) ≥ Real.exp (c_dbl * n) := by
      calc Real.exp (-c_dev * n + -c_dev * n) * (2 : ℝ) ^ (r n)
          ≥ Real.exp (-c_dev * n + -c_dev * n) * Real.exp ((η * Real.log 2) * n) :=
            mul_le_mul_of_nonneg_left h2r (Real.exp_nonneg _)
        _ = Real.exp (c_dbl * n) := by
            rw [← Real.exp_add]; congr 1; dsimp [c_dev, c_dbl]; ring
    nlinarith
  rw [tsum_fintype]
  calc (∑ bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) → Bin,
          ({bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) → Bin | ∃ m, δ n ≤ f (bs m)}).indicator
            (fun bs ↦ (μ_full bs).toReal) bs)
      ≤ ∑ bs, ∑ m : Fin (ℓ n) → Bool,
          ({bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) → Bin | δ n ≤ f (bs m)}).indicator
            (fun bs ↦ (μ_full bs).toReal) bs :=
          Finset.sum_le_sum fun bs _ ↦ by
            by_cases hex : ∃ m, δ n ≤ f (bs m)
            · rcases hex with ⟨m₀, hm₀⟩
              rw [Set.indicator_of_mem (by exact ⟨m₀, hm₀⟩)]
              exact (Finset.single_le_sum (fun m _ ↦ Set.indicator_nonneg
                (fun _ _ ↦ ENNReal.toReal_nonneg) _) (Finset.mem_univ m₀)).trans_eq'
                (Set.indicator_of_mem (show bs ∈ {bs | δ n ≤ f (bs m₀)} from hm₀)
                  (fun bs ↦ (μ_full bs).toReal))
            · rw [Set.indicator_of_notMem (by exact hex)]
              exact Finset.sum_nonneg fun m _ ↦
                Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
    _ = ∑ m : Fin (ℓ n) → Bool, ∑ bs,
          ({bs : (Fin (ℓ n) → Bool) → (Fin (r n) → Bool) → Bin | δ n ≤ f (bs m)}).indicator
            (fun bs ↦ (μ_full bs).toReal) bs := Finset.sum_comm
    _ ≤ ∑ _m : Fin (ℓ n) → Bool, Real.exp (-2 * Real.exp (c_dbl * n)) :=
          Finset.sum_le_sum fun m _ ↦ hsingle m
    _ = (2 : ℝ) ^ (ℓ n) * Real.exp (-2 * Real.exp (c_dbl * n)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    _ < 1 / 2 := hdom_n

end StrongSoftCovering

end Papers.arxiv_2605_16709

end

end
