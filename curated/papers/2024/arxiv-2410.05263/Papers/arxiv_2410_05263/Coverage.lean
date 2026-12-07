module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Y. Cheung, Tucker J. Netherton,
   Laurence E. Court, Ashok Veeraraghavan, Guha Balakrishnan, "Bias-Aware Conformal Prediction
   for Metric-Based Imaging Pipelines", arXiv:2410.05263 (v2), https://arxiv.org/abs/2410.05263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05263.Quantiles
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Exchangeability.Map

/-!
# Finite-Sample Marginal Coverage of Split Conformal Prediction

This module formalizes the finite-sample distribution-free marginal coverage guarantees of
symmetric and asymmetric split conformal prediction for exchangeable calibration and test pairs
`(\hat{Y}_i, Y_i)_{i=1}^{n+1}` on `TauCeti.Probability.ExchangeableAt`.

## Main declarations

- `Papers.arxiv_2410_05263.splitCPPredictionSet`: split conformal prediction set
  `{y : ℝ | (score yhat y : WithTop ℝ) ≤ conformalQuantile sCal α}`.
- `Papers.arxiv_2410_05263.splitCP_coverage_lower`: finite-sample marginal coverage lower bound
  `1 - α ≤ μ.real {ω | Y_{n+1} ω ∈ splitCPPredictionSet ...}` for any `α ∈ Set.Ioo 0 1` under
  exchangeability.
- `Papers.arxiv_2410_05263.splitCP_coverage_upper`: tight anti-concentration upper bound
  `μ.real {ω | Y_{n+1} ω ∈ splitCPPredictionSet ...} ≤ 1 - α + 1 / (n + 1)` when the
  non-conformity scores `s_1, ..., s_{n+1}` are almost surely distinct.
- `Papers.arxiv_2410_05263.asymSplitCPPredictionSet`,
  `Papers.arxiv_2410_05263.splitCP_asym_coverage_lower`: two-sided asymmetric split conformal
  prediction set and its marginal coverage guarantee `1 - α_lo - α_hi`.

## Source correspondence

From `notemplate.tex` (`arXiv:2410.05263v2`):

- Section 2 (Background: Split CP, Lemma 1, items 1 and 2): `splitCPPredictionSet`,
  `splitCP_coverage_lower`, `splitCP_coverage_upper` (note that `notemplate.tex` states item 2
  with almost-sure distinctness of `Y_1, ..., Y_{n+1}`, whereas `splitCP_coverage_upper` assumes
  almost-sure distinctness of the non-conformity scores `s_1, ..., s_{n+1}`; see
  `Papers/arxiv_2410_05263/Errata.lean` and `README.md#formalization-notes`).
- Section 2 (Background: Split CP, asymmetric extension of Lemma 1):
  `asymSplitCPPredictionSet`, `splitCP_asym_coverage_lower`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_05263

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Split conformal prediction sets -/

/-- Split conformal prediction set `C(\hat{y}) = {y ∈ ℝ | s(\hat{y}, y) ≤ q}` at miscoverage
level `α`, using calibration non-conformity scores `sCal : Fin n → ℝ`. -/
def splitCPPredictionSet {α_pred : Type*} {n : ℕ} (score : α_pred → ℝ → ℝ)
    (sCal : Fin n → ℝ) (α : ℝ) (yhat : α_pred) : Set ℝ :=
  {y : ℝ | (score yhat y : WithTop ℝ) ≤ conformalQuantile sCal α}

/-- Unfolding lemma for `splitCPPredictionSet`. -/
theorem splitCPPredictionSet_def {α_pred : Type*} {n : ℕ} (score : α_pred → ℝ → ℝ)
    (sCal : Fin n → ℝ) (α : ℝ) (yhat : α_pred) :
    splitCPPredictionSet score sCal α yhat =
      {y : ℝ | (score yhat y : WithTop ℝ) ≤ conformalQuantile sCal α} :=
  rfl

/-- Membership characterization for `splitCPPredictionSet`. -/
@[simp]
theorem mem_splitCPPredictionSet_iff {α_pred : Type*} {n : ℕ} (score : α_pred → ℝ → ℝ)
    (sCal : Fin n → ℝ) (α : ℝ) (yhat : α_pred) (y : ℝ) :
    y ∈ splitCPPredictionSet score sCal α yhat ↔
      (score yhat y : WithTop ℝ) ≤ conformalQuantile sCal α :=
  Iff.rfl

/-- Two-sided asymmetric split conformal prediction set intersecting lower and upper one-sided
conformal sets at miscoverage levels `α_lo` and `α_hi`. -/
def asymSplitCPPredictionSet {α_pred : Type*} {n : ℕ}
    (scoreLo scoreHi : α_pred → ℝ → ℝ) (sCalLo sCalHi : Fin n → ℝ)
    (α_lo α_hi : ℝ) (yhat : α_pred) : Set ℝ :=
  splitCPPredictionSet scoreLo sCalLo α_lo yhat ∩
    splitCPPredictionSet scoreHi sCalHi α_hi yhat

/-- Unfolding lemma for `asymSplitCPPredictionSet`. -/
theorem asymSplitCPPredictionSet_def {α_pred : Type*} {n : ℕ}
    (scoreLo scoreHi : α_pred → ℝ → ℝ) (sCalLo sCalHi : Fin n → ℝ)
    (α_lo α_hi : ℝ) (yhat : α_pred) :
    asymSplitCPPredictionSet scoreLo scoreHi sCalLo sCalHi α_lo α_hi yhat =
      splitCPPredictionSet scoreLo sCalLo α_lo yhat ∩
        splitCPPredictionSet scoreHi sCalHi α_hi yhat :=
  rfl

/-! ### Auxiliary measurability and exchangeability lemmas -/

private lemma measurable_orderStat {n : ℕ} (j : Fin n) :
    Measurable (fun v : Fin n → ℝ ↦ orderStat v j) := by
  classical
  refine measurable_of_Iic fun a ↦ ?_
  have heq : (fun v : Fin n → ℝ ↦ orderStat v j) ⁻¹' Set.Iic a =
      {v : Fin n → ℝ | j.val < #{i : Fin n | v i ≤ a}} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    exact orderStat_le_iff_lt_card v j a
  rw [heq]
  have hmeas_card : Measurable (fun v : Fin n → ℝ ↦ #{i : Fin n | v i ≤ a}) := by
    have hsum : (fun v : Fin n → ℝ ↦ #{i : Fin n | v i ≤ a}) =
        fun v ↦ ∑ i : Fin n, if v i ≤ a then (1 : ℕ) else 0 := by
      ext v
      simp [Finset.sum_boole]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  exact measurableSet_lt measurable_const hmeas_card

private lemma orderStat_comp_perm {n : ℕ} (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    orderStat (v ∘ σ) j = orderStat v j := by
  simp only [orderStat_def]
  exact congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := v) (σ := σ)) j

private lemma isProbabilityMeasure_prefixLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} {n : ℕ}
    (hS : ∀ i : Fin (n + 1), AEMeasurable (S i.val) μ) :
    IsProbabilityMeasure (prefixLaw μ S (n + 1)) := by
  have hpm : AEMeasurable (fun ω (m : Fin (n + 1)) ↦ S m.val ω) μ :=
    AEMeasurable.of_eval fun m ↦ hS m
  refine ⟨?_⟩
  rw [prefixLaw_def, blockLaw_def, Measure.map_apply_of_aemeasurable hpm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma integrable_sum_of_mem {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_integral_eq_integral_sum {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∑ i ∈ s, ∫ x, f i x ∂μ = ∫ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ← integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_of_mem s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Finset.sum_insert ha]

private lemma prefixLaw_coord_prob_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : ℕ → Ω → ℝ} {n : ℕ}
    (hExch : ExchangeableAt μ S (n + 1))
    (hS : ∀ i : Fin (n + 1), AEMeasurable (S i.val) μ)
    (j : Fin (n + 1)) (i : Fin (n + 1)) :
    (prefixLaw μ S (n + 1)).real {v : Fin (n + 1) → ℝ | v i ≤ orderStat v j} =
      (prefixLaw μ S (n + 1)).real {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j} := by
  let E : Set (Fin (n + 1) → ℝ) := {v | v (Fin.last n) ≤ orderStat v j}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_pi_apply (Fin.last n)) (measurable_orderStat j)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
  have hperm := hExch.permute σ
  have hblock_meas : AEMeasurable (fun ω (m : Fin (n + 1)) ↦ S (σ m).val ω) μ :=
    AEMeasurable.of_eval fun m ↦ hS (σ m)
  have h1 : (blockLaw μ S (fun m : Fin (n + 1) ↦ (σ m).val)).real E =
      (prefixLaw μ S (n + 1)).real {v : Fin (n + 1) → ℝ | v i ≤ orderStat v j} := by
    have hEi : MeasurableSet {v : Fin (n + 1) → ℝ | v i ≤ orderStat v j} :=
      measurableSet_le (measurable_pi_apply i) (measurable_orderStat j)
    have hprefix_meas : AEMeasurable (fun ω (m : Fin (n + 1)) ↦ S m.val ω) μ :=
      AEMeasurable.of_eval fun m ↦ hS m
    rw [blockLaw_def, prefixLaw_def, blockLaw_def,
      map_measureReal_apply_of_aemeasurable hblock_meas hE,
      map_measureReal_apply_of_aemeasurable hprefix_meas hEi]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, σ, Equiv.swap_apply_right]
    have hcomp : (fun m : Fin (n + 1) ↦ S ((Equiv.swap i (Fin.last n)) m).val ω) =
        (fun m : Fin (n + 1) ↦ S m.val ω) ∘ Equiv.swap i (Fin.last n) := rfl
    rw [hcomp, orderStat_comp_perm]
  rw [← h1, hperm]

private lemma prefixLaw_last_le_orderStat_identity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} {n : ℕ}
    (hExch : ExchangeableAt μ S (n + 1))
    (hS : ∀ i : Fin (n + 1), AEMeasurable (S i.val) μ)
    (j : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) *
      (prefixLaw μ S (n + 1)).real {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j} =
      ∫ v, (#{i : Fin (n + 1) | v i ≤ orderStat v j} : ℝ) ∂(prefixLaw μ S (n + 1)) := by
  classical
  have : IsProbabilityMeasure (prefixLaw μ S (n + 1)) := isProbabilityMeasure_prefixLaw hS
  let E : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun i ↦ {v | v i ≤ orderStat v j}
  have hE : ∀ i, MeasurableSet (E i) := fun i ↦
    measurableSet_le (measurable_pi_apply i) (measurable_orderStat j)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      Integrable ((E i).indicator (1 : (Fin (n + 1) → ℝ) → ℝ)) (prefixLaw μ S (n + 1)) := by
    intro i _
    exact (integrable_const (1 : ℝ)).indicator (hE i)
  calc
    ((n + 1 : ℕ) : ℝ) * (prefixLaw μ S (n + 1)).real (E (Fin.last n))
        = ∑ _i : Fin (n + 1), (prefixLaw μ S (n + 1)).real (E (Fin.last n)) := by
          simp [Finset.sum_const]
    _ = ∑ i : Fin (n + 1), (prefixLaw μ S (n + 1)).real (E i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (prefixLaw_coord_prob_eq hExch hS j i).symm
    _ = ∑ i : Fin (n + 1),
          ∫ v, (E i).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) v ∂(prefixLaw μ S (n + 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_indicator_one (hE i)]
    _ = ∫ v, ∑ i : Fin (n + 1),
          (E i).indicator (1 : (Fin (n + 1) → ℝ) → ℝ) v ∂(prefixLaw μ S (n + 1)) :=
          sum_integral_eq_integral_sum Finset.univ _ hint
    _ = ∫ v, (#{i : Fin (n + 1) | v i ≤ orderStat v j} : ℝ) ∂(prefixLaw μ S (n + 1)) := by
          refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
          simp only [E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]

/-! ### Marginal coverage theorems (Lemma 1) -/

/-- **Split Conformal Prediction Marginal Coverage Lower Bound (Lemma 1, item 1)**:
if `(\hat{Y}_i, Y_i)_{i=1}^{n+1}` is finitely exchangeable under probability measure `μ`, then for
any miscoverage rate `α ∈ Set.Ioo 0 1`, the split conformal prediction set achieves marginal
coverage at least `1 - α`. -/
theorem splitCP_coverage_lower {Ω α_pred : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α_pred]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Yhat : ℕ → Ω → α_pred} {Y : ℕ → Ω → ℝ}
    {score : α_pred → ℝ → ℝ} (hScore : Measurable (Function.uncurry score))
    {n : ℕ} (hExch : ExchangeableAt μ (fun i ω ↦ (Yhat i ω, Y i ω)) (n + 1))
    (hYhat : ∀ i : Fin (n + 1), AEMeasurable (Yhat i.val) μ)
    (hY : ∀ i : Fin (n + 1), AEMeasurable (Y i.val) μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ μ.real {ω | Y n ω ∈
      splitCPPredictionSet score (fun i : Fin n ↦ score (Yhat i.val ω) (Y i.val ω))
        α (Yhat n ω)} := by
  classical
  let S : ℕ → Ω → ℝ := fun i ω ↦ score (Yhat i ω) (Y i ω)
  have hS : ∀ i : Fin (n + 1), AEMeasurable (S i.val) μ := fun i ↦
    hScore.comp_aemeasurable ((hYhat i).prodMk (hY i))
  have hExchS : ExchangeableAt μ S (n + 1) :=
    hExch.map_values hScore fun i ↦ (hYhat i).prodMk (hY i)
  let k := conformalQuantileRank α n
  have hk_bounds := one_le_conformalQuantileRank_and_le_succ hα0 hα1 n
  by_cases hkn : k ≤ n
  · let j : Fin n := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk_bounds.1 Nat.one_pos) hkn⟩
    have hprefix_meas : AEMeasurable (fun ω (m : Fin (n + 1)) ↦ S m.val ω) μ :=
      AEMeasurable.of_eval fun m ↦ hS m
    have : IsProbabilityMeasure (prefixLaw μ S (n + 1)) := isProbabilityMeasure_prefixLaw hS
    have hE_meas : MeasurableSet
        {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} :=
      measurableSet_le (measurable_pi_apply (Fin.last n)) (measurable_orderStat j.castSucc)
    have hevent : μ.real {ω | Y n ω ∈
        splitCPPredictionSet score (fun i : Fin n ↦ S i.val ω) α (Yhat n ω)} =
        (prefixLaw μ S (n + 1)).real
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} := by
      rw [prefixLaw_def, blockLaw_def,
        map_measureReal_apply_of_aemeasurable hprefix_meas hE_meas]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_splitCPPredictionSet_iff,
        conformalQuantile_def, Fin.val_last]
      rw [dite_eq_left ⟨hk_bounds.1, hkn⟩, WithTop.coe_le_coe]
      exact le_orderStat_init_iff_le_orderStat (fun m : Fin (n + 1) ↦ S m.val ω) j
    rw [hevent]
    have hid := prefixLaw_last_le_orderStat_identity hExchS hS j.castSucc
    have hint_card : Integrable
        (fun v : Fin (n + 1) → ℝ ↦ (#{i : Fin (n + 1) | v i ≤ orderStat v j.castSucc} : ℝ))
        (prefixLaw μ S (n + 1)) := by
      refine Integrable.of_bound ?_ ((n + 1 : ℕ) : ℝ) (ae_of_all _ fun v ↦ ?_)
      · have hsum : (fun v : Fin (n + 1) → ℝ ↦
            (#{i : Fin (n + 1) | v i ≤ orderStat v j.castSucc} : ℝ)) =
            ∑ i : Fin (n + 1), fun v ↦
              ({w : Fin (n + 1) → ℝ | w i ≤ orderStat w j.castSucc}).indicator
                (1 : (Fin (n + 1) → ℝ) → ℝ) v := by
          ext v
          simp [Set.indicator, Finset.sum_boole]
        rw [hsum]
        refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
        exact aestronglyMeasurable_const.indicator
          (measurableSet_le (measurable_pi_apply i) (measurable_orderStat j.castSucc))
      · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have hle : #{i : Fin (n + 1) | v i ≤ orderStat v j.castSucc} ≤ Fintype.card (Fin (n + 1)) :=
          Finset.card_le_univ _
        rw [Fintype.card_fin] at hle
        exact_mod_cast hle
    have hlow_int : (k : ℝ) ≤
        ∫ v, (#{i : Fin (n + 1) | v i ≤ orderStat v j.castSucc} : ℝ)
          ∂(prefixLaw μ S (n + 1)) := by
      have hconst : ∫ _ : Fin (n + 1) → ℝ, (k : ℝ) ∂(prefixLaw μ S (n + 1)) = (k : ℝ) := by
        simp
      rw [← hconst]
      refine integral_mono (integrable_const _) hint_card fun v ↦ ?_
      have hk_le : k ≤ #{i : Fin (n + 1) | v i ≤ orderStat v j.castSucc} := by
        have hsub : k = j.castSucc.val + 1 := by
          simp only [j, Fin.val_castSucc]
          exact (Nat.sub_add_cancel hk_bounds.1).symm
        rw [hsub]
        exact succ_le_card_le_orderStat v j.castSucc
      exact_mod_cast hk_le
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hdiv : (k : ℝ) / (n + 1 : ℕ) ≤
        (prefixLaw μ S (n + 1)).real
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} := by
      rw [div_le_iff₀ hn_pos, mul_comm, hid]
      exact hlow_int
    have hrank : 1 - α ≤ (k : ℝ) / (n + 1 : ℕ) := by
      simpa only [k, Nat.cast_add, Nat.cast_one] using one_sub_le_conformalQuantileRank_div α n
    exact hrank.trans hdiv
  · have htop : ∀ ω, Y n ω ∈
        splitCPPredictionSet score (fun i : Fin n ↦ S i.val ω) α (Yhat n ω) := by
      intro ω
      rw [mem_splitCPPredictionSet_iff, conformalQuantile_def,
        dite_eq_right (fun h : 1 ≤ k ∧ k ≤ n ↦ absurd h.2 hkn)]
      exact le_top
    have huniv : {ω | Y n ω ∈
        splitCPPredictionSet score (fun i : Fin n ↦ S i.val ω) α (Yhat n ω)} = Set.univ :=
      Set.eq_univ_of_forall htop
    rw [huniv, probReal_univ]
    linarith

/-- **Split Conformal Prediction Coverage Anti-Concentration Upper Bound (Lemma 1, item 2)**:
when the non-conformity scores `s_1, ..., s_{n+1}` have no ties almost surely, the marginal
coverage probability is bounded above by `1 - α + 1 / (n + 1)`. -/
theorem splitCP_coverage_upper {Ω α_pred : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α_pred]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Yhat : ℕ → Ω → α_pred} {Y : ℕ → Ω → ℝ}
    {score : α_pred → ℝ → ℝ} (hScore : Measurable (Function.uncurry score))
    {n : ℕ} (hExch : ExchangeableAt μ (fun i ω ↦ (Yhat i ω, Y i ω)) (n + 1))
    (hYhat : ∀ i : Fin (n + 1), AEMeasurable (Yhat i.val) μ)
    (hY : ∀ i : Fin (n + 1), AEMeasurable (Y i.val) μ)
    (hDistinct : ∀ᵐ ω ∂μ,
      Function.Injective (fun i : Fin (n + 1) ↦ score (Yhat i.val ω) (Y i.val ω)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    μ.real {ω | Y n ω ∈
      splitCPPredictionSet score (fun i : Fin n ↦ score (Yhat i.val ω) (Y i.val ω))
        α (Yhat n ω)} ≤ 1 - α + 1 / (n + 1 : ℝ) := by
  classical
  let S : ℕ → Ω → ℝ := fun i ω ↦ score (Yhat i ω) (Y i ω)
  have hS : ∀ i : Fin (n + 1), AEMeasurable (S i.val) μ := fun i ↦
    hScore.comp_aemeasurable ((hYhat i).prodMk (hY i))
  have hExchS : ExchangeableAt μ S (n + 1) :=
    hExch.map_values hScore fun i ↦ (hYhat i).prodMk (hY i)
  let k := conformalQuantileRank α n
  have hk_bounds := one_le_conformalQuantileRank_and_le_succ hα0 hα1 n
  by_cases hkn : k ≤ n
  · let j : Fin n := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk_bounds.1 Nat.one_pos) hkn⟩
    have hprefix_meas : AEMeasurable (fun ω (m : Fin (n + 1)) ↦ S m.val ω) μ :=
      AEMeasurable.of_eval fun m ↦ hS m
    have : IsProbabilityMeasure (prefixLaw μ S (n + 1)) := isProbabilityMeasure_prefixLaw hS
    have hE_meas : MeasurableSet
        {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} :=
      measurableSet_le (measurable_pi_apply (Fin.last n)) (measurable_orderStat j.castSucc)
    have hevent : μ.real {ω | Y n ω ∈
        splitCPPredictionSet score (fun i : Fin n ↦ S i.val ω) α (Yhat n ω)} =
        (prefixLaw μ S (n + 1)).real
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} := by
      rw [prefixLaw_def, blockLaw_def,
        map_measureReal_apply_of_aemeasurable hprefix_meas hE_meas]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_splitCPPredictionSet_iff,
        conformalQuantile_def, Fin.val_last]
      rw [dite_eq_left ⟨hk_bounds.1, hkn⟩, WithTop.coe_le_coe]
      exact le_orderStat_init_iff_le_orderStat (fun m : Fin (n + 1) ↦ S m.val ω) j
    rw [hevent]
    have hid := prefixLaw_last_le_orderStat_identity hExchS hS j.castSucc
    have hae_inj : ∀ᵐ v ∂(prefixLaw μ S (n + 1)), Function.Injective v := by
      have hset_meas : MeasurableSet {v : Fin (n + 1) → ℝ | Function.Injective v} := by
        have heq : {v : Fin (n + 1) → ℝ | Function.Injective v} =
            ⋂ (a : Fin (n + 1)) (b : Fin (n + 1)) (_ : a ≠ b),
              {v : Fin (n + 1) → ℝ | v a ≠ v b} := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun hv a b hab hveq ↦ hab (hv hveq),
            fun hv a b hveq ↦ Classical.byContradiction fun hab ↦ hv a b hab hveq⟩
        rw [heq]
        refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
          MeasurableSet.iInter fun _ ↦ ?_
        exact (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).compl
      have hcompl : {a : Fin (n + 1) → ℝ | ¬Function.Injective a} =
          {v : Fin (n + 1) → ℝ | Function.Injective v}ᶜ := rfl
      rw [ae_iff, prefixLaw_def, blockLaw_def, hcompl,
        Measure.map_apply_of_aemeasurable hprefix_meas hset_meas.compl]
      rw [ae_iff] at hDistinct
      exact hDistinct
    have hae_eq :
        (fun v : Fin (n + 1) → ℝ ↦ (#{i : Fin (n + 1) | v i ≤ orderStat v j.castSucc} : ℝ)) =ᵐ[
          prefixLaw μ S (n + 1)] fun _ ↦ (k : ℝ) := by
      filter_upwards [hae_inj] with v hv
      have hcard := card_le_orderStat_of_injective hv j.castSucc
      have hk_eq : j.castSucc.val + 1 = k := by
        simp only [j, Fin.val_castSucc]
        exact Nat.sub_add_cancel hk_bounds.1
      rw [hcard, hk_eq]
    have hint_eq :
        ∫ v, (#{i : Fin (n + 1) | v i ≤ orderStat v j.castSucc} : ℝ)
          ∂(prefixLaw μ S (n + 1)) = (k : ℝ) := by
      rw [integral_congr_ae hae_eq]
      simp
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hprob_eq :
        (prefixLaw μ S (n + 1)).real
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} =
          (k : ℝ) / (n + 1 : ℕ) := by
      rw [eq_div_iff hn_pos.ne', mul_comm, hid, hint_eq]
    rw [hprob_eq]
    have hlt := conformalQuantileRank_div_lt hα1 n
    simpa only [k, Nat.cast_add, Nat.cast_one] using hlt.le
  · have hkeq : k = n + 1 := Nat.le_antisymm hk_bounds.2 (Nat.lt_of_not_ge hkn)
    have h1 : 1 ≤ (k : ℝ) / (n + 1 : ℝ) := by
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      rw [hkeq, Nat.cast_add, Nat.cast_one, div_self hn_pos.ne']
    have hlt := conformalQuantileRank_div_lt hα1 n
    have hprob_le : μ.real {ω | Y n ω ∈
        splitCPPredictionSet score (fun i : Fin n ↦ S i.val ω) α (Yhat n ω)} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith

/-- **Asymmetric Split Conformal Prediction Marginal Coverage Guarantee**:
applying `splitCP_coverage_lower` separately to the lower and upper non-conformity scores at
levels `α_lo` and `α_hi` yields marginal coverage at least `1 - α_lo - α_hi`. -/
theorem splitCP_asym_coverage_lower {Ω α_pred : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α_pred]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Yhat : ℕ → Ω → α_pred} {Y : ℕ → Ω → ℝ}
    {scoreLo scoreHi : α_pred → ℝ → ℝ}
    (hScoreLo : Measurable (Function.uncurry scoreLo))
    (hScoreHi : Measurable (Function.uncurry scoreHi))
    {n : ℕ} (hExch : ExchangeableAt μ (fun i ω ↦ (Yhat i ω, Y i ω)) (n + 1))
    (hYhat : ∀ i : Fin (n + 1), Measurable (Yhat i.val))
    (hY : ∀ i : Fin (n + 1), Measurable (Y i.val))
    {α_lo α_hi : ℝ} (hlo0 : 0 < α_lo) (hlo1 : α_lo < 1)
    (hhi0 : 0 < α_hi) (hhi1 : α_hi < 1) :
    1 - α_lo - α_hi ≤ μ.real {ω | Y n ω ∈
      asymSplitCPPredictionSet scoreLo scoreHi
        (fun i : Fin n ↦ scoreLo (Yhat i.val ω) (Y i.val ω))
        (fun i : Fin n ↦ scoreHi (Yhat i.val ω) (Y i.val ω))
        α_lo α_hi (Yhat n ω)} := by
  let A : Set Ω := {ω | Y n ω ∈
    splitCPPredictionSet scoreLo (fun i : Fin n ↦ scoreLo (Yhat i.val ω) (Y i.val ω))
      α_lo (Yhat n ω)}
  let B : Set Ω := {ω | Y n ω ∈
    splitCPPredictionSet scoreHi (fun i : Fin n ↦ scoreHi (Yhat i.val ω) (Y i.val ω))
      α_hi (Yhat n ω)}
  have hA_meas : MeasurableSet A := by
    have hS : ∀ i : Fin (n + 1), Measurable (fun ω ↦ scoreLo (Yhat i.val ω) (Y i.val ω)) :=
      fun i ↦ hScoreLo.comp ((hYhat i).prodMk (hY i))
    have hpm : Measurable (fun ω (m : Fin (n + 1)) ↦ scoreLo (Yhat m.val ω) (Y m.val ω)) :=
      Measurable.of_eval hS
    let k := conformalQuantileRank α_lo n
    by_cases hkn : k ≤ n
    · let j : Fin n := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt
        (one_le_conformalQuantileRank_and_le_succ hlo0 hlo1 n).1 Nat.one_pos) hkn⟩
      have hEm : MeasurableSet
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} :=
        measurableSet_le (measurable_pi_apply (Fin.last n)) (measurable_orderStat j.castSucc)
      have hpre : A = (fun ω (m : Fin (n + 1)) ↦ scoreLo (Yhat m.val ω) (Y m.val ω)) ⁻¹'
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} := by
        ext ω
        simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, mem_splitCPPredictionSet_iff,
          conformalQuantile_def, Fin.val_last]
        rw [dite_eq_left ⟨(one_le_conformalQuantileRank_and_le_succ hlo0 hlo1 n).1, hkn⟩,
          WithTop.coe_le_coe]
        exact le_orderStat_init_iff_le_orderStat
          (fun m : Fin (n + 1) ↦ scoreLo (Yhat m.val ω) (Y m.val ω)) j
      rw [hpre]
      exact hEm.preimage hpm
    · have huniv : A = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
        rw [Set.mem_ofPred_eq, mem_splitCPPredictionSet_iff, conformalQuantile_def,
          dite_eq_right (fun h : 1 ≤ k ∧ k ≤ n ↦ absurd h.2 hkn)]
        exact le_top
      rw [huniv]
      exact MeasurableSet.univ
  have hB_meas : MeasurableSet B := by
    have hS : ∀ i : Fin (n + 1), Measurable (fun ω ↦ scoreHi (Yhat i.val ω) (Y i.val ω)) :=
      fun i ↦ hScoreHi.comp ((hYhat i).prodMk (hY i))
    have hpm : Measurable (fun ω (m : Fin (n + 1)) ↦ scoreHi (Yhat m.val ω) (Y m.val ω)) :=
      Measurable.of_eval hS
    let k := conformalQuantileRank α_hi n
    by_cases hkn : k ≤ n
    · let j : Fin n := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt
        (one_le_conformalQuantileRank_and_le_succ hhi0 hhi1 n).1 Nat.one_pos) hkn⟩
      have hEm : MeasurableSet
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} :=
        measurableSet_le (measurable_pi_apply (Fin.last n)) (measurable_orderStat j.castSucc)
      have hpre : B = (fun ω (m : Fin (n + 1)) ↦ scoreHi (Yhat m.val ω) (Y m.val ω)) ⁻¹'
          {v : Fin (n + 1) → ℝ | v (Fin.last n) ≤ orderStat v j.castSucc} := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_preimage, mem_splitCPPredictionSet_iff,
          conformalQuantile_def, Fin.val_last]
        rw [dite_eq_left ⟨(one_le_conformalQuantileRank_and_le_succ hhi0 hhi1 n).1, hkn⟩,
          WithTop.coe_le_coe]
        exact le_orderStat_init_iff_le_orderStat
          (fun m : Fin (n + 1) ↦ scoreHi (Yhat m.val ω) (Y m.val ω)) j
      rw [hpre]
      exact hEm.preimage hpm
    · have huniv : B = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
        rw [Set.mem_ofPred_eq, mem_splitCPPredictionSet_iff, conformalQuantile_def,
          dite_eq_right (fun h : 1 ≤ k ∧ k ≤ n ↦ absurd h.2 hkn)]
        exact le_top
      rw [huniv]
      exact MeasurableSet.univ
  have hlowA : 1 - α_lo ≤ μ.real A :=
    splitCP_coverage_lower hScoreLo hExch (fun i ↦ (hYhat i).aemeasurable)
      (fun i ↦ (hY i).aemeasurable) hlo0 hlo1
  have hlowB : 1 - α_hi ≤ μ.real B :=
    splitCP_coverage_lower hScoreHi hExch (fun i ↦ (hYhat i).aemeasurable)
      (fun i ↦ (hY i).aemeasurable) hhi0 hhi1
  have hcomplA : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA_meas
  have hcomplB : μ.real Bᶜ = 1 - μ.real B := probReal_compl_eq_one_sub hB_meas
  have hcomplAB : μ.real (A ∩ B)ᶜ = 1 - μ.real (A ∩ B) :=
    probReal_compl_eq_one_sub (hA_meas.inter hB_meas)
  have hunion : μ.real (Aᶜ ∪ Bᶜ) ≤ μ.real Aᶜ + μ.real Bᶜ := measureReal_union_le Aᶜ Bᶜ
  have hdeMorgan : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
  have hgoal : {ω | Y n ω ∈
      asymSplitCPPredictionSet scoreLo scoreHi
        (fun i : Fin n ↦ scoreLo (Yhat i.val ω) (Y i.val ω))
        (fun i : Fin n ↦ scoreHi (Yhat i.val ω) (Y i.val ω))
        α_lo α_hi (Yhat n ω)} = A ∩ B := rfl
  rw [hgoal]
  rw [hdeMorgan] at hcomplAB
  linarith

end Papers.arxiv_2410_05263
