module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjie Fan, Matteo Sesia, "Interpretable
   Multivariate Conformal Prediction with Fast Transductive Standardization", arXiv:2512.15383
   (v1), https://arxiv.org/abs/2512.15383v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2512_15383.StandardizationStats
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Exchangeable Score Coverage, Conditional Exchangeability, and Baseline Prediction Sets

Finite-sample lower and upper marginal coverage bounds for scalar and multivariate conformal
prediction under score exchangeability and conditional exchangeability, permutation-invariant and
data-splitting conditional exchangeability criteria, and finite-sample coverage guarantees for
Bonferroni, unscaled $\ell_\infty$, population-oracle, data-splitting, and transductive-oracle
prediction sets for `arXiv:2512.15383v1` under standard Lean axioms.

## Main declarations

- `prob_real_mono_ae`, `prob_real_congr_ae`: almost-sure monotonicity and congruence of
  `P.real` without measurability assumptions on events.
- `swappedJointScoreLaw_eq_of_exchangeableFamily`, `exchangeable_scores_coverage_ge`,
  `distinct_all_of_distinct_calib`, `exchangeable_scores_coverage_le`: split conformal lower and
  tight upper coverage bounds under `TauCeti.Probability.ExchangeableFamily`.
- `fixed_transformation_coverage_ge`, `fixed_transformation_coverage_le`,
  `fixed_transformation_coverage_le_of_full_distinct`: fixed dimension-reduction coverage bounds.
- `CondExchangeableScores`, `exchangeableFamily_of_condExchangeableScores`,
  `cond_transformation_coverage_ae_ge`, `cond_transformation_coverage_ge`,
  `cond_transformation_coverage_le`, `condExchangeableScores_of_permInvariant`,
  `condExchangeableScores_of_indep`: conditional exchangeability theory and random transformation
  coverage bounds.
- `bonferroniPredSet_coverage_ge`, `unscaledMaxPredSet_coverage_ge`,
  `popOraclePredSet_coverage_ge`, `dataSplitPredSet_coverage_ge`, `oraclePredSet_coverage_ge`:
  finite-sample marginal coverage guarantees for baseline and oracle prediction sets.

## Source correspondence

- `body.tex:146`, `supplementary.tex:21-32`:
  `bonferroniPredSet_coverage_ge`.
- `body.tex:156-162`, `supplementary.tex:263-279`:
  `exchangeable_scores_coverage_ge`, `distinct_all_of_distinct_calib`,
  `exchangeable_scores_coverage_le`, `fixed_transformation_coverage_ge`,
  `fixed_transformation_coverage_le`, `CondExchangeableScores`,
  `exchangeableFamily_of_condExchangeableScores`, `cond_transformation_coverage_ae_ge`,
  `cond_transformation_coverage_ge`, `cond_transformation_coverage_le`.
- `body.tex:169`, `supplementary.tex:34-43`:
  `unscaledMaxPredSet_coverage_ge`.
- `body.tex:202`: `popOraclePredSet_coverage_ge`.
- `body.tex:221-223`, `supplementary.tex:68-86`:
  `condExchangeableScores_of_indep`, `dataSplitPredSet_coverage_ge`.
- `body.tex:244-245`:
  `condExchangeableScores_of_permInvariant`, `oraclePredSet_coverage_ge`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2512_15383

/-! ### Probability Monotonicity and Exchangeable Score Coverage -/

section ExchangeableScores

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Almost-sure event inclusion implies monotonicity of `P.real` without measurability hypotheses
on the events. -/
theorem prob_real_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) : P.real A ≤ P.real B := by
  classical
  have hN : P {ω | ¬ (ω ∈ A → ω ∈ B)} = 0 := ae_iff.mp h
  have hsub : A ⊆ B ∪ {ω | ¬ (ω ∈ A → ω ∈ B)} := fun ω hA ↦
    if hB : ω ∈ B then Or.inl hB else Or.inr fun hAB ↦ hB (hAB hA)
  have hle : P A ≤ P B :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hN, add_zero]))
  exact ENNReal.toReal_mono (measure_ne_top P B) hle

/-- Almost-sure event equivalence implies equality of `P.real` without measurability. -/
theorem prob_real_congr_ae {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B) : P.real A = P.real B :=
  le_antisymm (prob_real_mono_ae (h.mono fun _ hω ↦ hω.mp))
    (prob_real_mono_ae (h.mono fun _ hω ↦ hω.mpr))

/-- Under `TauCeti.Probability.ExchangeableFamily`, swapping any calibration index `i` with the
test index `Fin.last n` preserves the joint score law. -/
theorem swappedJointScoreLaw_eq_of_exchangeableFamily {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} (hS : ∀ i, Measurable (S i))
    (hexch : TauCeti.Probability.ExchangeableFamily P S) (i : Fin n) :
    Statistics.swappedJointScoreLaw P S i = Statistics.jointScoreLaw P S := by
  rw [Statistics.swappedJointScoreLaw_def, Statistics.jointScoreLaw_def]
  exact hexch.map_eq_of_injective (fun j ↦ (hS j).aemeasurable)
    (Equiv.swap i.castSucc (Fin.last n)).injective Function.injective_id

/-- Split conformal lower coverage bound for an exchangeable score family. -/
theorem exchangeable_scores_coverage_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hS : ∀ i, Measurable (S i)) (hexch : TauCeti.Probability.ExchangeableFamily P S) :
    1 - α ≤ P.real {ω | (S (Fin.last n) ω : EReal) ≤
      conformalQuantile α (fun i : Fin n ↦ S i.castSucc ω)} := by
  have hcov := Statistics.split_conformal_coverage_ge P hα hS
    (swappedJointScoreLaw_eq_of_exchangeableFamily hS hexch)
  simpa only [conformalQuantile_def, uniformCalibWeight_def, uniformTestWeight_def] using hcov

/-- When $n > 1$ and $S$ is an exchangeable family of measurable real scores, almost-sure
calibration distinctness implies almost-sure pairwise distinctness of all $n + 1$ scores. -/
theorem distinct_all_of_distinct_calib {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    {S : Fin (n + 1) → Ω → ℝ} (hS : ∀ i, Measurable (S i))
    (hexch : TauCeti.Probability.ExchangeableFamily P S)
    (hdist : ∀ᵐ ω ∂P, Pairwise fun i₁ i₂ : Fin n ↦ S i₁.castSucc ω ≠ S i₂.castSucc ω) :
    ∀ᵐ ω ∂P, Pairwise fun j₁ j₂ : Fin (n + 1) ↦ S j₁ ω ≠ S j₂ ω := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hdiag : MeasurableSet {f : Fin 2 → ℝ | f 0 = f 1} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hzero01 : P {ω | S i₀.castSucc ω = S i₁.castSucc ω} = 0 := by
    simpa only [not_ne_iff] using ae_iff.mp (hdist.mono fun _ hω ↦ hω hi₀₁)
  have hpairs : ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → ∀ᵐ ω ∂P, S j₁ ω ≠ S j₂ ω := fun j₁ j₂ hj ↦ by
    let k : Fin 2 → Fin (n + 1) := ![j₁, j₂]
    let l : Fin 2 → Fin (n + 1) := ![i₀.castSucc, i₁.castSucc]
    have hk : Function.Injective k := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        [rfl; exact absurd (by simpa [k] using hab) hj;
         exact absurd (by simpa [k] using hab.symm) hj; rfl]
    have hl : Function.Injective l := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        [rfl; exact absurd (Fin.castSucc_injective n (by simpa [l] using hab)) hi₀₁;
         exact absurd (Fin.castSucc_injective n (by simpa [l] using hab.symm)) hi₀₁; rfl]
    have hmap := hexch.map_eq_of_injective (fun j ↦ (hS j).aemeasurable) hk hl
    have hm_k : Measurable (fun ω a ↦ S (k a) ω) := Measurable.of_eval fun a ↦ hS (k a)
    have hm_l : Measurable (fun ω a ↦ S (l a) ω) := Measurable.of_eval fun a ↦ hS (l a)
    have hzero : P {ω | S j₁ ω = S j₂ ω} = 0 := by
      rw [show {ω | S j₁ ω = S j₂ ω} =
            (fun ω a ↦ S (k a) ω) ⁻¹' {f : Fin 2 → ℝ | f 0 = f 1} by ext ω; simp [k],
        ← Measure.map_apply hm_k hdiag, hmap, Measure.map_apply hm_l hdiag,
        show (fun ω a ↦ S (l a) ω) ⁻¹' {f : Fin 2 → ℝ | f 0 = f 1} =
            {ω | S i₀.castSucc ω = S i₁.castSucc ω} by ext ω; simp [l], hzero01]
    rw [ae_iff]; simpa only [not_ne_iff] using hzero
  exact (Filter.eventually_all.mpr fun j₁ ↦ Filter.eventually_all.mpr fun j₂ ↦
    if hj : j₁ = j₂ then Filter.Eventually.of_forall fun _ h ↦ (h hj).elim
    else (hpairs j₁ j₂ hj).mono fun _ h _ ↦ h).mono fun _ h j₁ j₂ hj ↦ h j₁ j₂ hj

private lemma coe_le_conformalQuantile_iff_card_lt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {sCal : Fin n → ℝ} {y : ℝ} :
    (y : EReal) ≤ conformalQuantile α sCal ↔ #{i : Fin n | sCal i < y} < conformalRank n α := by
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot; rw [not_lt] at hnot
    have hSne : (Finset.univ.filter fun i : Fin n ↦ sCal i < y).Nonempty :=
      Finset.card_pos.mp ((conformalRank_pos hα).trans_le hnot)
    let t : ℝ := (Finset.univ.filter fun i : Fin n ↦ sCal i < y).sup' hSne sCal
    have ht_lt : t < y := (Finset.sup'_lt_iff hSne).mpr fun _ hi ↦ (Finset.mem_filter.mp hi).2
    have hcard_le : #{i : Fin n | sCal i < y} ≤ #{i : Fin n | sCal i ≤ t} :=
      Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.le_sup' _ hi⟩
    exact not_le_of_gt ht_lt (EReal.coe_le_coe_iff.mp
      (hle.trans ((conformalQuantile_le_coe_iff hα sCal t).mpr (hnot.trans hcard_le))))
  · rw [conformalQuantile_def, Statistics.coe_le_weightedConformalQuantile_iff
      (fun i ↦ by rw [uniformCalibWeight_apply]; positivity) (sub_pos.mpr hα.2)]
    intro I hI
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hrank_le : conformalRank n α ≤ #I := by
      rw [conformalRank_def, Nat.ceil_le]
      simp only [uniformCalibWeight_apply, Finset.sum_const, nsmul_eq_mul] at hI
      rwa [show (#I : ℝ) * (1 / ((n : ℝ) + 1)) = (#I : ℝ) / ((n : ℝ) + 1) by ring,
        le_div_iff₀ hn_pos] at hI
    obtain ⟨i, hiI, hi_not⟩ := Finset.not_subset.mp
      fun hsub : I ⊆ Finset.univ.filter (fun i ↦ sCal i < y) ↦
        not_le_of_gt (hlt.trans_le hrank_le) (Finset.card_le_card hsub)
    exact ⟨i, hiI, not_lt.mp fun hlt_i ↦
      hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt_i⟩)⟩

private lemma sum_indicator_cov_eq_conformalRank {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : 1 / α - 1 ≤ (n : ℝ)) {r : Fin (n + 1) → ℝ} (hr : Function.Injective r) :
    (∑ j : Fin (n + 1), if (r j : EReal) ≤ conformalQuantile α
        (fun i : Fin n ↦ r (Equiv.swap j (Fin.last n) i.castSucc))
      then (1 : ℝ) else 0) = (conformalRank n α : ℝ) := by
  classical
  have hrank_le : conformalRank n α ≤ n := by
    rw [conformalRank_def, Nat.ceil_le]
    nlinarith [(div_le_iff₀ hα.1).mp (sub_le_iff_le_add.mp hfin)]
  have hiff : ∀ j : Fin (n + 1),
      ((r j : EReal) ≤ conformalQuantile α
          (fun i : Fin n ↦ r (Equiv.swap j (Fin.last n) i.castSucc))) ↔
        #{m : Fin (n + 1) | r m < r j} < conformalRank n α := fun j ↦ by
    let σ := Equiv.swap j (Fin.last n)
    rw [coe_le_conformalQuantile_iff_card_lt hα]
    let emb : Fin n ↪ Fin (n + 1) :=
      ⟨fun i ↦ σ i.castSucc, σ.injective.comp (Fin.castSucc_injective n)⟩
    have hmap : (Finset.univ.filter fun i : Fin n ↦ r (σ i.castSucc) < r j).map emb =
        Finset.univ.filter fun m : Fin (n + 1) ↦ r m < r j := by
      ext m; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      refine ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hm ↦ ?_⟩
      obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last fun h : σ m = Fin.last n ↦
        (fun h' : m = j ↦ lt_irrefl _ (h' ▸ hm)) (by simpa [σ] using congrArg σ h)
      have hσi : σ i.castSucc = m := by rw [hi]; exact Equiv.swap_apply_self j (Fin.last n) m
      exact ⟨i, hσi.symm ▸ hm, hσi⟩
    rw [← hmap, Finset.card_map]
  let S_lt : Fin (n + 1) → Finset (Fin (n + 1)) := fun j ↦ Finset.univ.filter fun m ↦ r m < r j
  let rk : Fin (n + 1) → Fin (n + 1) := fun j ↦ ⟨#(S_lt j), by
    have hne_u : S_lt j ≠ Finset.univ := fun hu ↦
      (by simp [S_lt] : j ∉ S_lt j) (hu.symm ▸ Finset.mem_univ j)
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)⟩
  have hstrict_lt : ∀ {a b : Fin (n + 1)}, r a < r b → #(S_lt a) < #(S_lt b) := fun {a b} hab ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun m hm ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2.trans hab⟩,
       fun heq ↦ lt_irrefl _ (Finset.mem_filter.mp
        (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩ : a ∈ S_lt a)).2⟩)
  have hrk_inj : Function.Injective rk := fun j₁ j₂ heq ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (hr.ne hne) with hlt | hgt
    · exact (hstrict_lt hlt).ne (congrArg Fin.val heq)
    · exact (hstrict_lt hgt).ne (congrArg Fin.val heq).symm
  let e : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective rk (Finite.injective_iff_bijective.mp hrk_inj)
  have hsum : (∑ j : Fin (n + 1), if (r j : EReal) ≤ conformalQuantile α
        (fun i : Fin n ↦ r (Equiv.swap j (Fin.last n) i.castSucc)) then (1 : ℝ) else 0) =
      ∑ k : Fin (n + 1), if (k : ℕ) < conformalRank n α then (1 : ℝ) else 0 := by
    simp_rw [show ∀ j : Fin (n + 1), (if (r j : EReal) ≤ conformalQuantile α
          (fun i : Fin n ↦ r (Equiv.swap j (Fin.last n) i.castSucc)) then (1 : ℝ) else 0) =
        (if (e j : ℕ) < conformalRank n α then (1 : ℝ) else 0) from
      fun j ↦ if_congr (hiff j) rfl rfl]
    exact Equiv.sum_comp e fun k ↦ if (k : ℕ) < conformalRank n α then (1 : ℝ) else 0
  rw [hsum, Finset.sum_boole]
  let embRank : Fin (conformalRank n α) ↪ Fin (n + 1) :=
    ⟨fun m ↦ ⟨m.1, m.2.trans_le (Nat.le_succ_of_le hrank_le)⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hbij : (Finset.univ.filter fun k : Fin (n + 1) ↦ (k : ℕ) < conformalRank n α) =
      (Finset.univ : Finset (Fin (conformalRank n α))).map embRank := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embRank]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Tight split conformal upper coverage bound $1 - \alpha + 1 / (n + 1)$ for an exchangeable
score family whose $n + 1$ values are almost surely pairwise distinct. -/
theorem exchangeable_scores_coverage_le {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hS : ∀ i, Measurable (S i)) (hexch : TauCeti.Probability.ExchangeableFamily P S)
    (hdist : ∀ᵐ ω ∂P, Pairwise fun j₁ j₂ : Fin (n + 1) ↦ S j₁ ω ≠ S j₂ ω) :
    P.real {ω | (S (Fin.last n) ω : EReal) ≤
      conformalQuantile α (fun i : Fin n ↦ S i.castSucc ω)} ≤ 1 - α + 1 / ((n : ℝ) + 1) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hfin : 1 / α - 1 ≤ (n : ℝ)
  · let covSet : Set (Fin (n + 1) → ℝ) :=
      {r | (r (Fin.last n) : EReal) ≤ conformalQuantile α (fun i : Fin n ↦ r i.castSucc)}
    have hcov_meas : MeasurableSet covSet := by
      simpa only [covSet, conformalQuantile_def] using
        Statistics.measurableSet_le_weightedConformalQuantile
          (fun i ↦ by rw [uniformCalibWeight_apply]; positivity) (sub_pos.mpr hα.2)
          (fun i ↦ measurable_pi_apply i.castSucc) (measurable_pi_apply (Fin.last n))
    let φ : Fin (n + 1) → Ω → Fin (n + 1) → ℝ := fun j ω k ↦ S (Equiv.swap j (Fin.last n) k) ω
    have hφ_meas : ∀ j, Measurable (φ j) :=
      fun j ↦ Measurable.of_eval fun k ↦ hS (Equiv.swap j (Fin.last n) k)
    have hprob_eq : ∀ j : Fin (n + 1),
        (∫ ω, ((φ j) ⁻¹' covSet).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
          P.real {ω | (S (Fin.last n) ω : EReal) ≤
            conformalQuantile α (fun i : Fin n ↦ S i.castSucc ω)} := fun j ↦ by
      have hmap_eq : P.map (φ j) = P.map (fun ω k ↦ S k ω) :=
        hexch.map_eq_of_injective (fun k ↦ (hS k).aemeasurable)
          (Equiv.swap j (Fin.last n)).injective Function.injective_id
      rw [integral_indicator_const _ (hcov_meas.preimage (hφ_meas j)), smul_eq_mul, mul_one,
        ← map_measureReal_apply (hφ_meas j) hcov_meas, hmap_eq,
        map_measureReal_apply (Measurable.of_eval hS) hcov_meas]; rfl
    have hsum_ae : (fun ω ↦ ∑ j : Fin (n + 1),
        ((φ j) ⁻¹' covSet).indicator (fun _ ↦ (1 : ℝ)) ω) =ᵐ[P]
        fun _ ↦ (conformalRank n α : ℝ) := by
      filter_upwards [hdist] with ω hω
      simp_rw [show ∀ j : Fin (n + 1), ((φ j) ⁻¹' covSet).indicator (fun _ ↦ (1 : ℝ)) ω =
          if (S j ω : EReal) ≤ conformalQuantile α
              (fun i : Fin n ↦ S (Equiv.swap j (Fin.last n) i.castSucc) ω)
          then (1 : ℝ) else 0 from fun j ↦ by simp [φ, covSet, Set.indicator_apply]]
      exact sum_indicator_cov_eq_conformalRank hα hfin fun a b hab ↦
        by_contra fun hne ↦ hω hne hab
    have hsum_int : ((n : ℝ) + 1) * P.real {ω | (S (Fin.last n) ω : EReal) ≤
        conformalQuantile α (fun i : Fin n ↦ S i.castSucc ω)} = (conformalRank n α : ℝ) := by
      have h1 := integral_congr_ae hsum_ae
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_const _).indicator (hcov_meas.preimage (hφ_meas j)),
        integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      simp_rw [hprob_eq] at h1
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one] using h1
    have hceil_lt : (conformalRank n α : ℝ) ≤ (1 - α) * ((n : ℝ) + 1) + 1 := by
      rw [conformalRank_def]
      exact (Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hα.2.le) hn_pos.le)).le
    have hmul_le : ((n : ℝ) + 1) * P.real {ω | (S (Fin.last n) ω : EReal) ≤
          conformalQuantile α (fun i : Fin n ↦ S i.castSucc ω)} ≤
        ((n : ℝ) + 1) * (1 - α + 1 / ((n : ℝ) + 1)) := by
      rw [hsum_int, show ((n : ℝ) + 1) * (1 - α + 1 / ((n : ℝ) + 1)) =
        (1 - α) * ((n : ℝ) + 1) + 1 by field_simp [hn_pos.ne']]; exact hceil_lt
    exact le_of_mul_le_mul_left hmul_le hn_pos
  · rw [not_le] at hfin
    have h1 : α * ((n : ℝ) + 1) < 1 := by
      linarith [(lt_div_iff₀ hα.1).mp (by linarith : (n : ℝ) + 1 < 1 / α)]
    exact measureReal_le_one.trans (by linarith [(lt_div_iff₀ hn_pos).mpr h1])

end ExchangeableScores

/-! ### Fixed Dimension-Reduction Coverage and Conditional Exchangeability -/

section FixedAndConditionalTransformation

variable {Ω X Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {d n : ℕ}

private lemma exchangeableFamily_comp_fixed {α₀ β₀ : Type*} [MeasurableSpace α₀]
    [MeasurableSpace β₀] {P : Measure Ω} {E : Fin (n + 1) → Ω → α₀} {Φ : α₀ → β₀}
    (hE_meas : ∀ i, Measurable (E i)) (hΦ_meas : Measurable Φ)
    (hexch : TauCeti.Probability.ExchangeableFamily P E) :
    TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ Φ (E i ω)) := by
  refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
  have hmap : ∀ idx : Fin m → Fin (n + 1),
      TauCeti.Probability.blockLaw P (fun i ω ↦ Φ (E i ω)) idx =
        (TauCeti.Probability.blockLaw P E idx).map (fun e a ↦ Φ (e a)) := fun idx ↦ by
    have hmΦ : Measurable (fun (e : Fin m → α₀) (a : Fin m) ↦ Φ (e a)) :=
      Measurable.of_eval fun a ↦ hΦ_meas.comp (measurable_pi_apply a)
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_map hmΦ (Measurable.of_eval fun a ↦ hE_meas (idx a))]; rfl
  rw [hmap k, hmap l, hexch.blockLaw_eq k l hk hl]

/-- Fixed dimension-reduction lower coverage bound: when $E^1, \dots, E^{n+1}$ are exchangeable
and $\Phi : \mathbb{R}^d \to \mathbb{R}$ is fixed and measurable, `scalarPredSet` has marginal
coverage at least $1 - \alpha$. -/
theorem fixed_transformation_coverage_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {Φ : (Fin d → ℝ) → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hE_meas : ∀ i, Measurable (fun ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hΦ_meas : Measurable Φ)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ scalarPredSet EFn Φ
      (fun i : Fin n ↦ Φ (EFn (XObs i.castSucc ω) (YObs i.castSucc ω))) α
      (XObs (Fin.last n) ω)} := by
  simpa only [mem_scalarPredSet_iff, Function.comp_def] using
    exchangeable_scores_coverage_ge hα (fun i ↦ hΦ_meas.comp (hE_meas i))
      (exchangeableFamily_comp_fixed hE_meas hΦ_meas hexch)

/-- Fixed dimension-reduction upper coverage bound when all $n + 1$ transformed scores are almost
surely pairwise distinct. -/
theorem fixed_transformation_coverage_le_of_full_distinct {P : Measure Ω} [IsProbabilityMeasure P]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {Φ : (Fin d → ℝ) → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hE_meas : ∀ i, Measurable (fun ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hΦ_meas : Measurable Φ)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hdist : ∀ᵐ ω ∂P, Pairwise fun j₁ j₂ : Fin (n + 1) ↦
      Φ (EFn (XObs j₁ ω) (YObs j₁ ω)) ≠ Φ (EFn (XObs j₂ ω) (YObs j₂ ω))) :
    P.real {ω | YObs (Fin.last n) ω ∈ scalarPredSet EFn Φ
      (fun i : Fin n ↦ Φ (EFn (XObs i.castSucc ω) (YObs i.castSucc ω))) α
      (XObs (Fin.last n) ω)} ≤ 1 - α + 1 / ((n : ℝ) + 1) := by
  simpa only [mem_scalarPredSet_iff, Function.comp_def] using
    exchangeable_scores_coverage_le hα (fun i ↦ hΦ_meas.comp (hE_meas i))
      (exchangeableFamily_comp_fixed hE_meas hΦ_meas hexch) hdist

/-- Fixed dimension-reduction upper coverage bound when $n > 1$ and the $n$ calibration scores
$S^1, \dots, S^n$ are almost surely pairwise distinct. -/
theorem fixed_transformation_coverage_le {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {Φ : (Fin d → ℝ) → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hE_meas : ∀ i, Measurable (fun ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hΦ_meas : Measurable Φ)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hdist : ∀ᵐ ω ∂P, Pairwise fun i₁ i₂ : Fin n ↦
      Φ (EFn (XObs i₁.castSucc ω) (YObs i₁.castSucc ω)) ≠
        Φ (EFn (XObs i₂.castSucc ω) (YObs i₂.castSucc ω))) :
    P.real {ω | YObs (Fin.last n) ω ∈ scalarPredSet EFn Φ
      (fun i : Fin n ↦ Φ (EFn (XObs i.castSucc ω) (YObs i.castSucc ω))) α
      (XObs (Fin.last n) ω)} ≤ 1 - α + 1 / ((n : ℝ) + 1) :=
  fixed_transformation_coverage_le_of_full_distinct hα hE_meas hΦ_meas hexch
    (distinct_all_of_distinct_calib hn (fun i ↦ hΦ_meas.comp (hE_meas i))
      (exchangeableFamily_comp_fixed hE_meas hΦ_meas hexch) hdist)

/-- Conditional exchangeability of real non-conformity scores $S^1, \dots, S^{n+1}$ given a random
parameter $Z : \Omega \to \Theta$, formulated via `ProbabilityTheory.condDistrib`. -/
def CondExchangeableScores (P : Measure Ω) [IsFiniteMeasure P]
    (S : Fin (n + 1) → Ω → ℝ) (Z : Ω → Θ) : Prop :=
  ∀ᵐ θ ∂(P.map Z), TauCeti.Probability.ExchangeableFamily
    (ProbabilityTheory.condDistrib (fun ω i ↦ S i ω) Z P θ) (fun i s ↦ s i)

theorem condExchangeableScores_def (P : Measure Ω) [IsFiniteMeasure P]
    (S : Fin (n + 1) → Ω → ℝ) (Z : Ω → Θ) :
    CondExchangeableScores P S Z = (∀ᵐ θ ∂(P.map Z), TauCeti.Probability.ExchangeableFamily
      (ProbabilityTheory.condDistrib (fun ω i ↦ S i ω) Z P θ) (fun i s ↦ s i)) := by rfl

@[simp, grind =]
theorem condExchangeableScores_iff {P : Measure Ω} [IsFiniteMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {Z : Ω → Θ} :
    CondExchangeableScores P S Z ↔ ∀ᵐ θ ∂(P.map Z), TauCeti.Probability.ExchangeableFamily
      (ProbabilityTheory.condDistrib (fun ω i ↦ S i ω) Z P θ) (fun i s ↦ s i) := by rfl

/-- Conditional exchangeability of $(S^1, \dots, S^{n+1})$ given $Z$ implies marginal
exchangeability of $(S^1, \dots, S^{n+1})$. -/
theorem exchangeableFamily_of_condExchangeableScores {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {Z : Ω → Θ} (hZ : Measurable Z) (hS : ∀ i, Measurable (S i))
    (hcond : CondExchangeableScores P S Z) :
    TauCeti.Probability.ExchangeableFamily P S := by
  have hS_vec : Measurable (fun ω i ↦ S i ω) := Measurable.of_eval hS
  let κ := ProbabilityTheory.condDistrib (fun ω i ↦ S i ω) Z P
  refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
  have hproj_k : Measurable (fun (s : Fin (n + 1) → ℝ) (a : Fin m) ↦ s (k a)) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (k a)
  have hproj_l : Measurable (fun (s : Fin (n + 1) → ℝ) (a : Fin m) ↦ s (l a)) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (l a)
  have hblock : ∀ idx : Fin m → Fin (n + 1),
      Measurable (fun (s : Fin (n + 1) → ℝ) (a : Fin m) ↦ s (idx a)) →
      TauCeti.Probability.blockLaw P S idx =
        (κ.map (fun s a ↦ s (idx a))) ∘ₘ (P.map Z) := fun idx hproj ↦ by
    have hcomp : P.map (fun ω a ↦ S (idx a) ω) =
        (P.map (fun ω i ↦ S i ω)).map (fun s a ↦ s (idx a)) := (Measure.map_map hproj hS_vec).symm
    rw [TauCeti.Probability.blockLaw_def, hcomp,
      ← ProbabilityTheory.condDistrib_comp_map hZ.aemeasurable hS_vec.aemeasurable,
      Measure.map_comp _ _ hproj]
  rw [hblock k hproj_k, hblock l hproj_l]
  refine Measure.comp_congr ?_
  filter_upwards [hcond] with θ hθ
  rw [Kernel.map_apply _ hproj_k, Kernel.map_apply _ hproj_l]
  simpa only [TauCeti.Probability.blockLaw_def] using hθ.blockLaw_eq k l hk hl

/-- Almost-sure conditional coverage at least $1 - \alpha$ under `CondExchangeableScores`. -/
theorem cond_transformation_coverage_ae_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin (n + 1) → Ω → ℝ} {Z : Ω → Θ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hcond : CondExchangeableScores P S Z) :
    ∀ᵐ θ ∂(P.map Z), 1 - α ≤
      (ProbabilityTheory.condDistrib (fun ω i ↦ S i ω) Z P θ).real
        {s | (s (Fin.last n) : EReal) ≤
          conformalQuantile α (fun i : Fin n ↦ s i.castSucc)} := by
  filter_upwards [hcond] with θ hθ
  exact exchangeable_scores_coverage_ge hα (fun i ↦ measurable_pi_apply i) hθ

/-- Marginal lower coverage bound for a random transformation $\Phi(Z(\omega), \cdot)$ under
`CondExchangeableScores`. -/
theorem cond_transformation_coverage_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {Φ : Θ → (Fin d → ℝ) → ℝ} {Z : Ω → Θ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hZ : Measurable Z)
    (hS_meas : ∀ i, Measurable (fun ω ↦ Φ (Z ω) (EFn (XObs i ω) (YObs i ω))))
    (hcond : CondExchangeableScores P (fun i ω ↦ Φ (Z ω) (EFn (XObs i ω) (YObs i ω))) Z) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ scalarPredSet EFn (Φ (Z ω))
      (fun i : Fin n ↦ Φ (Z ω) (EFn (XObs i.castSucc ω) (YObs i.castSucc ω))) α
      (XObs (Fin.last n) ω)} := by
  simpa only [mem_scalarPredSet_iff] using exchangeable_scores_coverage_ge hα hS_meas
    (exchangeableFamily_of_condExchangeableScores hZ hS_meas hcond)

/-- Marginal upper coverage bound for a random transformation $\Phi(Z(\omega), \cdot)$ under
`CondExchangeableScores` when $n > 1$ and calibration scores are almost surely distinct. -/
theorem cond_transformation_coverage_le {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {Φ : Θ → (Fin d → ℝ) → ℝ} {Z : Ω → Θ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hZ : Measurable Z)
    (hS_meas : ∀ i, Measurable (fun ω ↦ Φ (Z ω) (EFn (XObs i ω) (YObs i ω))))
    (hcond : CondExchangeableScores P (fun i ω ↦ Φ (Z ω) (EFn (XObs i ω) (YObs i ω))) Z)
    (hdist : ∀ᵐ ω ∂P, Pairwise fun i₁ i₂ : Fin n ↦
      Φ (Z ω) (EFn (XObs i₁.castSucc ω) (YObs i₁.castSucc ω)) ≠
        Φ (Z ω) (EFn (XObs i₂.castSucc ω) (YObs i₂.castSucc ω))) :
    P.real {ω | YObs (Fin.last n) ω ∈ scalarPredSet EFn (Φ (Z ω))
      (fun i : Fin n ↦ Φ (Z ω) (EFn (XObs i.castSucc ω) (YObs i.castSucc ω))) α
      (XObs (Fin.last n) ω)} ≤ 1 - α + 1 / ((n : ℝ) + 1) := by
  have hexch := exchangeableFamily_of_condExchangeableScores hZ hS_meas hcond
  simpa only [mem_scalarPredSet_iff] using exchangeable_scores_coverage_le hα hS_meas hexch
    (distinct_all_of_distinct_calib hn hS_meas hexch hdist)

private lemma exchangeableFamily_coord_of_perm_invariant {α₀ : Type*} [MeasurableSpace α₀]
    {ν : Measure (Fin (n + 1) → α₀)}
    (hperm : ∀ π : Equiv.Perm (Fin (n + 1)), ν.map (fun s i ↦ s (π i)) = ν) :
    TauCeti.Probability.ExchangeableFamily ν (fun i s ↦ s i) := by
  refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair k l hk hl
  have hproj_k : Measurable (fun (s : Fin (n + 1) → α₀) (a : Fin m) ↦ s (k a)) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (k a)
  have hperm_m : Measurable (fun (s : Fin (n + 1) → α₀) (i : Fin (n + 1)) ↦ s (π i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (π i)
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
  nth_rw 1 [← hperm π]
  rw [Measure.map_map hproj_k hperm_m]
  congr 1; ext s a; simp [hπ a]

/-- Permutation-invariant summary statistics $g(E^1, \dots, E^{n+1})$ of exchangeable residuals
preserve both marginal and conditional exchangeability of $S^i = \Phi(g(E), E^i)$. -/
theorem condExchangeableScores_of_permInvariant {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Fin (n + 1) → Ω → Fin d → ℝ} (hE_meas : ∀ i, Measurable (E i))
    (hexch : TauCeti.Probability.ExchangeableFamily P E)
    {g : (Fin (n + 1) → Fin d → ℝ) → Θ} (hg_meas : Measurable g)
    (hg_perm : ∀ (e : Fin (n + 1) → Fin d → ℝ) (π : Equiv.Perm (Fin (n + 1))), g (e ∘ π) = g e)
    {Φ : Θ → (Fin d → ℝ) → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ)) :
    TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ Φ (g (fun k ↦ E k ω)) (E i ω)) ∧
      CondExchangeableScores P
        (fun i ω ↦ Φ (g (fun k ↦ E k ω)) (E i ω)) (fun ω ↦ g (fun k ↦ E k ω)) := by
  let Z : Ω → Θ := fun ω ↦ g (fun k ↦ E k ω)
  let S : Fin (n + 1) → Ω → ℝ := fun i ω ↦ Φ (Z ω) (E i ω)
  have hE_vec : Measurable (fun ω k ↦ E k ω) := Measurable.of_eval hE_meas
  have hZ_meas : Measurable Z := hg_meas.comp hE_vec
  have hS_meas : ∀ i, Measurable (S i) := fun i ↦ hΦ_meas.comp (hZ_meas.prodMk (hE_meas i))
  have hS_vec : Measurable (fun ω i ↦ S i ω) := Measurable.of_eval hS_meas
  have hcond : CondExchangeableScores P S Z := by
    rw [condExchangeableScores_iff]
    have hfor_pi : ∀ π : Equiv.Perm (Fin (n + 1)), ∀ᵐ θ ∂(P.map Z),
        (ProbabilityTheory.condDistrib (fun ω i ↦ S i ω) Z P θ).map (fun s i ↦ s (π i)) =
          ProbabilityTheory.condDistrib (fun ω i ↦ S i ω) Z P θ := fun π ↦ by
      have hperm_s : Measurable (fun (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) ↦ s (π i)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply (π i)
      let H : (Fin (n + 1) → Fin d → ℝ) → Θ × (Fin (n + 1) → ℝ) :=
        fun e ↦ (g e, fun i ↦ Φ (g e) (e i))
      have hH_meas : Measurable H := hg_meas.prodMk
        (Measurable.of_eval fun i ↦ hΦ_meas.comp (hg_meas.prodMk (measurable_pi_apply i)))
      have hmap_eq : P.map (fun ω ↦ (Z ω, (fun i ↦ S (π i) ω))) =
          P.map (fun ω ↦ (Z ω, (fun i ↦ S i ω))) := by
        have hlaw_E : P.map (fun ω k ↦ E (π k) ω) = P.map (fun ω k ↦ E k ω) :=
          hexch.map_eq_of_injective (fun k ↦ (hE_meas k).aemeasurable)
            π.injective Function.injective_id
        have hlhs : P.map (fun ω ↦ (Z ω, (fun i ↦ S (π i) ω))) =
            (P.map (fun ω k ↦ E (π k) ω)).map H := by
          rw [Measure.map_map hH_meas (Measurable.of_eval fun k ↦ hE_meas (π k))]
          congr 1; funext ω
          have hg_eq : g (fun k ↦ E (π k) ω) = Z ω := hg_perm (fun k ↦ E k ω) π
          exact Prod.ext hg_eq.symm (funext fun i ↦ by dsimp [H, S]; rw [hg_eq])
        rw [hlhs, hlaw_E, Measure.map_map hH_meas hE_vec]; rfl
      filter_upwards [ProbabilityTheory.condDistrib_comp (μ := P) hZ_meas.aemeasurable
        hS_vec.aemeasurable hperm_s,
        ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hZ_meas.aemeasurable
          (Measurable.of_eval fun i ↦ hS_meas (π i)).aemeasurable
          (hmap_eq.trans (ProbabilityTheory.compProd_map_condDistrib hZ_meas.aemeasurable
            hS_vec.aemeasurable).symm)] with θ hθ₁ hθ₂
      rw [← Kernel.map_apply _ hperm_s, ← hθ₁]; exact hθ₂
    exact (Filter.eventually_all.mpr hfor_pi).mono fun _ ↦
      exchangeableFamily_coord_of_perm_invariant
  exact ⟨exchangeableFamily_of_condExchangeableScores hZ_meas hS_meas hcond, hcond⟩

/-- Data-splitting conditional exchangeability: if $Z : \Omega \to \Theta$ is independent of an
exchangeable residual block $E_2$, then $S^i = \Phi(Z, E_2^i)$ are marginally and conditionally
exchangeable given $Z$. -/
theorem condExchangeableScores_of_indep {P : Measure Ω} [IsProbabilityMeasure P] {n₂ : ℕ}
    {Z : Ω → Θ} (hZ : Measurable Z) {E₂ : Fin (n₂ + 1) → Ω → Fin d → ℝ}
    (hE₂_meas : ∀ i, Measurable (E₂ i))
    (hindep : ProbabilityTheory.IndepFun Z (fun ω i ↦ E₂ i ω) P)
    (hexch : TauCeti.Probability.ExchangeableFamily P E₂)
    {Φ : Θ → (Fin d → ℝ) → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ)) :
    TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ Φ (Z ω) (E₂ i ω)) ∧
      CondExchangeableScores P (fun i ω ↦ Φ (Z ω) (E₂ i ω)) Z := by
  let S : Fin (n₂ + 1) → Ω → ℝ := fun i ω ↦ Φ (Z ω) (E₂ i ω)
  have hE₂_vec : Measurable (fun ω i ↦ E₂ i ω) := Measurable.of_eval hE₂_meas
  have hS_meas : ∀ i, Measurable (S i) := fun i ↦ hΦ_meas.comp (hZ.prodMk (hE₂_meas i))
  have hS_vec : Measurable (fun ω i ↦ S i ω) := Measurable.of_eval hS_meas
  have : IsProbabilityMeasure (P.map (fun ω i ↦ E₂ i ω)) :=
    ⟨by rw [Measure.map_apply hE₂_vec MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable
    hE₂_vec.aemeasurable).mp hindep
  let F : Θ × (Fin (n₂ + 1) → Fin d → ℝ) → Fin (n₂ + 1) → ℝ := fun p i ↦ Φ p.1 (p.2 i)
  have hF_meas : Measurable F := Measurable.of_eval fun i ↦
    hΦ_meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hm_slice : ∀ θ : Θ, Measurable (fun (e : Fin (n₂ + 1) → Fin d → ℝ) i ↦ Φ θ (e i)) :=
    fun θ ↦ Measurable.of_eval fun i ↦
      hΦ_meas.comp (measurable_const.prodMk (measurable_pi_apply i))
  let η : Kernel Θ (Fin (n₂ + 1) → ℝ) :=
    Kernel.mk (fun θ ↦ (P.map (fun ω i ↦ E₂ i ω)).map (fun e i ↦ Φ θ (e i)))
      (Measure.measurable_of_measurable_coe _ fun A hA ↦ by
        simp_rw [show ∀ θ, ((P.map (fun ω i ↦ E₂ i ω)).map (fun e i ↦ Φ θ (e i))) A =
          (P.map (fun ω i ↦ E₂ i ω)) (Prod.mk θ ⁻¹' (F ⁻¹' A)) from
          fun θ ↦ Measure.map_apply (hm_slice θ) hA]
        exact measurable_measure_prodMk_left (hF_meas hA))
  have : IsMarkovKernel η := ⟨fun θ ↦ ⟨by
    change ((P.map (fun ω i ↦ E₂ i ω)).map (fun e i ↦ Φ θ (e i))) Set.univ = 1
    rw [Measure.map_apply (hm_slice θ) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hG_meas : Measurable (fun p : Θ × (Fin (n₂ + 1) → Fin d → ℝ) ↦ (p.1, F p)) :=
    measurable_fst.prodMk hF_meas
  have hcomp_eq : P.map (fun ω ↦ (Z ω, fun i ↦ S i ω)) = (P.map Z) ⊗ₘ η := by
    rw [show P.map (fun ω ↦ (Z ω, fun i ↦ S i ω)) =
      ((P.map Z).prod (P.map (fun ω i ↦ E₂ i ω))).map (fun p ↦ (p.1, F p)) by
      rw [← hprod, Measure.map_map hG_meas (hZ.prodMk hE₂_vec)]; rfl]
    ext B hB; rw [Measure.map_apply hG_meas hB, Measure.compProd_apply hB,
      Measure.prod_apply (hG_meas hB)]
    refine lintegral_congr fun θ ↦ ?_
    change _ = ((P.map (fun ω i ↦ E₂ i ω)).map (fun e i ↦ Φ θ (e i))) (Prod.mk θ ⁻¹' B)
    rw [Measure.map_apply (hm_slice θ) (measurable_prodMk_left hB)]; rfl
  have hcond : CondExchangeableScores P S Z := by
    rw [condExchangeableScores_iff]
    filter_upwards [ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable
      hS_vec.aemeasurable hcomp_eq] with θ hθ
    rw [hθ]; refine exchangeableFamily_coord_of_perm_invariant fun π ↦ ?_
    change ((P.map (fun ω i ↦ E₂ i ω)).map (fun e i ↦ Φ θ (e i))).map (fun s i ↦ s (π i)) =
      (P.map (fun ω i ↦ E₂ i ω)).map (fun e i ↦ Φ θ (e i))
    have hlaw_E₂ : P.map (fun ω i ↦ E₂ (π i) ω) = P.map (fun ω i ↦ E₂ i ω) :=
      hexch.map_eq_of_injective (fun i ↦ (hE₂_meas i).aemeasurable)
        π.injective Function.injective_id
    have hmπ : Measurable (fun (s : Fin (n₂ + 1) → ℝ) (i : Fin (n₂ + 1)) ↦ s (π i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (π i)
    rw [Measure.map_map hmπ (hm_slice θ), Measure.map_map (hmπ.comp (hm_slice θ)) hE₂_vec,
      ← hlaw_E₂, Measure.map_map (hm_slice θ) (Measurable.of_eval fun i ↦ hE₂_meas (π i))]; rfl
  exact ⟨exchangeableFamily_of_condExchangeableScores hZ hS_meas hcond, hcond⟩

end FixedAndConditionalTransformation

/-! ### Finite-Sample Coverage of Baseline and Oracle Multivariate Prediction Sets -/

section BaselineAndOracleCoverage

variable {Ω X : Type*} [MeasurableSpace Ω] {d n : ℕ}

/-- Finite-sample marginal coverage at least $1 - \alpha$ for `bonferroniPredSet`. -/
theorem bonferroniPredSet_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hE_meas : ∀ i, Measurable (fun ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hnonneg : ∀ᵐ ω ∂P, ∀ j, 0 ≤ EFn (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) j)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ bonferroniPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
      (XObs (Fin.last n) ω)} := by
  have hd_pos : 0 < d := NeZero.pos d
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hαd : α / (d : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα.1 hd_real, (div_lt_one hd_real).mpr (hα.2.trans_le (by exact_mod_cast hd_pos))⟩
  let A : Fin d → Set Ω := fun j ↦ {ω | (EFn (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) j :
    EReal) ≤ conformalQuantile (α / (d : ℝ))
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω) j)}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ by
    simpa only [A, conformalQuantile_def, Function.comp_def] using
      Statistics.measurableSet_le_weightedConformalQuantile
        (fun i ↦ by rw [uniformCalibWeight_apply]; positivity) (sub_pos.mpr hαd.2)
        (fun i ↦ (measurable_pi_apply j).comp (hE_meas i.castSucc))
        ((measurable_pi_apply j).comp (hE_meas (Fin.last n)))
  have hAc_le : ∀ j, P.real (A j)ᶜ ≤ α / (d : ℝ) := fun j ↦ by
    have hcov : 1 - α / (d : ℝ) ≤ P.real (A j) := by
      simpa only [mem_scalarPredSet_iff, A] using
        fixed_transformation_coverage_ge hαd hE_meas (measurable_pi_apply j) hexch
    rw [probReal_compl_eq_one_sub (hA_meas j)]; linarith
  have hunion : P.real (⋃ j : Fin d, (A j)ᶜ) ≤ α := by
    rw [show P.real (⋃ j : Fin d, (A j)ᶜ) =
      P.real (⋃ j ∈ (Finset.univ : Finset (Fin d)), (A j)ᶜ) by simp]
    refine (measureReal_biUnion_finset_le Finset.univ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hAc_le j).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ α hd_real.ne'
  have hinter : 1 - α ≤ P.real (⋂ j : Fin d, A j) := by
    have hprob_c := probReal_compl_eq_one_sub (μ := P) (MeasurableSet.iInter hA_meas)
    rw [Set.compl_iInter A] at hprob_c; linarith
  refine hinter.trans (prob_real_mono_ae ?_)
  filter_upwards [hnonneg] with ω hω hmem
  exact mem_bonferroniPredSet_iff.mpr fun j ↦ ⟨hω j, Set.mem_iInter.mp hmem j⟩

/-- Finite-sample marginal coverage at least $1 - \alpha$ for `unscaledMaxPredSet`. -/
theorem unscaledMaxPredSet_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hE_meas : ∀ i, Measurable (fun ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hnonneg : ∀ᵐ ω ∂P, ∀ j, 0 ≤ EFn (XObs (Fin.last n) ω) (YObs (Fin.last n) ω) j)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ unscaledMaxPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
      (XObs (Fin.last n) ω)} := by
  have hm_max : Measurable (unscaledMaxScore : (Fin d → ℝ) → ℝ) := by
    rw [show (unscaledMaxScore : (Fin d → ℝ) → ℝ) =
      (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty (fun j (t : Fin d → ℝ) ↦ t j) from
      funext fun t ↦ by simp [unscaledMaxScore_def]]
    exact (Finset.univ : Finset (Fin d)).measurable_sup' Finset.univ_nonempty fun j _ ↦
      measurable_pi_apply j
  refine (fixed_transformation_coverage_ge hα hE_meas hm_max hexch).trans (prob_real_mono_ae ?_)
  filter_upwards [hnonneg] with ω hω hmem
  rw [mem_scalarPredSet_iff] at hmem
  refine mem_unscaledMaxPredSet_iff.mpr fun j ↦ ⟨hω j, (EReal.coe_le_coe_iff.mpr ?_).trans hmem⟩
  rw [unscaledMaxScore_def]; exact Finset.le_sup' _ (Finset.mem_univ j)

private lemma conformalQuantile_ne_bot_of_mem_Ioo {m : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (s : Fin m → ℝ) : conformalQuantile α s ≠ ⊥ := by
  rw [conformalQuantile_def]
  exact Statistics.weightedConformalQuantile_ne_bot
    (fun i ↦ by rw [uniformCalibWeight_apply]; positivity)
    (uniformTestWeight m) s (sub_pos.mpr hα.2)

/-- Finite-sample marginal coverage at least $1 - \alpha$ for `popOraclePredSet`. -/
theorem popOraclePredSet_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈
      popOraclePredSet P EFn (fun ω ↦ EFn (XObs 0 ω) (YObs 0 ω))
        (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
        (XObs (Fin.last n) ω)} := by
  let E : Fin (n + 1) → Ω → Fin d → ℝ := fun i ω ↦ EFn (XObs i ω) (YObs i ω)
  have hσ_pos : ∀ j, 0 < popStd P (E 0) j := fun j ↦ by
    rw [popStd_apply]; exact Real.sqrt_pos.mpr (hassump.variance_pos 0 j)
  refine (fixed_transformation_coverage_ge hα hassump.measurable_res
    (measurable_stdMaxScore (popMean P (E 0)) (popStd P (E 0))) hexch).trans
    (prob_real_mono_ae ?_)
  filter_upwards [Filter.eventually_all.mpr fun j ↦ hassump.nonneg_ae (Fin.last n) j]
    with ω hω hmem
  rw [mem_scalarPredSet_iff] at hmem
  have hall := (stdMaxScore_le_quantile_iff_le_affineThreshold hσ_pos
    (conformalQuantile_ne_bot_of_mem_Ioo hα _)).mp hmem
  rw [popOraclePredSet_def, mem_thresholdPredSet_iff]; exact fun j ↦ ⟨hω j, hall j⟩

private lemma measurable_stdMaxScore_uncurry [NeZero d] :
    Measurable (Function.uncurry fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ stdMaxScore p.1 p.2) := by
  rw [show (Function.uncurry fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ stdMaxScore p.1 p.2) =
      (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
        (fun j (q : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ)) ↦ (q.2 j - q.1.1 j) / q.1.2 j) from
      funext fun q ↦ by simp [Function.uncurry, stdMaxScore_def]]
  exact (Finset.univ : Finset (Fin d)).measurable_sup' Finset.univ_nonempty fun j _ ↦
    (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))).div
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))

private lemma measurable_calibMean_unbiasedStd {m : ℕ} :
    Measurable (fun e : Fin m → Fin d → ℝ ↦ (calibMean e, calibUnbiasedStd e)) := by
  refine (Measurable.of_eval fun j ↦ ?_).prodMk (Measurable.of_eval fun j ↦ ?_)
  · rw [show (fun e : Fin m → Fin d → ℝ ↦ calibMean e j) =
        fun e ↦ (∑ i : Fin m, e i j) / (Fintype.card (Fin m) : ℝ) from
      funext fun e ↦ by rw [calibMean_apply, ProbabilityTheory.sampleMean_apply]]
    exact (Finset.univ.measurable_sum fun i _ ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i)).div measurable_const
  · simpa only [calibUnbiasedStd_apply, Function.comp_def] using
      ProbabilityTheory.measurable_unbiasedSampleStdDev.comp
        (Measurable.of_eval fun i : Fin m ↦ (measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Finite-sample marginal coverage at least $1 - \alpha$ for `dataSplitPredSet`. -/
theorem dataSplitPredSet_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {eSplit₁ : Fin n₁ → Ω → Fin d → ℝ} {eSplit₂ : Fin (n₂ + 1) → Ω → Fin d → ℝ}
    {XTest : Ω → X} {YObs : Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hm₁ : ∀ i, Measurable (eSplit₁ i)) (hm₂ : ∀ i, Measurable (eSplit₂ i))
    (hTest : ∀ ω, EFn (XTest ω) (YObs ω) = eSplit₂ (Fin.last n₂) ω)
    (hindep : ProbabilityTheory.IndepFun (fun ω i ↦ eSplit₁ i ω) (fun ω i ↦ eSplit₂ i ω) P)
    (hexch : TauCeti.Probability.ExchangeableFamily P eSplit₂)
    (hdist₁ : ∀ᵐ ω ∂P, ∀ j, Pairwise fun i₁ i₂ : Fin n₁ ↦ eSplit₁ i₁ ω j ≠ eSplit₁ i₂ ω j)
    (hnonneg : ∀ᵐ ω ∂P, ∀ j, 0 ≤ eSplit₂ (Fin.last n₂) ω j) :
    1 - α ≤ P.real {ω | YObs ω ∈ dataSplitPredSet EFn (fun i ↦ eSplit₁ i ω)
      (fun i : Fin n₂ ↦ eSplit₂ i.castSucc ω) α (XTest ω)} := by
  let g₁ : (Fin n₁ → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun e ↦ (calibMean e, calibUnbiasedStd e)
  have hZ_meas : Measurable (fun ω ↦ g₁ (fun i ↦ eSplit₁ i ω)) :=
    measurable_calibMean_unbiasedStd.comp (Measurable.of_eval hm₁)
  have hexch_S := (condExchangeableScores_of_indep hZ_meas hm₂
    (hindep.comp measurable_calibMean_unbiasedStd measurable_id) hexch
    measurable_stdMaxScore_uncurry).1
  have hS_meas : ∀ i, Measurable
      (fun ω ↦ stdMaxScore (g₁ (fun k ↦ eSplit₁ k ω)).1
        (g₁ (fun k ↦ eSplit₁ k ω)).2 (eSplit₂ i ω)) :=
    fun i ↦ measurable_stdMaxScore_uncurry.comp (hZ_meas.prodMk (hm₂ i))
  refine (exchangeable_scores_coverage_ge hα hS_meas hexch_S).trans (prob_real_mono_ae ?_)
  filter_upwards [hdist₁, hnonneg] with ω hω_dist hω_nn hmem
  have hσ_pos : ∀ j, 0 < calibUnbiasedStd (fun i ↦ eSplit₁ i ω) j := fun j ↦ by
    rw [calibUnbiasedStd_apply, ProbabilityTheory.unbiasedSampleStdDev_pos_iff]
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hω_dist j (by simp [Fin.ext_iff])⟩
  have hall := (stdMaxScore_le_quantile_iff_le_affineThreshold hσ_pos
    (conformalQuantile_ne_bot_of_mem_Ioo hα _)).mp hmem
  rw [dataSplitPredSet_def, mem_thresholdPredSet_iff, hTest ω]
  exact fun j ↦ ⟨hω_nn j, hall j⟩

/-- Finite-sample marginal coverage at least $1 - \alpha$ for the transductive rescaling oracle
prediction set `oraclePredSet` via permutation invariance of $(\hat{\mu}^{\mathrm{oracle}},
\hat{\sigma}^{\mathrm{oracle}})$. -/
theorem oraclePredSet_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈
      oraclePredSet EFn (fun i ↦ EFn (XObs i ω) (YObs i ω)) α (XObs (Fin.last n) ω)} := by
  let E : Fin (n + 1) → Ω → Fin d → ℝ := fun i ω ↦ EFn (XObs i ω) (YObs i ω)
  let g : (Fin (n + 1) → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun eFull ↦ (oracleMean eFull, oracleStd eFull)
  have hg_meas : Measurable g := by
    rw [show g = fun e ↦ (calibMean e, calibUnbiasedStd e) by ext e j <;> simp [g]]
    exact measurable_calibMean_unbiasedStd
  have hg_perm : ∀ (e : Fin (n + 1) → Fin d → ℝ) (π : Equiv.Perm (Fin (n + 1))),
      g (e ∘ π) = g e := fun e π ↦ by simp [g, oracleMean_comp_perm, oracleStd_comp_perm]
  have hexch_S := (condExchangeableScores_of_permInvariant hassump.measurable_res hexch
    hg_meas hg_perm measurable_stdMaxScore_uncurry).1
  have hZ_meas : Measurable (fun ω ↦ g (fun k ↦ E k ω)) :=
    hg_meas.comp (Measurable.of_eval hassump.measurable_res)
  have hS_meas : ∀ i,
      Measurable (fun ω ↦ stdMaxScore (g (fun k ↦ E k ω)).1 (g (fun k ↦ E k ω)).2 (E i ω)) :=
    fun i ↦ measurable_stdMaxScore_uncurry.comp (hZ_meas.prodMk (hassump.measurable_res i))
  refine (exchangeable_scores_coverage_ge hα hS_meas hexch_S).trans (prob_real_mono_ae ?_)
  filter_upwards [hassump.all_pos_and_distinct_ae] with ω ⟨hpos, hdist⟩ hmem
  have hσ_pos : ∀ j, 0 < oracleStd (fun k ↦ E k ω) j := fun j ↦
    oracleStd_pos_of_distinct (by omega) (hdist j)
  have hq_ne_bot : oracleQuantile α (fun k ↦ E k ω) ≠ ⊥ := by
    rw [oracleQuantile_def]; exact conformalQuantile_ne_bot_of_mem_Ioo hα _
  have hmem' : (stdMaxScore (oracleMean (fun k ↦ E k ω)) (oracleStd (fun k ↦ E k ω))
      (E (Fin.last n) ω) : EReal) ≤ oracleQuantile α (fun k ↦ E k ω) := by
    simpa only [oracleQuantile_def, oracleScore_def, g] using hmem
  have hall := (stdMaxScore_le_quantile_iff_le_affineThreshold hσ_pos hq_ne_bot).mp hmem'
  exact mem_oraclePredSet_iff.mpr fun j ↦ ⟨(hpos (Fin.last n) j).le, hall j⟩

end BaselineAndOracleCoverage

end Papers.arxiv_2512_15383
