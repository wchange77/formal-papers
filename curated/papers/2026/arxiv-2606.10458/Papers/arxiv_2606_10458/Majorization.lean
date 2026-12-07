module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Minimum Distortion Quantization
   with Specified Output Distribution", arXiv:2606.10458 (v1), https://arxiv.org/abs/2606.10458v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2606_10458.Defs

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope

/-!
# Contiguous Majorization and Weighted Karamata Inequality

This module formalizes Section III.B (`quantization.tex`, lines 274–434) of Aolin Xu,
*Minimum Distortion Quantization with Specified Output Distribution* (`arXiv:2606.10458v1`):

1. **Contiguous-interval majorization (`lm:major`)**:
   * `contiguousPartition_monotone_condMean`: for any permutation `σ`, the conditional quantile
     means $m^*_{\sigma(0)} \le \dots \le m^*_{\sigma(k-1)}$ of `contiguousPartition p σ` are
     monotone in `r : Fin k`.
   * `contiguousPartition_prefixSum_le` and `contiguousPartition_totalSum_eq`: among all
     admissible partitions `S` in the same `σ`-ordering category, `contiguousPartition p σ`
     minimizes every prefix sum $\sum_{r \le j} p_{\sigma(r)} m_{\sigma(r)}$ while preserving the
     total sum $\sum_r p_{\sigma(r)} m_{\sigma(r)} = \mathbb{E}[W]$.
2. **Weighted Karamata / Fuchs inequality (`lm:wkata`)**:
   * `weighted_karamata` and `unweighted_karamata`: for monotone sequences `m_star` and `m` and
     arbitrary real weights `p_w` satisfying weighted majorization $\sum_{r \le j} p_r m^*_r \le
     \sum_{r \le j} p_r m_r$ with total equality, $\sum_r p_r \varphi(m_r) \le
     \sum_r p_r \varphi(m^*_r)$ for every convex $\varphi : \mathbb{R} \to \mathbb{R}$.
3. **In-category optimality of contiguous partitions (`lm:in-catagory`)**:
   * `contiguousPartition_isMax_in_category`: applying `weighted_karamata` with $\varphi(x) = x^2$
     proves that `contiguousPartition p σ` maximizes `partitionObjective μ p S` among all
     admissible partitions `S` whose induced means satisfy $m_{\sigma(0)} \le \dots \le
     m_{\sigma(k-1)}$.

## Main declarations

* `Papers.arxiv_2606_10458.contiguousPartition_monotone_condMean`
* `Papers.arxiv_2606_10458.contiguousPartition_prefixSum_le`
* `Papers.arxiv_2606_10458.contiguousPartition_totalSum_eq`
* `Papers.arxiv_2606_10458.weighted_karamata`
* `Papers.arxiv_2606_10458.unweighted_karamata`
* `Papers.arxiv_2606_10458.contiguousPartition_isMax_in_category`

## Source correspondence

* Lemma 2 (`quantization.tex`, lines 306–377): `contiguousPartition_monotone_condMean`,
  `contiguousPartition_prefixSum_le`, `contiguousPartition_totalSum_eq`.
* Lemma 3 (`quantization.tex`, lines 381–430): `weighted_karamata`,
  `unweighted_karamata`.
* Lemma 4 (`quantization.tex`, lines 432–434):
  `contiguousPartition_isMax_in_category`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_10458

/-! ### Contiguous-interval majorization (Lemma 2) -/

section ContiguousMajorization

private theorem integrableOn_quantile_of_subset {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {s : Set ℝ} (hs : s ⊆ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn μ.quantile s :=
  ((μ.integrableOn_quantile_iff).mpr hμ).mono_set hs

private theorem volume_ne_top_of_subset_Ioo {s : Set ℝ} (hs : s ⊆ Set.Ioo (0 : ℝ) 1) :
    volume s ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono hs)

private theorem sum_mul_partitionCondMean_eq_setIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {k : ℕ} (p : PMF (Fin k)) (hp : ∀ i, 0 < (p i).toReal)
    (σ : Equiv.Perm (Fin k)) {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S)
    (J : Finset (Fin k)) :
    ∑ r ∈ J, (p (σ r)).toReal * partitionCondMean μ p S (σ r) =
      ∫ u in ⋃ r ∈ J, S (σ r), μ.quantile u := by
  have hterm : ∀ r ∈ J,
      (p (σ r)).toReal * partitionCondMean μ p S (σ r) = ∫ u in S (σ r), μ.quantile u :=
    fun r _ ↦ mul_partitionCondMean μ p S (hp (σ r)).ne'
  rw [Finset.sum_congr rfl hterm]
  have hdisj : (J : Set (Fin k)).PairwiseDisjoint (fun r ↦ S (σ r)) := by
    intro r _ s _ hrs
    exact hS.pairwise_disjoint (σ.injective.ne hrs)
  rw [← integral_biUnion_finset J (fun r _ ↦ hS.measurableSet (σ r)) hdisj
    (fun r _ ↦ integrableOn_quantile_of_subset hμ (hS.subset_Ioo (σ r)))]

private theorem biUnion_contiguousPartition_Iic {k : ℕ} (p : PMF (Fin k))
    (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    (⋃ r ∈ Finset.univ.filter (fun r : Fin k ↦ r ≤ j), contiguousPartition p σ (σ r)) =
      Set.Ioo (0 : ℝ) (cumProb p σ (j.val + 1)) := by
  ext u
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and,
    contiguousPartition_perm_apply, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
  constructor
  · rintro ⟨r, hrj, ⟨hu0, _⟩, _, hur⟩
    refine ⟨hu0, lt_of_lt_of_le hur ?_⟩
    exact cumProb_mono p σ (Nat.succ_le_succ (Fin.le_def.mp hrj))
  · rintro ⟨hu0, huq⟩
    have hu1 : u < 1 := lt_of_lt_of_le huq (cumProb_le_one p σ _)
    have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
    rw [← (isAdmissiblePartition_contiguousPartition p σ).iUnion_eq, Set.mem_iUnion] at hu_mem
    rcases hu_mem with ⟨i, hi⟩
    refine ⟨σ.symm i, ?_, ?_⟩
    · by_contra hgt
      push Not at hgt
      have hle : cumProb p σ (j.val + 1) ≤ cumProb p σ (σ.symm i).val :=
        cumProb_mono p σ (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
      have hi' : u ∈ contiguousPartition p σ (σ (σ.symm i)) := by simpa using hi
      rw [contiguousPartition_perm_apply] at hi'
      linarith [hi'.2.1]
    · have hi' : u ∈ contiguousPartition p σ (σ (σ.symm i)) := by simpa using hi
      rw [contiguousPartition_perm_apply] at hi'
      exact hi'

/-- For any permutation `σ`, the conditional quantile means of `contiguousPartition p σ` are
monotone in `r : Fin k` (`quantization.tex`, Lemma 2 proof, line 330). -/
theorem contiguousPartition_monotone_condMean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {k : ℕ} (p : PMF (Fin k)) (hp : ∀ i, 0 < (p i).toReal)
    (σ : Equiv.Perm (Fin k)) :
    Monotone (fun r : Fin k ↦ partitionCondMean μ p (contiguousPartition p σ) (σ r)) := by
  intro r s hrs
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  · have hpr : 0 < (p (σ r)).toReal := hp (σ r)
    have hps : 0 < (p (σ s)).toReal := hp (σ s)
    set q := cumProb p σ (r.val + 1)
    have hq_pos : 0 < q := by
      have h0 : 0 ≤ cumProb p σ r.val := cumProb_nonneg p σ r.val
      have hsucc : q = cumProb p σ r.val + (p (σ r)).toReal := by
        simpa [q] using cumProb_succ p σ r.isLt
      linarith
    have hq_lt_one : q < 1 := by
      have hq_le_s : q ≤ cumProb p σ s.val :=
        cumProb_mono p σ (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      have hs_lt : cumProb p σ s.val < cumProb p σ (s.val + 1) := by
        have hsucc : cumProb p σ (s.val + 1) = cumProb p σ s.val + (p (σ s)).toReal := by
          simpa using cumProb_succ p σ s.isLt
        linarith
      exact lt_of_lt_of_le (lt_of_le_of_lt hq_le_s hs_lt) (cumProb_le_one p σ _)
    have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq_pos, hq_lt_one⟩
    set c := μ.quantile q
    have hSr_sub : contiguousPartition p σ (σ r) ⊆ Set.Ioo (0 : ℝ) 1 :=
      (isAdmissiblePartition_contiguousPartition p σ).subset_Ioo (σ r)
    have hSs_sub : contiguousPartition p σ (σ s) ⊆ Set.Ioo (0 : ℝ) 1 :=
      (isAdmissiblePartition_contiguousPartition p σ).subset_Ioo (σ s)
    have h_int_r : ∫ u in contiguousPartition p σ (σ r), μ.quantile u ≤
        ∫ _ in contiguousPartition p σ (σ r), c := by
      refine setIntegral_mono_on (integrableOn_quantile_of_subset hμ hSr_sub)
        (integrableOn_const (hs := volume_ne_top_of_subset_Ioo hSr_sub))
        ((isAdmissiblePartition_contiguousPartition p σ).measurableSet (σ r)) ?_
      intro u hu
      rw [contiguousPartition_perm_apply] at hu
      exact μ.monotoneOn_quantile hu.1 hq_mem hu.2.2.le
    have h_int_s : ∫ _ in contiguousPartition p σ (σ s), c ≤
        ∫ u in contiguousPartition p σ (σ s), μ.quantile u := by
      refine setIntegral_mono_on
        (integrableOn_const (hs := volume_ne_top_of_subset_Ioo hSs_sub))
        (integrableOn_quantile_of_subset hμ hSs_sub)
        ((isAdmissiblePartition_contiguousPartition p σ).measurableSet (σ s)) ?_
      intro u hu
      rw [contiguousPartition_perm_apply] at hu
      have hqu : q ≤ u := le_trans (cumProb_mono p σ (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))
        hu.2.1
      exact μ.monotoneOn_quantile hq_mem hu.1 hqu
    have hvol_r : volume.real (contiguousPartition p σ (σ r)) = (p (σ r)).toReal := by
      rw [← uniformUnitMeasure_real_eq_volume_real hSr_sub,
        (isAdmissiblePartition_contiguousPartition p σ).measureReal_eq (σ r)]
    have hvol_s : volume.real (contiguousPartition p σ (σ s)) = (p (σ s)).toReal := by
      rw [← uniformUnitMeasure_real_eq_volume_real hSs_sub,
        (isAdmissiblePartition_contiguousPartition p σ).measureReal_eq (σ s)]
    rw [setIntegral_const, smul_eq_mul, hvol_r] at h_int_r
    rw [setIntegral_const, smul_eq_mul, hvol_s] at h_int_s
    dsimp only
    rw [partitionCondMean_def, partitionCondMean_def]
    calc ((p (σ r)).toReal)⁻¹ * ∫ u in contiguousPartition p σ (σ r), μ.quantile u
        ≤ ((p (σ r)).toReal)⁻¹ * ((p (σ r)).toReal * c) :=
          mul_le_mul_of_nonneg_left h_int_r (inv_nonneg.mpr hpr.le)
      _ = c := inv_mul_cancel_left₀ hpr.ne' c
      _ = ((p (σ s)).toReal)⁻¹ * ((p (σ s)).toReal * c) := (inv_mul_cancel_left₀ hps.ne' c).symm
      _ ≤ ((p (σ s)).toReal)⁻¹ * ∫ u in contiguousPartition p σ (σ s), μ.quantile u :=
          mul_le_mul_of_nonneg_left h_int_s (inv_nonneg.mpr hps.le)

/-- Full-sum equality (`quantization.tex`, Lemma 2): the probability-weighted
sum of conditional quantile means equals $\int_0^1 Q_W(u)\,du$ for every admissible partition. -/
theorem contiguousPartition_totalSum_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {k : ℕ} (p : PMF (Fin k)) (hp : ∀ i, 0 < (p i).toReal)
    (σ : Equiv.Perm (Fin k)) {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S) :
    ∑ r : Fin k, (p (σ r)).toReal * partitionCondMean μ p (contiguousPartition p σ) (σ r) =
      ∑ r : Fin k, (p (σ r)).toReal * partitionCondMean μ p S (σ r) := by
  have h_union : ∀ {T : Fin k → Set ℝ}, IsAdmissiblePartition p T →
      (⋃ r ∈ (Finset.univ : Finset (Fin k)), T (σ r)) = Set.Ioo (0 : ℝ) 1 := by
    intro T hT
    have huniv : (⋃ r ∈ (Finset.univ : Finset (Fin k)), T (σ r)) = ⋃ i : Fin k, T i := by
      ext x
      simp only [Finset.mem_univ, Set.mem_iUnion, exists_true_left]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨σ r, hr⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
    rw [huniv, hT.iUnion_eq]
  rw [sum_mul_partitionCondMean_eq_setIntegral hμ p hp σ
      (isAdmissiblePartition_contiguousPartition p σ) Finset.univ,
    sum_mul_partitionCondMean_eq_setIntegral hμ p hp σ hS Finset.univ,
    h_union (isAdmissiblePartition_contiguousPartition p σ), h_union hS]

/-- Prefix-sum majorization (`quantization.tex`, Lemma 2): among all
admissible partitions in the same `σ`-ordering category, `contiguousPartition p σ` has the
smallest prefix sums of probability-weighted conditional quantile means. -/
theorem contiguousPartition_prefixSum_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {k : ℕ} (p : PMF (Fin k)) (hp : ∀ i, 0 < (p i).toReal)
    (σ : Equiv.Perm (Fin k)) {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S)
    (hS_mono : Monotone (fun r : Fin k ↦ partitionCondMean μ p S (σ r))) (j : Fin k) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r ≤ j),
        (p (σ r)).toReal * partitionCondMean μ p (contiguousPartition p σ) (σ r) ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r ≤ j),
        (p (σ r)).toReal * partitionCondMean μ p S (σ r) := by
  have _ := hS_mono
  set J := Finset.univ.filter (fun r : Fin k ↦ r ≤ j)
  set q := cumProb p σ (j.val + 1)
  have hq_pos : 0 < q := by
    have h0 : 0 ≤ cumProb p σ j.val := cumProb_nonneg p σ j.val
    have hsucc : q = cumProb p σ j.val + (p (σ j)).toReal := by
      simpa [q] using cumProb_succ p σ j.isLt
    linarith [hp (σ j)]
  rcases eq_or_lt_of_le (cumProb_le_one p σ (j.val + 1)) with hq1 | hq_lt_one
  · have hJ_univ : J = Finset.univ := by
      ext r
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_contra hgt
      push Not at hgt
      have hle : q ≤ cumProb p σ r.val :=
        cumProb_mono p σ (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
      have hsucc : cumProb p σ (r.val + 1) = cumProb p σ r.val + (p (σ r)).toReal := by
        simpa using cumProb_succ p σ r.isLt
      have h1 : cumProb p σ (r.val + 1) ≤ 1 := cumProb_le_one p σ _
      linarith [hp (σ r)]
    rw [hJ_univ]
    exact (contiguousPartition_totalSum_eq μ hμ p hp σ hS).le
  · have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq_pos, hq_lt_one⟩
    set A := ⋃ r ∈ J, contiguousPartition p σ (σ r)
    set B := ⋃ r ∈ J, S (σ r)
    have hA_eq : A = Set.Ioo (0 : ℝ) q := biUnion_contiguousPartition_Iic p σ j
    have hA_meas : MeasurableSet A := by
      rw [hA_eq]; exact measurableSet_Ioo
    have hB_meas : MeasurableSet B :=
      Finset.measurableSet_biUnion J fun r _ ↦ hS.measurableSet (σ r)
    have hA_sub : A ⊆ Set.Ioo (0 : ℝ) 1 := by
      rw [hA_eq]; exact Set.Ioo_subset_Ioo_right hq_lt_one.le
    have hB_sub : B ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.iUnion₂_subset fun r _ ↦ hS.subset_Ioo (σ r)
    have hvolA : volume.real A = q := by
      rw [hA_eq, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hq_pos.le]
    have hvolB : volume.real B = q := by
      have hdisj : (J : Set (Fin k)).PairwiseDisjoint (fun r ↦ S (σ r)) :=
        fun r _ s _ hrs ↦ hS.pairwise_disjoint (σ.injective.ne hrs)
      have hfin : ∀ r ∈ J, volume (S (σ r)) ≠ ⊤ :=
        fun r _ ↦ volume_ne_top_of_subset_Ioo (hS.subset_Ioo (σ r))
      rw [measureReal_biUnion_finset hdisj (fun r _ ↦ hS.measurableSet (σ r)) hfin]
      have hfilt : J = Finset.univ.filter (fun r : Fin k ↦ r.val < j.val + 1) := by
        ext r; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
      dsimp only [q]
      rw [cumProb_def]
      have hterm : ∀ r ∈ J, volume.real (S (σ r)) = (p (σ r)).toReal := fun r _ ↦ by
        rw [← uniformUnitMeasure_real_eq_volume_real (hS.subset_Ioo (σ r)), hS.measureReal_eq (σ r)]
      rw [Finset.sum_congr rfl hterm, hfilt]
    have hdiff_vol : volume.real (A \ B) = volume.real (B \ A) := by
      have hA_split : volume.real (A \ B) + volume.real (A ∩ B) = volume.real A :=
        measureReal_sdiff_add_inter hB_meas (volume_ne_top_of_subset_Ioo hA_sub)
      have hB_split : volume.real (B \ A) + volume.real (B ∩ A) = volume.real B :=
        measureReal_sdiff_add_inter hA_meas (volume_ne_top_of_subset_Ioo hB_sub)
      rw [Set.inter_comm B A] at hB_split
      linarith
    rw [sum_mul_partitionCondMean_eq_setIntegral hμ p hp σ
        (isAdmissiblePartition_contiguousPartition p σ) J,
      sum_mul_partitionCondMean_eq_setIntegral hμ p hp σ hS J]
    have hAB_sub : A \ B ⊆ Set.Ioo (0 : ℝ) 1 := Set.sdiff_subset.trans hA_sub
    have hBA_sub : B \ A ⊆ Set.Ioo (0 : ℝ) 1 := Set.sdiff_subset.trans hB_sub
    have hA_int_split :
        (∫ u in A \ B, μ.quantile u) + (∫ u in A ∩ B, μ.quantile u) = ∫ u in A, μ.quantile u := by
      rw [← setIntegral_union disjoint_sdiff_inter (hA_meas.inter hB_meas)
        (integrableOn_quantile_of_subset hμ hAB_sub)
        (integrableOn_quantile_of_subset hμ (Set.inter_subset_left.trans hA_sub)),
        Set.sdiff_union_inter]
    have hB_int_split :
        (∫ u in B \ A, μ.quantile u) + (∫ u in A ∩ B, μ.quantile u) = ∫ u in B, μ.quantile u := by
      rw [Set.inter_comm A B, ← setIntegral_union disjoint_sdiff_inter (hB_meas.inter hA_meas)
        (integrableOn_quantile_of_subset hμ hBA_sub)
        (integrableOn_quantile_of_subset hμ (Set.inter_subset_left.trans hB_sub)),
        Set.sdiff_union_inter]
    set c := μ.quantile q
    have h_int_AB : ∫ u in A \ B, μ.quantile u ≤ ∫ _ in A \ B, c := by
      refine setIntegral_mono_on (integrableOn_quantile_of_subset hμ hAB_sub)
        (integrableOn_const (hs := volume_ne_top_of_subset_Ioo hAB_sub))
        (hA_meas.diff hB_meas) ?_
      intro u hu
      have huA : u ∈ Set.Ioo (0 : ℝ) q := hA_eq ▸ hu.1
      exact μ.monotoneOn_quantile (hAB_sub hu) hq_mem huA.2.le
    have h_int_BA : ∫ _ in B \ A, c ≤ ∫ u in B \ A, μ.quantile u := by
      refine setIntegral_mono_on
        (integrableOn_const (hs := volume_ne_top_of_subset_Ioo hBA_sub))
        (integrableOn_quantile_of_subset hμ hBA_sub)
        (hB_meas.diff hA_meas) ?_
      intro u hu
      have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := hBA_sub hu
      have hnotA : ¬(0 < u ∧ u < q) := by
        have hmem := hu.2
        rw [hA_eq, Set.mem_Ioo] at hmem
        exact hmem
      have hqu : q ≤ u := by
        by_contra hlt
        push Not at hlt
        exact hnotA ⟨hu1.1, hlt⟩
      exact μ.monotoneOn_quantile hq_mem hu1 hqu
    rw [setIntegral_const, smul_eq_mul] at h_int_AB h_int_BA
    have h_AB_le_BA : ∫ u in A \ B, μ.quantile u ≤ ∫ u in B \ A, μ.quantile u := by
      calc ∫ u in A \ B, μ.quantile u
          ≤ volume.real (A \ B) * c := h_int_AB
        _ = volume.real (B \ A) * c := by rw [hdiff_vol]
        _ ≤ ∫ u in B \ A, μ.quantile u := h_int_BA
    linarith

end ContiguousMajorization

/-! ### Weighted Karamata / Fuchs inequality (Lemma 3) and in-category optimality (Lemma 4) -/

section WeightedKaramata

private def leftSlope (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun y : ℝ ↦ (φ x - φ y) / (x - y)) '' Set.Iio x)

private theorem leftSlope_nonempty (φ : ℝ → ℝ) (x : ℝ) :
    ((fun y : ℝ ↦ (φ x - φ y) / (x - y)) '' Set.Iio x).Nonempty :=
  ⟨(φ x - φ (x - 1)) / (x - (x - 1)), x - 1, sub_one_lt x, rfl⟩

private theorem leftSlope_bddAbove {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x : ℝ) :
    BddAbove ((fun y : ℝ ↦ (φ x - φ y) / (x - y)) '' Set.Iio x) := by
  refine ⟨(φ (x + 1) - φ x) / ((x + 1) - x), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hφ.slope_mono_adjacent (Set.mem_univ y) (Set.mem_univ (x + 1)) hy (lt_add_one x)

private theorem slope_le_leftSlope {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {y x : ℝ}
    (hyx : y < x) :
    (φ x - φ y) / (x - y) ≤ leftSlope φ x :=
  le_csSup (leftSlope_bddAbove hφ x) ⟨y, hyx, rfl⟩

private theorem leftSlope_le_slope {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {x z : ℝ}
    (hxz : x < z) :
    leftSlope φ x ≤ (φ z - φ x) / (z - x) := by
  refine csSup_le (leftSlope_nonempty φ x) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hφ.slope_mono_adjacent (Set.mem_univ y) (Set.mem_univ z) hy hxz

private def symSlope (φ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if u = v then leftSlope φ u else (φ u - φ v) / (u - v)

private theorem symSlope_comm (φ : ℝ → ℝ) (u v : ℝ) :
    symSlope φ u v = symSlope φ v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [symSlope, huv, Ne.symm huv, ↓reduceIte]
    have h1 : φ u - φ v = -(φ v - φ u) := by ring
    have h2 : u - v = -(v - u) := by ring
    rw [h1, h2, neg_div_neg_eq]

private theorem symSlope_mono_right {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (a : ℝ)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    symSlope φ a b₁ ≤ symSlope φ a b₂ := by
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact le_rfl
  · by_cases ha1 : a = b₁
    · rw [symSlope_comm φ a b₂]
      subst ha1
      have ha2 : b₂ ≠ a := hlt.ne'
      simp only [symSlope, ↓reduceIte, ha2]
      exact leftSlope_le_slope hφ hlt
    · by_cases ha2 : a = b₂
      · subst ha2
        simp only [symSlope, ha1, ↓reduceIte]
        exact slope_le_leftSlope hφ hlt
      · rw [symSlope_comm φ a b₁, symSlope_comm φ a b₂]
        simp only [symSlope, Ne.symm ha1, Ne.symm ha2, ↓reduceIte]
        exact hφ.secant_mono (Set.mem_univ a) (Set.mem_univ b₁) (Set.mem_univ b₂)
          (Ne.symm ha1) (Ne.symm ha2) hlt.le

private theorem symSlope_mono {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    symSlope φ x₁ y₁ ≤ symSlope φ x₂ y₂ :=
  calc symSlope φ x₁ y₁
      ≤ symSlope φ x₁ y₂ := symSlope_mono_right hφ x₁ hy
    _ = symSlope φ y₂ x₁ := symSlope_comm φ x₁ y₂
    _ ≤ symSlope φ y₂ x₂ := symSlope_mono_right hφ y₂ hx
    _ = symSlope φ x₂ y₂ := symSlope_comm φ y₂ x₂

private theorem sub_eq_symSlope_mul (φ : ℝ → ℝ) (u v : ℝ) :
    φ u - φ v = symSlope φ u v * (u - v) := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [symSlope, huv, ↓reduceIte]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr huv)).symm

/-- Weighted Karamata / Fuchs majorization inequality (`quantization.tex`, Lemma 3): for
monotone sequences `m_star` and `m` and real weights `p_w` satisfying
weighted prefix majorization with total equality, $\sum_r p_r \varphi(m_r) \le
\sum_r p_r \varphi(m^*_r)$ for every convex $\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem weighted_karamata {k : ℕ} {m_star m p_w : Fin k → ℝ}
    (hm_star : Monotone m_star) (hm : Monotone m)
    (hmaj : ∀ j : Fin k,
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r ≤ j), p_w r * m_star r ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r ≤ j), p_w r * m r)
    (hsum : ∑ r : Fin k, p_w r * m_star r = ∑ r : Fin k, p_w r * m r)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∑ r : Fin k, p_w r * φ (m r) ≤ ∑ r : Fin k, p_w r * φ (m_star r) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · set c : Fin k → ℝ := fun r ↦ symSlope φ (m r) (m_star r)
    set d : Fin k → ℝ := fun r ↦ p_w r * (m r - m_star r)
    set A : ℕ → ℝ := fun n ↦
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val < n), d r
    have hA0 : A 0 = 0 := by simp [A]
    have hA_succ : ∀ r : Fin k, A (r.val + 1) - A r.val = d r := by
      intro r
      have hsplit : Finset.univ.filter (fun s : Fin k ↦ s.val < r.val + 1) =
          insert r (Finset.univ.filter (fun s : Fin k ↦ s.val < r.val)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : r ∉ Finset.univ.filter (fun s : Fin k ↦ s.val < r.val) := by simp
      simp only [A, hsplit, Finset.sum_insert hnotmem, add_sub_cancel_right]
    have hA_nonneg : ∀ r : Fin k, 0 ≤ A (r.val + 1) := by
      intro r
      have hfilt : Finset.univ.filter (fun s : Fin k ↦ s.val < r.val + 1) =
          Finset.univ.filter (fun s : Fin k ↦ s ≤ r) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
      simp only [A, d, hfilt, mul_sub, Finset.sum_sub_distrib, sub_nonneg]
      exact hmaj r
    have hAk : A k = 0 := by
      have huniv : Finset.univ.filter (fun s : Fin k ↦ s.val < k) = Finset.univ :=
        Finset.filter_true_of_mem fun s _ ↦ s.isLt
      simp only [A, d, huniv, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      exact hsum.symm
    have hdiff : ∑ r : Fin k, p_w r * φ (m_star r) - ∑ r : Fin k, p_w r * φ (m r) =
        ∑ r : Fin k, (-c r) * (A (r.val + 1) - A r.val) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hA_succ r]
      have hsec : φ (m r) - φ (m_star r) = c r * (m r - m_star r) :=
        sub_eq_symSlope_mul φ (m r) (m_star r)
      dsimp only [d]
      calc p_w r * φ (m_star r) - p_w r * φ (m r)
          = -(p_w r * (φ (m r) - φ (m_star r))) := by ring
        _ = -(p_w r * (c r * (m r - m_star r))) := by rw [hsec]
        _ = -c r * (p_w r * (m r - m_star r)) := by ring
    set cNext : Fin k → ℝ := fun r ↦
      if hr : r.val + 1 < k then c ⟨r.val + 1, hr⟩ else 0
    have h_abel : ∑ r : Fin k, (-c r) * (A (r.val + 1) - A r.val) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val + 1 < k),
          (cNext r - c r) * A (r.val + 1) := by
      have hsplit_sum : ∑ r : Fin k, (-c r) * (A (r.val + 1) - A r.val) =
          (∑ r : Fin k, (-c r) * A (r.val + 1)) - ∑ r : Fin k, (-c r) * A r.val := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsplit_sum]
      set last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      set first : Fin k := ⟨0, hk⟩
      have hsum1 : ∑ r : Fin k, (-c r) * A (r.val + 1) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val + 1 < k), (-c r) * A (r.val + 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k ↦ r.val + 1 < k)]
        have hcomp : Finset.univ.filter (fun r : Fin k ↦ ¬r.val + 1 < k) = {last} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, last]
          omega
        rw [hcomp, Finset.sum_singleton]
        have hlast_val : last.val + 1 = k := Nat.sub_add_cancel hk
        simp [hlast_val, hAk]
      have hsum2 : ∑ r : Fin k, (-c r) * A r.val =
          ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ 0 < s.val), (-c s) * A s.val := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin k ↦ 0 < s.val)]
        have hcomp : Finset.univ.filter (fun s : Fin k ↦ ¬0 < s.val) = {first} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, first]
          omega
        rw [hcomp, Finset.sum_singleton]
        simp [first, hA0]
      rw [hsum1, hsum2]
      have hreindex :
          ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ 0 < s.val), (-c s) * A s.val =
            ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val + 1 < k),
              (-cNext r) * A (r.val + 1) := by
        refine Finset.sum_bij
          (fun s (hs : s ∈ Finset.univ.filter (fun s : Fin k ↦ 0 < s.val)) ↦
            (⟨s.val - 1, by
              have hs0 : 0 < s.val := (Finset.mem_filter.mp hs).2
              omega⟩ : Fin k)) ?_ ?_ ?_ ?_
        · intro s hs
          have hs0 : 0 < s.val := (Finset.mem_filter.mp hs).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro s₁ hs₁ s₂ hs₂ h
          have hs1_pos : 0 < s₁.val := (Finset.mem_filter.mp hs₁).2
          have hs2_pos : 0 < s₂.val := (Finset.mem_filter.mp hs₂).2
          have hv : s₁.val - 1 = s₂.val - 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro r hr
          have hr_lt : r.val + 1 < k := (Finset.mem_filter.mp hr).2
          refine ⟨⟨r.val + 1, hr_lt⟩, ?_, ?_⟩
          · simp
          · exact Fin.ext (by simp)
        · intro s hs
          have hs0 : 0 < s.val := (Finset.mem_filter.mp hs).2
          have hsub : s.val - 1 + 1 = s.val := Nat.sub_add_cancel hs0
          have hlt : (s.val - 1) + 1 < k := by omega
          have hfin : (⟨(s.val - 1) + 1, hlt⟩ : Fin k) = s := Fin.ext hsub
          dsimp only [cNext]
          rw [dite_eq_left hlt, hfin, hsub]
      rw [hreindex, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hnonneg : 0 ≤ ∑ r : Fin k, p_w r * φ (m_star r) - ∑ r : Fin k, p_w r * φ (m r) := by
      rw [hdiff, h_abel]
      refine Finset.sum_nonneg fun r hr ↦ ?_
      have hr_lt : r.val + 1 < k := (Finset.mem_filter.mp hr).2
      have hle : r ≤ (⟨r.val + 1, hr_lt⟩ : Fin k) := Nat.le_succ r.val
      have hc_le : c r ≤ cNext r := by
        dsimp only [cNext]
        rw [dite_eq_left hr_lt]
        exact symSlope_mono hφ (hm hle) (hm_star hle)
      exact mul_nonneg (sub_nonneg.mpr hc_le) (hA_nonneg r)
    linarith

/-- Unweighted Karamata majorization inequality (`quantization.tex`, line 430): specialization of
`weighted_karamata` to unit weights `p_w = fun _ ↦ 1`. -/
theorem unweighted_karamata {k : ℕ} {m_star m : Fin k → ℝ}
    (hm_star : Monotone m_star) (hm : Monotone m)
    (hmaj : ∀ j : Fin k,
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r ≤ j), m_star r ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r ≤ j), m r)
    (hsum : ∑ r : Fin k, m_star r = ∑ r : Fin k, m r)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∑ r : Fin k, φ (m r) ≤ ∑ r : Fin k, φ (m_star r) := by
  have h := weighted_karamata (p_w := fun _ : Fin k ↦ (1 : ℝ)) hm_star hm
    (fun j ↦ by simpa using hmaj j) (by simpa using hsum) hφ
  simpa using h

/-- In-category optimality of contiguous interval partitions (`quantization.tex`, Lemma 4):
among all admissible partitions `S` whose induced conditional quantile
means satisfy $m_{\sigma(0)} \le \dots \le m_{\sigma(k-1)}$, `contiguousPartition p σ` maximizes
`partitionObjective μ p S`. -/
theorem contiguousPartition_isMax_in_category (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {k : ℕ} (p : PMF (Fin k)) (hp : ∀ i, 0 < (p i).toReal)
    (σ : Equiv.Perm (Fin k)) {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S)
    (hS_mono : Monotone (fun r : Fin k ↦ partitionCondMean μ p S (σ r))) :
    partitionObjective μ p S ≤ partitionObjective μ p (contiguousPartition p σ) := by
  rw [partitionObjective_def, partitionObjective_def,
    ← Equiv.sum_comp σ (fun i ↦ (p i).toReal * partitionCondMean μ p S i ^ 2),
    ← Equiv.sum_comp σ
      (fun i ↦ (p i).toReal * partitionCondMean μ p (contiguousPartition p σ) i ^ 2)]
  exact weighted_karamata
    (contiguousPartition_monotone_condMean μ hμ p hp σ)
    hS_mono
    (contiguousPartition_prefixSum_le μ hμ p hp σ hS hS_mono)
    (contiguousPartition_totalSum_eq μ hμ p hp σ hS)
    (Even.convexOn_pow (by decide : Even 2))

end WeightedKaramata

end Papers.arxiv_2606_10458
