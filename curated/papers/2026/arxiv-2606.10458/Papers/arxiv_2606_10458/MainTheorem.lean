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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2606_10458.Majorization
public import Papers.arxiv_2606_10458.ProblemConversion

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Global Optimality of Contiguous Quantizers (Theorem 1)

This module proves the main theorem (`Theorem 1`) of Aolin Xu,
*Minimum Distortion Quantization with Specified Output Distribution* (`arXiv:2606.10458v1`),
together with its random-variable formulation, the bridge between `discreteInvCdf` and
`MeasureTheory.Measure.quantile`, and non-vacuity checks on the standard Gaussian law.

## Main declarations

* `Papers.arxiv_2606_10458.exists_optimal_perm_contiguousPartition`: global maximality of
  `contiguousPartition p σ*` over all admissible unit-interval partitions.
* `Papers.arxiv_2606_10458.measurable_optimalQuantizer`,
  `Papers.arxiv_2606_10458.map_optimalQuantizer_eq`,
  `Papers.arxiv_2606_10458.lawMmse_optimalQuantizer_eq`: measurability, target output law, and
  equivalence of `optimalQuantizer μ p σ` with `quantizerOfPartition μ (contiguousPartition p σ)`.
* `Papers.arxiv_2606_10458.exists_optimal_perm_and_quantizer`: **Theorem 1** (`\label{th:main}`,
  Eqs. `(1)`, `(37)`, `(38)`) showing that `f*(w) = σ*(F_{σ*⁻¹(X)}⁻¹(F_W(w)))` achieves the
  minimum MMSE among all measurable quantizers with output distribution `p`.
* `Papers.arxiv_2606_10458.exists_optimal_quantizer_rv`: random-variable formulation of
  Theorem 1 for `W : Ω → ℝ` on an arbitrary probability space `(Ω, P)`.
* `Papers.arxiv_2606_10458.discreteInvCdf_eq_quantile_of_strict_Ioo`: bridge between
  `discreteInvCdf q` and `MeasureTheory.Measure.quantile` of the discrete law on `ℝ`.
* `Papers.arxiv_2606_10458.exists_optimal_quantizer_standard_gaussian_fin4`: non-vacuity
  witness on `ProbabilityTheory.gaussianReal 0 1` with `k = 4` and `(0.1, 0.2, 0.3, 0.4)`.

## Source correspondence

* Theorem 1 (`quantization.tex`, lines 436–483): `exists_optimal_perm_contiguousPartition`,
  `exists_optimal_perm_and_quantizer`, `exists_optimal_quantizer_rv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2606_10458

/-! ### Global optimality over all permutations and admissible partitions -/

section GlobalPartitionOptimality

/-- Every partition `S : Fin k → Set ℝ` admits a sorting permutation `σ : Equiv.Perm (Fin k)`
making `r ↦ partitionCondMean μ p S (σ r)` monotone nondecreasing. -/
theorem exists_perm_monotone_partitionCondMean (μ : Measure ℝ) {k : ℕ} (p : PMF (Fin k))
    (S : Fin k → Set ℝ) :
    ∃ σ : Equiv.Perm (Fin k), Monotone (fun r : Fin k ↦ partitionCondMean μ p S (σ r)) := by
  refine ⟨Tuple.sort (partitionCondMean μ p S), ?_⟩
  exact (Tuple.eq_sort_iff (f := partitionCondMean μ p S).mp rfl).1

/-- There exists a permutation `σ_star : Equiv.Perm (Fin k)` whose contiguous partition
`contiguousPartition p σ_star` maximizes `partitionObjective μ p` simultaneously over all
permutations and over all admissible unit-interval partitions. -/
theorem exists_optimal_perm_contiguousPartition (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {k : ℕ} (p : PMF (Fin k))
    (hp : ∀ i, 0 < (p i).toReal) :
    ∃ σ_star : Equiv.Perm (Fin k),
      (∀ σ : Equiv.Perm (Fin k),
        partitionObjective μ p (contiguousPartition p σ) ≤
          partitionObjective μ p (contiguousPartition p σ_star)) ∧
      (∀ S : Fin k → Set ℝ, IsAdmissiblePartition p S →
        partitionObjective μ p S ≤ partitionObjective μ p (contiguousPartition p σ_star)) := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin k))).Nonempty :=
    ⟨Equiv.refl (Fin k), Finset.mem_univ _⟩
  obtain ⟨σ_star, _, hmax_perm⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Equiv.Perm (Fin k) ↦ partitionObjective μ p (contiguousPartition p σ)) hne
  refine ⟨σ_star, fun σ ↦ hmax_perm σ (Finset.mem_univ σ), fun S hS ↦ ?_⟩
  obtain ⟨σ, hσ_mono⟩ := exists_perm_monotone_partitionCondMean μ p S
  exact (contiguousPartition_isMax_in_category μ hμ p hp σ hS hσ_mono).trans
    (hmax_perm σ (Finset.mem_univ σ))

end GlobalPartitionOptimality

/-! ### Properties of the closed-form optimal quantizer `optimalQuantizer` -/

section OptimalQuantizerProperties

/-- The discrete generalized inverse CDF `discreteInvCdf q : ℝ → Fin k` is Borel measurable. -/
theorem measurable_discreteInvCdf {k : ℕ} [NeZero k] (q : PMF (Fin k)) :
    Measurable (discreteInvCdf q) := by
  intro s _
  have hs_eq : s = ⋃ i ∈ s, {i} := (Set.biUnion_of_singleton s).symm
  rw [hs_eq, Set.preimage_iUnion₂]
  refine s.toFinite.measurableSet_biUnion fun r _ ↦ ?_
  have hlt0 : ∀ {u : ℝ}, u < 0 → discreteInvCdf q u = ⟨0, NeZero.pos k⟩ := by
    intro u hu0
    have hne : (Finset.univ.filter fun i : Fin k ↦ u < discreteCdf q i).Nonempty := by
      refine ⟨⟨0, NeZero.pos k⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, discreteCdf_eq_cumProb]
      exact lt_of_lt_of_le hu0 (cumProb_nonneg q (Equiv.refl _) _)
    rw [discreteInvCdf_def]
    simp only [hne, ↓reduceDIte]
    refine le_antisymm (Finset.min'_le _ _ ?_) (Fin.zero_le _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, discreteCdf_eq_cumProb]
    exact lt_of_lt_of_le hu0 (cumProb_nonneg q (Equiv.refl _) _)
  have hge1 : ∀ {u : ℝ}, 1 ≤ u →
      discreteInvCdf q u = ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩ := by
    intro u hu1
    have hempty : ¬(Finset.univ.filter fun i : Fin k ↦ u < discreteCdf q i).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt, discreteCdf_eq_cumProb]
      exact (cumProb_le_one q (Equiv.refl _) _).trans hu1
    rw [discreteInvCdf_def]
    simp only [hempty, ↓reduceDIte]
  have hpre : discreteInvCdf q ⁻¹' {r} =
      Set.Ico (cumProb q (Equiv.refl _) r.val) (cumProb q (Equiv.refl _) (r.val + 1)) ∪
        (if r = ⟨0, NeZero.pos k⟩ then Set.Iio (0 : ℝ) else ∅) ∪
        (if r = ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩ then Set.Ici (1 : ℝ) else ∅) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    rcases lt_or_ge u 0 with hu0 | hu0
    · rw [hlt0 hu0]
      have hnot_ico : u ∉ Set.Ico (cumProb q (Equiv.refl _) r.val)
          (cumProb q (Equiv.refl _) (r.val + 1)) := by
        simp only [Set.mem_Ico, not_and_or, not_le]
        exact Or.inl (hu0.trans_le (cumProb_nonneg q (Equiv.refl _) r.val))
      have hnot_ici : u ∉ if r = ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩ then
          Set.Ici (1 : ℝ) else ∅ := by
        split_ifs <;> simp [not_le.mpr (hu0.trans zero_lt_one)]
      simp only [hnot_ico, false_or, hnot_ici, or_false]
      split_ifs with h0
      · simp [h0, hu0]
      · simpa using Ne.symm h0
    · rcases lt_or_ge u 1 with hu1 | hu1
      · have hnot_iio : u ∉ if r = ⟨0, NeZero.pos k⟩ then Set.Iio (0 : ℝ) else ∅ := by
          split_ifs <;> simp [not_lt.mpr hu0]
        have hnot_ici : u ∉ if r = ⟨k - 1, Nat.sub_lt (NeZero.pos k) zero_lt_one⟩ then
            Set.Ici (1 : ℝ) else ∅ := by
          split_ifs <;> simp [not_le.mpr hu1]
        simp only [hnot_iio, or_false, hnot_ici]
        exact discreteInvCdf_eq_iff q hu0 hu1 r
      · rw [hge1 hu1]
        have hnot_ico : u ∉ Set.Ico (cumProb q (Equiv.refl _) r.val)
            (cumProb q (Equiv.refl _) (r.val + 1)) := by
          simp only [Set.mem_Ico, not_and_or, not_lt]
          exact Or.inr ((cumProb_le_one q (Equiv.refl _) (r.val + 1)).trans hu1)
        have hnot_iio : u ∉ if r = ⟨0, NeZero.pos k⟩ then Set.Iio (0 : ℝ) else ∅ := by
          split_ifs <;> simp [not_lt.mpr (zero_le_one.trans hu1)]
        simp only [hnot_ico, hnot_iio, or_self, false_or]
        split_ifs with hlast
        · simp [hlast, hu1]
        · simp [Ne.symm hlast]
  rw [hpre]
  refine (measurableSet_Ico.union ?_).union ?_
  · split_ifs <;> simp [measurableSet_Iio]
  · split_ifs <;> simp [measurableSet_Ici]

/-- `optimalQuantizer μ p σ : ℝ → Fin k` is Borel measurable. -/
theorem measurable_optimalQuantizer {k : ℕ} [NeZero k] (μ : Measure ℝ) (p : PMF (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    Measurable (optimalQuantizer μ p σ) :=
  (measurable_of_countable (⇑σ)).comp
    ((measurable_discreteInvCdf (p.map σ.symm)).comp (ProbabilityTheory.cdf μ).mono.measurable)

private lemma quantizerOfPartition_eq_of_cdf_mem_cell {k : ℕ} [NeZero k] (μ : Measure ℝ)
    {p : PMF (Fin k)} {S : Fin k → Set ℝ} (hS : IsAdmissiblePartition p S) {w : ℝ} {i : Fin k}
    (hw : ProbabilityTheory.cdf μ w ∈ S i) :
    quantizerOfPartition μ S w = i := by
  classical
  have hex : ∃ j : Fin k, ProbabilityTheory.cdf μ w ∈ S j := ⟨i, hw⟩
  rw [quantizerOfPartition_def]
  split_ifs
  by_contra hne
  exact Set.disjoint_left.mp (hS.pairwise_disjoint hne) (Classical.choose_spec hex) hw

/-- Wherever `ProbabilityTheory.cdf μ w ∈ Set.Ioo 0 1`, `optimalQuantizer μ p σ w` agrees
pointwise with `quantizerOfPartition μ (contiguousPartition p σ) w`. -/
theorem optimalQuantizer_eq_quantizerOfPartition_of_cdf_mem_Ioo {k : ℕ} [NeZero k]
    (μ : Measure ℝ) (p : PMF (Fin k)) (σ : Equiv.Perm (Fin k)) {w : ℝ}
    (hw : ProbabilityTheory.cdf μ w ∈ Set.Ioo (0 : ℝ) 1) :
    optimalQuantizer μ p σ w = quantizerOfPartition μ (contiguousPartition p σ) w := by
  have hadm := isAdmissiblePartition_contiguousPartition p σ
  have hw_union : ProbabilityTheory.cdf μ w ∈ ⋃ i : Fin k, contiguousPartition p σ i := by
    rwa [hadm.iUnion_eq]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw_union
  rw [optimalQuantizer_eq_of_cdf_mem_contiguousPartition μ p σ hi,
    quantizerOfPartition_eq_of_cdf_mem_cell μ hadm hi]

/-- For an atomless probability measure `μ`, `optimalQuantizer μ p σ` agrees `μ`-almost
everywhere with `quantizerOfPartition μ (contiguousPartition p σ)`. -/
theorem optimalQuantizer_ae_eq_quantizerOfPartition {k : ℕ} [NeZero k] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (p : PMF (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    optimalQuantizer μ p σ =ᵐ[μ] quantizerOfPartition μ (contiguousPartition p σ) := by
  have hcdf_map : μ.map (ProbabilityTheory.cdf μ) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    Measure.cdf_map_eq_volume_restrict μ
  have hcdf_meas : Measurable (ProbabilityTheory.cdf μ) :=
    (ProbabilityTheory.cdf μ).mono.measurable
  have hnull : μ ((ProbabilityTheory.cdf μ) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply hcdf_meas measurableSet_Ioo.compl, hcdf_map,
      Measure.restrict_apply measurableSet_Ioo.compl]
    have hdiff : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {(0 : ℝ)} ∪ {(1 : ℝ)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Icc,
        Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hnot, hx0, hx1⟩
        rcases eq_or_lt_of_le hx0 with rfl | hx0'
        · exact Or.inl rfl
        · exact Or.inr (le_antisymm hx1 (not_lt.mp fun hlt ↦ hnot ⟨hx0', hlt⟩))
      · rintro (rfl | rfl)
        · exact ⟨by simp, le_rfl, zero_le_one⟩
        · exact ⟨by simp, zero_le_one, le_rfl⟩
    rw [hdiff]
    exact measure_union_null (measure_singleton (0 : ℝ)) (measure_singleton (1 : ℝ))
  filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
  simp only [Set.mem_compl_iff, Set.mem_preimage, Classical.not_not] at hw
  exact optimalQuantizer_eq_quantizerOfPartition_of_cdf_mem_Ioo μ p σ hw

/-- For an atomless probability measure `μ`, `optimalQuantizer μ p σ` has exact output
distribution `p.toMeasure`. -/
theorem map_optimalQuantizer_eq {k : ℕ} [NeZero k] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (p : PMF (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    μ.map (optimalQuantizer μ p σ) = p.toMeasure := by
  rw [Measure.map_congr (optimalQuantizer_ae_eq_quantizerOfPartition μ p σ)]
  exact map_quantizerOfPartition_eq μ (isAdmissiblePartition_contiguousPartition p σ)

/-- For an atomless probability measure `μ`, `lawMmse μ (optimalQuantizer μ p σ)` equals
`lawMmse μ (quantizerOfPartition μ (contiguousPartition p σ))`. -/
theorem lawMmse_optimalQuantizer_eq {k : ℕ} [NeZero k] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (p : PMF (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    lawMmse μ (optimalQuantizer μ p σ) =
      lawMmse μ (quantizerOfPartition μ (contiguousPartition p σ)) := by
  rw [lawMmse_def, lawMmse_def, mmse_def, mmse_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, id_eq]
  refine exists_congr fun g ↦ ?_
  have hae : (fun w : ℝ ↦ (w - g (optimalQuantizer μ p σ w)) ^ 2) =ᵐ[μ]
      fun w : ℝ ↦ (w - g (quantizerOfPartition μ (contiguousPartition p σ) w)) ^ 2 := by
    filter_upwards [optimalQuantizer_ae_eq_quantizerOfPartition μ p σ] with w hw
    rw [hw]
  rw [integral_congr_ae hae]

end OptimalQuantizerProperties

/-! ### Main Theorem (`Theorem 1`) -/

section MainTheorem

/-- **Main Theorem (`quantization.tex`, Theorem 1, Eqs. `(1)`, `(37)`,
`(38)`)**: for any continuous real probability law `μ` with finite second moment and any target
distribution `p` with positive masses on `Fin k`, there exists a permutation `σ_star` maximizing
`partitionObjective μ p (contiguousPartition p σ)` over all `σ : Equiv.Perm (Fin k)` such that
the closed-form quantizer $f^*(w) = \sigma^*(F_{\sigma^{*-1}(X)}^{-1}(F_\mu(w)))$ is measurable,
has output law `p.toMeasure`, and achieves the global minimum of `lawMmse μ f` among all
measurable quantizers `f : ℝ → Fin k` satisfying `μ.map f = p.toMeasure`. -/
theorem exists_optimal_perm_and_quantizer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : MemLp id 2 μ) {k : ℕ} [NeZero k] (p : PMF (Fin k))
    (hp : ∀ i, 0 < (p i).toReal) :
    ∃ σ_star : Equiv.Perm (Fin k),
      (∀ σ : Equiv.Perm (Fin k),
        partitionObjective μ p (contiguousPartition p σ) ≤
          partitionObjective μ p (contiguousPartition p σ_star)) ∧
      Measurable (optimalQuantizer μ p σ_star) ∧
      μ.map (optimalQuantizer μ p σ_star) = p.toMeasure ∧
      ∀ f : ℝ → Fin k, Measurable f → μ.map f = p.toMeasure →
        lawMmse μ (optimalQuantizer μ p σ_star) ≤ lawMmse μ f := by
  obtain ⟨σ_star, hmax_perm, hmax_part⟩ :=
    exists_optimal_perm_contiguousPartition μ (hμ.integrable one_le_two) p hp
  have hadm := isAdmissiblePartition_contiguousPartition p σ_star
  obtain ⟨_, _, hmin_mmse⟩ := quantizerOfPartition_isMin_lawMmse μ hμ p hadm hmax_part
  refine ⟨σ_star, hmax_perm, measurable_optimalQuantizer μ p σ_star,
    map_optimalQuantizer_eq μ p σ_star, fun f hf hmap ↦ ?_⟩
  rw [lawMmse_optimalQuantizer_eq]
  exact hmin_mmse f hf hmap

/-- **Random-variable formulation of Theorem 1**: for a real-valued random variable `W : Ω → ℝ`
on a probability space `(Ω, P)` with finite second moment and atomless law `P.map W`, there
exists `σ_star : Equiv.Perm (Fin k)` such that `f_star := optimalQuantizer (P.map W) p σ_star`
satisfies `P.map (f_star ∘ W) = p.toMeasure` and minimizes `mmse P W (f ∘ W)` over all measurable
quantizers `f : ℝ → Fin k` with `P.map (f ∘ W) = p.toMeasure`. -/
theorem exists_optimal_quantizer_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW_meas : Measurable W) (hW_L2 : MemLp W 2 P)
    [NullSingletonClass (P.map W)] {k : ℕ} [NeZero k] (p : PMF (Fin k))
    (hp : ∀ i, 0 < (p i).toReal) :
    ∃ σ_star : Equiv.Perm (Fin k),
      Measurable (optimalQuantizer (P.map W) p σ_star) ∧
      P.map (optimalQuantizer (P.map W) p σ_star ∘ W) = p.toMeasure ∧
      ∀ f : ℝ → Fin k, Measurable f → P.map (f ∘ W) = p.toMeasure →
        mmse P W (optimalQuantizer (P.map W) p σ_star ∘ W) ≤ mmse P W (f ∘ W) := by
  have hid_L2 : MemLp id 2 (P.map W) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW_meas.aemeasurable).mpr hW_L2
  obtain ⟨σ_star, _, hf_meas, hf_map, hf_min⟩ :=
    exists_optimal_perm_and_quantizer (P.map W) hid_L2 p hp
  have hlaw_eq : ∀ f : ℝ → Fin k, Measurable f → mmse P W (f ∘ W) = lawMmse (P.map W) f := by
    intro f hf
    rw [lawMmse_def, mmse_def, mmse_def]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, id_eq]
    refine exists_congr fun g ↦ ?_
    have hg_meas : StronglyMeasurable fun x : ℝ ↦ (x - g (f x)) ^ 2 :=
      ((measurable_id.sub ((measurable_of_countable g).comp hf)).pow_const 2).stronglyMeasurable
    rw [integral_map hW_meas.aemeasurable hg_meas.aestronglyMeasurable]
    rfl
  refine ⟨σ_star, hf_meas, ?_, ?_⟩
  · rw [← Measure.map_map hf_meas hW_meas, hf_map]
  · intro f hf hmap
    rw [hlaw_eq _ hf_meas, hlaw_eq f hf]
    apply hf_min f hf
    rw [Measure.map_map hf hW_meas, hmap]

/-! ### Bridge between `discreteInvCdf` and `MeasureTheory.Measure.quantile` -/

/-- For any PMF `q : PMF (Fin k)` and level `u ∈ (0, 1)` strictly between `cumProb q id r` and
`cumProb q id (r + 1)` (i.e. off the finite jump grid), `(discreteInvCdf q u : ℝ)` coincides
with `MeasureTheory.Measure.quantile` of the embedded law
`q.toMeasure.map (fun i : Fin k ↦ (i : ℝ))`. -/
theorem discreteInvCdf_eq_quantile_of_strict_Ioo {k : ℕ} [NeZero k] (q : PMF (Fin k))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r : Fin k)
    (hlo : cumProb q (Equiv.refl _) r.val < u)
    (hhi : u < cumProb q (Equiv.refl _) (r.val + 1)) :
    (discreteInvCdf q u : ℝ) =
      (q.toMeasure.map (fun i : Fin k ↦ (i : ℝ))).quantile u := by
  have hinv : discreteInvCdf q u = r :=
    (discreteInvCdf_eq_iff q hu0.le hu1 r).mpr ⟨hlo.le, hhi⟩
  rw [hinv]
  set ν : Measure ℝ := q.toMeasure.map (fun i : Fin k ↦ (i : ℝ))
  have hcdf_eval : ∀ j : Fin k, ProbabilityTheory.cdf ν (j : ℝ) = discreteCdf q j := by
    intro j
    rw [cdf_eq_real, Measure.real,
      Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
      PMF.toMeasure_apply _ (measurableSet_Iic.preimage (measurable_of_countable _)),
      discreteCdf_def, tsum_fintype]
    have hsum_eq : ∑ x : Fin k,
        ((fun i : Fin k ↦ (i : ℝ)) ⁻¹' Set.Iic (j : ℝ)).indicator (⇑q) x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin k ↦ x ≤ j), q x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.val ≤ j.val <;> simp [hx, Fin.le_def]
    rw [hsum_eq, ENNReal.toReal_sum fun x _ ↦ q.apply_ne_top x]
  symm
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff ν hu0 hu1, hcdf_eval r, discreteCdf_eq_cumProb]
    exact hhi.le
  · rw [Measure.quantile_def]
    refine le_csInf (Measure.nonempty_setOf_le_cdf ν hu1) ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hlt
    push Not at hlt
    have hcdf_lt : ProbabilityTheory.cdf ν x ≤ cumProb q (Equiv.refl _) r.val := by
      rw [cdf_eq_real, Measure.real,
        Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
        PMF.toMeasure_apply _ (measurableSet_Iic.preimage (measurable_of_countable _)),
        cumProb_def, tsum_fintype]
      have hsub : ∀ i : Fin k,
          ((fun j : Fin k ↦ (j : ℝ)) ⁻¹' Set.Iic x).indicator (⇑q) i ≤
          if i.val < r.val then q i else 0 := by
        intro i
        by_cases hix : (i.val : ℝ) ≤ x
        · have hir : i.val < r.val := Nat.cast_lt.mp (lt_of_le_of_lt hix hlt)
          simp [hix, hir]
        · by_cases hir : i.val < r.val <;> simp [hix, hir]
      have hle_enn : ∑ i : Fin k,
          ((fun j : Fin k ↦ (j : ℝ)) ⁻¹' Set.Iic x).indicator (⇑q) i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < r.val), q i := by
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum fun i _ ↦ hsub i
      have hne_top : ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < r.val), q i ≠ ⊤ :=
        fun i _ ↦ q.apply_ne_top i
      simp only [Equiv.refl_apply]
      rw [← ENNReal.toReal_sum hne_top]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne_top) hle_enn
    linarith

end MainTheorem

/-! ### Non-vacuity and intended-domain sanity checks -/

section NonVacuity

/-- Real probability weights `(0.1, 0.2, 0.3, 0.4)` on `Fin 4` (`quantization.tex`,
Section IV.A). -/
def exampleWeightsFin4 : Fin 4 → ℝ :=
  ![1 / 10, 2 / 10, 3 / 10, 4 / 10]

/-- Target PMF `(0.1, 0.2, 0.3, 0.4)` on `Fin 4` (`quantization.tex`, Section IV.A). -/
def examplePmfFin4 : PMF (Fin 4) :=
  PMF.ofFintype (fun i : Fin 4 ↦ ENNReal.ofReal (exampleWeightsFin4 i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
      fin_cases i <;> simp [exampleWeightsFin4] <;> norm_num]
    simp only [Fin.sum_univ_four, exampleWeightsFin4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num)

/-- Intended-domain non-vacuity witness (`quantization.tex`, Section IV.A): Theorem 1's
hypotheses are jointly satisfied for the standard Gaussian source `gaussianReal 0 1` and the
4-point target distribution `(0.1, 0.2, 0.3, 0.4)`. -/
theorem exists_optimal_quantizer_standard_gaussian_fin4 :
    ∃ σ_star : Equiv.Perm (Fin 4),
      Measurable (optimalQuantizer (ProbabilityTheory.gaussianReal 0 1) examplePmfFin4 σ_star) ∧
      (ProbabilityTheory.gaussianReal 0 1).map
        (optimalQuantizer (ProbabilityTheory.gaussianReal 0 1) examplePmfFin4 σ_star) =
        examplePmfFin4.toMeasure := by
  let _ : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hmem : MemLp id 2 (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_id_gaussianReal 2
  have hp : ∀ i : Fin 4, 0 < (examplePmfFin4 i).toReal := by
    intro i
    fin_cases i <;> simp [examplePmfFin4, exampleWeightsFin4] <;> norm_num
  obtain ⟨σ_star, _, hf_meas, hf_map, _⟩ :=
    exists_optimal_perm_and_quantizer (ProbabilityTheory.gaussianReal 0 1) hmem examplePmfFin4 hp
  exact ⟨σ_star, hf_meas, hf_map⟩

end NonVacuity

end Papers.arxiv_2606_10458
