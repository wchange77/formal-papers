module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo D'Alberto, Ashish Siarasao, Elliott
   Delaye, Rajeev Patwari, "Ablation, Statistical Inference, and Validation for KV-Cache
   Compression", arXiv:2607.09683 (v1), https://arxiv.org/abs/2607.09683v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.EnergyScore
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Data.Finset.Sort
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2607_09683.AttentionAndMetrics
public import Papers.arxiv_2607_09683.SpectralCalibration
public import Papers.arxiv_2607_09683.TurboQuantAndQJL
public import Papers.arxiv_2607_09683.WaterFilling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_09683.JensenSoftmax
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Statistical Validation, 6D Energy Distance, Attention KL Divergence, and Top-k Recall

This module formalizes the statistical validation metrics and 6D error-space inference framework
from Paolo D'Alberto, Ashish Siarasao, Elliott Delaye, and Rajeev Patwari, *"Ablation,
Statistical Inference, and Validation for KV-Cache Compression"* (`arXiv:2607.09683v1`).

## Main declarations

- **Two-sample Kolmogorov–Smirnov statistic**: `twoSampleKS`, `twoSampleKS_nonneg`,
  `twoSampleKS_le_one`, `twoSampleKS_self`, `twoSampleKS_comm`, `twoSampleKS_triangle`,
  `twoSampleKS_eq_zero_iff`, `twoSampleKS_comp_strictMono`, and `twoSampleKS_fin_two_witness`.
- **6D error-space empirical energy distance**: `errorSpaceEnergyDistSq`,
  `errorSpaceEnergyDistSq_nonneg`, `errorSpaceEnergyDistSq_symm`, `errorSpaceEnergyDistSq_self`,
  `errorSpaceEnergyDistSq_eq_zero_iff`, `errorSpaceEnergyDistSq_isometry`,
  `errorSpaceEnergyDistSq_perm`, and `errorSpaceEnergyDistSq_fin_two_pos`.
- **Attention KL divergence**: `attentionRowMeasure`, `attentionRowKL`, `meanAttentionKL`,
  `klDiv_attentionRowMeasure_eq_ofReal`, `klDiv_attentionRowMeasure_ne_top`,
  `attentionRowKL_nonneg`, `attentionRowKL_self`, `attentionRowKL_eq_zero_iff`,
  `meanAttentionKL_nonneg`, `meanAttentionKL_self`, and `meanAttentionKL_eq_zero_iff`.
- **Top-$k$ attention recall**: `topKOrder`, `topKList`, `topKSet`, `topKRecall`,
  `topKSet_card`, `topKRecall_nonneg`, `topKRecall_le_one`, `topKRecall_self`,
  `topKRecall_eq_one_of_orderEquiv`, `topKRecall_eq_one_of_strictMono`, and
  `topKSet_attentionWeights_eq_attentionScore`.
- **Cross-module invariance and end-to-end witness**: `tqRotate_preserves_attentionScore`,
  `tqRotate_preserves_attentionWeights`, `tqRotate_preserves_attention`,
  `tqRotate_unrotate_preserves_attention`, `attentionRowKL_tqRotate`, and
  `kvCache_end_to_end_pipeline_witness`.

## Source correspondence

Corresponds to `kvcache_compression_benchmark.tex`
(`arXiv:2607.09683v1`):

- Section 2 (Background, lines 244–255): 6D error-space analysis via `errorPoint6D`,
  Kolmogorov–Smirnov test (`twoSampleKS`), and energy distance (`errorSpaceEnergyDistSq`).
- Section 5 (Results II: Statistical Validation, Table 2, lines 388–421): two-sample KS
  validation (`twoSampleKS`), attention KL divergence (`attentionRowKL`, `meanAttentionKL`), and
  top-$k$ attention recall (`topKSet`, `topKRecall`, with $k = 5$ for `topk5`).
- Section 8.1 (Figures 6–7, lines 726–798): empirical squared energy distance
  `errorSpaceEnergyDistSq` separating 6D scheme distributions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_09683

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Two-Sample Kolmogorov–Smirnov Statistic -/

section TwoSampleKS

/-- Two-sample Kolmogorov–Smirnov statistic comparing empirical probability distributions of two
nonempty finite real samples `x : ι → ℝ` and `y : κ → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def twoSampleKS {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  ProbabilityTheory.kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
    (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ)

/-- Definitional expansion of `twoSampleKS`. -/
lemma twoSampleKS_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) :
    twoSampleKS x y =
      ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) := by rfl

/-- Supremum representation of `twoSampleKS` in terms of `ProbabilityTheory.empiricalCdfOfFintype`.
-/
theorem twoSampleKS_eq_sSup_empiricalCdf {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (x : ι → ℝ) (y : κ → ℝ) :
    twoSampleKS x y =
      sSup (Set.range fun t : ℝ ↦
        |ProbabilityTheory.empiricalCdfOfFintype x t -
          ProbabilityTheory.empiricalCdfOfFintype y t|) := by
  rw [twoSampleKS_def, ProbabilityTheory.kolmogorovSmirnovDist_def]
  rfl

/-- Pointwise CDF gap is bounded above by `twoSampleKS x y`. -/
theorem abs_empiricalCdfOfFintype_sub_le_twoSampleKS {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (x : ι → ℝ) (y : κ → ℝ) (t : ℝ) :
    |ProbabilityTheory.empiricalCdfOfFintype x t -
      ProbabilityTheory.empiricalCdfOfFintype y t| ≤ twoSampleKS x y :=
  ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist _ _ t

/-- Least-upper-bound characterization of `twoSampleKS x y ≤ c`. -/
theorem twoSampleKS_le_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {x : ι → ℝ} {y : κ → ℝ} {c : ℝ} :
    twoSampleKS x y ≤ c ↔
      ∀ t : ℝ,
        |ProbabilityTheory.empiricalCdfOfFintype x t -
          ProbabilityTheory.empiricalCdfOfFintype y t| ≤ c :=
  ProbabilityTheory.kolmogorovSmirnovDist_le_iff

/-- `twoSampleKS` is always nonnegative. -/
theorem twoSampleKS_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) : 0 ≤ twoSampleKS x y :=
  ProbabilityTheory.kolmogorovSmirnovDist_nonneg _ _

/-- `twoSampleKS` is bounded above by `1`. -/
theorem twoSampleKS_le_one {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) : twoSampleKS x y ≤ 1 :=
  ProbabilityTheory.kolmogorovSmirnovDist_le_one _ _

/-- `twoSampleKS` vanishes when both samples coincide. -/
@[simp, grind =]
lemma twoSampleKS_self {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    twoSampleKS x x = 0 :=
  ProbabilityTheory.kolmogorovSmirnovDist_self _

/-- Symmetry of `twoSampleKS`. -/
theorem twoSampleKS_comm {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) : twoSampleKS x y = twoSampleKS y x :=
  ProbabilityTheory.kolmogorovSmirnovDist_comm _ _

/-- Triangle inequality for `twoSampleKS`. -/
theorem twoSampleKS_triangle {ι κ μ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    [Fintype μ] [Nonempty μ] (x : ι → ℝ) (y : κ → ℝ) (z : μ → ℝ) :
    twoSampleKS x z ≤ twoSampleKS x y + twoSampleKS y z :=
  ProbabilityTheory.kolmogorovSmirnovDist_triangle _ _ _

/-- Identity of indiscernibles: `twoSampleKS x y = 0` iff the empirical probability measures of `x`
and `y` are equal. -/
theorem twoSampleKS_eq_zero_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) :
    twoSampleKS x y = 0 ↔
      TauCeti.Probability.empiricalMeasureOfFintype x =
        TauCeti.Probability.empiricalMeasureOfFintype y := by
  rw [twoSampleKS_def, ProbabilityTheory.kolmogorovSmirnovDist_eq_zero_iff,
    ProbabilityMeasure.toMeasure_injective.eq_iff]

/-- Reindexing invariance of `twoSampleKS` under equivalences of the sample index types. -/
theorem twoSampleKS_comp_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Nonempty ι] [Fintype ι']
    [Nonempty ι'] [Fintype κ] [Nonempty κ] [Fintype κ'] [Nonempty κ']
    (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (x : ι → ℝ) (y : κ → ℝ) :
    twoSampleKS (x ∘ e₁) (y ∘ e₂) = twoSampleKS x y := by
  rw [twoSampleKS_def, twoSampleKS_def,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]

private lemma empiricalCdf_comp_eq_empty {ι : Type*} [Fintype ι] [Nonempty ι] {f : ℝ → ℝ}
    (x : ι → ℝ) {s m : ℝ} (hs : ∀ i : ι, ¬ f (x i) ≤ s) (hm : ∀ i : ι, ¬ x i ≤ m) :
    ProbabilityTheory.empiricalCdfOfFintype (f ∘ x) s =
      ProbabilityTheory.empiricalCdfOfFintype x m := by
  rw [ProbabilityTheory.empiricalCdfOfFintype_apply,
    ProbabilityTheory.empiricalCdfOfFintype_apply]
  congr 1
  have h1 : (∑ i : ι, (Set.Iic s).indicator (1 : ℝ → ℝ) ((f ∘ x) i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hs i) _
  have h2 : (∑ i : ι, (Set.Iic m).indicator (1 : ℝ → ℝ) (x i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hm i) _
  rw [h1, h2]

private lemma empiricalCdf_comp_eq_of_iff {ι : Type*} [Fintype ι] [Nonempty ι] {f : ℝ → ℝ}
    (x : ι → ℝ) {s t : ℝ} (hiff : ∀ i : ι, f (x i) ≤ s ↔ x i ≤ t) :
    ProbabilityTheory.empiricalCdfOfFintype (f ∘ x) s =
      ProbabilityTheory.empiricalCdfOfFintype x t := by
  rw [ProbabilityTheory.empiricalCdfOfFintype_apply,
    ProbabilityTheory.empiricalCdfOfFintype_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i ≤ t
  · simp [Function.comp_apply, h, (hiff i).mpr h]
  · have h' : ¬ f (x i) ≤ s := fun hs ↦ h ((hiff i).mp hs)
    simp [Function.comp_apply, h, h']

/-- Distribution-free invariance of `twoSampleKS` under any strictly monotone transformation
`f : ℝ → ℝ`. -/
theorem twoSampleKS_comp_strictMono {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] {f : ℝ → ℝ} (hf : StrictMono f) (x : ι → ℝ) (y : κ → ℝ) :
    twoSampleKS (f ∘ x) (f ∘ y) = twoSampleKS x y := by
  classical
  rw [twoSampleKS_eq_sSup_empiricalCdf, twoSampleKS_eq_sSup_empiricalCdf]
  refine congrArg sSup ?_
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    let A : Finset ι := Finset.univ.filter fun i ↦ f (x i) ≤ s
    let B : Finset κ := Finset.univ.filter fun j ↦ f (y j) ≤ s
    let C : Finset ℝ := A.image x ∪ B.image y
    rcases C.eq_empty_or_nonempty with hC | hC
    · have hsx : ∀ i : ι, ¬ f (x i) ≤ s := by
        intro i hi
        have hxi : x i ∈ C :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hi⟩))
        simp [hC] at hxi
      have hsy : ∀ j : κ, ¬ f (y j) ≤ s := by
        intro j hj
        have hyj : y j ∈ C :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hj⟩))
        simp [hC] at hyj
      let m := min (Finset.univ.inf' Finset.univ_nonempty x)
        (Finset.univ.inf' Finset.univ_nonempty y) - 1
      have hmx : ∀ i : ι, ¬ x i ≤ m := fun i hle ↦ by
        have hinf := Finset.inf'_le x (Finset.mem_univ i)
        have hmin := min_le_left (Finset.univ.inf' Finset.univ_nonempty x)
          (Finset.univ.inf' Finset.univ_nonempty y)
        linarith
      have hmy : ∀ j : κ, ¬ y j ≤ m := fun j hle ↦ by
        have hinf := Finset.inf'_le y (Finset.mem_univ j)
        have hmin := min_le_right (Finset.univ.inf' Finset.univ_nonempty x)
          (Finset.univ.inf' Finset.univ_nonempty y)
        linarith
      refine ⟨m, ?_⟩
      rw [empiricalCdf_comp_eq_empty x hsx hmx, empiricalCdf_comp_eq_empty y hsy hmy]
    · let t := C.max' hC
      have hft_le : f t ≤ s := by
        dsimp only [t]
        rcases Finset.mem_union.mp (Finset.max'_mem C hC) with hx | hy
        · obtain ⟨i, hiA, hix⟩ := Finset.mem_image.mp hx
          rw [← hix]
          exact (Finset.mem_filter.mp hiA).2
        · obtain ⟨j, hjB, hjy⟩ := Finset.mem_image.mp hy
          rw [← hjy]
          exact (Finset.mem_filter.mp hjB).2
      have hiffx : ∀ i : ι, f (x i) ≤ s ↔ x i ≤ t := fun i ↦
        ⟨fun h ↦ Finset.le_max' C (x i) (Finset.mem_union_left _
          (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))),
         fun h ↦ (hf.monotone h).trans hft_le⟩
      have hiffy : ∀ j : κ, f (y j) ≤ s ↔ y j ≤ t := fun j ↦
        ⟨fun h ↦ Finset.le_max' C (y j) (Finset.mem_union_right _
          (Finset.mem_image_of_mem y (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))),
         fun h ↦ (hf.monotone h).trans hft_le⟩
      refine ⟨t, ?_⟩
      rw [empiricalCdf_comp_eq_of_iff x hiffx, empiricalCdf_comp_eq_of_iff y hiffy]
  · rintro ⟨t, rfl⟩
    refine ⟨f t, ?_⟩
    rw [empiricalCdf_comp_eq_of_iff x (fun i ↦ hf.le_iff_le),
      empiricalCdf_comp_eq_of_iff y (fun j ↦ hf.le_iff_le)]

/-- Translation invariance of `twoSampleKS`. -/
theorem twoSampleKS_add_const {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (c : ℝ) :
    twoSampleKS (fun i ↦ x i + c) (fun j ↦ y j + c) = twoSampleKS x y :=
  twoSampleKS_comp_strictMono (strictMono_id.add_const c) x y

/-- Positive scaling invariance of `twoSampleKS`. -/
theorem twoSampleKS_smul_pos {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {c : ℝ} (hc : 0 < c) (x : ι → ℝ) (y : κ → ℝ) :
    twoSampleKS (fun i ↦ c * x i) (fun j ↦ c * y j) = twoSampleKS x y :=
  twoSampleKS_comp_strictMono (strictMono_id.const_mul hc) x y

/-- Concrete non-degenerate `Fin 2` separation witness for `twoSampleKS`: the interleaved samples
`![0, 2]` and `![1, 3]` achieve `twoSampleKS = 1 / 2`. -/
theorem twoSampleKS_fin_two_witness :
    let x : Fin 2 → ℝ := ![0, 2]
    let y : Fin 2 → ℝ := ![1, 3]
    twoSampleKS x y = 1 / 2 ∧ 0 < twoSampleKS x y ∧ twoSampleKS x y < 1 := by
  intro x y
  have hval : twoSampleKS x y = 1 / 2 := by
    apply le_antisymm
    · rw [twoSampleKS_le_iff]
      intro t
      rw [ProbabilityTheory.empiricalCdfOfFintype_apply,
        ProbabilityTheory.empiricalCdfOfFintype_apply,
        Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply,
        Set.mem_Iic, Pi.one_apply]
      rcases lt_or_ge t 0 with ht0 | ht0
      · simp only [not_le.mpr ht0, not_le.mpr (ht0.trans (by norm_num : (0 : ℝ) < 1)),
          not_le.mpr (ht0.trans (by norm_num : (0 : ℝ) < 2)),
          not_le.mpr (ht0.trans (by norm_num : (0 : ℝ) < 3)), ite_false]
        norm_num
      · rcases lt_or_ge t 1 with ht1 | ht1
        · simp only [ht0, not_le.mpr ht1, not_le.mpr (ht1.trans (by norm_num : (1 : ℝ) < 2)),
            not_le.mpr (ht1.trans (by norm_num : (1 : ℝ) < 3)), ite_true, ite_false]
          norm_num
        · rcases lt_or_ge t 2 with ht2 | ht2
          · simp only [ht0, ht1, not_le.mpr ht2,
              not_le.mpr (ht2.trans (by norm_num : (2 : ℝ) < 3)), ite_true, ite_false]
            norm_num
          · rcases lt_or_ge t 3 with ht3 | ht3
            · simp only [ht0, ht1, ht2, not_le.mpr ht3, ite_true, ite_false]
              norm_num
            · simp only [ht0, ht1, ht2, ht3, ite_true]
              norm_num
    · have h0 := abs_empiricalCdfOfFintype_sub_le_twoSampleKS x y 0
      rw [ProbabilityTheory.empiricalCdfOfFintype_apply,
        ProbabilityTheory.empiricalCdfOfFintype_apply,
        Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two] at h0
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Set.indicator_apply,
        Set.mem_Iic, Pi.one_apply] at h0
      norm_num at h0
      exact h0
  exact ⟨hval, by linarith, by linarith⟩

end TwoSampleKS

/-! ### 2. 6D Error-Space Empirical Energy Distance -/

section ErrorSpaceEnergyDistance

/-- Empirical squared energy distance in the six-dimensional error space `EuclideanSpace ℝ (Fin 6)`
between two finite configuration ensembles `x : ι → EuclideanSpace ℝ (Fin 6)` and
`y : κ → EuclideanSpace ℝ (Fin 6)`. -/
@[nolint defsWithUnderscore]
noncomputable def errorSpaceEnergyDistSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin 6)) (y : κ → EuclideanSpace ℝ (Fin 6)) : ℝ :=
  Statistics.energyDistanceSq Finset.univ Finset.univ x y

/-- Definitional expansion of `errorSpaceEnergyDistSq`. -/
lemma errorSpaceEnergyDistSq_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin 6)) (y : κ → EuclideanSpace ℝ (Fin 6)) :
    errorSpaceEnergyDistSq x y = Statistics.energyDistanceSq Finset.univ Finset.univ x y := by rfl

/-- Nonnegativity of `errorSpaceEnergyDistSq` on nonempty finite ensembles. -/
theorem errorSpaceEnergyDistSq_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (x : ι → EuclideanSpace ℝ (Fin 6)) (y : κ → EuclideanSpace ℝ (Fin 6)) :
    0 ≤ errorSpaceEnergyDistSq x y :=
  Statistics.energyDistanceSq_nonneg Finset.univ_nonempty Finset.univ_nonempty x y

/-- Symmetry of `errorSpaceEnergyDistSq`. -/
theorem errorSpaceEnergyDistSq_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin 6)) (y : κ → EuclideanSpace ℝ (Fin 6)) :
    errorSpaceEnergyDistSq x y = errorSpaceEnergyDistSq y x :=
  Statistics.energyDistanceSq_symm Finset.univ Finset.univ x y

/-- Self-distance vanishing for `errorSpaceEnergyDistSq`. -/
@[simp, grind =]
lemma errorSpaceEnergyDistSq_self {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin 6)) : errorSpaceEnergyDistSq x x = 0 :=
  Statistics.energyDistanceSq_self Finset.univ x

/-- Identity of indiscernibles on empirical distributions in `EuclideanSpace ℝ (Fin 6)`: for
nonempty ensembles, `errorSpaceEnergyDistSq x y = 0` iff `x` and `y` assign equal empirical mass to
every 6D error point. -/
theorem errorSpaceEnergyDistSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (x : ι → EuclideanSpace ℝ (Fin 6)) (y : κ → EuclideanSpace ℝ (Fin 6)) :
    errorSpaceEnergyDistSq x y = 0 ↔
      ∀ p : EuclideanSpace ℝ (Fin 6),
        ((Finset.univ.filter fun i ↦ x i = p).card : ℝ) / (Fintype.card ι : ℝ) =
          ((Finset.univ.filter fun j ↦ y j = p).card : ℝ) / (Fintype.card κ : ℝ) := by
  simpa only [errorSpaceEnergyDistSq_def, Finset.card_univ] using
    Statistics.energyDistanceSq_eq_zero_iff Finset.univ_nonempty Finset.univ_nonempty x y

/-- Invariance of `errorSpaceEnergyDistSq` under any isometry of `EuclideanSpace ℝ (Fin 6)`. -/
theorem errorSpaceEnergyDistSq_isometry {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)} (hf : Isometry f)
    (x : ι → EuclideanSpace ℝ (Fin 6)) (y : κ → EuclideanSpace ℝ (Fin 6)) :
    errorSpaceEnergyDistSq (f ∘ x) (f ∘ y) = errorSpaceEnergyDistSq x y := by
  have hdist : ∀ a b : EuclideanSpace ℝ (Fin 6), ‖f a - f b‖ = ‖a - b‖ := fun a b ↦ by
    simpa only [dist_eq_norm] using hf.dist_eq a b
  simp only [errorSpaceEnergyDistSq_def, Statistics.energyDistanceSq_def, Function.comp_apply,
    hdist]

/-- Translation invariance of `errorSpaceEnergyDistSq`. -/
theorem errorSpaceEnergyDistSq_add_const {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → EuclideanSpace ℝ (Fin 6)) (y : κ → EuclideanSpace ℝ (Fin 6))
    (c : EuclideanSpace ℝ (Fin 6)) :
    errorSpaceEnergyDistSq (fun i ↦ x i + c) (fun j ↦ y j + c) = errorSpaceEnergyDistSq x y :=
  errorSpaceEnergyDistSq_isometry (isometry_add_right c) x y

/-- Scale homogeneity of `errorSpaceEnergyDistSq`: scaling ensembles by `c` scales the squared
energy distance by `|c|`. -/
theorem errorSpaceEnergyDistSq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 6)) (y : κ → EuclideanSpace ℝ (Fin 6)) :
    errorSpaceEnergyDistSq (fun i ↦ c • x i) (fun j ↦ c • y j) =
      |c| * errorSpaceEnergyDistSq x y := by
  have hsub : ∀ a b : EuclideanSpace ℝ (Fin 6), ‖c • a - c • b‖ = |c| * ‖a - b‖ := fun a b ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  simp only [errorSpaceEnergyDistSq_def, Statistics.energyDistanceSq_def, hsub,
    ← Finset.mul_sum]
  ring

/-- Reindexing invariance of `errorSpaceEnergyDistSq` under bijections of the sample index types. -/
theorem errorSpaceEnergyDistSq_comp_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    [Fintype κ'] (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (x : ι → EuclideanSpace ℝ (Fin 6))
    (y : κ → EuclideanSpace ℝ (Fin 6)) :
    errorSpaceEnergyDistSq (x ∘ e₁) (y ∘ e₂) = errorSpaceEnergyDistSq x y := by
  simp only [errorSpaceEnergyDistSq_def, Statistics.energyDistanceSq_def, Function.comp_apply,
    Finset.card_univ, Fintype.card_congr e₁, Fintype.card_congr e₂]
  have hxy :
      (∑ i : ι', ∑ j : κ', ‖x (e₁ i) - y (e₂ j)‖) = ∑ i : ι, ∑ j : κ, ‖x i - y j‖ := by
    trans (∑ i : ι', ∑ j : κ, ‖x (e₁ i) - y j‖)
    · exact Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp fun j ↦ ‖x (e₁ i) - y j‖
    · exact e₁.sum_comp fun i ↦ ∑ j : κ, ‖x i - y j‖
  have hxx :
      (∑ i : ι', ∑ j : ι', ‖x (e₁ i) - x (e₁ j)‖) = ∑ i : ι, ∑ j : ι, ‖x i - x j‖ := by
    trans (∑ i : ι', ∑ j : ι, ‖x (e₁ i) - x j‖)
    · exact Finset.sum_congr rfl fun i _ ↦ e₁.sum_comp fun j ↦ ‖x (e₁ i) - x j‖
    · exact e₁.sum_comp fun i ↦ ∑ j : ι, ‖x i - x j‖
  have hyy :
      (∑ i : κ', ∑ j : κ', ‖y (e₂ i) - y (e₂ j)‖) = ∑ i : κ, ∑ j : κ, ‖y i - y j‖ := by
    trans (∑ i : κ', ∑ j : κ, ‖y (e₂ i) - y j‖)
    · exact Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp fun j ↦ ‖y (e₂ i) - y j‖
    · exact e₂.sum_comp fun i ↦ ∑ j : κ, ‖y i - y j‖
  rw [hxy, hxx, hyy]

/-- Coordinate-permutation invariance of `errorSpaceEnergyDistSq`: permuting the six error
coordinates via `σ : Equiv.Perm (Fin 6)` leaves `errorSpaceEnergyDistSq` unchanged. -/
theorem errorSpaceEnergyDistSq_perm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : Equiv.Perm (Fin 6)) (x : ι → EuclideanSpace ℝ (Fin 6))
    (y : κ → EuclideanSpace ℝ (Fin 6)) :
    errorSpaceEnergyDistSq (fun i ↦ WithLp.toLp 2 ((x i).ofLp ∘ σ))
      (fun j ↦ WithLp.toLp 2 ((y j).ofLp ∘ σ)) = errorSpaceEnergyDistSq x y := by
  let f : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun v ↦ WithLp.toLp 2 (v.ofLp ∘ σ)
  let fHom : EuclideanSpace ℝ (Fin 6) →+ EuclideanSpace ℝ (Fin 6) :=
    { toFun := f
      map_zero' := by ext a; rfl
      map_add' := fun u v ↦ by ext a; rfl }
  have hf : Isometry f := by
    refine AddMonoidHomClass.isometry_of_norm fHom fun v ↦ ?_
    have hsq : ‖fHom v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    nlinarith [norm_nonneg (fHom v), norm_nonneg v, hsq]
  exact errorSpaceEnergyDistSq_isometry hf x y

/-- Non-degenerate `Fin 2` 6D error-space witness built from `errorPoint6D`: two distinct 2-point
ensembles modeling TQ-KV and SQU-KV error points in 6D error space have strictly positive squared
energy distance. -/
theorem errorSpaceEnergyDistSq_fin_two_pos :
    let xTq : Fin 2 → EuclideanSpace ℝ (Fin 6) :=
      ![errorPoint6D (1 / 4) (1 / 20) (1 / 4) (1 / 20) (1 / 2) (1 / 12),
        errorPoint6D (1 / 2) (1 / 25) (1 / 2) (1 / 25) (3 / 4) (1 / 12)]
    let ySq : Fin 2 → EuclideanSpace ℝ (Fin 6) :=
      ![errorPoint6D (1 / 4) (1 / 20) (1 / 4) (1 / 20) (87 / 100) (1 / 4),
        errorPoint6D (3 / 5) (1 / 100) (3 / 5) (1 / 100) (9 / 10) (1 / 20)]
    0 < errorSpaceEnergyDistSq xTq ySq := by
  intro xTq ySq
  refine lt_of_le_of_ne (errorSpaceEnergyDistSq_nonneg xTq ySq) ?_
  intro hzero
  have hmass := (errorSpaceEnergyDistSq_eq_zero_iff xTq ySq).mp hzero.symm (xTq 0)
  have hne0 : ySq 0 ≠ xTq 0 := by
    intro h
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 4) h
    norm_num [xTq, ySq] at h4
  have hne1 : ySq 1 ≠ xTq 0 := by
    intro h
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 4) h
    norm_num [xTq, ySq] at h4
  have hx_ge : (1 : ℝ) / 2 ≤
      ((Finset.univ.filter fun i : Fin 2 ↦ xTq i = xTq 0).card : ℝ) /
        (Fintype.card (Fin 2) : ℝ) := by
    have hmem : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ xTq i = xTq 0 := by simp
    have hcard : 1 ≤ (Finset.univ.filter fun i : Fin 2 ↦ xTq i = xTq 0).card :=
      Finset.card_pos.mpr ⟨0, hmem⟩
    rw [Fintype.card_fin]
    have hcard' : (1 : ℝ) ≤ ((Finset.univ.filter fun i : Fin 2 ↦ xTq i = xTq 0).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hy_eq :
      ((Finset.univ.filter fun j : Fin 2 ↦ ySq j = xTq 0).card : ℝ) /
        (Fintype.card (Fin 2) : ℝ) = 0 := by
    have hempty : (Finset.univ.filter fun j : Fin 2 ↦ ySq j = xTq 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      fin_cases j <;> simp_all
    simp [hempty]
  linarith

end ErrorSpaceEnergyDistance

/-! ### 3. Attention KL Divergence -/

section AttentionKL

/-- Discrete probability measure on key indices `Fin s` induced by row `i` of unmasked attention
weights `NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i`. -/
@[nolint defsWithUnderscore]
noncomputable def attentionRowMeasure {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (i : Fin nq) : Measure (Fin s) :=
  ∑ j : Fin s,
    ENNReal.ofReal (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j) •
      Measure.dirac j

/-- Definitional expansion of `attentionRowMeasure`. -/
lemma attentionRowMeasure_def {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (i : Fin nq) :
    attentionRowMeasure Q K i =
      ∑ j : Fin s,
        ENNReal.ofReal (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j) •
          Measure.dirac j := by rfl

/-- Singleton measure mass of `attentionRowMeasure Q K i` at `{j}`. -/
@[simp, grind =]
lemma attentionRowMeasure_singleton {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (i : Fin nq) (j : Fin s) :
    attentionRowMeasure Q K i {j} =
      ENNReal.ofReal (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j) := by
  rw [attentionRowMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply]
  rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [hrj]) (by simp)]
  simp

/-- Real-valued singleton mass of `attentionRowMeasure Q K i` at `{j}`. -/
@[simp, grind =]
lemma attentionRowMeasure_real_singleton {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (i : Fin nq) (j : Fin s) :
    (attentionRowMeasure Q K i).real {j} =
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j := by
  rw [measureReal_def, attentionRowMeasure_singleton, ENNReal.toReal_ofReal
    (NeuralNetwork.attentionWeights_nonneg _ Q K i j)]

/-- When `NeZero s`, every key index receives strictly positive probability mass under
`attentionRowMeasure Q K i`. -/
lemma attentionRowMeasure_singleton_ne_zero {nq s d : ℕ} [NeZero s] (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (i : Fin nq) (j : Fin s) :
    attentionRowMeasure Q K i {j} ≠ 0 := by
  rw [attentionRowMeasure_singleton]
  exact (ENNReal.ofReal_pos.mpr (NeuralNetwork.attentionWeights_pos Q K
    (NeuralNetwork.fullMask_nonempty (NeZero.pos s) i) (NeuralNetwork.mem_fullMask i j))).ne'

/-- `attentionRowMeasure Q K i` is always a finite measure. -/
instance isFiniteMeasure_attentionRowMeasure {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (i : Fin nq) :
    IsFiniteMeasure (attentionRowMeasure Q K i) := by
  refine ⟨?_⟩
  rw [attentionRowMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top

/-- When `NeZero s`, `attentionRowMeasure Q K i` is a probability measure on `Fin s`. -/
instance isProbabilityMeasure_attentionRowMeasure {nq s d : ℕ} [NeZero s]
    (Q : Fin nq → Fin d → ℝ) (K : Fin s → Fin d → ℝ) (i : Fin nq) :
    IsProbabilityMeasure (attentionRowMeasure Q K i) := by
  refine ⟨?_⟩
  rw [attentionRowMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ NeuralNetwork.attentionWeights_nonneg _ Q K i j),
    NeuralNetwork.sum_univ_attentionWeights_eq_one Q K
      (NeuralNetwork.fullMask_nonempty (NeZero.pos s) i),
    ENNReal.ofReal_one]

/-- Row-wise attention Kullback–Leibler divergence $\mathrm{KL}(w_i \parallel \hat{w}_i)$ between
exact attention weights `w_i = attentionWeights (fullMask nq s) Q K i` and compressed attention
weights `\hat{w}_i = attentionWeights (fullMask nq s) Q Khat i`. -/
@[nolint defsWithUnderscore] noncomputable def attentionRowKL {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) (i : Fin nq) : ℝ :=
  ∑ j : Fin s,
    NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j *
      Real.log
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j /
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q Khat i j)

/-- Definitional expansion of `attentionRowKL`. -/
lemma attentionRowKL_def {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) (i : Fin nq) :
    attentionRowKL Q K Khat i =
      ∑ j : Fin s,
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j *
          Real.log
            (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j /
              NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q Khat i j) := by rfl

/-- Exact identification of `InformationTheory.klDiv` on `attentionRowMeasure` with
`ENNReal.ofReal (attentionRowKL Q K Khat i)` (`0 < s`). -/
theorem klDiv_attentionRowMeasure_eq_ofReal {nq s d : ℕ} [NeZero s] (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) (i : Fin nq) :
    InformationTheory.klDiv (attentionRowMeasure Q K i) (attentionRowMeasure Q Khat i) =
      ENNReal.ofReal (attentionRowKL Q K Khat i) := by
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (attentionRowMeasure_singleton_ne_zero Q Khat i)]
  simp only [attentionRowMeasure_real_singleton, probReal_univ, add_sub_cancel_right]
  rfl

/-- `InformationTheory.klDiv` between `attentionRowMeasure Q K i` and
`attentionRowMeasure Q Khat i` is finite (`≠ ⊤`) because full-mask softmax weights are strictly
positive everywhere on `Fin s`. -/
theorem klDiv_attentionRowMeasure_ne_top {nq s d : ℕ} [NeZero s] (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) (i : Fin nq) :
    InformationTheory.klDiv (attentionRowMeasure Q K i) (attentionRowMeasure Q Khat i) ≠ ⊤ := by
  rw [klDiv_attentionRowMeasure_eq_ofReal]
  exact ENNReal.ofReal_ne_top

/-- Nonnegativity (Gibbs' inequality) of `attentionRowKL`. -/
theorem attentionRowKL_nonneg {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) (i : Fin nq) :
    0 ≤ attentionRowKL Q K Khat i := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [attentionRowKL_def]
  let _ : NeZero s := ⟨hs.ne'⟩
  have hac : attentionRowMeasure Q K i ≪ attentionRowMeasure Q Khat i :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
      (attentionRowMeasure_singleton_ne_zero Q Khat i)
  have hnonneg :=
    InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac Integrable.of_finite
  have heq :
      ∫ x, llr (attentionRowMeasure Q K i) (attentionRowMeasure Q Khat i) x
          ∂(attentionRowMeasure Q K i) +
        (attentionRowMeasure Q Khat i).real Set.univ -
        (attentionRowMeasure Q K i).real Set.univ = attentionRowKL Q K Khat i := by
    rw [integral_fintype (f := llr (attentionRowMeasure Q K i) (attentionRowMeasure Q Khat i))
      (μ := attentionRowMeasure Q K i) Integrable.of_finite]
    have hsum :
        (∑ j : Fin s,
          (attentionRowMeasure Q K i).real {j} •
            llr (attentionRowMeasure Q K i) (attentionRowMeasure Q Khat i) j) =
          attentionRowKL Q K Khat i := by
      rw [attentionRowKL_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [smul_eq_mul, llr, attentionRowMeasure_real_singleton]
      rw [Measure.rnDeriv_eq_measure_singleton_div
        (attentionRowMeasure_singleton_ne_zero Q Khat i j)
        (measure_ne_top _ _), ENNReal.toReal_div]
      simp only [← measureReal_def, attentionRowMeasure_real_singleton]
    rw [hsum, probReal_univ, probReal_univ, add_sub_cancel_right]
  linarith

/-- Self-divergence vanishing: `attentionRowKL Q K K i = 0`. -/
@[simp, grind =]
lemma attentionRowKL_self {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) (i : Fin nq) : attentionRowKL Q K K i = 0 := by
  rw [attentionRowKL_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hw : NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j ≠ 0 :=
    (NeuralNetwork.attentionWeights_pos Q K (NeuralNetwork.fullMask_nonempty hs i)
      (NeuralNetwork.mem_fullMask i j)).ne'
  rw [div_self hw, Real.log_one, mul_zero]

/-- Strict Gibbs characterization: `attentionRowKL Q K Khat i = 0` iff the exact and perturbed
attention weight rows agree at every key `j : Fin s` (`0 < s`). -/
theorem attentionRowKL_eq_zero_iff {nq s d : ℕ} [NeZero s] (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) (i : Fin nq) :
    attentionRowKL Q K Khat i = 0 ↔
      ∀ j : Fin s,
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j =
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q Khat i j := by
  constructor
  · intro hzero j
    have hkldiv :
        InformationTheory.klDiv (attentionRowMeasure Q K i) (attentionRowMeasure Q Khat i) = 0 := by
      rw [klDiv_attentionRowMeasure_eq_ofReal, hzero, ENNReal.ofReal_zero]
    have hmeas : attentionRowMeasure Q K i = attentionRowMeasure Q Khat i :=
      InformationTheory.klDiv_eq_zero_iff.mp hkldiv
    have hsing := congrArg (fun μ : Measure (Fin s) ↦ μ.real {j}) hmeas
    simpa only [attentionRowMeasure_real_singleton] using hsing
  · intro heq
    rw [attentionRowKL_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hw : NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q Khat i j ≠ 0 :=
      (NeuralNetwork.attentionWeights_pos Q Khat (NeuralNetwork.fullMask_nonempty (NeZero.pos s) i)
        (NeuralNetwork.mem_fullMask i j)).ne'
    rw [heq j, div_self hw, Real.log_one, mul_zero]

/-- Query-averaged attention KL divergence `nq⁻¹ * ∑ i, attentionRowKL Q K Khat i` across a batch
of `nq` queries (`0` when `nq = 0`). -/
@[nolint defsWithUnderscore] noncomputable def meanAttentionKL {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) : ℝ :=
  (∑ i : Fin nq, attentionRowKL Q K Khat i) / (nq : ℝ)

/-- Definitional expansion of `meanAttentionKL`. -/
lemma meanAttentionKL_def {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) :
    meanAttentionKL Q K Khat = (∑ i : Fin nq, attentionRowKL Q K Khat i) / (nq : ℝ) := by rfl

/-- Nonnegativity of `meanAttentionKL`. -/
theorem meanAttentionKL_nonneg {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K Khat : Fin s → Fin d → ℝ) : 0 ≤ meanAttentionKL Q K Khat :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ attentionRowKL_nonneg Q K Khat i) (Nat.cast_nonneg _)

/-- Self-divergence vanishing for `meanAttentionKL`. -/
@[simp, grind =]
lemma meanAttentionKL_self {nq s d : ℕ} (Q : Fin nq → Fin d → ℝ)
    (K : Fin s → Fin d → ℝ) : meanAttentionKL Q K K = 0 := by
  simp [meanAttentionKL_def]

/-- Exact vanishing characterization of `meanAttentionKL` for nonempty query batches `[NeZero nq]`:
`meanAttentionKL Q K Khat = 0` iff exact and compressed attention weights agree on every query-key
pair `(i, j)`. -/
theorem meanAttentionKL_eq_zero_iff {nq s d : ℕ} [NeZero nq] [NeZero s]
    (Q : Fin nq → Fin d → ℝ) (K Khat : Fin s → Fin d → ℝ) :
    meanAttentionKL Q K Khat = 0 ↔
      ∀ (i : Fin nq) (j : Fin s),
        NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i j =
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q Khat i j := by
  have hnq : (nq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nq)
  rw [meanAttentionKL_def, div_eq_zero_iff, or_iff_left hnq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ attentionRowKL_nonneg Q K Khat i)]
  refine forall_congr' fun i ↦ ?_
  simpa only [Finset.mem_univ, forall_true_left] using attentionRowKL_eq_zero_iff Q K Khat i

end AttentionKL

/-! ### 4. Top-k Attention Recall -/

section TopKRecall

/-- Deterministic descending tie-breaking preorder on key indices `Fin s`: `i` precedes `j` if
`w j < w i`, or `w i = w j` and `i ≤ j`. -/
@[nolint defsWithUnderscore] def topKOrder {s : ℕ} (w : Fin s → ℝ) (i j : Fin s) : Prop :=
  w j < w i ∨ (w i = w j ∧ i ≤ j)

/-- `topKOrder w` is transitive. -/
lemma topKOrder_isTrans {s : ℕ} (w : Fin s → ℝ) : IsTrans (Fin s) (topKOrder w) := by
  refine ⟨fun a b c hab hbc ↦ ?_⟩
  rcases hab with hba | ⟨hab_eq, hab_le⟩
  · rcases hbc with hcb | ⟨hbc_eq, _⟩
    · exact Or.inl (hcb.trans hba)
    · exact Or.inl (hbc_eq ▸ hba)
  · rcases hbc with hcb | ⟨hbc_eq, hbc_le⟩
    · exact Or.inl (hab_eq ▸ hcb)
    · exact Or.inr ⟨hab_eq.trans hbc_eq, hab_le.trans hbc_le⟩

/-- `topKOrder w` is antisymmetric. -/
lemma topKOrder_antisymm {s : ℕ} (w : Fin s → ℝ) : Std.Antisymm (topKOrder w) := by
  refine ⟨fun a b hab hba ↦ ?_⟩
  rcases hab with hgt | ⟨heq, hle⟩
  · rcases hba with hlt | ⟨heq', _⟩
    · exact absurd (hgt.trans hlt) (lt_irrefl _)
    · exact absurd hgt (by rw [heq']; exact lt_irrefl _)
  · rcases hba with hlt | ⟨_, hge⟩
    · exact absurd hlt (by rw [heq]; exact lt_irrefl _)
    · exact le_antisymm hle hge

/-- `topKOrder w` is a total relation on `Fin s`. -/
lemma topKOrder_total {s : ℕ} (w : Fin s → ℝ) : Std.Total (topKOrder w) := by
  refine ⟨fun a b ↦ ?_⟩
  rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total a b with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inl (Or.inl hgt)

/-- All key indices `Fin s` sorted in descending order of `w` with deterministic tie-breaking via
`topKOrder w`. -/
@[nolint defsWithUnderscore] noncomputable def topKList {s : ℕ} (w : Fin s → ℝ) : List (Fin s) :=
  @Finset.sort (Fin s) Finset.univ (topKOrder w) (Classical.decRel _)
    (topKOrder_isTrans w) (topKOrder_antisymm w) (topKOrder_total w)

/-- Length of `topKList w` equals `s`. -/
@[simp]
lemma topKList_length {s : ℕ} (w : Fin s → ℝ) : (topKList w).length = s := by
  rw [topKList, Finset.length_sort, Finset.card_univ, Fintype.card_fin]

/-- `topKList w` has no duplicate indices. -/
lemma topKList_nodup {s : ℕ} (w : Fin s → ℝ) : (topKList w).Nodup :=
  @Finset.sort_nodup (Fin s) Finset.univ (topKOrder w) (Classical.decRel _)
    (topKOrder_isTrans w) (topKOrder_antisymm w) (topKOrder_total w)

/-- Every key index `j : Fin s` belongs to `topKList w`. -/
@[simp]
lemma mem_topKList {s : ℕ} (w : Fin s → ℝ) (j : Fin s) : j ∈ topKList w := by
  rw [topKList, Finset.mem_sort]
  exact Finset.mem_univ j

/-- `topKList w` is pairwise ordered by `topKOrder w`. -/
lemma topKList_pairwise {s : ℕ} (w : Fin s → ℝ) : (topKList w).Pairwise (topKOrder w) :=
  @Finset.pairwise_sort (Fin s) Finset.univ (topKOrder w) (Classical.decRel _)
    (topKOrder_isTrans w) (topKOrder_antisymm w) (topKOrder_total w)

/-- Characterization identifying `topKList w` with any duplicate-free list of all `Fin s` indices
that is pairwise ordered by `topKOrder w`. -/
theorem topKList_eq_of_pairwise {s : ℕ} (w : Fin s → ℝ) {l : List (Fin s)} (hnodup : l.Nodup)
    (huniv : l.toFinset = Finset.univ) (hpw : l.Pairwise (topKOrder w)) :
    topKList w = l := by
  open scoped List in
  have hperm : topKList w ~ l := by
    have h1 : topKList w ~ (Finset.univ : Finset (Fin s)).toList :=
      @Finset.sort_perm_toList (Fin s) Finset.univ (topKOrder w) (Classical.decRel _)
        (topKOrder_isTrans w) (topKOrder_antisymm w) (topKOrder_total w)
    have h2 : l ~ l.toFinset.toList := (List.toFinset_toList hnodup).symm
    rw [huniv] at h2
    exact h1.trans h2.symm
  let _ := topKOrder_antisymm w
  exact hperm.eq_of_pairwise' (topKList_pairwise w) hpw

/-- Top-`k` key index set of `w : Fin s → ℝ`, defined as the first `k` indices in the descending
`topKList w` ordering. -/
@[nolint defsWithUnderscore]
noncomputable def topKSet {s : ℕ} (k : ℕ) (w : Fin s → ℝ) : Finset (Fin s) :=
  ((topKList w).take k).toFinset

/-- Definitional expansion of `topKSet`. -/
lemma topKSet_def {s : ℕ} (k : ℕ) (w : Fin s → ℝ) :
    topKSet k w = ((topKList w).take k).toFinset := by rfl

/-- Exact cardinality identity `(topKSet k w).card = min k s`. -/
@[simp, grind =]
theorem topKSet_card {s : ℕ} (k : ℕ) (w : Fin s → ℝ) :
    (topKSet k w).card = min k s := by
  rw [topKSet_def,
    List.toFinset_card_of_nodup ((topKList_nodup w).sublist (List.take_sublist k _)),
    List.length_take, topKList_length]

/-- `topKSet 0 w = ∅`. -/
@[simp, grind =]
lemma topKSet_zero {s : ℕ} (w : Fin s → ℝ) : topKSet 0 w = ∅ := by
  simp [topKSet_def]

/-- When `s ≤ k`, `topKSet k w` contains all `s` key indices. -/
theorem topKSet_eq_univ_of_le {s : ℕ} {k : ℕ} (hk : s ≤ k) (w : Fin s → ℝ) :
    topKSet k w = Finset.univ := by
  rw [topKSet_def, List.take_of_length_le (by rw [topKList_length]; exact hk)]
  exact @Finset.sort_toFinset (Fin s) Finset.univ (topKOrder w) (Classical.decRel _)
    (topKOrder_isTrans w) (topKOrder_antisymm w) (topKOrder_total w) _

/-- Monotonicity of `topKSet` in `k`. -/
theorem topKSet_mono {s : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (w : Fin s → ℝ) :
    topKSet k₁ w ⊆ topKSet k₂ w := by
  intro j hj
  rw [topKSet_def, List.mem_toFinset] at hj ⊢
  exact (List.take_prefix_take_left hk).subset hj

/-- Every selected index `i ∈ topKSet k w` has weight at least that of any unselected index
`j ∉ topKSet k w`. -/
theorem topKSet_mem_ge {s : ℕ} (k : ℕ) (w : Fin s → ℝ) {i j : Fin s}
    (hi : i ∈ topKSet k w) (hj : j ∉ topKSet k w) : w j ≤ w i := by
  rw [topKSet_def, List.mem_toFinset] at hi hj
  obtain ⟨a, ha_lt, ha_eq⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨b, hb_lt, hb_eq⟩ := List.mem_iff_getElem.mp (mem_topKList w j)
  have ha_len : a < (topKList w).length :=
    lt_of_lt_of_le ha_lt (by rw [List.length_take]; exact min_le_right _ _)
  have ha_take : a < k := by
    have ha_min : a < min k (topKList w).length := by simpa only [List.length_take] using ha_lt
    exact (lt_min_iff.mp ha_min).1
  have hka : k ≤ b := by
    by_contra hlt
    push Not at hlt
    apply hj
    have hb_take : b < ((topKList w).take k).length := by
      rw [List.length_take]
      exact lt_min hlt hb_lt
    have htake_eq : ((topKList w).take k)[b]'hb_take = (topKList w)[b]'hb_lt :=
      List.getElem_take
    rw [← hb_eq, ← htake_eq]
    exact List.getElem_mem hb_take
  have hab : a < b := lt_of_lt_of_le ha_take hka
  have hrel : topKOrder w ((topKList w)[a]'ha_len) ((topKList w)[b]'hb_lt) :=
    List.Pairwise.rel_get_of_lt (topKList_pairwise w) hab
  have ha_take_eq : ((topKList w).take k)[a]'ha_lt = (topKList w)[a]'ha_len :=
    List.getElem_take
  have hia : (topKList w)[a]'ha_len = i := ha_take_eq.symm.trans ha_eq
  rw [hia, hb_eq] at hrel
  rcases hrel with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- Order-equivalence congruence for `topKList`: preserving all weak comparisons `w i ≤ w j`
produces the exact same sorted index list. -/
theorem topKList_eq_of_orderEquiv {s : ℕ} {w wHat : Fin s → ℝ}
    (hord : ∀ i j : Fin s, w i ≤ w j ↔ wHat i ≤ wHat j) :
    topKList w = topKList wHat := by
  have hrel : ∀ i j : Fin s, topKOrder w i j ↔ topKOrder wHat i j := by
    intro i j
    have hlt : w j < w i ↔ wHat j < wHat i := by
      rw [← not_le, ← not_le, hord i j]
    have heq : w i = w j ↔ wHat i = wHat j := by
      rw [le_antisymm_iff, le_antisymm_iff, hord i j, hord j i]
    simp only [topKOrder, hlt, heq]
  have hpw : (topKList wHat).Pairwise (topKOrder w) :=
    (topKList_pairwise wHat).imp (fun h ↦ (hrel _ _).mpr h)
  refine topKList_eq_of_pairwise w (topKList_nodup wHat) ?_ hpw
  rw [topKList]
  exact @Finset.sort_toFinset (Fin s) Finset.univ (topKOrder wHat) (Classical.decRel _)
    (topKOrder_isTrans wHat) (topKOrder_antisymm wHat) (topKOrder_total wHat) _

/-- Order-equivalence congruence for `topKSet`. -/
theorem topKSet_eq_of_orderEquiv {s : ℕ} (k : ℕ) {w wHat : Fin s → ℝ}
    (hord : ∀ i j : Fin s, w i ≤ w j ↔ wHat i ≤ wHat j) :
    topKSet k w = topKSet k wHat := by
  rw [topKSet_def, topKSet_def, topKList_eq_of_orderEquiv hord]

/-- Strictly monotone re-calibration of scores preserves `topKSet` identically. -/
theorem topKSet_comp_strictMono {s : ℕ} (k : ℕ) (w : Fin s → ℝ) {f : ℝ → ℝ} (hf : StrictMono f) :
    topKSet k (f ∘ w) = topKSet k w :=
  topKSet_eq_of_orderEquiv k fun _ _ ↦ hf.le_iff_le

/-- Top-`k` attention recall `|(topKSet k w) ∩ (topKSet k wHat)| / min k s` measuring overlap
between the top-`k` attended key sets under exact weights `w` and approximated weights `wHat`
(evaluating to `0` by totalized division when `k = 0` or `s = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def topKRecall {s : ℕ} (k : ℕ) (w wHat : Fin s → ℝ) : ℝ :=
  ((topKSet k w ∩ topKSet k wHat).card : ℝ) / ((min k s : ℕ) : ℝ)

/-- Definitional expansion of `topKRecall`. -/
lemma topKRecall_def {s : ℕ} (k : ℕ) (w wHat : Fin s → ℝ) :
    topKRecall k w wHat = ((topKSet k w ∩ topKSet k wHat).card : ℝ) / ((min k s : ℕ) : ℝ) := by
  rfl

/-- `topKRecall` vanishes at `k = 0`. -/
@[simp, grind =]
lemma topKRecall_zero_left {s : ℕ} (w wHat : Fin s → ℝ) : topKRecall 0 w wHat = 0 := by
  simp [topKRecall_def]

/-- `topKRecall` vanishes on empty key sequences (`s = 0`). -/
@[simp, grind =]
lemma topKRecall_zero_right (k : ℕ) (w wHat : Fin 0 → ℝ) : topKRecall k w wHat = 0 := by
  simp [topKRecall_def]

/-- `topKRecall` is always nonnegative. -/
theorem topKRecall_nonneg {s : ℕ} (k : ℕ) (w wHat : Fin s → ℝ) : 0 ≤ topKRecall k w wHat :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `topKRecall` is always at most `1`. -/
theorem topKRecall_le_one {s : ℕ} (k : ℕ) (w wHat : Fin s → ℝ) : topKRecall k w wHat ≤ 1 := by
  by_cases hm : min k s = 0
  · simp [topKRecall_def, hm]
  · have hm_pos : (0 : ℝ) < ((min k s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [topKRecall_def, div_le_one hm_pos]
    have hcard : (topKSet k w ∩ topKSet k wHat).card ≤ min k s := by
      calc (topKSet k w ∩ topKSet k wHat).card ≤ (topKSet k w).card :=
          Finset.card_le_card Finset.inter_subset_left
        _ = min k s := topKSet_card k w
    exact_mod_cast hcard

/-- Symmetry of `topKRecall`. -/
theorem topKRecall_comm {s : ℕ} (k : ℕ) (w wHat : Fin s → ℝ) :
    topKRecall k w wHat = topKRecall k wHat w := by
  rw [topKRecall_def, topKRecall_def, Finset.inter_comm]

/-- For `0 < k` and `0 < s`, `topKRecall k w w = 1`. -/
theorem topKRecall_self {s : ℕ} {k : ℕ} (hk : 0 < k) (hs : 0 < s) (w : Fin s → ℝ) :
    topKRecall k w w = 1 := by
  have hm_pos : ((min k s : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_min hk hs)).ne'
  rw [topKRecall_def, Finset.inter_self, topKSet_card, div_self hm_pos]

/-- If `wHat` preserves all weak rankings of `w` (`w i ≤ w j ↔ wHat i ≤ wHat j`), then for any
`0 < k` and `0 < s`, `topKRecall k w wHat = 1`. -/
theorem topKRecall_eq_one_of_orderEquiv {s : ℕ} {k : ℕ} (hk : 0 < k) (hs : 0 < s)
    {w wHat : Fin s → ℝ} (hord : ∀ i j : Fin s, w i ≤ w j ↔ wHat i ≤ wHat j) :
    topKRecall k w wHat = 1 := by
  rw [topKRecall_def, ← topKSet_eq_of_orderEquiv k hord]
  exact topKRecall_self hk hs w

/-- If `wHat = f ∘ w` for a strictly monotone function `f : ℝ → ℝ` (`0 < k`, `0 < s`), then
`topKRecall k w wHat = 1`. -/
theorem topKRecall_eq_one_of_strictMono {s : ℕ} {k : ℕ} (hk : 0 < k) (hs : 0 < s)
    (w : Fin s → ℝ) {f : ℝ → ℝ} (hf : StrictMono f) :
    topKRecall k w (f ∘ w) = 1 :=
  topKRecall_eq_one_of_orderEquiv hk hs fun _ _ ↦ hf.le_iff_le.symm

/-- If `w` has no ties (`Function.Injective w`) and `wHat` preserves strict order
(`w i < w j → wHat i < wHat j`), then `topKRecall k w wHat = 1` for `0 < k` and `0 < s`. -/
theorem topKRecall_eq_one_of_strictMono_of_injective {s : ℕ} {k : ℕ} (hk : 0 < k) (hs : 0 < s)
    {w wHat : Fin s → ℝ} (hinj : Function.Injective w)
    (hmono : ∀ i j : Fin s, w i < w j → wHat i < wHat j) :
    topKRecall k w wHat = 1 := by
  refine topKRecall_eq_one_of_orderEquiv hk hs fun i j ↦ ?_
  constructor
  · intro hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · rw [hinj heq]
    · exact (hmono i j hlt).le
  · intro hij
    by_contra hji
    push Not at hji
    have hlt := hmono j i hji
    linarith

/-- For `0 < s`, the top-`k` attention weight indices under softmax coincide identically with the
top-`k` raw attention score indices `fun j ↦ NeuralNetwork.attentionScore d (Q i) (K j)`. -/
theorem topKSet_attentionWeights_eq_attentionScore {nq s d : ℕ} (hs : 0 < s) (k : ℕ)
    (Q : Fin nq → Fin d → ℝ) (K : Fin s → Fin d → ℝ) (i : Fin nq) :
    topKSet k (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i) =
      topKSet k (fun j ↦ NeuralNetwork.attentionScore d (Q i) (K j)) := by
  let Z : ℝ := ∑ r : Fin s, Real.exp (NeuralNetwork.attentionScore d (Q i) (K r))
  have hZ : 0 < Z := Finset.sum_exp_pos (NeuralNetwork.fullMask_nonempty hs i) _
  let f : ℝ → ℝ := fun x ↦ Real.exp x / Z
  have hf : StrictMono f := fun a b hab ↦ div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hab) hZ
  have heq :
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i =
        f ∘ (fun j ↦ NeuralNetwork.attentionScore d (Q i) (K j)) := by
    ext j
    rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i j),
      NeuralNetwork.fullMask_def, Finset.softmax_apply]
    rfl
  rw [heq]
  exact topKSet_comp_strictMono k _ hf

end TopKRecall

/-! ### 5. Cross-Module Invariance and End-to-End Intended-Domain Pipeline Witness -/

section PipelineAndWitnesses

/-- Orthonormal TurboQuant rotation `tqRotate j s1` preserves scaled dot-product attention scores
exactly for every `±1` sign vector `s1`. -/
theorem tqRotate_preserves_attentionScore {j : ℕ} {s1 : Fin (2 ^ j) → ℝ} (hs : IsSignVec s1)
    (q k : Fin (2 ^ j) → ℝ) :
    NeuralNetwork.attentionScore (2 ^ j) (tqRotate j s1 q) (tqRotate j s1 k) =
      NeuralNetwork.attentionScore (2 ^ j) q k := by
  rw [NeuralNetwork.attentionScore_eq_inner_div_sqrt,
    NeuralNetwork.attentionScore_eq_inner_div_sqrt, hs.inner_toLp_tqRotate]

/-- Orthonormal TurboQuant rotation `tqRotate j s1` preserves all attention weights identically. -/
theorem tqRotate_preserves_attentionWeights {nq s j : ℕ} {s1 : Fin (2 ^ j) → ℝ}
    (hs : IsSignVec s1) (Q : Fin nq → Fin (2 ^ j) → ℝ) (K : Fin s → Fin (2 ^ j) → ℝ) :
    NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s)
        (fun i ↦ tqRotate j s1 (Q i)) (fun r ↦ tqRotate j s1 (K r)) =
      NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K := by
  ext i r
  rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i r),
    NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask i r),
    NeuralNetwork.fullMask_def, Finset.softmax_apply, Finset.softmax_apply]
  simp only [tqRotate_preserves_attentionScore hs]

/-- TurboQuant rotation of both queries and keys leaves the attention output matrix
`kvAttentionMatrix` invariant. -/
theorem tqRotate_preserves_attention {nq s j : ℕ} {s1 : Fin (2 ^ j) → ℝ} (hs : IsSignVec s1)
    (Q : Fin nq → Fin (2 ^ j) → ℝ) (K V : Fin s → Fin (2 ^ j) → ℝ) :
    kvAttentionMatrix (fun i ↦ tqRotate j s1 (Q i)) (fun r ↦ tqRotate j s1 (K r)) V =
      kvAttentionMatrix Q K V := by
  ext i a
  simp only [kvAttentionMatrix_apply, kvAttention_apply, tqRotate_preserves_attentionWeights hs]

/-- Full TurboQuant lossless pipeline identity: rotating `Q` and `K` while rotating and unrotating
`V` recovers the exact reference attention output matrix `kvAttentionMatrix Q K V`. -/
theorem tqRotate_unrotate_preserves_attention {nq s j : ℕ} {s1 : Fin (2 ^ j) → ℝ}
    (hs : IsSignVec s1) (Q : Fin nq → Fin (2 ^ j) → ℝ) (K V : Fin s → Fin (2 ^ j) → ℝ) :
    kvAttentionMatrix (fun i ↦ tqRotate j s1 (Q i)) (fun r ↦ tqRotate j s1 (K r))
        (fun r ↦ tqUnrotate j s1 (tqRotate j s1 (V r))) =
      kvAttentionMatrix Q K V := by
  have hV : (fun r ↦ tqUnrotate j s1 (tqRotate j s1 (V r))) = V := by
    ext r a
    rw [hs.tqUnrotate_tqRotate]
  rw [hV]
  exact tqRotate_preserves_attention hs Q K V

/-- TurboQuant rotation preserves row-wise attention KL divergence `attentionRowKL`. -/
theorem attentionRowKL_tqRotate {nq s j : ℕ} {s1 : Fin (2 ^ j) → ℝ}
    (hs : IsSignVec s1) (Q : Fin nq → Fin (2 ^ j) → ℝ)
    (K Khat : Fin s → Fin (2 ^ j) → ℝ) (i : Fin nq) :
    attentionRowKL (fun r ↦ tqRotate j s1 (Q r)) (fun r ↦ tqRotate j s1 (K r))
        (fun r ↦ tqRotate j s1 (Khat r)) i =
      attentionRowKL Q K Khat i := by
  simp only [attentionRowKL_def, tqRotate_preserves_attentionWeights hs]

/-- TurboQuant rotation preserves mean attention KL divergence `meanAttentionKL`. -/
theorem meanAttentionKL_tqRotate {nq s j : ℕ} {s1 : Fin (2 ^ j) → ℝ}
    (hs : IsSignVec s1) (Q : Fin nq → Fin (2 ^ j) → ℝ)
    (K Khat : Fin s → Fin (2 ^ j) → ℝ) :
    meanAttentionKL (fun r ↦ tqRotate j s1 (Q r)) (fun r ↦ tqRotate j s1 (K r))
        (fun r ↦ tqRotate j s1 (Khat r)) =
      meanAttentionKL Q K Khat := by
  simp only [meanAttentionKL_def, attentionRowKL_tqRotate hs]

/-- TurboQuant rotation preserves top-`k` attention recall identically (`1` when `0 < k`, `0 < s`).
-/
theorem topKRecall_attentionWeights_tqRotate {nq s j : ℕ} {s1 : Fin (2 ^ j) → ℝ}
    (hs : IsSignVec s1) {k : ℕ} (hk : 0 < k) (hs0 : 0 < s) (Q : Fin nq → Fin (2 ^ j) → ℝ)
    (K : Fin s → Fin (2 ^ j) → ℝ) (i : Fin nq) :
    topKRecall k
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s)
          (fun r ↦ tqRotate j s1 (Q r)) (fun r ↦ tqRotate j s1 (K r)) i)
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask nq s) Q K i) = 1 := by
  rw [tqRotate_preserves_attentionWeights hs]
  exact topKRecall_self hk hs0 _

private lemma pairwise_topKOrder_chain {s : ℕ} (w : Fin s → ℝ) {a b c d : Fin s}
    (hab : w b < w a ∨ (w a = w b ∧ a ≤ b))
    (hbc : w c < w b ∨ (w b = w c ∧ b ≤ c))
    (hcd : w d < w c ∨ (w c = w d ∧ c ≤ d)) :
    [a, b, c, d].Pairwise (topKOrder w) := by
  have h1 : topKOrder w a b := hab
  have h2 : topKOrder w b c := hbc
  have h3 : topKOrder w c d := hcd
  have htr := (topKOrder_isTrans w).1
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h1
    · exact htr _ _ _ h1 h2
    · exact htr _ _ _ h1 (htr _ _ _ h2 h3)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h2
    · exact htr _ _ _ h2 h3
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact h3
  · intro _ hx
    simp only [List.not_mem_nil] at hx

/-- End-to-end non-degenerate KV-cache benchmark pipeline witness on `d = 2^2 = 4`, `nq = 2`,
`s = 4`, `nCal = 4`: simultaneously connects TurboQuant rotation invariance, spectral calibration
(`empCov`, `participationRatioMat`, `effectiveDim`), greedy water-filling activation on the
non-uniform `lowrank_steep` spectrum, attention output `d2Metric`, finite positive attention KL
divergence (`attentionRowKL`, `meanAttentionKL`, `InformationTheory.klDiv`), top-`k` attention
recall (`topKRecall`), two-sample KS separation (`twoSampleKS`), 6D error-space energy distance
(`errorSpaceEnergyDistSq`), and Gaussian score-noise Jensen amplification. -/
theorem kvCache_end_to_end_pipeline_witness :
    (let s1 : Fin (2 ^ 2) → ℝ := ![1, -1, 1, -1]
    let Q : Fin 2 → Fin (2 ^ 2) → ℝ := ![![2, 0, 0, 0], ![0, 2, 0, 0]]
    let K : Fin 4 → Fin (2 ^ 2) → ℝ :=
      ![![3, 0, 0, 0], ![2, 1, 0, 0], ![1, 2, 0, 0], ![0, 3, 0, 0]]
    let Khat : Fin 4 → Fin (2 ^ 2) → ℝ :=
      ![![2, 0, 0, 0], ![3, 1, 0, 0], ![1, 1, 0, 0], ![0, 2, 0, 0]]
    let V : Fin 4 → Fin (2 ^ 2) → ℝ := fun j a ↦ if j = a then 1 else 0
    let Vhat : Fin 4 → Fin (2 ^ 2) → ℝ := (1 / 2 : ℝ) • V
    let Kcal : Matrix (Fin 4) (Fin 4) ℝ := lowrankSteepCal
    let T := kvAttentionMatrix Q K V
    let That := kvAttentionMatrix Q Khat Vhat
    let pExact : Fin 2 → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ errorPoint6D (snrErr 1 1) (dirErr (Matrix.of K) (Matrix.of K))
        (snrErr 1 1) (dirErr (Matrix.of V) (Matrix.of V)) (snrErr 1 1) (dirErr T T)
    let pPert : Fin 2 → EuclideanSpace ℝ (Fin 6) :=
      ![errorPoint6D (snrErr (1 / 2) 1) (dirErr (Matrix.of K) (Matrix.of Khat))
          (snrErr (1 / 2) 1) (dirErr (Matrix.of V) (Matrix.of Vhat))
          (snrErr (1 / 2) 1) (dirErr T That),
        errorPoint6D (snrErr (1 / 3) 1) (dirErr (Matrix.of K) (Matrix.of Khat))
          (snrErr (1 / 3) 1) (dirErr (Matrix.of V) (Matrix.of Vhat))
          (snrErr (1 / 3) 1) (dirErr T That)]
    let xKS : Fin 4 → ℝ := fun j ↦ NeuralNetwork.attentionScore 4 (Q 0) (K j)
    let yKS : Fin 4 → ℝ := fun j ↦ NeuralNetwork.attentionScore 4 (Q 1) (Khat j)
    IsSignVec s1 ∧
      kvAttentionMatrix (fun i ↦ tqRotate 2 s1 (Q i)) (fun r ↦ tqRotate 2 s1 (K r))
          (fun r ↦ tqUnrotate 2 s1 (tqRotate 2 s1 (V r))) = T ∧
      1 ≤ participationRatioMat (empCov Kcal) ∧
      participationRatioMat (empCov Kcal) ≤ 4 ∧
      participationRatioMat (empCov Kcal) = 45 / 17 ∧
      effectiveDim (empCov Kcal) = 3 ∧
      greedyWaterFillFirstIdx lowrankSteepSpectrum 2 4 = ![4, 3, 3, 2] ∧
      bitAllocDistortion lowrankSteepSpectrum (greedyWaterFillFirstIdx lowrankSteepSpectrum 2 4) <
        bitAllocDistortion lowrankSteepSpectrum (fun _ ↦ 3) ∧
      T ≠ 0 ∧ That ≠ 0 ∧ 0 < d2Metric T That ∧ d2Metric T That < √2 ∧
      (∀ i : Fin 2, 0 < attentionRowKL Q K Khat i) ∧
      0 < meanAttentionKL Q K Khat ∧
      meanAttentionKL Q K K = 0 ∧
      InformationTheory.klDiv (attentionRowMeasure Q K 0) (attentionRowMeasure Q Khat 0) =
        ENNReal.ofReal (attentionRowKL Q K Khat 0) ∧
      topKRecall 2
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 0)
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 0) = 1 ∧
      topKRecall 2
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 1)
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 1) = 1 / 2 ∧
      twoSampleKS xKS yKS = 1 / 4 ∧ 0 < twoSampleKS xKS yKS ∧ twoSampleKS xKS yKS ≤ 1 ∧
      0 < errorSpaceEnergyDistSq pExact pPert ∧
      Real.exp 1 <
        ∫ x : ℝ, Real.exp (1 + x)
          ∂ProbabilityTheory.gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) := by
  intro s1 Q K Khat V Vhat Kcal T That pExact pPert xKS yKS
  have hs1 : IsSignVec s1 := (isSignVec_iff s1).mpr fun i ↦ by fin_cases i <;> simp [s1]
  have htq :
      kvAttentionMatrix (fun i ↦ tqRotate 2 s1 (Q i)) (fun r ↦ tqRotate 2 s1 (K r))
          (fun r ↦ tqUnrotate 2 s1 (tqRotate 2 s1 (V r))) = T :=
    tqRotate_unrotate_preserves_attention hs1 Q K V
  have hcal : empCov Kcal = Matrix.diagonal lowrankSteepSpectrum ∧
      (empCov Kcal).rank = 4 ∧
      participationRatioMat (empCov Kcal) = 45 / 17 ∧
      effectiveDim (empCov Kcal) = 3 := empCov_lowrankSteepCal
  have hpr_ge : 1 ≤ participationRatioMat (empCov Kcal) := by rw [hcal.2.2.1]; norm_num
  have hpr_le : participationRatioMat (empCov Kcal) ≤ 4 := by rw [hcal.2.2.1]; norm_num
  have hwf := lowrank_steep_waterfill_activates
  have hT_entry : ∀ (qi : Fin 2) (a : Fin 4),
      T qi a = NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K qi a := by
    intro qi a
    dsimp only [T]
    rw [kvAttentionMatrix_apply, kvAttention_apply]
    simp only [V, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun j _ hja ↦ by simp [hja]) (by simp)]
    simp
  have hThat_entry : ∀ (qi : Fin 2) (a : Fin 4),
      That qi a =
        (1 / 2 : ℝ) * NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat qi a := by
    intro qi a
    dsimp only [That]
    rw [kvAttentionMatrix_apply, kvAttention_apply]
    simp only [Vhat, Pi.smul_apply, smul_eq_mul, V, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun j _ hja ↦ by simp [hja]) (by simp)]
    simp [mul_comm]
  have hT_pos : ∀ (qi : Fin 2) (a : Fin 4), 0 < T qi a := fun qi a ↦ by
    rw [hT_entry qi a]
    exact NeuralNetwork.attentionWeights_pos Q K
      (NeuralNetwork.fullMask_nonempty (by norm_num) qi) (NeuralNetwork.mem_fullMask qi a)
  have hThat_pos : ∀ (qi : Fin 2) (a : Fin 4), 0 < That qi a := fun qi a ↦ by
    rw [hThat_entry qi a]
    exact mul_pos (by norm_num) (NeuralNetwork.attentionWeights_pos Q Khat
      (NeuralNetwork.fullMask_nonempty (by norm_num) qi) (NeuralNetwork.mem_fullMask qi a))
  have hT_ne : T ≠ 0 := by
    intro h
    have h00 : T 0 0 = 0 := by rw [h]; rfl
    linarith [hT_pos 0 0]
  have hThat_ne : That ≠ 0 := by
    intro h
    have h00 : That 0 0 = 0 := by rw [h]; rfl
    linarith [hThat_pos 0 0]
  have hT_ne_That : T ≠ That := by
    intro h
    have hsumT : ∑ a : Fin 4, T 0 a = 1 := by
      simp_rw [hT_entry 0 _]
      exact NeuralNetwork.sum_univ_attentionWeights_eq_one Q K
        (NeuralNetwork.fullMask_nonempty (by norm_num) 0)
    have hsumThat : ∑ a : Fin 4, That 0 a = 1 / 2 := by
      simp_rw [hThat_entry 0 _]
      rw [← Finset.mul_sum,
        NeuralNetwork.sum_univ_attentionWeights_eq_one Q Khat
          (NeuralNetwork.fullMask_nonempty (by norm_num) 0),
        mul_one]
    have hsum_eq : ∑ a : Fin 4, T 0 a = ∑ a : Fin 4, That 0 a := by rw [h]
    linarith
  have hd2_pos : 0 < d2Metric T That :=
    lt_of_le_of_ne (d2Metric_nonneg T That) fun heq ↦
      hT_ne_That ((d2Metric_eq_zero_iff hT_ne).mp heq.symm)
  have hcos_nonneg : 0 ≤ cosineSim T That := by
    rw [cosineSim_def]
    refine div_nonneg ?_ (mul_nonneg (norm_nonneg T) (norm_nonneg That))
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hT_pos i a).le (hThat_pos i a).le
  have hd2_lt : d2Metric T That < √2 := d2Metric_lt_sqrt_two_of_cosineSim_nonneg hcos_nonneg
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsc0 : ∀ j : Fin 4,
      NeuralNetwork.attentionScore (2 ^ 2) (Q 0) (K j) = (![3, 2, 1, 0] : Fin 4 → ℝ) j := by
    intro j
    fin_cases j <;> simp [NeuralNetwork.attentionScore_def, Q, K, Fin.sum_univ_four, hsqrt4]
  have hsc0_hat : ∀ j : Fin 4,
      NeuralNetwork.attentionScore (2 ^ 2) (Q 0) (Khat j) = (![2, 3, 1, 0] : Fin 4 → ℝ) j := by
    intro j
    fin_cases j <;> simp [NeuralNetwork.attentionScore_def, Q, Khat, Fin.sum_univ_four, hsqrt4]
  have hsc1 : ∀ j : Fin 4,
      NeuralNetwork.attentionScore (2 ^ 2) (Q 1) (K j) = (![0, 1, 2, 3] : Fin 4 → ℝ) j := by
    intro j
    fin_cases j <;> simp [NeuralNetwork.attentionScore_def, Q, K, Fin.sum_univ_four, hsqrt4]
  have hsc1_hat : ∀ j : Fin 4,
      NeuralNetwork.attentionScore (2 ^ 2) (Q 1) (Khat j) = (![0, 1, 1, 2] : Fin 4 → ℝ) j := by
    intro j
    fin_cases j <;> simp [NeuralNetwork.attentionScore_def, Q, Khat, Fin.sum_univ_four, hsqrt4]
  have hZ0_pos : 0 < ∑ r : Fin 4, Real.exp (NeuralNetwork.attentionScore (2 ^ 2) (Q 0) (K r)) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  have hZ0_hat_pos :
      0 < ∑ r : Fin 4, Real.exp (NeuralNetwork.attentionScore (2 ^ 2) (Q 0) (Khat r)) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  have hZ1_pos : 0 < ∑ r : Fin 4, Real.exp (NeuralNetwork.attentionScore (2 ^ 2) (Q 1) (K r)) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  have hZ1_hat_pos :
      0 < ∑ r : Fin 4, Real.exp (NeuralNetwork.attentionScore (2 ^ 2) (Q 1) (Khat r)) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  have hkl_rows : ∀ i : Fin 2, 0 < attentionRowKL Q K Khat i := by
    intro i
    refine lt_of_le_of_ne (attentionRowKL_nonneg Q K Khat i) ?_
    intro heq
    have hw := (attentionRowKL_eq_zero_iff Q K Khat i).mp heq.symm
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · have hw0 := hw 0
      have hw1 := hw 1
      have hlt_exact :
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 0 1 <
            NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 0 0 := by
        rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 1),
          NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 0),
          NeuralNetwork.fullMask_def, Finset.softmax_apply, Finset.softmax_apply]
        refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hZ0_pos
        rw [hsc0 1, hsc0 0]; norm_num
      have hlt_hat :
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 0 0 <
            NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 0 1 := by
        rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 0),
          NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 1),
          NeuralNetwork.fullMask_def, Finset.softmax_apply, Finset.softmax_apply]
        refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hZ0_hat_pos
        rw [hsc0_hat 0, hsc0_hat 1]; norm_num
      linarith
    · have hw1 := hw 1
      have hw2 := hw 2
      have hlt_exact :
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 1 1 <
            NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 1 2 := by
        rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 1 1),
          NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 1 2),
          NeuralNetwork.fullMask_def, Finset.softmax_apply, Finset.softmax_apply]
        refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hZ1_pos
        rw [hsc1 1, hsc1 2]; norm_num
      have heq_hat :
          NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 1 1 =
            NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 1 2 := by
        rw [NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 1 1),
          NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 1 2),
          NeuralNetwork.fullMask_def, Finset.softmax_apply, Finset.softmax_apply,
          hsc1_hat 1, hsc1_hat 2]
        norm_num
      linarith
  have hmean_kl : 0 < meanAttentionKL Q K Khat := by
    rw [meanAttentionKL_def]
    refine div_pos (Finset.sum_pos (fun i _ ↦ hkl_rows i) Finset.univ_nonempty) (by norm_num)
  have htop0_exact :
      topKSet 2 (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 0) = {0, 1} := by
    rw [topKSet_attentionWeights_eq_attentionScore (by norm_num), topKSet_def,
      topKList_eq_of_pairwise _ (l := [0, 1, 2, 3]) (by decide) (by decide)
        (pairwise_topKOrder_chain _
          (Or.inl (by rw [hsc0 1, hsc0 0]; norm_num))
          (Or.inl (by rw [hsc0 2, hsc0 1]; norm_num))
          (Or.inl (by rw [hsc0 3, hsc0 2]; norm_num)))]
    decide
  have htop0_hat :
      topKSet 2 (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 0) =
        {0, 1} := by
    rw [topKSet_attentionWeights_eq_attentionScore (by norm_num), topKSet_def,
      topKList_eq_of_pairwise _ (l := [1, 0, 2, 3]) (by decide) (by decide)
        (pairwise_topKOrder_chain _
          (Or.inl (by rw [hsc0_hat 0, hsc0_hat 1]; norm_num))
          (Or.inl (by rw [hsc0_hat 2, hsc0_hat 0]; norm_num))
          (Or.inl (by rw [hsc0_hat 3, hsc0_hat 2]; norm_num)))]
    decide
  have htop1_exact :
      topKSet 2 (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 1) = {2, 3} := by
    rw [topKSet_attentionWeights_eq_attentionScore (by norm_num), topKSet_def,
      topKList_eq_of_pairwise _ (l := [3, 2, 1, 0]) (by decide) (by decide)
        (pairwise_topKOrder_chain _
          (Or.inl (by rw [hsc1 2, hsc1 3]; norm_num))
          (Or.inl (by rw [hsc1 1, hsc1 2]; norm_num))
          (Or.inl (by rw [hsc1 0, hsc1 1]; norm_num)))]
    decide
  have htop1_hat :
      topKSet 2 (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 1) =
        {1, 3} := by
    rw [topKSet_attentionWeights_eq_attentionScore (by norm_num), topKSet_def,
      topKList_eq_of_pairwise _ (l := [3, 1, 2, 0]) (by decide) (by decide)
        (pairwise_topKOrder_chain _
          (Or.inl (by rw [hsc1_hat 1, hsc1_hat 3]; norm_num))
          (Or.inr ⟨by rw [hsc1_hat 1, hsc1_hat 2]; norm_num, by decide⟩)
          (Or.inl (by rw [hsc1_hat 0, hsc1_hat 2]; norm_num)))]
    decide
  have hrec0 :
      topKRecall 2
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 0)
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 0) = 1 := by
    rw [topKRecall_def, htop0_exact, htop0_hat]
    norm_num
  have hrec1 :
      topKRecall 2
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q K 1)
        (NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 2 4) Q Khat 1) = 1 / 2 := by
    rw [topKRecall_def, htop1_exact, htop1_hat]
    have hcard : ({2, 3} ∩ {1, 3} : Finset (Fin 4)).card = 1 := by decide
    rw [hcard]
    norm_num
  have hks_eq : twoSampleKS xKS yKS = 1 / 4 := by
    have hx0 : xKS 0 = 3 := hsc0 0
    have hx1 : xKS 1 = 2 := hsc0 1
    have hx2 : xKS 2 = 1 := hsc0 2
    have hx3 : xKS 3 = 0 := hsc0 3
    have hy0 : yKS 0 = 0 := hsc1_hat 0
    have hy1 : yKS 1 = 1 := hsc1_hat 1
    have hy2 : yKS 2 = 1 := hsc1_hat 2
    have hy3 : yKS 3 = 2 := hsc1_hat 3
    apply le_antisymm
    · rw [twoSampleKS_le_iff]
      intro t
      rw [ProbabilityTheory.empiricalCdfOfFintype_apply,
        ProbabilityTheory.empiricalCdfOfFintype_apply,
        Fintype.card_fin, Fin.sum_univ_four, Fin.sum_univ_four,
        hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
      simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
      rcases lt_or_ge t 0 with ht0 | ht0
      · simp only [not_le.mpr ht0, not_le.mpr (ht0.trans (by norm_num : (0 : ℝ) < 1)),
          not_le.mpr (ht0.trans (by norm_num : (0 : ℝ) < 2)),
          not_le.mpr (ht0.trans (by norm_num : (0 : ℝ) < 3)), ite_false]
        norm_num
      · rcases lt_or_ge t 1 with ht1 | ht1
        · simp only [ht0, not_le.mpr ht1, not_le.mpr (ht1.trans (by norm_num : (1 : ℝ) < 2)),
            not_le.mpr (ht1.trans (by norm_num : (1 : ℝ) < 3)), ite_true, ite_false]
          norm_num
        · rcases lt_or_ge t 2 with ht2 | ht2
          · simp only [ht0, ht1, not_le.mpr ht2,
              not_le.mpr (ht2.trans (by norm_num : (2 : ℝ) < 3)), ite_true, ite_false]
            norm_num
          · rcases lt_or_ge t 3 with ht3 | ht3
            · simp only [ht0, ht1, ht2, not_le.mpr ht3, ite_true, ite_false]
              norm_num
            · simp only [ht0, ht1, ht2, ht3, ite_true]
              norm_num
    · have h1 := abs_empiricalCdfOfFintype_sub_le_twoSampleKS xKS yKS 1
      rw [ProbabilityTheory.empiricalCdfOfFintype_apply,
        ProbabilityTheory.empiricalCdfOfFintype_apply,
        Fintype.card_fin, Fin.sum_univ_four, Fin.sum_univ_four,
        hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3] at h1
      simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply] at h1
      norm_num at h1
      exact h1
  have henergy : 0 < errorSpaceEnergyDistSq pExact pPert := by
    refine lt_of_le_of_ne (errorSpaceEnergyDistSq_nonneg pExact pPert) ?_
    intro hzero
    have hmass := (errorSpaceEnergyDistSq_eq_zero_iff pExact pPert).mp hzero.symm (pExact 0)
    have hne0 : pPert 0 ≠ pExact 0 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) h
      norm_num [pExact, pPert, snrErr_def] at h0
    have hne1 : pPert 1 ≠ pExact 0 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) h
      norm_num [pExact, pPert, snrErr_def] at h0
    have hx_ge : (1 : ℝ) / 2 ≤
        ((Finset.univ.filter fun i : Fin 2 ↦ pExact i = pExact 0).card : ℝ) /
          (Fintype.card (Fin 2) : ℝ) := by
      have hcard : 1 ≤ (Finset.univ.filter fun i : Fin 2 ↦ pExact i = pExact 0).card :=
        Finset.card_pos.mpr ⟨0, by simp⟩
      rw [Fintype.card_fin]
      have hcard' : (1 : ℝ) ≤
          ((Finset.univ.filter fun i : Fin 2 ↦ pExact i = pExact 0).card : ℝ) := by
        exact_mod_cast hcard
      linarith
    have hy_eq :
        ((Finset.univ.filter fun j : Fin 2 ↦ pPert j = pExact 0).card : ℝ) /
          (Fintype.card (Fin 2) : ℝ) = 0 := by
      have hempty : (Finset.univ.filter fun j : Fin 2 ↦ pPert j = pExact 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        fin_cases j <;> simp_all
      simp [hempty]
    linarith
  have hjensen :
      Real.exp 1 <
        ∫ x : ℝ, Real.exp (1 + x) ∂ProbabilityTheory.gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ :=
    exp_lt_integral_exp_add_gaussianReal 1 one_pos
  exact ⟨hs1, htq, hpr_ge, hpr_le, hcal.2.2.1, hcal.2.2.2,
    by rw [lowrankSteepSpectrum_def]; exact hwf.2.2.2.1,
    by rw [lowrankSteepSpectrum_def]; exact hwf.2.2.2.2.2.2.2,
    hT_ne, hThat_ne, hd2_pos, hd2_lt, hkl_rows, hmean_kl, meanAttentionKL_self Q K,
    klDiv_attentionRowMeasure_eq_ofReal Q K Khat 0, hrec0, hrec1, hks_eq,
    by rw [hks_eq]; norm_num, by rw [hks_eq]; norm_num, henergy, hjensen⟩

end PipelineAndWitnesses

end Papers.arxiv_2607_09683
