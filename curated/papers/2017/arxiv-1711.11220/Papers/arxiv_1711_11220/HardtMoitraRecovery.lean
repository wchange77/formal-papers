module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Jue Wang, "RANSAC
   Algorithms for Subspace Recovery and Subspace Clustering", arXiv:1711.11220v5,
   https://arxiv.org/abs/1711.11220. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_11220.Defs
public import Papers.arxiv_1711_11220.RansacRecovery
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Data.Finset.Powerset

/-!
# The Algorithm of Hardt and Moitra for Subspace Recovery

Formalization of Section 2.2 (`paper-v5.tex:196-225`, Algorithm 2 and Proposition 2) of
Arias-Castro and Wang, *RANSAC Algorithms for Subspace Recovery and Subspace Clustering*
(`arXiv:1711.11220v5`), proved unconditionally under standard Lean axioms.

## Main declarations

- `isTupleLinearlyDependent_iff_succ_le_card_inter`, `exists_minimalDependentTuple_subset`,
  `minimalDependentTuple_subset_inliers_and_card_and_span`, `hardtMoitraRecovery_exact`:
  Exactness characterization for the Hardt–Moitra subspace recovery algorithm (Algorithm 2).
- `hardtMoitraRecoveryProb_eq_sum`, `hardtMoitraRecoveryProb_nonneg`,
  `hardtMoitraRecoveryProb_le_one`, `card_filter_powersetCard_isTupleLinearlyDependent`,
  `hardtMoitraRecovery_iteration_distribution`: Hypergeometric tail success probability `θ₂`
  and positive-integer geometric iteration distribution (Proposition 2).
- `hypergeometricMeasure_real_singleton_adjacent`,
  `hardtMoitraRecoveryProb_ge_inv_two_mul_sq_mul`: Adjacent hypergeometric identity and
  polynomial upper bound `1 / θ₂ ≤ 2 p² n` when `m / n ≥ d / p` (`paper-v5.tex:223`).

## Source correspondence

- Section 2.2 (`paper-v5.tex:201-209`, Algorithm 2):
  `isTupleLinearlyDependent_iff_succ_le_card_inter`, `exists_minimalDependentTuple_subset`,
  `minimalDependentTuple_subset_inliers_and_card_and_span`, `hardtMoitraRecovery_exact`.
- Section 2.2 (`paper-v5.tex:211-221`, Proposition 2):
  `hardtMoitraRecoveryProb_eq_sum`, `card_filter_powersetCard_isTupleLinearlyDependent`,
  `hardtMoitraRecovery_iteration_distribution`.
- Section 2.2 (`paper-v5.tex:223`): `hardtMoitraRecoveryProb_ge_inv_two_mul_sq_mul`.
-/

public section

noncomputable section

namespace Papers.arxiv_1711_11220

open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Exactness of the Hardt–Moitra Subspace Recovery Procedure -/

private lemma card_inter_le_of_linearIndependent {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    {s : Finset (Fin n)} (hli : LinearIndependent ℝ (fun i : s ↦ x i)) :
    (s ∩ inliers).card ≤ d := by
  let emb : (s ∩ inliers : Finset (Fin n)) → s := fun i ↦ ⟨i.1, Finset.mem_of_mem_inter_left i.2⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congrArg (fun z : s ↦ (z : Fin n)) hab)
  have hli_inter : LinearIndependent ℝ (fun i : (s ∩ inliers : Finset (Fin n)) ↦ x i) :=
    hli.comp emb hemb
  have hspan_le :
      Submodule.span ℝ (Set.range (fun i : (s ∩ inliers : Finset (Fin n)) ↦ x i)) ≤ L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (h.mem_inliers_iff i.1).mp (Finset.mem_of_mem_inter_right i.2)
  have hrank_eq : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (fun i : (s ∩ inliers : Finset (Fin n)) ↦ x i))) =
      (s ∩ inliers).card := by
    rw [finrank_span_eq_card hli_inter, Fintype.card_coe]
  calc (s ∩ inliers).card = Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun i : (s ∩ inliers : Finset (Fin n)) ↦ x i))) :=
          hrank_eq.symm
    _ ≤ Module.finrank ℝ L := Submodule.finrank_mono hspan_le
    _ = d := h.finrank_eq

/-- Under the general-position subspace recovery setting, a `p`-subset `s` of data points is
linearly dependent if and only if it contains at least `d + 1` points from `L`. -/
theorem isTupleLinearlyDependent_iff_succ_le_card_inter {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    {s : Finset (Fin n)} (hsp : s.card = p) :
    IsTupleLinearlyDependent x s ↔ d + 1 ≤ (s ∩ inliers).card := by
  rw [isTupleLinearlyDependent_iff]
  constructor
  · intro hdep
    by_contra! hlt
    exact hdep (h.linearIndependent_of_card_inter_le hsp.le (Nat.lt_succ_iff.mp hlt))
  · intro hge hli
    have hle := card_inter_le_of_linearIndependent h hli
    omega

/-- Every linearly dependent finite subset of data points contains a minimal linearly dependent
subset. -/
theorem exists_minimalDependentTuple_subset {n p : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {s : Finset (Fin n)}
    (hs : IsTupleLinearlyDependent x s) : ∃ t ⊆ s, IsMinimalDependentTuple x t := by
  induction hk : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hmin : ∀ t' ⊂ s, ¬ IsTupleLinearlyDependent x t'
    · exact ⟨s, Finset.Subset.refl s, (isMinimalDependentTuple_iff x s).mpr ⟨hs, hmin⟩⟩
    · push Not at hmin
      rcases hmin with ⟨t', ht'_ssub, ht'_dep⟩
      rcases ih t'.card (hk ▸ Finset.card_lt_card ht'_ssub) ht'_dep rfl with ⟨t, htt', ht_min⟩
      exact ⟨t, htt'.trans ht'_ssub.subset, ht_min⟩

/-- Under the general-position subspace recovery setting, every minimal linearly dependent
subset `t` of a `p`-subset `s` consists solely of inliers, has cardinality `d + 1`, and spans
`L`. -/
theorem minimalDependentTuple_subset_inliers_and_card_and_span {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    {s t : Finset (Fin n)} (hsp : s.card = p) (hts : t ⊆ s)
    (ht : IsMinimalDependentTuple x t) :
    t ⊆ inliers ∧ t.card = d + 1 ∧ tupleSpan x t = L := by
  rcases (isMinimalDependentTuple_iff x t).mp ht with ⟨ht_dep, ht_min⟩
  rw [isTupleLinearlyDependent_iff] at ht_dep
  have htp : t.card ≤ p := (Finset.card_le_card hts).trans hsp.le
  have htd : d + 1 ≤ (t ∩ inliers).card := by
    by_contra! hlt
    exact ht_dep (h.linearIndependent_of_card_inter_le htp (Nat.lt_succ_iff.mp hlt))
  have ht_card_ge : d + 1 ≤ t.card := htd.trans (Finset.card_le_card Finset.inter_subset_left)
  have ht_card_le : t.card ≤ d + 1 := by
    by_contra! hgt
    rcases Finset.exists_subset_card_eq htd with ⟨t', ht'_sub, ht'_card⟩
    have ht'_ssub : t' ⊂ t := Finset.ssubset_iff_subset_ne.mpr
      ⟨ht'_sub.trans Finset.inter_subset_left, fun heq ↦ by subst heq; omega⟩
    have ht'_li : LinearIndependent ℝ (fun i : t' ↦ x i) := by
      have := ht_min t' ht'_ssub
      rwa [isTupleLinearlyDependent_iff, not_not] at this
    have ht'_inter : t' ∩ inliers = t' :=
      Finset.inter_eq_left.mpr (ht'_sub.trans Finset.inter_subset_right)
    have hle := card_inter_le_of_linearIndependent h ht'_li
    rw [ht'_inter, ht'_card] at hle
    omega
  have ht_card : t.card = d + 1 := le_antisymm ht_card_le ht_card_ge
  have ht_inliers : t ⊆ inliers := Finset.inter_eq_left.mp
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))
  refine ⟨ht_inliers, ht_card, ?_⟩
  have hspan_le : tupleSpan x t ≤ L :=
    (tupleSpan_le_iff x t L).mpr fun i hi ↦ (h.mem_inliers_iff i).mp (ht_inliers hi)
  rcases Finset.card_pos.mp (by omega : 0 < t.card) with ⟨i₀, hi₀⟩
  have herase_li : LinearIndependent ℝ (fun i : t.erase i₀ ↦ x i) := by
    have := ht_min (t.erase i₀) (Finset.erase_ssubset hi₀)
    rwa [isTupleLinearlyDependent_iff, not_not] at this
  have hrange_eq : Set.range (fun i : t.erase i₀ ↦ x i) =
      x '' ((t.erase i₀ : Finset (Fin n)) : Set (Fin n)) := by
    ext v
    simp [and_comm]
  have hfinrank_erase : Module.finrank ℝ (tupleSpan x (t.erase i₀)) = d := by
    rw [tupleSpan_def, ← hrange_eq, finrank_span_eq_card herase_li, Fintype.card_coe,
      Finset.card_erase_of_mem hi₀, ht_card]
    omega
  have hfinrank_ge : d ≤ Module.finrank ℝ (tupleSpan x t) := by
    rw [← hfinrank_erase]
    exact Submodule.finrank_mono (tupleSpan_mono x (Finset.erase_subset i₀ t))
  have hfinrank_le : Module.finrank ℝ (tupleSpan x t) ≤ Module.finrank ℝ L :=
    Submodule.finrank_mono hspan_le
  exact Submodule.eq_of_le_of_finrank_eq hspan_le (by linarith [h.finrank_eq])

/-- Combined exactness characterization for the Hardt–Moitra subspace recovery procedure:
a `p`-subset `s` is linearly dependent iff it contains at least `d + 1` inliers, and whenever
it is linearly dependent it contains a minimal linearly dependent subset, every such minimal
subset `t ⊆ s` satisfies `t ⊆ inliers`, `t.card = d + 1`, and `tupleSpan x t = L`. -/
theorem hardtMoitraRecovery_exact {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    {s : Finset (Fin n)} (hsp : s.card = p) :
    (IsTupleLinearlyDependent x s ↔ d + 1 ≤ (s ∩ inliers).card) ∧
      (IsTupleLinearlyDependent x s →
        (∃ t ⊆ s, IsMinimalDependentTuple x t) ∧
          ∀ t ⊆ s, IsMinimalDependentTuple x t →
            t ⊆ inliers ∧ t.card = d + 1 ∧ tupleSpan x t = L) :=
  ⟨isTupleLinearlyDependent_iff_succ_le_card_inter h hsp, fun hs ↦
    ⟨exists_minimalDependentTuple_subset hs,
      fun _ hts ht ↦ minimalDependentTuple_subset_inliers_and_card_and_span h hsp hts ht⟩⟩

/-! ### Hypergeometric Success Probability and Geometric Iteration Distribution -/

/-- Total mass of `hypergeometricMeasure n m p` across `{0, ..., p}` equals `1` when
`m ≤ n` and `p ≤ n`. -/
theorem hypergeometric_sum_range_eq_one {n m p : ℕ} (hm : m ≤ n) (hp : p ≤ n) :
    ∑ k ∈ Finset.range (p + 1), (hypergeometricMeasure n m p).real {k} = 1 := by
  have : IsProbabilityMeasure (hypergeometricMeasure n m p) :=
    isProbabilityMeasure_hypergeometricMeasure hm hp
  have h1 := hypergeometricMeasure_real_Iic_eq_sum (N := n) (K := m) (n := p) hm p
  have huniv : (hypergeometricMeasure n m p).real {j | j ≤ p} = 1 := by
    have hsub : (hypergeometricMeasure n m p).real {j | p + 1 ≤ j} = 0 := by
      have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Measure ℕ) (A : Set ℕ),
          (∑ k ∈ s, f k) A = ∑ k ∈ s, f k A := by
        intro s f A
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [Measure.real, hypergeometricMeasure_eq_sum_dirac hm, hsum_apply, Finset.sum_eq_zero,
        ENNReal.toReal_zero]
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
    have hcompl2 : ({j : ℕ | p + 1 ≤ j}) = ({j : ℕ | j ≤ p})ᶜ := by
      ext j
      simp [not_le]
    rw [hcompl2, measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hsub
    linarith
  have hrange_iic : Finset.range (p + 1) = Finset.Iic p := by
    ext k
    simp
  rw [huniv, ← hrange_iic] at h1
  symm
  convert h1 using 2 with k
  rw [hypergeometricMeasure_real_singleton hm k]

/-- The Hardt–Moitra per-iteration success probability `hardtMoitraRecoveryProb n m p d` equals
the hypergeometric tail sum
`∑ k ∈ Icc (d + 1) p, choose m k * choose (n - m) (p - k) / choose n p`. -/
theorem hardtMoitraRecoveryProb_eq_sum {n m p d : ℕ} (hm : m ≤ n) (hp : p ≤ n) :
    hardtMoitraRecoveryProb n m p d =
      (∑ k ∈ Finset.Icc (d + 1) p, (m.choose k : ℝ) * ((n - m).choose (p - k) : ℝ)) /
        (n.choose p : ℝ) := by
  have : IsProbabilityMeasure (hypergeometricMeasure n m p) :=
    isProbabilityMeasure_hypergeometricMeasure hm hp
  rw [hardtMoitraRecoveryProb_def]
  have hcomp : (hypergeometricMeasure n m p).real {k | d + 1 ≤ k} =
      1 - (hypergeometricMeasure n m p).real {k | k ≤ d} := by
    have hcompl : ({k : ℕ | d + 1 ≤ k}) = ({k : ℕ | k ≤ d})ᶜ := by
      ext k
      simp [not_le]
    rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  rw [hcomp, hypergeometricMeasure_real_Iic_eq_sum hm d, ← hypergeometric_sum_range_eq_one hm hp]
  have hsplit : ∑ k ∈ Finset.range (p + 1), (hypergeometricMeasure n m p).real {k} =
      ∑ k ∈ Finset.Iic d, (hypergeometricMeasure n m p).real {k} +
        ∑ k ∈ Finset.Icc (d + 1) p, (hypergeometricMeasure n m p).real {k} := by
    by_cases hdp : d + 1 ≤ p
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p + 1)) (fun k ↦ k ≤ d)]
      congr 1
      · exact Finset.sum_congr (by ext k; simp; omega) (fun _ _ ↦ rfl)
      · exact Finset.sum_congr (by ext k; simp; omega) (fun _ _ ↦ rfl)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      refine Finset.sum_subset (fun k hk ↦ by simp at hk ⊢; omega) (fun k _ hknot ↦ ?_)
      rw [hypergeometricMeasure_real_singleton hm k, ite_eq_right_iff]
      intro hkp
      simp only [Finset.mem_range] at hknot
      omega
  have hiic : ∑ k ∈ Finset.Iic d, (hypergeometricMeasure n m p).real {k} =
      ∑ j ∈ Finset.Iic d, if j ≤ p then
        (m.choose j : ℝ) * ((n - m).choose (p - j) : ℝ) / (n.choose p : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hypergeometricMeasure_real_singleton hm j
  rw [hsplit, hiic, add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hypergeometricMeasure_real_singleton hm k,
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mp hk).2))]

/-- `hardtMoitraRecoveryProb n m p d` is always nonnegative. -/
theorem hardtMoitraRecoveryProb_nonneg (n m p d : ℕ) : 0 ≤ hardtMoitraRecoveryProb n m p d := by
  rw [hardtMoitraRecoveryProb_def]
  exact measureReal_nonneg

/-- `hardtMoitraRecoveryProb n m p d` is always at most `1`. -/
theorem hardtMoitraRecoveryProb_le_one (n m p d : ℕ) : hardtMoitraRecoveryProb n m p d ≤ 1 := by
  rw [hardtMoitraRecoveryProb_def]
  by_cases hvalid : m ≤ n ∧ p ≤ n
  · have : IsProbabilityMeasure (hypergeometricMeasure n m p) :=
      isProbabilityMeasure_hypergeometricMeasure hvalid.1 hvalid.2
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  · rw [hypergeometricMeasure_eq_zero_of_invalid hvalid]
    simp

/-- For `n > p` and `m ≤ n`, the fraction of `p`-subsets of `Fin n` that are linearly dependent
equals `hardtMoitraRecoveryProb n m p d` and equals the hypergeometric tail binomial sum. -/
theorem card_filter_powersetCard_isTupleLinearlyDependent {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    (hnp : p < n) (hm : m ≤ n) [DecidablePred (IsTupleLinearlyDependent x)] :
    (((Finset.univ : Finset (Fin n)).powersetCard p).filter
      (fun s ↦ IsTupleLinearlyDependent x s)).card /
        (((Finset.univ : Finset (Fin n)).powersetCard p).card : ℝ) =
      hardtMoitraRecoveryProb n m p d ∧
    (((Finset.univ : Finset (Fin n)).powersetCard p).filter
      (fun s ↦ IsTupleLinearlyDependent x s)).card /
        (((Finset.univ : Finset (Fin n)).powersetCard p).card : ℝ) =
      (∑ k ∈ Finset.Icc (d + 1) p, (m.choose k : ℝ) * ((n - m).choose (p - k) : ℝ)) /
        (n.choose p : ℝ) := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard p
  have hS_card : S.card = n.choose p := by
    simp [S, Finset.card_powersetCard]
  have hfilter_eq : S.filter (fun s ↦ IsTupleLinearlyDependent x s) =
      S.filter (fun s ↦ (s ∩ inliers).card ∈ Finset.Icc (d + 1) p) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hs, hdep⟩ ↦ ?_, fun ⟨hs, hlo, _⟩ ↦ ?_⟩
    · have hsp : s.card = p := (Finset.mem_powersetCard.mp hs).2
      exact ⟨hs, (isTupleLinearlyDependent_iff_succ_le_card_inter h hsp).mp hdep,
        (Finset.card_le_card Finset.inter_subset_left).trans hsp.le⟩
    · have hsp : s.card = p := (Finset.mem_powersetCard.mp hs).2
      exact ⟨hs, (isTupleLinearlyDependent_iff_succ_le_card_inter h hsp).mpr hlo⟩
  have hfiber : (S.filter (fun s ↦ (s ∩ inliers).card ∈ Finset.Icc (d + 1) p)).card =
      ∑ k ∈ Finset.Icc (d + 1) p, (S.filter (fun s ↦ (s ∩ inliers).card = k)).card :=
    (Finset.sum_card_fiberwise_eq_card_filter S (Finset.Icc (d + 1) p)
      (fun s ↦ (s ∩ inliers).card)).symm
  have hterm : ∀ k ∈ Finset.Icc (d + 1) p,
      (S.filter (fun s ↦ (s ∩ inliers).card = k)).card = m.choose k * (n - m).choose (p - k) := by
    intro k hk
    rw [Finset.card_filter_powersetCard_card_inter Finset.univ inliers (Finset.mem_Icc.mp hk).2,
      Finset.univ_inter, h.card_inliers,
      Finset.card_sdiff_of_subset (Finset.subset_univ inliers), Finset.card_univ,
      Fintype.card_fin, h.card_inliers]
  have hnum : ((S.filter (fun s ↦ IsTupleLinearlyDependent x s)).card : ℝ) =
      ∑ k ∈ Finset.Icc (d + 1) p, (m.choose k : ℝ) * ((n - m).choose (p - k) : ℝ) := by
    rw [hfilter_eq, hfiber]
    push_cast
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hterm k hk]
      push_cast
      rfl
  have hmain : ((S.filter (fun s ↦ IsTupleLinearlyDependent x s)).card : ℝ) / (S.card : ℝ) =
      (∑ k ∈ Finset.Icc (d + 1) p, (m.choose k : ℝ) * ((n - m).choose (p - k) : ℝ)) /
        (n.choose p : ℝ) := by
    rw [hnum, hS_card]
  exact ⟨hmain.trans (hardtMoitraRecoveryProb_eq_sum (d := d) hm hnp.le).symm, hmain⟩

/-- When `0 < hardtMoitraRecoveryProb n m p d`, there exists `θ₂ : unitInterval` with
`(θ₂ : ℝ) = hardtMoitraRecoveryProb n m p d` such that `posGeometricMeasure θ₂` is supported on
positive integers with probabilities `(1 - θ₂) ^ k * θ₂` at `k + 1` and expectation
`1 / hardtMoitraRecoveryProb n m p d`. -/
theorem hardtMoitraRecovery_iteration_distribution {n m p d : ℕ}
    (hpos : 0 < hardtMoitraRecoveryProb n m p d) :
    ∃ θ₂ : unitInterval,
      (θ₂ : ℝ) = hardtMoitraRecoveryProb n m p d ∧
      (posGeometricMeasure θ₂).real {0} = 0 ∧
      (∀ k : ℕ, (posGeometricMeasure θ₂).real {k + 1} = (1 - (θ₂ : ℝ)) ^ k * (θ₂ : ℝ)) ∧
      ∫ k : ℕ, (k : ℝ) ∂posGeometricMeasure θ₂ = 1 / hardtMoitraRecoveryProb n m p d := by
  let θ₂ : unitInterval := ⟨hardtMoitraRecoveryProb n m p d,
    ⟨hardtMoitraRecoveryProb_nonneg n m p d, hardtMoitraRecoveryProb_le_one n m p d⟩⟩
  have hθ₂ : θ₂ ≠ 0 := fun hz ↦ by
    have : (θ₂ : ℝ) = 0 := congrArg Subtype.val hz
    linarith
  refine ⟨θ₂, rfl, ?_, posGeometricMeasure_real_singleton_succ θ₂ hθ₂,
    integral_posGeometricMeasure θ₂ hθ₂⟩
  simp [Measure.real, posGeometricMeasure_singleton_zero]

/-! ### Polynomial Upper Bound on Expected Iterations -/

/-- Adjacent hypergeometric probability identity for `k < p` (`m ≤ n`, `p ≤ n`):
`(k + 1) * (n - m - (p - (k + 1))) * P(U = k + 1) = (m - k) * (p - k) * P(U = k)`. -/
theorem hypergeometricMeasure_real_singleton_adjacent {n m p k : ℕ}
    (hm : m ≤ n) (_hp : p ≤ n) (hkp : k < p) :
    ((k + 1 : ℕ) : ℝ) * ((n - m - (p - (k + 1)) : ℕ) : ℝ) *
        (hypergeometricMeasure n m p).real {k + 1} =
      ((m - k : ℕ) : ℝ) * ((p - k : ℕ) : ℝ) * (hypergeometricMeasure n m p).real {k} := by
  rw [hypergeometricMeasure_real_singleton hm (k + 1),
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Nat.succ_le_of_lt hkp))),
    hypergeometricMeasure_real_singleton hm k,
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hkp.le))]
  have hid1 : (k + 1) * m.choose (k + 1) = (m - k) * m.choose k := by
    rw [mul_comm (k + 1), Nat.choose_succ_right_eq m k, mul_comm]
  have hid2 : (p - k) * (n - m).choose (p - k) =
      (n - m - (p - (k + 1))) * (n - m).choose (p - (k + 1)) := by
    set r := p - (k + 1)
    have hpr : p - k = r + 1 := by omega
    rw [hpr, mul_comm (r + 1), Nat.choose_succ_right_eq (n - m) r, mul_comm]
  have hid_nat : (k + 1) * (n - m - (p - (k + 1))) *
      (m.choose (k + 1) * (n - m).choose (p - (k + 1))) =
      (m - k) * (p - k) * (m.choose k * (n - m).choose (p - k)) := by
    calc (k + 1) * (n - m - (p - (k + 1))) * (m.choose (k + 1) * (n - m).choose (p - (k + 1)))
        = ((k + 1) * m.choose (k + 1)) *
            ((n - m - (p - (k + 1))) * (n - m).choose (p - (k + 1))) := by ring
      _ = ((m - k) * m.choose k) * ((p - k) * (n - m).choose (p - k)) := by rw [hid1, hid2]
      _ = (m - k) * (p - k) * (m.choose k * (n - m).choose (p - k)) := by ring
  have hid_real : ((k + 1 : ℕ) : ℝ) * ((n - m - (p - (k + 1)) : ℕ) : ℝ) *
      ((m.choose (k + 1) : ℝ) * ((n - m).choose (p - (k + 1)) : ℝ)) =
      ((m - k : ℕ) : ℝ) * ((p - k : ℕ) : ℝ) *
        ((m.choose k : ℝ) * ((n - m).choose (p - k) : ℝ)) := by
    exact_mod_cast hid_nat
  calc ((k + 1 : ℕ) : ℝ) * ((n - m - (p - (k + 1)) : ℕ) : ℝ) *
        ((m.choose (k + 1) : ℝ) * ((n - m).choose (p - (k + 1)) : ℝ) / (n.choose p : ℝ))
      = (((k + 1 : ℕ) : ℝ) * ((n - m - (p - (k + 1)) : ℕ) : ℝ) *
          ((m.choose (k + 1) : ℝ) * ((n - m).choose (p - (k + 1)) : ℝ))) / (n.choose p : ℝ) := by
          ring
    _ = (((m - k : ℕ) : ℝ) * ((p - k : ℕ) : ℝ) *
          ((m.choose k : ℝ) * ((n - m).choose (p - k) : ℝ))) / (n.choose p : ℝ) := by
        rw [hid_real]
    _ = ((m - k : ℕ) : ℝ) * ((p - k : ℕ) : ℝ) *
          ((m.choose k : ℝ) * ((n - m).choose (p - k) : ℝ) / (n.choose p : ℝ)) := by ring

private lemma one_le_singleton_d_add_coeff_mul_tail {n m p d : ℕ}
    (hm : m ≤ n) (hp : p ≤ n) (hd1 : 1 ≤ d) (hdp : d < p)
    (hmean : (d : ℝ) ≤ (p : ℝ) * (m : ℝ) / (n : ℝ)) :
    1 ≤ (hypergeometricMeasure n m p).real {d} +
      ((p : ℝ) - (d : ℝ) + 1) * hardtMoitraRecoveryProb n m p d := by
  have : IsProbabilityMeasure (hypergeometricMeasure n m p) :=
    isProbabilityMeasure_hypergeometricMeasure hm hp
  have hmeas_cast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  let P : ℕ → ℝ := fun k ↦ (hypergeometricMeasure n m p).real {k}
  let θ₂ := hardtMoitraRecoveryProb n m p d
  have hsum_iic : ∑ k ∈ Finset.Iic d, P k = 1 - θ₂ := by
    dsimp [P, θ₂]
    rw [← hypergeometricMeasure_real_Iic d]
    have hcompl : ({j : ℕ | d + 1 ≤ j}) = ({j : ℕ | j ≤ d})ᶜ := by
      ext j
      simp [not_le]
    have hprob : hardtMoitraRecoveryProb n m p d =
        1 - (hypergeometricMeasure n m p).real {j | j ≤ d} := by
      rw [hardtMoitraRecoveryProb_def, hcompl, measureReal_compl MeasurableSet.of_discrete,
        probReal_univ]
    linarith
  have hIic_eq : Finset.Iic d = insert d (Finset.Iic (d - 1)) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert]
    omega
  have hsum_pred : ∑ k ∈ Finset.Iic (d - 1), P k = 1 - θ₂ - P d := by
    have : ∑ k ∈ Finset.Iic d, P k = ∑ k ∈ Finset.Iic (d - 1), P k + P d := by
      rw [hIic_eq, Finset.sum_insert (by simp; omega), add_comm]
    linarith
  have hexp : ∑ k ∈ Finset.range (p + 1), (k : ℝ) * P k = (p : ℝ) * (m : ℝ) / (n : ℝ) := by
    have h1 := integral_id_map_cast_hypergeometricMeasure (N := n) (K := m) (n := p) hm hp
    change ∫ x : ℝ, id x ∂Measure.map (Nat.cast : ℕ → ℝ) (hypergeometricMeasure n m p) = _ at h1
    rw [integral_map hmeas_cast.aemeasurable measurable_id.aestronglyMeasurable,
      integral_hypergeometricMeasure _ hm] at h1
    simp only [id_eq, smul_eq_mul] at h1
    dsimp [P]
    convert h1 using 2 with k
    rw [Measure.real, hypergeometricMeasure_singleton hm k, mul_comm]
  have hrange_split : ∑ k ∈ Finset.range (p + 1), (k : ℝ) * P k =
      (∑ k ∈ Finset.Iic (d - 1), (k : ℝ) * P k) + (d : ℝ) * P d +
        (∑ k ∈ Finset.Icc (d + 1) p, (k : ℝ) * P k) := by
    have h1 : ∑ k ∈ Finset.range (p + 1), (k : ℝ) * P k =
        ∑ k ∈ Finset.Iic d, (k : ℝ) * P k + ∑ k ∈ Finset.Icc (d + 1) p, (k : ℝ) * P k := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p + 1)) (fun k ↦ k ≤ d)]
      congr 1
      · exact Finset.sum_congr (by ext k; simp; omega) (fun _ _ ↦ rfl)
      · exact Finset.sum_congr (by ext k; simp; omega) (fun _ _ ↦ rfl)
    have h2 : ∑ k ∈ Finset.Iic d, (k : ℝ) * P k =
        ∑ k ∈ Finset.Iic (d - 1), (k : ℝ) * P k + (d : ℝ) * P d := by
      rw [hIic_eq, Finset.sum_insert (by simp; omega), add_comm]
    rw [h1, h2]
  have hb1 : ∑ k ∈ Finset.Iic (d - 1), (k : ℝ) * P k ≤ ((d : ℝ) - 1) * (1 - θ₂ - P d) := by
    calc ∑ k ∈ Finset.Iic (d - 1), (k : ℝ) * P k
        ≤ ∑ k ∈ Finset.Iic (d - 1), ((d : ℝ) - 1) * P k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : (k : ℝ) ≤ (d : ℝ) - 1 := by
              have : (k : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Iic.mp hk)
              rwa [Nat.cast_sub hd1, Nat.cast_one] at this
            exact mul_le_mul_of_nonneg_right hk_le measureReal_nonneg
      _ = ((d : ℝ) - 1) * ∑ k ∈ Finset.Iic (d - 1), P k := (Finset.mul_sum _ _ _).symm
      _ = ((d : ℝ) - 1) * (1 - θ₂ - P d) := by rw [hsum_pred]
  have hb2 : ∑ k ∈ Finset.Icc (d + 1) p, (k : ℝ) * P k ≤ (p : ℝ) * θ₂ := by
    have hsum_icc : ∑ k ∈ Finset.Icc (d + 1) p, P k = θ₂ := by
      dsimp [P, θ₂]
      rw [hardtMoitraRecoveryProb_eq_sum (d := d) hm hp, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hypergeometricMeasure_real_singleton hm k,
        ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mp hk).2))]
    calc ∑ k ∈ Finset.Icc (d + 1) p, (k : ℝ) * P k
        ≤ ∑ k ∈ Finset.Icc (d + 1) p, (p : ℝ) * P k :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) measureReal_nonneg
      _ = (p : ℝ) * ∑ k ∈ Finset.Icc (d + 1) p, P k := (Finset.mul_sum _ _ _).symm
      _ = (p : ℝ) * θ₂ := by rw [hsum_icc]
  dsimp [P, θ₂] at hb1 hb2 hexp hrange_split
  linarith

/-- Hardt–Moitra polynomial bound on the per-iteration success probability and expected number of
iterations: when `n > p`, `1 ≤ d`, `d < p`, `m ≤ n`, and `d / p ≤ m / n`, we have
`1 / (2 p² n) ≤ hardtMoitraRecoveryProb n m p d` and
`1 / hardtMoitraRecoveryProb n m p d ≤ 2 p² n`. -/
theorem hardtMoitraRecoveryProb_ge_inv_two_mul_sq_mul {n m p d : ℕ}
    (hnp : p < n) (hd1 : 1 ≤ d) (hdp : d < p) (hm : m ≤ n)
    (hratio : (d : ℝ) / (p : ℝ) ≤ (m : ℝ) / (n : ℝ)) :
    1 / (2 * (p : ℝ) ^ 2 * (n : ℝ)) ≤ hardtMoitraRecoveryProb n m p d ∧
      1 / hardtMoitraRecoveryProb n m p d ≤ 2 * (p : ℝ) ^ 2 * (n : ℝ) := by
  have : IsProbabilityMeasure (hypergeometricMeasure n m p) :=
    isProbabilityMeasure_hypergeometricMeasure hm hnp.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : (d : ℝ) * (n : ℝ) ≤ (m : ℝ) * (p : ℝ) := (div_le_div_iff₀ hp_pos hn_pos).mp hratio
  have hmean : (d : ℝ) ≤ (p : ℝ) * (m : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  have hdm : d < m := by
    have hpn_r : (p : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnp
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hlt : (d : ℝ) * (p : ℝ) < (m : ℝ) * (p : ℝ) := by nlinarith only [hmul, hpn_r, hd_pos]
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hlt hp_pos.le)
  have hadj := hypergeometricMeasure_real_singleton_adjacent (k := d) hm hnp.le hdp
  have hPd1_le_θ₂ :
      (hypergeometricMeasure n m p).real {d + 1} ≤ hardtMoitraRecoveryProb n m p d := by
    rw [hardtMoitraRecoveryProb_def]
    exact measureReal_mono
      (fun j hj ↦ by simp only [Set.mem_singleton_iff] at hj; simp [hj]) (measure_ne_top _ _)
  have hPd_le : (hypergeometricMeasure n m p).real {d} ≤
      (p : ℝ) * (n : ℝ) * hardtMoitraRecoveryProb n m p d := by
    have h1 : (1 : ℝ) ≤ ((m - d : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have h2 : (1 : ℝ) ≤ ((p - d : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have h3 : ((d + 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hdp
    have h4 : ((n - m - (p - (d + 1)) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have hPd_nn : 0 ≤ (hypergeometricMeasure n m p).real {d} := measureReal_nonneg
    have hPd1_nn : 0 ≤ (hypergeometricMeasure n m p).real {d + 1} := measureReal_nonneg
    calc (hypergeometricMeasure n m p).real {d}
        = 1 * 1 * (hypergeometricMeasure n m p).real {d} := by ring
      _ ≤ ((m - d : ℕ) : ℝ) * ((p - d : ℕ) : ℝ) * (hypergeometricMeasure n m p).real {d} := by
          gcongr
      _ = ((d + 1 : ℕ) : ℝ) * ((n - m - (p - (d + 1)) : ℕ) : ℝ) *
            (hypergeometricMeasure n m p).real {d + 1} := hadj.symm
      _ ≤ (p : ℝ) * (n : ℝ) * hardtMoitraRecoveryProb n m p d := by gcongr
  have hbound1 := one_le_singleton_d_add_coeff_mul_tail hm hnp.le hd1 hdp hmean
  have hpd1_le_p : (p : ℝ) - (d : ℝ) + 1 ≤ (p : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    linarith
  have hθ₂_nn : 0 ≤ hardtMoitraRecoveryProb n m p d := hardtMoitraRecoveryProb_nonneg n m p d
  have hpn_quad : (p : ℝ) * ((n : ℝ) + 1) ≤ 2 * (p : ℝ) ^ 2 * (n : ℝ) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (show 2 ≤ p by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (show 1 ≤ n by omega)
    have h1 : (n : ℝ) + 1 ≤ 2 * (p : ℝ) * (n : ℝ) := by nlinarith only [hp2, hn1]
    calc (p : ℝ) * ((n : ℝ) + 1) ≤ (p : ℝ) * (2 * (p : ℝ) * (n : ℝ)) := by gcongr
      _ = 2 * (p : ℝ) ^ 2 * (n : ℝ) := by ring
  have hprod : 1 ≤ 2 * (p : ℝ) ^ 2 * (n : ℝ) * hardtMoitraRecoveryProb n m p d := by
    calc (1 : ℝ) ≤ (hypergeometricMeasure n m p).real {d} +
          ((p : ℝ) - (d : ℝ) + 1) * hardtMoitraRecoveryProb n m p d := hbound1
      _ ≤ (p : ℝ) * (n : ℝ) * hardtMoitraRecoveryProb n m p d +
            (p : ℝ) * hardtMoitraRecoveryProb n m p d := by gcongr
      _ = (p : ℝ) * ((n : ℝ) + 1) * hardtMoitraRecoveryProb n m p d := by ring
      _ ≤ 2 * (p : ℝ) ^ 2 * (n : ℝ) * hardtMoitraRecoveryProb n m p d := by gcongr
  have hden_pos : 0 < 2 * (p : ℝ) ^ 2 * (n : ℝ) := by positivity
  have hlow : 1 / (2 * (p : ℝ) ^ 2 * (n : ℝ)) ≤ hardtMoitraRecoveryProb n m p d := by
    rwa [div_le_iff₀ hden_pos, mul_comm]
  refine ⟨hlow, ?_⟩
  have hinv := one_div_le_one_div_of_le (one_div_pos.mpr hden_pos) hlow
  rwa [one_div_one_div] at hinv

end Papers.arxiv_1711_11220
