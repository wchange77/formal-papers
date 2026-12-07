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
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import Papers.arxiv_1711_11220.HardtMoitraRecovery
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Data.Finset.Powerset

/-!
# RANSAC, Hardt–Moitra, and Spectral Curvature Subspace Clustering

Formalization of Section 3 of Arias-Castro and Wang, *RANSAC Algorithms for Subspace Recovery
and Subspace Clustering* (`arXiv:1711.11220v5`), analyzing three subspace clustering methods in
the noiseless general-position setting, proved unconditionally under standard Lean axioms.

## Main results

- `ransacClustering_stage_step`, `ransacClustering_stage_prob_eq`,
  `ransacClusteringStageProb_nonneg`, `ransacClusteringStageProb_le_one`,
  `ransacClusteringStageProbUnit`, `ransacRecoveryProb_le_ransacClusteringStageProb`,
  `ransacClustering_expected_iterations_le`,
  `geometricMeasure_convolutionPower_eq_negativeBinomialMeasure`,
  `posGeometricMeasure_convolutionPower_eq_map_negativeBinomialMeasure`,
  `posGeometricMeasure_tail_le`, `conv_tail_le_of_tail_le`, `iteratedConv`,
  `iteratedConv_tail_le`, `ransacClustering_totalIterations_tail_le`,
  `ransacClustering_sum_iIndepFun_tail_le`: Exact subspace extraction and removal at every stage
  of Algorithm 3, valid stage-`j` success probability `θ_1 ≤ p_j ≤ 1`, upper bound `K / θ_1` on
  expected total iterations, convolution-power connection to the negative binomial distribution,
  convolution preservation of stochastic tail domination on `ℕ`, and full `K`-fold stochastic
  domination of `I_1 + ⋯ + I_K` by the shifted negative binomial distribution `(K, θ_1)`.
- `hardtMoitraClustering_exists_dependent_subset`, `hardtMoitraClustering_dependent_iff`,
  `hardtMoitraClustering_minCard_exact`, `hardtMoitraClustering_nonminimal_span_eq_sup`,
  `hardtMoitraClustering_nonminimal_span_ne`, `hardtMoitraClustering_stage_prob_ge`,
  `hardtMoitraClustering_expected_iterations_le`: Stopping characterization for `p`-tuples in
  Algorithm 4, exact subspace recovery via minimum-cardinality dependent subset extraction,
  failure of non-minimal dependent subsets spanning a sum of two distinct subspaces, and the
  `2 K p² n` bound on expected iterations.
- `sccSimilarity_symm`, `sccSimilarity_nonneg`, `sccSimilarity_posSemidef`,
  `noiselessSccSimilarity_eq_card`, `noiselessSccSimilarity_outlier_eq_zero`,
  `noiselessSccSimilarity_block_diagonal`, `noiselessSccSimilarity_intra_cluster_eq_card`:
  Symmetry, entrywise nonnegativity, and positive semidefiniteness of the Spectral Curvature
  Clustering similarity matrix `W`, together with outlier vanishing, block-diagonal structure,
  and exact intra-cluster tuple counts in the noiseless specialization.

## Source correspondence

- Section 3.1 (`paper-v5.tex:291-315`, Algorithm 3, Proposition 3):
  `ransacClustering_stage_step`, `ransacClustering_stage_prob_eq`,
  `ransacClusteringStageProb_nonneg`, `ransacClusteringStageProb_le_one`,
  `ransacClusteringStageProbUnit`, `ransacRecoveryProb_le_ransacClusteringStageProb`,
  `ransacClustering_expected_iterations_le`,
  `geometricMeasure_convolutionPower_eq_negativeBinomialMeasure`,
  `posGeometricMeasure_convolutionPower_eq_map_negativeBinomialMeasure`,
  `posGeometricMeasure_tail_le`, `conv_tail_le_of_tail_le`, `iteratedConv`,
  `iteratedConv_tail_le`, `ransacClustering_totalIterations_tail_le`,
  `ransacClustering_sum_iIndepFun_tail_le`.
- Section 3.2 (`paper-v5.tex:326-346`, Algorithm 4):
  `hardtMoitraClustering_exists_dependent_subset`, `hardtMoitraClustering_dependent_iff`,
  `hardtMoitraClustering_minCard_exact`, `hardtMoitraClustering_nonminimal_span_eq_sup`,
  `hardtMoitraClustering_nonminimal_span_ne`, `hardtMoitraClustering_stage_prob_ge`,
  `hardtMoitraClustering_expected_iterations_le`.
- Section 3.3 (`paper-v5.tex:349-358`): `sccSimilarity_symm`, `sccSimilarity_nonneg`,
  `sccSimilarity_posSemidef`, `noiselessSccSimilarity_eq_card`,
  `noiselessSccSimilarity_outlier_eq_zero`, `noiselessSccSimilarity_block_diagonal`,
  `noiselessSccSimilarity_intra_cluster_eq_card`.
-/

public section

noncomputable section

namespace Papers.arxiv_1711_11220

open MeasureTheory ProbabilityTheory

private theorem finrank_tupleSpan_eq_of_linearIndependent {n p : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {s : Finset (Fin n)}
    (hli : LinearIndependent ℝ (fun i : s ↦ x i)) :
    Module.finrank ℝ (tupleSpan x s) = s.card := by
  have hrange : Set.range (fun i : s ↦ x i) = x '' (s : Set (Fin n)) := by
    ext v
    simp
  rw [tupleSpan_def, ← hrange, finrank_span_eq_card hli, Fintype.card_coe]

private theorem isTupleLinearlyDependent_of_subset_inliers {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    {k : Fin K} {s : Finset (Fin n)} (hs : s ⊆ inliers k) (hsc : d k + 1 ≤ s.card) :
    IsTupleLinearlyDependent x s := by
  rw [isTupleLinearlyDependent_iff]
  intro hli
  have hle : tupleSpan x s ≤ L k :=
    (tupleSpan_le_iff x s (L k)).mpr fun i hi ↦ (hset.mem_inliers_iff k i).mp (hs hi)
  have hfin : Module.finrank ℝ (tupleSpan x s) ≤ d k := by
    calc
      Module.finrank ℝ (tupleSpan x s) ≤ Module.finrank ℝ (L k) := Submodule.finrank_mono hle
      _ = d k := hset.finrank_eq k
  rw [finrank_tupleSpan_eq_of_linearIndependent hli] at hfin
  omega

private theorem tupleSpan_eq_of_subset_inliers {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    {k : Fin K} {s : Finset (Fin n)} (hs : s ⊆ inliers k)
    (hsc : s.card = d k + 1) (hdp : d k + 1 ≤ p) :
    tupleSpan x s = L k := by
  have hle : tupleSpan x s ≤ L k :=
    (tupleSpan_le_iff x s (L k)).mpr fun i hi ↦ (hset.mem_inliers_iff k i).mp (hs hi)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let s' := s.erase i₀
  have hs'card : s'.card = d k := by
    rw [Finset.card_erase_of_mem hi₀, hsc]
    simp
  have hs'li : LinearIndependent ℝ (fun i : s' ↦ x i) := by
    refine hset.linearIndependent_of_forall_card_inter_le (by omega) fun r ↦ ?_
    by_cases hrk : r = k
    · subst hrk
      exact (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
    · have hdisj := hset.pairwise_disjoint (Ne.symm hrk)
      have hemp : s' ∩ inliers r = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
        rw [Finset.mem_inter] at hi
        exact Finset.disjoint_left.mp hdisj (hs (Finset.mem_of_mem_erase hi.1)) hi.2
      simp [hemp]
  have hlow : d k ≤ Module.finrank ℝ (tupleSpan x s) := by
    calc
      d k = s'.card := hs'card.symm
      _ = Module.finrank ℝ (tupleSpan x s') :=
        (finrank_tupleSpan_eq_of_linearIndependent hs'li).symm
      _ ≤ Module.finrank ℝ (tupleSpan x s) :=
        Submodule.finrank_mono (tupleSpan_mono x (Finset.erase_subset i₀ s))
  have hLk : Module.finrank ℝ (L k) = d k := hset.finrank_eq k
  have hhigh : Module.finrank ℝ (tupleSpan x s) ≤ d k := by
    calc
      Module.finrank ℝ (tupleSpan x s) ≤ Module.finrank ℝ (L k) := Submodule.finrank_mono hle
      _ = d k := hLk
  omega

private theorem filter_mem_tupleSpan_eq_inliers {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    (S : Finset (Fin K)) {k : Fin K} (hkS : k ∈ S)
    {s : Finset (Fin n)} [DecidablePred (fun i ↦ x i ∈ tupleSpan x s)]
    (hspan : tupleSpan x s = L k) :
    (Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers).filter
      (fun i ↦ x i ∈ tupleSpan x s) = inliers k := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_biUnion, hspan, ← hset.mem_inliers_iff k i]
  constructor
  · rintro ⟨_, hik⟩
    exact hik
  · intro hik
    refine ⟨?_, hik⟩
    rintro ⟨r, hr, hir⟩
    have hrk : r ≠ k := fun h ↦ hr (h ▸ hkS)
    exact Finset.disjoint_left.mp (hset.pairwise_disjoint hrk) hir hik

/-! ### Section 3.1: RANSAC for subspace clustering -/

/-- At any stage of RANSAC subspace clustering with active cluster index set `S` and remaining
data points `R`, a `(d + 1)`-subset `s ⊆ R` is linearly dependent iff it lies entirely inside
`inliers k` for some active cluster `k ∈ S`, in which case its span equals `L k` and filtering
`R` by membership in `tupleSpan x s` extracts `inliers k` exactly. -/
theorem ransacClustering_stage_step {n p K d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)}
    (hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ d) (fun _ ↦ m))
    (hdp : d + 1 ≤ p) (S : Finset (Fin K)) {s : Finset (Fin n)}
    [DecidablePred (fun i ↦ x i ∈ tupleSpan x s)]
    (hsR : s ⊆ Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers)
    (hsd : s.card = d + 1) :
    (IsTupleLinearlyDependent x s ↔ ∃ k ∈ S, s ⊆ inliers k) ∧
      ∀ k ∈ S, s ⊆ inliers k →
        tupleSpan x s = L k ∧
          (Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers).filter
            (fun i ↦ x i ∈ tupleSpan x s) = inliers k := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hdep
    rw [isTupleLinearlyDependent_iff] at hdep
    have hex : ∃ k : Fin K, d + 1 ≤ (s ∩ inliers k).card := by
      by_contra hall
      push Not at hall
      exact hdep (hset.linearIndependent_of_forall_card_inter_le (by omega)
        fun k ↦ Nat.lt_succ_iff.mp (hall k))
    obtain ⟨k, hkcard⟩ := hex
    have hsub : s ⊆ inliers k := by
      have heq : s ∩ inliers k = s :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact heq ▸ Finset.inter_subset_right
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hkS : k ∈ S := by
      by_contra hkS
      have hiR := hsR hi₀
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion] at hiR
      exact hiR ⟨k, by simp [hkS], hsub hi₀⟩
    exact ⟨k, hkS, hsub⟩
  · rintro ⟨k, _, hsub⟩
    exact isTupleLinearlyDependent_of_subset_inliers hset hsub (by omega)
  · intro k hkS hsub
    have hspan : tupleSpan x s = L k := tupleSpan_eq_of_subset_inliers hset hsub hsd hdp
    exact ⟨hspan, filter_mem_tupleSpan_eq_inliers hset S hkS hspan⟩

/-- When `K - j + 1` active clusters remain (`1 ≤ j ≤ K`) and each cluster has `m` inliers of
dimension `d`, the remaining point set `R` has cardinality `n - (j - 1) * m` and the fraction
of linearly dependent `(d + 1)`-subsets of `R` equals `ransacClusteringStageProb n m d K j`. -/
theorem ransacClustering_stage_prob_eq {n p K d m j : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)}
    (hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ d) (fun _ ↦ m))
    [DecidablePred (IsTupleLinearlyDependent x)]
    (hdp : d + 1 ≤ p) (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (S : Finset (Fin K)) (hScard : S.card = K - j + 1) :
    let R := Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers
    R.card = n - (j - 1) * m ∧
      (((R.powersetCard (d + 1)).filter (IsTupleLinearlyDependent x)).card : ℝ) /
        ((R.powersetCard (d + 1)).card : ℝ) = ransacClusteringStageProb n m d K j := by
  classical
  intro R
  have hcomp_card : (Finset.univ \ S).card = j - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hScard]
    omega
  have hbi_card : (Finset.biUnion (Finset.univ \ S) inliers).card = (j - 1) * m := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ hset.pairwise_disjoint hab)]
    simp [hset.card_inliers, hcomp_card]
  have hRcard : R.card = n - (j - 1) * m := by
    dsimp [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hbi_card]
  refine ⟨hRcard, ?_⟩
  have hfilter_eq : (R.powersetCard (d + 1)).filter (IsTupleLinearlyDependent x) =
      S.biUnion (fun k ↦ (inliers k).powersetCard (d + 1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hsR, hsc⟩, hdep⟩
      obtain ⟨k, hkS, hsub⟩ := ((ransacClustering_stage_step hset hdp S hsR hsc).1).mp hdep
      exact ⟨k, hkS, hsub, hsc⟩
    · rintro ⟨k, hkS, hsub, hsc⟩
      have hsR : s ⊆ R := by
        intro i hi
        dsimp [R]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
        rintro ⟨r, hr, hir⟩
        have hrk : r ≠ k := fun h ↦ hr (h ▸ hkS)
        exact Finset.disjoint_left.mp (hset.pairwise_disjoint hrk) hir (hsub hi)
      exact ⟨⟨hsR, hsc⟩, ((ransacClustering_stage_step hset hdp S hsR hsc).1).mpr ⟨k, hkS, hsub⟩⟩
  have hvalid_card :
      ((R.powersetCard (d + 1)).filter (IsTupleLinearlyDependent x)).card =
        (K - j + 1) * m.choose (d + 1) := by
    rw [hfilter_eq, Finset.card_biUnion]
    · simp [Finset.card_powersetCard, hset.card_inliers, hScard]
    · intro a _ b _ hab
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hsa hsb
      rw [Finset.mem_powersetCard] at hsa hsb
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact Finset.disjoint_left.mp (hset.pairwise_disjoint hab) (hsa.1 hi₀) (hsb.1 hi₀)
  rw [hvalid_card, Finset.card_powersetCard, hRcard, ransacClusteringStageProb_def, Nat.cast_mul]

/-- At every stage `1 ≤ j ≤ K`, the stage success probability `p_j` dominates the single-subspace
RANSAC success probability `θ_1`, and hence `1 / p_j ≤ 1 / θ_1`. -/
theorem ransacRecoveryProb_le_ransacClusteringStageProb {n m d K j : ℕ}
    (hdm : d + 1 ≤ m) (hj1 : 1 ≤ j) (hjK : j ≤ K) (hKm : K * m ≤ n) :
    0 < ransacRecoveryProb n m d ∧
      ransacRecoveryProb n m d ≤ ransacClusteringStageProb n m d K j ∧
      1 / ransacClusteringStageProb n m d K j ≤ 1 / ransacRecoveryProb n m d := by
  have hjm : (j - 1) * m + m ≤ n := by
    calc
      (j - 1) * m + m = (j - 1 + 1) * m := by ring
      _ ≤ K * m := Nat.mul_le_mul_right m (by omega)
      _ ≤ n := hKm
  have hmn_stage : m ≤ n - (j - 1) * m := by omega
  have hm_pos : (0 : ℝ) < (m.choose (d + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdm)
  have hstage_den_pos : (0 : ℝ) < ((n - (j - 1) * m).choose (d + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (le_trans hdm hmn_stage))
  have hn_pos : (0 : ℝ) < (n.choose (d + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (le_trans hdm (le_trans hmn_stage (Nat.sub_le n _))))
  have hden_le : ((n - (j - 1) * m).choose (d + 1) : ℝ) ≤ (n.choose (d + 1) : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose (d + 1) (Nat.sub_le n _))
  have hK_ge : (1 : ℝ) ≤ ((K - j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ K - j + 1)
  have hθ1_pos : 0 < ransacRecoveryProb n m d := by
    rw [ransacRecoveryProb_def]
    exact div_pos hm_pos hn_pos
  have hprob_le : ransacRecoveryProb n m d ≤ ransacClusteringStageProb n m d K j := by
    rw [ransacRecoveryProb_def, ransacClusteringStageProb_def]
    calc
      (m.choose (d + 1) : ℝ) / (n.choose (d + 1) : ℝ)
        ≤ (m.choose (d + 1) : ℝ) / ((n - (j - 1) * m).choose (d + 1) : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hm_pos) hstage_den_pos hden_le
      _ = 1 * (m.choose (d + 1) : ℝ) / ((n - (j - 1) * m).choose (d + 1) : ℝ) := by ring
      _ ≤ ((K - j + 1 : ℕ) : ℝ) * (m.choose (d + 1) : ℝ) /
            ((n - (j - 1) * m).choose (d + 1) : ℝ) := by gcongr
  refine ⟨hθ1_pos, hprob_le, one_div_le_one_div_of_le hθ1_pos hprob_le⟩

/-- The sum of expected iteration counts `∑_{j=1}^K 1 / p_j` across all `K` stages of RANSAC
subspace clustering is bounded above by `K / θ_1`. -/
theorem ransacClustering_expected_iterations_le {n m d K : ℕ}
    (hdm : d + 1 ≤ m) (hKm : K * m ≤ n) :
    ∑ j ∈ Finset.Icc 1 K, (1 / ransacClusteringStageProb n m d K j) ≤
      (K : ℝ) / ransacRecoveryProb n m d := by
  calc
    ∑ j ∈ Finset.Icc 1 K, (1 / ransacClusteringStageProb n m d K j)
      ≤ ∑ _j ∈ Finset.Icc 1 K, (1 / ransacRecoveryProb n m d) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        exact (ransacRecoveryProb_le_ransacClusteringStageProb hdm hj.1 hj.2 hKm).2.2
    _ = ((Finset.Icc 1 K).card : ℝ) * (1 / ransacRecoveryProb n m d) := by simp
    _ = (K : ℝ) / ransacRecoveryProb n m d := by
        rw [Nat.card_Icc, Nat.add_sub_cancel K 1]
        ring

/-- The `K`-fold convolution power of the failure-count geometric distribution with parameter `θ₁`
equals the negative binomial distribution with parameters `(K, θ₁)`. -/
theorem geometricMeasure_convolutionPower_eq_negativeBinomialMeasure
    (θ₁ : unitInterval) (hθ₁ : θ₁ ≠ 0) (K : ℕ) :
    (ProbabilityTheory.geometricMeasure θ₁).convolutionPower K =
      TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (θ₁ : ℝ) := by
  have hθ₁_pos : 0 < (θ₁ : ℝ) := unitInterval.coe_pos.mpr (pos_iff_ne_zero.mpr hθ₁)
  induction K with
  | zero =>
    rw [Measure.convolutionPower_zero, Nat.cast_zero,
      TauCeti.Probability.negativeBinomialMeasure_zero hθ₁_pos θ₁.2.2]
  | succ K ih =>
    rw [Measure.convolutionPower_succ, ih,
      TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one θ₁ hθ₁,
      TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
        (Nat.cast_nonneg K) zero_le_one,
      Nat.cast_add, Nat.cast_one]

private theorem map_add_const_conv_map_add_const (μ ν : Measure ℕ) [SFinite ν]
    (a b : ℕ) :
    (μ.map (· + a)) ∗ (ν.map (· + b)) = (μ ∗ ν).map (· + (a + b)) := by
  have ha : Measurable (fun n : ℕ ↦ n + a) := measurable_add_const a
  have hb : Measurable (fun n : ℕ ↦ n + b) := measurable_add_const b
  have hab : Measurable (fun n : ℕ ↦ n + (a + b)) := measurable_add_const (a + b)
  rw [Measure.conv, Measure.conv, Measure.map_prod_map μ ν ha hb,
    Measure.map_map measurable_add (ha.prodMap hb),
    Measure.map_map hab measurable_add]
  congr 1
  ext ⟨x, y⟩
  dsimp
  omega

/-- The `K`-fold convolution power of the positive-integer-supported geometric measure
`posGeometricMeasure θ₁` is the `+ K` shift of `negativeBinomialMeasure K θ₁`. -/
theorem posGeometricMeasure_convolutionPower_eq_map_negativeBinomialMeasure
    (θ₁ : unitInterval) (hθ₁ : θ₁ ≠ 0) (K : ℕ) :
    (posGeometricMeasure θ₁).convolutionPower K =
      (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (θ₁ : ℝ)).map (· + K) := by
  have hshift : ∀ n : ℕ,
      (posGeometricMeasure θ₁).convolutionPower n =
        ((ProbabilityTheory.geometricMeasure θ₁).convolutionPower n).map (· + n) := by
    intro n
    induction n with
    | zero => simp [Measure.convolutionPower_zero]
    | succ n ih =>
      rw [Measure.convolutionPower_succ, ih, posGeometricMeasure_def,
        map_add_const_conv_map_add_const, Measure.convolutionPower_succ]
  rw [hshift K, geometricMeasure_convolutionPower_eq_negativeBinomialMeasure θ₁ hθ₁ K]

/-- Stochastic tail domination between positive-integer-supported geometric distributions:
whenever `θ₁ ≤ pⱼ`, the tail probability `{t | r ≤ t}` under `posGeometricMeasure pⱼ` is at
most that under `posGeometricMeasure θ₁`. -/
theorem posGeometricMeasure_tail_le {θ₁ pⱼ : unitInterval} (hθ₁ : θ₁ ≠ 0) (h : θ₁ ≤ pⱼ) (r : ℕ) :
    (posGeometricMeasure pⱼ).real {t | r ≤ t} ≤
      (posGeometricMeasure θ₁).real {t | r ≤ t} := by
  have hpⱼ : pⱼ ≠ 0 := by
    intro hp0
    apply hθ₁
    ext
    have hle : (θ₁ : ℝ) ≤ 0 := by
      have : (θ₁ : ℝ) ≤ (pⱼ : ℝ) := h
      simpa [hp0] using this
    exact le_antisymm hle θ₁.2.1
  have hclosed : ∀ (θ : unitInterval), θ ≠ 0 → ∀ k : ℕ,
      (posGeometricMeasure θ).real {t | k + 1 ≤ t} = (1 - (θ : ℝ)) ^ k := by
    intro θ hθ k
    have hmeas : MeasurableSet {t : ℕ | k + 1 ≤ t} :=
      measurableSet_le measurable_const measurable_id
    rw [posGeometricMeasure_def, Measure.real,
      Measure.map_apply (measurable_add_const 1) hmeas]
    have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' {t | k + 1 ≤ t} = {n | k ≤ n} := by
      ext n
      simp
    rw [hpre, ← Measure.real]
    have hcompl : ({n : ℕ | k ≤ n})ᶜ = (Finset.range k : Set ℕ) := by
      ext n
      simp
    have hmeask : MeasurableSet {n : ℕ | k ≤ n} :=
      measurableSet_le measurable_const measurable_id
    have hadd : (ProbabilityTheory.geometricMeasure θ).real {n | k ≤ n} +
        (ProbabilityTheory.geometricMeasure θ).real (Finset.range k) = 1 := by
      rw [← hcompl, measureReal_add_measureReal_compl hmeask, probReal_univ]
    have hrange : (Finset.range k : Set ℕ) = ⋃ i ∈ Finset.range k, ({i} : Set ℕ) := by
      ext n
      simp
    have hfin : (ProbabilityTheory.geometricMeasure θ).real (Finset.range k) =
        ∑ i ∈ Finset.range k, (ProbabilityTheory.geometricMeasure θ).real {i} := by
      rw [Measure.real, hrange,
        measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
          (fun i _ ↦ measurableSet_singleton i),
        ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
      rfl
    have hsum : ∑ i ∈ Finset.range k, (ProbabilityTheory.geometricMeasure θ).real {i} =
        1 - (1 - (θ : ℝ)) ^ k := by
      rw [Finset.sum_congr rfl (fun i _ ↦ ProbabilityTheory.geometricMeasure_real_singleton hθ i),
        ← Finset.sum_mul]
      have hgeom := geom_sum_mul (1 - (θ : ℝ)) k
      have hsub1 : (1 - (θ : ℝ)) - 1 = -(θ : ℝ) := by ring
      rw [hsub1] at hgeom
      linarith
    linarith
  cases r with
  | zero =>
    have huniv : {t : ℕ | 0 ≤ t} = Set.univ := by
      ext t
      simp
    rw [huniv, probReal_univ, probReal_univ]
  | succ k =>
    rw [hclosed pⱼ hpⱼ k, hclosed θ₁ hθ₁ k]
    have hcoe : (θ₁ : ℝ) ≤ (pⱼ : ℝ) := h
    exact pow_le_pow_left₀ (sub_nonneg.mpr pⱼ.2.2) (sub_le_sub_left hcoe 1) k

private lemma mul_choose_le_choose_mul (R m r : ℕ) (hr : 1 ≤ r) :
    R * m.choose r ≤ (R * m).choose r := by
  classical
  let B : Fin R → Finset (Fin R × Fin m) :=
    fun i ↦ Finset.univ.image (fun j : Fin m ↦ (i, j))
  have hBcard : ∀ i : Fin R, (B i).card = m := by
    intro i
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).2),
      Finset.card_univ, Fintype.card_fin]
  have hBdisj : Pairwise (Function.onFun Disjoint B) := by
    intro a b hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rcases Finset.mem_image.mp hxa with ⟨ja, -, rfl⟩
    rcases Finset.mem_image.mp hxb with ⟨jb, -, hEq⟩
    exact hab (Prod.mk.inj hEq).1.symm
  let F : Fin R → Finset (Finset (Fin R × Fin m)) := fun i ↦ (B i).powersetCard r
  have hFdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin R)) F := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro s hsa hsb
    rw [Finset.mem_powersetCard] at hsa hsb
    obtain ⟨x, hxs⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact Finset.disjoint_left.mp (hBdisj hab) (hsa.1 hxs) (hsb.1 hxs)
  have hsub : Finset.univ.biUnion F ⊆
      (Finset.univ : Finset (Fin R × Fin m)).powersetCard r := by
    intro s hs
    rcases Finset.mem_biUnion.mp hs with ⟨i, -, hsi⟩
    rw [Finset.mem_powersetCard] at hsi ⊢
    exact ⟨Finset.subset_univ s, hsi.2⟩
  have hcard_lhs : (Finset.univ.biUnion F).card = R * m.choose r := by
    rw [Finset.card_biUnion hFdisj]
    simp [F, Finset.card_powersetCard, hBcard]
  have hcard_rhs :
      ((Finset.univ : Finset (Fin R × Fin m)).powersetCard r).card = (R * m).choose r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  rw [← hcard_lhs, ← hcard_rhs]
  exact Finset.card_le_card hsub

/-- The stage-`j` success probability `ransacClusteringStageProb n m d K j` is nonnegative. -/
theorem ransacClusteringStageProb_nonneg (n m d K j : ℕ) :
    0 ≤ ransacClusteringStageProb n m d K j := by
  rw [ransacClusteringStageProb_def]
  positivity

/-- For every stage `1 ≤ j ≤ K` with `K * m ≤ n`, the stage success probability
`ransacClusteringStageProb n m d K j` is at most `1`. -/
theorem ransacClusteringStageProb_le_one {n m d K j : ℕ}
    (hj1 : 1 ≤ j) (hjK : j ≤ K) (hKm : K * m ≤ n) :
    ransacClusteringStageProb n m d K j ≤ 1 := by
  rw [ransacClusteringStageProb_def]
  have hRm : (K - j + 1) * m ≤ n - (j - 1) * m := by
    have hsum : (K - j + 1) * m + (j - 1) * m = K * m := by
      calc
        (K - j + 1) * m + (j - 1) * m = (K - j + 1 + (j - 1)) * m := by ring
        _ = K * m := by congr 1; omega
    omega
  have hnat : (K - j + 1) * m.choose (d + 1) ≤ (n - (j - 1) * m).choose (d + 1) :=
    (mul_choose_le_choose_mul (K - j + 1) m (d + 1) (Nat.succ_pos d)).trans
      (Nat.choose_le_choose (d + 1) hRm)
  have hreal : ((K - j + 1 : ℕ) : ℝ) * (m.choose (d + 1) : ℝ) ≤
      ((n - (j - 1) * m).choose (d + 1) : ℝ) := by
    exact_mod_cast hnat
  exact div_le_one_of_le₀ hreal (Nat.cast_nonneg _)

/-- Package `ransacClusteringStageProb n m d K j` as an element of `unitInterval` whenever
`1 ≤ j ≤ K` and `K * m ≤ n`. -/
def ransacClusteringStageProbUnit (n m d K j : ℕ)
    (hj1 : 1 ≤ j) (hjK : j ≤ K) (hKm : K * m ≤ n) : unitInterval :=
  ⟨ransacClusteringStageProb n m d K j,
    ransacClusteringStageProb_nonneg n m d K j,
    ransacClusteringStageProb_le_one hj1 hjK hKm⟩

/-- Coercion of `ransacClusteringStageProbUnit` to `ℝ`. -/
@[simp]
theorem coe_ransacClusteringStageProbUnit (n m d K j : ℕ)
    (hj1 : 1 ≤ j) (hjK : j ≤ K) (hKm : K * m ≤ n) :
    ((ransacClusteringStageProbUnit n m d K j hj1 hjK hKm : unitInterval) : ℝ) =
      ransacClusteringStageProb n m d K j := by
  unfold ransacClusteringStageProbUnit
  rfl

private lemma conv_tail_eq_lintegral (μ ρ : Measure ℕ) [SFinite μ] [SFinite ρ] (r : ℕ) :
    (μ ∗ ρ) {t | r ≤ t} = ∫⁻ y, μ {x | r - y ≤ x} ∂ρ := by
  have hmeas : MeasurableSet ({t : ℕ | r ≤ t}) := measurableSet_le measurable_const measurable_id
  rw [← lintegral_indicator_one hmeas, Measure.lintegral_conv (measurable_one.indicator hmeas)]
  have hswap :
      ∫⁻ x, ∫⁻ y, ({t : ℕ | r ≤ t}).indicator (1 : ℕ → ENNReal) (x + y) ∂ρ ∂μ =
        ∫⁻ y, ∫⁻ x, ({t : ℕ | r ≤ t}).indicator (1 : ℕ → ENNReal) (x + y) ∂μ ∂ρ :=
    lintegral_lintegral_swap
      ((measurable_one.indicator hmeas).comp measurable_add).aemeasurable
  rw [hswap]
  refine lintegral_congr fun y ↦ ?_
  have hmeas_y : MeasurableSet ({x : ℕ | r - y ≤ x}) :=
    measurableSet_le measurable_const measurable_id
  have hind : (fun x : ℕ ↦ ({t : ℕ | r ≤ t}).indicator (1 : ℕ → ENNReal) (x + y)) =
      ({x : ℕ | r - y ≤ x}).indicator (1 : ℕ → ENNReal) := by
    ext x
    by_cases hx : r - y ≤ x
    · have hxy : r ≤ x + y := Nat.sub_le_iff_le_add.mp hx
      simp [Set.indicator_of_mem, hxy]
    · have hxy : ¬ r ≤ x + y := fun h ↦ hx (Nat.sub_le_iff_le_add.mpr h)
      simp [Set.indicator_of_notMem, hxy]
  rw [hind, lintegral_indicator_one hmeas_y]

/-- Convolution on `ℕ` preserves stochastic tail domination: if `μ₁` is stochastically bounded
above by `ν₁` and `μ₂` is stochastically bounded above by `ν₂`, then `μ₁ ∗ μ₂` is stochastically
bounded above by `ν₁ ∗ ν₂`. -/
theorem conv_tail_le_of_tail_le {μ₁ μ₂ ν₁ ν₂ : Measure ℕ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h₁ : ∀ r : ℕ, μ₁.real {t | r ≤ t} ≤ ν₁.real {t | r ≤ t})
    (h₂ : ∀ r : ℕ, μ₂.real {t | r ≤ t} ≤ ν₂.real {t | r ≤ t}) (r : ℕ) :
    (μ₁ ∗ μ₂).real {t | r ≤ t} ≤ (ν₁ ∗ ν₂).real {t | r ≤ t} := by
  have h₁' : ∀ s : ℕ, μ₁ {t | s ≤ t} ≤ ν₁ {t | s ≤ t} := fun s ↦
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h₁ s)
  have h₂' : ∀ s : ℕ, μ₂ {t | s ≤ t} ≤ ν₂ {t | s ≤ t} := fun s ↦
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h₂ s)
  have hstep1 : (μ₁ ∗ μ₂) {t | r ≤ t} ≤ (ν₁ ∗ μ₂) {t | r ≤ t} := by
    rw [conv_tail_eq_lintegral μ₁ μ₂ r, conv_tail_eq_lintegral ν₁ μ₂ r]
    exact lintegral_mono fun y ↦ h₁' (r - y)
  have hstep2 : (ν₁ ∗ μ₂) {t | r ≤ t} ≤ (ν₁ ∗ ν₂) {t | r ≤ t} := by
    rw [Measure.conv_comm ν₁ μ₂, Measure.conv_comm ν₁ ν₂,
      conv_tail_eq_lintegral μ₂ ν₁ r, conv_tail_eq_lintegral ν₂ ν₁ r]
    exact lintegral_mono fun y ↦ h₂' (r - y)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hstep1.trans hstep2)

/-- Iterated additive convolution `μ 1 ∗ μ 2 ∗ ⋯ ∗ μ K` on `ℕ`, modeling the distribution of the
sum `I_1 + ⋯ + I_K` of `K` independent stage iteration counts (with `0`-fold convolution equal
to `Measure.dirac 0`). -/
def iteratedConv (μ : ℕ → Measure ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | k + 1 => iteratedConv μ k ∗ μ (k + 1)

/-- The `0`-fold iterated convolution is `Measure.dirac 0`. -/
@[simp]
theorem iteratedConv_zero (μ : ℕ → Measure ℕ) : iteratedConv μ 0 = Measure.dirac 0 := by
  unfold iteratedConv
  rfl

/-- Unfolding one step of `iteratedConv`. -/
@[simp]
theorem iteratedConv_succ (μ : ℕ → Measure ℕ) (k : ℕ) :
    iteratedConv μ (k + 1) = iteratedConv μ k ∗ μ (k + 1) := by
  conv_lhs => unfold iteratedConv

/-- Iterated convolution of finite measures on `ℕ` is finite. -/
instance isFiniteMeasure_iteratedConv (μ : ℕ → Measure ℕ) [∀ j, IsFiniteMeasure (μ j)] (K : ℕ) :
    IsFiniteMeasure (iteratedConv μ K) := by
  induction K with
  | zero => rw [iteratedConv_zero]; infer_instance
  | succ k ih => rw [iteratedConv_succ]; infer_instance

/-- Iterated convolution of probability measures on `ℕ` is a probability measure. -/
instance isProbabilityMeasure_iteratedConv (μ : ℕ → Measure ℕ)
    [∀ j, IsProbabilityMeasure (μ j)] (K : ℕ) :
    IsProbabilityMeasure (iteratedConv μ K) := by
  induction K with
  | zero => rw [iteratedConv_zero]; infer_instance
  | succ k ih => rw [iteratedConv_succ]; infer_instance

/-- Iterated convolution of a constant sequence of measures coincides with `convolutionPower`. -/
theorem iteratedConv_const (ν : Measure ℕ) (K : ℕ) :
    iteratedConv (fun _ ↦ ν) K = ν.convolutionPower K := by
  induction K with
  | zero => rw [iteratedConv_zero, Measure.convolutionPower_zero]
  | succ k ih => rw [iteratedConv_succ, Measure.convolutionPower_succ, ih]

/-- Iterated convolution preserves stagewise stochastic tail domination on `ℕ`. -/
theorem iteratedConv_tail_le {μ ν : ℕ → Measure ℕ}
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)] (K : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ K → ∀ r : ℕ, (μ j).real {t | r ≤ t} ≤ (ν j).real {t | r ≤ t})
    (r : ℕ) :
    (iteratedConv μ K).real {t | r ≤ t} ≤ (iteratedConv ν K).real {t | r ≤ t} := by
  induction K generalizing r with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iteratedConv_succ, iteratedConv_succ]
    refine conv_tail_le_of_tail_le ?_ (h (k + 1) (Nat.succ_pos k) le_rfl) r
    intro s
    exact ih (fun j hj1 hjk ↦ h j hj1 (Nat.le_succ_of_le hjk)) s

/-- Full `K`-fold stochastic domination for Proposition 3 (`paper-v5.tex:311-313`): under
`d + 1 ≤ m ≤ n` and `K * m ≤ n`, the convolution of the `K` independent stage distributions
`posGeometricMeasure (p j)` (with `p j = ransacClusteringStageProb n m d K j` for `1 ≤ j ≤ K`)
is stochastically bounded above by the `+ K` shift of `negativeBinomialMeasure K θ_1`. -/
theorem ransacClustering_totalIterations_tail_le {n m d K : ℕ}
    (hdm : d + 1 ≤ m) (hmn : m ≤ n) (hKm : K * m ≤ n)
    (θ₁ : unitInterval) (hθ₁ : (θ₁ : ℝ) = ransacRecoveryProb n m d)
    (p : ℕ → unitInterval)
    (hp : ∀ j, 1 ≤ j → j ≤ K → (p j : ℝ) = ransacClusteringStageProb n m d K j) (r : ℕ) :
    (iteratedConv (fun j ↦ posGeometricMeasure (p j)) K).real {t | r ≤ t} ≤
      ((TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (θ₁ : ℝ)).map (· + K)).real
        {t | r ≤ t} := by
  have hθ₁_ne : θ₁ ≠ 0 := by
    intro h0
    have hpos := ransacRecoveryProb_pos hdm hmn
    have hcoe : (θ₁ : ℝ) = 0 := congrArg Subtype.val h0
    linarith
  rw [← posGeometricMeasure_convolutionPower_eq_map_negativeBinomialMeasure θ₁ hθ₁_ne K,
    ← iteratedConv_const (posGeometricMeasure θ₁) K]
  refine iteratedConv_tail_le K (fun j hj1 hjK s ↦ ?_) r
  have hle : θ₁ ≤ p j := by
    change (θ₁ : ℝ) ≤ (p j : ℝ)
    rw [hθ₁, hp j hj1 hjK]
    exact (ransacRecoveryProb_le_ransacClusteringStageProb hdm hj1 hjK hKm).2.1
  exact posGeometricMeasure_tail_le hθ₁_ne hle s

private lemma map_fin_sum_eq_iteratedConv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : ℕ → Measure ℕ) :
    ∀ {K : ℕ} {I : Fin K → Ω → ℕ}, (∀ j, Measurable (I j)) → iIndepFun I P →
      (∀ j : Fin K, P.map (I j) = μ (j.val + 1)) →
      P.map (fun ω ↦ ∑ j : Fin K, I j ω) = iteratedConv μ K := by
  intro K
  induction K with
  | zero =>
    intro I _ _ _
    have hfun : (fun ω : Ω ↦ ∑ j : Fin 0, I j ω) = fun _ ↦ (0 : ℕ) := by
      ext ω
      simp
    rw [hfun, Measure.map_const, measure_univ, one_smul, iteratedConv_zero]
  | succ k ih =>
    intro I hmeas hindep hdist
    let I' : Fin k → Ω → ℕ := fun j ↦ I j.castSucc
    have hmeas' : ∀ j : Fin k, Measurable (I' j) := fun j ↦ hmeas j.castSucc
    have hindep' : iIndepFun I' P := hindep.precomp (Fin.castSucc_injective k)
    have hdist' : ∀ j : Fin k, P.map (I' j) = μ (j.val + 1) := fun j ↦ by
      simpa [I', Fin.val_castSucc] using hdist j.castSucc
    have hsum_eq : (fun ω ↦ ∑ j : Fin (k + 1), I j ω) =
        (fun ω ↦ ∑ j : Fin k, I' j ω) + I (Fin.last k) := by
      ext ω
      exact Fin.sum_univ_castSucc (fun j ↦ I j ω)
    let s : Finset (Fin (k + 1)) := Finset.univ.image Fin.castSucc
    have hlast_not_mem : Fin.last k ∉ s := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
      have hval := congrArg Fin.val hj
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      omega
    have hind_sum :
        IndepFun (fun ω ↦ ∑ j : Fin k, I' j ω) (I (Fin.last k)) P := by
      have h1 : IndepFun (∑ j ∈ s, I j) (I (Fin.last k)) P :=
        hindep.indepFun_finsetSum_of_notMem hmeas hlast_not_mem
      have h2 : (∑ j ∈ s, I j) = fun ω ↦ ∑ j : Fin k, I' j ω := by
        ext ω
        simp only [Finset.sum_apply, s]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)]
      rwa [h2] at h1
    have hmeas_sum : Measurable (fun ω ↦ ∑ j : Fin k, I' j ω) :=
      Finset.measurable_sum Finset.univ (fun j _ ↦ hmeas' j)
    rw [hsum_eq, hind_sum.map_add_eq_map_conv_map hmeas_sum (hmeas (Fin.last k)),
      ih hmeas' hindep' hdist', hdist (Fin.last k), Fin.val_last, iteratedConv_succ]

/-- Random-variable formulation of Proposition 3's `K`-fold stochastic domination
(`paper-v5.tex:311-313`): if `I : Fin K → Ω → ℕ` are independent random variables on `(Ω, P)`
with `I j` distributed as `posGeometricMeasure (p (j.val + 1))` where
`p j = ransacClusteringStageProb n m d K j`, then the total iteration count `∑ j : Fin K, I j`
is stochastically bounded above by the `+ K` shift of `negativeBinomialMeasure K θ_1`. -/
theorem ransacClustering_sum_iIndepFun_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n m d K : ℕ} (hdm : d + 1 ≤ m) (hmn : m ≤ n) (hKm : K * m ≤ n)
    (θ₁ : unitInterval) (hθ₁ : (θ₁ : ℝ) = ransacRecoveryProb n m d)
    (p : ℕ → unitInterval)
    (hp : ∀ j, 1 ≤ j → j ≤ K → (p j : ℝ) = ransacClusteringStageProb n m d K j)
    {I : Fin K → Ω → ℕ} (hmeas : ∀ j, Measurable (I j))
    (hindep : iIndepFun I P)
    (hdist : ∀ j : Fin K, P.map (I j) = posGeometricMeasure (p (j.val + 1))) (r : ℕ) :
    P.real {ω | r ≤ ∑ j : Fin K, I j ω} ≤
      ((TauCeti.Probability.negativeBinomialMeasure (K : ℝ) (θ₁ : ℝ)).map (· + K)).real
        {t | r ≤ t} := by
  have hmeas_sum : Measurable (fun ω ↦ ∑ j : Fin K, I j ω) :=
    Finset.measurable_sum Finset.univ (fun j _ ↦ hmeas j)
  have hmeas_tail : MeasurableSet ({t : ℕ | r ≤ t}) :=
    measurableSet_le measurable_const measurable_id
  have hpre : (fun ω ↦ ∑ j : Fin K, I j ω) ⁻¹' {t | r ≤ t} =
      {ω | r ≤ ∑ j : Fin K, I j ω} :=
    rfl
  have hmap_eq : P.real {ω | r ≤ ∑ j : Fin K, I j ω} =
      (iteratedConv (fun j ↦ posGeometricMeasure (p j)) K).real {t | r ≤ t} := by
    rw [← map_fin_sum_eq_iteratedConv (fun j ↦ posGeometricMeasure (p j)) hmeas hindep hdist,
      Measure.real, Measure.real, Measure.map_apply hmeas_sum hmeas_tail, hpre]
  rw [hmap_eq]
  exact ransacClustering_totalIterations_tail_le hdm hmn hKm θ₁ hθ₁ p hp r

/-! ### Section 3.2: Adapting the algorithm of Hardt and Moitra for subspace clustering -/

/-- When `p < n - ∑ k, m k` and each cluster has dimension `d k < p` and at least `d k + 1`
inliers, for any nonempty active cluster set `S`, the remaining point set `R` has strictly more
than `p` points and contains a linearly dependent `p`-subset. -/
theorem hardtMoitraClustering_exists_dependent_subset {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    (hd : ∀ k, d k + 1 ≤ p) (hm : ∀ k, d k + 1 ≤ m k) (hp : p < n - ∑ k : Fin K, m k)
    {S : Finset (Fin K)} (hS : S.Nonempty) :
    let R := Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers
    p < R.card ∧ ∃ s ⊆ R, s.card = p ∧ IsTupleLinearlyDependent x s := by
  classical
  intro R
  have hbi_le : (Finset.biUnion (Finset.univ \ S) inliers).card ≤ ∑ k : Fin K, m k := by
    calc
      (Finset.biUnion (Finset.univ \ S) inliers).card
        ≤ ∑ k ∈ Finset.univ \ S, (inliers k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.univ \ S, m k := by simp [hset.card_inliers]
      _ ≤ ∑ k : Fin K, m k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hRcard : p < R.card := by
    dsimp [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨hRcard, ?_⟩
  obtain ⟨k₀, hk₀S⟩ := hS
  have hk₀_sub : inliers k₀ ⊆ R := by
    intro i hi
    dsimp [R]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rintro ⟨r, hr, hir⟩
    have hrk : r ≠ k₀ := fun h ↦ hr (h ▸ hk₀S)
    exact Finset.disjoint_left.mp (hset.pairwise_disjoint hrk) hir hi
  obtain ⟨t₀, ht₀_sub, ht₀_card⟩ :=
    Finset.exists_subset_card_eq (s := inliers k₀) (n := d k₀ + 1)
      (by rw [hset.card_inliers]; exact hm k₀)
  have ht₀_R : t₀ ⊆ R := Finset.Subset.trans ht₀_sub hk₀_sub
  have ht₀_le_p : d k₀ + 1 ≤ p := hd k₀
  have hdiff_le : p - (d k₀ + 1) ≤ (R \ t₀).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ht₀_R, ht₀_card]
    omega
  obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq (s := R \ t₀) hdiff_le
  have hdisj : Disjoint t₀ u :=
    Finset.disjoint_left.mpr fun i hit hiu ↦ (Finset.mem_sdiff.mp (hu_sub hiu)).2 hit
  refine ⟨t₀ ∪ u,
    Finset.union_subset ht₀_R (Finset.Subset.trans hu_sub Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, ht₀_card, hu_card]
    omega
  · have hdep₀ := isTupleLinearlyDependent_of_subset_inliers hset ht₀_sub (by omega)
    rw [isTupleLinearlyDependent_iff] at hdep₀ ⊢
    intro hli
    apply hdep₀
    exact hli.comp (fun i : ↥t₀ ↦ (⟨i.1, Finset.mem_union_left u i.2⟩ : ↥(t₀ ∪ u)))
      fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)

/-- A `p`-subset `s` of remaining points `R` is linearly dependent iff it contains at least
`d k + 1` inliers from some active cluster `k ∈ S`. -/
theorem hardtMoitraClustering_dependent_iff {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    (S : Finset (Fin K)) {s : Finset (Fin n)}
    (hsR : s ⊆ Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers)
    (hsp : s.card = p) :
    IsTupleLinearlyDependent x s ↔ ∃ k ∈ S, d k + 1 ≤ (s ∩ inliers k).card := by
  classical
  constructor
  · intro hdep
    rw [isTupleLinearlyDependent_iff] at hdep
    have hex : ∃ k : Fin K, d k + 1 ≤ (s ∩ inliers k).card := by
      by_contra hall
      push Not at hall
      exact hdep (hset.linearIndependent_of_forall_card_inter_le (by omega)
        fun k ↦ Nat.lt_succ_iff.mp (hall k))
    obtain ⟨k, hk⟩ := hex
    have hkS : k ∈ S := by
      by_contra hkS
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ inliers k).card)
      rw [Finset.mem_inter] at hi₀
      have hiR := hsR hi₀.1
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion] at hiR
      exact hiR ⟨k, by simp [hkS], hi₀.2⟩
    exact ⟨k, hkS, hk⟩
  · rintro ⟨k, _, hk⟩
    have hdep_sub := isTupleLinearlyDependent_of_subset_inliers hset Finset.inter_subset_right hk
    rw [isTupleLinearlyDependent_iff] at hdep_sub ⊢
    intro hli
    apply hdep_sub
    exact hli.comp
      (fun i : ↥(s ∩ inliers k) ↦ (⟨i.1, (Finset.mem_inter.mp i.2).1⟩ : ↥s))
      fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)

/-- Every minimum-cardinality linearly dependent subset `t` of a tuple `s ⊆ R` (`s.card ≤ p`)
lies inside a single active cluster `inliers k` (`k ∈ S`), has cardinality `d k + 1`, spans
`L k`, and induces exact removal of `inliers k` from `R`. -/
theorem hardtMoitraClustering_minCard_exact {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    (S : Finset (Fin K)) {s t : Finset (Fin n)}
    [DecidablePred (fun i ↦ x i ∈ tupleSpan x t)]
    (hsR : s ⊆ Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers)
    (hsp : s.card ≤ p) (ht : IsMinCardDependentSubset x s t) :
    ∃ k ∈ S, t ⊆ inliers k ∧ t.card = d k + 1 ∧ tupleSpan x t = L k ∧
      (Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers).filter
        (fun i ↦ x i ∈ tupleSpan x t) = inliers k := by
  classical
  rw [isMinCardDependentSubset_iff] at ht
  obtain ⟨hts, htdep, htmin⟩ := ht
  have htR : t ⊆ Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers :=
    Finset.Subset.trans hts hsR
  have htp : t.card ≤ p := le_trans (Finset.card_le_card hts) hsp
  have hex : ∃ k : Fin K, d k + 1 ≤ (t ∩ inliers k).card := by
    by_contra hall
    push Not at hall
    rw [isTupleLinearlyDependent_iff] at htdep
    exact htdep (hset.linearIndependent_of_forall_card_inter_le htp
      fun k ↦ Nat.lt_succ_iff.mp (hall k))
  obtain ⟨k, hkcard⟩ := hex
  have hkS : k ∈ S := by
    by_contra hkS
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (t ∩ inliers k).card)
    rw [Finset.mem_inter] at hi₀
    have hiR := htR hi₀.1
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion] at hiR
    exact hiR ⟨k, by simp [hkS], hi₀.2⟩
  let t' := t ∩ inliers k
  have ht'dep : IsTupleLinearlyDependent x t' :=
    isTupleLinearlyDependent_of_subset_inliers hset Finset.inter_subset_right hkcard
  have ht_le_t' : t.card ≤ t'.card :=
    htmin t' (Finset.Subset.trans Finset.inter_subset_left hts) ht'dep
  have ht_eq_t' : t' = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left ht_le_t'
  have ht_sub : t ⊆ inliers k := ht_eq_t' ▸ Finset.inter_subset_right
  have ht_card_ge : d k + 1 ≤ t.card :=
    le_trans hkcard (Finset.card_le_card Finset.inter_subset_left)
  have ht_card : t.card = d k + 1 := by
    refine le_antisymm ?_ ht_card_ge
    obtain ⟨t'', ht''_sub, ht''_card⟩ := Finset.exists_subset_card_eq (s := t) ht_card_ge
    have ht''_dep : IsTupleLinearlyDependent x t'' :=
      isTupleLinearlyDependent_of_subset_inliers hset
        (Finset.Subset.trans ht''_sub ht_sub) (by omega)
    have hle := htmin t'' (Finset.Subset.trans ht''_sub hts) ht''_dep
    omega
  have hspan : tupleSpan x t = L k :=
    tupleSpan_eq_of_subset_inliers hset ht_sub ht_card (by omega)
  exact ⟨k, hkS, ht_sub, ht_card, hspan, filter_mem_tupleSpan_eq_inliers hset S hkS hspan⟩

/-- Necessity of minimum-cardinality extraction: the union of `d j + 1` inliers from cluster `j`
and `d k + 1` inliers from cluster `k` (`j ≠ k`, `d j + d k + 2 ≤ p`) has cardinality at most
`p` and is linearly dependent, yet spans the join `L j ⊔ L k`. -/
theorem hardtMoitraClustering_nonminimal_span_eq_sup {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    {j k : Fin K} (hjk : j ≠ k) (hp : d j + d k + 2 ≤ p)
    {t₁ t₂ : Finset (Fin n)} (ht₁ : t₁ ⊆ inliers j) (ht₁c : t₁.card = d j + 1)
    (ht₂ : t₂ ⊆ inliers k) (ht₂c : t₂.card = d k + 1) :
    (t₁ ∪ t₂).card ≤ p ∧ IsTupleLinearlyDependent x (t₁ ∪ t₂) ∧
      tupleSpan x (t₁ ∪ t₂) = L j ⊔ L k := by
  classical
  have hdisj : Disjoint t₁ t₂ :=
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      Finset.disjoint_left.mp (hset.pairwise_disjoint hjk) (ht₁ hi₁) (ht₂ hi₂)
  have hcard : (t₁ ∪ t₂).card ≤ p := by
    rw [Finset.card_union_of_disjoint hdisj, ht₁c, ht₂c]
    omega
  have hdep : IsTupleLinearlyDependent x (t₁ ∪ t₂) := by
    have hdep₁ := isTupleLinearlyDependent_of_subset_inliers hset ht₁ (by omega)
    rw [isTupleLinearlyDependent_iff] at hdep₁ ⊢
    intro hli
    apply hdep₁
    exact hli.comp (fun i : ↥t₁ ↦ (⟨i.1, Finset.mem_union_left t₂ i.2⟩ : ↥(t₁ ∪ t₂)))
      fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)
  have hunion : tupleSpan x (t₁ ∪ t₂) = tupleSpan x t₁ ⊔ tupleSpan x t₂ := by
    rw [tupleSpan_def, tupleSpan_def, tupleSpan_def, Finset.coe_union, Set.image_union,
      Submodule.span_union]
  exact ⟨hcard, hdep, hunion.trans (by
    rw [tupleSpan_eq_of_subset_inliers hset ht₁ ht₁c (by omega),
      tupleSpan_eq_of_subset_inliers hset ht₂ ht₂c (by omega)])⟩

/-- When `L j` and `L k` are distinct subspaces of equal dimension `d` (`2 * d + 2 ≤ p`), the
non-minimal dependent subset `t₁ ∪ t₂` does not span `L r` for any cluster `r : Fin K`. -/
theorem hardtMoitraClustering_nonminimal_span_ne {n p K d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ d) m)
    {j k : Fin K} (hjk : j ≠ k) (hL : L j ≠ L k) (hp : 2 * d + 2 ≤ p)
    {t₁ t₂ : Finset (Fin n)} (ht₁ : t₁ ⊆ inliers j) (ht₁c : t₁.card = d + 1)
    (ht₂ : t₂ ⊆ inliers k) (ht₂c : t₂.card = d + 1) :
    (t₁ ∪ t₂).card ≤ p ∧ IsTupleLinearlyDependent x (t₁ ∪ t₂) ∧
      ∀ r : Fin K, tupleSpan x (t₁ ∪ t₂) ≠ L r := by
  classical
  obtain ⟨hcard, hdep, hsup⟩ :=
    hardtMoitraClustering_nonminimal_span_eq_sup hset hjk (by omega) ht₁ ht₁c ht₂ ht₂c
  refine ⟨hcard, hdep, fun r hr ↦ hL ?_⟩
  rw [hsup] at hr
  have hLj : L j = L r :=
    Submodule.eq_of_le_of_finrank_eq (hr ▸ le_sup_left)
      (by rw [hset.finrank_eq j, hset.finrank_eq r])
  have hLk : L k = L r :=
    Submodule.eq_of_le_of_finrank_eq (hr ▸ le_sup_right)
      (by rw [hset.finrank_eq k, hset.finrank_eq r])
  exact hLj.trans hLk.symm

/-- At any stage with nonempty active cluster set `S` and remaining points `R`, if `p < R.card`
and some active cluster `k ∈ S` satisfies `1 ≤ d k < p` and `d k / p ≤ m k / n`, then the
fraction of `p`-subsets of `R` that are linearly dependent is at least `1 / (2 * p ^ 2 * n)`. -/
theorem hardtMoitraClustering_stage_prob_ge {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    {S : Finset (Fin K)} {k₀ : Fin K} (hk₀S : k₀ ∈ S)
    (hd1 : 1 ≤ d k₀) (hdp : d k₀ < p)
    (hpR : p < (Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers).card)
    (hratio : (d k₀ : ℝ) / (p : ℝ) ≤ (m k₀ : ℝ) / (n : ℝ))
    [DecidablePred (IsTupleLinearlyDependent x)] :
    let R := Finset.univ \ Finset.biUnion (Finset.univ \ S) inliers
    1 / (2 * (p : ℝ) ^ 2 * (n : ℝ)) ≤
      (((R.powersetCard p).filter (IsTupleLinearlyDependent x)).card : ℝ) /
        ((R.powersetCard p).card : ℝ) := by
  classical
  intro R
  have hk₀_sub : inliers k₀ ⊆ R := by
    intro i hi
    dsimp [R]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rintro ⟨r, hr, hir⟩
    have hrk : r ≠ k₀ := fun h ↦ hr (h ▸ hk₀S)
    exact Finset.disjoint_left.mp (hset.pairwise_disjoint hrk) hir hi
  have hm_le_R : m k₀ ≤ R.card := by
    rw [← hset.card_inliers k₀]
    exact Finset.card_le_card hk₀_sub
  have hR_le_n : R.card ≤ n := by
    calc R.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card Finset.sdiff_subset
      _ = n := Fintype.card_fin n
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (lt_trans (by omega) hpR)
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (lt_trans (by omega) hpR) hR_le_n)
  have hratio_R : (d k₀ : ℝ) / (p : ℝ) ≤ (m k₀ : ℝ) / (R.card : ℝ) :=
    hratio.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR_pos (Nat.cast_le.mpr hR_le_n))
  have hhm := (hardtMoitraRecoveryProb_ge_inv_two_mul_sq_mul (n := R.card) (m := m k₀)
    (p := p) (d := d k₀) hpR hd1 hdp hm_le_R hratio_R).1
  have hsub_single : (R.powersetCard p).filter (fun s ↦ d k₀ + 1 ≤ (s ∩ inliers k₀).card) ⊆
      (R.powersetCard p).filter (IsTupleLinearlyDependent x) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨hs.1, ?_⟩
    rw [Finset.mem_powersetCard] at hs
    exact (hardtMoitraClustering_dependent_iff hset S hs.1.1 hs.1.2).mpr ⟨k₀, hk₀S, hs.2⟩
  have hcount_single :
      ((R.powersetCard p).filter (fun s ↦ d k₀ + 1 ≤ (s ∩ inliers k₀).card)).card =
        ∑ j ∈ Finset.Icc (d k₀ + 1) p, (m k₀).choose j * (R.card - m k₀).choose (p - j) := by
    have hfilter_eq : (R.powersetCard p).filter (fun s ↦ d k₀ + 1 ≤ (s ∩ inliers k₀).card) =
        (R.powersetCard p).filter (fun s ↦ (s ∩ inliers k₀).card ∈ Finset.Icc (d k₀ + 1) p) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hsR, hsp⟩, hlo⟩ ↦ ⟨⟨hsR, hsp⟩, hlo, ?_⟩,
        fun ⟨hs, hlo, _⟩ ↦ ⟨hs, hlo⟩⟩
      exact (Finset.card_le_card Finset.inter_subset_left).trans hsp.le
    rw [hfilter_eq, ← Finset.sum_card_fiberwise_eq_card_filter (R.powersetCard p)
      (Finset.Icc (d k₀ + 1) p) (fun s ↦ (s ∩ inliers k₀).card)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.card_filter_powersetCard_card_inter R (inliers k₀) (Finset.mem_Icc.mp hj).2,
      Finset.inter_eq_right.mpr hk₀_sub, hset.card_inliers k₀,
      Finset.card_sdiff_of_subset hk₀_sub, hset.card_inliers k₀]
  have hprob_single :
      (((R.powersetCard p).filter (fun s ↦ d k₀ + 1 ≤ (s ∩ inliers k₀).card)).card : ℝ) /
        ((R.powersetCard p).card : ℝ) = hardtMoitraRecoveryProb R.card (m k₀) p (d k₀) := by
    rw [hardtMoitraRecoveryProb_eq_sum hm_le_R hpR.le, hcount_single, Finset.card_powersetCard]
    push_cast
    rfl
  have hprob_mono : hardtMoitraRecoveryProb R.card (m k₀) p (d k₀) ≤
      (((R.powersetCard p).filter (IsTupleLinearlyDependent x)).card : ℝ) /
        ((R.powersetCard p).card : ℝ) := by
    rw [← hprob_single]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_single))
      (Nat.cast_nonneg _)
  have hden_le : 2 * (p : ℝ) ^ 2 * (R.card : ℝ) ≤ 2 * (p : ℝ) ^ 2 * (n : ℝ) := by
    have : (R.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hR_le_n
    gcongr
  have hinv_le : 1 / (2 * (p : ℝ) ^ 2 * (n : ℝ)) ≤ 1 / (2 * (p : ℝ) ^ 2 * (R.card : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hden_le
  exact hinv_le.trans (hhm.trans hprob_mono)

/-- Upper bound `2 * K * p ^ 2 * n` on the total expected number of iterations for Hardt–Moitra
subspace clustering (`paper-v5.tex:327`) when `n - ∑ k, m k > p`, `1 ≤ d k < p`, and
`d k / p ≤ m k / n` across a `K`-stage elimination chain `S : Fin K → Finset (Fin K)`. -/
theorem hardtMoitraClustering_expected_iterations_le {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers d m)
    (hd1 : ∀ k, 1 ≤ d k) (hdp : ∀ k, d k < p)
    (hp : p < n - ∑ k : Fin K, m k)
    (hratio : ∀ k, (d k : ℝ) / (p : ℝ) ≤ (m k : ℝ) / (n : ℝ))
    (S : Fin K → Finset (Fin K)) (hS_nonempty : ∀ j : Fin K, (S j).Nonempty)
    [DecidablePred (IsTupleLinearlyDependent x)] :
    ∑ j : Fin K,
      1 / ((((Finset.univ \ Finset.biUnion (Finset.univ \ S j) inliers).powersetCard p).filter
        (IsTupleLinearlyDependent x)).card : ℝ) *
        (((Finset.univ \ Finset.biUnion (Finset.univ \ S j) inliers).powersetCard p).card : ℝ) ≤
      2 * (K : ℝ) * (p : ℝ) ^ 2 * (n : ℝ) := by
  have hstage : ∀ j : Fin K,
      1 / ((((Finset.univ \ Finset.biUnion (Finset.univ \ S j) inliers).powersetCard p).filter
          (IsTupleLinearlyDependent x)).card : ℝ) *
          (((Finset.univ \ Finset.biUnion (Finset.univ \ S j) inliers).powersetCard p).card : ℝ) ≤
        2 * (p : ℝ) ^ 2 * (n : ℝ) := by
    intro j
    obtain ⟨k₀, hk₀⟩ := hS_nonempty j
    let R := Finset.univ \ Finset.biUnion (Finset.univ \ S j) inliers
    have hbi_le : (Finset.biUnion (Finset.univ \ S j) inliers).card ≤ ∑ k : Fin K, m k := by
      calc (Finset.biUnion (Finset.univ \ S j) inliers).card
          ≤ ∑ k ∈ Finset.univ \ S j, (inliers k).card := Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.univ \ S j, m k := by simp [hset.card_inliers]
        _ ≤ ∑ k : Fin K, m k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hpR : p < R.card := by
      dsimp [R]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hprob := hardtMoitraClustering_stage_prob_ge hset hk₀ (hd1 k₀) (hdp k₀) hpR (hratio k₀)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (hd1 k₀) (hdp k₀).le)
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (lt_trans (hd1 k₀) (hdp k₀)) (by omega))
    have hden_pos : 0 < 1 / (2 * (p : ℝ) ^ 2 * (n : ℝ)) := by positivity
    have hrew : 1 / (((R.powersetCard p).filter (IsTupleLinearlyDependent x)).card : ℝ) *
          ((R.powersetCard p).card : ℝ) =
        1 / ((((R.powersetCard p).filter (IsTupleLinearlyDependent x)).card : ℝ) /
          ((R.powersetCard p).card : ℝ)) := by
      rw [one_div_div, one_div_mul_eq_div]
    rw [show Finset.univ \ Finset.biUnion (Finset.univ \ S j) inliers = R by rfl, hrew]
    have hinv := one_div_le_one_div_of_le hden_pos hprob
    rwa [one_div_one_div] at hinv
  calc ∑ j : Fin K, _
      ≤ ∑ _j : Fin K, (2 * (p : ℝ) ^ 2 * (n : ℝ)) := Finset.sum_le_sum fun j _ ↦ hstage j
    _ = 2 * (K : ℝ) * (p : ℝ) ^ 2 * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Section 3.3: The algorithm of Chen and Lerman -/

/-- The Spectral Curvature Clustering similarity matrix `sccSimilarity A x tuples` is
symmetric. -/
theorem sccSimilarity_symm {n p d c : ℕ}
    (A : (Fin (d + 1) → EuclideanSpace ℝ (Fin p)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (tuples : Fin c → Fin d → EuclideanSpace ℝ (Fin p)) (i j : Fin n) :
    sccSimilarity A x tuples i j = sccSimilarity A x tuples j i := by
  simp only [sccSimilarity_apply]
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- When the affinity function `A` is nonnegative, every entry of `sccSimilarity A x tuples`
is nonnegative. -/
theorem sccSimilarity_nonneg {n p d c : ℕ}
    {A : (Fin (d + 1) → EuclideanSpace ℝ (Fin p)) → ℝ}
    (hA : ∀ v, 0 ≤ A v)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (tuples : Fin c → Fin d → EuclideanSpace ℝ (Fin p)) (i j : Fin n) :
    0 ≤ sccSimilarity A x tuples i j := by
  simp only [sccSimilarity_apply]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hA _) (hA _)

/-- The Spectral Curvature Clustering similarity matrix `sccSimilarity A x tuples` is
positive semidefinite for any affinity function `A`. -/
theorem sccSimilarity_posSemidef {n p d c : ℕ}
    (A : (Fin (d + 1) → EuclideanSpace ℝ (Fin p)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (tuples : Fin c → Fin d → EuclideanSpace ℝ (Fin p)) (u : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * sccSimilarity A x tuples i j * u j := by
  simp only [sccSimilarity_apply, Finset.mul_sum, Finset.sum_mul]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin c,
      u i * (A (Fin.cons (x i) (tuples s)) * A (Fin.cons (x j) (tuples s))) * u j =
      ∑ s : Fin c, ∑ i : Fin n, ∑ j : Fin n,
        u i * (A (Fin.cons (x i) (tuples s)) * A (Fin.cons (x j) (tuples s))) * u j :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  have hsq : ∑ i : Fin n, ∑ j : Fin n,
      u i * (A (Fin.cons (x i) (tuples s)) * A (Fin.cons (x j) (tuples s))) * u j =
      (∑ i : Fin n, u i * A (Fin.cons (x i) (tuples s))) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

/-- Under the noiseless affinity `noiselessSccAffinity d p`, the `(i, j)` entry of the
similarity matrix equals the number of sampled `d`-tuples `tuples s` such that both
`Fin.cons (x i) (tuples s)` and `Fin.cons (x j) (tuples s)` are linearly dependent. -/
theorem noiselessSccSimilarity_eq_card {n p d c : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (tuples : Fin c → Fin d → EuclideanSpace ℝ (Fin p)) (i j : Fin n)
    [DecidablePred (fun s : Fin c ↦
      ¬ LinearIndependent ℝ (Fin.cons (x i) (tuples s)) ∧
        ¬ LinearIndependent ℝ (Fin.cons (x j) (tuples s)))] :
    sccSimilarity (noiselessSccAffinity d p) x tuples i j =
      ((Finset.univ.filter (fun s : Fin c ↦
        ¬ LinearIndependent ℝ (Fin.cons (x i) (tuples s)) ∧
          ¬ LinearIndependent ℝ (Fin.cons (x j) (tuples s)))).card : ℝ) := by
  classical
  rw [sccSimilarity_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hi : LinearIndependent ℝ (Fin.cons (x i) (tuples s))
  · simp [hi]
  · by_cases hj : LinearIndependent ℝ (Fin.cons (x j) (tuples s))
    · simp [hi, hj]
    · simp [hi, hj]

private theorem noiselessScc_not_linearIndependent_mem_inliers {n p K d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ d) m)
    (hdp : d + 1 ≤ p) {idx : Fin d → Fin n} (hinj : Function.Injective idx)
    {i : Fin n} (hi_ns : i ∉ Set.range idx)
    (hdep : ¬ LinearIndependent ℝ (Fin.cons (x i) (fun r ↦ x (idx r)))) :
    ∃ k : Fin K, i ∈ inliers k ∧ ∀ r : Fin d, idx r ∈ inliers k := by
  classical
  let u : Fin (d + 1) → Fin n := Fin.cons i idx
  have hu_inj : Function.Injective u := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ r => exact False.elim (hi_ns ⟨r, by simpa [u] using hab.symm⟩)
    | succ r₁ =>
      induction b using Fin.cases with
      | zero => exact False.elim (hi_ns ⟨r₁, by simpa [u] using hab⟩)
      | succ r₂ => exact congrArg Fin.succ (hinj (by simpa [u] using hab))
  let S_u : Finset (Fin n) := Finset.univ.image u
  have hScard : S_u.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hSdep : ¬ LinearIndependent ℝ (fun a : S_u ↦ x a) := by
    intro hli
    apply hdep
    have hcomp : LinearIndependent ℝ (fun a : Fin (d + 1) ↦
        x (⟨u a, Finset.mem_image_of_mem u (Finset.mem_univ a)⟩ : S_u)) :=
      hli.comp (fun a ↦ ⟨u a, Finset.mem_image_of_mem u (Finset.mem_univ a)⟩)
        fun a b hab ↦ hu_inj (Subtype.mk.inj hab)
    have hfun : (fun a : Fin (d + 1) ↦
        x (⟨u a, Finset.mem_image_of_mem u (Finset.mem_univ a)⟩ : S_u)) =
        Fin.cons (x i) (fun r ↦ x (idx r)) := by
      ext a
      induction a using Fin.cases <;> simp [u]
    rwa [hfun] at hcomp
  have hex : ∃ k : Fin K, d + 1 ≤ (S_u ∩ inliers k).card := by
    by_contra hall
    push Not at hall
    exact hSdep (hset.linearIndependent_of_forall_card_inter_le (by omega)
      fun k ↦ Nat.lt_succ_iff.mp (hall k))
  obtain ⟨k, hkcard⟩ := hex
  have hsub : S_u ⊆ inliers k := by
    have heq : S_u ∩ inliers k = S_u :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact heq ▸ Finset.inter_subset_right
  refine ⟨k, hsub (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩), fun r ↦ ?_⟩
  exact hsub (Finset.mem_image.mpr ⟨r.succ, Finset.mem_univ r.succ, rfl⟩)

private theorem noiselessScc_cluster_of_not_linearIndependent {n p K d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ d) m)
    (hdp : d + 1 ≤ p) {idx : Fin d → Fin n} (hinj : Function.Injective idx)
    {k : Fin K} {i : Fin n} (hi : i ∈ inliers k) (hi_ns : i ∉ Set.range idx)
    (hdep : ¬ LinearIndependent ℝ (Fin.cons (x i) (fun r ↦ x (idx r)))) :
    ∀ r : Fin d, idx r ∈ inliers k := by
  obtain ⟨k', hik', hall_k'⟩ :=
    noiselessScc_not_linearIndependent_mem_inliers hset hdp hinj hi_ns hdep
  have hkk' : k = k' := by
    by_contra hne
    exact Finset.disjoint_left.mp (hset.pairwise_disjoint hne) hi hik'
  subst hkk'
  exact hall_k'

/-- In the noiseless setting, every outlier `i` (`∀ k, i ∉ inliers k`) that is distinct from
the sampled `d`-tuples has an identically zero row and column in the similarity matrix. -/
theorem noiselessSccSimilarity_outlier_eq_zero {n p K d c : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ d) m)
    (hdp : d + 1 ≤ p) {idx : Fin c → Fin d → Fin n}
    (hinj : ∀ s, Function.Injective (idx s))
    {i : Fin n} (hi_out : ∀ k, i ∉ inliers k)
    (hi_ns : ∀ s, i ∉ Set.range (idx s)) (j : Fin n) :
    sccSimilarity (noiselessSccAffinity d p) x (fun s r ↦ x (idx s r)) i j = 0 := by
  rw [sccSimilarity_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hli : LinearIndependent ℝ (Fin.cons (x i) (fun r ↦ x (idx s r))) := by
    by_contra hdep
    obtain ⟨k, hik, _⟩ :=
      noiselessScc_not_linearIndependent_mem_inliers hset hdp (hinj s) (hi_ns s) hdep
    exact hi_out k hik
  simp [hli]

/-- Block-diagonal structure in the noiseless setting: if `i ∈ inliers k` and `j ∈ inliers l`
belong to distinct clusters `k ≠ l` (and at least one of `i, j` is not repeated inside each
sampled `d`-tuple), then their similarity `W_{ij}` vanishes. -/
theorem noiselessSccSimilarity_block_diagonal {n p K d c : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ d) m)
    (hd : 1 ≤ d) (hdp : d + 1 ≤ p) {idx : Fin c → Fin d → Fin n}
    (hinj : ∀ s, Function.Injective (idx s))
    {k l : Fin K} (hkl : k ≠ l) {i j : Fin n} (hi : i ∈ inliers k) (hj : j ∈ inliers l)
    (hsep : ∀ s, i ∉ Set.range (idx s) ∨ j ∉ Set.range (idx s)) :
    sccSimilarity (noiselessSccAffinity d p) x (fun s r ↦ x (idx s r)) i j = 0 := by
  rw [sccSimilarity_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  let r₀ : Fin d := ⟨0, by omega⟩
  have hvanish : ∀ {k₁ k₂ : Fin K} {u v : Fin n},
      k₁ ≠ k₂ → u ∈ inliers k₁ → v ∈ inliers k₂ → u ∉ Set.range (idx s) →
      noiselessSccAffinity d p (Fin.cons (x u) (fun r ↦ x (idx s r))) *
        noiselessSccAffinity d p (Fin.cons (x v) (fun r ↦ x (idx s r))) = 0 := by
    intro k₁ k₂ u v hk₁₂ hu hv hu_ns
    by_cases hlu : LinearIndependent ℝ (Fin.cons (x u) (fun r ↦ x (idx s r)))
    · simp [hlu]
    · have hall_k₁ :=
        noiselessScc_cluster_of_not_linearIndependent hset hdp (hinj s) hu hu_ns hlu
      have hv_ns : v ∉ Set.range (idx s) := by
        rintro ⟨r, rfl⟩
        exact Finset.disjoint_left.mp (hset.pairwise_disjoint hk₁₂) (hall_k₁ r) hv
      have hlv : LinearIndependent ℝ (Fin.cons (x v) (fun r ↦ x (idx s r))) := by
        by_contra hdepv
        have hall_k₂ :=
          noiselessScc_cluster_of_not_linearIndependent hset hdp (hinj s) hv hv_ns hdepv
        exact Finset.disjoint_left.mp (hset.pairwise_disjoint hk₁₂) (hall_k₁ r₀) (hall_k₂ r₀)
      simp [hlv]
  rcases hsep s with hi_ns | hj_ns
  · exact hvanish hkl hi hj hi_ns
  · rw [mul_comm]
    exact hvanish hkl.symm hj hi hj_ns

/-- Exact intra-cluster count in the noiseless setting: for `i, j ∈ inliers k` in the same
cluster `k` with `i` distinct from the sampled `d`-tuples, `W_{ij}` equals the number of
sampled `d`-tuples whose points all lie in `inliers k`. -/
theorem noiselessSccSimilarity_intra_cluster_eq_card {n p K d c : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {m : Fin K → ℕ}
    (hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ d) m)
    (hdp : d + 1 ≤ p) {idx : Fin c → Fin d → Fin n}
    (hinj : ∀ s, Function.Injective (idx s))
    {k : Fin K} {i j : Fin n} (hi : i ∈ inliers k) (hj : j ∈ inliers k)
    (hi_ns : ∀ s, i ∉ Set.range (idx s))
    [DecidablePred (fun s : Fin c ↦ ∀ r : Fin d, idx s r ∈ inliers k)] :
    sccSimilarity (noiselessSccAffinity d p) x (fun s r ↦ x (idx s r)) i j =
      ((Finset.univ.filter (fun s : Fin c ↦ ∀ r : Fin d, idx s r ∈ inliers k)).card : ℝ) := by
  classical
  rw [noiselessSccSimilarity_eq_card]
  norm_cast
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hdepi, _⟩
    exact noiselessScc_cluster_of_not_linearIndependent hset hdp (hinj s) hi (hi_ns s) hdepi
  · intro hall
    have hnot_li : ∀ {u : Fin n}, u ∈ inliers k →
        ¬ LinearIndependent ℝ (Fin.cons (x u) (fun r ↦ x (idx s r))) := by
      intro u hu hli
      have hle : Submodule.span ℝ
          (Set.range (Fin.cons (x u) (fun r ↦ x (idx s r)))) ≤ L k := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨r, rfl⟩
        · simpa using (hset.mem_inliers_iff k u).mp hu
        · simpa using (hset.mem_inliers_iff k (idx s r)).mp (hall r)
      have hfin : Module.finrank ℝ
          (Submodule.span ℝ (Set.range (Fin.cons (x u) (fun r ↦ x (idx s r))))) ≤ d := by
        calc
          Module.finrank ℝ
              (Submodule.span ℝ (Set.range (Fin.cons (x u) (fun r ↦ x (idx s r)))))
            ≤ Module.finrank ℝ (L k) := Submodule.finrank_mono hle
          _ = d := hset.finrank_eq k
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hfin
      omega
    exact ⟨hnot_li hi, hnot_li hj⟩

end Papers.arxiv_1711_11220
