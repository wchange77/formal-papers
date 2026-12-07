module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipe Miguel Gonçalves de Almeida, CJ
   Carey, Hendrik Fichtenberger, Jonathan Halcrow, Silvio Lattanzi, André Linhares, Tao Meng,
   Ashkan Norouzi-Fard, Nikos Parotsidis, Bryan Perozzi, David Simcha, "Large-Scale Graph
   Building in Dynamic Environments: Low Latency and High Quality", arXiv:2507.10139,
   https://arxiv.org/abs/2507.10139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.NearNeighbor.LSH
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2507_10139.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems for Dynamic Grale Using ScaNN (`arXiv:2507.10139`)

This module proves the mathematical results from Sections 2 and 4 of
*Large-Scale Graph Building in Dynamic Environments: Low Latency and High Quality*
(`arXiv:2507.10139`):

- **Section 2 (`main.tex:289–308`)**: Bridge `sparseDot_eq_dotProduct` to `Matrix.dotProduct`,
  existence of $k$-nearest neighbor sets `exists_isKNearestNeighbors`, and exact equivalence
  between negative-distance retrieval and negative threshold retrieval
  (`scannNegDistNeighbors_eq_iUnion_threshold`, `exists_threshold_eq_scannNegDistNeighbors`).
- **Lemma 4.1 (`\label{lemma:same-output}`, `main.tex:458–464`)**:
  `embeddingDist_indicatorEmbedding`, `lemma_same_output`, `lemma_same_output_graph`,
  `lemma_same_output_neighborSet`, and `lemma_same_output_scored`.
- **Positive-weight generalization (`main.tex:467`)**: `same_output_of_positiveBucketSupport`,
  `same_output_graph_of_positiveBucketSupport`, and `same_output_weightedEmbedding`.
- **LSH candidate bridge (`main.tex:382–384`)**: Equivalence between Grale/Dynamic GUS
  neighborhoods under $L$-table LSH buckets and `Cslib.DataStructure.NearNeighbor.candidates`.
- **Filtering & IDF (`main.tex:472–494, 526`)**: Positivity and strict antitonicity of IDF weights
  (`idfWeight_pos_iff`, `idfWeight_strictAnti`), exact neighborhood equivalence under filtered IDF
  with threshold `θ < 1` (`same_output_filtered_idf`), unfiltered IDF equivalence on non-universal
  buckets (`same_output_unfiltered_idf`), sharpness counterexample for universal buckets
  (`idf_universal_bucket_counterexample`), and truncated IDF equivalence
  (`same_output_truncated_idf`).
- **Worked examples & non-vacuity (`main.tex:385–397`, `main.tex:423–452`)**: Verification of the
  paper's 3-point Grale example and Table 1 sparse embedding example, plus unconditional
  non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2507_10139

section PreliminariesResults

variable {α : Type*} {β : Type*}

/-- On a finite dimension index type, `sparseDot` coincides with Mathlib's `Matrix.dotProduct`. -/
theorem sparseDot_eq_dotProduct [Fintype β] (u v : β →₀ ℝ) :
    sparseDot u v = (u : β → ℝ) ⬝ᵥ (v : β → ℝ) := by
  classical
  rw [sparseDot_eq_sum_of_inter_subset u v (Finset.subset_univ _)]
  rfl

/-- For any finite dataset `P` and `k ≤ P.card`, a ScaNN $k$-nearest neighbor set `X ⊆ P` exists
(`main.tex:297–302`). -/
theorem exists_isKNearestNeighbors (M : α → β →₀ ℝ) (P : Finset α) (p₀ : α)
    {k : ℕ} (hk : k ≤ P.card) :
    ∃ X : Finset α, IsKNearestNeighbors M (P : Set α) p₀ k X := by
  classical
  induction k with
  | zero =>
    refine ⟨∅, (isKNearestNeighbors_iff M (P : Set α) p₀ 0 ∅).mpr ?_⟩
    simp
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih (Nat.le_of_succ_le hk)
    rw [isKNearestNeighbors_iff] at hX
    obtain ⟨hXsub, hXcard, hXord⟩ := hX
    have hXsub' : X ⊆ P := fun x hx ↦ hXsub hx
    have hne : (P \ X).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hXsub']
      omega
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (P \ X) (fun q ↦ embeddingDist M q p₀) hne
    have hmP : m ∈ P := (Finset.mem_sdiff.mp hm).1
    have hmNotX : m ∉ X := (Finset.mem_sdiff.mp hm).2
    refine ⟨insert m X, (isKNearestNeighbors_iff M (P : Set α) p₀ (k + 1) (insert m X)).mpr ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxX
      · exact hmP
      · exact hXsub hxX
    · rw [Finset.card_insert_of_notMem hmNotX, hXcard]
    · intro p hp p' hp' hp'not
      have hp'sdiff : p' ∈ P \ X :=
        Finset.mem_sdiff.mpr ⟨hp', fun h ↦ hp'not (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.mp hp with rfl | hpX
      · exact hmin p' hp'sdiff
      · exact hXord p hpX p' hp' fun h ↦ hp'not (Finset.mem_insert_of_mem h)

/-- Negative-distance retrieval is the union of ScaNN threshold retrievals over all negative
thresholds `τ₀ < 0` (`main.tex:303–308, 458–460`). -/
theorem scannNegDistNeighbors_eq_iUnion_threshold (M : α → β →₀ ℝ) (P : Set α) (p₀ : α) :
    scannNegDistNeighbors M P p₀ =
      ⋃ τ₀ : {τ : ℝ // τ < 0}, scannThresholdNeighbors M P p₀ τ₀.1 := by
  ext p
  simp only [mem_scannNegDistNeighbors_iff, Set.mem_iUnion, mem_scannThresholdNeighbors_iff,
    Subtype.exists]
  constructor
  · rintro ⟨hp, hlt⟩
    exact ⟨embeddingDist M p p₀, hlt, hp, le_rfl⟩
  · rintro ⟨τ, hτ, hp, hle⟩
    exact ⟨hp, lt_of_le_of_lt hle hτ⟩

/-- On any finite dataset `P`, ScaNN negative-distance retrieval is realized by a single negative
threshold query `τ₀ < 0` (`main.tex:303–308, 458–460`). -/
theorem exists_threshold_eq_scannNegDistNeighbors (M : α → β →₀ ℝ) (P : Finset α) (p₀ : α) :
    ∃ τ₀ < 0,
      scannThresholdNeighbors M (P : Set α) p₀ τ₀ = scannNegDistNeighbors M (P : Set α) p₀ := by
  classical
  let negP := P.filter fun p ↦ embeddingDist M p p₀ < 0
  by_cases hne : negP.Nonempty
  · refine ⟨negP.sup' hne fun p ↦ embeddingDist M p p₀, ?_, ?_⟩
    · exact (Finset.sup'_lt_iff hne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    · ext p
      simp only [mem_scannThresholdNeighbors_iff, mem_scannNegDistNeighbors_iff]
      constructor
      · rintro ⟨hp, hle⟩
        have hsup : negP.sup' hne (fun q ↦ embeddingDist M q p₀) < 0 :=
          (Finset.sup'_lt_iff hne).mpr fun q hq ↦ (Finset.mem_filter.mp hq).2
        exact ⟨hp, lt_of_le_of_lt hle hsup⟩
      · rintro ⟨hp, hlt⟩
        refine ⟨hp, Finset.le_sup' (fun q ↦ embeddingDist M q p₀) ?_⟩
        exact Finset.mem_filter.mpr ⟨hp, hlt⟩
  · refine ⟨-1, by norm_num, ?_⟩
    ext p
    simp only [mem_scannThresholdNeighbors_iff, mem_scannNegDistNeighbors_iff]
    constructor
    · rintro ⟨hp, hle⟩
      exact ⟨hp, by linarith⟩
    · rintro ⟨hp, hlt⟩
      exact absurd ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩⟩ hne

end PreliminariesResults

section LemmaSameOutput

variable {α : Type*} {β : Type*}

/-- Dot product of two weighted bucket embeddings equals the sum of squared weights over shared
bucket IDs. -/
theorem sparseDot_weightedEmbedding [DecidableEq β] (buckets : α → Finset β) (w : β → ℝ)
    (p₁ p₂ : α) :
    sparseDot (weightedEmbedding buckets w p₁) (weightedEmbedding buckets w p₂) =
      ∑ b ∈ buckets p₁ ∩ buckets p₂, w b ^ 2 := by
  have hsub : (weightedEmbedding buckets w p₁).support ∩ (weightedEmbedding buckets w p₂).support ⊆
      buckets p₁ ∩ buckets p₂ :=
    Finset.inter_subset_inter
      (support_weightedEmbedding_subset buckets w p₁)
      (support_weightedEmbedding_subset buckets w p₂)
  rw [sparseDot_eq_sum_of_inter_subset _ _ hsub]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.mem_inter] at hb
  rw [weightedEmbedding_of_mem buckets w hb.1, weightedEmbedding_of_mem buckets w hb.2, sq]

/-- Negative dot-product distance under `weightedEmbedding` equals minus the sum of squared weights
over shared bucket IDs. -/
theorem embeddingDist_weightedEmbedding [DecidableEq β] (buckets : α → Finset β) (w : β → ℝ)
    (p₁ p₂ : α) :
    embeddingDist (weightedEmbedding buckets w) p₁ p₂ =
      -(∑ b ∈ buckets p₁ ∩ buckets p₂, w b ^ 2) := by
  rw [embeddingDist_eq_neg_sparseDot, sparseDot_weightedEmbedding]

/-- Proof step of Lemma 4.1 (`\label{lemma:same-output}`, `main.tex:463`): under the binary `0/1`
embedding `indicatorEmbedding`, the distance between `p₁` and `p₂` is minus the number of bucket IDs
they share. -/
theorem embeddingDist_indicatorEmbedding [DecidableEq β] (buckets : α → Finset β) (p₁ p₂ : α) :
    embeddingDist (indicatorEmbedding buckets) p₁ p₂ = -((buckets p₁ ∩ buckets p₂).card : ℝ) := by
  rw [indicatorEmbedding_eq_weightedEmbedding, embeddingDist_weightedEmbedding]
  simp

/-- Generalization of Lemma 4.1 (`main.tex:467`): for any embedding with strictly positive values
on bucket IDs and zero elsewhere, two points have negative ScaNN distance iff they form a Grale
scoring pair. -/
theorem embeddingDist_lt_zero_iff_of_positiveBucketSupport {buckets : α → Finset β}
    {M : α → β →₀ ℝ} (hM : HasPositiveBucketSupport buckets M) (p₁ p₂ : α) :
    embeddingDist M p₁ p₂ < 0 ↔ IsGraleScoringPair buckets p₁ p₂ := by
  rw [embeddingDist_lt_zero_iff (hM.nonneg p₁) (hM.nonneg p₂), isGraleScoringPair_iff]
  constructor
  · rintro ⟨b, h₁, h₂⟩
    refine ⟨b, ?_, ?_⟩
    · by_contra hnot
      have h0 : M p₁ b = 0 := hM.eq_zero_of_notMem hnot
      linarith
    · by_contra hnot
      have h0 : M p₂ b = 0 := hM.eq_zero_of_notMem hnot
      linarith
  · rintro ⟨b, h₁, h₂⟩
    exact ⟨b, hM.pos_of_mem h₁, hM.pos_of_mem h₂⟩

/-- Generalization of Lemma 4.1 (`main.tex:467`): for any embedding with strictly positive values
on bucket IDs and zero elsewhere, ScaNN negative-distance retrieval produces the exact same
neighborhood as Grale. -/
theorem same_output_of_positiveBucketSupport {buckets : α → Finset β} {M : α → β →₀ ℝ}
    (hM : HasPositiveBucketSupport buckets M) (P : Set α) (p : α) :
    scannNegDistNeighbors M P p = graleNeighbors buckets P p := by
  ext q
  simp only [mem_scannNegDistNeighbors_iff, mem_graleNeighbors_iff,
    embeddingDist_lt_zero_iff_of_positiveBucketSupport hM]

/-- Graph-level generalization of Lemma 4.1 (`main.tex:467`): for any embedding with strictly
positive values on bucket IDs and zero elsewhere, the loopless ScaNN negative-distance graph equals
the Grale candidate graph. -/
theorem same_output_graph_of_positiveBucketSupport {buckets : α → Finset β} {M : α → β →₀ ℝ}
    (hM : HasPositiveBucketSupport buckets M) :
    scannNegDistGraph M = graleGraph buckets := by
  ext p₁ p₂
  simp only [scannNegDistGraph_adj_iff, graleGraph_adj_iff,
    embeddingDist_lt_zero_iff_of_positiveBucketSupport hM]

/-- **Lemma 4.1 (`\label{lemma:same-output}`, `main.tex:458–464`)**: For any point `p` and dataset
`P`, the neighborhood of `p` is identical in Grale and Dynamic GUS (with binary sparse embedding)
when retrieving all points with strictly negative distance to `p` in ScaNN. -/
theorem lemma_same_output (buckets : α → Finset β) (P : Set α) (p : α) :
    scannNegDistNeighbors (indicatorEmbedding buckets) P p = graleNeighbors buckets P p :=
  same_output_of_positiveBucketSupport (hasPositiveBucketSupport_indicatorEmbedding buckets) P p

/-- **Lemma 4.1 (`\label{lemma:same-output}`, graph form, `main.tex:458–464`)**: The loopless
candidate graph of Dynamic GUS with negative-distance retrieval is identical to the Grale graph. -/
theorem lemma_same_output_graph (buckets : α → Finset β) :
    scannNegDistGraph (indicatorEmbedding buckets) = graleGraph buckets :=
  same_output_graph_of_positiveBucketSupport (hasPositiveBucketSupport_indicatorEmbedding buckets)

/-- **Lemma 4.1 (`\label{lemma:same-output}`, loopless `SimpleGraph.neighborSet` form)**: For any
point `p`, its loopless neighbor set in Dynamic GUS equals its neighbor set in Grale. -/
theorem lemma_same_output_neighborSet (buckets : α → Finset β) (p : α) :
    (scannNegDistGraph (indicatorEmbedding buckets)).neighborSet p =
      (graleGraph buckets).neighborSet p := by
  rw [lemma_same_output_graph]

/-- Scored-neighborhood consequence of Lemma 4.1 (`main.tex:359–360, 378, 458–464`): for any
similarity model `sim : α → α → ℝ`, Dynamic GUS and Grale output the exact same set of
`(neighbor, similarity)` pairs. -/
theorem lemma_same_output_scored (buckets : α → Finset β) (sim : α → α → ℝ) (P : Set α) (p : α) :
    {pair : α × ℝ | pair.1 ∈ scannNegDistNeighbors (indicatorEmbedding buckets) P p ∧
        pair.2 = sim p pair.1} =
      {pair : α × ℝ | pair.1 ∈ graleNeighbors buckets P p ∧ pair.2 = sim p pair.1} := by
  rw [lemma_same_output]

/-- Specialization of the generalization remark (`main.tex:467`) to weighted embeddings with
strictly positive weights on all assigned buckets. -/
theorem same_output_weightedEmbedding {buckets : α → Finset β} {w : β → ℝ}
    (hw : ∀ p b, b ∈ buckets p → 0 < w b) (P : Set α) (p : α) :
    scannNegDistNeighbors (weightedEmbedding buckets w) P p = graleNeighbors buckets P p :=
  same_output_of_positiveBucketSupport (hasPositiveBucketSupport_weightedEmbedding hw) P p

end LemmaSameOutput

section LSHBridge

variable {α : Type*} {ι : Type*} {γ : Type*}

/-- Bucket IDs induced by an $L$-table LSH family `g : ι → α → γ` with seeds `s : Fin L → ι`
(`main.tex:382–384`), tagging each hash value with its table index so collisions across distinct
tables remain distinct buckets. -/
def lshBuckets [DecidableEq γ] (g : ι → α → γ) {L : ℕ} (s : Fin L → ι) (p : α) :
    Finset (Fin L × γ) :=
  Finset.univ.image fun j ↦ (j, g (s j) p)

/-- Two points share an LSH bucket ID iff they collide in at least one hash table. -/
theorem isGraleScoringPair_lshBuckets_iff [DecidableEq γ] (g : ι → α → γ) {L : ℕ}
    (s : Fin L → ι) (p₁ p₂ : α) :
    IsGraleScoringPair (lshBuckets g s) p₁ p₂ ↔ ∃ j : Fin L, g (s j) p₁ = g (s j) p₂ := by
  simp only [isGraleScoringPair_iff, lshBuckets, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, y⟩, ⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
    obtain ⟨rfl, hy₁⟩ := Prod.mk.inj hj₁
    obtain ⟨rfl, hy₂⟩ := Prod.mk.inj hj₂
    exact ⟨j₂, hy₁.trans hy₂.symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨(j, g (s j) p₁), ⟨j, rfl⟩, ⟨j, by simp [hj]⟩⟩

/-- Bridge to `CslibFrontier.DataStructure.NearNeighbor.LSH`: when Grale's buckets are generated by
$L$ LSH tables `g` with seeds `s`, both the Grale neighborhood and the Dynamic GUS negative-distance
neighborhood coincide with `Cslib.DataStructure.NearNeighbor.candidates`. -/
theorem scannNegDistNeighbors_lshBuckets_eq_candidates [DecidableEq γ] (g : ι → α → γ) {L : ℕ}
    (s : Fin L → ι) (P : List α) (q : α) :
    scannNegDistNeighbors (indicatorEmbedding (lshBuckets g s)) {x | x ∈ P} q =
      {x | x ∈ Cslib.DataStructure.NearNeighbor.candidates g s P q} := by
  rw [lemma_same_output]
  ext x
  simp only [mem_graleNeighbors_iff, Set.mem_ofPred_eq,
    Cslib.DataStructure.NearNeighbor.mem_candidates, isGraleScoringPair_lshBuckets_iff]

end LSHBridge

section FilteringAndIDF

variable {α : Type*} {β : Type*}

/-- IDF weight is nonnegative whenever `b` occurs in at least one point of `P`
(`main.tex:478–479`). -/
theorem idfWeight_nonneg [DecidableEq β] {buckets : α → Finset β} {P : Finset α} {b : β}
    (hpos : 0 < bucketCount buckets P b) :
    0 ≤ idfWeight buckets P b := by
  rw [idfWeight_eq_log_div]
  have hle : (bucketCount buckets P b : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast bucketCount_le_card buckets P b
  have hposR : (0 : ℝ) < (bucketCount buckets P b : ℝ) := by exact_mod_cast hpos
  exact Real.log_nonneg ((one_le_div hposR).mpr hle)

/-- Exact positivity characterization for IDF weights (`main.tex:478–479`):
`log (|P| / N(b)) > 0` holds if and only if `0 < N(b) < |P|`. -/
theorem idfWeight_pos_iff [DecidableEq β] (buckets : α → Finset β) (P : Finset α) (b : β) :
    0 < idfWeight buckets P b ↔ 0 < bucketCount buckets P b ∧ bucketCount buckets P b < P.card := by
  rw [idfWeight_eq_log_div]
  constructor
  · intro hlog
    have hgt : 1 < (P.card : ℝ) / (bucketCount buckets P b : ℝ) := by
      by_contra hle
      push Not at hle
      by_cases hnonneg : 0 ≤ (P.card : ℝ) / (bucketCount buckets P b : ℝ)
      · have hzero : Real.log ((P.card : ℝ) / (bucketCount buckets P b : ℝ)) ≤ 0 :=
          Real.log_nonpos hnonneg hle
        linarith
      · exact hnonneg (by positivity)
    have hpos : 0 < bucketCount buckets P b := by
      by_contra h0
      have hEq0 : bucketCount buckets P b = 0 := Nat.eq_zero_of_not_pos h0
      simp [hEq0] at hgt
      linarith
    have hposR : (0 : ℝ) < (bucketCount buckets P b : ℝ) := by exact_mod_cast hpos
    have hltR : (bucketCount buckets P b : ℝ) < (P.card : ℝ) := (one_lt_div hposR).mp hgt
    exact ⟨hpos, by exact_mod_cast hltR⟩
  · rintro ⟨hpos, hlt⟩
    have hposR : (0 : ℝ) < (bucketCount buckets P b : ℝ) := by exact_mod_cast hpos
    have hltR : (bucketCount buckets P b : ℝ) < (P.card : ℝ) := by exact_mod_cast hlt
    exact Real.log_pos ((one_lt_div hposR).mpr hltR)

/-- Strict antitonicity of IDF (`main.tex:478`): rarer buckets receive strictly larger IDF
weights. -/
theorem idfWeight_strictAnti [DecidableEq β] {buckets : α → Finset β} {P : Finset α}
    {b₁ b₂ : β} (hpos₁ : 0 < bucketCount buckets P b₁)
    (hlt : bucketCount buckets P b₁ < bucketCount buckets P b₂) :
    idfWeight buckets P b₂ < idfWeight buckets P b₁ := by
  have hPpos : 0 < P.card := lt_of_lt_of_le (lt_trans hpos₁ hlt) (bucketCount_le_card buckets P b₂)
  have hpos₁R : (0 : ℝ) < (bucketCount buckets P b₁ : ℝ) := by exact_mod_cast hpos₁
  have hpos₂R : (0 : ℝ) < (bucketCount buckets P b₂ : ℝ) := by
    exact_mod_cast lt_trans hpos₁ hlt
  have hPposR : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hPpos
  have hltR : (bucketCount buckets P b₁ : ℝ) < (bucketCount buckets P b₂ : ℝ) := by
    exact_mod_cast hlt
  rw [idfWeight_eq_log_div, idfWeight_eq_log_div]
  refine Real.log_lt_log (div_pos hPposR hpos₂R) ?_
  exact div_lt_div_of_pos_left hPposR hpos₁R hltR

/-- Popularity threshold lower bound on IDF (`main.tex:475, 478–479`): if `0 < N(b) ≤ θ * |P|`
with `0 < θ`, then `idfWeight buckets P b ≥ -log θ`. -/
theorem idfWeight_ge_neg_log_of_withinPopularityThreshold [DecidableEq β]
    {buckets : α → Finset β} {P : Finset α} {θ : ℝ} {b : β}
    (hθ : 0 < θ) (hpos : 0 < bucketCount buckets P b)
    (hpop : IsWithinPopularityThreshold buckets P θ b) :
    -Real.log θ ≤ idfWeight buckets P b := by
  rw [isWithinPopularityThreshold_iff] at hpop
  rw [idfWeight_eq_log_div, ← Real.log_inv]
  have hposR : (0 : ℝ) < (bucketCount buckets P b : ℝ) := by exact_mod_cast hpos
  have hinv_le : θ⁻¹ ≤ (P.card : ℝ) / (bucketCount buckets P b : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hθ hposR, one_mul, mul_comm]
    exact hpop
  exact Real.log_le_log (inv_pos.mpr hθ) hinv_le

/-- Any non-empty bucket passing a popularity filter with threshold `θ < 1` automatically has
strictly positive IDF weight (`main.tex:475, 478–479`). -/
theorem idfWeight_pos_of_withinPopularityThreshold [DecidableEq β]
    {buckets : α → Finset β} {P : Finset α} {θ : ℝ} {b : β}
    (hθ : θ < 1) (hpos : 0 < bucketCount buckets P b)
    (hpop : IsWithinPopularityThreshold buckets P θ b) :
    0 < idfWeight buckets P b := by
  rw [isWithinPopularityThreshold_iff] at hpop
  rw [idfWeight_pos_iff]
  refine ⟨hpos, ?_⟩
  have hPpos : 0 < P.card := lt_of_lt_of_le hpos (bucketCount_le_card buckets P b)
  have hPposR : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hPpos
  have hltR : (bucketCount buckets P b : ℝ) < (P.card : ℝ) :=
    lt_of_le_of_lt hpop (by nlinarith)
  exact_mod_cast hltR

/-- Filtering overly popular buckets in both Grale and Dynamic GUS preserves exact neighborhood
equivalence (`main.tex:467, 475`). -/
theorem same_output_filtered (buckets : α → Finset β) (keep : β → Prop) [DecidablePred keep]
    (P : Set α) (p : α) :
    scannNegDistNeighbors (indicatorEmbedding (filteredBuckets buckets keep)) P p =
      graleNeighbors (filteredBuckets buckets keep) P p :=
  lemma_same_output (filteredBuckets buckets keep) P p

/-- Filtering buckets yields a subset of the unfiltered Grale neighborhood (`main.tex:475`). -/
theorem scannNegDistNeighbors_filtered_subset (buckets : α → Finset β) (keep : β → Prop)
    [DecidablePred keep] (P : Set α) (p : α) :
    scannNegDistNeighbors (indicatorEmbedding (filteredBuckets buckets keep)) P p ⊆
      graleNeighbors buckets P p := by
  rw [same_output_filtered]
  intro q hq
  rw [mem_graleNeighbors_iff, isGraleScoringPair_iff] at hq ⊢
  obtain ⟨hqP, b, hbq, hbp⟩ := hq
  rw [mem_filteredBuckets_iff] at hbq hbp
  exact ⟨hqP, b, hbq.1, hbp.1⟩

/-- **Filtered + IDF Equivalence (`main.tex:467, 475–480`)**: When overly popular buckets are
filtered using any threshold fraction `θ < 1` (e.g., 20–30%), every kept bucket appearing in `P`
automatically has strictly positive IDF weight, so Dynamic GUS with filtered IDF weights produces
the exact same neighborhood in `P` as filtered Grale for **every** query point `p` (whether
`p ∈ P` or `p ∉ P`). -/
theorem same_output_filtered_idf [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    (keep : β → Prop) [DecidablePred keep] {θ : ℝ} (hθ : θ < 1)
    (hkeep : ∀ b, keep b → IsWithinPopularityThreshold buckets P θ b) (p : α) :
    scannNegDistNeighbors
        (weightedEmbedding (filteredBuckets buckets keep) (idfWeight buckets P)) (P : Set α) p =
      graleNeighbors (filteredBuckets buckets keep) (P : Set α) p := by
  ext q
  simp only [mem_scannNegDistNeighbors_iff, mem_graleNeighbors_iff, Finset.mem_coe]
  constructor
  · rintro ⟨hqP, hlt⟩
    refine ⟨hqP, ?_⟩
    rw [embeddingDist_weightedEmbedding, neg_lt_zero] at hlt
    rw [isGraleScoringPair_iff_inter_nonempty]
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hlt
  · rintro ⟨hqP, hpair⟩
    refine ⟨hqP, ?_⟩
    rw [embeddingDist_weightedEmbedding, neg_lt_zero]
    obtain ⟨b, hbq, hbp⟩ := (isGraleScoringPair_iff _).mp hpair
    have hbInter : b ∈ filteredBuckets buckets keep q ∩ filteredBuckets buckets keep p :=
      Finset.mem_inter.mpr ⟨hbq, hbp⟩
    have hbq' : b ∈ buckets q ∧ keep b := (mem_filteredBuckets_iff buckets keep).mp hbq
    have hcnt : 0 < bucketCount buckets P b := bucketCount_pos_of_mem hqP hbq'.1
    have hidf : 0 < idfWeight buckets P b :=
      idfWeight_pos_of_withinPopularityThreshold hθ hcnt (hkeep b hbq'.2)
    have hsq : 0 < idfWeight buckets P b ^ 2 := sq_pos_of_pos hidf
    have hle : idfWeight buckets P b ^ 2 ≤
        ∑ c ∈ filteredBuckets buckets keep q ∩ filteredBuckets buckets keep p,
          idfWeight buckets P c ^ 2 :=
      Finset.single_le_sum (fun c _ ↦ sq_nonneg _) hbInter
    linarith

/-- **Unfiltered IDF Equivalence (`main.tex:467, 477–480`)**: Without popularity filtering, the IDF
embedding reproduces the exact Grale neighborhood of `p` in `P` whenever no bucket of `p` is
universal across `P` (`N(b) < |P|`). -/
theorem same_output_unfiltered_idf [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    {p : α} (hnonuniv : ∀ b ∈ buckets p, bucketCount buckets P b < P.card) :
    scannNegDistNeighbors (idfEmbedding buckets P) (P : Set α) p =
      graleNeighbors buckets (P : Set α) p := by
  ext q
  simp only [mem_scannNegDistNeighbors_iff, mem_graleNeighbors_iff, Finset.mem_coe,
    idfEmbedding_eq_weightedEmbedding]
  constructor
  · rintro ⟨hqP, hlt⟩
    refine ⟨hqP, ?_⟩
    rw [embeddingDist_weightedEmbedding, neg_lt_zero] at hlt
    rw [isGraleScoringPair_iff_inter_nonempty]
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hlt
  · rintro ⟨hqP, hpair⟩
    refine ⟨hqP, ?_⟩
    rw [embeddingDist_weightedEmbedding, neg_lt_zero]
    obtain ⟨b, hbq, hbp⟩ := (isGraleScoringPair_iff _).mp hpair
    have hbInter : b ∈ buckets q ∩ buckets p := Finset.mem_inter.mpr ⟨hbq, hbp⟩
    have hcnt : 0 < bucketCount buckets P b := bucketCount_pos_of_mem hqP hbq
    have hidf : 0 < idfWeight buckets P b :=
      (idfWeight_pos_iff buckets P b).mpr ⟨hcnt, hnonuniv b hbp⟩
    have hsq : 0 < idfWeight buckets P b ^ 2 := sq_pos_of_pos hidf
    have hle : idfWeight buckets P b ^ 2 ≤
        ∑ c ∈ buckets q ∩ buckets p, idfWeight buckets P c ^ 2 :=
      Finset.single_le_sum (fun c _ ↦ sq_nonneg _) hbInter
    linarith

/-- **Sharpness / Universal-Bucket Counterexample for Unfiltered IDF (`main.tex:467, 478–480`)**:
Without filtering out universal buckets (`N(b) = |P|`), IDF assigns weight `log(|P| / |P|) = 0`,
so two distinct points sharing only a universal bucket form a Grale scoring pair yet have IDF
embedding distance `0` (not strictly negative), falsifying unfiltered neighborhood equality. -/
theorem idf_universal_bucket_counterexample :
    let buckets : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
    let P : Finset (Fin 2) := Finset.univ
    idfWeight buckets P 0 = 0 ∧
      embeddingDist (idfEmbedding buckets P) 0 1 = 0 ∧
      (1 : Fin 2) ∈ graleNeighbors buckets (P : Set (Fin 2)) 0 ∧
      (1 : Fin 2) ∉ scannNegDistNeighbors (idfEmbedding buckets P) (P : Set (Fin 2)) 0 ∧
      scannNegDistNeighbors (idfEmbedding buckets P) (P : Set (Fin 2)) 0 ≠
        graleNeighbors buckets (P : Set (Fin 2)) 0 := by
  intro buckets P
  have hbEq : graleBucketFinset buckets P 0 = P := by
    ext x
    rw [mem_graleBucketFinset_iff]
    simp [buckets]
  have hcnt : bucketCount buckets P 0 = 2 := by
    rw [bucketCount_eq_card_graleBucketFinset, hbEq]
    decide
  have hPcard : P.card = 2 := by decide
  have hidf0 : idfWeight buckets P 0 = 0 := by
    rw [idfWeight_eq_log_div, hcnt, hPcard]
    norm_num
  have hdist0 : embeddingDist (idfEmbedding buckets P) 0 1 = 0 := by
    rw [idfEmbedding_eq_weightedEmbedding, embeddingDist_weightedEmbedding]
    have hinter : buckets 0 ∩ buckets 1 = ({0} : Finset (Fin 1)) := by decide
    rw [hinter, Finset.sum_singleton, hidf0]
    norm_num
  have hgrale : (1 : Fin 2) ∈ graleNeighbors buckets (P : Set (Fin 2)) 0 := by
    rw [mem_graleNeighbors_iff, isGraleScoringPair_iff]
    exact ⟨Finset.mem_coe.mpr (Finset.mem_univ 1), 0, by simp [buckets], by simp [buckets]⟩
  have hnotScann :
      (1 : Fin 2) ∉ scannNegDistNeighbors (idfEmbedding buckets P) (P : Set (Fin 2)) 0 := by
    rw [mem_scannNegDistNeighbors_iff]
    rintro ⟨_, hlt⟩
    rw [embeddingDist_comm, hdist0] at hlt
    exact lt_irrefl 0 hlt
  refine ⟨hidf0, hdist0, hgrale, hnotScann, ?_⟩
  intro heq
  exact hnotScann (heq.symm ▸ hgrale)

/-- **Truncated IDF (`IDF-S`, `main.tex:526`) Equivalence**: When the top-`x` buckets have strictly
positive IDF weights and the fallback weight `fallback` is strictly positive, the truncated IDF
embedding has strictly positive bucket support and reproduces the exact Grale neighborhood. -/
theorem same_output_truncated_idf [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    (topBuckets : Finset β) {fallback : ℝ} (hfb : 0 < fallback)
    (htop : ∀ b ∈ topBuckets, 0 < idfWeight buckets P b) (S : Set α) (p : α) :
    scannNegDistNeighbors
        (weightedEmbedding buckets (truncatedIdfWeight buckets P topBuckets fallback)) S p =
      graleNeighbors buckets S p := by
  refine same_output_weightedEmbedding (fun _ b _ ↦ ?_) S p
  by_cases hb : b ∈ topBuckets
  · rw [truncatedIdfWeight_of_mem buckets P topBuckets fallback hb]
    exact htop b hb
  · rw [truncatedIdfWeight_of_notMem buckets P topBuckets fallback hb]
    exact hfb

end FilteringAndIDF

section WorkedExamplesAndWitnesses

/-- The 3-point, 4-bucket Grale example from Section 4 (`main.tex:385–397`):
`p₁ ↦ {b₁, b₂, b₄}`, `p₂ ↦ {b₁, b₃}`, `p₃ ↦ {b₃}` (indexed by `Fin 3` and `Fin 4`). -/
def exampleGraleBuckets : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1, 3}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {2}

/-- Verification of the Section 4 Grale example (`main.tex:385–397`): exact inverted buckets,
exact scoring pairs `(p₁, p₂)` and `(p₂, p₃)` (with `(p₁, p₃)` excluded), and agreement with
Dynamic GUS negative-distance adjacency. -/
theorem example_grale_buckets_and_scoring_pairs :
    let P : Finset (Fin 3) := Finset.univ
    graleBucketFinset exampleGraleBuckets P 0 = {0, 1} ∧
      graleBucketFinset exampleGraleBuckets P 1 = {0} ∧
      graleBucketFinset exampleGraleBuckets P 2 = {1, 2} ∧
      graleBucketFinset exampleGraleBuckets P 3 = {0} ∧
      (graleGraph exampleGraleBuckets).Adj 0 1 ∧
      (graleGraph exampleGraleBuckets).Adj 1 2 ∧
      ¬(graleGraph exampleGraleBuckets).Adj 0 2 ∧
      scannNegDistGraph (indicatorEmbedding exampleGraleBuckets) =
        graleGraph exampleGraleBuckets := by
  intro P
  have hb0 : graleBucketFinset exampleGraleBuckets P 0 = {0, 1} := by
    ext x
    rw [mem_graleBucketFinset_iff]
    fin_cases x <;> decide
  have hb1 : graleBucketFinset exampleGraleBuckets P 1 = {0} := by
    ext x
    rw [mem_graleBucketFinset_iff]
    fin_cases x <;> decide
  have hb2 : graleBucketFinset exampleGraleBuckets P 2 = {1, 2} := by
    ext x
    rw [mem_graleBucketFinset_iff]
    fin_cases x <;> decide
  have hb3 : graleBucketFinset exampleGraleBuckets P 3 = {0} := by
    ext x
    rw [mem_graleBucketFinset_iff]
    fin_cases x <;> decide
  have hadj01 : (graleGraph exampleGraleBuckets).Adj 0 1 := by
    rw [graleGraph_adj_iff, isGraleScoringPair_iff]
    exact ⟨by decide, 0, by decide, by decide⟩
  have hadj12 : (graleGraph exampleGraleBuckets).Adj 1 2 := by
    rw [graleGraph_adj_iff, isGraleScoringPair_iff]
    exact ⟨by decide, 2, by decide, by decide⟩
  have hnadj02 : ¬(graleGraph exampleGraleBuckets).Adj 0 2 := by
    rw [graleGraph_adj_iff, isGraleScoringPair_iff]
    rintro ⟨_, b, hb0', hb2'⟩
    fin_cases b <;> simp [exampleGraleBuckets] at hb0' hb2'
  exact ⟨hb0, hb1, hb2, hb3, hadj01, hadj12, hnadj02, lemma_same_output_graph exampleGraleBuckets⟩

/-- The 3-point, 2-bucket sparse embedding example from Table 1
(`\label{example:sparse-embedding}`, `main.tex:423–452`):
`p₁ ↦ {b₁, b₂}`, `p₂ ↦ {b₁}`, `p₃ ↦ {b₂}`. -/
def exampleSparseBuckets : Fin 3 → Finset (Fin 2)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0}
  | ⟨2, _⟩ => {1}

/-- Verification of Table 1 (`main.tex:423–452`) and unconditional non-degenerate joint witnesses
for `HasPositiveBucketSupport`, `IsKNearestNeighbors`, and filtered-IDF equivalence on `Fin 3`. -/
theorem example_sparse_embedding_and_joint_witnesses :
    let M := indicatorEmbedding exampleSparseBuckets
    let P : Finset (Fin 3) := Finset.univ
    embeddingDist M 0 1 = -1 ∧
      embeddingDist M 0 2 = -1 ∧
      embeddingDist M 1 2 = 0 ∧
      HasPositiveBucketSupport exampleSparseBuckets M ∧
      IsKNearestNeighbors M (P : Set (Fin 3)) 0 2 {0, 1} ∧
      (∀ b : Fin 2, IsWithinPopularityThreshold exampleSparseBuckets P (3 / 4) b) ∧
      scannNegDistNeighbors
          (weightedEmbedding (filteredBuckets exampleSparseBuckets fun _ ↦ True)
            (idfWeight exampleSparseBuckets P))
          (P : Set (Fin 3)) 1 =
        graleNeighbors (filteredBuckets exampleSparseBuckets fun _ ↦ True)
          (P : Set (Fin 3)) 1 := by
  intro M P
  have hd00 : embeddingDist M 0 0 = -2 := by
    rw [embeddingDist_indicatorEmbedding]
    have hcard : (exampleSparseBuckets 0 ∩ exampleSparseBuckets 0).card = 2 := by decide
    rw [hcard]
    norm_num
  have hd01 : embeddingDist M 0 1 = -1 := by
    rw [embeddingDist_indicatorEmbedding]
    have hcard : (exampleSparseBuckets 0 ∩ exampleSparseBuckets 1).card = 1 := by decide
    rw [hcard]
    norm_num
  have hd02 : embeddingDist M 0 2 = -1 := by
    rw [embeddingDist_indicatorEmbedding]
    have hcard : (exampleSparseBuckets 0 ∩ exampleSparseBuckets 2).card = 1 := by decide
    rw [hcard]
    norm_num
  have hd12 : embeddingDist M 1 2 = 0 := by
    rw [embeddingDist_indicatorEmbedding]
    have hcard : (exampleSparseBuckets 1 ∩ exampleSparseBuckets 2).card = 0 := by decide
    rw [hcard]
    norm_num
  have hknn : IsKNearestNeighbors M (P : Set (Fin 3)) 0 2 {0, 1} := by
    rw [isKNearestNeighbors_iff]
    refine ⟨by intro x _; exact Finset.mem_coe.mpr (Finset.mem_univ x), by decide, ?_⟩
    intro p hp p' _ hp'not
    have hp'eq : p' = 2 := by
      fin_cases p'
      · exact absurd (by decide) hp'not
      · exact absurd (by decide) hp'not
      · rfl
    subst hp'eq
    rcases Finset.mem_insert.mp hp with rfl | hp1
    · rw [hd00, embeddingDist_comm M 2 0, hd02]
      norm_num
    · rw [Finset.mem_singleton.mp hp1, embeddingDist_comm M 1 0, hd01, embeddingDist_comm M 2 0,
        hd02]
  have hpop : ∀ b : Fin 2, IsWithinPopularityThreshold exampleSparseBuckets P (3 / 4) b := by
    intro b
    rw [isWithinPopularityThreshold_iff, bucketCount_eq_card_graleBucketFinset]
    have hPcard : P.card = 3 := by decide
    rw [hPcard]
    match b with
    | 0 =>
      have h0 : (graleBucketFinset exampleSparseBuckets P 0).card = 2 := by
        have heq : graleBucketFinset exampleSparseBuckets P 0 = {0, 1} := by
          ext x; rw [mem_graleBucketFinset_iff]; fin_cases x <;> decide
        rw [heq]; decide
      rw [h0]; norm_num
    | 1 =>
      have h1 : (graleBucketFinset exampleSparseBuckets P 1).card = 2 := by
        have heq : graleBucketFinset exampleSparseBuckets P 1 = {0, 2} := by
          ext x; rw [mem_graleBucketFinset_iff]; fin_cases x <;> decide
        rw [heq]; decide
      rw [h1]; norm_num
  refine ⟨hd01, hd02, hd12, hasPositiveBucketSupport_indicatorEmbedding exampleSparseBuckets,
    hknn, hpop, ?_⟩
  exact same_output_filtered_idf exampleSparseBuckets P (fun _ ↦ True) (θ := 3 / 4)
    (by norm_num) (fun b _ ↦ hpop b) 1

end WorkedExamplesAndWitnesses

end Papers.arxiv_2507_10139
