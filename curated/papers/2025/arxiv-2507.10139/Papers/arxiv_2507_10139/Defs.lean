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

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finsupp.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dynamic Grale Using ScaNN (`arXiv:2507.10139`)

This module defines the mathematical objects from Sections 2 and 4 of
*Large-Scale Graph Building in Dynamic Environments: Low Latency and High Quality*
(`arXiv:2507.10139`):

- Finite-support sparse embeddings `α → (β →₀ ℝ)`, the sparse inner product `sparseDot`, and the
  ScaNN negative dot-product distance `embeddingDist` (`main.tex:289–295`, `main.tex:455–456`).
- ScaNN $k$-nearest neighbor retrieval (`IsKNearestNeighbors`, `main.tex:297–302`), threshold
  retrieval (`scannThresholdNeighbors`, `main.tex:303–308`), and negative-distance retrieval
  (`scannNegDistNeighbors` and `scannNegDistGraph`, `main.tex:458–464`).
- Grale inverted buckets, scoring pairs, neighborhoods, and candidate graphs (`graleBucket`,
  `IsGraleScoringPair`, `graleNeighbors`, `graleGraph`, `main.tex:382–398`).
- Binary indicator embeddings, general weighted embeddings, strictly positive bucket-supported
  embeddings (`HasPositiveBucketSupport`, `main.tex:411–420`, `main.tex:467`), bucket popularity
  filtering (`filteredBuckets`, `bucketCount`, `main.tex:475`), and Inverse Document Frequency
  weighting (`idfWeight`, `idfEmbedding`, `truncatedIdfWeight`, `main.tex:477–480`, `526`).
-/

public section

namespace Papers.arxiv_2507_10139

section SparseInnerProduct

variable {α : Type*} {β : Type*}

/-- The Euclidean dot product `u · v` of two finite-support real vectors `u, v : β →₀ ℝ`
(`main.tex:289–295`). -/
noncomputable def sparseDot (u v : β →₀ ℝ) : ℝ :=
  u.sum fun b x ↦ x * v b

/-- The sparse dot product equals the finite sum over the support of the first vector. -/
theorem sparseDot_eq_sum_support_left (u v : β →₀ ℝ) :
    sparseDot u v = ∑ b ∈ u.support, u b * v b := by
  rfl

/-- The sparse dot product equals the sum over any finset containing `u.support ∩ v.support`. -/
theorem sparseDot_eq_sum_of_inter_subset [DecidableEq β] (u v : β →₀ ℝ) {s : Finset β}
    (hs : u.support ∩ v.support ⊆ s) :
    sparseDot u v = ∑ b ∈ s, u b * v b := by
  rw [sparseDot_eq_sum_support_left]
  have h1 : ∑ b ∈ u.support ∩ v.support, u b * v b = ∑ b ∈ u.support, u b * v b := by
    refine Finset.sum_subset Finset.inter_subset_left fun b hb hnot ↦ ?_
    rw [Finset.mem_inter, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hnot
    have hv0 : v b = 0 := by
      by_contra hne
      exact hnot ⟨Finsupp.mem_support_iff.mp hb, hne⟩
    simp [hv0]
  have h2 : ∑ b ∈ u.support ∩ v.support, u b * v b = ∑ b ∈ s, u b * v b := by
    refine Finset.sum_subset hs fun b _ hnot ↦ ?_
    rw [Finset.mem_inter, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hnot
    by_cases hu : u b = 0
    · simp [hu]
    · have hv0 : v b = 0 := by
        by_contra hne
        exact hnot ⟨hu, hne⟩
      simp [hv0]
  exact h1.symm.trans h2

/-- The sparse dot product equals the sum over the intersection of supports. -/
theorem sparseDot_eq_sum_inter [DecidableEq β] (u v : β →₀ ℝ) :
    sparseDot u v = ∑ b ∈ u.support ∩ v.support, u b * v b :=
  sparseDot_eq_sum_of_inter_subset u v Finset.Subset.rfl

/-- The sparse dot product is symmetric. -/
theorem sparseDot_comm (u v : β →₀ ℝ) : sparseDot u v = sparseDot v u := by
  classical
  rw [sparseDot_eq_sum_inter, sparseDot_eq_sum_inter, Finset.inter_comm]
  refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- The sparse dot product with `0` on the left vanishes. -/
@[simp]
theorem sparseDot_zero_left (v : β →₀ ℝ) : sparseDot 0 v = 0 := by
  simp [sparseDot]

/-- The sparse dot product with `0` on the right vanishes. -/
@[simp]
theorem sparseDot_zero_right (u : β →₀ ℝ) : sparseDot u 0 = 0 := by
  rw [sparseDot_comm, sparseDot_zero_left]

/-- The sparse dot product is additive in the left argument. -/
theorem sparseDot_add_left (u₁ u₂ v : β →₀ ℝ) :
    sparseDot (u₁ + u₂) v = sparseDot u₁ v + sparseDot u₂ v := by
  classical
  have hsub₁ : u₁.support ∩ v.support ⊆ u₁.support ∪ u₂.support :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  have hsub₂ : u₂.support ∩ v.support ⊆ u₁.support ∪ u₂.support :=
    Finset.inter_subset_left.trans Finset.subset_union_right
  have hsub₁₂ : (u₁ + u₂).support ∩ v.support ⊆ u₁.support ∪ u₂.support :=
    Finset.inter_subset_left.trans Finsupp.support_add
  rw [sparseDot_eq_sum_of_inter_subset (u₁ + u₂) v hsub₁₂,
    sparseDot_eq_sum_of_inter_subset u₁ v hsub₁,
    sparseDot_eq_sum_of_inter_subset u₂ v hsub₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Finsupp.coe_add, Pi.add_apply, add_mul]

/-- The sparse dot product is additive in the right argument. -/
theorem sparseDot_add_right (u v₁ v₂ : β →₀ ℝ) :
    sparseDot u (v₁ + v₂) = sparseDot u v₁ + sparseDot u v₂ := by
  rw [sparseDot_comm, sparseDot_add_left, sparseDot_comm v₁, sparseDot_comm v₂]

/-- The sparse dot product is nonnegative for entrywise nonnegative vectors. -/
theorem sparseDot_nonneg {u v : β →₀ ℝ} (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) :
    0 ≤ sparseDot u v := by
  rw [sparseDot_eq_sum_support_left]
  exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hu b) (hv b)

/-- For entrywise nonnegative sparse vectors, `sparseDot u v > 0` holds if and only if they share a
coordinate where both are strictly positive. -/
theorem sparseDot_pos_iff {u v : β →₀ ℝ} (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) :
    0 < sparseDot u v ↔ ∃ b, 0 < u b ∧ 0 < v b := by
  classical
  rw [sparseDot_eq_sum_inter]
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : ∑ b ∈ u.support ∩ v.support, u b * v b = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_inter, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hb
      have hub : 0 < u b := lt_of_le_of_ne (hu b) (Ne.symm hb.1)
      have hvb : 0 < v b := lt_of_le_of_ne (hv b) (Ne.symm hb.2)
      exact absurd hvb (not_lt.mpr (hno b hub))
    linarith
  · rintro ⟨b, hub, hvb⟩
    have hb : b ∈ u.support ∩ v.support := by
      rw [Finset.mem_inter, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      exact ⟨ne_of_gt hub, ne_of_gt hvb⟩
    have hterm : 0 < u b * v b := mul_pos hub hvb
    have hle : u b * v b ≤ ∑ c ∈ u.support ∩ v.support, u c * v c :=
      Finset.single_le_sum (fun c _ ↦ mul_nonneg (hu c) (hv c)) hb
    linarith

/-- The negative dot-product distance between two points under a sparse embedding `M`
(`main.tex:293–295`, `main.tex:455–456`):
`embeddingDist M p₁ p₂ = -(M p₁ · M p₂)`. -/
noncomputable def embeddingDist (M : α → β →₀ ℝ) (p₁ p₂ : α) : ℝ :=
  -sparseDot (M p₁) (M p₂)

/-- `embeddingDist` equals the negation of `sparseDot`. -/
theorem embeddingDist_eq_neg_sparseDot (M : α → β →₀ ℝ) (p₁ p₂ : α) :
    embeddingDist M p₁ p₂ = -sparseDot (M p₁) (M p₂) := by
  rfl

/-- The negative dot-product distance is symmetric. -/
theorem embeddingDist_comm (M : α → β →₀ ℝ) (p₁ p₂ : α) :
    embeddingDist M p₁ p₂ = embeddingDist M p₂ p₁ := by
  simp only [embeddingDist, sparseDot_comm]

/-- For entrywise nonnegative embeddings, `embeddingDist M p₁ p₂ ≤ 0`. -/
theorem embeddingDist_nonpos {M : α → β →₀ ℝ} {p₁ p₂ : α}
    (h₁ : ∀ b, 0 ≤ M p₁ b) (h₂ : ∀ b, 0 ≤ M p₂ b) :
    embeddingDist M p₁ p₂ ≤ 0 :=
  neg_nonpos.mpr (sparseDot_nonneg h₁ h₂)

/-- For entrywise nonnegative embeddings, `embeddingDist M p₁ p₂ < 0` iff `M p₁` and `M p₂` share a
strictly positive coordinate. -/
theorem embeddingDist_lt_zero_iff {M : α → β →₀ ℝ} {p₁ p₂ : α}
    (h₁ : ∀ b, 0 ≤ M p₁ b) (h₂ : ∀ b, 0 ≤ M p₂ b) :
    embeddingDist M p₁ p₂ < 0 ↔ ∃ b, 0 < M p₁ b ∧ 0 < M p₂ b := by
  rw [embeddingDist, neg_lt_zero, sparseDot_pos_iff h₁ h₂]

end SparseInnerProduct

section ScaNNQueries

variable {α : Type*} {β : Type*}

/-- ScaNN $k$-nearest neighbor specification (`main.tex:297–302`): `X ⊆ P` has cardinality `k`, and
every point in `X` has distance to `p₀` at most that of every point in `P \ X`. -/
def IsKNearestNeighbors (M : α → β →₀ ℝ) (P : Set α) (p₀ : α) (k : ℕ) (X : Finset α) : Prop :=
  (X : Set α) ⊆ P ∧ X.card = k ∧
    ∀ p ∈ X, ∀ p' ∈ P, p' ∉ X → embeddingDist M p p₀ ≤ embeddingDist M p' p₀

/-- Characterization of `IsKNearestNeighbors` in terms of its three defining conditions. -/
theorem isKNearestNeighbors_iff (M : α → β →₀ ℝ) (P : Set α) (p₀ : α) (k : ℕ) (X : Finset α) :
    IsKNearestNeighbors M P p₀ k X ↔
      (X : Set α) ⊆ P ∧ X.card = k ∧
        ∀ p ∈ X, ∀ p' ∈ P, p' ∉ X → embeddingDist M p p₀ ≤ embeddingDist M p' p₀ := by
  rfl

/-- For nonempty `X`, the pairwise ordering in `IsKNearestNeighbors` is equivalent to the paper's
explicit `max` formulation (`main.tex:301`):
`max {Dist_M(p, p₀) : p ∈ X} ≤ Dist_M(p', p₀)` for all `p' ∈ P \ X`. -/
theorem isKNearestNeighbors_iff_sup' (M : α → β →₀ ℝ) (P : Set α) (p₀ : α) (k : ℕ)
    {X : Finset α} (hX : X.Nonempty) :
    IsKNearestNeighbors M P p₀ k X ↔
      (X : Set α) ⊆ P ∧ X.card = k ∧
        ∀ p' ∈ P, p' ∉ X →
          X.sup' hX (fun p ↦ embeddingDist M p p₀) ≤ embeddingDist M p' p₀ := by
  constructor
  · rintro ⟨hsub, hcard, hord⟩
    refine ⟨hsub, hcard, fun p' hp' hnot ↦ ?_⟩
    exact Finset.sup'_le hX _ fun p hp ↦ hord p hp p' hp' hnot
  · rintro ⟨hsub, hcard, hsup⟩
    refine ⟨hsub, hcard, fun p hp p' hp' hnot ↦ ?_⟩
    exact (Finset.le_sup' (fun x ↦ embeddingDist M x p₀) hp).trans (hsup p' hp' hnot)

/-- ScaNN threshold retrieval (`main.tex:303–308`): all points in `P` with distance at most `τ₀` to
`p₀`. -/
def scannThresholdNeighbors (M : α → β →₀ ℝ) (P : Set α) (p₀ : α) (τ₀ : ℝ) : Set α :=
  {p ∈ P | embeddingDist M p p₀ ≤ τ₀}

/-- Membership characterization for `scannThresholdNeighbors`. -/
theorem mem_scannThresholdNeighbors_iff (M : α → β →₀ ℝ) (P : Set α) (p₀ : α) (τ₀ : ℝ) {p : α} :
    p ∈ scannThresholdNeighbors M P p₀ τ₀ ↔ p ∈ P ∧ embeddingDist M p p₀ ≤ τ₀ := by
  rfl

/-- Threshold retrieval is monotone in the distance threshold `τ₀`. -/
@[gcongr]
theorem scannThresholdNeighbors_mono {M : α → β →₀ ℝ} {P : Set α} {p₀ : α} {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) :
    scannThresholdNeighbors M P p₀ τ₁ ⊆ scannThresholdNeighbors M P p₀ τ₂ :=
  fun _ ⟨hp, hle⟩ ↦ ⟨hp, hle.trans hτ⟩

/-- ScaNN negative-distance retrieval (`main.tex:458–460`): all points in `P` with strictly
negative distance to `p₀`. -/
def scannNegDistNeighbors (M : α → β →₀ ℝ) (P : Set α) (p₀ : α) : Set α :=
  {p ∈ P | embeddingDist M p p₀ < 0}

/-- Membership characterization for `scannNegDistNeighbors`. -/
theorem mem_scannNegDistNeighbors_iff (M : α → β →₀ ℝ) (P : Set α) (p₀ : α) {p : α} :
    p ∈ scannNegDistNeighbors M P p₀ ↔ p ∈ P ∧ embeddingDist M p p₀ < 0 := by
  rfl

/-- The loopless candidate graph induced by ScaNN negative-distance retrieval: two distinct points
are adjacent iff their negative dot-product distance is strictly negative. -/
def scannNegDistGraph (M : α → β →₀ ℝ) : SimpleGraph α where
  Adj p₁ p₂ := p₁ ≠ p₂ ∧ embeddingDist M p₁ p₂ < 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [embeddingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `scannNegDistGraph`. -/
theorem scannNegDistGraph_adj_iff (M : α → β →₀ ℝ) {p₁ p₂ : α} :
    (scannNegDistGraph M).Adj p₁ p₂ ↔ p₁ ≠ p₂ ∧ embeddingDist M p₁ p₂ < 0 := by
  rfl

end ScaNNQueries

section GraleAndEmbeddings

variable {α : Type*} {β : Type*}

/-- The inverted bucket of `b` in Grale (`main.tex:382–396`): all points in `P` assigned bucket ID
`b`. -/
def graleBucket (buckets : α → Finset β) (P : Set α) (b : β) : Set α :=
  {p ∈ P | b ∈ buckets p}

/-- Membership characterization for `graleBucket`. -/
theorem mem_graleBucket_iff (buckets : α → Finset β) (P : Set α) (b : β) {p : α} :
    p ∈ graleBucket buckets P b ↔ p ∈ P ∧ b ∈ buckets p := by
  rfl

/-- Finite inverted bucket of `b` in a finite dataset `P` (`main.tex:382–396`). -/
def graleBucketFinset [DecidableEq β] (buckets : α → Finset β) (P : Finset α) (b : β) : Finset α :=
  P.filter fun p ↦ b ∈ buckets p

/-- Membership characterization for `graleBucketFinset`. -/
theorem mem_graleBucketFinset_iff [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    (b : β) {p : α} :
    p ∈ graleBucketFinset buckets P b ↔ p ∈ P ∧ b ∈ buckets p := by
  simp [graleBucketFinset]

/-- Grale scoring pair relation (`main.tex:383, 463`): two points form a scoring pair if and only
if they share at least one bucket ID. -/
def IsGraleScoringPair (buckets : α → Finset β) (p₁ p₂ : α) : Prop :=
  ∃ b, b ∈ buckets p₁ ∧ b ∈ buckets p₂

/-- Characterization of `IsGraleScoringPair` in terms of bucket membership. -/
theorem isGraleScoringPair_iff (buckets : α → Finset β) {p₁ p₂ : α} :
    IsGraleScoringPair buckets p₁ p₂ ↔ ∃ b, b ∈ buckets p₁ ∧ b ∈ buckets p₂ := by
  rfl

/-- Symmetry of the Grale scoring pair relation. -/
theorem IsGraleScoringPair.symm {buckets : α → Finset β} {p₁ p₂ : α}
    (h : IsGraleScoringPair buckets p₁ p₂) : IsGraleScoringPair buckets p₂ p₁ :=
  let ⟨b, h₁, h₂⟩ := h
  ⟨b, h₂, h₁⟩

/-- Equivalence of `IsGraleScoringPair` with nonemptiness of the intersection of bucket finsets. -/
theorem isGraleScoringPair_iff_inter_nonempty [DecidableEq β] (buckets : α → Finset β)
    {p₁ p₂ : α} :
    IsGraleScoringPair buckets p₁ p₂ ↔ (buckets p₁ ∩ buckets p₂).Nonempty := by
  simp only [IsGraleScoringPair, Finset.Nonempty, Finset.mem_inter]

/-- The Grale candidate neighborhood of `p` in dataset `P`: all points in `P` forming a scoring
pair with `p` (`main.tex:382–384, 458–464`). -/
def graleNeighbors (buckets : α → Finset β) (P : Set α) (p : α) : Set α :=
  {q ∈ P | IsGraleScoringPair buckets q p}

/-- Membership characterization for `graleNeighbors`. -/
theorem mem_graleNeighbors_iff (buckets : α → Finset β) (P : Set α) (p : α) {q : α} :
    q ∈ graleNeighbors buckets P p ↔ q ∈ P ∧ IsGraleScoringPair buckets q p := by
  rfl

/-- The loopless Grale candidate graph: two distinct points are adjacent iff they share a bucket ID
(`main.tex:383–397`). -/
def graleGraph (buckets : α → Finset β) : SimpleGraph α where
  Adj p₁ p₂ := p₁ ≠ p₂ ∧ IsGraleScoringPair buckets p₁ p₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `graleGraph`. -/
theorem graleGraph_adj_iff (buckets : α → Finset β) {p₁ p₂ : α} :
    (graleGraph buckets).Adj p₁ p₂ ↔ p₁ ≠ p₂ ∧ IsGraleScoringPair buckets p₁ p₂ := by
  rfl

/-- Weighted sparse embedding generated from bucket IDs (`main.tex:411–420`, `477–480`): each point
`p` is mapped to the finite-support vector with weight `w b` on `b ∈ buckets p` and `0`
elsewhere. -/
noncomputable def weightedEmbedding (buckets : α → Finset β) (w : β → ℝ) (p : α) : β →₀ ℝ :=
  Finsupp.indicator (buckets p) fun b _ ↦ w b

/-- Value of `weightedEmbedding` on a bucket ID belonging to `buckets p`. -/
@[simp]
theorem weightedEmbedding_of_mem (buckets : α → Finset β) (w : β → ℝ) {p : α} {b : β}
    (hb : b ∈ buckets p) :
    weightedEmbedding buckets w p b = w b := by
  exact Finsupp.indicator_of_mem hb _

/-- Value of `weightedEmbedding` outside `buckets p`. -/
@[simp]
theorem weightedEmbedding_of_notMem (buckets : α → Finset β) (w : β → ℝ) {p : α} {b : β}
    (hb : b ∉ buckets p) :
    weightedEmbedding buckets w p b = 0 := by
  exact Finsupp.indicator_of_notMem hb _

/-- Support inclusion for `weightedEmbedding`. -/
theorem support_weightedEmbedding_subset (buckets : α → Finset β) (w : β → ℝ) (p : α) :
    (weightedEmbedding buckets w p).support ⊆ buckets p := by
  exact Finsupp.support_indicator_subset _ _

/-- Exact support of `weightedEmbedding` when `w` is nonzero on `buckets p`. -/
theorem support_weightedEmbedding_eq (buckets : α → Finset β) (w : β → ℝ) {p : α}
    (hw : ∀ b ∈ buckets p, w b ≠ 0) :
    (weightedEmbedding buckets w p).support = buckets p := by
  ext b
  rw [Finsupp.mem_support_iff]
  by_cases hb : b ∈ buckets p
  · simp [hb, hw b hb]
  · simp [hb]

/-- The binary `0/1` sparse embedding of Dynamic GUS (`main.tex:411–420`): weight `1.0` on every
bucket ID of `p` and `0.0` everywhere else. -/
noncomputable def indicatorEmbedding (buckets : α → Finset β) : α → β →₀ ℝ :=
  weightedEmbedding buckets fun _ ↦ 1

/-- The binary embedding is the constant-`1` specialization of `weightedEmbedding`. -/
theorem indicatorEmbedding_eq_weightedEmbedding (buckets : α → Finset β) :
    indicatorEmbedding buckets = weightedEmbedding buckets fun _ ↦ 1 := by
  rfl

/-- Value of `indicatorEmbedding` on a bucket ID of `p`. -/
@[simp]
theorem indicatorEmbedding_of_mem (buckets : α → Finset β) {p : α} {b : β}
    (hb : b ∈ buckets p) :
    indicatorEmbedding buckets p b = 1 := by
  exact weightedEmbedding_of_mem buckets _ hb

/-- Value of `indicatorEmbedding` outside `buckets p`. -/
@[simp]
theorem indicatorEmbedding_of_notMem (buckets : α → Finset β) {p : α} {b : β}
    (hb : b ∉ buckets p) :
    indicatorEmbedding buckets p b = 0 := by
  exact weightedEmbedding_of_notMem buckets _ hb

/-- The non-zero dimensions of `indicatorEmbedding buckets p` are precisely `buckets p`
(`main.tex:411`). -/
@[simp]
theorem support_indicatorEmbedding (buckets : α → Finset β) (p : α) :
    (indicatorEmbedding buckets p).support = buckets p := by
  exact support_weightedEmbedding_eq buckets (fun _ ↦ 1) fun _ _ ↦ one_ne_zero

/-- Condition from the generalization remark (`main.tex:467`): an embedding maps each point `p` to
a vector having strictly positive values in the entries indexed by its bucket IDs and zero in all
remaining dimensions. -/
def HasPositiveBucketSupport (buckets : α → Finset β) (M : α → β →₀ ℝ) : Prop :=
  ∀ p b, (b ∈ buckets p → 0 < M p b) ∧ (b ∉ buckets p → M p b = 0)

/-- Characterization of `HasPositiveBucketSupport` in terms of `Finsupp.support` and positivity. -/
theorem hasPositiveBucketSupport_iff (buckets : α → Finset β) (M : α → β →₀ ℝ) :
    HasPositiveBucketSupport buckets M ↔
      ∀ p, (M p).support = buckets p ∧ ∀ b ∈ buckets p, 0 < M p b := by
  constructor
  · intro h p
    refine ⟨?_, fun b hb ↦ (h p b).1 hb⟩
    ext b
    rw [Finsupp.mem_support_iff]
    by_cases hb : b ∈ buckets p
    · exact ⟨fun _ ↦ hb, fun _ ↦ ne_of_gt ((h p b).1 hb)⟩
    · simp [hb, (h p b).2 hb]
  · intro h p b
    refine ⟨fun hb ↦ (h p).2 b hb, fun hb ↦ ?_⟩
    have hnot : b ∉ (M p).support := by rwa [(h p).1]
    exact Finsupp.notMem_support_iff.mp hnot

/-- Every embedding satisfying `HasPositiveBucketSupport` is strictly positive on bucket IDs. -/
theorem HasPositiveBucketSupport.pos_of_mem {buckets : α → Finset β} {M : α → β →₀ ℝ}
    (hM : HasPositiveBucketSupport buckets M) {p : α} {b : β} (hb : b ∈ buckets p) :
    0 < M p b :=
  (hM p b).1 hb

/-- Every embedding satisfying `HasPositiveBucketSupport` vanishes outside bucket IDs. -/
theorem HasPositiveBucketSupport.eq_zero_of_notMem {buckets : α → Finset β} {M : α → β →₀ ℝ}
    (hM : HasPositiveBucketSupport buckets M) {p : α} {b : β} (hb : b ∉ buckets p) :
    M p b = 0 :=
  (hM p b).2 hb

/-- Every embedding satisfying `HasPositiveBucketSupport` is entrywise nonnegative. -/
theorem HasPositiveBucketSupport.nonneg {buckets : α → Finset β} {M : α → β →₀ ℝ}
    (hM : HasPositiveBucketSupport buckets M) (p : α) (b : β) : 0 ≤ M p b := by
  by_cases hb : b ∈ buckets p
  · exact le_of_lt (hM.pos_of_mem hb)
  · rw [hM.eq_zero_of_notMem hb]

/-- `weightedEmbedding` satisfies `HasPositiveBucketSupport` whenever `w` is strictly positive on
all assigned bucket IDs. -/
theorem hasPositiveBucketSupport_weightedEmbedding {buckets : α → Finset β} {w : β → ℝ}
    (hw : ∀ p b, b ∈ buckets p → 0 < w b) :
    HasPositiveBucketSupport buckets (weightedEmbedding buckets w) := by
  intro p b
  refine ⟨fun hb ↦ ?_, fun hb ↦ weightedEmbedding_of_notMem buckets w hb⟩
  rw [weightedEmbedding_of_mem buckets w hb]
  exact hw p b hb

/-- `indicatorEmbedding` satisfies `HasPositiveBucketSupport`. -/
theorem hasPositiveBucketSupport_indicatorEmbedding (buckets : α → Finset β) :
    HasPositiveBucketSupport buckets (indicatorEmbedding buckets) :=
  hasPositiveBucketSupport_weightedEmbedding fun _ _ _ ↦ zero_lt_one

/-- Number of points `N(b)` in a finite dataset `P` containing bucket ID `b` (`main.tex:478`). -/
def bucketCount [DecidableEq β] (buckets : α → Finset β) (P : Finset α) (b : β) : ℕ :=
  (graleBucketFinset buckets P b).card

/-- `bucketCount` equals the cardinality of `graleBucketFinset`. -/
theorem bucketCount_eq_card_graleBucketFinset [DecidableEq β] (buckets : α → Finset β)
    (P : Finset α) (b : β) :
    bucketCount buckets P b = (graleBucketFinset buckets P b).card := by
  rfl

/-- `bucketCount` is bounded above by `P.card`. -/
theorem bucketCount_le_card [DecidableEq β] (buckets : α → Finset β) (P : Finset α) (b : β) :
    bucketCount buckets P b ≤ P.card := by
  exact Finset.card_filter_le P _

/-- If `p ∈ P` has bucket ID `b`, then `0 < bucketCount buckets P b`. -/
theorem bucketCount_pos_of_mem [DecidableEq β] {buckets : α → Finset β} {P : Finset α} {p : α}
    {b : β} (hp : p ∈ P) (hb : b ∈ buckets p) :
    0 < bucketCount buckets P b := by
  exact Finset.card_pos.mpr ⟨p, (mem_graleBucketFinset_iff buckets P b).mpr ⟨hp, hb⟩⟩

/-- Bucket IDs retained after filtering by a predicate `keep` (`main.tex:475`). -/
def filteredBuckets (buckets : α → Finset β) (keep : β → Prop) [DecidablePred keep]
    (p : α) : Finset β :=
  (buckets p).filter keep

/-- Membership characterization for `filteredBuckets`. -/
theorem mem_filteredBuckets_iff (buckets : α → Finset β) (keep : β → Prop) [DecidablePred keep]
    {p : α} {b : β} :
    b ∈ filteredBuckets buckets keep p ↔ b ∈ buckets p ∧ keep b := by
  exact Finset.mem_filter

/-- Predicate characterizing non-overly-popular buckets at threshold fraction `θ`
(`main.tex:475`): at most a `θ` fraction of points in `P` contain bucket `b`. -/
def IsWithinPopularityThreshold [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    (θ : ℝ) (b : β) : Prop :=
  (bucketCount buckets P b : ℝ) ≤ θ * (P.card : ℝ)

/-- Characterization of `IsWithinPopularityThreshold`. -/
theorem isWithinPopularityThreshold_iff [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    (θ : ℝ) (b : β) :
    IsWithinPopularityThreshold buckets P θ b ↔
      (bucketCount buckets P b : ℝ) ≤ θ * (P.card : ℝ) := by
  rfl

/-- Inverse Document Frequency (IDF) weight of bucket ID `b` on dataset `P` (`main.tex:478–479`):
`log (|P| / N(b))`. -/
noncomputable def idfWeight [DecidableEq β] (buckets : α → Finset β) (P : Finset α) (b : β) : ℝ :=
  Real.log ((P.card : ℝ) / (bucketCount buckets P b : ℝ))

/-- Exact formula for `idfWeight`. -/
theorem idfWeight_eq_log_div [DecidableEq β] (buckets : α → Finset β) (P : Finset α) (b : β) :
    idfWeight buckets P b = Real.log ((P.card : ℝ) / (bucketCount buckets P b : ℝ)) := by
  rfl

/-- Sparse embedding with IDF weights (`main.tex:477–480`). -/
noncomputable def idfEmbedding [DecidableEq β] (buckets : α → Finset β) (P : Finset α) :
    α → β →₀ ℝ :=
  weightedEmbedding buckets (idfWeight buckets P)

/-- `idfEmbedding` is `weightedEmbedding` instantiated with `idfWeight`. -/
theorem idfEmbedding_eq_weightedEmbedding [DecidableEq β] (buckets : α → Finset β) (P : Finset α) :
    idfEmbedding buckets P = weightedEmbedding buckets (idfWeight buckets P) := by
  rfl

/-- Value of `idfEmbedding` on a bucket ID of `p`. -/
@[simp]
theorem idfEmbedding_of_mem [DecidableEq β] (buckets : α → Finset β) (P : Finset α) {p : α} {b : β}
    (hb : b ∈ buckets p) :
    idfEmbedding buckets P p b = idfWeight buckets P b := by
  exact weightedEmbedding_of_mem buckets _ hb

/-- Value of `idfEmbedding` outside `buckets p`. -/
@[simp]
theorem idfEmbedding_of_notMem [DecidableEq β] (buckets : α → Finset β) (P : Finset α) {p : α}
    {b : β} (hb : b ∉ buckets p) :
    idfEmbedding buckets P p b = 0 := by
  exact weightedEmbedding_of_notMem buckets _ hb

/-- Truncated IDF weight (`IDF-S`, `main.tex:526`): uses the exact IDF weight for buckets in
`topBuckets` and a constant `fallback` weight (the `x`-th highest IDF weight) for all remaining
buckets. -/
noncomputable def truncatedIdfWeight [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    (topBuckets : Finset β) (fallback : ℝ) (b : β) : ℝ :=
  if b ∈ topBuckets then idfWeight buckets P b else fallback

/-- Value of `truncatedIdfWeight` on a bucket in `topBuckets`. -/
@[simp]
theorem truncatedIdfWeight_of_mem [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    (topBuckets : Finset β) (fallback : ℝ) {b : β} (hb : b ∈ topBuckets) :
    truncatedIdfWeight buckets P topBuckets fallback b = idfWeight buckets P b := by
  simp [truncatedIdfWeight, hb]

/-- Value of `truncatedIdfWeight` outside `topBuckets`. -/
@[simp]
theorem truncatedIdfWeight_of_notMem [DecidableEq β] (buckets : α → Finset β) (P : Finset α)
    (topBuckets : Finset β) (fallback : ℝ) {b : β} (hb : b ∉ topBuckets) :
    truncatedIdfWeight buckets P topBuckets fallback b = fallback := by
  simp [truncatedIdfWeight, hb]

end GraleAndEmbeddings

end Papers.arxiv_2507_10139
