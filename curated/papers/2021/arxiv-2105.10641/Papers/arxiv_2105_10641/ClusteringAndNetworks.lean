module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Hamid R. Rabiee, Usman A. Khan, "Analysis of Contractions
   in System Graphs: Application to State Estimation", arXiv:2105.10641 (v1),
   https://arxiv.org/abs/2105.10641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2105_10641.MatchingTheory

/-!
# Global Clustering Coefficient, Scale-Free Network Contractions, and Power-Grid Link Addition

This module formalizes the global clustering coefficient $\mathrm{GCC} = \frac{3 \cdot tr}{trp}$,
contraction prevalence metrics (number of contractions, total contraction size, average contraction
size, average node degree), preferential-attachment linking probabilities, equal average degree of
Scale-Free (SF) and Clustered Scale-Free (CSF) networks under $m = m_r + m_s$, link-addition
monotonicity and strict contraction reduction, and concrete intended-domain benchmarks from
Section 4 and Section 5 of Doostmohammadian et al.,
*Analysis of Contractions in System Graphs: Application to State Estimation* (`arXiv:2105.10641v1`),
under standard Lean axioms:

1. **Global clustering coefficient $\mathrm{GCC} = \frac{3 \cdot tr}{trp}$**:
   `openTripletCount`, `two_mul_openTripletCount_eq_wedgeCount`, `triangleCount`,
   `six_mul_triangleCount_eq_orderedTriangleCount`, `paperGCC`,
   `paperGCC_eq_globalClusteringCoeff`, `paperGCC_nonneg`, `paperGCC_le_one`, and
   `paperGCC_eq_zero_of_isAcyclic`.
2. **Contraction prevalence metrics and average node degree**:
   `numContractions`, `totalContractionSize`, `avgContractionSize`, `avgContractionSize_nonneg`,
   `numContractions_le_totalContractionSize`, `one_le_avgContractionSize`,
   `avgContractionSize_le_card_univ`, `avgNodeDegree`, and
   `avgNodeDegree_eq_two_mul_card_edgeFinset_div`.
3. **Preferential attachment and SF vs. CSF equal average degree**:
   `preferentialAttachmentProb`, `preferentialAttachmentProb_nonneg`,
   `preferentialAttachmentProb_eq_div_two_mul_card_edgeFinset`,
   `sum_preferentialAttachmentProb_eq_one`, `preferentialAttachmentProb_le_iff_degree_le`,
   `avgNodeDegree_eq_of_card_edgeFinset_eq`, and `sf_csf_equal_avgNodeDegree_of_add_eq`.
4. **Link-addition monotonicity and contraction reduction**:
   `card_maxMatching_le_of_le`, `numContractions_le_of_le`,
   `numContractions_lt_of_add_arc_between_unmatched`, and
   `numContractions_add_undirected_edge_le_sub_two`.
5. **Intended-domain SF vs. CSF and power-grid triad link-addition benchmarks**:
   `sfSampleGraph`, `csfSampleGraph`, `sf_vs_csf_contraction_prevalence_comparison`,
   `gridBeforeLinkAddition`, `gridAfterLinkAddition`, and
   `grid_link_addition_reduces_contractions_and_increases_gcc`.

## Main declarations

- `Papers.arxiv_2105_10641.openTripletCount`,
  `Papers.arxiv_2105_10641.two_mul_openTripletCount_eq_wedgeCount`,
  `Papers.arxiv_2105_10641.triangleCount`,
  `Papers.arxiv_2105_10641.six_mul_triangleCount_eq_orderedTriangleCount`,
  `Papers.arxiv_2105_10641.paperGCC`,
  `Papers.arxiv_2105_10641.paperGCC_eq_globalClusteringCoeff`
- `Papers.arxiv_2105_10641.numContractions`,
  `Papers.arxiv_2105_10641.totalContractionSize`,
  `Papers.arxiv_2105_10641.avgContractionSize`,
  `Papers.arxiv_2105_10641.one_le_avgContractionSize`,
  `Papers.arxiv_2105_10641.avgContractionSize_le_card_univ`,
  `Papers.arxiv_2105_10641.avgNodeDegree`,
  `Papers.arxiv_2105_10641.avgNodeDegree_eq_two_mul_card_edgeFinset_div`
- `Papers.arxiv_2105_10641.preferentialAttachmentProb`,
  `Papers.arxiv_2105_10641.sum_preferentialAttachmentProb_eq_one`,
  `Papers.arxiv_2105_10641.preferentialAttachmentProb_le_iff_degree_le`,
  `Papers.arxiv_2105_10641.sf_csf_equal_avgNodeDegree_of_add_eq`
- `Papers.arxiv_2105_10641.card_maxMatching_le_of_le`,
  `Papers.arxiv_2105_10641.numContractions_le_of_le`,
  `Papers.arxiv_2105_10641.numContractions_lt_of_add_arc_between_unmatched`,
  `Papers.arxiv_2105_10641.numContractions_add_undirected_edge_le_sub_two`
- `Papers.arxiv_2105_10641.sfSampleGraph`,
  `Papers.arxiv_2105_10641.csfSampleGraph`,
  `Papers.arxiv_2105_10641.sf_vs_csf_contraction_prevalence_comparison`,
  `Papers.arxiv_2105_10641.gridBeforeLinkAddition`,
  `Papers.arxiv_2105_10641.gridAfterLinkAddition`,
  `Papers.arxiv_2105_10641.grid_link_addition_reduces_contractions_and_increases_gcc`

## Source correspondence

- `Contraction_conf2.tex`: Section 4 (`\label{sec_SF}`, lines
  158–200, Footnote 1, Fig. 1 `\label{fig_SF_CSF}`, Table 1 `\label{tab_SF}`) and Section 5
  (`\label{sec_power}`, lines 203–231, Fig. 2 `\label{fig_grid}`, Table 2 `\label{tab_power}`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation SimpleGraph

namespace Papers.arxiv_2105_10641

/-! ### 1. Global Clustering Coefficient $\mathrm{GCC} = \frac{3 \cdot tr}{trp}$ -/

section GlobalClusteringCoefficient
variable {V : Type*}

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  · rw [Nat.add_sub_cancel, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
      Nat.mul_div_cancel_left _ (by omega)]

/-- The number of connected open triplets $trp = \sum_{v \in V} \binom{\deg(v)}{2}$ in a finite
simple graph `G`. -/
def openTripletCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, (G.degree v).choose 2

/-- Definitional unfolding of `openTripletCount`. -/
lemma openTripletCount_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    openTripletCount G = ∑ v : V, (G.degree v).choose 2 := rfl

/-- Twice the open triplet count $trp$ equals `G.wedgeCount`. -/
theorem two_mul_openTripletCount_eq_wedgeCount [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 2 * openTripletCount G = G.wedgeCount := by
  rw [openTripletCount, SimpleGraph.wedgeCount_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ two_mul_choose_two (G.degree v)

/-- The open triplet count $trp$ equals `G.wedgeCount / 2`. -/
theorem openTripletCount_eq_wedgeCount_div_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : openTripletCount G = G.wedgeCount / 2 := by
  rw [← two_mul_openTripletCount_eq_wedgeCount, Nat.mul_div_right _ (by omega)]

/-- The number of unordered triangles $tr$ in a finite simple graph `G`, defined as the number of
3-cliques `(G.cliqueFinset 3).card`. -/
def triangleCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (G.cliqueFinset 3).card

/-- Definitional unfolding of `triangleCount`. -/
lemma triangleCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    triangleCount G = (G.cliqueFinset 3).card := rfl

private def orderedTriplesOfFinset [DecidableEq V] (s : Finset V) : Finset (V × V × V) :=
  s.biUnion fun u ↦ (s.erase u).biUnion fun v ↦ ((s.erase u).erase v).image fun w ↦ (u, v, w)

private lemma mem_orderedTriplesOfFinset [DecidableEq V] {s : Finset V} {t : V × V × V} :
    t ∈ orderedTriplesOfFinset s ↔
      t.1 ∈ s ∧ t.2.1 ∈ s ∧ t.2.2 ∈ s ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  rcases t with ⟨u, v, w⟩
  simp only [orderedTriplesOfFinset, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, ⟨hba, hb⟩, c, ⟨hcb, hca, hc⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, Ne.symm hba, Ne.symm hca, Ne.symm hcb⟩
  · rintro ⟨hu, hv, hw, huv, huw, hvw⟩
    exact ⟨u, hu, v, ⟨Ne.symm huv, hv⟩, w, ⟨Ne.symm hvw, Ne.symm huw, hw⟩, rfl, rfl, rfl⟩

private lemma card_orderedTriplesOfFinset_of_card_eq_three [DecidableEq V] {s : Finset V}
    (hs : s.card = 3) : (orderedTriplesOfFinset s).card = 6 := by
  rw [orderedTriplesOfFinset, Finset.card_biUnion]
  · have hinner : ∀ u ∈ s,
        ((s.erase u).biUnion fun v ↦ ((s.erase u).erase v).image fun w ↦ (u, v, w)).card = 2 := by
      intro u hu
      have hcard_u : (s.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hs]
      rw [Finset.card_biUnion]
      · have hleaf : ∀ v ∈ s.erase u,
            (((s.erase u).erase v).image fun w ↦ (u, v, w)).card = 1 := by
          intro v hv
          have hinj : Function.Injective (fun w : V ↦ (u, v, w)) :=
            fun _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
          rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hv, hcard_u]
        rw [Finset.sum_congr rfl hleaf, Finset.sum_const, smul_eq_mul, mul_one, hcard_u]
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rw [Finset.mem_image] at hx₁ hx₂
        rcases hx₁ with ⟨w₁, _, rfl⟩
        rcases hx₂ with ⟨w₂, _, heq⟩
        exact hne (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hs]
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨v₁, _, w₁, _, rfl⟩
    rcases hx₂ with ⟨v₂, _, w₂, _, heq⟩
    exact hne (Prod.ext_iff.mp heq).1.symm

private lemma finset_eq_of_mem_orderedTriplesOfFinset_of_card_eq_three [DecidableEq V]
    {s : Finset V} (hs : s.card = 3) {t : V × V × V} (ht : t ∈ orderedTriplesOfFinset s) :
    ({t.1, t.2.1, t.2.2} : Finset V) = s := by
  rcases mem_orderedTriplesOfFinset.mp ht with ⟨h1, h2, h3, h12, h13, h23⟩
  have hsub : ({t.1, t.2.1, t.2.2} : Finset V) ⊆ s := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({t.1, t.2.1, t.2.2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Six times the number of unordered triangles $tr$ equals `G.orderedTriangleCount`. -/
theorem six_mul_triangleCount_eq_orderedTriangleCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * triangleCount G = G.orderedTriangleCount := by
  have hord : G.orderedTriangleCount =
      (Finset.univ.filter fun t : V × V × V ↦
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1).card := by
    simp only [SimpleGraph.orderedTriangleCount_def, SimpleGraph.triangleCountAt_def,
      Finset.card_filter]
    rw [Finset.sum_comm
        (f := fun v u ↦ ∑ w : V, if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then 1 else 0),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ ↦ (Fintype.sum_prod_type (f := fun p : V × V ↦
      if G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 u then 1 else 0)).symm
  have hbiUnion : (Finset.univ.filter fun t : V × V × V ↦
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1) =
      (G.cliqueFinset 3).biUnion orderedTriplesOfFinset := by
    ext ⟨u, v, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
    refine ⟨fun ⟨huv, hvw, hwu⟩ ↦ ?_, ?_⟩
    · refine ⟨{u, v, w}, ⟨u, v, w, huv, hwu.symm, hvw, rfl⟩, ?_⟩
      rw [mem_orderedTriplesOfFinset]
      simp [huv.ne, hwu.ne.symm, hvw.ne]
    · rintro ⟨s, ⟨a, b, c, hab, hac, hbc, rfl⟩, ht⟩
      have hcl : G.IsNClique 3 {a, b, c} :=
        SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
      rcases mem_orderedTriplesOfFinset.mp ht with ⟨hu, hv, hw, huv, huw, hvw⟩
      exact ⟨hcl.1 hu hv huv, hcl.1 hv hw hvw, hcl.1 hw hu (Ne.symm huw)⟩
  rw [hord, hbiUnion, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun s hs ↦
      card_orderedTriplesOfFinset_of_card_eq_three (SimpleGraph.mem_cliqueFinset_iff.mp hs).2,
      Finset.sum_const, smul_eq_mul, mul_comm, triangleCount]
  · intro s₁ hs₁ s₂ hs₂ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
    have h₁ := finset_eq_of_mem_orderedTriplesOfFinset_of_card_eq_three
      (SimpleGraph.mem_cliqueFinset_iff.mp hs₁).2 ht₁
    have h₂ := finset_eq_of_mem_orderedTriplesOfFinset_of_card_eq_three
      (SimpleGraph.mem_cliqueFinset_iff.mp hs₂).2 ht₂
    exact h₁.symm.trans h₂

/-- The number of unordered triangles $tr$ equals `G.orderedTriangleCount / 6`. -/
theorem triangleCount_eq_orderedTriangleCount_div_six [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    triangleCount G = G.orderedTriangleCount / 6 := by
  rw [← six_mul_triangleCount_eq_orderedTriangleCount, Nat.mul_div_right _ (by omega)]

/-- The global clustering coefficient $\mathrm{GCC} = \frac{3 \cdot tr}{trp}$ defined as the ratio
of three times the number of unordered triangles $tr$ to the number of connected open triplets
$trp$. -/
noncomputable def paperGCC [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (3 * (triangleCount G : ℝ)) / (openTripletCount G : ℝ)

/-- Definitional unfolding of `paperGCC`. -/
lemma paperGCC_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    paperGCC G = (3 * (triangleCount G : ℝ)) / (openTripletCount G : ℝ) := rfl

/-- The formula $\mathrm{GCC} = \frac{3 \cdot tr}{trp}$ (`paperGCC G`) coincides with
`G.globalClusteringCoeff`. -/
theorem paperGCC_eq_globalClusteringCoeff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : paperGCC G = G.globalClusteringCoeff := by
  rw [paperGCC, SimpleGraph.globalClusteringCoeff_def,
    ← two_mul_openTripletCount_eq_wedgeCount G,
    ← six_mul_triangleCount_eq_orderedTriangleCount G]
  push_cast
  have hmul : (6 : ℝ) * (triangleCount G : ℝ) = 2 * (3 * (triangleCount G : ℝ)) := by ring
  rw [hmul, mul_div_mul_left _ _ (by norm_num)]

/-- The global clustering coefficient `paperGCC G` is nonnegative. -/
theorem paperGCC_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ paperGCC G := by
  rw [paperGCC_eq_globalClusteringCoeff]; exact G.globalClusteringCoeff_nonneg

/-- The global clustering coefficient `paperGCC G` is at most `1`. -/
theorem paperGCC_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    paperGCC G ≤ 1 := by
  rw [paperGCC_eq_globalClusteringCoeff]; exact G.globalClusteringCoeff_le_one

/-- Every finite acyclic graph has `paperGCC G = 0`. -/
theorem paperGCC_eq_zero_of_isAcyclic [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) : paperGCC G = 0 := by
  rw [paperGCC_eq_globalClusteringCoeff]; exact hG.globalClusteringCoeff_eq_zero

end GlobalClusteringCoefficient

/-! ### 2. Contraction Prevalence Metrics and Average Node Degree -/

section ContractionMetrics
variable {V : Type*}

/-- The number of contractions $|\mathcal{C}| = |\delta \mathcal{M}|$ associated to a matching `M`.
-/
def numContractions [Fintype V] [DecidableEq V] (M : Finset (V × V)) : ℕ :=
  (unmatchedPlus M).card

/-- Definitional unfolding of `numContractions`. -/
lemma numContractions_def [Fintype V] [DecidableEq V] (M : Finset (V × V)) :
    numContractions M = (unmatchedPlus M).card := rfl

/-- The cardinality of `contractionFamily D M` equals `numContractions M`. -/
@[simp, grind =] theorem card_contractionFamily_eq_numContractions [Fintype V] [DecidableEq V]
    (D : Digraph V) (M : Finset (V × V)) :
    (contractionFamily D M).card = numContractions M :=
  card_contractionFamily D M

/-- For a system matching `M`, `numContractions M = Fintype.card V - M.card`. -/
theorem IsSystemMatching.numContractions_eq_sub [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) :
    numContractions M = Fintype.card V - M.card :=
  hM.card_unmatchedPlus

/-- The sum of the sizes of all contractions $\sum_{v \in \delta \mathcal{M}} |\mathcal{C}_v|$. -/
noncomputable def totalContractionSize [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) : ℕ :=
  ∑ v ∈ unmatchedPlus M, (contractionFinset D M v).card

/-- Definitional unfolding of `totalContractionSize`. -/
lemma totalContractionSize_def [Fintype V] [DecidableEq V] (D : Digraph V) (M : Finset (V × V)) :
    totalContractionSize D M = ∑ v ∈ unmatchedPlus M, (contractionFinset D M v).card := rfl

/-- Since every contraction has size at least `1`, `numContractions M ≤ totalContractionSize D M`.
-/
theorem numContractions_le_totalContractionSize [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) : numContractions M ≤ totalContractionSize D M := by
  rw [numContractions, Finset.card_eq_sum_ones, totalContractionSize]
  exact Finset.sum_le_sum fun v _ ↦ one_le_card_contractionFinset D M v

/-- Since every contraction has size at most `|V|`,
`totalContractionSize D M ≤ numContractions M * Fintype.card V`. -/
theorem totalContractionSize_le_mul_card_univ [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) : totalContractionSize D M ≤ numContractions M * Fintype.card V := by
  rw [totalContractionSize, numContractions, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v _ ↦ Finset.card_le_univ _

/-- The average size of a contraction
$\frac{1}{|\delta \mathcal{M}|} \sum_{v \in \delta \mathcal{M}} |\mathcal{C}_v|$. -/
noncomputable def avgContractionSize [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) : ℝ :=
  (totalContractionSize D M : ℝ) / (numContractions M : ℝ)

/-- Definitional unfolding of `avgContractionSize`. -/
lemma avgContractionSize_def [Fintype V] [DecidableEq V] (D : Digraph V) (M : Finset (V × V)) :
    avgContractionSize D M = (totalContractionSize D M : ℝ) / (numContractions M : ℝ) := rfl

/-- The average contraction size is nonnegative. -/
theorem avgContractionSize_nonneg [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) : 0 ≤ avgContractionSize D M := by
  rw [avgContractionSize]; positivity

/-- When there is at least one unmatched node (`(unmatchedPlus M).Nonempty`), the average
contraction size is at least `1`. -/
theorem one_le_avgContractionSize [Fintype V] [DecidableEq V] (D : Digraph V)
    {M : Finset (V × V)} (h : (unmatchedPlus M).Nonempty) :
    1 ≤ avgContractionSize D M := by
  rw [avgContractionSize, one_le_div₀ (by exact_mod_cast h.card_pos)]
  exact_mod_cast numContractions_le_totalContractionSize D M

/-- The average contraction size is bounded above by the total number of nodes `Fintype.card V`. -/
theorem avgContractionSize_le_card_univ [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) : avgContractionSize D M ≤ Fintype.card V := by
  rw [avgContractionSize]
  by_cases h : numContractions M = 0
  · rw [h, Nat.cast_zero, div_zero]; exact Nat.cast_nonneg _
  · rw [div_le_iff₀ (by positivity)]
    rw [mul_comm]
    exact_mod_cast totalContractionSize_le_mul_card_univ D M

/-- The average node degree $\frac{1}{|V|} \sum_{v \in V} \deg(v)$ of a finite simple graph `G`. -/
noncomputable def avgNodeDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `avgNodeDegree`. -/
lemma avgNodeDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgNodeDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- The average node degree of a finite simple graph is nonnegative. -/
theorem avgNodeDegree_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ avgNodeDegree G :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Handshaking formula for the average node degree:
$\mathrm{avgNodeDegree}(G) = \frac{2 |E(G)|}{|V|}$. -/
theorem avgNodeDegree_eq_two_mul_card_edgeFinset_div [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    avgNodeDegree G = (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by
  rw [avgNodeDegree]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

end ContractionMetrics

/-! ### 3. Preferential Attachment and SF vs. CSF Equal Average Degree -/

section PreferentialAttachment
variable {V : Type*}

/-- The preferential-attachment linking probability
$\Pi(v) = \frac{\deg(v)}{\sum_{u \in V} \deg(u)}$ of an existing node `v` in a finite simple
graph `G`. -/
noncomputable def preferentialAttachmentProb [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℝ :=
  (G.degree v : ℝ) / (∑ u : V, (G.degree u : ℝ))

/-- Definitional unfolding of `preferentialAttachmentProb`. -/
lemma preferentialAttachmentProb_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    preferentialAttachmentProb G v = (G.degree v : ℝ) / (∑ u : V, (G.degree u : ℝ)) := rfl

/-- The preferential-attachment linking probability is nonnegative. -/
theorem preferentialAttachmentProb_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : 0 ≤ preferentialAttachmentProb G v :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- The preferential-attachment probability equals $\frac{\deg(v)}{2 |E(G)|}$. -/
theorem preferentialAttachmentProb_eq_div_two_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    preferentialAttachmentProb G v = (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [preferentialAttachmentProb]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- On any graph with at least one edge, the preferential-attachment probabilities sum to `1`. -/
theorem sum_preferentialAttachmentProb_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    ∑ v : V, preferentialAttachmentProb G v = 1 := by
  have hsum : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hpos : (0 : ℝ) < ∑ u : V, (G.degree u : ℝ) := by
    rw [hsum]; exact mul_pos two_pos (Nat.cast_pos.mpr hne.card_pos)
  simp only [preferentialAttachmentProb_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ (ne_of_gt hpos)]

/-- Hub preference under preferential attachment: a node `v` has at least as large a linking
probability as `u` if and only if $\deg(u) \le \deg(v)$. -/
theorem preferentialAttachmentProb_le_iff_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) (u v : V) :
    preferentialAttachmentProb G u ≤ preferentialAttachmentProb G v ↔
      G.degree u ≤ G.degree v := by
  have hsum : (∑ w : V, (G.degree w : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hpos : (0 : ℝ) < ∑ w : V, (G.degree w : ℝ) := by
    rw [hsum]; exact mul_pos two_pos (Nat.cast_pos.mpr hne.card_pos)
  rw [preferentialAttachmentProb, preferentialAttachmentProb, div_le_div_iff_of_pos_right hpos,
    Nat.cast_le]

/-- Strict hub preference under preferential attachment: a node `v` has strictly larger linking
probability than `u` if and only if $\deg(u) < \deg(v)$. -/
theorem preferentialAttachmentProb_lt_iff_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) (u v : V) :
    preferentialAttachmentProb G u < preferentialAttachmentProb G v ↔
      G.degree u < G.degree v := by
  have hsum : (∑ w : V, (G.degree w : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hpos : (0 : ℝ) < ∑ w : V, (G.degree w : ℝ) := by
    rw [hsum]; exact mul_pos two_pos (Nat.cast_pos.mpr hne.card_pos)
  rw [preferentialAttachmentProb, preferentialAttachmentProb, div_lt_div_iff_of_pos_right hpos,
    Nat.cast_lt]

/-- Two graphs on the same finite vertex set with the same number of edges have the same average
node degree. -/
theorem avgNodeDegree_eq_of_card_edgeFinset_eq [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁.edgeFinset.card = G₂.edgeFinset.card) :
    avgNodeDegree G₁ = avgNodeDegree G₂ := by
  rw [avgNodeDegree_eq_two_mul_card_edgeFinset_div, avgNodeDegree_eq_two_mul_card_edgeFinset_div,
    h]

/-- Equal average node degree of Scale-Free (SF) and Clustered Scale-Free (CSF) networks grown from
a seed of $e_0$ edges over $T$ steps when $m = m_r + m_s$. -/
theorem sf_csf_equal_avgNodeDegree_of_add_eq [Fintype V] {G_SF G_CSF : SimpleGraph V}
    [DecidableRel G_SF.Adj] [DecidableRel G_CSF.Adj] {e₀ T m m_r m_s : ℕ}
    (hm : m = m_r + m_s)
    (hSF : G_SF.edgeFinset.card = e₀ + T * m)
    (hCSF : G_CSF.edgeFinset.card = e₀ + T * (m_r + m_s)) :
    G_SF.edgeFinset.card = G_CSF.edgeFinset.card ∧
      avgNodeDegree G_SF = avgNodeDegree G_CSF := by
  have hcard : G_SF.edgeFinset.card = G_CSF.edgeFinset.card := by rw [hSF, hCSF, hm]
  exact ⟨hcard, avgNodeDegree_eq_of_card_edgeFinset_eq hcard⟩

end PreferentialAttachment

/-! ### 4. Link-Addition Monotonicity and Contraction Reduction -/

section LinkAddition
variable {V : Type*}

/-- Adding directed links to a system graph (`D₁ ≤ D₂`) never decreases the size of a maximum
matching. -/
theorem card_maxMatching_le_of_le {D₁ D₂ : Digraph V} {M₁ M₂ : Finset (V × V)}
    (hle : D₁ ≤ D₂) (hM₁ : IsMaxSystemMatching D₁ M₁) (hM₂ : IsMaxSystemMatching D₂ M₂) :
    M₁.card ≤ M₂.card :=
  hM₂.card_le (hM₁.isSystemMatching.mono hle)

/-- Adding directed links to a system graph (`D₁ ≤ D₂`) never increases the number of unmatched
nodes / contractions (`numContractions M₂ ≤ numContractions M₁`). -/
theorem numContractions_le_of_le [Fintype V] [DecidableEq V] {D₁ D₂ : Digraph V}
    {M₁ M₂ : Finset (V × V)} (hle : D₁ ≤ D₂) (hM₁ : IsMaxSystemMatching D₁ M₁)
    (hM₂ : IsMaxSystemMatching D₂ M₂) :
    numContractions M₂ ≤ numContractions M₁ := by
  rw [hM₁.1.numContractions_eq_sub, hM₂.1.numContractions_eq_sub]
  exact Nat.sub_le_sub_left (card_maxMatching_le_of_le hle hM₁ hM₂) _

/-- Adding an arc $(u, v)$ from an unmatched tail node $u \in \delta \mathcal{M}_1$ to an
unmatched head node $v \in \mathcal{V}^- \setminus \partial \mathcal{M}_1^-$ strictly increases
the maximum matching size and strictly reduces the number of contractions by at least `1`. -/
theorem numContractions_lt_of_add_arc_between_unmatched [Fintype V] [DecidableEq V]
    {D₁ D₂ : Digraph V} {M₁ M₂ : Finset (V × V)} {u v : V} (hle : D₁ ≤ D₂)
    (hM₁ : IsMaxSystemMatching D₁ M₁) (hM₂ : IsMaxSystemMatching D₂ M₂)
    (hu : u ∈ unmatchedPlus M₁) (hv : v ∈ unmatchedMinus M₁) (hadj : D₂.Adj u v) :
    M₁.card + 1 ≤ M₂.card ∧ numContractions M₂ + 1 ≤ numContractions M₁ := by
  obtain ⟨hM_ins, hcard_ins⟩ :=
    (hM₁.1.mono hle).insert_of_mem_unmatchedPlus_of_mem_unmatchedMinus hu hv hadj
  have hle_card : M₁.card + 1 ≤ M₂.card := hcard_ins ▸ hM₂.card_le hM_ins
  have hM₂_le : M₂.card ≤ Fintype.card V := hM₂.1.card_le_card_univ
  rw [hM₁.1.numContractions_eq_sub, hM₂.1.numContractions_eq_sub]
  exact ⟨hle_card, by omega⟩

/-- Adding an undirected transmission line $\{u, v\}$ between two distinct nodes $u, v$ that are
unmatched in both $\mathcal{V}^+$ and $\mathcal{V}^-$ increases the maximum matching size by at
least `2` and reduces the number of unmatched nodes / contractions by at least `2`. -/
theorem numContractions_add_undirected_edge_le_sub_two [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} {M₁ M₂ : Finset (V × V)} {u v : V} (hle : G₁ ≤ G₂)
    (hM₁ : IsMaxSystemMatching G₁.toDigraph M₁) (hM₂ : IsMaxSystemMatching G₂.toDigraph M₂)
    (hu_plus : u ∈ unmatchedPlus M₁) (hu_minus : u ∈ unmatchedMinus M₁)
    (hv_plus : v ∈ unmatchedPlus M₁) (hv_minus : v ∈ unmatchedMinus M₁) (hadj : G₂.Adj u v) :
    M₁.card + 2 ≤ M₂.card ∧ numContractions M₂ + 2 ≤ numContractions M₁ := by
  have hle_digraph : G₁.toDigraph ≤ G₂.toDigraph := fun _ _ h ↦ hle h
  have hne : u ≠ v := hadj.ne
  obtain ⟨hM', hcard'⟩ :=
    (hM₁.1.mono hle_digraph).insert_of_mem_unmatchedPlus_of_mem_unmatchedMinus
      hu_plus hv_minus hadj
  have hv_plus' : v ∈ unmatchedPlus (insert (u, v) M₁) := by
    rw [unmatchedPlus_insert]; exact Finset.mem_erase.mpr ⟨hne.symm, hv_plus⟩
  have hu_minus' : u ∈ unmatchedMinus (insert (u, v) M₁) := by
    rw [unmatchedMinus_insert]; exact Finset.mem_erase.mpr ⟨hne, hu_minus⟩
  obtain ⟨hM'', hcard''⟩ :=
    hM'.insert_of_mem_unmatchedPlus_of_mem_unmatchedMinus hv_plus' hu_minus' hadj.symm
  have hle_card : M₁.card + 2 ≤ M₂.card := by
    have h := hM₂.card_le hM''
    omega
  have hM₂_le : M₂.card ≤ Fintype.card V := hM₂.1.card_le_card_univ
  rw [hM₁.1.numContractions_eq_sub, hM₂.1.numContractions_eq_sub]
  exact ⟨hle_card, by omega⟩

end LinkAddition

/-! ### 5. Concrete Benchmarks for Scale-Free vs. Clustered Scale-Free and Power Networks -/

section Benchmarks
variable {V : Type*}

/-- Local decidability of adjacency in `G.toDigraph` when `G.Adj` is decidable. -/
local instance instDecidableRelToDigraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.toDigraph.Adj :=
  ‹DecidableRel G.Adj›

/-- The 6-vertex, 6-edge Scale-Free (SF) benchmark hub graph on `Fin 6` with hub `0` (degree 4),
secondary hub `1` (degree 2), and no triad-closing edges. -/
def sfSampleGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
    ((u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    ((u = 2 ∨ u = 3) ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `sfSampleGraph`. -/
instance instDecidableRelSfSampleGraphAdj : DecidableRel sfSampleGraph.Adj :=
  fun u v ↦ by unfold sfSampleGraph; infer_instance

/-- The 6-vertex, 6-edge Clustered Scale-Free (CSF) benchmark graph on `Fin 6` containing the
triad `{0, 1, 2}` and hub `3` connected to `{0, 4, 5}`. -/
def csfSampleGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ (v = 4 ∨ v = 5)) ∨
    ((u = 4 ∨ u = 5) ∧ v = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `csfSampleGraph`. -/
instance instDecidableRelCsfSampleGraphAdj : DecidableRel csfSampleGraph.Adj :=
  fun u v ↦ by unfold csfSampleGraph; infer_instance

/-- Maximum system matching of `sfSampleGraph.toDigraph` of cardinality `4`. -/
def sfSampleMaxMatching : Finset (Fin 6 × Fin 6) :=
  {(0, 4), (4, 0), (1, 2), (2, 1)}

/-- Definitional unfolding of `sfSampleMaxMatching`. -/
lemma sfSampleMaxMatching_def :
    sfSampleMaxMatching = {(0, 4), (4, 0), (1, 2), (2, 1)} := rfl

/-- Maximum system matching of `csfSampleGraph.toDigraph` of cardinality `5`. -/
def csfSampleMaxMatching : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)}

/-- Definitional unfolding of `csfSampleMaxMatching`. -/
lemma csfSampleMaxMatching_def :
    csfSampleMaxMatching = {(0, 1), (1, 2), (2, 0), (3, 4), (4, 3)} := rfl

/-- `sfSampleMaxMatching` is a maximum system matching of `sfSampleGraph.toDigraph`. -/
theorem isMaxSystemMatching_sfSampleMaxMatching :
    IsMaxSystemMatching sfSampleGraph.toDigraph sfSampleMaxMatching := by
  refine ⟨by decide, fun M' hM' ↦ ?_⟩
  have hle := hM'.card_le_of_outAdj_mem ({2, 3, 4, 5} : Finset (Fin 6)) ({0, 1} : Finset (Fin 6))
    (by decide)
  exact hle.trans (by decide)

/-- `csfSampleMaxMatching` is a maximum system matching of `csfSampleGraph.toDigraph`. -/
theorem isMaxSystemMatching_csfSampleMaxMatching :
    IsMaxSystemMatching csfSampleGraph.toDigraph csfSampleMaxMatching := by
  refine ⟨by decide, fun M' hM' ↦ ?_⟩
  have hle := hM'.card_le_of_outAdj_mem ({4, 5} : Finset (Fin 6)) ({3} : Finset (Fin 6))
    (by decide)
  exact hle.trans (by decide)

/-- The contraction of unmatched node `5` in `sfSampleGraph` under `sfSampleMaxMatching` is
`{4, 5}`. -/
theorem contractionFinset_sfSampleGraph_five :
    contractionFinset sfSampleGraph.toDigraph sfSampleMaxMatching 5 = {4, 5} := by
  refine Finset.Subset.antisymm (contractionFinset_subset_of_closed (by decide) (by decide)) ?_
  intro x hx
  have h5 : (5 : Fin 6) ∈ contractionFinset sfSampleGraph.toDigraph sfSampleMaxMatching 5 :=
    self_mem_contractionFinset _ _ 5
  have h4 : (4 : Fin 6) ∈ contractionFinset sfSampleGraph.toDigraph sfSampleMaxMatching 5 :=
    mem_contractionFinset_of_mem h5 (v := 0) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [h4, h5]

/-- The contraction of unmatched node `3` in `sfSampleGraph` under `sfSampleMaxMatching` is
`{2, 3, 4}`. -/
theorem contractionFinset_sfSampleGraph_three :
    contractionFinset sfSampleGraph.toDigraph sfSampleMaxMatching 3 = {2, 3, 4} := by
  refine Finset.Subset.antisymm (contractionFinset_subset_of_closed (by decide) (by decide)) ?_
  intro x hx
  have h3 : (3 : Fin 6) ∈ contractionFinset sfSampleGraph.toDigraph sfSampleMaxMatching 3 :=
    self_mem_contractionFinset _ _ 3
  have h2 : (2 : Fin 6) ∈ contractionFinset sfSampleGraph.toDigraph sfSampleMaxMatching 3 :=
    mem_contractionFinset_of_mem h3 (v := 1) (by decide) (by decide) (by decide)
  have h4 : (4 : Fin 6) ∈ contractionFinset sfSampleGraph.toDigraph sfSampleMaxMatching 3 :=
    mem_contractionFinset_of_mem h3 (v := 0) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  exacts [h2, h3, h4]

/-- The contraction of unmatched node `5` in `csfSampleGraph` under `csfSampleMaxMatching` is
`{4, 5}`. -/
theorem contractionFinset_csfSampleGraph_five :
    contractionFinset csfSampleGraph.toDigraph csfSampleMaxMatching 5 = {4, 5} := by
  refine Finset.Subset.antisymm (contractionFinset_subset_of_closed (by decide) (by decide)) ?_
  intro x hx
  have h5 : (5 : Fin 6) ∈ contractionFinset csfSampleGraph.toDigraph csfSampleMaxMatching 5 :=
    self_mem_contractionFinset _ _ 5
  have h4 : (4 : Fin 6) ∈ contractionFinset csfSampleGraph.toDigraph csfSampleMaxMatching 5 :=
    mem_contractionFinset_of_mem h5 (v := 3) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [h4, h5]

/-- Total contraction size of `sfSampleGraph` under `sfSampleMaxMatching` is `5`. -/
theorem totalContractionSize_sfSampleGraph :
    totalContractionSize sfSampleGraph.toDigraph sfSampleMaxMatching = 5 := by
  have hunm : unmatchedPlus sfSampleMaxMatching = {3, 5} := by decide
  rw [totalContractionSize, hunm, Finset.sum_pair (by decide),
    contractionFinset_sfSampleGraph_three, contractionFinset_sfSampleGraph_five]
  decide

/-- Total contraction size of `csfSampleGraph` under `csfSampleMaxMatching` is `2`. -/
theorem totalContractionSize_csfSampleGraph :
    totalContractionSize csfSampleGraph.toDigraph csfSampleMaxMatching = 2 := by
  have hunm : unmatchedPlus csfSampleMaxMatching = {5} := by decide
  rw [totalContractionSize, hunm, Finset.sum_singleton, contractionFinset_csfSampleGraph_five]
  decide

/-- Equal-average-degree SF vs. CSF comparison theorem: `sfSampleGraph` and `csfSampleGraph` both
have `6` vertices, `6` undirected edges, and average node degree `2`, while `csfSampleGraph` has
strictly higher global clustering coefficient (`0 < 3 / 8`), strictly fewer contractions (`1 < 2`),
and strictly smaller average contraction size (`2 < 5 / 2`). -/
theorem sf_vs_csf_contraction_prevalence_comparison :
    sfSampleGraph.edgeFinset.card = 6 ∧
    csfSampleGraph.edgeFinset.card = 6 ∧
    avgNodeDegree sfSampleGraph = avgNodeDegree csfSampleGraph ∧
    paperGCC sfSampleGraph < paperGCC csfSampleGraph ∧
    numContractions csfSampleMaxMatching < numContractions sfSampleMaxMatching ∧
    avgContractionSize csfSampleGraph.toDigraph csfSampleMaxMatching <
      avgContractionSize sfSampleGraph.toDigraph sfSampleMaxMatching := by
  have hSF_edges : sfSampleGraph.edgeFinset.card = 6 := by decide
  have hCSF_edges : csfSampleGraph.edgeFinset.card = 6 := by decide
  have hSF_tri : triangleCount sfSampleGraph = 0 := by
    rw [triangleCount_eq_orderedTriangleCount_div_six]; decide
  have hSF_trp : openTripletCount sfSampleGraph = 9 := by decide
  have hCSF_tri : triangleCount csfSampleGraph = 1 := by
    rw [triangleCount_eq_orderedTriangleCount_div_six]; decide
  have hCSF_trp : openTripletCount csfSampleGraph = 8 := by decide
  have hSF_num : numContractions sfSampleMaxMatching = 2 := by decide
  have hCSF_num : numContractions csfSampleMaxMatching = 1 := by decide
  refine ⟨hSF_edges, hCSF_edges,
    avgNodeDegree_eq_of_card_edgeFinset_eq (hSF_edges.trans hCSF_edges.symm), ?_,
    by omega, ?_⟩
  · rw [paperGCC, paperGCC, hSF_tri, hSF_trp, hCSF_tri, hCSF_trp]
    norm_num
  · rw [avgContractionSize, avgContractionSize, totalContractionSize_csfSampleGraph,
      totalContractionSize_sfSampleGraph, hCSF_num, hSF_num]
    norm_num

/-- The 5-bus power-grid benchmark graph before link addition: a star network with hub bus `0`
connected to buses `1, 2, 3, 4` (`4` transmission lines, `paperGCC = 0`). -/
def gridBeforeLinkAddition : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `gridBeforeLinkAddition`. -/
instance instDecidableRelGridBeforeLinkAdditionAdj : DecidableRel gridBeforeLinkAddition.Adj :=
  fun u v ↦ by unfold gridBeforeLinkAddition; infer_instance

/-- The 5-bus power-grid benchmark graph after adding the single triad-closing transmission line
`{2, 3}` between unmatched buses `2` and `3` (`5` transmission lines, `paperGCC = 3 / 8`). -/
def gridAfterLinkAddition : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `gridAfterLinkAddition`. -/
instance instDecidableRelGridAfterLinkAdditionAdj : DecidableRel gridAfterLinkAddition.Adj :=
  fun u v ↦ by unfold gridAfterLinkAddition; infer_instance

/-- Maximum system matching of `gridBeforeLinkAddition.toDigraph` of cardinality `2`. -/
def gridBeforeMaxMatching : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 0)}

/-- Definitional unfolding of `gridBeforeMaxMatching`. -/
lemma gridBeforeMaxMatching_def :
    gridBeforeMaxMatching = {(0, 1), (1, 0)} := rfl

/-- Maximum system matching of `gridAfterLinkAddition.toDigraph` of cardinality `4`. -/
def gridAfterMaxMatching : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 0), (2, 3), (3, 2)}

/-- Definitional unfolding of `gridAfterMaxMatching`. -/
lemma gridAfterMaxMatching_def :
    gridAfterMaxMatching = {(0, 1), (1, 0), (2, 3), (3, 2)} := rfl

/-- `gridBeforeMaxMatching` is a maximum system matching of `gridBeforeLinkAddition.toDigraph`. -/
theorem isMaxSystemMatching_gridBeforeMaxMatching :
    IsMaxSystemMatching gridBeforeLinkAddition.toDigraph gridBeforeMaxMatching := by
  refine ⟨by decide, fun M' hM' ↦ ?_⟩
  have hle := hM'.card_le_of_outAdj_mem ({1, 2, 3, 4} : Finset (Fin 5)) ({0} : Finset (Fin 5))
    (by decide)
  exact hle.trans (by decide)

/-- `gridAfterMaxMatching` is a maximum system matching of `gridAfterLinkAddition.toDigraph`. -/
theorem isMaxSystemMatching_gridAfterMaxMatching :
    IsMaxSystemMatching gridAfterLinkAddition.toDigraph gridAfterMaxMatching := by
  refine ⟨by decide, fun M' hM' ↦ ?_⟩
  have hle := hM'.card_le_of_outAdj_mem ({1, 4} : Finset (Fin 5)) ({0} : Finset (Fin 5))
    (by decide)
  exact hle.trans (by decide)

/-- Power-grid triad link-addition theorem: adding the single triad-forming transmission line
`{2, 3}` between unmatched bus-nodes `2` and `3` increases the global clustering coefficient from
`0` to `3 / 8` and reduces the number of unmatched bus-nodes / contractions (minimum required PMUs)
from `3` to `1`. -/
theorem grid_link_addition_reduces_contractions_and_increases_gcc :
    gridBeforeLinkAddition ≤ gridAfterLinkAddition ∧
    IsMaxSystemMatching gridBeforeLinkAddition.toDigraph gridBeforeMaxMatching ∧
    IsMaxSystemMatching gridAfterLinkAddition.toDigraph gridAfterMaxMatching ∧
    paperGCC gridBeforeLinkAddition < paperGCC gridAfterLinkAddition ∧
    numContractions gridAfterMaxMatching < numContractions gridBeforeMaxMatching ∧
    numContractions gridAfterMaxMatching + 2 = numContractions gridBeforeMaxMatching := by
  have hle : gridBeforeLinkAddition ≤ gridAfterLinkAddition := by
    intro u v; revert u v; decide
  have hBefore_tri : triangleCount gridBeforeLinkAddition = 0 := by
    rw [triangleCount_eq_orderedTriangleCount_div_six]; decide
  have hBefore_trp : openTripletCount gridBeforeLinkAddition = 6 := by decide
  have hAfter_tri : triangleCount gridAfterLinkAddition = 1 := by
    rw [triangleCount_eq_orderedTriangleCount_div_six]; decide
  have hAfter_trp : openTripletCount gridAfterLinkAddition = 8 := by decide
  refine ⟨hle, isMaxSystemMatching_gridBeforeMaxMatching,
    isMaxSystemMatching_gridAfterMaxMatching, ?_, by decide, by decide⟩
  rw [paperGCC, paperGCC, hBefore_tri, hBefore_trp, hAfter_tri, hAfter_trp]
  norm_num

end Benchmarks

end Papers.arxiv_2105_10641
