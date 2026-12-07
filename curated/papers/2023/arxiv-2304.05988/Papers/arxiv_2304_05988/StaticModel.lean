module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipa Valdeira, Cláudia Soares, João
   Gomes, "Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from
   Ranges, Bearings and Velocity measurements", arXiv:2304.05988v2,
   https://arxiv.org/abs/2304.05988v2, DOI: https://doi.org/10.1016/j.sigpro.2024.109471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Static Range-Bearing Localization Network, MLE Objective, and Sphere Reformulation

Formalization of the static network localization graph model, nonconvex maximum likelihood
objective, and sphere/closed-ball projection distance reformulation from Section 2 (including
Section 2.1) of Filipa Valdeira, Cláudia Soares, and João Gomes, *Parameter-free Maximum
Likelihood Localization of a Network of Moving Agents from Ranges, Bearings and Velocity
measurements* (`ML_DynRangeBearing.tex`, `arXiv:2304.05988v2`).

## Main declarations

- **Static network and index types**: `Papers.arxiv_2304_05988.LocNetwork`,
  `Papers.arxiv_2304_05988.Arc`, `Papers.arxiv_2304_05988.AnchorPair`,
  `Papers.arxiv_2304_05988.arcReverseEquiv`,
  `Papers.arxiv_2304_05988.card_arc_eq_arcCount`,
  `Papers.arxiv_2304_05988.card_arc_eq_card_edgeFinset`,
  `Papers.arxiv_2304_05988.card_anchorPair`.
- **Nonconvex MLE and orientation bridge**: `Papers.arxiv_2304_05988.mleDistObj`,
  `Papers.arxiv_2304_05988.mleAngObj`, `Papers.arxiv_2304_05988.mleObj`,
  `Papers.arxiv_2304_05988.mleDistObj_eq_sum_arc`,
  `Papers.arxiv_2304_05988.mleAngObj_eq_sum_arc`,
  `Papers.arxiv_2304_05988.mleObj_eq_sum_arc`,
  `Papers.arxiv_2304_05988.mleDistObj_nonneg`.
- **Sphere reformulation and closed-ball distance minimization**:
  `Papers.arxiv_2304_05988.exists_mem_sphere_norm_sub_sq_eq`,
  `Papers.arxiv_2304_05988.isLeast_sq_norm_sub_sphere`,
  `Papers.arxiv_2304_05988.norm_sub_sub_sq_eq_sInf`,
  `Papers.arxiv_2304_05988.norm_sub_projClosedBall_zero`,
  `Papers.arxiv_2304_05988.norm_sub_projClosedBall_zero_sq_le`,
  `Papers.arxiv_2304_05988.norm_sub_projClosedBall_zero_sq_eq`,
  `Papers.arxiv_2304_05988.isLeast_sq_norm_sub_closedBall`,
  `Papers.arxiv_2304_05988.isGLB_sq_norm_sub_closedBall`,
  `Papers.arxiv_2304_05988.sInf_sq_norm_sub_closedBall`.

## Source correspondence

From `ML_DynRangeBearing.tex`:
- Section 2: `LocNetwork`, `mleDistObj`,
  `mleAngObj`, `mleObj`.
- Section 2.1: `norm_sub_sub_sq_eq_sInf`,
  `isGLB_sq_norm_sub_closedBall`.

## Formalization notes

- None in static MLE setup (node-anchor and closed-ball relaxation discrepancies appear in the
  convex relaxation and dynamic modules).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2304_05988

/-! ### Static network structure and arc/anchor index types -/

section Network

variable {V K : Type*} {p : ℕ}

/-- Static range-and-bearing localization network on vertex set `V` and anchor set `K` in
`ℝ^p`, bundling measurement graphs, anchor neighborhoods, anchor positions, noisy measurements,
standard deviations, and von Mises–Fisher concentration parameters. -/
@[ext]
structure LocNetwork (V K : Type*) (p : ℕ) where
  /-- Undirected graph of node-node range measurements. -/
  rangeGraph : SimpleGraph V
  /-- Undirected graph of node-node bearing measurements. -/
  bearingGraph : SimpleGraph V
  /-- Every node-node bearing edge also carries a range measurement. -/
  bearing_le_range : bearingGraph ≤ rangeGraph
  /-- Anchors with available range measurements from each node `i`. -/
  anchorRange : V → Finset K
  /-- Anchors with available bearing measurements from each node `i`. -/
  anchorBearing : V → Finset K
  /-- Every node-anchor bearing measurement has a corresponding range measurement. -/
  anchorBearing_subset : ∀ i, anchorBearing i ⊆ anchorRange i
  /-- Known positions of anchors `k ∈ K` in `ℝ^p`. -/
  anchorPos : K → EuclideanSpace ℝ (Fin p)
  /-- Measured node-node distances. -/
  distMeas : V → V → ℝ
  /-- Symmetry of node-node distance measurements. -/
  distMeas_symm : ∀ i j, distMeas i j = distMeas j i
  /-- Nonnegativity of node-node distance measurements on range edges. -/
  distMeas_nonneg : ∀ {i j}, rangeGraph.Adj i j → 0 ≤ distMeas i j
  /-- Strict positivity of node-node distance measurements on bearing edges. -/
  distMeas_pos_of_bearing : ∀ {i j}, bearingGraph.Adj i j → 0 < distMeas i j
  /-- Standard deviations of node-node range measurements. -/
  rangeStd : V → V → ℝ
  /-- Symmetry of node-node range standard deviations. -/
  rangeStd_symm : ∀ i j, rangeStd i j = rangeStd j i
  /-- Strict positivity of node-node range standard deviations on range edges. -/
  rangeStd_pos : ∀ {i j}, rangeGraph.Adj i j → 0 < rangeStd i j
  /-- Unit bearing measurement vectors between nodes. -/
  bearingDir : V → V → EuclideanSpace ℝ (Fin p)
  /-- Antisymmetry of node-node bearing measurement vectors. -/
  bearingDir_antisymm : ∀ i j, bearingDir j i = - bearingDir i j
  /-- Unit-norm condition for node-node bearing measurement vectors. -/
  bearingDir_norm : ∀ {i j}, bearingGraph.Adj i j → ‖bearingDir i j‖ = 1
  /-- Von Mises–Fisher concentration parameters for node-node bearings. -/
  bearingConc : V → V → ℝ
  /-- Symmetry of node-node bearing concentrations. -/
  bearingConc_symm : ∀ i j, bearingConc i j = bearingConc j i
  /-- Nonnegativity of node-node bearing concentrations on bearing edges. -/
  bearingConc_nonneg : ∀ {i j}, bearingGraph.Adj i j → 0 ≤ bearingConc i j
  /-- Measured node-anchor distances. -/
  anchorDistMeas : V → K → ℝ
  /-- Nonnegativity of node-anchor distance measurements on range pairs. -/
  anchorDistMeas_nonneg : ∀ {i k}, k ∈ anchorRange i → 0 ≤ anchorDistMeas i k
  /-- Strict positivity of node-anchor distance measurements on bearing pairs. -/
  anchorDistMeas_pos_of_bearing : ∀ {i k}, k ∈ anchorBearing i → 0 < anchorDistMeas i k
  /-- Standard deviations of node-anchor range measurements. -/
  anchorStd : V → K → ℝ
  /-- Strict positivity of node-anchor range standard deviations on range pairs. -/
  anchorStd_pos : ∀ {i k}, k ∈ anchorRange i → 0 < anchorStd i k
  /-- Unit bearing measurement vectors from nodes to anchors. -/
  anchorDir : V → K → EuclideanSpace ℝ (Fin p)
  /-- Unit-norm condition for node-anchor bearing measurement vectors. -/
  anchorDir_norm : ∀ {i k}, k ∈ anchorBearing i → ‖anchorDir i k‖ = 1
  /-- Von Mises–Fisher concentration parameters for node-anchor bearings. -/
  anchorConc : V → K → ℝ
  /-- Nonnegativity of node-anchor bearing concentrations on bearing pairs. -/
  anchorConc_nonneg : ∀ {i k}, k ∈ anchorBearing i → 0 ≤ anchorConc i k

/-- Every node-node bearing edge in `N` is also a range edge. -/
theorem LocNetwork.bearingAdj_range (N : LocNetwork V K p) {i j : V}
    (h : N.bearingGraph.Adj i j) : N.rangeGraph.Adj i j :=
  N.bearing_le_range h

/-- Every node-anchor bearing pair in `N` is also a node-anchor range pair. -/
theorem LocNetwork.mem_anchorRange_of_mem_anchorBearing (N : LocNetwork V K p) {i : V} {k : K}
    (h : k ∈ N.anchorBearing i) : k ∈ N.anchorRange i :=
  N.anchorBearing_subset i h

/-- Directed arc `(i, j)` of an orientation `D` on vertex set `V`. -/
abbrev Arc (D : Digraph V) := {e : V × V // D.Adj e.1 e.2}

/-- Node-anchor pair `(i, k)` with `k ∈ anchorRange i`. -/
abbrev AnchorPair (anchorRange : V → Finset K) :=
  Σ i : V, {k : K // k ∈ anchorRange i}

/-- Extensionality for `Arc D` via its endpoint coordinates. -/
theorem Arc.ext {D : Digraph V} {e₁ e₂ : Arc D}
    (h1 : e₁.1.1 = e₂.1.1) (h2 : e₁.1.2 = e₂.1.2) : e₁ = e₂ :=
  Subtype.ext (Prod.ext h1 h2)

/-- Every arc `e : Arc D` satisfies `D.Adj e.1.1 e.1.2`. -/
theorem Arc.adj {D : Digraph V} (e : Arc D) : D.Adj e.1.1 e.1.2 :=
  e.2

/-- Endpoints of an arc in an orientation of a simple graph are distinct. -/
theorem Arc.ne_of_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) (e : Arc D) : e.1.1 ≠ e.1.2 :=
  hD.isLoopless.ne_of_adj e.2

/-- Every arc of an orientation of `G` underlies an edge of `G`. -/
theorem Arc.graph_adj_of_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) (e : Arc D) : G.Adj e.1.1 e.1.2 :=
  hD.adj_of_adj e.2

/-- Extensionality for `AnchorPair anchorRange` via homogeneous node and anchor equality. -/
theorem AnchorPair.ext {anchorRange : V → Finset K}
    {p₁ p₂ : AnchorPair anchorRange} (h1 : p₁.1 = p₂.1) (h2 : p₁.2.1 = p₂.2.1) : p₁ = p₂ := by
  rcases p₁ with ⟨i₁, ⟨k₁, hk₁⟩⟩
  rcases p₂ with ⟨i₂, ⟨k₂, hk₂⟩⟩
  dsimp only at h1 h2
  subst h1 h2
  rfl

/-- Every anchor pair `ik : AnchorPair anchorRange` satisfies `ik.2.1 ∈ anchorRange ik.1`. -/
theorem AnchorPair.mem {anchorRange : V → Finset K}
    (ik : AnchorPair anchorRange) : ik.2.1 ∈ anchorRange ik.1 :=
  ik.2.2

/-- Canonical equivalence reversing each directed arc of `D`. -/
def arcReverseEquiv (D : Digraph V) : Arc D ≃ Arc D.reverse where
  toFun e := ⟨(e.1.2, e.1.1), (D.reverse_adj e.1.2 e.1.1).mpr e.2⟩
  invFun e := ⟨(e.1.2, e.1.1), (D.reverse_adj e.1.1 e.1.2).mp e.2⟩
  left_inv e := by ext <;> rfl
  right_inv e := by ext <;> rfl

/-- Evaluation of `arcReverseEquiv D` swaps arc endpoints. -/
@[simp]
theorem arcReverseEquiv_apply (D : Digraph V) (e : Arc D) :
    (arcReverseEquiv D e).1 = (e.1.2, e.1.1) := rfl

/-- Evaluation of `(arcReverseEquiv D).symm` swaps arc endpoints. -/
@[simp]
theorem arcReverseEquiv_symm_apply (D : Digraph V) (e : Arc D.reverse) :
    ((arcReverseEquiv D).symm e).1 = (e.1.2, e.1.1) := rfl

/-- The cardinality of `Arc D` equals `D.arcCount`. -/
theorem card_arc_eq_arcCount [Fintype V] (D : Digraph V) [Fintype (Arc D)] :
    Fintype.card (Arc D) = D.arcCount := by
  classical
  rw [Digraph.arcCount_eq_card_filter,
    Fintype.card_of_subtype (Finset.univ.filter fun q : V × V ↦ D.Adj q.1 q.2)]
  intro q
  simp

/-- In an orientation `D` of a finite simple graph `G`, `Fintype.card (Arc D)` equals the edge
count `G.edgeFinset.card`. -/
theorem card_arc_eq_card_edgeFinset [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype (Arc D)] (hD : D.IsOrientationOf G) :
    Fintype.card (Arc D) = G.edgeFinset.card := by
  rw [card_arc_eq_arcCount, hD.arcCount_eq_card_edgeFinset]

/-- The cardinality of `AnchorPair anchorRange` is the sum of anchor-neighborhood sizes. -/
theorem card_anchorPair [Fintype V] (anchorRange : V → Finset K) :
    Fintype.card (AnchorPair anchorRange) = ∑ i : V, (anchorRange i).card := by
  simp [Fintype.card_sigma, Fintype.card_coe]

end Network

/-! ### Orientation sum bridge and nonconvex MLE objective -/

section MLE

variable {V K : Type*} {p : ℕ}

private lemma half_sum_symm_eq_sum_arc [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf G) (f : V → V → ℝ) (hf : ∀ i j, f j i = f i j) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (if G.Adj i j then f i j else 0) =
      ∑ e : Arc D, f e.1.1 e.1.2 := by
  classical
  have h1 : ∑ q : V × V, (if D.Adj q.1 q.2 then f q.1 q.2 else 0) =
      ∑ e : Arc D, f e.1.1 e.1.2 := by
    rw [← Finset.sum_filter (p := fun q : V × V ↦ D.Adj q.1 q.2)]
    refine Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun e _ ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have h2 : ∑ q : V × V, (if D.Adj q.2 q.1 then f q.1 q.2 else 0) =
      ∑ e : Arc D, f e.1.1 e.1.2 := by
    have heq := Equiv.sum_comp (Equiv.prodComm V V)
      (fun q : V × V ↦ if D.Adj q.2 q.1 then f q.1 q.2 else 0)
    rw [← heq]
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hf]
    exact h1
  have hsplit : ∀ q : V × V, (if G.Adj q.1 q.2 then f q.1 q.2 else 0) =
      (if D.Adj q.1 q.2 then f q.1 q.2 else 0) +
        (if D.Adj q.2 q.1 then f q.1 q.2 else 0) := by
    intro q
    by_cases h12 : D.Adj q.1 q.2
    · have h21 : ¬ D.Adj q.2 q.1 := hD.isOriented.not_adj_symm h12
      have hG : G.Adj q.1 q.2 := hD.adj_of_adj h12
      simp [h12, h21, hG]
    · by_cases h21 : D.Adj q.2 q.1
      · have hG : G.Adj q.1 q.2 := (hD.adj_of_adj h21).symm
        simp [h12, h21, hG]
      · have hG : ¬ G.Adj q.1 q.2 := fun h ↦ (hD.adj_or_adj_of_adj h).elim h12 h21
        simp [h12, h21, hG]
  have hprod : ∑ i : V, ∑ j : V, (if G.Adj i j then f i j else 0) =
      ∑ q : V × V, (if G.Adj q.1 q.2 then f q.1 q.2 else 0) :=
    (Fintype.sum_prod_type fun q : V × V ↦ if G.Adj q.1 q.2 then f q.1 q.2 else 0).symm
  rw [hprod]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

/-- Range-measurement term `f_{\mathrm{dist}}(x)` of the nonconvex MLE objective. -/
noncomputable def mleDistObj [Fintype V] (N : LocNetwork V K p)
    (x : V → EuclideanSpace ℝ (Fin p)) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    (if N.rangeGraph.Adj i j then
      (‖x i - x j‖ - N.distMeas i j) ^ 2 / (2 * N.rangeStd i j ^ 2)
    else 0) +
    ∑ i : V, ∑ k ∈ N.anchorRange i,
      (‖x i - N.anchorPos k‖ - N.anchorDistMeas i k) ^ 2 / (2 * N.anchorStd i k ^ 2)

/-- Definitional expansion of `mleDistObj`. -/
theorem mleDistObj_def [Fintype V] (N : LocNetwork V K p) [DecidableRel N.rangeGraph.Adj]
    (x : V → EuclideanSpace ℝ (Fin p)) :
    mleDistObj N x =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (if N.rangeGraph.Adj i j then
          (‖x i - x j‖ - N.distMeas i j) ^ 2 / (2 * N.rangeStd i j ^ 2)
        else 0) +
        ∑ i : V, ∑ k ∈ N.anchorRange i,
          (‖x i - N.anchorPos k‖ - N.anchorDistMeas i k) ^ 2 / (2 * N.anchorStd i k ^ 2) := by
  rw [mleDistObj]
  convert rfl

/-- Angular-measurement term `f_{\mathrm{ang}}(x)` of the nonconvex MLE objective. -/
noncomputable def mleAngObj [Fintype V] (N : LocNetwork V K p)
    (x : V → EuclideanSpace ℝ (Fin p)) : ℝ := by
  classical
  exact - ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    (if N.bearingGraph.Adj i j then
      N.bearingConc i j * ⟪N.bearingDir i j, NormedSpace.normalize (x i - x j)⟫
    else 0) +
    ∑ i : V, ∑ k ∈ N.anchorBearing i,
      N.anchorConc i k * ⟪N.anchorDir i k, NormedSpace.normalize (x i - N.anchorPos k)⟫)

/-- Definitional expansion of `mleAngObj`. -/
theorem mleAngObj_def [Fintype V] (N : LocNetwork V K p) [DecidableRel N.bearingGraph.Adj]
    (x : V → EuclideanSpace ℝ (Fin p)) :
    mleAngObj N x =
      - ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (if N.bearingGraph.Adj i j then
          N.bearingConc i j * ⟪N.bearingDir i j, NormedSpace.normalize (x i - x j)⟫
        else 0) +
        ∑ i : V, ∑ k ∈ N.anchorBearing i,
          N.anchorConc i k *
            ⟪N.anchorDir i k, NormedSpace.normalize (x i - N.anchorPos k)⟫) := by
  rw [mleAngObj]
  convert rfl

/-- Full nonconvex MLE objective `f_{\mathrm{dist}}(x) + f_{\mathrm{ang}}(x)`. -/
noncomputable def mleObj [Fintype V] (N : LocNetwork V K p)
    (x : V → EuclideanSpace ℝ (Fin p)) : ℝ :=
  mleDistObj N x + mleAngObj N x

/-- Definitional expansion of `mleObj`. -/
theorem mleObj_def [Fintype V] (N : LocNetwork V K p)
    (x : V → EuclideanSpace ℝ (Fin p)) :
    mleObj N x = mleDistObj N x + mleAngObj N x := rfl

/-- Nonnegativity of the range MLE objective `mleDistObj`. -/
theorem mleDistObj_nonneg [Fintype V] (N : LocNetwork V K p)
    (x : V → EuclideanSpace ℝ (Fin p)) : 0 ≤ mleDistObj N x := by
  classical
  rw [mleDistObj_def]
  refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ ?_)) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ ?_)
  · split_ifs
    · positivity
    · exact le_rfl
  · positivity

/-- Rewriting `mleDistObj` over any orientation `D` of `N.rangeGraph` and over `AnchorPair`. -/
theorem mleDistObj_eq_sum_arc [Fintype V] (N : LocNetwork V K p)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    (x : V → EuclideanSpace ℝ (Fin p)) :
    mleDistObj N x =
      (∑ e : Arc D,
        (‖x e.1.1 - x e.1.2‖ - N.distMeas e.1.1 e.1.2) ^ 2 /
          (2 * N.rangeStd e.1.1 e.1.2 ^ 2)) +
      ∑ ik : AnchorPair N.anchorRange,
        (‖x ik.1 - N.anchorPos ik.2.1‖ - N.anchorDistMeas ik.1 ik.2.1) ^ 2 /
          (2 * N.anchorStd ik.1 ik.2.1 ^ 2) := by
  classical
  rw [mleDistObj_def]
  congr 1
  · refine half_sum_symm_eq_sum_arc hD _ fun i j ↦ ?_
    rw [norm_sub_rev, N.distMeas_symm i j, N.rangeStd_symm i j]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.sum_coe_sort (N.anchorRange i) fun k ↦
      (‖x i - N.anchorPos k‖ - N.anchorDistMeas i k) ^ 2 / (2 * N.anchorStd i k ^ 2)).symm

/-- Rewriting `mleAngObj` over any orientation `D` of `N.rangeGraph` and over `AnchorPair`. -/
theorem mleAngObj_eq_sum_arc [Fintype V] (N : LocNetwork V K p)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    [DecidableRel N.bearingGraph.Adj] [DecidableEq K]
    (x : V → EuclideanSpace ℝ (Fin p)) :
    mleAngObj N x =
      - ((∑ e : Arc D,
          if N.bearingGraph.Adj e.1.1 e.1.2 then
            N.bearingConc e.1.1 e.1.2 *
              ⟪N.bearingDir e.1.1 e.1.2, NormedSpace.normalize (x e.1.1 - x e.1.2)⟫
          else 0) +
        ∑ ik : AnchorPair N.anchorRange,
          if ik.2.1 ∈ N.anchorBearing ik.1 then
            N.anchorConc ik.1 ik.2.1 *
              ⟪N.anchorDir ik.1 ik.2.1,
                NormedSpace.normalize (x ik.1 - N.anchorPos ik.2.1)⟫
          else 0) := by
  classical
  rw [mleAngObj_def]
  congr 1
  congr 1
  · have hnode : ∑ i : V, ∑ j : V,
        (if N.bearingGraph.Adj i j then
          N.bearingConc i j * ⟪N.bearingDir i j, NormedSpace.normalize (x i - x j)⟫
        else 0) =
        ∑ i : V, ∑ j : V,
          (if N.rangeGraph.Adj i j then
            (if N.bearingGraph.Adj i j then
              N.bearingConc i j * ⟪N.bearingDir i j, NormedSpace.normalize (x i - x j)⟫
            else 0)
          else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h1 h2
      · rfl
      · exact False.elim (h2 (N.bearing_le_range h1))
      · rfl
      · rfl
    rw [hnode]
    refine half_sum_symm_eq_sum_arc hD _ fun i j ↦ ?_
    by_cases h : N.bearingGraph.Adj i j
    · have hji : N.bearingGraph.Adj j i := h.symm
      simp only [h, hji, ↓reduceIte, N.bearingConc_symm i j, N.bearingDir_antisymm i j,
        show x j - x i = - (x i - x j) by abel, NormedSpace.normalize_neg, inner_neg_neg]
    · have hji : ¬ N.bearingGraph.Adj j i := fun h' ↦ h h'.symm
      simp [h, hji]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_coe_sort (N.anchorRange i) fun k ↦
      if k ∈ N.anchorBearing i then
        N.anchorConc i k * ⟪N.anchorDir i k, NormedSpace.normalize (x i - N.anchorPos k)⟫
      else 0]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ ↦ rfl
    ext k
    simp only [Finset.mem_filter]
    exact ⟨fun hk ↦ ⟨N.anchorBearing_subset i hk, hk⟩, fun hk ↦ hk.2⟩

/-- Rewriting the full nonconvex MLE objective `mleObj` over any orientation `D` of
`N.rangeGraph`. -/
theorem mleObj_eq_sum_arc [Fintype V] (N : LocNetwork V K p)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    [DecidableRel N.bearingGraph.Adj] [DecidableEq K]
    (x : V → EuclideanSpace ℝ (Fin p)) :
    mleObj N x =
      (∑ e : Arc D,
        (‖x e.1.1 - x e.1.2‖ - N.distMeas e.1.1 e.1.2) ^ 2 /
          (2 * N.rangeStd e.1.1 e.1.2 ^ 2)) +
      (∑ ik : AnchorPair N.anchorRange,
        (‖x ik.1 - N.anchorPos ik.2.1‖ - N.anchorDistMeas ik.1 ik.2.1) ^ 2 /
          (2 * N.anchorStd ik.1 ik.2.1 ^ 2)) -
      ((∑ e : Arc D,
          if N.bearingGraph.Adj e.1.1 e.1.2 then
            N.bearingConc e.1.1 e.1.2 *
              ⟪N.bearingDir e.1.1 e.1.2, NormedSpace.normalize (x e.1.1 - x e.1.2)⟫
          else 0) +
        ∑ ik : AnchorPair N.anchorRange,
          if ik.2.1 ∈ N.anchorBearing ik.1 then
            N.anchorConc ik.1 ik.2.1 *
              ⟪N.anchorDir ik.1 ik.2.1,
                NormedSpace.normalize (x ik.1 - N.anchorPos ik.2.1)⟫
          else 0) := by
  rw [mleObj_def, mleDistObj_eq_sum_arc N hD x, mleAngObj_eq_sum_arc N hD x, sub_eq_add_neg]

end MLE

/-! ### Sphere reformulation and closed-ball projection relaxation -/

section BallRelaxation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a nontrivial real inner product space, the infimum of `‖v - y‖ ^ 2` over `y` on the sphere
of radius `d ≥ 0` is attained at a point of `Metric.sphere (0 : E) d`. -/
theorem exists_mem_sphere_norm_sub_sq_eq [Nontrivial E] (v : E) {d : ℝ} (hd : 0 ≤ d) :
    ∃ y ∈ Metric.sphere (0 : E) d, ‖v - y‖ ^ 2 = (‖v‖ - d) ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hen : 0 < ‖e‖ := norm_pos_iff.mpr he
    refine ⟨(d / ‖e‖) • e, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_nonneg hd hen.le),
        div_mul_cancel₀ d hen.ne']
    · rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hd hen.le),
        div_mul_cancel₀ d hen.ne', norm_zero, zero_sub, neg_sq]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨(d / ‖v‖) • v, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_nonneg hd hvn.le),
        div_mul_cancel₀ d hvn.ne']
    · have h1 : ‖v - (d / ‖v‖) • v‖ = |‖v‖ - d| := by
        have hsub : v - (d / ‖v‖) • v = (1 - d / ‖v‖) • v := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs]
        calc |1 - d / ‖v‖| * ‖v‖ = |1 - d / ‖v‖| * |‖v‖| := by rw [abs_of_pos hvn]
          _ = |(1 - d / ‖v‖) * ‖v‖| := (abs_mul _ _).symm
          _ = |‖v‖ - d| := by rw [sub_mul, one_mul, div_mul_cancel₀ d hvn.ne']
      rw [h1, sq_abs]

/-- `(‖v‖ - d) ^ 2` is the least value of `y ↦ ‖v - y‖ ^ 2` on `Metric.sphere (0 : E) d`. -/
theorem isLeast_sq_norm_sub_sphere [Nontrivial E] (v : E) {d : ℝ} (hd : 0 ≤ d) :
    IsLeast ((fun y : E ↦ ‖v - y‖ ^ 2) '' Metric.sphere (0 : E) d) ((‖v‖ - d) ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, heq⟩ := exists_mem_sphere_norm_sub_sq_eq v hd
    exact ⟨y, hy, heq⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hy
    have htri : |‖v‖ - d| ≤ ‖v - y‖ := by
      simpa [hy] using abs_norm_sub_norm_le v y
    rw [← sq_abs (‖v‖ - d)]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2

/-- Exact sphere infimum reformulation `(‖v‖ - d) ^ 2 = inf_{‖y‖ = d} ‖v - y‖ ^ 2`. -/
theorem norm_sub_sub_sq_eq_sInf [Nontrivial E] (v : E) {d : ℝ} (hd : 0 ≤ d) :
    (‖v‖ - d) ^ 2 = sInf ((fun y : E ↦ ‖v - y‖ ^ 2) '' Metric.sphere (0 : E) d) :=
  (isLeast_sq_norm_sub_sphere v hd).csInf_eq.symm

/-- Distance from `v` to its radial closed-ball projection `TauCeti.projClosedBall 0 d v`. -/
theorem norm_sub_projClosedBall_zero (v : E) {d : ℝ} (hd : 0 ≤ d) :
    ‖v - TauCeti.projClosedBall 0 d v‖ = max (‖v‖ - d) 0 := by
  by_cases hv : ‖v‖ ≤ d
  · rw [TauCeti.projClosedBall_of_norm_sub_le (by simpa using hv), sub_self, norm_zero,
      max_eq_right (sub_nonpos.mpr hv)]
  · have hlt : d < ‖v‖ := not_le.mp hv
    have hvn : 0 < ‖v‖ := hd.trans_lt hlt
    rw [TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hlt), zero_add, sub_zero]
    have hsub : v - (d / ‖v‖) • v = (1 - d / ‖v‖) • v := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hvn).mpr hlt.le)),
      show (1 - d / ‖v‖) * ‖v‖ = ‖v‖ - d by field_simp, max_eq_left (sub_nonneg.mpr hlt.le)]

/-- The squared distance to the closed ball `Metric.closedBall (0 : E) d` is at most
`(‖v‖ - d) ^ 2`. -/
theorem norm_sub_projClosedBall_zero_sq_le (v : E) {d : ℝ} (hd : 0 ≤ d) :
    ‖v - TauCeti.projClosedBall 0 d v‖ ^ 2 ≤ (‖v‖ - d) ^ 2 := by
  rw [norm_sub_projClosedBall_zero v hd]
  by_cases hv : ‖v‖ ≤ d
  · rw [max_eq_right (sub_nonpos.mpr hv), zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [max_eq_left (sub_nonneg.mpr (not_le.mp hv).le)]

/-- When `d ≤ ‖v‖`, the closed-ball projection error equals `(‖v‖ - d) ^ 2`. -/
theorem norm_sub_projClosedBall_zero_sq_eq (v : E) {d : ℝ} (hd : 0 ≤ d) (hvd : d ≤ ‖v‖) :
    ‖v - TauCeti.projClosedBall 0 d v‖ ^ 2 = (‖v‖ - d) ^ 2 := by
  rw [norm_sub_projClosedBall_zero v hd, max_eq_left (sub_nonneg.mpr hvd)]

/-- `‖v - TauCeti.projClosedBall 0 d v‖ ^ 2` is the minimum of `y ↦ ‖v - y‖ ^ 2` on
`Metric.closedBall (0 : E) d`. -/
theorem isLeast_sq_norm_sub_closedBall (v : E) {d : ℝ} (hd : 0 ≤ d) :
    IsLeast ((fun y : E ↦ ‖v - y‖ ^ 2) '' Metric.closedBall (0 : E) d)
      (‖v - TauCeti.projClosedBall 0 d v‖ ^ 2) := by
  refine ⟨⟨TauCeti.projClosedBall 0 d v, TauCeti.mem_closedBall_projClosedBall hd v, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  linarith [TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le 0 d v hy,
    sq_nonneg ‖TauCeti.projClosedBall 0 d v - y‖]

/-- `IsGLB` characterization of the minimum of `y ↦ ‖v - y‖ ^ 2` on `Metric.closedBall (0 : E) d`.
-/
theorem isGLB_sq_norm_sub_closedBall (v : E) {d : ℝ} (hd : 0 ≤ d) :
    IsGLB ((fun y : E ↦ ‖v - y‖ ^ 2) '' Metric.closedBall (0 : E) d)
      (‖v - TauCeti.projClosedBall 0 d v‖ ^ 2) :=
  (isLeast_sq_norm_sub_closedBall v hd).isGLB

/-- Exact `sInf` formula for the minimum of `y ↦ ‖v - y‖ ^ 2` on `Metric.closedBall (0 : E) d`. -/
theorem sInf_sq_norm_sub_closedBall (v : E) {d : ℝ} (hd : 0 ≤ d) :
    sInf ((fun y : E ↦ ‖v - y‖ ^ 2) '' Metric.closedBall (0 : E) d) =
      ‖v - TauCeti.projClosedBall 0 d v‖ ^ 2 :=
  (isLeast_sq_norm_sub_closedBall v hd).csInf_eq

end BallRelaxation

end Papers.arxiv_2304_05988
