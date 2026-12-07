module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiping Li, Weisheng Yan, "Receding Horizon
   Control Based Consensus Scheme in General Linear Multi-agent Systems", arXiv:1406.6167v1,
   https://arxiv.org/abs/1406.6167. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Communication Digraphs, Normalized Laplacians, and Consensus Definition

Formalizes the communication graph matrices, Laplacian spectral characterizations, and
multi-agent consensus definition from the problem formulation and consensus analysis of Huiping Li
and Weisheng Yan, "Receding Horizon Control Based Consensus Scheme in General Linear Multi-agent
Systems" (`arXiv:1406.6167v1`):

1. **Adjacency and Laplacian matrices**: `adjMatrix`, `laplacianMatrix`, `normAdjMatrix`, and
   `normLaplacianMatrix`, with entrywise evaluations, degree-weight identities, out-Laplacian
   identification, and all-ones right-kernel properties.
2. **Spanning-tree spectral characterization**: via Tutte's directed matrix-tree theorem on
   `toDirectedMultigraph`, proves that `0` is a root of `(laplacianMatrix G).charpoly`, that `0`
   is a simple eigenvalue if and only if `G.reverse.IsQuasiStronglyConnected` (every agent is
   reached along information-flow arcs from a root agent), and characterizes the right kernel of
   `laplacianMatrix G` under quasi-strong connectivity.
3. **Normalized Laplacian properties**: when every agent has positive out-degree, proves row-sum
   stochasticity of `normAdjMatrix G`, simplicity of the `0` eigenvalue of `normLaplacianMatrix G`
   if and only if `G.reverse.IsQuasiStronglyConnected`, and containment of all complex eigenvalues
   of `normLaplacianMatrix G` in the closed unit disc centered at `1`.
4. **Multi-agent consensus**: `AchievesConsensus` and its equivalence with Euclidean norm
   convergence via `WithLp.toLp 2`.

## Main declarations

- `Papers.«arxiv-1406.6167».adjMatrix`, `Papers.«arxiv-1406.6167».laplacianMatrix`,
  `Papers.«arxiv-1406.6167».normAdjMatrix`, `Papers.«arxiv-1406.6167».normLaplacianMatrix`,
  `Papers.«arxiv-1406.6167».sum_normAdjMatrix_eq_one`,
  `Papers.«arxiv-1406.6167».normLaplacianMatrix_eq_outLaplacian`
- `Papers.«arxiv-1406.6167».toDirectedMultigraph`,
  `Papers.«arxiv-1406.6167».outLaplacianMatrix_toDirectedMultigraph`,
  `Papers.«arxiv-1406.6167».arborescenceWeightSum_pos_iff`,
  `Papers.«arxiv-1406.6167».charpoly_laplacianMatrix_coeff_zero_eq_zero`,
  `Papers.«arxiv-1406.6167».isRoot_zero_charpoly_laplacianMatrix`,
  `Papers.«arxiv-1406.6167».lem_spanning_tree`,
  `Papers.«arxiv-1406.6167».eq_const_of_laplacianMatrix_mulVec_eq_zero`,
  `Papers.«arxiv-1406.6167».laplacianMatrix_mulVec_eq_zero_iff_const`
- `Papers.«arxiv-1406.6167».normAdjMatrix_row_sum`,
  `Papers.«arxiv-1406.6167».normLaplacianMatrix_mulVec_one`,
  `Papers.«arxiv-1406.6167».normLaplacianMatrix_rootMultiplicity_zero_eq_one_iff`,
  `Papers.«arxiv-1406.6167».normLaplacianMatrix_eigenvalue_dist_one_le`,
  `Papers.«arxiv-1406.6167».lemma_new_graph`
- `Papers.«arxiv-1406.6167».AchievesConsensus`,
  `Papers.«arxiv-1406.6167».achievesConsensus_def`,
  `Papers.«arxiv-1406.6167».achievesConsensus_iff`,
  `Papers.«arxiv-1406.6167».achievesConsensus_iff_norm`
- `Papers.«arxiv-1406.6167».threeAgentBenchmarkDigraph`,
  `Papers.«arxiv-1406.6167».threeAgentBenchmarkDigraph_properties`,
  `Papers.«arxiv-1406.6167».threeAgentOutStar_not_spanning_tree`

## Source correspondence

- `Consensus_RHC_one_column.tex` (`arXiv:1406.6167v1`):
  - Section 2 (`Consensus_RHC_one_column.tex:177-218`): `adjMatrix`, `laplacianMatrix`, and Lemma 1
    (`charpoly_laplacianMatrix_coeff_zero_eq_zero`, `isRoot_zero_charpoly_laplacianMatrix`,
    `lem_spanning_tree`, `laplacianMatrix_mulVec_eq_zero_iff_const`), plus Definition 1
    (`AchievesConsensus`, `achievesConsensus_def`, `achievesConsensus_iff`,
    `achievesConsensus_iff_norm`).
  - Section 4.1, Lemma 2 (`Consensus_RHC_one_column.tex:338-340`): `normAdjMatrix`,
    `normLaplacianMatrix`, `normLaplacianMatrix_eq_outLaplacian`, `normAdjMatrix_row_sum`,
    `normLaplacianMatrix_mulVec_one`, `normLaplacianMatrix_rootMultiplicity_zero_eq_one_iff`,
    `normLaplacianMatrix_eigenvalue_dist_one_le`, `lemma_new_graph`.

## Formalization notes

See `Papers/arxiv-1406.6167/README.md` (`## Formalization Notes`) for the explicit positive
out-degree guard `∀ i, 0 < G.outDegree i` used in graph normalization (`lemma_new_graph`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_1406_6167

/-! ### Adjacency, Laplacian, and Row-Normalized Matrices -/

section AdjacencyAndLaplacian

variable {V : Type*}

/-- The `(0, 1)`-valued adjacency matrix of a communication digraph `G`, where
`adjMatrix G i j = 1` when `G.Adj i j` (agent `i` receives state information from `j`) and `0`
otherwise. -/
@[expose] def adjMatrix (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then 1 else 0

/-- Definitional expansion of `adjMatrix`. -/
lemma adjMatrix_def (G : Digraph V) [DecidableRel G.Adj] :
    adjMatrix G = Matrix.of fun i j ↦ if G.Adj i j then 1 else 0 := rfl

/-- Entrywise evaluation of `adjMatrix G`. -/
@[simp, grind =] theorem adjMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    adjMatrix G i j = if G.Adj i j then 1 else 0 := rfl

/-- Every entry of `adjMatrix G` is nonnegative. -/
theorem adjMatrix_nonneg (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ adjMatrix G i j := by
  simp only [adjMatrix_apply]; split_ifs <;> norm_num

/-- On a finite vertex type, `(adjMatrix G).outWeight i` equals `(G.outDegree i : ℝ)`. -/
@[simp] theorem outWeight_adjMatrix [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    (adjMatrix G).outWeight i = (G.outDegree i : ℝ) := by
  rw [Matrix.outWeight_def, Digraph.outDegree_eq_card_filter]
  simp only [adjMatrix_apply, Finset.sum_boole]

/-- The unnormalized graph Laplacian `(adjMatrix G).outLaplacian` of a finite digraph `G`. -/
@[expose] noncomputable def laplacianMatrix [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  (adjMatrix G).outLaplacian

/-- Definitional expansion of `laplacianMatrix`. -/
lemma laplacianMatrix_def [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    laplacianMatrix G = (adjMatrix G).outLaplacian := rfl

/-- Entrywise evaluation of `laplacianMatrix G`. -/
@[simp, grind =] theorem laplacianMatrix_apply [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (i j : V) :
    laplacianMatrix G i j =
      (if i = j then (G.outDegree i : ℝ) else 0) - if G.Adj i j then 1 else 0 := by
  rw [laplacianMatrix_def, Matrix.outLaplacian_apply, outWeight_adjMatrix, adjMatrix_apply]

/-- Constant vectors lie in the right kernel of `laplacianMatrix G`. -/
theorem laplacianMatrix_mulVec_const [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    laplacianMatrix G *ᵥ (fun _ ↦ c) = 0 :=
  Matrix.outLaplacian_mulVec_const (adjMatrix G) c

/-- The all-ones vector lies in the right kernel of `laplacianMatrix G`. -/
@[simp] theorem laplacianMatrix_mulVec_one [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] :
    laplacianMatrix G *ᵥ (1 : V → ℝ) = 0 :=
  laplacianMatrix_mulVec_const G 1

/-- The row-normalized adjacency matrix of `G`, scaling row `i` of `adjMatrix G` by
`(G.outDegree i : ℝ)⁻¹`. -/
@[expose]
noncomputable def normAdjMatrix [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ adjMatrix G i j / (G.outDegree i : ℝ)

/-- Definitional expansion of `normAdjMatrix`. -/
lemma normAdjMatrix_def [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    normAdjMatrix G = Matrix.of fun i j ↦ adjMatrix G i j / (G.outDegree i : ℝ) := rfl

/-- Entrywise evaluation of `normAdjMatrix G`. -/
@[simp, grind =] theorem normAdjMatrix_apply [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (i j : V) :
    normAdjMatrix G i j = adjMatrix G i j / (G.outDegree i : ℝ) := rfl

/-- Every entry of `normAdjMatrix G` is nonnegative. -/
theorem normAdjMatrix_nonneg [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ normAdjMatrix G i j :=
  div_nonneg (adjMatrix_nonneg G i j) (Nat.cast_nonneg _)

/-- When every vertex has positive out-degree, each row of `normAdjMatrix G` sums to `1`. -/
theorem sum_normAdjMatrix_eq_one [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hdeg : ∀ i, 0 < G.outDegree i) (i : V) :
    ∑ j : V, normAdjMatrix G i j = 1 := by
  have hpos : (0 : ℝ) < (G.outDegree i : ℝ) := Nat.cast_pos.mpr (hdeg i)
  simp only [normAdjMatrix_apply, ← Finset.sum_div]
  rw [← Matrix.outWeight_def, outWeight_adjMatrix, div_self hpos.ne']

/-- When every vertex has positive out-degree, `(normAdjMatrix G).outWeight i = 1` for every
vertex `i`. -/
theorem outWeight_normAdjMatrix [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hdeg : ∀ i, 0 < G.outDegree i) (i : V) :
    (normAdjMatrix G).outWeight i = 1 :=
  sum_normAdjMatrix_eq_one G hdeg i

/-- The row-normalized Laplacian matrix
`Matrix.diagonal (fun i ↦ (G.outDegree i : ℝ)⁻¹) * laplacianMatrix G` of `G`. -/
@[expose] noncomputable def normLaplacianMatrix [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ (G.outDegree i : ℝ)⁻¹) * laplacianMatrix G

/-- Definitional expansion of `normLaplacianMatrix`. -/
lemma normLaplacianMatrix_def [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    normLaplacianMatrix G =
      Matrix.diagonal (fun i ↦ (G.outDegree i : ℝ)⁻¹) * laplacianMatrix G := rfl

/-- Entrywise evaluation of `normLaplacianMatrix G`. -/
@[simp, grind =] theorem normLaplacianMatrix_apply [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (i j : V) :
    normLaplacianMatrix G i j = (G.outDegree i : ℝ)⁻¹ * laplacianMatrix G i j := by
  simp [normLaplacianMatrix_def]

/-- When every vertex has positive out-degree, `normLaplacianMatrix G` equals the out-Laplacian
`(normAdjMatrix G).outLaplacian`. -/
theorem normLaplacianMatrix_eq_outLaplacian [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.outDegree i) :
    normLaplacianMatrix G = (normAdjMatrix G).outLaplacian := by
  ext i j
  have hpos : (G.outDegree i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg i)).ne'
  rw [normLaplacianMatrix_apply, Matrix.outLaplacian_apply, outWeight_normAdjMatrix G hdeg i,
    laplacianMatrix_def, Matrix.outLaplacian_apply, outWeight_adjMatrix, normAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [mul_sub, inv_mul_cancel₀ hpos, div_eq_inv_mul]
  · simp [hij, div_eq_inv_mul]

/-- Constant vectors lie in the right kernel of `normLaplacianMatrix G`. -/
theorem normLaplacianMatrix_mulVec_const [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (c : ℝ) :
    normLaplacianMatrix G *ᵥ (fun _ ↦ c) = 0 := by
  rw [normLaplacianMatrix_def, ← Matrix.mulVec_mulVec, laplacianMatrix_mulVec_const,
    Matrix.mulVec_zero]

/-- The all-ones vector lies in the right kernel of `normLaplacianMatrix G`. -/
@[simp] theorem normLaplacianMatrix_mulVec_one [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] :
    normLaplacianMatrix G *ᵥ (1 : V → ℝ) = 0 :=
  normLaplacianMatrix_mulVec_const G 1

end AdjacencyAndLaplacian

/-! ### Directed Matrix-Tree Bridge and Spanning-Tree Spectral Characterization -/

section SpanningTreeAndSpectrum

variable {V : Type*}

/-- The directed multigraph associated with `G : Digraph V`, whose edges are subtype pairs
`{e : V × V // G.Adj e.1 e.2}` with source `e.1.1` and target `e.1.2`. -/
@[expose]
def toDirectedMultigraph (G : Digraph V) : DirectedMultigraph V {e : V × V // G.Adj e.1 e.2} where
  src e := e.1.1
  tgt e := e.1.2

/-- Definitional expansion of `toDirectedMultigraph`. -/
lemma toDirectedMultigraph_def (G : Digraph V) :
    toDirectedMultigraph G = ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩ := rfl

/-- Source vertex of an edge in `toDirectedMultigraph G`. -/
@[simp, grind =] theorem toDirectedMultigraph_src (G : Digraph V)
    (e : {e : V × V // G.Adj e.1 e.2}) :
    (toDirectedMultigraph G).src e = e.1.1 := rfl

/-- Target vertex of an edge in `toDirectedMultigraph G`. -/
@[simp, grind =] theorem toDirectedMultigraph_tgt (G : Digraph V)
    (e : {e : V × V // G.Adj e.1 e.2}) :
    (toDirectedMultigraph G).tgt e = e.1.2 := rfl

private lemma outEdges_card_toDirectedMultigraph [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (u : V) :
    ((toDirectedMultigraph G).outEdges u).card = G.outDegree u := by
  rw [Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.1.2) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    (fun v hv ↦ ?_)
  · have hsrc : e.1.1 = u := ((toDirectedMultigraph G).mem_outEdges u e).mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc ▸ e.2⟩
  · have h1 : e₁.1.1 = u := ((toDirectedMultigraph G).mem_outEdges u e₁).mp he₁
    have h2 : e₂.1.1 = u := ((toDirectedMultigraph G).mem_outEdges u e₂).mp he₂
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
  · have hadj : G.Adj u v := (Finset.mem_filter.mp hv).2
    exact ⟨⟨(u, v), hadj⟩, ((toDirectedMultigraph G).mem_outEdges u ⟨(u, v), hadj⟩).mpr rfl, rfl⟩

private lemma outLaplacianMatrix_toDirectedMultigraph_sourceScale [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    (toDirectedMultigraph G).outLaplacianMatrix (fun e ↦ f e.1.1) =
      Matrix.diagonal f * laplacianMatrix G := by
  ext u v
  rw [DirectedMultigraph.outLaplacianMatrix_apply, Matrix.diagonal_mul, laplacianMatrix_apply]
  have h1 : ∑ e ∈ (toDirectedMultigraph G).outEdges u, f e.1.1 = (G.outDegree u : ℝ) * f u := by
    have hcongr : ∑ e ∈ (toDirectedMultigraph G).outEdges u, f e.1.1 =
        ∑ _ ∈ (toDirectedMultigraph G).outEdges u, f u :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [show e.1.1 = u from ((toDirectedMultigraph G).mem_outEdges u e).mp he]
    rw [hcongr, Finset.sum_const, outEdges_card_toDirectedMultigraph, nsmul_eq_mul]
  have h2 : ∑ e ∈ ((toDirectedMultigraph G).outEdges u).filter
      (fun e ↦ (toDirectedMultigraph G).tgt e = v), f e.1.1 =
      f u * (if G.Adj u v then 1 else 0) := by
    by_cases huv : G.Adj u v
    · have hfilt : ((toDirectedMultigraph G).outEdges u).filter
          (fun e ↦ (toDirectedMultigraph G).tgt e = v) = {⟨(u, v), huv⟩} := by
        ext e
        rw [Finset.mem_filter, DirectedMultigraph.mem_outEdges, toDirectedMultigraph_src,
          toDirectedMultigraph_tgt, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      simp [huv]
    · have hfilt : ((toDirectedMultigraph G).outEdges u).filter
          (fun e ↦ (toDirectedMultigraph G).tgt e = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he htgt
        have hsrc : e.1.1 = u := ((toDirectedMultigraph G).mem_outEdges u e).mp he
        exact huv (hsrc ▸ htgt ▸ e.2)
      rw [hfilt, Finset.sum_empty]
      simp [huv]
  rw [h1, h2]
  split_ifs with huv <;> ring

/-- With unit edge weights `1`, the outgoing Laplacian of `toDirectedMultigraph G` coincides with
`laplacianMatrix G`. -/
theorem outLaplacianMatrix_toDirectedMultigraph [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] :
    (toDirectedMultigraph G).outLaplacianMatrix (fun _ ↦ (1 : ℝ)) = laplacianMatrix G := by
  simpa using outLaplacianMatrix_toDirectedMultigraph_sourceScale G (fun _ ↦ 1)

private inductive ReachesInSteps {α : Type*} (G : Digraph α) (r : α) : ℕ → α → Prop
  | zero : ReachesInSteps G r 0 r
  | succ {k : ℕ} {u v : α} : G.Adj u v → ReachesInSteps G r k v → ReachesInSteps G r (k + 1) u

private lemma exists_reachesInSteps_of_reflTransGen {α : Type*} {G : Digraph α} {u r : α}
    (h : Relation.ReflTransGen G.Adj u r) : ∃ k, ReachesInSteps G r k u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero⟩
  | @head _ _ hab _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .succ hab hk⟩

private lemma reachesInSteps_ne {α : Type*} {G : Digraph α} {r v : α} {n : ℕ}
    (h : ReachesInSteps G r n v) (hv : v ≠ r) :
    0 < n ∧ ∃ u, G.Adj v u ∧ ReachesInSteps G r (n - 1) u := by
  cases h with
  | zero => exact (hv rfl).elim
  | succ hadj hnext => exact ⟨Nat.succ_pos _, _, hadj, hnext⟩

private lemma exists_isInArborescence_iff_forall_reflTransGen [Finite V] (G : Digraph V)
    (r : V) :
    (∃ T, (toDirectedMultigraph G).IsInArborescence r T) ↔
      ∀ v : V, Relation.ReflTransGen G.Adj v r := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨T, hT⟩ v
    exact Relation.ReflTransGen.mono (fun _ _ ⟨e, _, hs, ht⟩ ↦ hs ▸ ht ▸ e.2) v r (hT.2.2 v)
  · intro hreach
    have hex : ∀ v : V, ∃ k, ReachesInSteps G r k v :=
      fun v ↦ exists_reachesInSteps_of_reflTransGen (hreach v)
    let dist : V → ℕ := fun v ↦ Nat.find (hex v)
    have hex_next : ∀ v : {v : V // v ≠ r},
        ∃ u, G.Adj v.1 u ∧ ReachesInSteps G r (dist v.1 - 1) u :=
      fun v ↦ (reachesInSteps_ne (Nat.find_spec (hex v.1)) v.2).2
    let next : {v : V // v ≠ r} → V := fun v ↦ Classical.choose (hex_next v)
    have hnext_adj : ∀ v, G.Adj v.1 (next v) := fun v ↦ (Classical.choose_spec (hex_next v)).1
    have hdist_pos : ∀ v : {v : V // v ≠ r}, 0 < dist v.1 :=
      fun v ↦ (reachesInSteps_ne (Nat.find_spec (hex v.1)) v.2).1
    have hdist_lt : ∀ v : {v : V // v ≠ r}, dist (next v) < dist v.1 := fun v ↦ by
      have hle : dist (next v) ≤ dist v.1 - 1 :=
        Nat.find_le (Classical.choose_spec (hex_next v)).2
      have hpos := hdist_pos v
      omega
    let φ : {v : V // v ≠ r} → {e : V × V // G.Adj e.1 e.2} :=
      fun v ↦ ⟨(v.1, next v), hnext_adj v⟩
    have hwalk : ∀ m x, dist x = m →
        Relation.ReflTransGen
          (fun a b ↦ ∃ hv : a ≠ r, (toDirectedMultigraph G).tgt (φ ⟨a, hv⟩) = b) x r := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro x hx
        by_cases hxr : x = r
        · subst hxr; exact .refl
        · let v : {v : V // v ≠ r} := ⟨x, hxr⟩
          have hlt : dist (next v) < m := hx ▸ hdist_lt v
          exact .head ⟨hxr, rfl⟩ (ih (dist (next v)) hlt (next v) rfl)
    have hacyc : (toDirectedMultigraph G).IsAcyclicChoice r φ :=
      ⟨fun _ ↦ rfl, fun v ↦ hwalk (dist v.1) v.1 rfl⟩
    exact ⟨((toDirectedMultigraph G).inArborescenceEquivAcyclicChoice r).symm ⟨φ, hacyc⟩,
      ((toDirectedMultigraph G).inArborescenceEquivAcyclicChoice r).symm ⟨φ, hacyc⟩ |>.2⟩

private lemma arborescenceWeightSum_pos_iff_of_pos [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {w : {e : V × V // G.Adj e.1 e.2} → ℝ} (hw : ∀ e, 0 < w e) (r : V) :
    0 < (toDirectedMultigraph G).arborescenceWeightSum w r ↔
      ∀ v : V, Relation.ReflTransGen G.Adj v r := by
  classical
  rw [← exists_isInArborescence_iff_forall_reflTransGen G r,
    DirectedMultigraph.arborescenceWeightSum_def]
  have hterm_pos : ∀ T : Finset {e : V × V // G.Adj e.1 e.2}, 0 < ∏ e ∈ T, w e :=
    fun T ↦ Finset.prod_pos fun e _ ↦ hw e
  constructor
  · intro hpos
    by_contra hno
    have hemp : Finset.univ.filter ((toDirectedMultigraph G).IsInArborescence r) = ∅ := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hT ↦ hno ⟨T, hT⟩
    rw [hemp, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨T, hT⟩
    exact Finset.sum_pos' (fun T' _ ↦ (hterm_pos T').le)
      ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, hterm_pos T⟩

private lemma arborescenceWeightSum_nonneg_of_pos [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] {w : {e : V × V // G.Adj e.1 e.2} → ℝ} (hw : ∀ e, 0 < w e) (r : V) :
    0 ≤ (toDirectedMultigraph G).arborescenceWeightSum w r := by
  classical
  rw [DirectedMultigraph.arborescenceWeightSum_def]
  exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun e _ ↦ (hw e).le

private lemma charpoly_coeff_zero_eq_zero_of_det_eq_zero {R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [NoZeroDivisors R] [Nontrivial R] {M : Matrix V V R} (hdet : M.det = 0) :
    M.charpoly.coeff 0 = 0 := by
  have h := M.det_eq_sign_charpoly_coeff
  rw [hdet, zero_eq_mul] at h
  exact h.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private lemma rootMultiplicity_zero_eq_one_iff_of_coeff_zero {M : Matrix V V ℝ}
    [Fintype V] [DecidableEq V] (h0 : M.charpoly.coeff 0 = 0) :
    M.charpoly.rootMultiplicity 0 = 1 ↔ M.charpoly.coeff 1 ≠ 0 := by
  have hp_ne : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  have hge : 1 ≤ M.charpoly.rootMultiplicity 0 := by
    rw [Polynomial.le_rootMultiplicity_iff hp_ne, map_zero, sub_zero, pow_one]
    have hdvd : Polynomial.X ^ 1 ∣ M.charpoly := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Nat.lt_one_iff.mp hd]
      exact h0
    simpa using hdvd
  have hle_iff : M.charpoly.rootMultiplicity 0 ≤ 1 ↔ M.charpoly.coeff 1 ≠ 0 := by
    rw [Polynomial.rootMultiplicity_le_iff hp_ne, map_zero, sub_zero, Polynomial.X_pow_dvd_iff,
      not_forall]
    constructor
    · rintro ⟨d, hd⟩
      push Not at hd
      have hd1 : d = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hd.1 with hd0 | rfl
        · exact absurd h0 (Nat.lt_one_iff.mp hd0 ▸ hd.2)
        · rfl
      exact hd1 ▸ hd.2
    · intro h1
      exact ⟨1, fun h ↦ h1 (h (Nat.lt_succ_self 1))⟩
  exact ⟨fun h ↦ hle_iff.mp h.le, fun h ↦ le_antisymm (hle_iff.mpr h) hge⟩

private lemma rootMultiplicity_zero_outLaplacianMatrix_eq_one_iff [Fintype V] [DecidableEq V]
    [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {w : {e : V × V // G.Adj e.1 e.2} → ℝ} (hw : ∀ e, 0 < w e) :
    ((toDirectedMultigraph G).outLaplacianMatrix w).charpoly.rootMultiplicity 0 = 1 ↔
      G.reverse.IsQuasiStronglyConnected := by
  have h0 : ((toDirectedMultigraph G).outLaplacianMatrix w).charpoly.coeff 0 = 0 :=
    charpoly_coeff_zero_eq_zero_of_det_eq_zero
      ((toDirectedMultigraph G).det_outLaplacianMatrix_eq_zero w)
  rw [rootMultiplicity_zero_eq_one_iff_of_coeff_zero h0,
    (toDirectedMultigraph G).coeff_one_charpoly_outLaplacianMatrix w, mul_ne_zero_iff]
  have hsign : (-1 : ℝ) ^ (Fintype.card V - 1) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [and_iff_right hsign]
  have hnn : ∀ r : V, 0 ≤ (toDirectedMultigraph G).arborescenceWeightSum w r :=
    fun r ↦ arborescenceWeightSum_nonneg_of_pos G hw r
  have hsum_ne : (∑ r : V, (toDirectedMultigraph G).arborescenceWeightSum w r ≠ 0) ↔
      ∃ r : V, 0 < (toDirectedMultigraph G).arborescenceWeightSum w r := by
    constructor
    · intro hne
      by_contra hno
      push Not at hno
      exact hne (le_antisymm (Finset.sum_nonpos fun r _ ↦ hno r)
        (Finset.sum_nonneg fun r _ ↦ hnn r))
    · rintro ⟨r, hr⟩
      exact (Finset.sum_pos' (fun x _ ↦ hnn x) ⟨r, Finset.mem_univ r, hr⟩).ne'
  rw [hsum_ne]
  simp_rw [arborescenceWeightSum_pos_iff_of_pos G hw, Digraph.isQuasiStronglyConnected_iff]
  exact exists_congr fun r ↦ forall_congr' fun v ↦ Digraph.reflTransGen_reverse_iff.symm

/-- For unit edge weights, `(toDirectedMultigraph G).arborescenceWeightSum (fun _ ↦ 1) r` is
strictly positive if and only if every vertex reaches `r` along directed walks in `G`. -/
theorem arborescenceWeightSum_pos_iff [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V) :
    0 < (toDirectedMultigraph G).arborescenceWeightSum (fun _ ↦ (1 : ℝ)) r ↔
      ∀ v : V, Relation.ReflTransGen G.Adj v r :=
  arborescenceWeightSum_pos_iff_of_pos G (fun _ ↦ zero_lt_one) r

/-- On a nonempty finite vertex type, the constant term of `(laplacianMatrix G).charpoly` is `0`.
-/
theorem charpoly_laplacianMatrix_coeff_zero_eq_zero [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] :
    (laplacianMatrix G).charpoly.coeff 0 = 0 := by
  rw [← outLaplacianMatrix_toDirectedMultigraph G]
  exact charpoly_coeff_zero_eq_zero_of_det_eq_zero
    ((toDirectedMultigraph G).det_outLaplacianMatrix_eq_zero _)

/-- On a nonempty finite vertex type, `0` is a root of `(laplacianMatrix G).charpoly`. -/
theorem isRoot_zero_charpoly_laplacianMatrix [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] :
    (laplacianMatrix G).charpoly.IsRoot 0 := by
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
  exact charpoly_laplacianMatrix_coeff_zero_eq_zero G

/-- Lemma 1 (`Consensus_RHC_one_column.tex:194-197`):
on a nonempty finite vertex type, `0` is a simple eigenvalue of `laplacianMatrix G` if and only
if `G.reverse.IsQuasiStronglyConnected` (equivalently, some root vertex `r` is reachable from
every vertex along `G.Adj`). -/
theorem lem_spanning_tree [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] :
    (laplacianMatrix G).charpoly.rootMultiplicity 0 = 1 ↔
      G.reverse.IsQuasiStronglyConnected := by
  rw [← outLaplacianMatrix_toDirectedMultigraph G]
  exact rootMultiplicity_zero_outLaplacianMatrix_eq_one_iff G (fun _ ↦ zero_lt_one)

/-- Every vector in the right kernel of `laplacianMatrix G` equals the value at a globally
reaching root `r` of `G.reverse`. -/
theorem eq_const_of_laplacianMatrix_mulVec_eq_zero [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hconn : G.reverse.IsQuasiStronglyConnected) {x : V → ℝ}
    (hx : laplacianMatrix G *ᵥ x = 0) : ∃ c : ℝ, x = fun _ ↦ c := by
  obtain ⟨r, hr⟩ := hconn
  have hreach : ∀ v : V, Relation.ReflTransGen G.Adj v r :=
    fun v ↦ Digraph.reflTransGen_reverse_iff.mp (hr v)
  have hne : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ r⟩
  have hmax_step : ∀ {y : V → ℝ}, laplacianMatrix G *ᵥ y = 0 →
      ∀ {u v : V}, G.Adj u v → y u = Finset.univ.sup' hne y → y v = Finset.univ.sup' hne y := by
    intro y hy u v huv hu
    have hrow : ∑ j : V, adjMatrix G u j * (y u - y j) = 0 := by
      have hu' := congrFun hy u
      rwa [laplacianMatrix_def, Matrix.outLaplacian_mulVec_apply, Pi.zero_apply] at hu'
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ adjMatrix G u j * (y u - y j) :=
      fun j _ ↦ mul_nonneg (adjMatrix_nonneg G u j)
        (sub_nonneg.mpr ((Finset.le_sup' y (Finset.mem_univ j)).trans_eq hu.symm))
    have hv0 : adjMatrix G u v * (y u - y v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hrow v (Finset.mem_univ v)
    simp only [adjMatrix_apply, huv, ↓reduceIte, one_mul, sub_eq_zero] at hv0
    exact hv0.symm.trans hu
  have hval_at_r : ∀ {y : V → ℝ}, laplacianMatrix G *ᵥ y = 0 →
      y r = Finset.univ.sup' hne y := by
    intro y hy
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne y
    have hwalk : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b →
        y a = Finset.univ.sup' hne y → y b = Finset.univ.sup' hne y := by
      intro a b hab
      induction hab with
      | refl => exact id
      | tail _ hbc ih => exact fun ha ↦ hmax_step hy hbc (ih ha)
    exact hwalk (hreach i₀) hi₀.symm
  have hsup : x r = Finset.univ.sup' hne x := hval_at_r hx
  have hneg : laplacianMatrix G *ᵥ (-x) = 0 := by rw [Matrix.mulVec_neg, hx, neg_zero]
  have hsup_neg : (-x) r = Finset.univ.sup' hne (-x) := hval_at_r hneg
  refine ⟨x r, funext fun v ↦ le_antisymm ?_ ?_⟩
  · exact (Finset.le_sup' x (Finset.mem_univ v)).trans_eq hsup.symm
  · have hle : (-x) v ≤ (-x) r := (Finset.le_sup' (-x) (Finset.mem_univ v)).trans_eq hsup_neg.symm
    exact neg_le_neg_iff.mp hle

/-- Lemma 1 (`Consensus_RHC_one_column.tex:194-197`) right-kernel
characterization: under `G.reverse.IsQuasiStronglyConnected`, the right kernel of
`laplacianMatrix G` consists precisely of constant vectors. -/
theorem laplacianMatrix_mulVec_eq_zero_iff_const [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hconn : G.reverse.IsQuasiStronglyConnected) {x : V → ℝ} :
    laplacianMatrix G *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c :=
  ⟨eq_const_of_laplacianMatrix_mulVec_eq_zero G hconn,
    by rintro ⟨c, rfl⟩; exact laplacianMatrix_mulVec_const G c⟩

end SpanningTreeAndSpectrum

/-! ### Normalized Laplacian Properties -/

section NormalizedLaplacian

variable {V : Type*}

/-- Every row of `normAdjMatrix G` sums to `1` when every vertex has positive out-degree. -/
theorem normAdjMatrix_row_sum [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hdeg : ∀ i, 0 < G.outDegree i) :
    ∀ i : V, ∑ j : V, normAdjMatrix G i j = 1 :=
  sum_normAdjMatrix_eq_one G hdeg

/-- When every vertex has positive out-degree on a nonempty finite vertex type, `0` is a simple
eigenvalue of `normLaplacianMatrix G` if and only if `G.reverse.IsQuasiStronglyConnected`. -/
theorem normLaplacianMatrix_rootMultiplicity_zero_eq_one_iff [Fintype V] [DecidableEq V]
    [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.outDegree i) :
    (normLaplacianMatrix G).charpoly.rootMultiplicity 0 = 1 ↔
      G.reverse.IsQuasiStronglyConnected := by
  let w : {e : V × V // G.Adj e.1 e.2} → ℝ := fun e ↦ (G.outDegree e.1.1 : ℝ)⁻¹
  have hw : ∀ e, 0 < w e := fun e ↦ inv_pos.mpr (Nat.cast_pos.mpr (hdeg e.1.1))
  have hmat : (toDirectedMultigraph G).outLaplacianMatrix w = normLaplacianMatrix G := by
    simpa [normLaplacianMatrix_def] using
      outLaplacianMatrix_toDirectedMultigraph_sourceScale G (fun i ↦ (G.outDegree i : ℝ)⁻¹)
  rw [← hmat]
  exact rootMultiplicity_zero_outLaplacianMatrix_eq_one_iff G hw

/-- Every complex eigenvalue `μ` of `normLaplacianMatrix G` lies in the closed unit disc
`‖μ - 1‖ ≤ 1`. -/
theorem normLaplacianMatrix_eigenvalue_dist_one_le [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] {μ : ℂ}
    (hμ : ((normLaplacianMatrix G).map Complex.ofRealHom).charpoly.IsRoot μ) :
    ‖μ - 1‖ ≤ 1 := by
  let M : Matrix V V ℂ := (normLaplacianMatrix G).map Complex.ofRealHom
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (M.isRoot_charpoly_mem_iUnion_gershgorinDisc hμ)
  rw [Matrix.mem_gershgorinDisc_iff] at hi
  by_cases hdeg : G.outDegree i = 0
  · have hdiag0 : M i i = 0 := by simp [M, hdeg]
    have hoff0 : M.offDiagRowSum i = 0 := by
      rw [Matrix.offDiagRowSum_def]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [M, hdeg]
    rw [hdiag0, sub_zero, hoff0] at hi
    have hμ0 : μ = 0 := norm_eq_zero.mp (le_antisymm hi (norm_nonneg μ))
    simp [hμ0]
  · have hpos : (0 : ℝ) < (G.outDegree i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    let a : ℝ := adjMatrix G i i
    let s : ℝ := ∑ j ∈ Finset.univ.erase i, adjMatrix G i j
    have ha_nn : 0 ≤ a := adjMatrix_nonneg G i i
    have hsum : (G.outDegree i : ℝ) = a + s := by
      rw [← outWeight_adjMatrix G i, Matrix.outWeight_def,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ adjMatrix G i j) (Finset.mem_univ i)]
    have hs_le : s ≤ (G.outDegree i : ℝ) := by linarith
    let c : ℝ := (G.outDegree i : ℝ)⁻¹ * s
    have hc_le : c ≤ 1 := by
      calc c = s / (G.outDegree i : ℝ) := by ring
        _ ≤ 1 := (div_le_one hpos).mpr hs_le
    have hMii : M i i = (c : ℂ) := by
      simp only [M, Matrix.map_apply, Complex.ofRealHom_eq_coe, normLaplacianMatrix_apply,
        laplacianMatrix_apply, ↓reduceIte, c]
      congr 1
      have hsub : (G.outDegree i : ℝ) - (if G.Adj i i then 1 else 0) = s := by
        change (G.outDegree i : ℝ) - a = s; linarith
      rw [hsub]
    have hoff : M.offDiagRowSum i = c := by
      rw [Matrix.offDiagRowSum_def]
      have hcongr : ∑ j ∈ Finset.univ.erase i, ‖M i j‖ =
          ∑ j ∈ Finset.univ.erase i, (G.outDegree i : ℝ)⁻¹ * adjMatrix G i j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [M, Matrix.map_apply, Complex.ofRealHom_eq_coe, normLaplacianMatrix_apply,
          laplacianMatrix_def, Matrix.outLaplacian_apply_of_ne _ hij]
        rw [Complex.norm_real, Real.norm_eq_abs, mul_neg, abs_neg,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (adjMatrix_nonneg G i j))]
      rw [hcongr, ← Finset.mul_sum]
    have htri : ‖μ - 1‖ ≤ ‖μ - (c : ℂ)‖ + ‖(c : ℂ) - 1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (μ - (c : ℂ)) ((c : ℂ) - 1)
    have hdiff : ‖(c : ℂ) - 1‖ = 1 - c := by
      rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hc_le)]
      ring
    rw [hMii, hoff] at hi
    linarith

/-- Lemma 2 (`Consensus_RHC_one_column.tex:338-340`):
on a nonempty finite digraph with positive out-degrees, `normAdjMatrix G` is row-stochastic,
`normLaplacianMatrix G *ᵥ 1 = 0`, `0` is a simple eigenvalue of `normLaplacianMatrix G` if and
only if `G.reverse.IsQuasiStronglyConnected`, and every complex eigenvalue of
`normLaplacianMatrix G` satisfies `‖μ - 1‖ ≤ 1`. -/
theorem lemma_new_graph [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (hdeg : ∀ i, 0 < G.outDegree i) :
    (∀ i : V, ∑ j : V, normAdjMatrix G i j = 1) ∧
      normLaplacianMatrix G *ᵥ (1 : V → ℝ) = 0 ∧
      ((normLaplacianMatrix G).charpoly.rootMultiplicity 0 = 1 ↔
        G.reverse.IsQuasiStronglyConnected) ∧
      (∀ μ : ℂ, ((normLaplacianMatrix G).map Complex.ofRealHom).charpoly.IsRoot μ →
        ‖μ - 1‖ ≤ 1) :=
  ⟨normAdjMatrix_row_sum G hdeg, normLaplacianMatrix_mulVec_one G,
    normLaplacianMatrix_rootMultiplicity_zero_eq_one_iff G hdeg,
    fun _ hμ ↦ normLaplacianMatrix_eigenvalue_dist_one_le G hμ⟩

end NormalizedLaplacian

/-! ### Multi-Agent Consensus Definition -/

section Consensus

/-- Definition 1 (`Consensus_RHC_one_column.tex:209-216`):
a multi-agent trajectory map `traj : (V → n → ℝ) → ℕ → V → n → ℝ` achieves consensus if for every
initial state `x₀` and every pair of agents `i, j : V`, the pairwise state difference
`traj x₀ k i - traj x₀ k j` converges to `0` as `k → ∞`. -/
@[expose] def AchievesConsensus {V n : Type*} (traj : (V → n → ℝ) → ℕ → V → n → ℝ) : Prop :=
  ∀ x₀ : V → n → ℝ, ∀ i j : V,
    Filter.Tendsto (fun k ↦ traj x₀ k i - traj x₀ k j) Filter.atTop (nhds 0)

/-- Definitional expansion of `AchievesConsensus`. -/
lemma achievesConsensus_def {V n : Type*} (traj : (V → n → ℝ) → ℕ → V → n → ℝ) :
    AchievesConsensus traj =
      ∀ x₀ : V → n → ℝ, ∀ i j : V,
        Filter.Tendsto (fun k ↦ traj x₀ k i - traj x₀ k j) Filter.atTop (nhds 0) := rfl

/-- Characterization of `AchievesConsensus`. -/
@[grind =] theorem achievesConsensus_iff {V n : Type*} (traj : (V → n → ℝ) → ℕ → V → n → ℝ) :
    AchievesConsensus traj ↔
      ∀ x₀ : V → n → ℝ, ∀ i j : V,
        Filter.Tendsto (fun k ↦ traj x₀ k i - traj x₀ k j) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Definition 1 (`Consensus_RHC_one_column.tex:209-216`) in Euclidean (`ℓ₂`) norm:
when the state space dimension `n` is finite, `AchievesConsensus traj` holds if and only if
`‖WithLp.toLp 2 (traj x₀ k i - traj x₀ k j)‖` converges to `0` for every initial state `x₀` and
pair of agents `i, j : V`. -/
theorem achievesConsensus_iff_norm {V n : Type*} [Fintype n]
    (traj : (V → n → ℝ) → ℕ → V → n → ℝ) :
    AchievesConsensus traj ↔
      ∀ x₀ : V → n → ℝ, ∀ i j : V,
        Filter.Tendsto (fun k ↦ ‖WithLp.toLp 2 (traj x₀ k i - traj x₀ k j)‖)
          Filter.atTop (nhds 0) := by
  rw [achievesConsensus_iff]
  refine forall₃_congr fun x₀ i j ↦ ?_
  have h1 : Filter.Tendsto (fun k ↦ traj x₀ k i - traj x₀ k j) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun k ↦ WithLp.toLp 2 (traj x₀ k i - traj x₀ k j))
        Filter.atTop (nhds 0) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hc := ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).tendsto 0).comp h
      simpa only [Function.comp_def, WithLp.toLp_zero] using hc
    · have hc := ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).tendsto 0).comp h
      simpa only [Function.comp_def, WithLp.ofLp_toLp, WithLp.ofLp_zero] using hc
  exact h1.trans tendsto_zero_iff_norm_tendsto_zero

end Consensus

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Three-agent communication digraph with arcs `(0, 1)`, `(0, 2)`, `(1, 2)`, `(2, 0)`, and
`(2, 1)`: loopless, positive out-degrees everywhere, and quasi-strongly connected converse. -/
@[expose] def threeAgentBenchmarkDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1)

/-- Decidable adjacency for `threeAgentBenchmarkDigraph`. -/
instance instDecidableRelThreeAgentBenchmarkDigraph :
    DecidableRel threeAgentBenchmarkDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1)))

/-- Definitional expansion of `threeAgentBenchmarkDigraph`. -/
lemma threeAgentBenchmarkDigraph_def :
    threeAgentBenchmarkDigraph =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1)⟩ := rfl

/-- Adjacency characterization for `threeAgentBenchmarkDigraph`. -/
@[simp, grind =] theorem threeAgentBenchmarkDigraph_adj (u v : Fin 3) :
    threeAgentBenchmarkDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) := Iff.rfl

/-- Decidable directed out-star on `Fin 3` with arcs `(0, 1)` and `(0, 2)`. -/
@[expose] def threeAgentOutStar : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2)

/-- Decidable adjacency for `threeAgentOutStar`. -/
instance instDecidableRelThreeAgentOutStar : DecidableRel threeAgentOutStar.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2)))

/-- Definitional expansion of `threeAgentOutStar`. -/
lemma threeAgentOutStar_def :
    threeAgentOutStar = ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2)⟩ := rfl

/-- Adjacency characterization for `threeAgentOutStar`. -/
@[simp, grind =] theorem threeAgentOutStar_adj (u v : Fin 3) :
    threeAgentOutStar.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) := Iff.rfl

/-- `threeAgentOutStar` coincides with `Digraph.outStarFinThree`. -/
theorem threeAgentOutStar_eq_outStarFinThree :
    threeAgentOutStar = Digraph.outStarFinThree := by
  ext u v
  simp

/-- Non-vacuity witness: `threeAgentBenchmarkDigraph` is loopless, has strictly positive
out-degrees, is quasi-strongly connected in reverse (rooted at `2`), has simple zero Laplacian
and normalized Laplacian eigenvalues, and satisfies `normAdjMatrix` row-sum stochasticity. -/
theorem threeAgentBenchmarkDigraph_properties :
    threeAgentBenchmarkDigraph.IsLoopless ∧
      (∀ i : Fin 3, 0 < threeAgentBenchmarkDigraph.outDegree i) ∧
      threeAgentBenchmarkDigraph.reverse.IsQuasiStronglyConnected ∧
      (laplacianMatrix threeAgentBenchmarkDigraph).charpoly.rootMultiplicity 0 = 1 ∧
      (normLaplacianMatrix threeAgentBenchmarkDigraph).charpoly.rootMultiplicity 0 = 1 ∧
      (∀ i : Fin 3, ∑ j : Fin 3, normAdjMatrix threeAgentBenchmarkDigraph i j = 1) := by
  have hloop : threeAgentBenchmarkDigraph.IsLoopless := by
    intro v hv; fin_cases v <;> simp at hv
  have hdeg : ∀ i : Fin 3, 0 < threeAgentBenchmarkDigraph.outDegree i := fun i ↦ by
    rw [Digraph.outDegree_pos_iff]
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
  have hconn : threeAgentBenchmarkDigraph.reverse.IsQuasiStronglyConnected := by
    refine ⟨2, fun v ↦ Digraph.reflTransGen_reverse_iff.mpr ?_⟩
    fin_cases v
    · exact .single (by simp)
    · exact .single (by simp)
    · exact .refl
  exact ⟨hloop, hdeg, hconn, (lem_spanning_tree threeAgentBenchmarkDigraph).mpr hconn,
    (normLaplacianMatrix_rootMultiplicity_zero_eq_one_iff threeAgentBenchmarkDigraph hdeg).mpr
      hconn,
    normAdjMatrix_row_sum threeAgentBenchmarkDigraph hdeg⟩

/-- Sharpness witness: on `Fin 3`, `threeAgentOutStar` (`0 → 1`, `0 → 2`) fails
`reverse.IsQuasiStronglyConnected`, so `0` is not a simple eigenvalue of its Laplacian. -/
theorem threeAgentOutStar_not_spanning_tree :
    ¬ threeAgentOutStar.reverse.IsQuasiStronglyConnected ∧
      (laplacianMatrix threeAgentOutStar).charpoly.rootMultiplicity 0 ≠ 1 := by
  have hnot : ¬ threeAgentOutStar.reverse.IsQuasiStronglyConnected := by
    rintro ⟨r, hr⟩
    have h1 := Digraph.reflTransGen_reverse_iff.mp (hr 1)
    have h2 := Digraph.reflTransGen_reverse_iff.mp (hr 2)
    have hr1 : 1 = r := by
      cases h1 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head _ _ hadj _ => simp at hadj
    have hr2 : 2 = r := by
      cases h2 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head _ _ hadj _ => simp at hadj
    exact absurd (hr1.trans hr2.symm) (by decide)
  exact ⟨hnot, mt (lem_spanning_tree threeAgentOutStar).mp hnot⟩

end Witnesses

end Papers.arxiv_1406_6167
