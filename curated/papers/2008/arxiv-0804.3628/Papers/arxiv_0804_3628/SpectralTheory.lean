module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiwei Liu and Tianping Chen, "Consensus Problems in Networks of Agents under Nonlinear Protocols
with Directed Interaction Topology", arXiv:0804.3628v1 (2008-04-22),
https://arxiv.org/abs/0804.3628. Original paper copyright (c) 2008 Xiwei Liu and Tianping Chen,
licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_0804_3628.GraphLaplacian
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Nonlinear Consensus Protocol Rewrite, Spectral Localization, and Left Zero Eigenvectors

Formalization of Sections III.A and III.B of Liu and Chen (`arXiv:0804.3628v1`):

1. **Nonlinear protocol rewrite**: the neighbor-sum coupling `protocolRHS` and its equivalence with
   the negative out-Laplacian action `protocolRHS_eq_neg_outLaplacian_mulVec` and
   `protocolRHS_apply_eq_neg_sum`.
2. **Directed spanning trees and algebraic/geometric zero-eigenvalue multiplicity**:
   `HasDirectedSpanningTree`, nonvanishing of the linear characteristic polynomial coefficient
   `HasDirectedSpanningTree.coeff_one_charpoly_outLaplacian_ne_zero` via Tutte's directed
   matrix-tree theorem, simple root multiplicity `1` at `0`
   (`HasDirectedSpanningTree.rootMultiplicity_zero_charpoly_outLaplacian`), kernel dimension `1`
   (`HasDirectedSpanningTree.finrank_ker_toLin'_outLaplacian_eq_one`), kernel constancy
   (`HasDirectedSpanningTree.eq_const_of_outLaplacian_mulVec_eq_zero`), rank `Fintype.card V - 1`
   (`HasDirectedSpanningTree.rank_outLaplacian_eq_card_sub_one`), and their strong-connectivity
   specializations (`rank_outLaplacian_eq_card_sub_one`,
   `rootMultiplicity_zero_charpoly_outLaplacian`).
3. **Gershgorin spectral localization**: nonnegative real part for every complex eigenvalue of
   `A.outLaplacian` (`re_nonneg_of_outLaplacian_map_mulVec_eq_smul`) and strict positivity of the
   real part for every nonzero eigenvalue (`re_pos_of_outLaplacian_map_mulVec_eq_smul`,
   `re_pos_of_aeval_charpoly_outLaplacian_eq_zero`).
4. **Positive normalized left zero eigenvector**: existence
   `exists_pos_vecMul_outLaplacian_eq_zero` via Perron–Frobenius for irreducible shifted matrices,
   canonical weights `stationaryWeights`, strict positivity `stationaryWeights_pos`, unit sum
   `sum_stationaryWeights_eq_one`, left-kernel annihilation `stationaryWeights_vecMul_outLaplacian`,
   one-dimensional left-kernel span `vecMul_outLaplacian_eq_zero_iff_exists_smul`, and uniqueness
   `stationaryWeights_eq_of_vecMul_eq_zero_of_sum_eq_one`.

## Main declarations (`namespace Papers.«arxiv-0804.3628»`)

- `protocolRHS`, `protocolRHS_def`, `protocolRHS_apply`,
  `protocolRHS_eq_neg_outLaplacian_mulVec`, `protocolRHS_apply_eq_neg_sum`
- `HasDirectedSpanningTree`, `hasDirectedSpanningTree_def`, `hasDirectedSpanningTree_iff`,
  `hasDirectedSpanningTree_of_isStronglyConnected`,
  `HasDirectedSpanningTree.coeff_one_charpoly_outLaplacian_ne_zero`,
  `HasDirectedSpanningTree.rootMultiplicity_zero_charpoly_outLaplacian`,
  `HasDirectedSpanningTree.finrank_ker_toLin'_outLaplacian_eq_one`,
  `HasDirectedSpanningTree.eq_const_of_outLaplacian_mulVec_eq_zero`,
  `HasDirectedSpanningTree.rank_outLaplacian_eq_card_sub_one`
- `re_nonneg_of_outLaplacian_map_mulVec_eq_smul`,
  `re_pos_of_outLaplacian_map_mulVec_eq_smul`,
  `re_pos_of_aeval_charpoly_outLaplacian_eq_zero`,
  `rank_outLaplacian_eq_card_sub_one`, `rootMultiplicity_zero_charpoly_outLaplacian`
- `exists_pos_vecMul_outLaplacian_eq_zero`, `stationaryWeights`, `stationaryWeights_pos`,
  `sum_stationaryWeights_eq_one`, `stationaryWeights_vecMul_outLaplacian`,
  `vecMul_outLaplacian_eq_zero_iff_exists_smul`,
  `stationaryWeights_eq_of_vecMul_eq_zero_of_sum_eq_one`
- Concrete witnesses (`witness_sectionFour_threeByThree`,
  `witness_spanningTree_not_stronglyConnected_twoByTwo`, `witness_oneByOne_stationaryWeights`)

## Source correspondence

- `arXiv:0804.3628v1`, Section III.A (`chent.tex`):
  - Eqs. (4), (5), and (7): `protocolRHS`, `protocolRHS_eq_neg_outLaplacian_mulVec`,
    `protocolRHS_apply_eq_neg_sum`.
- `arXiv:0804.3628v1`, Section III.B (`chent.tex`):
  - Lemma 2 (`Spectral localization`): `rank_outLaplacian_eq_card_sub_one`,
    `rootMultiplicity_zero_charpoly_outLaplacian`,
    `re_pos_of_outLaplacian_map_mulVec_eq_smul`,
    `re_pos_of_aeval_charpoly_outLaplacian_eq_zero`.
  - Remark 1 (`Directed spanning tree`): `HasDirectedSpanningTree`,
    `hasDirectedSpanningTree_of_isStronglyConnected`,
    `HasDirectedSpanningTree.coeff_one_charpoly_outLaplacian_ne_zero`,
    `HasDirectedSpanningTree.rootMultiplicity_zero_charpoly_outLaplacian`,
    `HasDirectedSpanningTree.finrank_ker_toLin'_outLaplacian_eq_one`,
    `HasDirectedSpanningTree.rank_outLaplacian_eq_card_sub_one`.
  - Lemma 3: `exists_pos_vecMul_outLaplacian_eq_zero`, `stationaryWeights`,
    `stationaryWeights_pos`, `sum_stationaryWeights_eq_one`,
    `stationaryWeights_vecMul_outLaplacian`, `vecMul_outLaplacian_eq_zero_iff_exists_smul`,
    `stationaryWeights_eq_of_vecMul_eq_zero_of_sum_eq_one`.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_0804_3628

/-! ### Section III.A: Nonlinear consensus protocol rewrite -/

section Protocol

variable {V : Type*}

/-- Right-hand side `∑ j ∈ neighborFinset A i, A i j * (h (x j) - h (x i))` of the nonlinear
consensus protocol at agent `i`. -/
noncomputable def protocolRHS [Fintype V] (A : Matrix V V ℝ) (h : ℝ → ℝ) (x : V → ℝ)
    (i : V) : ℝ :=
  ∑ j ∈ neighborFinset A i, A i j * (h (x j) - h (x i))

/-- Definitional expansion of `protocolRHS`. -/
lemma protocolRHS_def [Fintype V] (A : Matrix V V ℝ) (h : ℝ → ℝ) (x : V → ℝ) :
    protocolRHS A h x = fun i ↦ ∑ j ∈ neighborFinset A i, A i j * (h (x j) - h (x i)) := by rfl

@[simp, grind =]
theorem protocolRHS_apply [Fintype V] (A : Matrix V V ℝ) (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    protocolRHS A h x i = ∑ j ∈ neighborFinset A i, A i j * (h (x j) - h (x i)) := by rfl

/-- For any nonnegative weight matrix `A`, the neighbor-sum protocol vector equals
`-(A.outLaplacian *ᵥ (h ∘ x))`. -/
theorem protocolRHS_eq_neg_outLaplacian_mulVec [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (h : ℝ → ℝ) (x : V → ℝ) :
    protocolRHS A h x = -(A.outLaplacian *ᵥ (h ∘ x)) := by
  ext i
  rw [protocolRHS_apply, Pi.neg_apply,
    outLaplacian_mulVec_apply_eq_sum_neighborFinset hA (h ∘ x) i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- Componentwise Laplacian form `-∑ j, A.outLaplacian i j * h (x j)` of `protocolRHS`
for any nonnegative weight matrix `A`. -/
theorem protocolRHS_apply_eq_neg_sum [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (h : ℝ → ℝ) (x : V → ℝ) (i : V) :
    protocolRHS A h x i = -∑ j, A.outLaplacian i j * h (x j) := by
  simpa [Matrix.mulVec, dotProduct] using
    congrFun (protocolRHS_eq_neg_outLaplacian_mulVec hA h x) i

end Protocol

/-! ### Section III.B: Directed spanning trees, rank, and spectral localization -/

section SpanningTree

variable {V : Type*}

/-- A weighted digraph `A` has a directed spanning tree (rooted in-branching) if there exists a
root vertex `r : V` reachable from every vertex along directed positive-weight arcs of `A`. -/
@[expose] def HasDirectedSpanningTree (A : Matrix V V ℝ) : Prop :=
  ∃ r : V, ∀ v : V, Relation.ReflTransGen A.supportDigraph.Adj v r

/-- Definitional expansion of `HasDirectedSpanningTree`. -/
lemma hasDirectedSpanningTree_def (A : Matrix V V ℝ) :
    HasDirectedSpanningTree A ↔
      ∃ r : V, ∀ v : V, Relation.ReflTransGen A.supportDigraph.Adj v r := Iff.rfl

@[grind =]
theorem hasDirectedSpanningTree_iff {A : Matrix V V ℝ} :
    HasDirectedSpanningTree A ↔
      ∃ r : V, ∀ v : V, Relation.ReflTransGen A.supportDigraph.Adj v r := Iff.rfl

/-- Every strongly connected weighted digraph on a nonempty vertex set has a directed spanning
tree. -/
theorem hasDirectedSpanningTree_of_isStronglyConnected [Nonempty V] {A : Matrix V V ℝ}
    (h : A.IsStronglyConnected) : HasDirectedSpanningTree A := by
  obtain ⟨r⟩ := ‹Nonempty V›
  exact ⟨r, fun v ↦ ((isStronglyConnected_iff).mp h) v r⟩

private lemma reflTransGen_ne_and_pos_of_supportDigraph {A : Matrix V V ℝ} {u v : V}
    (h : Relation.ReflTransGen A.supportDigraph.Adj u v) :
    Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < A x y) u v := by
  induction h with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    by_cases hne : y = z
    · rwa [← hne]
    · exact ih.tail ⟨hne, (supportDigraph_adj A y z).mp hyz⟩

private lemma outLaplacianMatrix_support_eq_outLaplacian [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    [Fintype {p : V × V // p.1 ≠ p.2 ∧ 0 < A p.1 p.2}] :
    ({ src := fun e ↦ e.1.1, tgt := fun e ↦ e.1.2 } :
        DirectedMultigraph V {p : V × V // p.1 ≠ p.2 ∧ 0 < A p.1 p.2}).outLaplacianMatrix
      (fun e ↦ A e.1.1 e.1.2) = A.outLaplacian := by
  let E := {p : V × V // p.1 ≠ p.2 ∧ 0 < A p.1 p.2}
  let G : DirectedMultigraph V E := ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩
  let w : E → ℝ := fun e ↦ A e.1.1 e.1.2
  change G.outLaplacianMatrix w = A.outLaplacian
  ext u v
  rw [G.outLaplacianMatrix_apply w u v, outLaplacian_apply_eq_ite A u v]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hloop : (G.outEdges u).filter (fun e ↦ G.tgt e = u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he htu
      have hsu : G.src e = u := (G.mem_outEdges u e).mp he
      exact e.2.1 (hsu.trans htu.symm)
    rw [hloop, Finset.sum_empty, sub_zero]
    classical
    have hsum1 : ∑ e ∈ G.outEdges u, w e =
        ∑ k ∈ (Finset.univ.erase u).filter (fun k ↦ 0 < A u k), A u k := by
      refine Finset.sum_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_ ?_
      · intro e he
        have hsu : e.1.1 = u := (G.mem_outEdges u e).mp he
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ e.2.1 (hsu.trans h.symm), Finset.mem_univ _⟩,
            hsu ▸ e.2.2⟩
      · intro e₁ he₁ e₂ he₂ heq
        have h1 : e₁.1.1 = u := (G.mem_outEdges u e₁).mp he₁
        have h2 : e₂.1.1 = u := (G.mem_outEdges u e₂).mp he₂
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
      · intro k hk
        obtain ⟨hku, hkpos⟩ := Finset.mem_filter.mp hk
        have hne : u ≠ k := (Finset.mem_erase.mp hku).1.symm
        let e : E := ⟨(u, k), hne, hkpos⟩
        exact ⟨e, (G.mem_outEdges u e).mpr rfl, rfl⟩
      · intro e he
        have hsu : e.1.1 = u := (G.mem_outEdges u e).mp he
        simp [w, hsu]
    rw [hsum1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk_er hk ↦ ?_
    rw [Finset.mem_filter, not_and, not_lt] at hk
    exact le_antisymm (hk hk_er) (hA u k)
  · simp only [huv, ↓reduceIte, zero_sub]
    by_cases hpos : 0 < A u v
    · let e₀ : E := ⟨(u, v), huv, hpos⟩
      have heq : (G.outEdges u).filter (fun e ↦ G.tgt e = v) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, G.mem_outEdges, Finset.mem_singleton]
        refine ⟨fun ⟨hs, ht⟩ ↦ Subtype.ext (Prod.ext hs ht), ?_⟩
        rintro rfl
        exact ⟨rfl, rfl⟩
      rw [heq, Finset.sum_singleton]
    · have hzero : A u v = 0 := le_antisymm (not_lt.mp hpos) (hA u v)
      have hempty : (G.outEdges u).filter (fun e ↦ G.tgt e = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he htu
        have hsu : G.src e = u := (G.mem_outEdges u e).mp he
        have he_pos : 0 < A u v := by
          change e.1.1 = u at hsu
          change e.1.2 = v at htu
          rw [← hsu, ← htu]
          exact e.2.2
        exact hpos he_pos
      rw [hempty, Finset.sum_empty, neg_zero, hzero, neg_zero]

private lemma exists_isInArborescence_of_hasDirectedSpanningTree [Finite V]
    {A : Matrix V V ℝ} (htree : HasDirectedSpanningTree A) :
    let G : DirectedMultigraph V {p : V × V // p.1 ≠ p.2 ∧ 0 < A p.1 p.2} :=
      ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩
    ∃ r : V, ∃ T : Finset {p : V × V // p.1 ≠ p.2 ∧ 0 < A p.1 p.2},
      G.IsInArborescence r T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let E := {p : V × V // p.1 ≠ p.2 ∧ 0 < A p.1 p.2}
  let G : DirectedMultigraph V E := ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩
  obtain ⟨r, hr⟩ := htree
  have hreach : ∀ v : V, G.ReachesIn Finset.univ v r := fun v ↦ by
    have hne := reflTransGen_ne_and_pos_of_supportDigraph (hr v)
    clear hr
    rw [G.reachesIn_def]
    induction hne with
    | refl => exact .refl
    | @tail y z _ hyz ih =>
      exact ih.tail ⟨⟨(y, z), hyz⟩, Finset.mem_univ _, rfl, rfl⟩
  have hex_len : ∀ v : V, ∃ n : ℕ, ∃ p : G.DirectedWalk Finset.univ v r, p.length = n :=
    fun v ↦ by
      obtain ⟨p⟩ := (G.reachesIn_iff_nonempty_directedWalk Finset.univ v r).mp (hreach v)
      exact ⟨p.length, p, rfl⟩
  let dist : V → ℕ := fun v ↦ Nat.find (hex_len v)
  have hstep_ex : ∀ v : V, v ≠ r → ∃ e : E, G.src e = v ∧ dist (G.tgt e) < dist v := by
    intro v hv
    obtain ⟨p, hp⟩ := Nat.find_spec (hex_len v)
    cases p with
    | nil => exact absurd rfl hv
    | @cons _ u _ e _ hs ht q =>
      refine ⟨e, hs, ?_⟩
      have hle : dist u ≤ q.length := Nat.find_le ⟨q, rfl⟩
      rw [DirectedMultigraph.DirectedWalk.length_cons] at hp
      change q.length + 1 = dist v at hp
      rw [ht]
      omega
  let φ : {v : V // v ≠ r} → E := fun v ↦ Classical.choose (hstep_ex v.1 v.2)
  have hφ_src : ∀ v : {v : V // v ≠ r}, G.src (φ v) = v.1 :=
    fun v ↦ (Classical.choose_spec (hstep_ex v.1 v.2)).1
  have hφ_lt : ∀ v : {v : V // v ≠ r}, dist (G.tgt (φ v)) < dist v.1 :=
    fun v ↦ (Classical.choose_spec (hstep_ex v.1 v.2)).2
  let step : V → V → Prop := fun x y ↦ ∃ hv : x ≠ r, G.tgt (φ ⟨x, hv⟩) = y
  have hstep_reach : ∀ n : ℕ, ∀ x : V, dist x ≤ n → Relation.ReflTransGen step x r := by
    intro n
    induction n with
    | zero =>
      intro x hx
      by_cases hxr : x = r
      · subst hxr; exact .refl
      · have hpos : 0 < dist x :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (hφ_lt ⟨x, hxr⟩)
        omega
    | succ n ih =>
      intro x hx
      by_cases hxr : x = r
      · subst hxr; exact .refl
      · have hlt : dist (G.tgt (φ ⟨x, hxr⟩)) < dist x := hφ_lt ⟨x, hxr⟩
        have hy : dist (G.tgt (φ ⟨x, hxr⟩)) ≤ n := by omega
        exact Relation.ReflTransGen.head ⟨hxr, rfl⟩ (ih _ hy)
  have hacyc : G.IsAcyclicChoice r φ :=
    ⟨hφ_src, fun v ↦ hstep_reach (dist v.1) v.1 le_rfl⟩
  exact ⟨r, ((G.inArborescenceEquivAcyclicChoice r).symm ⟨φ, hacyc⟩).1,
    ((G.inArborescenceEquivAcyclicChoice r).symm ⟨φ, hacyc⟩).2⟩

/-- **Directed spanning tree criterion for the linear characteristic coefficient**: if a finite
nonnegative weight matrix `A` on a nonempty vertex set has a directed spanning tree, then the linear
coefficient (`coeff 1`) of `A.outLaplacian.charpoly` is nonzero. -/
theorem HasDirectedSpanningTree.coeff_one_charpoly_outLaplacian_ne_zero
    [Fintype V] [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ}
    (htree : HasDirectedSpanningTree A) (hA : A.IsNonnegWeightMatrix) :
    A.outLaplacian.charpoly.coeff 1 ≠ 0 := by
  classical
  let E := {p : V × V // p.1 ≠ p.2 ∧ 0 < A p.1 p.2}
  let G : DirectedMultigraph V E := ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩
  let w : E → ℝ := fun e ↦ A e.1.1 e.1.2
  have hmat : G.outLaplacianMatrix w = A.outLaplacian :=
    outLaplacianMatrix_support_eq_outLaplacian hA
  obtain ⟨r, T₀, hT₀⟩ := exists_isInArborescence_of_hasDirectedSpanningTree htree
  have hw_pos : ∀ e : E, 0 < w e := fun e ↦ e.2.2
  have hsum_nonneg : ∀ r' : V, 0 ≤ G.arborescenceWeightSum w r' := fun r' ↦ by
    rw [G.arborescenceWeightSum_def]
    exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun e _ ↦ (hw_pos e).le
  have hsum_pos : 0 < G.arborescenceWeightSum w r := by
    rw [G.arborescenceWeightSum_def]
    exact Finset.sum_pos' (fun T _ ↦ Finset.prod_nonneg fun e _ ↦ (hw_pos e).le)
      ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩,
        Finset.prod_pos fun e _ ↦ hw_pos e⟩
  have htot_pos : 0 < ∑ r' : V, G.arborescenceWeightSum w r' :=
    Finset.sum_pos' (fun r' _ ↦ hsum_nonneg r') ⟨r, Finset.mem_univ _, hsum_pos⟩
  rw [← hmat, G.coeff_one_charpoly_outLaplacianMatrix w]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) htot_pos.ne'

private lemma rootMultiplicity_zero_eq_one_of_coeff_one_ne_zero {p : Polynomial ℝ}
    (hc0 : p.coeff 0 = 0) (hc1 : p.coeff 1 ≠ 0) : p.rootMultiplicity 0 = 1 := by
  have hp0 : p ≠ 0 := fun h ↦ hc1 (by simp [h])
  have hroot : p.IsRoot 0 := by rwa [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
  have hge1 : 1 ≤ p.rootMultiplicity 0 := (Polynomial.rootMultiplicity_pos hp0).mpr hroot
  have hlt2 : ¬ 2 ≤ p.rootMultiplicity 0 := fun h2 ↦ by
    have hdvd : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 ∣ p :=
      (Polynomial.le_rootMultiplicity_iff hp0).mp h2
    simp only [Polynomial.C_0, sub_zero] at hdvd
    obtain ⟨q, rfl⟩ := hdvd
    have hcoeff1 : (Polynomial.X ^ 2 * q).coeff 1 = 0 := by
      simp [Polynomial.coeff_X_pow_mul']
    exact hc1 hcoeff1
  omega

/-- If a finite nonnegative weight matrix `A` on a nonempty vertex set has a directed spanning tree,
then `0` is a simple root of `A.outLaplacian.charpoly`. -/
theorem HasDirectedSpanningTree.rootMultiplicity_zero_charpoly_outLaplacian
    [Fintype V] [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ}
    (htree : HasDirectedSpanningTree A) (hA : A.IsNonnegWeightMatrix) :
    A.outLaplacian.charpoly.rootMultiplicity 0 = 1 := by
  have h1_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hdet0 : A.outLaplacian.det = 0 := by
    by_contra hdet
    exact h1_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet (outLaplacian_mulVec_const A 1))
  have hc0 : A.outLaplacian.charpoly.coeff 0 = 0 := by
    have h := Matrix.det_eq_sign_charpoly_coeff A.outLaplacian
    rw [hdet0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  exact rootMultiplicity_zero_eq_one_of_coeff_one_ne_zero hc0
    (htree.coeff_one_charpoly_outLaplacian_ne_zero hA)

/-- If a finite nonnegative weight matrix `A` on a nonempty vertex set has a directed spanning tree,
then the right kernel of `A.outLaplacian.toLin'` has dimension `1`. -/
theorem HasDirectedSpanningTree.finrank_ker_toLin'_outLaplacian_eq_one
    [Fintype V] [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ}
    (htree : HasDirectedSpanningTree A) (hA : A.IsNonnegWeightMatrix) :
    Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') = 1 := by
  have hle : Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') ≤ 1 := by
    calc
      Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') =
          Module.finrank ℝ (Module.End.eigenspace A.outLaplacian.toLin' 0) := by
        rw [Module.End.eigenspace_zero]
      _ ≤ A.outLaplacian.toLin'.charpoly.rootMultiplicity 0 :=
        LinearMap.finrank_eigenspace_le A.outLaplacian.toLin' 0
      _ = 1 := by
        rw [Matrix.charpoly_toLin']
        exact htree.rootMultiplicity_zero_charpoly_outLaplacian hA
  have h1_mem : (fun _ : V ↦ (1 : ℝ)) ∈ LinearMap.ker A.outLaplacian.toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, outLaplacian_mulVec_const]
  have h1_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hge : 1 ≤ Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') := by
    have hspan_le : ℝ ∙ (fun _ : V ↦ (1 : ℝ)) ≤ LinearMap.ker A.outLaplacian.toLin' :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr h1_mem
    have h1 : Module.finrank ℝ (ℝ ∙ (fun _ : V ↦ (1 : ℝ))) = 1 := finrank_span_singleton h1_ne
    exact h1 ▸ Submodule.finrank_mono hspan_le
  exact le_antisymm hle hge

/-- Under existence of a directed spanning tree, every vector in the right kernel of
`A.outLaplacian` is constant. -/
theorem HasDirectedSpanningTree.eq_const_of_outLaplacian_mulVec_eq_zero
    [Fintype V] [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ}
    (htree : HasDirectedSpanningTree A) (hA : A.IsNonnegWeightMatrix)
    {x : V → ℝ} (hx : A.outLaplacian *ᵥ x = 0) : ∃ c : ℝ, x = fun _ ↦ c := by
  have h1_mem : (fun _ : V ↦ (1 : ℝ)) ∈ LinearMap.ker A.outLaplacian.toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, outLaplacian_mulVec_const]
  have h1_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hspan_eq : ℝ ∙ (fun _ : V ↦ (1 : ℝ)) = LinearMap.ker A.outLaplacian.toLin' :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h1_mem)
      (by rw [finrank_span_singleton h1_ne, htree.finrank_ker_toLin'_outLaplacian_eq_one hA])
  have hx_mem : x ∈ ℝ ∙ (fun _ : V ↦ (1 : ℝ)) := by
    rw [hspan_eq, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_mem
  exact ⟨c, by ext i; simpa using congrFun hc.symm i⟩

/-- If a finite nonnegative weight matrix `A` on a nonempty vertex set has a directed spanning tree,
then `A.outLaplacian` has rank `Fintype.card V - 1`. -/
theorem HasDirectedSpanningTree.rank_outLaplacian_eq_card_sub_one
    [Fintype V] [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ}
    (htree : HasDirectedSpanningTree A) (hA : A.IsNonnegWeightMatrix) :
    A.outLaplacian.rank = Fintype.card V - 1 := by
  have hnull := LinearMap.finrank_range_add_finrank_ker A.outLaplacian.toLin'
  rw [Module.finrank_fintype_fun_eq_card, htree.finrank_ker_toLin'_outLaplacian_eq_one hA] at hnull
  rw [Matrix.rank, ← Matrix.toLin'_apply']
  omega

private lemma gershgorin_disk_outLaplacian [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) {z : ℂ} {v : V → ℂ} (hv : v ≠ 0)
    (heig : (A.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    ∃ r : ℝ, 0 ≤ r ∧ ‖z - (r : ℂ)‖ ≤ r := by
  let Lℂ : Matrix V V ℂ := A.outLaplacian.map (algebraMap ℝ ℂ)
  have hhas : Module.End.HasEigenvalue Lℂ.toLin' z :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact heig), hv⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hhas
  let r : ℝ := ∑ j ∈ Finset.univ.erase k, A k j
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun j _ ↦ hA k j
  have hdiag : Lℂ k k = (r : ℂ) := by
    simp only [Lℂ, Matrix.map_apply, outLaplacian_diag_eq_sum_erase, Complex.coe_algebraMap,
      Complex.ofReal_sum, r]
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖Lℂ k j‖ = r := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [Lℂ, Matrix.map_apply, outLaplacian_apply_of_ne A hjk, Complex.coe_algebraMap,
      Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hA k j)]
  rw [Metric.mem_closedBall, dist_eq_norm, hdiag, hoff] at hk
  exact ⟨r, hr_nonneg, hk⟩

/-- **Gershgorin localization (weak half-plane bound)**: every complex eigenvalue of
`A.outLaplacian` for a nonnegative weight matrix `A` has nonnegative real part. -/
theorem re_nonneg_of_outLaplacian_map_mulVec_eq_smul [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) {z : ℂ} {v : V → ℂ} (hv : v ≠ 0)
    (heig : (A.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) : 0 ≤ z.re := by
  obtain ⟨r, _, hball⟩ := gershgorin_disk_outLaplacian hA hv heig
  have hre : r - z.re ≤ ‖z - (r : ℂ)‖ := by
    calc
      r - z.re = -((z - (r : ℂ)).re) := by simp
      _ ≤ |(z - (r : ℂ)).re| := neg_le_abs _
      _ ≤ ‖z - (r : ℂ)‖ := Complex.abs_re_le_norm _
  linarith

/-- **Gershgorin localization (strict half-plane bound on eigenvectors)**: every nonzero complex
eigenvalue of `A.outLaplacian` for a nonnegative weight matrix `A` has strictly positive real
part. -/
theorem re_pos_of_outLaplacian_map_mulVec_eq_smul [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) {z : ℂ} (hz : z ≠ 0) {v : V → ℂ} (hv : v ≠ 0)
    (heig : (A.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) : 0 < z.re := by
  obtain ⟨r, hr_nonneg, hball⟩ := gershgorin_disk_outLaplacian hA hv heig
  have hre_nonneg : 0 ≤ z.re := re_nonneg_of_outLaplacian_map_mulVec_eq_smul hA hv heig
  refine lt_of_le_of_ne hre_nonneg fun hre0 ↦ hz ?_
  have hsq : ‖z - (r : ℂ)‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - (r : ℂ))]
  have hnormSq : Complex.normSq (z - (r : ℂ)) ≤ r ^ 2 := by
    rwa [← Complex.sq_norm]
  rw [Complex.normSq_apply] at hnormSq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    ← hre0, zero_sub, neg_mul] at hnormSq
  have him0 : z.im = 0 := by nlinarith
  exact Complex.ext hre0.symm him0

/-- **Gershgorin localization (characteristic roots)**: every nonzero complex root of
`A.outLaplacian.charpoly` for a nonnegative weight matrix `A` has strictly positive real part. -/
theorem re_pos_of_aeval_charpoly_outLaplacian_eq_zero [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) {z : ℂ} (hz : z ≠ 0)
    (hroot : Polynomial.aeval z A.outLaplacian.charpoly = 0) : 0 < z.re := by
  let Lℂ : Matrix V V ℂ := A.outLaplacian.map (algebraMap ℝ ℂ)
  have hdet : (Matrix.scalar V z - Lℂ).det = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map,
      Matrix.eval_charpoly] at hroot
    exact hroot
  have hdet_lin : LinearMap.det (Matrix.scalar V z - Lℂ).toLin' = 0 := by
    rw [LinearMap.det_toLin', hdet]
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero hdet_lin).ne'
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.scalar_apply] at hv_ker
  have hmul : Lℂ *ᵥ v = z • v := by
    have hsub : z • v - Lℂ *ᵥ v = 0 := by
      simpa [Matrix.mulVec_diagonal, Pi.smul_def, smul_eq_mul] using hv_ker
    exact (sub_eq_zero.mp hsub).symm
  exact re_pos_of_outLaplacian_map_mulVec_eq_smul hA hz hv_ne hmul

/-- **Spectral localization (rank)**: for any strongly connected nonnegative weight matrix `A` on a
nonempty finite vertex set, `A.outLaplacian.rank = Fintype.card V - 1`. -/
theorem rank_outLaplacian_eq_card_sub_one [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    A.outLaplacian.rank = Fintype.card V - 1 :=
  (hasDirectedSpanningTree_of_isStronglyConnected hconn).rank_outLaplacian_eq_card_sub_one hA

/-- **Spectral localization (simple zero root)**: for any strongly connected nonnegative weight
matrix `A` on a nonempty finite vertex set, `0` has multiplicity `1` as a root of
`A.outLaplacian.charpoly`. -/
theorem rootMultiplicity_zero_charpoly_outLaplacian [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    A.outLaplacian.charpoly.rootMultiplicity 0 = 1 :=
  (hasDirectedSpanningTree_of_isStronglyConnected hconn).rootMultiplicity_zero_charpoly_outLaplacian
    hA

end SpanningTree

/-! ### Section III.B: Positive left zero eigenvector and stationary weights -/

section LeftZeroEigenvector

section ShiftedTranspose

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma shiftedTranspose_isIrreducible {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    let α : ℝ := 1 + ∑ i : V, A.outLaplacian i i
    let M : Matrix V V ℝ := α • (1 : Matrix V V ℝ) - A.outLaplacianᵀ
    M.IsIrreducible ∧ ∀ i : V, 0 < M i i := by
  intro α M
  have hdiag_nonneg : ∀ k : V, 0 ≤ A.outLaplacian k k := fun k ↦ by
    rw [outLaplacian_diag_eq_sum_erase]
    exact Finset.sum_nonneg fun j _ ↦ hA k j
  have hdiag_pos : ∀ i : V, 0 < M i i := fun i ↦ by
    have hsum : A.outLaplacian i i ≤ ∑ k : V, A.outLaplacian k k :=
      Finset.single_le_sum (fun k _ ↦ hdiag_nonneg k) (Finset.mem_univ i)
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one, Matrix.transpose_apply, α]
    linarith
  have hoff_eq : ∀ {i j : V}, i ≠ j → M i j = A j i := fun {i j} hij ↦ by
    dsimp only [M]
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_sub,
      Matrix.transpose_apply, outLaplacian_apply_of_ne A hij.symm, neg_neg]
  have hnonneg : ∀ i j : V, 0 ≤ M i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact (hdiag_pos i).le
    · rw [hoff_eq hij]; exact hA j i
  have hconn_M : @Quiver.IsSStronglyConnected V M.toQuiver := by
    let qM : Quiver V := M.toQuiver
    have hwalk : ∀ j i : V,
        Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < A x y) j i →
        Nonempty (@Quiver.Path V qM i j) := by
      intro j i hji
      induction hji with
      | refl => exact ⟨Quiver.Path.nil⟩
      | @tail y z _ hyz ih =>
        obtain ⟨p⟩ := ih
        have hMzy : 0 < M z y := by rw [hoff_eq hyz.1.symm]; exact hyz.2
        have e : qM.Hom z y := PLift.up hMzy
        exact ⟨(@Quiver.Hom.toPath V qM z y e).comp p⟩
    intro i j
    obtain ⟨p⟩ := hwalk j i (((isStronglyConnected_iff_forall_ne_reflTransGen A).mp hconn) j i)
    let loop : qM.Hom j j := PLift.up (hdiag_pos j)
    exact ⟨p.cons loop, by simp⟩
  exact ⟨⟨hnonneg, hconn_M⟩, hdiag_pos⟩

private lemma shiftedTranspose_vecMul_one {A : Matrix V V ℝ} :
    let α : ℝ := 1 + ∑ i : V, A.outLaplacian i i
    let M : Matrix V V ℝ := α • (1 : Matrix V V ℝ) - A.outLaplacianᵀ
    (fun _ : V ↦ (1 : ℝ)) ᵥ* M = α • (fun _ : V ↦ (1 : ℝ)) := by
  intro α M
  ext j
  simp only [M, vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mul_one]
  have hcol : ((fun _ : V ↦ (1 : ℝ)) ᵥ* A.outLaplacianᵀ) j = 0 := by
    rw [vecMul_transpose]
    exact congrFun (outLaplacian_mulVec_const A 1) j
  rw [hcol, sub_zero]

end ShiftedTranspose

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- **Positive normalized left zero eigenvector**: for any strongly connected nonnegative weight
matrix `A` on a nonempty finite vertex set, `A.outLaplacian` admits an entrywise strictly positive
left zero eigenvector `ξ` with `∑ i, ξ i = 1`. -/
theorem exists_pos_vecMul_outLaplacian_eq_zero {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    ∃ ξ : V → ℝ, (∀ i, 0 < ξ i) ∧ ∑ i, ξ i = 1 ∧ ξ ᵥ* A.outLaplacian = 0 := by
  let α : ℝ := 1 + ∑ i : V, A.outLaplacian i i
  let M : Matrix V V ℝ := α • (1 : Matrix V V ℝ) - A.outLaplacianᵀ
  have hMirr := (shiftedTranspose_isIrreducible hA hconn).1
  obtain ⟨r, _, ξ, hξ_pos, hMξ⟩ := hMirr.exists_mulVec_eq_smul
  have hsum_pos : 0 < ∑ i : V, ξ i :=
    Finset.sum_pos (fun i _ ↦ hξ_pos i) Finset.univ_nonempty
  have hr_eq : r = α := by
    have hdot := congrArg (dotProduct (fun _ : V ↦ (1 : ℝ))) hMξ
    rw [dotProduct_mulVec, shiftedTranspose_vecMul_one, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hdot
    have h1dot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ ξ = ∑ i : V, ξ i := by simp [dotProduct]
    rw [h1dot] at hdot
    exact (mul_right_cancel₀ hsum_pos.ne' hdot).symm
  have hvecMul0 : ξ ᵥ* A.outLaplacian = 0 := by
    rw [hr_eq] at hMξ
    have hsub : (α • (1 : Matrix V V ℝ) - A.outLaplacianᵀ) *ᵥ ξ = α • ξ := hMξ
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_self] at hsub
    rwa [← mulVec_transpose]
  let s : ℝ := ∑ i : V, ξ i
  refine ⟨s⁻¹ • ξ, fun i ↦ mul_pos (inv_pos.mpr hsum_pos) (hξ_pos i), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum_pos.ne'
  · rw [smul_vecMul, hvecMul0, smul_zero]

/-- Canonical normalized positive left zero eigenvector (`ξ ᵥ* A.outLaplacian = 0`, `∑ i, ξ i = 1`)
for a strongly connected nonnegative weight matrix `A`; defaults to the uniform distribution when
the hypotheses do not hold. -/
noncomputable def stationaryWeights (A : Matrix V V ℝ) : V → ℝ := by
  classical
  exact if h : A.IsNonnegWeightMatrix ∧ A.IsStronglyConnected then
    Classical.choose (exists_pos_vecMul_outLaplacian_eq_zero h.1 h.2)
  else
    fun _ ↦ (Fintype.card V : ℝ)⁻¹

private lemma stationaryWeights_spec {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    (∀ i, 0 < stationaryWeights A i) ∧ ∑ i, stationaryWeights A i = 1 ∧
      stationaryWeights A ᵥ* A.outLaplacian = 0 := by
  classical
  have h : A.IsNonnegWeightMatrix ∧ A.IsStronglyConnected := ⟨hA, hconn⟩
  have hdef : stationaryWeights A =
      Classical.choose (exists_pos_vecMul_outLaplacian_eq_zero h.1 h.2) := by
    rw [stationaryWeights]
    exact dite_eq_left_of_eq_true (eq_true h)
  rw [hdef]
  exact Classical.choose_spec (exists_pos_vecMul_outLaplacian_eq_zero h.1 h.2)

/-- Every entry of `stationaryWeights A` is strictly positive for a strongly connected nonnegative
weight matrix `A`. -/
theorem stationaryWeights_pos {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    ∀ i, 0 < stationaryWeights A i := by
  exact (stationaryWeights_spec hA hconn).1

/-- The entries of `stationaryWeights A` sum to `1` for a strongly connected nonnegative weight
matrix `A`. -/
theorem sum_stationaryWeights_eq_one {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    ∑ i, stationaryWeights A i = 1 := by
  exact (stationaryWeights_spec hA hconn).2.1

/-- `stationaryWeights A` lies in the left kernel of `A.outLaplacian` for a strongly connected
nonnegative weight matrix `A`. -/
theorem stationaryWeights_vecMul_outLaplacian {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) :
    stationaryWeights A ᵥ* A.outLaplacian = 0 := by
  exact (stationaryWeights_spec hA hconn).2.2

/-- **One-dimensional left zero eigenspace**: for a strongly connected nonnegative weight matrix
`A`, a row vector `v` satisfies `v ᵥ* A.outLaplacian = 0` if and only if `v` is a scalar multiple
of `stationaryWeights A`. -/
theorem vecMul_outLaplacian_eq_zero_iff_exists_smul {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {v : V → ℝ} :
    v ᵥ* A.outLaplacian = 0 ↔ ∃ c : ℝ, v = c • stationaryWeights A := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · let α : ℝ := 1 + ∑ i : V, A.outLaplacian i i
    let M : Matrix V V ℝ := α • (1 : Matrix V V ℝ) - A.outLaplacianᵀ
    have hMirr := (shiftedTranspose_isIrreducible hA hconn).1
    have hM_stat : M *ᵥ stationaryWeights A = α • stationaryWeights A := by
      have h0 : A.outLaplacianᵀ *ᵥ stationaryWeights A = 0 := by
        rw [mulVec_transpose]
        exact stationaryWeights_vecMul_outLaplacian hA hconn
      rw [sub_mulVec, smul_mulVec, one_mulVec, h0, sub_zero]
    have hM_v : M *ᵥ v = α • v := by
      have h0 : A.outLaplacianᵀ *ᵥ v = 0 := by rwa [mulVec_transpose]
      rw [sub_mulVec, smul_mulVec, one_mulVec, h0, sub_zero]
    exact hMirr.exists_eq_smul_of_mulVec_eq_smul (stationaryWeights_pos hA hconn) hM_stat hM_v
  · rintro ⟨c, rfl⟩
    rw [smul_vecMul, stationaryWeights_vecMul_outLaplacian hA hconn, smul_zero]

/-- **Uniqueness of normalized left zero eigenvector**: any row vector `v` in the left kernel of
`A.outLaplacian` with `∑ i, v i = 1` equals `stationaryWeights A`. -/
theorem stationaryWeights_eq_of_vecMul_eq_zero_of_sum_eq_one {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected) {v : V → ℝ}
    (hv : v ᵥ* A.outLaplacian = 0) (hsum : ∑ i, v i = 1) :
    v = stationaryWeights A := by
  obtain ⟨c, rfl⟩ := (vecMul_outLaplacian_eq_zero_iff_exists_smul hA hconn).mp hv
  have hc : c = 1 := by
    simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_stationaryWeights_eq_one hA hconn] using hsum
  simp [hc]

end LeftZeroEigenvector

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Intended-domain witness on `Fin 3`: the strongly connected 3-agent digraph with Laplacian
rows `(2, -1, -1)`, `(0, 1, -1)`, `(-1, 0, 1)` has rank `2`, simple root `0`, and stationary
weights `(1/4, 1/4, 1/2)`. -/
theorem witness_sectionFour_threeByThree :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]
    A.IsNonnegWeightMatrix ∧ A.IsStronglyConnected ∧
      A.outLaplacian.rank = 2 ∧
      A.outLaplacian.charpoly.rootMultiplicity 0 = 1 ∧
      stationaryWeights A = ![((1 : ℝ) / 4), 1 / 4, 1 / 2] := by
  intro A
  have hA : A.IsNonnegWeightMatrix := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hconn : A.IsStronglyConnected := fun i j ↦ by
    have h01 : A.supportDigraph.Adj 0 1 := by simp [A]
    have h12 : A.supportDigraph.Adj 1 2 := by simp [A]
    have h20 : A.supportDigraph.Adj 2 0 := by simp [A]
    fin_cases i <;> fin_cases j
    exacts [.refl, .single h01, .tail (.single h01) h12,
      .tail (.single h12) h20, .refl, .single h12,
      .single h20, .tail (.single h20) h01, .refl]
  have hstat : stationaryWeights A = ![((1 : ℝ) / 4), 1 / 4, 1 / 2] := by
    symm
    refine stationaryWeights_eq_of_vecMul_eq_zero_of_sum_eq_one hA hconn ?_ ?_
    · ext j
      fin_cases j <;>
        simp [A, vecMul, dotProduct, Fin.sum_univ_three, outWeight_def] <;>
        norm_num
    · simp [Fin.sum_univ_three]; norm_num
  exact ⟨hA, hconn, rank_outLaplacian_eq_card_sub_one hA hconn,
    rootMultiplicity_zero_charpoly_outLaplacian hA hconn, hstat⟩

/-- Sharpness witness on `Fin 2`: a directed spanning tree (`1 → 0`) that is not strongly
connected still satisfies `rank = 1` and `rootMultiplicity 0 = 1`. -/
theorem witness_spanningTree_not_stronglyConnected_twoByTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    A.IsNonnegWeightMatrix ∧ HasDirectedSpanningTree A ∧ ¬ A.IsStronglyConnected ∧
      A.outLaplacian.rank = 1 ∧ A.outLaplacian.charpoly.rootMultiplicity 0 = 1 := by
  intro A
  have hA : A.IsNonnegWeightMatrix := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have htree : HasDirectedSpanningTree A := by
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact .refl
    · exact .single (by simp [A])
  have hnc : ¬ A.IsStronglyConnected := fun hc ↦ by
    rcases Relation.ReflTransGen.cases_head (hc 0 1) with h | ⟨j, hadj, _⟩
    · exact absurd h (by decide)
    · have hpos : 0 < A 0 j := (supportDigraph_adj A 0 j).mp hadj
      fin_cases j <;> simp [A] at hpos
  exact ⟨hA, htree, hnc, htree.rank_outLaplacian_eq_card_sub_one hA,
    htree.rootMultiplicity_zero_charpoly_outLaplacian hA⟩

/-- Boundary witness for `n = 1` on `Fin 1`: the zero `1 × 1` matrix is strongly connected and has
stationary weight `fun _ ↦ 1`. -/
theorem witness_oneByOne_stationaryWeights :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    A.IsNonnegWeightMatrix ∧ A.IsStronglyConnected ∧
      A.outLaplacian.rank = 0 ∧
      A.outLaplacian.charpoly.rootMultiplicity 0 = 1 ∧
      stationaryWeights A = fun _ ↦ 1 := by
  intro A
  have hA : A.IsNonnegWeightMatrix := isNonnegWeightMatrix_zero
  have hconn : A.IsStronglyConnected := fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
  have hstat : stationaryWeights A = fun _ ↦ 1 := by
    symm
    refine stationaryWeights_eq_of_vecMul_eq_zero_of_sum_eq_one hA hconn ?_ ?_
    · ext j; simp [A]
    · simp
  exact ⟨hA, hconn, rank_outLaplacian_eq_card_sub_one hA hconn,
    rootMultiplicity_zero_charpoly_outLaplacian hA hconn, hstat⟩

end Witnesses

end Papers.arxiv_0804_3628
