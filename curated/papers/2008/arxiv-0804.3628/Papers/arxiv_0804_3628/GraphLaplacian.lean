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

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Weighted Digraphs, Out-Laplacians, Strong Connectivity, Consensus, and SOS Decomposition

Formalization of Section II (Consensus problem on graphs) of Liu and Chen (`arXiv:0804.3628v1`),
building on `PaperLib.Combinatorics.Digraph.WeightedLaplacian` and
`TauCeti.Combinatorics.Digraph.ArrowWalk`:

1. **Weighted directed graphs and out-Laplacians**: finite neighbor sets `neighborFinset`, diagonal
   off-sum characterization `outLaplacian_diag_eq_sum_erase`, piecewise Laplacian formula
   `outLaplacian_apply_eq_ite`, and neighbor-restricted action
   `outLaplacian_mulVec_apply_eq_sum_neighborFinset`.
2. **Strong connectivity via simple directed paths and cuts**: duplicate-free directed paths
   `IsSimpleDirectedPath`, equivalence `isStronglyConnected_iff_exists_simpleDirectedPath`, and
   Laplacian cut-irreducibility `isStronglyConnected_iff_no_cut_outLaplacian`.
3. **Consensus**: the agreement space `agreementSet`, asymptotic consensus `ReachesConsensus`,
   exponential consensus `ReachesConsensusExp`, and the implication
   `ReachesConsensusExp.reachesConsensus`.
4. **Sum-of-squares decomposition for symmetric zero-row-sum matrices**:
   `dotProduct_mulVec_eq_neg_sum_lt_of_isSymm_of_rowSum_zero`,
   `dotProduct_mulVec_eq_neg_sum_gt_of_isSymm_of_rowSum_zero`, and the symmetric out-Laplacian
   specialization `dotProduct_outLaplacian_mulVec_eq_sum_lt_of_isSymm`.

## Main declarations (`namespace Papers.«arxiv-0804.3628»`)

- `neighborFinset`, `neighborFinset_def`, `mem_neighborFinset`, `mem_neighborFinset_iff_adj`,
  `outLaplacian_diag_eq_sum_erase`, `outLaplacian_apply_eq_ite`,
  `outLaplacian_mulVec_apply_eq_sum_neighborFinset`
- `IsSimpleDirectedPath`, `isSimpleDirectedPath_def`, `isSimpleDirectedPath_iff`,
  `IsSimpleDirectedPath.length_le_card`, `isStronglyConnected_iff_exists_simpleDirectedPath`,
  `isStronglyConnected_iff_no_cut_outLaplacian`
- `agreementSet`, `agreementSet_def`, `mem_agreementSet_iff`,
  `mem_agreementSet_iff_exists_const`, `mem_agreementSet_iff_outLaplacian_mulVec_eq_zero`,
  `ReachesConsensus`, `ReachesConsensus.tendsto`, `ReachesConsensus.unique`,
  `ReachesConsensusExp`, `ReachesConsensusExp.reachesConsensus`
- `dotProduct_mulVec_eq_neg_sum_lt_of_isSymm_of_rowSum_zero`,
  `dotProduct_mulVec_eq_neg_sum_gt_of_isSymm_of_rowSum_zero`,
  `dotProduct_outLaplacian_mulVec_eq_sum_lt_of_isSymm`

## Source correspondence

- `arXiv:0804.3628v1`, Section II (`chent.tex`):
  - Definition 1 (`Weighted Directed Graph`, Eq. (1)): `neighborFinset`, `mem_neighborFinset`,
    `mem_neighborFinset_iff_adj`, `outLaplacian_diag_eq_sum_erase`, `outLaplacian_apply_eq_ite`.
  - Definition 2 (`Strongly Connected Graph`): `IsSimpleDirectedPath`,
    `IsSimpleDirectedPath.length_le_card`, `isStronglyConnected_iff_exists_simpleDirectedPath`,
    `isStronglyConnected_iff_no_cut_outLaplacian`.
  - Definition 3 (`Consensus`, Eq. (2)): `agreementSet`, `mem_agreementSet_iff_exists_const`,
    `ReachesConsensus`, `ReachesConsensusExp`, `ReachesConsensusExp.reachesConsensus`.
  - Lemma 1 (Eq. (3)): `dotProduct_mulVec_eq_neg_sum_lt_of_isSymm_of_rowSum_zero`,
    `dotProduct_mulVec_eq_neg_sum_gt_of_isSymm_of_rowSum_zero`,
    `dotProduct_outLaplacian_mulVec_eq_sum_lt_of_isSymm`.
-/

public section

namespace Papers.arxiv_0804_3628

open Matrix

/-! ### Neighbors and piecewise out-Laplacian formula -/

section WeightedDigraph
variable {V R : Type*}

/-- The finset of out-neighbors `{j | 0 < A i j}` of vertex `i` in the weighted digraph
determined by `A`. -/
noncomputable def neighborFinset [Fintype V] (A : Matrix V V ℝ) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun j ↦ 0 < A i j

lemma neighborFinset_def [Fintype V] (A : Matrix V V ℝ) (i : V) :
    neighborFinset A i =
      @Finset.filter V (fun j ↦ 0 < A i j) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_neighborFinset [Fintype V] (A : Matrix V V ℝ) (i j : V) :
    j ∈ neighborFinset A i ↔ 0 < A i j := by
  classical simp [neighborFinset_def]

/-- Membership in `neighborFinset A i` coincides with adjacency in `A.supportDigraph`. -/
theorem mem_neighborFinset_iff_adj [Fintype V] (A : Matrix V V ℝ) (i j : V) :
    j ∈ neighborFinset A i ↔ A.supportDigraph.Adj i j := by
  simp [supportDigraph_adj]

/-- As a set, `neighborFinset A i` equals the out-neighbor set of `i` in `A.supportDigraph`. -/
@[simp, norm_cast] theorem coe_neighborFinset [Fintype V] (A : Matrix V V ℝ) (i : V) :
    (neighborFinset A i : Set V) = A.supportDigraph.outNeighborSet i := by
  ext j; simp

/-- When `A` has zero diagonal entry at `i`, vertex `i` does not belong to `neighborFinset A i`. -/
theorem notMem_neighborFinset_self [Fintype V] {A : Matrix V V ℝ} {i : V} (h : A i i = 0) :
    i ∉ neighborFinset A i := by
  simp [h]

/-- On the diagonal, `A.outLaplacian i i` equals the off-diagonal row sum
`∑ k ∈ Finset.univ.erase i, A i k`. -/
theorem outLaplacian_diag_eq_sum_erase [Fintype V] [DecidableEq V] [AddCommGroup R]
    (A : Matrix V V R) (i : V) :
    A.outLaplacian i i = ∑ k ∈ Finset.univ.erase i, A i k := by
  rw [outLaplacian_diag, outWeight_def]
  exact (eq_sub_of_add_eq'
    (Finset.add_sum_erase Finset.univ (fun k ↦ A i k) (Finset.mem_univ i))).symm

/-- Entrywise piecewise formula for `A.outLaplacian` on and off the diagonal. -/
theorem outLaplacian_apply_eq_ite [Fintype V] [DecidableEq V] [AddCommGroup R]
    (A : Matrix V V R) (i j : V) :
    A.outLaplacian i j = if i = j then ∑ k ∈ Finset.univ.erase i, A i k else -A i j := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact outLaplacian_diag_eq_sum_erase A i
  · simp [hij]

/-- For a nonnegative weight matrix `A`, `(A.outLaplacian *ᵥ x) i` reduces to a sum over
`neighborFinset A i`. -/
theorem outLaplacian_mulVec_apply_eq_sum_neighborFinset [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (x : V → ℝ) (i : V) :
    (A.outLaplacian *ᵥ x) i = ∑ j ∈ neighborFinset A i, A i j * (x i - x j) := by
  rw [outLaplacian_mulVec_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_neighborFinset, not_lt] at hj
  have h0 : A i j = 0 := le_antisymm hj (hA i j)
  simp [h0]

end WeightedDigraph

/-! ### Simple directed paths and cut characterization of strong connectivity -/

section StronglyConnected
variable {V : Type*}

/-- A simple directed path from `u` to `v` in `A.supportDigraph`: a duplicate-free list of
vertices starting at `u`, ending at `v`, whose consecutive pairs are positive-weight arcs of `A`. -/
@[expose] def IsSimpleDirectedPath (A : Matrix V V ℝ) (u v : V) (l : List V) : Prop :=
  l.Nodup ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain A.supportDigraph.Adj

lemma isSimpleDirectedPath_def (A : Matrix V V ℝ) (u v : V) (l : List V) :
    IsSimpleDirectedPath A u v l ↔
      l.Nodup ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain A.supportDigraph.Adj :=
  Iff.rfl

@[grind =] theorem isSimpleDirectedPath_iff {A : Matrix V V ℝ} {u v : V} {l : List V} :
    IsSimpleDirectedPath A u v l ↔
      l.Nodup ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain A.supportDigraph.Adj :=
  Iff.rfl

/-- A simple directed path visits no vertex twice. -/
theorem IsSimpleDirectedPath.nodup {A : Matrix V V ℝ} {u v : V} {l : List V}
    (h : IsSimpleDirectedPath A u v l) : l.Nodup := h.1

/-- A simple directed path from `u` to `v` starts at `u`. -/
theorem IsSimpleDirectedPath.head? {A : Matrix V V ℝ} {u v : V} {l : List V}
    (h : IsSimpleDirectedPath A u v l) : l.head? = some u := h.2.1

/-- A simple directed path from `u` to `v` ends at `v`. -/
theorem IsSimpleDirectedPath.getLast? {A : Matrix V V ℝ} {u v : V} {l : List V}
    (h : IsSimpleDirectedPath A u v l) : l.getLast? = some v := h.2.2.1

/-- Consecutive vertices of a simple directed path are joined by positive-weight arcs. -/
theorem IsSimpleDirectedPath.isChain {A : Matrix V V ℝ} {u v : V} {l : List V}
    (h : IsSimpleDirectedPath A u v l) : l.IsChain A.supportDigraph.Adj := h.2.2.2

/-- A simple directed path has at least one vertex. -/
theorem IsSimpleDirectedPath.length_pos {A : Matrix V V ℝ} {u v : V} {l : List V}
    (h : IsSimpleDirectedPath A u v l) : 0 < l.length := by
  cases l with
  | nil => simp [isSimpleDirectedPath_iff] at h
  | cons _ _ => simp

/-- On a finite vertex set, any simple directed path visits at most `Fintype.card V` vertices. -/
theorem IsSimpleDirectedPath.length_le_card [Fintype V] {A : Matrix V V ℝ} {u v : V} {l : List V}
    (h : IsSimpleDirectedPath A u v l) : l.length ≤ Fintype.card V :=
  h.1.length_le_card

/-- On a finite vertex set, the edge length `l.length - 1` of any simple directed path is strictly
less than `Fintype.card V`. -/
theorem IsSimpleDirectedPath.length_sub_one_lt_card [Fintype V] {A : Matrix V V ℝ} {u v : V}
    {l : List V} (h : IsSimpleDirectedPath A u v l) : l.length - 1 < Fintype.card V :=
  Nat.lt_of_lt_of_le (Nat.sub_lt h.length_pos Nat.zero_lt_one) h.length_le_card

/-- A weighted digraph `A` is strongly connected if and only if every pair of vertices is joined
by a simple directed path of distinct vertices in `A.supportDigraph`. -/
theorem isStronglyConnected_iff_exists_simpleDirectedPath (A : Matrix V V ℝ) :
    A.IsStronglyConnected ↔ ∀ u v : V, ∃ l : List V, IsSimpleDirectedPath A u v l := by
  rw [isStronglyConnected_iff]
  refine forall₂_congr fun u v ↦ ⟨fun huv ↦ ?_, fun ⟨l, hl⟩ ↦ ?_⟩
  · obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr huv
    obtain ⟨q, hq, _⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
    have hq' := (A.supportDigraph.arrowWalkEquiv u v q).2
    rw [Digraph.arrowWalkEquiv_apply_coe] at hq'
    exact ⟨q.vertices, (TauCeti.ArrowWalk.isPath_def q).mp hq, hq'.2.1, hq'.2.2, hq'.1⟩
  · exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
      ⟨(A.supportDigraph.arrowWalkEquiv u v).symm ⟨l, hl.2.2.2, hl.2.1, hl.2.2.1⟩⟩

/-- For a nonnegative weight matrix `A`, strong connectivity is equivalent to the absence of a
nonempty proper subset `s` across which all off-diagonal entries of `A.outLaplacian` vanish. -/
theorem isStronglyConnected_iff_no_cut_outLaplacian [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) :
    A.IsStronglyConnected ↔
      ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ →
        ∃ i ∈ s, ∃ j ∉ s, A.outLaplacian i j ≠ 0 := by
  classical
  rw [isStronglyConnected_iff_no_cut fun i j _ ↦ hA i j]
  constructor
  · intro h s hs hsu
    have hcut := h (s : Set V) hs (by simpa [Finset.coe_eq_univ] using hsu)
    push Not at hcut
    obtain ⟨i, hi, j, hj, hij⟩ := hcut
    have hne : i ≠ j := fun h' ↦ hj (h' ▸ hi)
    exact ⟨i, hi, j, hj, by rw [outLaplacian_apply_of_ne A hne]; simpa using hij⟩
  · intro h S hS hSu hcut
    obtain ⟨i, hi, j, hj, hij⟩ :=
      h S.toFinset (Set.toFinset_nonempty.mpr hS) (by
        intro hu; apply hSu; ext x; simpa using Finset.ext_iff.mp hu x)
    have hne : i ≠ j := fun h' ↦ hj (h' ▸ hi)
    rw [Set.mem_toFinset] at hi hj
    rw [outLaplacian_apply_of_ne A hne, neg_ne_zero] at hij
    exact hij (hcut i hi j hj)

end StronglyConnected

/-! ### Sum-of-squares decomposition for symmetric zero-row-sum matrices -/

section SumOfSquares
variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma sum_symm_diag_zero_eq_two_mul_sum_lt (f : V → V → ℝ) (hdiag : ∀ i, f i i = 0)
    (hsymm : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  have hpt : ∀ i j, f i j = (if j < i then f i j else 0) + (if i < j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, lt_asymm hij]
    · simp [hdiag]
    · simp [hji, lt_asymm hji]
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm j i]
  calc
    ∑ i, ∑ j, f i j
        = ∑ i, ∑ j, ((if j < i then f i j else 0) + (if i < j then f i j else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    _ = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
      simp_rw [Finset.sum_add_distrib]; rw [hswap, two_mul]
    _ = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
      simp_rw [Finset.sum_filter]

/-- Sum-of-squares quadratic identity for a symmetric matrix `L` with zero row sums, summed over
ordered pairs `i < j`. -/
theorem dotProduct_mulVec_eq_neg_sum_lt_of_isSymm_of_rowSum_zero {L : Matrix V V ℝ}
    (hL : L.IsSymm) (hrow : ∀ i, ∑ j, L i j = 0) (x : V → ℝ) :
    x ⬝ᵥ L *ᵥ x = -∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), L i j * (x j - x i) ^ 2 := by
  have hcol : ∀ j, ∑ i, L i j = 0 := fun j ↦ by
    simpa only [hL.apply] using hrow j
  have hfull : ∑ i, ∑ j, L i j * (x j - x i) ^ 2 = -2 * (x ⬝ᵥ L *ᵥ x) := by
    have hexp : ∀ i j, L i j * (x j - x i) ^ 2 =
        L i j * x j ^ 2 + L i j * x i ^ 2 - 2 * (x i * (L i j * x j)) := fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i, ∑ j, L i j * x j ^ 2 = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hcol j, zero_mul]
    have h2 : ∑ i, ∑ j, L i j * x i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, hrow i, zero_mul]
    have h3 : ∑ i, ∑ j, 2 * (x i * (L i j * x j)) = 2 * (x ⬝ᵥ L *ᵥ x) := by
      simp_rw [← Finset.mul_sum, dotProduct, mulVec, dotProduct]
    linarith
  have hsplit : ∑ i, ∑ j, L i j * (x j - x i) ^ 2 =
      2 * ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), L i j * (x j - x i) ^ 2 :=
    sum_symm_diag_zero_eq_two_mul_sum_lt (fun i j ↦ L i j * (x j - x i) ^ 2)
      (fun i ↦ by simp) (fun i j ↦ by rw [hL.apply i j]; ring)
  linarith

/-- Sum-of-squares quadratic identity for a symmetric matrix `L` with zero row sums, summed over
ordered pairs `j < i`. -/
theorem dotProduct_mulVec_eq_neg_sum_gt_of_isSymm_of_rowSum_zero {L : Matrix V V ℝ}
    (hL : L.IsSymm) (hrow : ∀ i, ∑ j, L i j = 0) (x : V → ℝ) :
    x ⬝ᵥ L *ᵥ x = -∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), L i j * (x i - x j) ^ 2 := by
  rw [dotProduct_mulVec_eq_neg_sum_lt_of_isSymm_of_rowSum_zero hL hrow]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j < i
  · simp [hji, hL.apply j i]
  · simp [hji]

/-- Sum-of-squares quadratic identity for the out-Laplacian of a symmetric matrix `A`. -/
theorem dotProduct_outLaplacian_mulVec_eq_sum_lt_of_isSymm [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ A.outLaplacian *ᵥ x =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), A i j * (x j - x i) ^ 2 := by
  have hsym : A.outLaplacian.IsSymm := (isSymm_outLaplacian_iff A).mpr hA
  have hrow : ∀ i, ∑ j, A.outLaplacian i j = 0 := fun i ↦ by
    have h1 := congrFun (outLaplacian_mulVec_const A 1) i
    simpa [mulVec, dotProduct] using h1
  rw [dotProduct_mulVec_eq_neg_sum_lt_of_isSymm_of_rowSum_zero hsym hrow, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
  rw [outLaplacian_apply_of_ne A hne]
  ring

end SumOfSquares

/-! ### Agreement subspace and asymptotic/exponential consensus -/

/-- The agreement subspace `{x : V → ℝ | ∀ i j, x i = x j}` on which all agents agree. -/
@[expose] def agreementSet (V : Type*) : Set (V → ℝ) := {x | ∀ i j, x i = x j}

lemma agreementSet_def (V : Type*) : agreementSet V = {x | ∀ i j, x i = x j} := rfl

@[simp, grind =] theorem mem_agreementSet_iff {V : Type*} {x : V → ℝ} :
    x ∈ agreementSet V ↔ ∀ i j, x i = x j := Iff.rfl

/-- A vector lies in `agreementSet V` if and only if it is constant on `V`. -/
theorem mem_agreementSet_iff_exists_const {V : Type*} {x : V → ℝ} :
    x ∈ agreementSet V ↔ ∃ β : ℝ, x = fun _ ↦ β := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty V with hE | ⟨⟨i₀⟩⟩
    · exact ⟨0, funext fun i ↦ hE.elim i⟩
    · exact ⟨x i₀, funext fun i ↦ hx i i₀⟩
  · rintro ⟨β, rfl⟩ _ _; rfl

/-- An agent state vector lies in `agreementSet V` if and only if it belongs to the right kernel
of `A.outLaplacian` (for a strongly connected nonnegative weight matrix `A`). -/
theorem mem_agreementSet_iff_outLaplacian_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (hconn : A.IsStronglyConnected)
    {x : V → ℝ} :
    x ∈ agreementSet V ↔ A.outLaplacian.mulVec x = 0 :=
  (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hA hconn).symm

/-- A trajectory `x : ℝ → V → ℝ` reaches consensus at `β` if every component `x · i` tends to `β`
as `t → ∞`. -/
@[expose] def ReachesConsensus {V : Type*} (x : ℝ → V → ℝ) (β : ℝ) : Prop :=
  ∀ i, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds β)

lemma reachesConsensus_def {V : Type*} (x : ℝ → V → ℝ) (β : ℝ) :
    ReachesConsensus x β ↔ ∀ i, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds β) := Iff.rfl

@[grind =] theorem reachesConsensus_iff {V : Type*} {x : ℝ → V → ℝ} {β : ℝ} :
    ReachesConsensus x β ↔ ∀ i, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds β) := Iff.rfl

/-- Componentwise convergence extracted from `ReachesConsensus`. -/
theorem ReachesConsensus.tendsto {V : Type*} {x : ℝ → V → ℝ} {β : ℝ}
    (h : ReachesConsensus x β) (i : V) :
    Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds β) :=
  h i

/-- On a nonempty agent set, the consensus limit value is unique. -/
theorem ReachesConsensus.unique {V : Type*} [Nonempty V] {x : ℝ → V → ℝ} {β₁ β₂ : ℝ}
    (h₁ : ReachesConsensus x β₁) (h₂ : ReachesConsensus x β₂) : β₁ = β₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact tendsto_nhds_unique (h₁.tendsto i₀) (h₂.tendsto i₀)

/-- A trajectory `x : ℝ → V → ℝ` reaches consensus exponentially at `β` if there exist `C ≥ 0`
and `r > 0` such that `|x t i - β| ≤ C * Real.exp (-r * t)` for all `t ≥ 0` and all `i`. -/
@[expose] def ReachesConsensusExp {V : Type*} (x : ℝ → V → ℝ) (β : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ r > 0, ∀ t ≥ 0, ∀ i, |x t i - β| ≤ C * Real.exp (-r * t)

lemma reachesConsensusExp_def {V : Type*} (x : ℝ → V → ℝ) (β : ℝ) :
    ReachesConsensusExp x β ↔
      ∃ C ≥ 0, ∃ r > 0, ∀ t ≥ 0, ∀ i, |x t i - β| ≤ C * Real.exp (-r * t) := Iff.rfl

@[grind =] theorem reachesConsensusExp_iff {V : Type*} {x : ℝ → V → ℝ} {β : ℝ} :
    ReachesConsensusExp x β ↔
      ∃ C ≥ 0, ∃ r > 0, ∀ t ≥ 0, ∀ i, |x t i - β| ≤ C * Real.exp (-r * t) := Iff.rfl

/-- Exponential consensus implies asymptotic consensus. -/
theorem ReachesConsensusExp.reachesConsensus {V : Type*} {x : ℝ → V → ℝ} {β : ℝ}
    (h : ReachesConsensusExp x β) : ReachesConsensus x β := by
  obtain ⟨C, _, r, hr, hbound⟩ := h
  intro i
  have hneg : Filter.Tendsto (fun t : ℝ ↦ -r * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-r * t)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  have habs : Filter.Tendsto (fun t : ℝ ↦ |x t i - β|) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Filter.Eventually.of_forall fun t ↦ abs_nonneg _)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hbound t ht i⟩)
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_abs_tendsto_zero _ |>.mpr habs)

end Papers.arxiv_0804_3628
