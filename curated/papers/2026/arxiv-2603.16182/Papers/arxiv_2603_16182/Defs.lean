module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangzhou Chen, Lanhao Zhao, "Decentralized
   design of consensus protocols with minimal communication links based on directed spanning
   tree", arXiv:2603.16182, https://arxiv.org/abs/2603.16182. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Multi-Agent Consensus, Directed Spanning Trees, and Fundamental Edge Reduction

This module formalizes Section 2 (Equations (1)–(16) and Lemma 1) of Chen and Zhao
(`arXiv:2603.16182`), modeling continuous-time linear multi-agent systems over weighted directed
communication topologies, directed spanning trees (DSTs), the linear representation of arbitrary
edge states in terms of fundamental DST edge states, and the transformation of asymptotic state
consensus into decentralized output-feedback stabilization of `(C^*, A^*, B^*)`.

## Main declarations

- `Papers.arxiv_2603_16182.edgeState`, `Papers.arxiv_2603_16182.neighborInfo`,
  `Papers.arxiv_2603_16182.distributedControl`, `Papers.arxiv_2603_16182.IsMasTrajectory`,
  `Papers.arxiv_2603_16182.IsClosedLoopTrajectory`,
  `Papers.arxiv_2603_16182.IsAsymptoticConsensus`: linear MAS dynamics (1), neighbor
  measurements (2)–(3), distributed static feedback protocol (4), and asymptotic consensus (5).
- `Papers.arxiv_2603_16182.IsDirectedSpanningTree`, `Papers.arxiv_2603_16182.NonRoot`,
  `Papers.arxiv_2603_16182.IsDirectedSpanningTree.parent`,
  `Papers.arxiv_2603_16182.fundamentalEdgeState`, `Papers.arxiv_2603_16182.pathAncestors`,
  `Papers.arxiv_2603_16182.edgeRepCoeff`: DST structure, unique parent map, fundamental edge
  states `y_i = x_{k_i} - x_i`, and `{-1, 0, 1}` representation coefficients `γ_{ji}`.
- `Papers.arxiv_2603_16182.edgeState_eq_sum_fundamentalEdgeState` (Lemma 1): exact linear
  representation of any edge state `x_j - x_i` in terms of the fundamental DST edge states.
- `Papers.arxiv_2603_16182.infoFlowMatrix`, `Papers.arxiv_2603_16182.dstIncidenceMatrix`,
  `Papers.arxiv_2603_16182.centralizedA`, `Papers.arxiv_2603_16182.centralizedB`,
  `Papers.arxiv_2603_16182.centralizedC`, `Papers.arxiv_2603_16182.blockDiagonalGain`,
  `Papers.arxiv_2603_16182.closedLoopEdgeMatrix`: centralized system `(C^*, A^*, B^*)` and
  closed-loop fundamental edge matrix `A^* + B^* K_D C^*` (Equations (8)–(16)).
- `Papers.arxiv_2603_16182.isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix`:
  equivalence between asymptotic state consensus of the MAS and Hurwitz stability of the
  closed-loop fundamental edge system.

## Source correspondence

- `ccdc.tex`, Section 2 (`ccdc.tex:57-176`):
  - Equations (1)–(6) (`ccdc.tex:60-89`): `IsMasTrajectory`, `edgeState`, `neighborInfo`,
    `distributedControl`, `IsClosedLoopTrajectory`, `IsAsymptoticConsensus`.
  - Lemma 1 (`ccdc.tex:91-104`): `edgeRepCoeff_mem_neg_one_zero_one`,
    `edgeState_eq_sum_fundamentalEdgeState`.
  - Equations (8)–(16) (`ccdc.tex:106-175`): `infoFlowMatrix`, `dstIncidenceMatrix`,
    `centralizedA`, `centralizedB`, `centralizedC`, `blockDiagonalGain`, `closedLoopEdgeMatrix`,
    `closedLoopEdgeMatrix_eq_sum`, `hasDerivAt_fundamentalEdgeState_of_isClosedLoopTrajectory`,
    `isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix`.
-/

public section

namespace Papers.arxiv_2603_16182

open Filter Matrix
open scoped Topology Kronecker

section MasDefinitions

variable {V n m : Type*}

/-- Edge state `x_{ji} = x_j - x_i` associated with directed communication from agent `j` to `i`.
-/
@[expose] def edgeState (x : V → (n → ℝ)) (j i : V) : n → ℝ :=
  x j - x i

@[simp]
theorem edgeState_apply (x : V → (n → ℝ)) (j i : V) :
    edgeState x j i = x j - x i :=
  rfl

theorem edgeState_self (x : V → (n → ℝ)) (i : V) :
    edgeState x i i = 0 :=
  sub_self (x i)

theorem edgeState_neg (x : V → (n → ℝ)) (j i : V) :
    edgeState x i j = -edgeState x j i :=
  (neg_sub (x j) (x i)).symm

/-- Weighted neighbor relative information `z_i = ∑_j w_{ij} (x_j - x_i)` received by agent `i`,
where `0 < w_{ij}` encodes directed communication from `j` to `i`. -/
@[expose] def neighborInfo [Fintype V] (W : Matrix V V ℝ) (x : V → (n → ℝ)) (i : V) : n → ℝ :=
  ∑ j : V, W i j • (x j - x i)

@[simp]
theorem neighborInfo_apply [Fintype V] (W : Matrix V V ℝ) (x : V → (n → ℝ)) (i : V) :
    neighborInfo W x i = ∑ j : V, W i j • (x j - x i) :=
  rfl

/-- Distributed static output-feedback control law `u_i = K_i z_i` (Equation (4)). -/
@[expose] def distributedControl [Fintype V] [Fintype n] (W : Matrix V V ℝ) (K : V → Matrix m n ℝ)
    (x : V → (n → ℝ)) (i : V) : m → ℝ :=
  K i *ᵥ neighborInfo W x i

@[simp]
theorem distributedControl_apply [Fintype V] [Fintype n] (W : Matrix V V ℝ) (K : V → Matrix m n ℝ)
    (x : V → (n → ℝ)) (i : V) :
    distributedControl W K x i = K i *ᵥ neighborInfo W x i :=
  rfl

/-- Open-loop continuous-time linear MAS dynamics `ẋ_i = A x_i + B u_i` (Equation (1)). -/
def IsMasTrajectory [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℝ → V → (m → ℝ)) (x : ℝ → V → (n → ℝ)) : Prop :=
  ∀ (t : ℝ) (i : V), HasDerivAt (fun s ↦ x s i) (A *ᵥ x t i + B *ᵥ u t i) t

theorem isMasTrajectory_iff [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {u : ℝ → V → (m → ℝ)} {x : ℝ → V → (n → ℝ)} :
    IsMasTrajectory A B u x ↔
      ∀ (t : ℝ) (i : V), HasDerivAt (fun s ↦ x s i) (A *ᵥ x t i + B *ᵥ u t i) t :=
  Iff.rfl

/-- Closed-loop MAS trajectory under the distributed protocol `u_i(t) = K_i z_i(t)`. -/
def IsClosedLoopTrajectory [Fintype V] [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) (x : ℝ → V → (n → ℝ)) : Prop :=
  IsMasTrajectory A B (fun t i ↦ distributedControl W K (x t) i) x

theorem isClosedLoopTrajectory_iff [Fintype V] [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    {K : V → Matrix m n ℝ} {x : ℝ → V → (n → ℝ)} :
    IsClosedLoopTrajectory A B W K x ↔
      ∀ (t : ℝ) (i : V),
        HasDerivAt (fun s ↦ x s i) (A *ᵥ x t i + B *ᵥ distributedControl W K (x t) i) t :=
  Iff.rfl

/-- Asymptotic state consensus (Equation (5)): every closed-loop trajectory satisfies
`lim_{t → ∞} (x_i(t) - x_j(t)) = 0` for all agents `i, j ∈ V`. -/
def IsAsymptoticConsensus [Fintype V] [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) : Prop :=
  ∀ (x : ℝ → V → (n → ℝ)), IsClosedLoopTrajectory A B W K x →
    ∀ i j : V, Tendsto (fun t ↦ x t i - x t j) atTop (𝓝 0)

theorem isAsymptoticConsensus_iff [Fintype V] [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    {K : V → Matrix m n ℝ} :
    IsAsymptoticConsensus A B W K ↔
      ∀ (x : ℝ → V → (n → ℝ)), IsClosedLoopTrajectory A B W K x →
        ∀ i j : V, Tendsto (fun t ↦ x t i - x t j) atTop (𝓝 0) :=
  Iff.rfl

end MasDefinitions

section DirectedSpanningTree

variable {V : Type*}

/-- Subtype of non-root vertices `V \ {r}` indexing the `N - 1` fundamental DST edges. -/
abbrev NonRoot (r : V) : Type _ :=
  { v : V // v ≠ r }

/-- A directed spanning tree (DST) `T` rooted at `r` within the communication graph `W`:
every directed arc `u → v` in `T` carries strictly positive communication weight `0 < W v u`, and
reversing `T` yields a strict rooted in-tree at `r` (every vertex has a unique directed path from
`r`). -/
def IsDirectedSpanningTree (W : Matrix V V ℝ) (T : Digraph V) (r : V) : Prop :=
  (∀ u v : V, T.Adj u v → 0 < W v u) ∧ T.reverse.IsStrictRootedInTree r

theorem isDirectedSpanningTree_iff {W : Matrix V V ℝ} {T : Digraph V} {r : V} :
    IsDirectedSpanningTree W T r ↔
      (∀ u v : V, T.Adj u v → 0 < W v u) ∧ T.reverse.IsStrictRootedInTree r :=
  Iff.rfl

theorem IsDirectedSpanningTree.weight_pos_of_adj {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) {u v : V} (huv : T.Adj u v) :
    0 < W v u :=
  hT.1 u v huv

theorem IsDirectedSpanningTree.isStrictRootedInTree_reverse {W : Matrix V V ℝ} {T : Digraph V}
    {r : V} (hT : IsDirectedSpanningTree W T r) :
    T.reverse.IsStrictRootedInTree r :=
  hT.2

private theorem exists_parent_of_arrowWalk {T : Digraph V}
    {v r : V} (p : TauCeti.ArrowWalk T.reverse.AdjHom v r) (hv : v ≠ r) :
    ∃ u : V, T.Adj u v := by
  induction p with
  | nil => exact (hv rfl).elim
  | @cons b c p e ih =>
    by_cases hvb : v = b
    · subst hvb
      exact ⟨c, e.down⟩
    · exact ih hvb

private theorem exists_parent_of_ne_root {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) {v : V} (hv : v ≠ r) :
    ∃ u : V, T.Adj u v := by
  obtain ⟨p, -, -⟩ := hT.2.2.2 v
  exact exists_parent_of_arrowWalk p hv

/-- The unique parent vertex `k_i` of a non-root node `i ≠ r` on the DST `T`, so `(k_i, i)` is
the `i`-th fundamental edge. -/
noncomputable def IsDirectedSpanningTree.parent {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (v : NonRoot r) : V :=
  Classical.choose (exists_parent_of_ne_root hT v.2)

theorem IsDirectedSpanningTree.parent_adj {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (v : NonRoot r) :
    T.Adj (hT.parent v) v.1 :=
  Classical.choose_spec (exists_parent_of_ne_root hT v.2)

theorem IsDirectedSpanningTree.eq_parent_of_adj {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) {u : V} {v : NonRoot r} (huv : T.Adj u v.1) :
    u = hT.parent v :=
  hT.2.eq_of_adj_left huv (hT.parent_adj v)

theorem IsDirectedSpanningTree.parent_weight_pos {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (v : NonRoot r) :
    0 < W v.1 (hT.parent v) :=
  hT.weight_pos_of_adj (hT.parent_adj v)

theorem IsDirectedSpanningTree.inTreeDepth_parent_lt
    {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (v : NonRoot r) :
    T.reverse.inTreeDepth r (hT.parent v) < T.reverse.inTreeDepth r v.1 := by
  have hsucc : T.reverse.inTreeDepth r v.1 = T.reverse.inTreeDepth r (hT.parent v) + 1 :=
    hT.2.inTreeDepth_eq_succ_of_adj (hT.parent_adj v)
  omega

/-- Fundamental edge state `y_i = x_{k_i} - x_i` for a non-root node `i ≠ r` on the DST `T`. -/
@[expose] noncomputable def fundamentalEdgeState {n : Type*} {W : Matrix V V ℝ} {T : Digraph V}
    {r : V} (hT : IsDirectedSpanningTree W T r) (x : V → (n → ℝ)) (e : NonRoot r) : n → ℝ :=
  x (hT.parent e) - x e.1

@[simp]
theorem fundamentalEdgeState_apply {n : Type*} {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (x : V → (n → ℝ)) (e : NonRoot r) :
    fundamentalEdgeState hT x e = x (hT.parent e) - x e.1 :=
  rfl

/-- The finite set of non-root vertices along the unique directed path from root `r` to `v` in `T`,
defined inductively along the parent relation. -/
noncomputable def pathAncestors [DecidableEq V] {W : Matrix V V ℝ} {T : Digraph V}
    {r : V} (hT : IsDirectedSpanningTree W T r) (v : V) : Finset (NonRoot r) :=
  WellFounded.fix (C := fun _ ↦ Finset (NonRoot r))
    (InvImage.wf (T.reverse.inTreeDepth r) wellFounded_lt)
    (fun u rec ↦
      if hu : u = r then ∅
      else insert ⟨u, hu⟩ (rec (hT.parent ⟨u, hu⟩) (hT.inTreeDepth_parent_lt ⟨u, hu⟩))) v

theorem pathAncestors_root [DecidableEq V] {W : Matrix V V ℝ} {T : Digraph V}
    {r : V} (hT : IsDirectedSpanningTree W T r) :
    pathAncestors hT r = ∅ := by
  rw [pathAncestors, WellFounded.fix_eq]
  simp

theorem pathAncestors_ne_root [DecidableEq V] {W : Matrix V V ℝ} {T : Digraph V}
    {r : V} (hT : IsDirectedSpanningTree W T r) {v : V} (hv : v ≠ r) :
    pathAncestors hT v = insert ⟨v, hv⟩ (pathAncestors hT (hT.parent ⟨v, hv⟩)) := by
  by_cases h : v = r
  · exact (hv h).elim
  · rw [pathAncestors, WellFounded.fix_eq, dite_eq_right hv]
    rfl

theorem mem_pathAncestors_inTreeDepth_le [DecidableEq V] {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) {v : V} {e : NonRoot r}
    (he : e ∈ pathAncestors hT v) :
    T.reverse.inTreeDepth r e.1 ≤ T.reverse.inTreeDepth r v := by
  have hmain : ∀ (d : ℕ) (u : V), T.reverse.inTreeDepth r u = d →
      e ∈ pathAncestors hT u → T.reverse.inTreeDepth r e.1 ≤ T.reverse.inTreeDepth r u := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd hu_mem
      by_cases hu : u = r
      · subst hu
        rw [pathAncestors_root] at hu_mem
        simp at hu_mem
      · rw [pathAncestors_ne_root hT hu, Finset.mem_insert] at hu_mem
        rcases hu_mem with rfl | he'
        · exact le_rfl
        · have hlt : T.reverse.inTreeDepth r (hT.parent ⟨u, hu⟩) <
              T.reverse.inTreeDepth r u := hT.inTreeDepth_parent_lt ⟨u, hu⟩
          have hlt_d : T.reverse.inTreeDepth r (hT.parent ⟨u, hu⟩) < d := hd ▸ hlt
          exact (ih _ hlt_d _ rfl he').trans hlt.le
  exact hmain _ v rfl he

theorem self_not_mem_pathAncestors_parent [DecidableEq V] {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (v : NonRoot r) :
    v ∉ pathAncestors hT (hT.parent v) := by
  intro hmem
  have hle := mem_pathAncestors_inTreeDepth_le hT hmem
  have hlt := hT.inTreeDepth_parent_lt v
  omega

/-- Telescoping path sum: for every vertex `v : V`, `x_r - x_v` equals the sum of fundamental edge
states along the unique path from `r` to `v`. -/
theorem root_sub_eq_sum_pathAncestors [DecidableEq V] {n : Type*}
    {W : Matrix V V ℝ} {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (x : V → (n → ℝ)) (v : V) :
    x r - x v = ∑ e ∈ pathAncestors hT v, fundamentalEdgeState hT x e := by
  induction hd : T.reverse.inTreeDepth r v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases hv : v = r
    · subst hv
      rw [pathAncestors_root, sub_self, Finset.sum_empty]
    · rw [pathAncestors_ne_root hT hv,
        Finset.sum_insert (self_not_mem_pathAncestors_parent hT ⟨v, hv⟩)]
      have hlt : T.reverse.inTreeDepth r (hT.parent ⟨v, hv⟩) < d :=
        hd ▸ hT.inTreeDepth_parent_lt ⟨v, hv⟩
      have ih_parent := ih _ hlt (hT.parent ⟨v, hv⟩) rfl
      rw [fundamentalEdgeState_apply, ← ih_parent]
      abel

/-- The `{-1, 0, 1}` representation coefficient `γ_{ji, e}` expressing `x_j - x_i` as a linear
combination of fundamental DST edge states `y_e`. -/
noncomputable def edgeRepCoeff [DecidableEq V] {W : Matrix V V ℝ} {T : Digraph V}
    {r : V} (hT : IsDirectedSpanningTree W T r) (j i : V) (e : NonRoot r) : ℝ :=
  (if e ∈ pathAncestors hT i then (1 : ℝ) else 0) -
    (if e ∈ pathAncestors hT j then (1 : ℝ) else 0)

theorem edgeRepCoeff_mem_neg_one_zero_one [DecidableEq V] {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (j i : V) (e : NonRoot r) :
    edgeRepCoeff hT j i e ∈ ({-1, 0, 1} : Set ℝ) := by
  dsimp only [edgeRepCoeff]
  split_ifs <;> norm_num

/-- **Lemma 1 (`ccdc.tex:91-104`)**: Every edge state `x_{ji} = x_j - x_i` is linearly represented
by the fundamental DST edge states `y_e = x_{k_e} - x_e` with coefficients `γ_{ji, e} ∈ {-1, 0, 1}`.
-/
theorem edgeState_eq_sum_fundamentalEdgeState [Fintype V] [DecidableEq V] {n : Type*}
    {W : Matrix V V ℝ} {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (x : V → (n → ℝ)) (j i : V) :
    edgeState x j i = ∑ e : NonRoot r, edgeRepCoeff hT j i e • fundamentalEdgeState hT x e := by
  have h1 : edgeState x j i = (x r - x i) - (x r - x j) := by
    rw [edgeState_apply]
    abel
  rw [h1, root_sub_eq_sum_pathAncestors hT x i, root_sub_eq_sum_pathAncestors hT x j]
  have hsum_i : ∑ e ∈ pathAncestors hT i, fundamentalEdgeState hT x e =
      ∑ e : NonRoot r, (if e ∈ pathAncestors hT i then (1 : ℝ) else 0) •
        fundamentalEdgeState hT x e := by
    rw [← Finset.sum_subset (Finset.subset_univ (pathAncestors hT i))]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      simp [he]
    · intro e _ he
      simp [he]
  have hsum_j : ∑ e ∈ pathAncestors hT j, fundamentalEdgeState hT x e =
      ∑ e : NonRoot r, (if e ∈ pathAncestors hT j then (1 : ℝ) else 0) •
        fundamentalEdgeState hT x e := by
    rw [← Finset.sum_subset (Finset.subset_univ (pathAncestors hT j))]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      simp [he]
    · intro e _ he
      simp [he]
  rw [hsum_i, hsum_j, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [edgeRepCoeff, sub_smul]

end DirectedSpanningTree

section CentralizedTransformation

variable {V n m : Type*} [Fintype V] [DecidableEq V]

/-- Information flow matrix `Γ_i ∈ ℝ^{V × (V \ {r})}` of agent `i` with respect to the DST `T`:
row `j` equals `γ_{ji}` when `0 < W i j` (`j ∈ N_i`) and `0` otherwise. -/
noncomputable def infoFlowMatrix (W : Matrix V V ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (i : V) : Matrix V (NonRoot r) ℝ :=
  Matrix.of fun (j : V) (e : NonRoot r) ↦ if 0 < W i j then edgeRepCoeff hT j i e else 0

omit [Fintype V] in
theorem infoFlowMatrix_def (W : Matrix V V ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (i : V) :
    infoFlowMatrix W hT i =
      Matrix.of fun (j : V) (e : NonRoot r) ↦ if 0 < W i j then edgeRepCoeff hT j i e else 0 := by
  rfl

/-- Incidence matrix `P_0 ∈ ℝ^{V × (V \ {r})}` of the DST `T` (`+1` at parent `k_e`, `-1` at child
`e`, `0` elsewhere; Equation (9)). -/
noncomputable def dstIncidenceMatrix {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) : Matrix V (NonRoot r) ℝ :=
  Matrix.of fun (i : V) (e : NonRoot r) ↦
    (if i = hT.parent e then (1 : ℝ) else 0) - (if i = e.1 then 1 else 0)

omit [Fintype V] in
theorem dstIncidenceMatrix_def {W : Matrix V V ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) :
    dstIncidenceMatrix hT =
      Matrix.of fun (i : V) (e : NonRoot r) ↦
        (if i = hT.parent e then (1 : ℝ) else 0) - (if i = e.1 then 1 else 0) := by
  rfl

/-- Centralized state matrix `A^* = I_{N-1} ⊗ A` (Equation (14)). -/
def centralizedA (A : Matrix n n ℝ) (r : V) :
    Matrix (NonRoot r × n) (NonRoot r × n) ℝ :=
  (1 : Matrix (NonRoot r) (NonRoot r) ℝ) ⊗ₖ A

omit [Fintype V] in
theorem centralizedA_def (A : Matrix n n ℝ) (r : V) :
    centralizedA A r = (1 : Matrix (NonRoot r) (NonRoot r) ℝ) ⊗ₖ A := by
  rfl

/-- Centralized input matrix `B^* = P_0^T ⊗ B` (Equation (14)). -/
noncomputable def centralizedB (B : Matrix n m ℝ) {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    Matrix (NonRoot r × n) (V × m) ℝ :=
  (dstIncidenceMatrix hT)ᵀ ⊗ₖ B

omit [Fintype V] in
theorem centralizedB_def (B : Matrix n m ℝ) {W : Matrix V V ℝ}
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    centralizedB B hT = (dstIncidenceMatrix hT)ᵀ ⊗ₖ B := by
  rfl

/-- Row vector `w_i Γ_i ∈ ℝ^{1 × (V \ {r})}` mapping fundamental edge states to `z_i`
(Equation (11)). -/
noncomputable def weightedFlowRow (W : Matrix V V ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (i : V) (e : NonRoot r) : ℝ :=
  ∑ j : V, W i j * infoFlowMatrix W hT i j e

theorem weightedFlowRow_def (W : Matrix V V ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (i : V) (e : NonRoot r) :
    weightedFlowRow W hT i e = ∑ j : V, W i j * infoFlowMatrix W hT i j e := by
  rfl

/-- Centralized output matrix `C^*` stacking `C_i = (w_i Γ_i) ⊗ I_n` (Equation (14)). -/
noncomputable def centralizedC (W : Matrix V V ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (n : Type*) [DecidableEq n] :
    Matrix (V × n) (NonRoot r × n) ℝ :=
  (Matrix.of fun (i : V) (e : NonRoot r) ↦ weightedFlowRow W hT i e) ⊗ₖ (1 : Matrix n n ℝ)

theorem centralizedC_def (W : Matrix V V ℝ) {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) (n : Type*) [DecidableEq n] :
    centralizedC W hT n =
      (Matrix.of fun (i : V) (e : NonRoot r) ↦ weightedFlowRow W hT i e) ⊗ₖ
        (1 : Matrix n n ℝ) := by
  rfl

/-- Block-diagonal decentralized feedback gain matrix `K_D = diag(K_1, ..., K_N)` (Equation (15)).
-/
def blockDiagonalGain (K : V → Matrix m n ℝ) : Matrix (V × m) (V × n) ℝ :=
  Matrix.of fun (ia : V × m) (jb : V × n) ↦
    if ia.1 = jb.1 then (K ia.1) ia.2 jb.2 else 0

omit [Fintype V] in
theorem blockDiagonalGain_def (K : V → Matrix m n ℝ) :
    blockDiagonalGain K =
      Matrix.of fun (ia : V × m) (jb : V × n) ↦
        if ia.1 = jb.1 then (K ia.1) ia.2 jb.2 else 0 := by
  rfl

/-- Closed-loop fundamental edge system matrix `A^* + B^* K_D C^*` (Equations (13) and (16)). -/
noncomputable def closedLoopEdgeMatrix [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    Matrix (NonRoot r × n) (NonRoot r × n) ℝ :=
  centralizedA A r + centralizedB B hT * blockDiagonalGain K * centralizedC W hT n

theorem closedLoopEdgeMatrix_def [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    closedLoopEdgeMatrix A B W K hT =
      centralizedA A r + centralizedB B hT * blockDiagonalGain K * centralizedC W hT n := by
  rfl

/-- **Equation (11)**: `z_i = ((w_i Γ_i) ⊗ I_n) y` when `W` has nonnegative entries (`0 ≤ W i j`).
-/
theorem neighborInfo_eq_weightedFlowRow {n : Type*} {W : Matrix V V ℝ}
    (hW : ∀ i j : V, 0 ≤ W i j)
    {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) (x : V → (n → ℝ)) (i : V) :
    neighborInfo W x i =
      ∑ e : NonRoot r, weightedFlowRow W hT i e • fundamentalEdgeState hT x e := by
  rw [neighborInfo_apply]
  have hterm : ∀ j : V, W i j • (x j - x i) =
      ∑ e : NonRoot r, (W i j * infoFlowMatrix W hT i j e) • fundamentalEdgeState hT x e := by
    intro j
    by_cases hpos : 0 < W i j
    · have h1 := edgeState_eq_sum_fundamentalEdgeState hT x j i
      rw [edgeState_apply] at h1
      rw [h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [infoFlowMatrix, hpos, mul_smul]
    · have h0 : W i j = 0 := le_antisymm (not_lt.mp hpos) (hW i j)
      simp [h0]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [weightedFlowRow, Finset.sum_smul]

/-- **Equation (16)**: `A^* + B^* K_D C^* = I_{N-1} ⊗ A + ∑_i (p_i (w_i Γ_i)) ⊗ (B K_i)`. -/
theorem closedLoopEdgeMatrix_eq_sum [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r) :
    closedLoopEdgeMatrix A B W K hT =
      centralizedA A r +
        ∑ i : V,
          (Matrix.of fun (e₁ e₂ : NonRoot r) ↦
            dstIncidenceMatrix hT i e₁ * weightedFlowRow W hT i e₂) ⊗ₖ (B * K i) := by
  unfold closedLoopEdgeMatrix centralizedB centralizedC
  congr 1
  ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.sum_apply, blockDiagonalGain]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Flatten a family of fundamental edge states `y : NonRoot r → (n → ℝ)` into a single vector
indexed by `NonRoot r × n`. -/
@[expose] def flattenEdgeState {V n : Type*} {r : V} (y : NonRoot r → (n → ℝ)) :
    NonRoot r × n → ℝ :=
  fun ea ↦ y ea.1 ea.2

@[simp]
theorem flattenEdgeState_apply {V n : Type*} {r : V} (y : NonRoot r → (n → ℝ))
    (e : NonRoot r) (a : n) :
    flattenEdgeState y (e, a) = y e a :=
  rfl

private lemma closedLoopEdgeMatrix_mulVec_apply
    [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (y : (NonRoot r × n) → ℝ) (e : NonRoot r) (a : n) :
    (closedLoopEdgeMatrix A B W K hT *ᵥ y) (e, a) =
      (A *ᵥ fun b ↦ y (e, b)) a +
        (B *ᵥ (K (hT.parent e) *ᵥ
          ∑ e' : NonRoot r, weightedFlowRow W hT (hT.parent e) e' • fun b ↦ y (e', b))) a -
        (B *ᵥ (K e.1 *ᵥ
          ∑ e' : NonRoot r, weightedFlowRow W hT e.1 e' • fun b ↦ y (e', b))) a := by
  rw [closedLoopEdgeMatrix_eq_sum, add_mulVec, Pi.add_apply, centralizedA]
  have h1 : (((1 : Matrix (NonRoot r) (NonRoot r) ℝ) ⊗ₖ A) *ᵥ y) (e, a) =
      (A *ᵥ fun b ↦ y (e, b)) a := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
    have hinner1 : ∀ e' : NonRoot r,
        (∑ b : n, (if e = e' then (1 : ℝ) else 0) * A a b * y (e', b)) =
          if e = e' then (A *ᵥ fun b ↦ y (e, b)) a else 0 := by
      intro e'
      by_cases hee' : e = e'
      · subst hee'
        simp [mulVec, dotProduct]
      · simp [hee']
    simp_rw [hinner1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [mulVec, dotProduct]
  have hne : hT.parent e ≠ e.1 := by
    intro heq
    have hadj : T.Adj e.1 e.1 := heq ▸ hT.parent_adj e
    exact hT.2.isLoopless.not_adj_self e.1 (show T.reverse.Adj e.1 e.1 from hadj)
  have h2 : ((∑ i : V,
      (Matrix.of fun (e₁ e₂ : NonRoot r) ↦
        dstIncidenceMatrix hT i e₁ * weightedFlowRow W hT i e₂) ⊗ₖ (B * K i)) *ᵥ y) (e, a) =
      (B *ᵥ (K (hT.parent e) *ᵥ
        ∑ e' : NonRoot r, weightedFlowRow W hT (hT.parent e) e' • fun b ↦ y (e', b))) a -
      (B *ᵥ (K e.1 *ᵥ
        ∑ e' : NonRoot r, weightedFlowRow W hT e.1 e' • fun b ↦ y (e', b))) a := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply, kroneckerMap_apply,
      Matrix.of_apply]
    have hswap : (∑ e' : NonRoot r, ∑ b : n,
        (∑ i : V, dstIncidenceMatrix hT i e * weightedFlowRow W hT i e' * (B * K i) a b) *
          y (e', b)) =
        ∑ i : V, dstIncidenceMatrix hT i e *
          (∑ c : m, B a c * ∑ b : n, K i c b *
            ∑ e' : NonRoot r, weightedFlowRow W hT i e' * y (e', b)) := by
      simp_rw [Finset.sum_mul]
      have hcomm_bi : ∀ e' : NonRoot r,
          (∑ b : n, ∑ i : V,
            dstIncidenceMatrix hT i e * weightedFlowRow W hT i e' * (B * K i) a b * y (e', b)) =
          ∑ i : V, ∑ b : n,
            dstIncidenceMatrix hT i e * weightedFlowRow W hT i e' * (B * K i) a b * y (e', b) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hcomm_bi]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset m))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hswap]
    unfold dstIncidenceMatrix
    simp only [Matrix.of_apply]
    have hsplit : ∀ i : V,
        ((if i = hT.parent e then (1 : ℝ) else 0) - (if i = e.1 then 1 else 0)) *
          (∑ c : m, B a c * ∑ b : n, K i c b *
            ∑ e' : NonRoot r, weightedFlowRow W hT i e' * y (e', b)) =
        (if i = hT.parent e then
          ∑ c : m, B a c * ∑ b : n, K (hT.parent e) c b *
            ∑ e' : NonRoot r, weightedFlowRow W hT (hT.parent e) e' * y (e', b)
        else 0) -
        (if i = e.1 then
          ∑ c : m, B a c * ∑ b : n, K e.1 c b *
            ∑ e' : NonRoot r, weightedFlowRow W hT e.1 e' * y (e', b)
        else 0) := by
      intro i
      split_ifs with h1 h2
      · exact (hne (h1.symm.trans h2)).elim
      · simp [h1]
      · simp [‹i = e.1›]
      · simp
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2]
  ring

/-- **Equation (13)**: Along any closed-loop MAS trajectory `x(t)` with nonnegative weights `W`,
the flattened fundamental edge state `y(t)` satisfies `ẏ(t) = (A^* + B^* K_D C^*) y(t)`. -/
theorem hasDerivAt_fundamentalEdgeState_of_isClosedLoopTrajectory
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {K : V → Matrix m n ℝ} {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    {x : ℝ → V → (n → ℝ)} (hx : IsClosedLoopTrajectory A B W K x) (t : ℝ) :
    HasDerivAt (fun s ↦ flattenEdgeState (fundamentalEdgeState hT (x s)))
      (closedLoopEdgeMatrix A B W K hT *ᵥ flattenEdgeState (fundamentalEdgeState hT (x t))) t := by
  rw [hasDerivAt_pi]
  rintro ⟨e, a⟩
  have hparent : HasDerivAt (fun s ↦ x s (hT.parent e) a)
      ((A *ᵥ x t (hT.parent e) + B *ᵥ distributedControl W K (x t) (hT.parent e)) a) t :=
    (hasDerivAt_pi.mp (hx t (hT.parent e))) a
  have hchild : HasDerivAt (fun s ↦ x s e.1 a)
      ((A *ᵥ x t e.1 + B *ᵥ distributedControl W K (x t) e.1) a) t :=
    (hasDerivAt_pi.mp (hx t e.1)) a
  have hsub := hparent.sub hchild
  have heq_fn : (fun s ↦ flattenEdgeState (fundamentalEdgeState hT (x s)) (e, a)) =
      (fun s ↦ x s (hT.parent e) a) - (fun s ↦ x s e.1 a) := by
    ext s
    rfl
  rw [heq_fn]
  convert hsub using 1
  rw [closedLoopEdgeMatrix_mulVec_apply]
  simp only [Pi.add_apply, Pi.sub_apply, flattenEdgeState_apply, fundamentalEdgeState_apply,
    distributedControl_apply, neighborInfo_eq_weightedFlowRow hW hT]
  have hA : (A *ᵥ fun b ↦ x t (hT.parent e) b - x t e.1 b) a =
      (A *ᵥ x t (hT.parent e)) a - (A *ᵥ x t e.1) a := by
    simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hsum_fn : ∀ u : V,
      (∑ x_1 : NonRoot r,
        weightedFlowRow W hT u x_1 • fun b ↦ x t (hT.parent x_1) b - x t x_1.1 b) =
      ∑ x_1 : NonRoot r, weightedFlowRow W hT u x_1 • (x t (hT.parent x_1) - x t x_1.1) :=
    fun _ ↦ rfl
  rw [hA, hsum_fn, hsum_fn]
  ring

private noncomputable def complexModeTrajectory {r : V}
    (lam : ℂ) (v : (NonRoot r × n) → ℂ) (t : ℝ) : (NonRoot r × n) → ℂ :=
  NormedSpace.exp (t • lam) • v

private lemma hasDerivAt_complexModeTrajectory [Fintype n] {r : V}
    {M : Matrix (NonRoot r × n) (NonRoot r × n) ℝ} {lam : ℂ}
    {v : (NonRoot r × n) → ℂ} (hv : (M.map Complex.ofReal) *ᵥ v = lam • v) (t : ℝ) :
    HasDerivAt (complexModeTrajectory lam v)
      ((M.map Complex.ofReal) *ᵥ complexModeTrajectory lam v t) t := by
  rw [hasDerivAt_pi]
  intro idx
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • lam) * v idx)
      ((NormedSpace.exp (t • lam) * lam) * v idx) t :=
    (hasDerivAt_exp_smul_const lam t).mul_const (v idx)
  have heq_fn : (fun s : ℝ ↦ complexModeTrajectory lam v s idx) =
      fun s : ℝ ↦ NormedSpace.exp (s • lam) * v idx := rfl
  rw [heq_fn]
  convert hexp using 1
  dsimp only [complexModeTrajectory]
  rw [mulVec_smul, hv]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def reconstructVertexTrajectory [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (W : Matrix V V ℝ)
    (K : V → Matrix m n ℝ) {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (y : ℝ → (NonRoot r × n) → ℝ) (t : ℝ) (i : V) : n → ℝ :=
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let g : ℝ → n → ℝ := fun s ↦
    B *ᵥ (K r *ᵥ (∑ e : NonRoot r, weightedFlowRow W hT r e • fun a ↦ y s (e, a)))
  let xRoot : ℝ → n → ℝ := fun s ↦
    NormedSpace.exp (s • L) (∫ τ in (0 : ℝ)..s, NormedSpace.exp ((-τ) • L) (g τ))
  xRoot t - ∑ e ∈ pathAncestors hT i, fun a ↦ y t (e, a)

private lemma sum_pathAncestors_closedLoopEdgeMatrix_mulVec
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    {K : V → Matrix m n ℝ} {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    (y : (NonRoot r × n) → ℝ) (i : V) :
    (∑ e ∈ pathAncestors hT i, fun a ↦ (closedLoopEdgeMatrix A B W K hT *ᵥ y) (e, a)) =
      A *ᵥ (∑ e ∈ pathAncestors hT i, fun a ↦ y (e, a)) +
        B *ᵥ (K r *ᵥ ∑ e : NonRoot r, weightedFlowRow W hT r e • fun a ↦ y (e, a)) -
        B *ᵥ (K i *ᵥ ∑ e : NonRoot r, weightedFlowRow W hT i e • fun a ↦ y (e, a)) := by
  induction hd : T.reverse.inTreeDepth r i using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    by_cases hi : i = r
    · subst hi
      rw [pathAncestors_root, Finset.sum_empty, Finset.sum_empty, mulVec_zero, zero_add, sub_self]
    · rw [pathAncestors_ne_root hT hi,
        Finset.sum_insert (self_not_mem_pathAncestors_parent hT ⟨i, hi⟩),
        Finset.sum_insert (self_not_mem_pathAncestors_parent hT ⟨i, hi⟩)]
      have hlt : T.reverse.inTreeDepth r (hT.parent ⟨i, hi⟩) < d :=
        hd ▸ hT.inTreeDepth_parent_lt ⟨i, hi⟩
      have ih_p := ih _ hlt (hT.parent ⟨i, hi⟩) rfl
      rw [ih_p, mulVec_add]
      have hM_e : (fun a ↦ (closedLoopEdgeMatrix A B W K hT *ᵥ y) (⟨i, hi⟩, a)) =
          A *ᵥ (fun a ↦ y (⟨i, hi⟩, a)) +
            B *ᵥ (K (hT.parent ⟨i, hi⟩) *ᵥ
              ∑ e : NonRoot r, weightedFlowRow W hT (hT.parent ⟨i, hi⟩) e • fun a ↦ y (e, a)) -
            B *ᵥ (K i *ᵥ ∑ e : NonRoot r, weightedFlowRow W hT i e • fun a ↦ y (e, a)) := by
        ext a
        rw [closedLoopEdgeMatrix_mulVec_apply]
        simp only [Pi.add_apply, Pi.sub_apply]
      rw [hM_e]
      abel

private lemma hasDerivAt_reconstructVertexTrajectory
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ} (hW : ∀ i j : V, 0 ≤ W i j)
    {K : V → Matrix m n ℝ} {T : Digraph V} {r : V} (hT : IsDirectedSpanningTree W T r)
    {y : ℝ → (NonRoot r × n) → ℝ}
    (hy : ∀ t : ℝ, HasDerivAt y (closedLoopEdgeMatrix A B W K hT *ᵥ y t) t) :
    IsClosedLoopTrajectory A B W K (reconstructVertexTrajectory A B W K hT y) := by
  let _ : NormedAlgebra ℚ ((n → ℝ) →L[ℝ] (n → ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let g : ℝ → n → ℝ := fun s ↦
    B *ᵥ (K r *ᵥ (∑ e : NonRoot r, weightedFlowRow W hT r e • fun a ↦ y s (e, a)))
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  let integrand : ℝ → n → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • L) (g τ)
  have hint_cont : Continuous integrand :=
    (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).clm_apply hg_cont
  let F : ℝ → n → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, integrand τ
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (integrand t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
      (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
  let xRoot : ℝ → n → ℝ := fun s ↦ NormedSpace.exp (s • L) (F s)
  have hxRoot_deriv : ∀ t : ℝ, HasDerivAt xRoot (A *ᵥ xRoot t + g t) t := by
    intro t
    have hexp_deriv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L))
        (L * NormedSpace.exp (t • L)) t :=
      hasDerivAt_exp_smul_const' L t
    have hmul : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) (F s))
        ((L * NormedSpace.exp (t • L)) (F t) + NormedSpace.exp (t • L) (integrand t)) t :=
      hexp_deriv.clm_apply (hF_deriv t)
    convert hmul using 1
    dsimp only [xRoot, integrand]
    have h1 : (L * NormedSpace.exp (t • L)) (F t) = A *ᵥ NormedSpace.exp (t • L) (F t) := rfl
    have hcomm : Commute (t • L) ((-t) • L) :=
      ((Commute.refl L).smul_left t).smul_right (-t)
    have h2 : NormedSpace.exp (t • L) (NormedSpace.exp ((-t) • L) (g t)) = g t := by
      change (NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L)) (g t) = g t
      rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul,
        add_neg_cancel, zero_smul, NormedSpace.exp_zero]
      rfl
    rw [h1, h2]
  have hedge_eq : ∀ (t : ℝ) (e : NonRoot r),
      fundamentalEdgeState hT (reconstructVertexTrajectory A B W K hT y t) e =
        fun a ↦ y t (e, a) := by
    intro t e
    rw [fundamentalEdgeState_apply]
    dsimp only [reconstructVertexTrajectory]
    rw [sub_sub_sub_cancel_left, pathAncestors_ne_root hT e.2,
      Finset.sum_insert (self_not_mem_pathAncestors_parent hT e)]
    abel
  intro t i
  have hanc_deriv : HasDerivAt (fun s : ℝ ↦ ∑ e ∈ pathAncestors hT i, fun a ↦ y s (e, a))
      (∑ e ∈ pathAncestors hT i, fun a ↦ (closedLoopEdgeMatrix A B W K hT *ᵥ y t) (e, a)) t := by
    rw [hasDerivAt_pi]
    intro a
    simp only [Finset.sum_apply]
    exact HasDerivAt.fun_sum fun e _ ↦ (hasDerivAt_pi.mp (hy t)) (e, a)
  have hi_deriv : HasDerivAt (fun s ↦ reconstructVertexTrajectory A B W K hT y s i)
      ((A *ᵥ xRoot t + g t) -
        ∑ e ∈ pathAncestors hT i, fun a ↦ (closedLoopEdgeMatrix A B W K hT *ᵥ y t) (e, a)) t :=
    (hxRoot_deriv t).sub hanc_deriv
  convert hi_deriv using 1
  dsimp only
  rw [distributedControl_apply, neighborInfo_eq_weightedFlowRow hW hT _ i]
  simp_rw [hedge_eq]
  dsimp only [reconstructVertexTrajectory]
  rw [mulVec_sub, sum_pathAncestors_closedLoopEdgeMatrix_mulVec hT (y t) i]
  dsimp only [g]
  abel

/-- **Consensus–Hurwitz Equivalence (`ccdc.tex:134-143`)**: Under nonnegative communication
weights `0 ≤ W i j` and a directed spanning tree `T`, a multi-agent system asymptotically achieves
state consensus under protocol (4) if and only if the closed-loop fundamental edge matrix
`A^* + B^* K_D C^*` is Hurwitz stable. -/
theorem isAsymptoticConsensus_iff_isHurwitzStable_closedLoopEdgeMatrix
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {W : Matrix V V ℝ}
    (hW : ∀ i j : V, 0 ≤ W i j) {K : V → Matrix m n ℝ} {T : Digraph V} {r : V}
    (hT : IsDirectedSpanningTree W T r) :
    IsAsymptoticConsensus A B W K ↔ (closedLoopEdgeMatrix A B W K hT).IsHurwitzStable := by
  constructor
  · intro hcons
    rw [isHurwitzStable_iff_forall_eigenvector]
    intro lam v hv_ne hv_eig
    by_contra hre_not_lt
    have hre_ge : 0 ≤ lam.re := not_lt.mp hre_not_lt
    let uc := complexModeTrajectory lam v
    have huc_deriv : ∀ t : ℝ, HasDerivAt uc
        (((closedLoopEdgeMatrix A B W K hT).map Complex.ofReal) *ᵥ uc t) t :=
      hasDerivAt_complexModeTrajectory hv_eig
    let yRe : ℝ → (NonRoot r × n) → ℝ := fun t idx ↦ (uc t idx).re
    let yIm : ℝ → (NonRoot r × n) → ℝ := fun t idx ↦ (uc t idx).im
    have hyRe_deriv : ∀ t : ℝ, HasDerivAt yRe (closedLoopEdgeMatrix A B W K hT *ᵥ yRe t) t := by
      intro t
      rw [hasDerivAt_pi]
      intro idx
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.mp (huc_deriv t)) idx)
      exact h1.congr_deriv (by simp [yRe, mulVec, dotProduct])
    have hyIm_deriv : ∀ t : ℝ, HasDerivAt yIm (closedLoopEdgeMatrix A B W K hT *ᵥ yIm t) t := by
      intro t
      rw [hasDerivAt_pi]
      intro idx
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.mp (huc_deriv t)) idx)
      exact h1.congr_deriv (by simp [yIm, mulVec, dotProduct])
    have hxRe := hasDerivAt_reconstructVertexTrajectory hW hT hyRe_deriv
    have hxIm := hasDerivAt_reconstructVertexTrajectory hW hT hyIm_deriv
    have hyRe_tendsto : ∀ (e : NonRoot r) (a : n),
        Tendsto (fun t ↦ yRe t (e, a)) atTop (𝓝 0) := by
      intro e a
      have hc := (tendsto_pi_nhds.mp (hcons _ hxRe (hT.parent e) e.1)) a
      convert hc using 1
      ext t
      dsimp only [reconstructVertexTrajectory]
      rw [sub_sub_sub_cancel_left, pathAncestors_ne_root hT e.2,
        Finset.sum_insert (self_not_mem_pathAncestors_parent hT e)]
      simp
    have hyIm_tendsto : ∀ (e : NonRoot r) (a : n),
        Tendsto (fun t ↦ yIm t (e, a)) atTop (𝓝 0) := by
      intro e a
      have hc := (tendsto_pi_nhds.mp (hcons _ hxIm (hT.parent e) e.1)) a
      convert hc using 1
      ext t
      dsimp only [reconstructVertexTrajectory]
      rw [sub_sub_sub_cancel_left, pathAncestors_ne_root hT e.2,
        Finset.sum_insert (self_not_mem_pathAncestors_parent hT e)]
      simp
    have hv_idx : ∃ idx : NonRoot r × n, v idx ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨⟨e, a⟩, hv_ea⟩ := hv_idx
    have huc_tendsto : Tendsto (fun t : ℝ ↦ uc t (e, a)) atTop (𝓝 0) := by
      have hcomb : (fun t : ℝ ↦ uc t (e, a)) =
          fun t : ℝ ↦ (yRe t (e, a) : ℂ) + (yIm t (e, a) : ℂ) * Complex.I := by
        ext t
        exact (Complex.re_add_im (uc t (e, a))).symm
      rw [hcomb]
      simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp (hyRe_tendsto e a)).add
        ((Complex.continuous_ofReal.tendsto 0 |>.comp (hyIm_tendsto e a)).mul_const Complex.I)
    have hnorm_tendsto : Tendsto (fun t : ℝ ↦ ‖uc t (e, a)‖) atTop (𝓝 0) := by
      simpa using huc_tendsto.norm
    have hnorm_ge : ∀ t : ℝ, 0 ≤ t → ‖v (e, a)‖ ≤ ‖uc t (e, a)‖ := by
      intro t ht
      dsimp only [uc, complexModeTrajectory]
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, ← congrFun Complex.exp_eq_exp_ℂ (t • lam),
        Complex.norm_exp]
      have hre_mul : (t • lam).re = lam.re * t := by
        simp [mul_comm]
      rw [hre_mul]
      have hexp_ge : (1 : ℝ) ≤ Real.exp (lam.re * t) :=
        Real.one_le_exp (mul_nonneg hre_ge ht)
      nlinarith [norm_nonneg (v (e, a))]
    have hle0 : ‖v (e, a)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hnorm_tendsto
        (Filter.eventually_atTop.mpr ⟨0, hnorm_ge⟩)
    exact hv_ea (norm_le_zero_iff.mp hle0)
  · intro hhurwitz x hx i j
    have hy_tendsto : Tendsto (fun t ↦ flattenEdgeState (fundamentalEdgeState hT (x t)))
        atTop (𝓝 0) :=
      hhurwitz.tendsto_atTop_zero
        (hasDerivAt_fundamentalEdgeState_of_isClosedLoopTrajectory hW hT hx)
    have hsum : (fun t ↦ x t i - x t j) =
        fun t ↦ ∑ e : NonRoot r, edgeRepCoeff hT i j e • fundamentalEdgeState hT (x t) e :=
      funext fun t ↦ edgeState_eq_sum_fundamentalEdgeState hT (x t) i j
    rw [hsum, tendsto_pi_nhds]
    intro a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hfin : ∀ s : Finset (NonRoot r),
        Tendsto (fun t ↦ ∑ e ∈ s, edgeRepCoeff hT i j e * fundamentalEdgeState hT (x t) e a)
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert e s he ih =>
        simp_rw [Finset.sum_insert he]
        have he_tendsto : Tendsto (fun t ↦ fundamentalEdgeState hT (x t) e a) atTop (𝓝 0) :=
          (tendsto_pi_nhds.mp hy_tendsto) (e, a)
        simpa using (he_tendsto.const_mul (edgeRepCoeff hT i j e)).add ih
    exact hfin Finset.univ

end CentralizedTransformation

end Papers.arxiv_2603_16182
