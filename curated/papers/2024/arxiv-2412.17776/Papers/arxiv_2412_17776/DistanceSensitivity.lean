module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Martin Schirneck, "Efficient Fault-Tolerant Search by Fast Indexing of
   Subnetworks", arXiv:2412.17776, https://arxiv.org/abs/2412.17776. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.ShortestPaths.FloydWarshall
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2412_17776.ReplacementPathCovering

import CslibFrontier.Foundations.Algebra.Tropical
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance Sensitivity Oracles (`arXiv:2412.17776`, Section 3, Theorem 2 & Corollary 3)

This module formalizes the `L`-hop distance sensitivity oracle (`thm:short-distance-exact`),
a self-contained proof of the Afek–Bremler-Barr–Kaplan–Cohen–Merritt / Chung–Garey diameter
bound under edge failures (`afek_edge_deletion_dist_le`), and the bounded-diameter general
distance sensitivity oracle (`cor:bounded-diam-exact`) from Bilò, Choudhary, Cohen, Friedrich,
and Schirneck (`arXiv:2412.17776`).

## Main definitions

* `Papers.arxiv_2412_17776.apspMatrix`: exact all-pairs shortest-path distance matrix via
  `Cslib.Algorithms.ShortestPaths.fwStep` (Floyd–Warshall).
* `Papers.arxiv_2412_17776.leafDist`, `dsoQuery`: leaf distance tables and `L`-hop `f`-DSO
  query algorithm taking the tropical sum (minimum) across reached leaves.
* `Papers.arxiv_2412_17776.dsoSpaceBound`, `dsoQueryTimeBound`, `dsoPreprocTimeBound`:
  concrete space, query-time, and preprocessing-time bounds.
* `Papers.arxiv_2412_17776.undirDsoQuery`: exact distance sensitivity oracle for undirected
  unweighted graphs under edge failures.

## Main results

* `Papers.arxiv_2412_17776.dsoQuery_ge_trueDist`: the `L`-hop `f`-DSO always returns an
  overestimate of the true distance in `G - F`.
* `Papers.arxiv_2412_17776.thm_short_distance_exact`: Theorem 2 (`thm:short-distance-exact`).
* `Papers.arxiv_2412_17776.afek_edge_deletion_dist_le`: in an undirected unweighted graph of
  diameter at most `D`, deleting `f` edges leaves every connected pair at distance at most
  `(f + 1) * D + f`.
* `Papers.arxiv_2412_17776.cor_bounded_diam_exact`: Corollary 3 (`cor:bounded-diam-exact`).
-/

public section

namespace Papers.arxiv_2412_17776

open scoped ENNReal unitInterval Asymptotics
open Cslib.Algorithms.ShortestPaths Cslib.Probability.PMF Filter

/-! ### Exact APSP leaf tables and the `L`-hop `f`-DSO (`main.tex:728-757`) -/

/-- Exact all-pairs shortest-path matrix computed by Floyd–Warshall (`fwStep`) over all
vertices `Finset.univ.toList`. -/
noncomputable def apspMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) :
    Matrix V V (MinTropical (WithTop ℝ)) :=
  (Finset.univ : Finset V).toList.foldl fwStep (withOneDiag W)

/-- Correctness of `apspMatrix` under `NoNegCycle W`. -/
theorem apspMatrix_isShortestDistances {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V (MinTropical (WithTop ℝ))} (hW : NoNegCycle W) :
    IsShortestDistances W (apspMatrix W) :=
  isShortestDistances_foldl_fwStep hW (fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v))

/-- Exact distance from `s` to `t` in the subnetwork `G - A` (`A ⊆ V ∪ E`), returning tropical
`0` (`+∞`) when either endpoint `s` or `t` is deleted. -/
noncomputable def leafDist {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (A : Finset (V ⊕ (V × V))) (s t : V) :
    MinTropical (WithTop ℝ) :=
  if Sum.inl s ∈ A ∨ Sum.inl t ∈ A then 0 else apspMatrix (deleteMixed W A) s t

/-- Query procedure of the `L`-hop `f`-DSO (`main.tex:733-736`): runs Algorithm 1 to collect
reached leaves `A' ∈ queryForest F forest` and returns the minimum (tropical sum) of their
stored `s`-`t` distances. -/
noncomputable def dsoQuery {V : Type*} [Fintype V] [DecidableEq V] {K α h : ℕ}
    (W : Matrix V V (MinTropical (WithTop ℝ)))
    (forest : Fin K → SamplingTree α (Finset (V ⊕ (V × V))) h)
    (F : Finset (V ⊕ (V × V))) (s t : V) : MinTropical (WithTop ℝ) :=
  ∑ A' ∈ queryForest F forest, leafDist W A' s t

/-- Space bound of the `L`-hop `f`-DSO: storing an `n × n` distance matrix at each of the
`K * α ^ h` leaves (`main.tex:753-754`). -/
noncomputable def dsoSpaceBound (c : ℝ) (n L f : ℕ) : ℕ :=
  rpcLeafCount c n L f * n ^ 2

/-- Query time bound of the `L`-hop `f`-DSO: Algorithm 1 traversal plus one `O(1)` table
lookup per reached leaf (`main.tex:755-756`). -/
noncomputable def dsoQueryTimeBound (c : ℝ) (n L f : ℕ) : ℕ :=
  rpcQueryTimeBound c n L f + rpcNumTrees c n L f

/-- Preprocessing time bound of the `L`-hop `f`-DSO: computing APSP once in each of the
`K * α ^ h` leaf subnetworks (`main.tex:738-741`). -/
noncomputable def dsoPreprocTimeBound (c : ℝ) (n L f : ℕ) (T_APSP : ℝ) : ℝ :=
  (rpcLeafCount c n L f : ℝ) * T_APSP

private theorem le_zero_trop (x : MinTropical (WithTop ℝ)) : x ≤ 0 := by
  rw [← MinTropical.untrop_le_iff]
  exact le_top

/-- Monotonicity of `leafDist`: deleting more nodes/edges can only increase shortest
distances. -/
theorem leafDist_mono {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V (MinTropical (WithTop ℝ))} (hW : NoNegCycle W)
    {F A : Finset (V ⊕ (V × V))} (hFA : F ⊆ A) (s t : V) :
    leafDist W F s t ≤ leafDist W A s t := by
  unfold leafDist
  split_ifs with hF hA hA
  · exact le_rfl
  · rcases hF with hs | ht
    · exact absurd (Or.inl (hFA hs)) hA
    · exact absurd (Or.inr (hFA ht)) hA
  · exact le_zero_trop _
  · have hGLB_F := apspMatrix_isShortestDistances (noNegCycle_deleteMixed hW F) s t
    have hGLB_A := apspMatrix_isShortestDistances (noNegCycle_deleteMixed hW A) s t
    apply hGLB_A.2
    rintro x ⟨l, hl, rfl⟩
    have hlb : apspMatrix (deleteMixed W F) s t ≤ walkWeight (deleteMixed W F) s l :=
      hGLB_F.1 ⟨l, hl, rfl⟩
    exact hlb.trans (walkWeight_mono (deleteMixed_mono W hFA) s l)

private theorem mem_cons_getLastD {V : Type*} (s : V) (l : List V) : l.getLastD s ∈ s :: l := by
  induction l generalizing s with
  | nil => simp
  | cons v l' ih =>
    simp only [List.getLastD_cons]
    exact List.mem_cons_of_mem s (ih v)

/-- Any walk valid in `G - A` has weight at least `leafDist W A s t`. -/
theorem leafDist_le_walkWeight {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V (MinTropical (WithTop ℝ))} (hW : NoNegCycle W)
    (A : Finset (V ⊕ (V × V))) {s t : V} {l : List V}
    (hl : l.getLastD s = t) (hdisj : Disjoint (walkElements s l) A) :
    leafDist W A s t ≤ walkWeight W s l := by
  have hs : Sum.inl s ∉ A := Finset.disjoint_left.mp hdisj (mem_walkElements_start s l)
  have ht : Sum.inl t ∉ A :=
    Finset.disjoint_left.mp hdisj (mem_walkElements_of_mem_cons (hl ▸ mem_cons_getLastD s l))
  unfold leafDist
  simp only [hs, ht, or_self, ↓reduceIte]
  have hGLB := apspMatrix_isShortestDistances (noNegCycle_deleteMixed hW A) s t
  rw [← walkWeight_deleteMixed_eq W A s l hdisj]
  exact hGLB.1 ⟨l, hl, rfl⟩

/-- If `l` is an `L`-hop shortest `s`-`t` path in `G - F`, then
`walkWeight W s l = leafDist W F s t`. -/
theorem walkWeight_eq_leafDist_of_isLHopShortest {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V (MinTropical (WithTop ℝ))} (hW : NoNegCycle W)
    {F : Finset (V ⊕ (V × V))} {L : ℕ} {s t : V} {l : List V}
    (hshort : IsLHopShortestMixedPath W F L s t l) :
    walkWeight W s l = leafDist W F s t := by
  apply le_antisymm
  · have hs : Sum.inl s ∉ F :=
      Finset.disjoint_left.mp hshort.2.2.1 (mem_walkElements_start s l)
    have ht : Sum.inl t ∉ F :=
      Finset.disjoint_left.mp hshort.2.2.1
        (mem_walkElements_of_mem_cons (hshort.1 ▸ mem_cons_getLastD s l))
    unfold leafDist
    simp only [hs, ht, or_self, ↓reduceIte]
    have hGLB := apspMatrix_isShortestDistances (noNegCycle_deleteMixed hW F) s t
    apply hGLB.2
    rintro x ⟨l', hl', rfl⟩
    by_cases h0 : walkWeight (deleteMixed W F) s l' = 0
    · rw [h0]; exact le_zero_trop _
    · have hdisj' := disjoint_walkElements_of_walkWeight_deleteMixed_ne_zero W F s l' hs h0
      rw [walkWeight_deleteMixed_eq W F s l' hdisj']
      exact hshort.2.2.2.2 l' hl' hdisj'
  · exact leafDist_le_walkWeight hW F hshort.1 hshort.2.2.1

/-- The `L`-hop `f`-DSO deterministically returns an overestimate of `leafDist W F s t`
(`main.tex:730`). -/
theorem dsoQuery_ge_trueDist {V : Type*} [Fintype V] [DecidableEq V] {K α h : ℕ}
    {W : Matrix V V (MinTropical (WithTop ℝ))} (hW : NoNegCycle W)
    (forest : Fin K → SamplingTree α (Finset (V ⊕ (V × V))) h)
    (F : Finset (V ⊕ (V × V))) (s t : V) :
    leafDist W F s t ≤ dsoQuery W forest F s t := by
  unfold dsoQuery
  by_cases hne : (queryForest F forest).Nonempty
  · obtain ⟨A', hA', heq⟩ := MinTropical.exists_sum_eq hne (fun A ↦ leafDist W A s t)
    rw [heq]
    exact leafDist_mono hW (queryForest_avoids_failures F forest hA') s t
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact le_zero_trop _

/-- If some leaf in `queryForest F forest` retains an `L`-hop shortest `s`-`t` path in `G - F`,
then `dsoQuery` returns the exact distance `leafDist W F s t`. -/
theorem dsoQuery_eq_trueDist_of_retained {V : Type*} [Fintype V] [DecidableEq V] {K α h : ℕ}
    {W : Matrix V V (MinTropical (WithTop ℝ))} (hW : NoNegCycle W)
    (forest : Fin K → SamplingTree α (Finset (V ⊕ (V × V))) h)
    {F : Finset (V ⊕ (V × V))} {L : ℕ} {s t : V}
    {A' : Finset (V ⊕ (V × V))} (hA' : A' ∈ queryForest F forest)
    {l : List V} (hshort : IsLHopShortestMixedPath W F L s t l)
    (hdisj : Disjoint (walkElements s l) A') :
    dsoQuery W forest F s t = leafDist W F s t := by
  apply le_antisymm
  · calc dsoQuery W forest F s t
        ≤ leafDist W A' s t := MinTropical.sum_le_of_mem _ hA'
      _ ≤ walkWeight W s l := leafDist_le_walkWeight hW A' hshort.1 hdisj
      _ = leafDist W F s t := walkWeight_eq_leafDist_of_isLHopShortest hW hshort
  · exact dsoQuery_ge_trueDist hW forest F s t

/-- **Theorem 2 (`thm:short-distance-exact`, `main.tex:360-372`)**:
For any sequence of directed networks with real edge weights and no negative cycles on `n t ≥ 2`
nodes, cut-off `L t → ∞`, sensitivity `f t ≥ 1` with `f = o(log L)`, APSP runtime bound
`T_APSP t ≥ 0`, and high-probability exponent `c' ≥ 0`, there exists a randomized `L`-hop
distance oracle with sensitivity `f` and `ε = o(1)` such that:
1. Space: `O(f * L ^ (f + ε) * n ^ 2 * log n) = Õ(f L ^ (f + o(1)) n ^ 2)`.
2. Query time: `O(f ^ (5 / 2) * L ^ ε * log n) = Õ(f ^ (5 / 2) L ^ o(1))`.
3. Preprocessing time: `O(f * L ^ (f + ε) * T_APSP * log n) = Õ(f L ^ (f + o(1)) T_APSP)`.
4. For every concrete graph `W` without negative cycles on `n t` nodes (`L t ≥ 2`):
   - `dsoQuery` always returns an overestimate of the true distance in `G - F`;
   - with probability at least `1 - (n t) ^ (-c')`, simultaneously for all `F ⊆ V ∪ E`
     (`|F| ≤ f t`) and all `s, t' ∈ V` admitting an `L t`-hop shortest path in `G - F`,
     `dsoQuery` returns the exact distance `leafDist W F s t'`. -/
theorem thm_short_distance_exact.{u} {n L f : ℕ → ℕ} {T_APSP : ℕ → ℝ} {c' : ℝ}
    (hn : ∀ t, 2 ≤ n t) (hf : ∀ t, 1 ≤ f t) (hT : ∀ t, 0 ≤ T_APSP t)
    (hL_top : Tendsto (fun t ↦ (L t : ℝ)) atTop atTop)
    (hf_o : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log (L t : ℝ)))
    (hc' : 0 ≤ c') :
    let c := 32 * (c' + 5)
    ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧
      ((fun t ↦ (dsoSpaceBound c (n t) (L t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (f t : ℝ) * (L t : ℝ) ^ ((f t : ℝ) + ε t) * (n t : ℝ) ^ 2 *
          Real.log (n t : ℝ)) ∧
      ((fun t ↦ (dsoQueryTimeBound c (n t) (L t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (f t : ℝ) ^ ((5 : ℝ) / 2) * (L t : ℝ) ^ (ε t) * Real.log (n t : ℝ)) ∧
      ((fun t ↦ dsoPreprocTimeBound c (n t) (L t) (f t) (T_APSP t)) =O[atTop]
        fun t ↦ (f t : ℝ) * (L t : ℝ) ^ ((f t : ℝ) + ε t) * T_APSP t *
          Real.log (n t : ℝ)) ∧
      (∀ t, 2 ≤ L t → ∀ {V : Type u} [Fintype V] [DecidableEq V],
        Fintype.card V = n t →
        ∀ (W : Matrix V V (MinTropical (WithTop ℝ))), NoNegCycle W →
          (∀ (forest : Fin (rpcNumTrees c (n t) (L t) (f t)) →
              SamplingTree (rpcAlpha (L t) (f t)) (Finset (V ⊕ (V × V))) (rpcHeight (L t) (f t)))
            (F : Finset (V ⊕ (V × V))) (s t' : V),
            leafDist W F s t' ≤ dsoQuery W forest F s t') ∧
          1 - (n t : ℝ) ^ (-c') ≤
            ((sampleForest (rpcNumTrees c (n t) (L t) (f t)) (rpcAlpha (L t) (f t))
                (rpcProb (L t) (f t)) (Finset.univ : Finset (V ⊕ (V × V)))
                (rpcHeight (L t) (f t))).toOuterMeasure
              {forest | ∀ F : Finset (V ⊕ (V × V)), F.card ≤ f t → ∀ s t' : V,
                (∃ l, IsLHopShortestMixedPath W F (L t) s t' l) →
                dsoQuery W forest F s t' = leafDist W F s t'}).toReal) := by
  intro c
  let C := Real.exp 1 / (Real.exp 1 - 1)
  have hleaf_le_tot : ∀ t, rpcLeafCount c (n t) (L t) (f t) ≤
      rpcTotalSubnetworks c (n t) (L t) (f t) :=
    fun t ↦ rpcLeafCount_le_rpcTotalSubnetworks c (n t) (L t) (f t)
  refine ⟨fun t ↦ rpcSubExp (L t) (f t), tendsto_rpcSubExp hL_top hf_o, ?_, ?_, ?_, ?_⟩
  · -- Space BigO
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c * C + 2), ?_⟩
    filter_upwards [hL_top.eventually_ge_atTop (3 : ℝ)] with t hLt
    have hL3 : 3 ≤ L t := by exact_mod_cast hLt
    have hpt := (rpc_pointwise_bounds (c := c) (n := n t) (L := L t) (f := f t)
      (by positivity) (hn t) hL3 (hf t)).2.1
    have hleaf_r : (rpcLeafCount c (n t) (L t) (f t) : ℝ) ≤
        (rpcTotalSubnetworks c (n t) (L t) (f t) : ℝ) := by exact_mod_cast hleaf_le_tot t
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hLp : 0 ≤ (L t : ℝ) ^ ((f t : ℝ) + rpcSubExp (L t) (f t)) :=
      Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hcast : (dsoSpaceBound c (n t) (L t) (f t) : ℝ) =
        (rpcLeafCount c (n t) (L t) (f t) : ℝ) * (n t : ℝ) ^ 2 := by
      simp [dsoSpaceBound]
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_right (hleaf_r.trans hpt) (sq_nonneg (n t : ℝ))
    linarith only [h1]
  · -- Query time BigO
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 * (c * C + 2), ?_⟩
    filter_upwards [hL_top.eventually_ge_atTop (3 : ℝ)] with t hLt
    have hL3 : 3 ≤ L t := by exact_mod_cast hLt
    have hpt := rpc_pointwise_bounds (c := c) (n := n t) (L := L t) (f := f t)
      (by positivity) (hn t) hL3 (hf t)
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hLp : 0 ≤ (L t : ℝ) ^ rpcSubExp (L t) (f t) := Real.rpow_nonneg (by positivity) _
    have hfp : 0 ≤ (f t : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hf_le_f52 : (f t : ℝ) ≤ (f t : ℝ) ^ ((5 : ℝ) / 2) := by
      have hf1 : (1 : ℝ) ≤ (f t : ℝ) := by exact_mod_cast hf t
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hcast : (dsoQueryTimeBound c (n t) (L t) (f t) : ℝ) =
        (rpcQueryTimeBound c (n t) (L t) (f t) : ℝ) + (rpcNumTrees c (n t) (L t) (f t) : ℝ) := by
      simp [dsoQueryTimeBound]
    rw [hcast]
    have hK_le : (rpcNumTrees c (n t) (L t) (f t) : ℝ) ≤
        (c * C + 2) * (f t : ℝ) ^ ((5 : ℝ) / 2) * (L t : ℝ) ^ rpcSubExp (L t) (f t) *
          Real.log (n t : ℝ) := by
      have hcoef : 0 ≤ c * C + 2 := by
        have : 0 < C := div_pos (Real.exp_pos 1) (by linarith [Real.one_lt_exp_iff.mpr one_pos])
        positivity
      have h1 := mul_le_mul_of_nonneg_left hf_le_f52 hcoef
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hLp hlog)
      linarith only [hpt.1, h2]
    linarith only [hpt.2.2, hK_le]
  · -- Preprocessing time BigO
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c * C + 2), ?_⟩
    filter_upwards [hL_top.eventually_ge_atTop (3 : ℝ)] with t hLt
    have hL3 : 3 ≤ L t := by exact_mod_cast hLt
    have hpt := (rpc_pointwise_bounds (c := c) (n := n t) (L := L t) (f := f t)
      (by positivity) (hn t) hL3 (hf t)).2.1
    have hleaf_r : (rpcLeafCount c (n t) (L t) (f t) : ℝ) ≤
        (rpcTotalSubnetworks c (n t) (L t) (f t) : ℝ) := by exact_mod_cast hleaf_le_tot t
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hLp : 0 ≤ (L t : ℝ) ^ ((f t : ℝ) + rpcSubExp (L t) (f t)) :=
      Real.rpow_nonneg (by positivity) _
    have hTt := hT t
    dsimp only [dsoPreprocTimeBound]
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hTt),
      Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (hleaf_r.trans hpt) hTt
    linarith only [h1]
  · -- Concrete graph guarantees
    intro t hLt V _ _ hcard W hW
    refine ⟨fun forest F s t' ↦ dsoQuery_ge_trueDist hW forest F s t', ?_⟩
    have hmix := lem_correctness_mixed W (by rw [hcard]; exact hn t) hLt (hf t) hc'
    rw [hcard] at hmix
    refine hmix.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((sampleForest _ _ _ _ _).toOuterMeasure.mono ?_))
    intro forest hfor F hFf s t' hpath
    rcases hfor F hFf s t' hpath with ⟨A', hA', l, hshort, hdisj⟩
    exact dsoQuery_eq_trueDist_of_retained hW forest hA' hshort hdisj

/-! ### Self-contained Afek et al. (2002) / Chung–Garey (1984) Diameter Bound -/

/-- Cut-crossing indicator of an unordered edge `e : Sym2 V` with respect to a vertex set `S`. -/
private def crossesCut {V : Type*} [DecidableEq V] (S : Finset V) : Sym2 V → ZMod 2 :=
  Sym2.lift ⟨fun a b ↦ (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0),
    fun _ _ ↦ add_comm _ _⟩

private theorem crossesCut_mk {V : Type*} [DecidableEq V] (S : Finset V) (a b : V) :
    crossesCut S s(a, b) = (if a ∈ S then (1 : ZMod 2) else 0) + (if b ∈ S then 1 else 0) :=
  rfl

/-- Mod-2 crossing parity along any walk `Q : G.Walk u v`: the sum of cut-crossings along
`Q.edges` equals `1_{u ∈ S} + 1_{v ∈ S}` in `ZMod 2`. -/
private theorem walk_crossesCut_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (Q : G.Walk u v) :
    (Q.edges.map (crossesCut S)).sum =
      (if u ∈ S then (1 : ZMod 2) else 0) + (if v ∈ S then 1 else 0) := by
  induction Q with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.map_nil, List.sum_nil]
    have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
    exact (h2 _).symm
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, crossesCut_mk, ih]
    have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
    have hcancel :
        (if a ∈ S then (1 : ZMod 2) else 0) + (if b ∈ S then 1 else 0) +
          ((if b ∈ S then 1 else 0) + (if c ∈ S then 1 else 0)) =
        (if a ∈ S then (1 : ZMod 2) else 0) +
          ((if b ∈ S then 1 else 0) + (if b ∈ S then 1 else 0)) +
          (if c ∈ S then 1 else 0) := by ring
    rw [hcancel, h2, add_zero]

/-- Rewriting a list sum via edge-count multiplicities in `ZMod 2`. -/
private theorem list_sum_map_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (g : α → ZMod 2) :
    (l.map g).sum = ∑ e : α, ((l.count e : ℕ) : ZMod 2) * g e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hcnt : ∀ e : α, (((a :: l).count e : ℕ) : ZMod 2) * g e =
        (if e = a then g a else 0) + ((l.count e : ℕ) : ZMod 2) * g e := by
      intro e
      rw [List.count_cons]
      by_cases hea : e = a
      · subst hea
        simp [add_mul]
        ring
      · have hne : (a == e) = false := beq_false_of_ne (Ne.symm hea)
        simp [hea, hne]
    simp_rw [hcnt, Finset.sum_add_distrib]
    simp

/-- Shortest-path subwalk distance property: along a shortest walk `p : H.Walk s t` of length
`d = H.dist s t`, every vertex `p.getVert i` (`i ≤ d`) has `H.edist s (p.getVert i) = i`. -/
private theorem edist_getVert_of_shortest {V : Type*} {H : SimpleGraph V}
    {s t : V} (p : H.Walk s t) (hshort : H.edist s t = p.length)
    {i : ℕ} (hi : i ≤ p.length) :
    H.edist s (p.getVert i) = i := by
  have h1 : H.edist s (p.getVert i) ≤ i := by
    have htake := SimpleGraph.edist_le (p.take i)
    have hlen : (p.take i).length = i := by
      rw [SimpleGraph.Walk.take_length]
      exact Nat.min_eq_left hi
    simpa [hlen] using htake
  have h2 : H.edist (p.getVert i) t ≤ (p.length - i : ℕ) := by
    have hdrop := SimpleGraph.edist_le (p.drop i)
    have hlen : (p.drop i).length = p.length - i := SimpleGraph.Walk.drop_length p i
    simpa [hlen] using hdrop
  have htri : H.edist s t ≤ H.edist s (p.getVert i) + H.edist (p.getVert i) t :=
    SimpleGraph.edist_triangle
  rw [hshort] at htri
  apply le_antisymm h1
  by_contra hlt
  push Not at hlt
  cases hd1 : H.edist s (p.getVert i) with
  | top => exact not_lt_of_ge (hd1 ▸ h1) (WithTop.coe_lt_top i)
  | coe d1 =>
    cases hd2 : H.edist (p.getVert i) t with
    | top => exact not_lt_of_ge (hd2 ▸ h2) (WithTop.coe_lt_top (p.length - i))
    | coe d2 =>
      rw [hd1] at hlt
      rw [hd2] at h2
      rw [hd1, hd2] at htri
      have hd1_lt : d1 < i := by exact_mod_cast hlt
      have hd2_le : d2 ≤ p.length - i := by exact_mod_cast h2
      have hsum_ge : p.length ≤ d1 + d2 := by exact_mod_cast htri
      omega

/-- **Afek et al. (2002) / Chung–Garey (1984) Diameter Bound under Edge Failures**:
Let `G` be an undirected unweighted graph with diameter at most `D` (`∀ u v, G.edist u v ≤ D`),
and let `F` be any set of edge failures. For any two vertices `s, t` that remain connected in
`G - F`, their distance in `G - F` is at most `(F.card + 1) * D + F.card`. -/
theorem afek_edge_deletion_dist_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (D : ℕ) (hD : ∀ u v : V, G.edist u v ≤ D)
    (F : Finset (Sym2 V)) {s t : V}
    (hreach : (G.deleteEdges (F : Set (Sym2 V))).Reachable s t) :
    (G.deleteEdges (F : Set (Sym2 V))).edist s t ≤ (((F.card + 1) * D + F.card : ℕ) : ℕ∞) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let H : SimpleGraph V := G.deleteEdges (F : Set (Sym2 V))
  let f : ℕ := F.card
  -- Obtain a shortest walk `p` from `s` to `t` in `H`.
  obtain ⟨p, hp_len⟩ : ∃ p : H.Walk s t, H.edist s t = p.length := by
    have hfin : H.edist s t ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hfin
    exact ⟨p, hp.symm⟩
  rw [hp_len]
  by_contra hbig
  have hge : (f + 1) * (D + 1) ≤ p.length := by
    have hlt : ((f + 1) * D + f : ℕ) < p.length := by
      exact_mod_cast lt_of_not_ge hbig
    have heq : (f + 1) * (D + 1) = (f + 1) * D + f + 1 := by ring
    omega
  -- Define milestones `x j = p.getVert (j * (D + 1))` for `j = 0, ..., f + 1`.
  let x : ℕ → V := fun j ↦ p.getVert (j * (D + 1))
  have hx_edist : ∀ j : ℕ, j ≤ f + 1 → H.edist s (x j) = ((j * (D + 1) : ℕ) : ℕ∞) := by
    intro j hj
    exact edist_getVert_of_shortest p hp_len
      (le_trans (Nat.mul_le_mul_right (D + 1) hj) hge)
  -- For each `i : Fin (f + 1)`, pick a walk `Q i` in `G` from `x i` to `x (i + 1)` of length `≤ D`.
  have hexQ : ∀ i : Fin (f + 1), ∃ Q : G.Walk (x i.val) (x (i.val + 1)), Q.length ≤ D := by
    intro i
    have hleD : G.edist (x i.val) (x (i.val + 1)) ≤ D := hD _ _
    have hne : G.edist (x i.val) (x (i.val + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top D) hleD
    obtain ⟨Q, hQ⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    exact ⟨Q, by exact_mod_cast (hQ ▸ hleD)⟩
  choose Q hQ_len using hexQ
  -- Pigeonhole over `2 ^ (f + 1) > 2 ^ f`: find nonempty `J ⊆ Fin (f + 1)` with even total
  -- traversal count on every failing edge `e ∈ F`.
  let parityVec : Finset (Fin (f + 1)) → ({e // e ∈ F} → ZMod 2) :=
    fun S e ↦ ∑ i ∈ S, (((Q i).edges.count e.1 : ℕ) : ZMod 2)
  have hcard_lt : Fintype.card ({e // e ∈ F} → ZMod 2) < Fintype.card (Finset (Fin (f + 1))) := by
    simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, Fintype.card_finset, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self f)
  obtain ⟨S₁, S₂, hS_ne, hpar_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt parityVec hcard_lt
  let J : Finset (Fin (f + 1)) := symmDiff S₁ S₂
  have hJ_nonempty : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hS_ne (symmDiff_eq_bot.mp hemp)
  have hJ_even : ∀ e ∈ F, (∑ i ∈ J, (((Q i).edges.count e : ℕ) : ZMod 2)) = 0 := by
    intro e he
    have hadd_eq :
        (∑ i ∈ J, (((Q i).edges.count e : ℕ) : ZMod 2)) =
          (∑ i ∈ S₁, (((Q i).edges.count e : ℕ) : ZMod 2)) +
            (∑ i ∈ S₂, (((Q i).edges.count e : ℕ) : ZMod 2)) := by
      have h1 : ∀ (A B : Finset (Fin (f + 1))) (g : Fin (f + 1) → ZMod 2),
          ∑ i ∈ symmDiff A B, g i = (∑ i ∈ A, g i) + (∑ i ∈ B, g i) := by
        intro A B g
        have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
        rw [hsd, Finset.sum_union disjoint_sdiff_sdiff]
        have hA : ∑ i ∈ A, g i = (∑ i ∈ A \ B, g i) + (∑ i ∈ A ∩ B, g i) := by
          have := Finset.sum_sdiff (s₁ := A ∩ B) (s₂ := A) Finset.inter_subset_left (f := g)
          rw [Finset.sdiff_inter_self_left] at this
          exact this.symm
        have hB : ∑ i ∈ B, g i = (∑ i ∈ B \ A, g i) + (∑ i ∈ B ∩ A, g i) := by
          have := Finset.sum_sdiff (s₁ := B ∩ A) (s₂ := B) Finset.inter_subset_left (f := g)
          rw [Finset.sdiff_inter_self_left] at this
          exact this.symm
        rw [hA, hB, Finset.inter_comm B A]
        have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
        calc (∑ i ∈ A \ B, g i) + (∑ i ∈ B \ A, g i)
            = (∑ i ∈ A \ B, g i) + (∑ i ∈ B \ A, g i) +
                ((∑ i ∈ A ∩ B, g i) + (∑ i ∈ A ∩ B, g i)) := by rw [h2, add_zero]
          _ = ((∑ i ∈ A \ B, g i) + (∑ i ∈ A ∩ B, g i)) +
                ((∑ i ∈ B \ A, g i) + (∑ i ∈ A ∩ B, g i)) := by ring
      exact h1 S₁ S₂ _
    rw [hadd_eq]
    have heq := congrFun hpar_eq ⟨e, he⟩
    dsimp only [parityVec] at heq
    rw [heq]
    have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
    exact h2 _
  -- Mod-2 edge set `E_M`: edges appearing an odd number of times across `Q_i`, `i ∈ J`.
  let E_M : Finset (Sym2 V) :=
    Finset.univ.filter fun e ↦ (∑ i ∈ J, (((Q i).edges.count e : ℕ) : ZMod 2)) = 1
  -- Property 1: Every `e ∈ E_M` is an edge of `H = G - F`.
  have hEM_in_H : ∀ e ∈ E_M, e ∈ H.edgeSet := by
    intro e he
    simp only [E_M, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have he_notF : e ∉ (F : Set (Sym2 V)) := by
      intro hmem
      have h0 := hJ_even e hmem
      rw [h0] at he
      exact zero_ne_one he
    have he_in_some : ∃ i ∈ J, e ∈ (Q i).edges := by
      by_contra hnone
      push Not at hnone
      have h0 : (∑ i ∈ J, (((Q i).edges.count e : ℕ) : ZMod 2)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [List.count_eq_zero.mpr (hnone i hi)]
        simp
      rw [h0] at he
      exact zero_ne_one he
    rcases he_in_some with ⟨i, _, hi⟩
    have heG : e ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet (Q i) hi
    cases e using Sym2.ind with
    | _ u v =>
      have hadjG : G.Adj u v := G.mem_edgeSet.mp heG
      exact H.mem_edgeSet.mpr (SimpleGraph.deleteEdges_adj.mpr ⟨hadjG, he_notF⟩)
  -- Property 2: `E_M.card ≤ J.card * D`.
  have hEM_card : E_M.card ≤ J.card * D := by
    have hsub : E_M ⊆ J.biUnion fun i ↦ (Q i).edges.toFinset := by
      intro e he
      simp only [E_M, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hex : ∃ i ∈ J, e ∈ (Q i).edges := by
        by_contra hnone
        push Not at hnone
        have h0 : (∑ i ∈ J, (((Q i).edges.count e : ℕ) : ZMod 2)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [List.count_eq_zero.mpr (hnone i hi)]; simp
        rw [h0] at he
        exact zero_ne_one he
      rcases hex with ⟨i, hi, hmem⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, List.mem_toFinset.mpr hmem⟩
    calc E_M.card
        ≤ (J.biUnion fun i ↦ (Q i).edges.toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ J, ((Q i).edges.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ J, (Q i).length := by
          apply Finset.sum_le_sum
          intro i _
          exact (List.toFinset_card_le _).trans (by rw [SimpleGraph.Walk.length_edges])
      _ ≤ ∑ _i ∈ J, D := Finset.sum_le_sum fun i _ ↦ hQ_len i
      _ = J.card * D := by simp [Finset.sum_const]
  -- Property 3: For every `k ∈ J` and `r ∈ Fin (D + 1)`, the BFS ball of radius `k*(D+1)+r`
  -- has odd crossing parity in `E_M`, hence contains an edge of `E_M` crossing that exact layer.
  let ball : ℕ → Finset V := fun R ↦ Finset.univ.filter fun u ↦ H.edist s u ≤ (R : ℕ∞)
  have hcross_nonempty : ∀ (k : Fin (f + 1)), k ∈ J → ∀ r : Fin (D + 1),
      ∃ e ∈ E_M, crossesCut (ball (k.val * (D + 1) + r.val)) e = 1 := by
    intro k hk r
    let R : ℕ := k.val * (D + 1) + r.val
    let S : Finset V := ball R
    have hsum_odd :
        ∑ e ∈ E_M, crossesCut S e = 1 := by
      have h1 :
          ∑ e ∈ E_M, crossesCut S e =
            ∑ e : Sym2 V, (∑ i ∈ J, (((Q i).edges.count e : ℕ) : ZMod 2)) * crossesCut S e := by
        rw [← Finset.sum_subset (Finset.subset_univ E_M)]
        · apply Finset.sum_congr rfl
          intro e he
          simp only [E_M, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [he, one_mul]
        · intro e _ hne
          simp only [E_M, Finset.mem_filter, Finset.mem_univ, true_and] at hne
          have h0 : (∑ i ∈ J, (((Q i).edges.count e : ℕ) : ZMod 2)) = 0 := by
            generalize (∑ i ∈ J, (((Q i).edges.count e : ℕ) : ZMod 2)) = z at hne ⊢
            fin_cases z
            · rfl
            · exact absurd rfl hne
          rw [h0, zero_mul]
      rw [h1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i ∈ J,
          ∑ e : Sym2 V, (((Q i).edges.count e : ℕ) : ZMod 2) * crossesCut S e =
            if i = k then (1 : ZMod 2) else 0 := by
        intro i _
        rw [← list_sum_map_eq_sum_count (Q i).edges (crossesCut S), walk_crossesCut_sum S (Q i)]
        have hxi : x i.val ∈ S ↔ i.val ≤ k.val := by
          simp only [S, ball, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hx_edist i.val (le_of_lt i.isLt)]
          norm_cast
          have hrlt : r.val < D + 1 := r.isLt
          constructor
          · intro hle
            by_contra hgt
            have : k.val + 1 ≤ i.val := by omega
            have := Nat.mul_le_mul_right (D + 1) this
            have : (k.val + 1) * (D + 1) = k.val * (D + 1) + (D + 1) := by ring
            omega
          · intro hle
            have := Nat.mul_le_mul_right (D + 1) hle
            omega
        have hxi1 : x (i.val + 1) ∈ S ↔ i.val + 1 ≤ k.val := by
          simp only [S, ball, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hx_edist (i.val + 1) i.isLt]
          norm_cast
          have hrlt : r.val < D + 1 := r.isLt
          constructor
          · intro hle
            by_contra hgt
            have : k.val + 1 ≤ i.val + 1 := by omega
            have := Nat.mul_le_mul_right (D + 1) this
            have : (k.val + 1) * (D + 1) = k.val * (D + 1) + (D + 1) := by ring
            omega
          · intro hle
            have := Nat.mul_le_mul_right (D + 1) hle
            omega
        by_cases hik : i = k
        · subst hik
          have h1' : x i.val ∈ S := hxi.mpr le_rfl
          have h2' : x (i.val + 1) ∉ S := by rw [hxi1]; omega
          simp [h1', h2']
        · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1' : x i.val ∈ S := hxi.mpr (le_of_lt hlt)
            have h2' : x (i.val + 1) ∈ S := hxi1.mpr hlt
            simp only [h1', h2', hik, ↓reduceIte]
            decide
          · have h1' : x i.val ∉ S := by rw [hxi]; omega
            have h2' : x (i.val + 1) ∉ S := by rw [hxi1]; omega
            simp [h1', h2', hik]
      rw [Finset.sum_congr rfl hterm]
      simp [hk]
    by_contra hnone
    push Not at hnone
    have h0 : ∑ e ∈ E_M, crossesCut S e = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have hne := hnone e he
      generalize crossesCut S e = z at hne ⊢
      fin_cases z
      · rfl
      · exact absurd rfl hne
    rw [h0] at hsum_odd
    exact zero_ne_one hsum_odd
  -- Choose one crossing edge `edgeOf (k, r) ∈ E_M` for each `(k, r) ∈ J × Fin (D + 1)`.
  have hex_edge : ∀ p : {k // k ∈ J} × Fin (D + 1),
      ∃ e ∈ E_M, crossesCut (ball (p.1.1.val * (D + 1) + p.2.val)) e = 1 :=
    fun p ↦ hcross_nonempty p.1.1 p.1.2 p.2
  choose edgeOf hedge_mem hedge_cross using hex_edge
  -- Every crossing edge of `ball R` inside `H` has minimum endpoint distance exactly `R`.
  have hedge_layer : ∀ {e : Sym2 V} {R : ℕ}, e ∈ H.edgeSet → crossesCut (ball R) e = 1 →
      Sym2.lift ⟨fun a b ↦ min (H.edist s a) (H.edist s b), fun _ _ ↦ min_comm _ _⟩ e =
        (R : ℕ∞) := by
    intro e R heH hcr
    cases e using Sym2.ind with
    | _ a b =>
      have hadj : H.Adj a b := H.mem_edgeSet.mp heH
      rw [crossesCut_mk] at hcr
      change min (H.edist s a) (H.edist s b) = (R : ℕ∞)
      have ha_step : H.edist s b ≤ H.edist s a + 1 := by
        rw [H.edist_comm (u := s) (v := b), H.edist_comm (u := s) (v := a)]
        exact hadj.symm.edist_le_edist_add_one s
      have hb_step : H.edist s a ≤ H.edist s b + 1 := by
        rw [H.edist_comm (u := s) (v := a), H.edist_comm (u := s) (v := b)]
        exact hadj.edist_le_edist_add_one s
      by_cases ha : a ∈ ball R <;> by_cases hb : b ∈ ball R
      · simp only [ha, hb, ↓reduceIte] at hcr
        exact absurd hcr (by decide)
      · simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha hb
        have hmin : min (H.edist s a) (H.edist s b) = H.edist s a :=
          min_eq_left (le_trans ha (le_of_lt hb))
        rw [hmin]
        apply le_antisymm ha
        have hb_ge : ((R + 1 : ℕ) : ℕ∞) ≤ H.edist s b := by
          cases hdb : H.edist s b with
          | top => exact le_top
          | coe db =>
            rw [hdb] at hb
            exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hb : R < db)
        have hle : ((R + 1 : ℕ) : ℕ∞) ≤ H.edist s a + 1 := hb_ge.trans ha_step
        have hR1 : ((R + 1 : ℕ) : ℕ∞) = (R : ℕ∞) + 1 := by simp
        rw [hR1] at hle
        exact WithTop.le_of_add_le_add_right WithTop.one_ne_top hle
      · simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha hb
        have hmin : min (H.edist s a) (H.edist s b) = H.edist s b :=
          min_eq_right (le_trans hb (le_of_lt ha))
        rw [hmin]
        apply le_antisymm hb
        have ha_ge : ((R + 1 : ℕ) : ℕ∞) ≤ H.edist s a := by
          cases hda : H.edist s a with
          | top => exact le_top
          | coe da =>
            rw [hda] at ha
            exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast ha : R < da)
        have hle : ((R + 1 : ℕ) : ℕ∞) ≤ H.edist s b + 1 := ha_ge.trans hb_step
        have hR1 : ((R + 1 : ℕ) : ℕ∞) = (R : ℕ∞) + 1 := by simp
        rw [hR1] at hle
        exact WithTop.le_of_add_le_add_right WithTop.one_ne_top hle
      · simp only [ha, hb, ↓reduceIte, add_zero] at hcr
        exact absurd hcr (by decide)
  -- Injectivity of `edgeOf` yields `J.card * (D + 1) ≤ E_M.card ≤ J.card * D`, contradiction!
  have hinj : Function.Injective edgeOf := by
    intro p₁ p₂ heq
    have hL1 := hedge_layer (hEM_in_H _ (hedge_mem p₁)) (hedge_cross p₁)
    have hL2 := hedge_layer (hEM_in_H _ (hedge_mem p₂)) (hedge_cross p₂)
    rw [heq] at hL1
    have hR : p₁.1.1.val * (D + 1) + p₁.2.val = p₂.1.1.val * (D + 1) + p₂.2.val := by
      exact_mod_cast (hL1.symm.trans hL2)
    have hR' : (D + 1) * p₁.1.1.val + p₁.2.val = (D + 1) * p₂.1.1.val + p₂.2.val := by
      linarith [mul_comm p₁.1.1.val (D + 1), mul_comm p₂.1.1.val (D + 1)]
    have hdiv := congrArg (· / (D + 1)) hR'
    have hmod := congrArg (· % (D + 1)) hR'
    have hd_pos : 0 < D + 1 := Nat.succ_pos D
    rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt p₁.2.isLt, add_zero,
      Nat.mul_add_div hd_pos, Nat.div_eq_of_lt p₂.2.isLt, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.isLt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.isLt] at hmod
    exact Prod.ext (Subtype.ext (Fin.ext hdiv)) (Fin.ext hmod)
  have hlower : J.card * (D + 1) ≤ E_M.card := by
    have himg : (Finset.univ.image edgeOf) ⊆ E_M := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
      exact hedge_mem p
    have hcard_img : (Finset.univ.image edgeOf).card = J.card * (D + 1) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_fin]
    rw [← hcard_img]
    exact Finset.card_le_card himg
  have hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr hJ_nonempty
  have : J.card * (D + 1) = J.card * D + J.card := by ring
  omega

/-! ### Corollary 3 (`cor:bounded-diam-exact`, `main.tex:384-393`) -/

/-- Exact distance sensitivity oracle query for an undirected unweighted graph `G` under edge
failures `F : Finset (Sym2 V)`: takes the minimum of leaf distances `(G - A').edist s t` over
all leaves `A' ∈ queryForest F forest`. -/
noncomputable def undirDsoQuery {V : Type*} [DecidableEq V] {K α h : ℕ}
    (G : SimpleGraph V) (forest : Fin K → SamplingTree α (Finset (Sym2 V)) h)
    (F : Finset (Sym2 V)) (s t : V) : ℕ∞ :=
  (queryForest F forest).inf fun A' ↦ (G.deleteEdges (A' : Set (Sym2 V))).edist s t

/-- Deterministic overestimate property of `undirDsoQuery`. -/
theorem undirDsoQuery_ge_edist {V : Type*} [DecidableEq V] {K α h : ℕ}
    (G : SimpleGraph V) (forest : Fin K → SamplingTree α (Finset (Sym2 V)) h)
    (F : Finset (Sym2 V)) (s t : V) :
    (G.deleteEdges (F : Set (Sym2 V))).edist s t ≤ undirDsoQuery G forest F s t := by
  unfold undirDsoQuery
  refine Finset.le_inf fun A' hA' ↦ ?_
  have hsub : (F : Set (Sym2 V)) ⊆ (A' : Set (Sym2 V)) :=
    Finset.coe_subset.mpr (queryForest_avoids_failures F forest hA')
  exact SimpleGraph.edist_anti (SimpleGraph.deleteEdges_anti hsub)

/-- Finite-sample w.h.p. exactness of `undirDsoQuery` for an undirected unweighted graph of
diameter at most `D` under up to `f` edge failures (`L = (f + 1) * D + f`). -/
theorem undirDso_whp_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {D f : ℕ} {c' : ℝ}
    (hn : 2 ≤ Fintype.card V) (hD : ∀ u v : V, G.edist u v ≤ D)
    (hD_pos : 1 ≤ D) (hf : 1 ≤ f) (hc' : 0 ≤ c') :
    let L := (f + 1) * D + f
    let c := 4 * (c' + 5)
    1 - (Fintype.card V : ℝ) ^ (-c') ≤
      ((sampleForest (rpcNumTrees c (Fintype.card V) L f) (rpcAlpha L f) (rpcProb L f)
          (Finset.univ : Finset (Sym2 V)) (rpcHeight L f)).toOuterMeasure
        {forest | ∀ F : Finset (Sym2 V), F.card ≤ f → ∀ s t : V,
          undirDsoQuery G forest F s t =
            (G.deleteEdges (F : Set (Sym2 V))).edist s t}).toReal := by
  classical
  intro L c
  have hL2 : 2 ≤ L := by
    dsimp only [L]
    nlinarith
  let hasPath : V → V → Finset (Sym2 V) → Prop :=
    fun s t F ↦ (G.deleteEdges (F : Set (Sym2 V))).Reachable s t
  have hexWalk : ∀ s t F, F.card ≤ f → hasPath s t F →
      ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk s t,
        (G.deleteEdges (F : Set (Sym2 V))).edist s t = p.length ∧ p.length ≤ L := by
    intro s t F hFf hr
    have hbound := afek_edge_deletion_dist_le G D hD F hr
    have hfin : (G.deleteEdges (F : Set (Sym2 V))).edist s t ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr hr
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hfin
    refine ⟨p, hp.symm, ?_⟩
    have hle : (p.length : ℕ∞) ≤ (((F.card + 1) * D + F.card : ℕ) : ℕ∞) := hp ▸ hbound
    have hnat : p.length ≤ (F.card + 1) * D + F.card := by exact_mod_cast hle
    dsimp only [L]
    nlinarith
  let wit : V → V → Finset (Sym2 V) → Finset (Sym2 V) :=
    fun s t F ↦
      if h : F.card ≤ f ∧ hasPath s t F then
        (hexWalk s t F h.1 h.2).choose.edges.toFinset
      else ∅
  have hU_bound : (Fintype.card (Sym2 V) + 1 : ℝ) ^ f ≤ (Fintype.card V : ℝ) ^ (3 * f) := by
    have hn_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hcard_sym : Fintype.card (Sym2 V) ≤ Fintype.card V * Fintype.card V := by
      rw [Sym2.card, Nat.choose_two_right]
      have h2 : (Fintype.card V + 1) * Fintype.card V ≤ 2 * (Fintype.card V * Fintype.card V) := by
        have : 1 ≤ Fintype.card V := by omega
        nlinarith
      simp only [Nat.add_sub_cancel]
      omega
    have hbase : (Fintype.card (Sym2 V) + 1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      have hsymr : (Fintype.card (Sym2 V) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have : (Fintype.card (Sym2 V) : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
          exact_mod_cast hcard_sym
        linarith only [this, sq (Fintype.card V : ℝ)]
      have hcube : (Fintype.card V : ℝ) ^ 3 = (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
        ring
      have hsq : (4 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc (Fintype.card (Sym2 V) + 1 : ℝ) ^ f
        ≤ ((Fintype.card V : ℝ) ^ 3) ^ f := pow_le_pow_left₀ (by positivity) hbase f
      _ = (Fintype.card V : ℝ) ^ (3 * f) := by rw [← pow_mul]
  -- Apply the generic union bound on `U = Sym2 V` with `M = L`, `β = 1 / 4`.
  have hcore :
      1 - (Fintype.card V : ℝ) ^ (-c') ≤
        ((sampleForest (rpcNumTrees c (Fintype.card V) L f) (rpcAlpha L f) (rpcProb L f)
            (Finset.univ : Finset (Sym2 V)) (rpcHeight L f)).toOuterMeasure
          {forest | ∀ F : Finset (Sym2 V), F.card ≤ f → ∀ s t : V, hasPath s t F →
            ∃ A' ∈ queryForest F forest, Disjoint (wit s t F) A'}).toReal := by
    let n := Fintype.card V
    let K := rpcNumTrees c n L f
    let α := rpcAlpha L f
    let h := rpcHeight L f
    let p := rpcProb L f
    let μ := sampleForest K α p (Finset.univ : Finset (Sym2 V)) h
    let goodEvent : Set (Fin K → SamplingTree α (Finset (Sym2 V)) h) :=
      {forest | ∀ F : Finset (Sym2 V), F.card ≤ f → ∀ s t : V, hasPath s t F →
        ∃ A' ∈ queryForest F forest, Disjoint (wit s t F) A'}
    suffices hbad : (μ.toOuterMeasure goodEventᶜ).toReal ≤ (n : ℝ) ^ (-c') by
      linarith [toOuterMeasure_toReal_add_compl μ goodEvent]
    let failures : Finset (Finset (Sym2 V)) := Finset.univ.filter fun F ↦ F.card ≤ f
    let triples : Finset ((V × V) × Finset (Sym2 V)) :=
      ((Finset.univ : Finset (V × V)) ×ˢ failures).filter fun q ↦ hasPath q.1.1 q.1.2 q.2
    have hsub :
        goodEventᶜ ⊆ ⋃ q ∈ triples,
          {forest | ∀ A' ∈ queryForest q.2 forest, ¬ Disjoint (wit q.1.1 q.1.2 q.2) A'} := by
      intro forest hnot
      simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists,
        not_and] at hnot
      rcases hnot with ⟨F, hFf, s, t, hp, hmiss⟩
      refine Set.mem_iUnion₂.mpr ⟨((s, t), F), ?_, hmiss⟩
      simp only [triples, failures, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      exact ⟨hFf, hp⟩
    have hmono := (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (μ.toOuterMeasure.mono hsub)).trans (toOuterMeasure_biUnion_toReal_le μ triples _)
    have hsingle : ∀ q ∈ triples,
        (μ.toOuterMeasure
            {forest | ∀ A' ∈ queryForest q.2 forest, ¬ Disjoint (wit q.1.1 q.1.2 q.2) A'}).toReal ≤
          (n : ℝ) ^ (-(c * (1 / 4 : ℝ) * (f : ℝ))) := by
      intro q hq
      simp only [triples, failures, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hq
      rcases hq with ⟨hFf, hpath⟩
      have hspec := (hexWalk q.1.1 q.1.2 q.2 hFf hpath).choose_spec
      have hwit_eq : wit q.1.1 q.1.2 q.2 =
          (hexWalk q.1.1 q.1.2 q.2 hFf hpath).choose.edges.toFinset := by
        dsimp only [wit]
        exact dite_eq_left_of_eq_true (eq_true ⟨hFf, hpath⟩)
      have hwit_card : (wit q.1.1 q.1.2 q.2).card ≤ L := by
        rw [hwit_eq]
        exact (List.toFinset_card_le _).trans
          (by rw [SimpleGraph.Walk.length_edges]; exact hspec.2)
      have hwit_disj : Disjoint q.2 (wit q.1.1 q.1.2 q.2) := by
        rw [hwit_eq, Finset.disjoint_left]
        intro e he hmem
        have hedges := SimpleGraph.Walk.edges_subset_edgeSet
          (hexWalk q.1.1 q.1.2 q.2 hFf hpath).choose (List.mem_toFinset.mp hmem)
        cases e using Sym2.ind with
        | _ u v =>
          have hadj := (G.deleteEdges (q.2 : Set (Sym2 V))).mem_edgeSet.mp hedges
          exact (SimpleGraph.deleteEdges_adj.mp hadj).2 he
      have hmiss := queryForest_miss_single_le K α f h L p (Finset.subset_univ q.2)
        (Finset.subset_univ _) hwit_disj hFf hwit_card
      let prob1 : ℝ := (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L
      have hprob1_ge : (1 / 4 : ℝ) * ((Real.exp 1 - 1) / Real.exp 1) ^ h ≤ prob1 := by
        have hr := rpc_reach_lower_bound (L := L) (f := f) (by omega)
        have hph : (p : ℝ) ^ h = 1 / (L : ℝ) := rpcProb_pow_height (by omega)
        have hsurv : (1 / 4 : ℝ) ≤ (1 - (p : ℝ) ^ h) ^ L := by
          rw [hph]; exact one_sub_inv_pow_ge_quarter hL2
        have hr_nn : 0 ≤ ((Real.exp 1 - 1) / Real.exp 1) ^ h :=
          pow_nonneg (div_nonneg (by linarith [Real.one_lt_exp_iff.mpr one_pos])
            (le_of_lt (Real.exp_pos 1))) h
        calc (1 / 4 : ℝ) * ((Real.exp 1 - 1) / Real.exp 1) ^ h
            = ((Real.exp 1 - 1) / Real.exp 1) ^ h * (1 / 4 : ℝ) := mul_comm _ _
          _ ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L :=
              mul_le_mul hr hsurv (by norm_num) (le_trans hr_nn hr)
      have hprob1_le1 : prob1 ≤ 1 := by
        have hp0 := p.2.1
        have hp1 := p.2.2
        have hpf0 : 0 ≤ (p : ℝ) ^ f := pow_nonneg hp0 f
        have hpf1 : (p : ℝ) ^ f ≤ 1 := pow_le_one₀ hp0 hp1
        have h1pf0 : 0 ≤ 1 - (p : ℝ) ^ f := by linarith
        have h1pf1 : 1 - (p : ℝ) ^ f ≤ 1 := by linarith
        have h1 : (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h ≤ 1 := by
          apply pow_le_one₀
          · linarith [pow_le_one₀ h1pf0 h1pf1 (n := α)]
          · linarith [pow_nonneg h1pf0 α]
        have hph0 : 0 ≤ (p : ℝ) ^ h := pow_nonneg hp0 h
        have hph1 : (p : ℝ) ^ h ≤ 1 := pow_le_one₀ hp0 hp1
        have h2 : (1 - (p : ℝ) ^ h) ^ L ≤ 1 :=
          pow_le_one₀ (by linarith) (by linarith)
        have h2_nn : 0 ≤ (1 - (p : ℝ) ^ h) ^ L :=
          pow_nonneg (by linarith) L
        calc prob1 ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
          _ = 1 := one_mul 1
      exact hmiss.trans (rpc_single_miss_le_rpow (by positivity) (by norm_num) hn
        hprob1_ge hprob1_le1)
    have hcard_triples : (triples.card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) + 3 * (f : ℝ)) := by
      have h1 : triples.card ≤ n ^ 2 * (Fintype.card (Sym2 V) + 1) ^ f := by
        calc triples.card
            ≤ ((Finset.univ : Finset (V × V)) ×ˢ failures).card := Finset.card_filter_le _ _
          _ = n ^ 2 * failures.card := by simp [n, Finset.card_product, sq]
          _ ≤ n ^ 2 * (Fintype.card (Sym2 V) + 1) ^ f :=
              Nat.mul_le_mul_left _ (card_subsets_le_pow f)
      have h1r : (triples.card : ℝ) ≤ (n : ℝ) ^ 2 * (Fintype.card (Sym2 V) + 1 : ℝ) ^ f := by
        exact_mod_cast h1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      calc (triples.card : ℝ)
          ≤ (n : ℝ) ^ 2 * (Fintype.card (Sym2 V) + 1 : ℝ) ^ f := h1r
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (3 * f) :=
            mul_le_mul_of_nonneg_left hU_bound (pow_nonneg (le_of_lt hn_pos) 2)
        _ = (n : ℝ) ^ (2 + 3 * f) := by rw [← pow_add]
        _ = (n : ℝ) ^ ((2 : ℝ) + 3 * (f : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsum_le :
        ∑ q ∈ triples, (μ.toOuterMeasure
            {forest | ∀ A' ∈ queryForest q.2 forest,
              ¬ Disjoint (wit q.1.1 q.1.2 q.2) A'}).toReal ≤
          (triples.card : ℝ) * (n : ℝ) ^ (-(c * (1 / 4 : ℝ) * (f : ℝ))) := by
      calc ∑ q ∈ triples, (μ.toOuterMeasure
              {forest | ∀ A' ∈ queryForest q.2 forest,
                ¬ Disjoint (wit q.1.1 q.1.2 q.2) A'}).toReal
          ≤ ∑ _q ∈ triples, (n : ℝ) ^ (-(c * (1 / 4 : ℝ) * (f : ℝ))) :=
            Finset.sum_le_sum hsingle
        _ = (triples.card : ℝ) * (n : ℝ) ^ (-(c * (1 / 4 : ℝ) * (f : ℝ))) := by
            simp [Finset.sum_const]
    refine hmono.trans (hsum_le.trans ?_)
    have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    calc (triples.card : ℝ) * (n : ℝ) ^ (-(c * (1 / 4 : ℝ) * (f : ℝ)))
        ≤ (n : ℝ) ^ ((2 : ℝ) + 3 * (f : ℝ)) * (n : ℝ) ^ (-(c * (1 / 4 : ℝ) * (f : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_triples (Real.rpow_nonneg (le_of_lt hn_pos) _)
      _ = (n : ℝ) ^ (((2 : ℝ) + 3 * (f : ℝ)) + -(c * (1 / 4 : ℝ) * (f : ℝ))) :=
          (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ (-c') :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [c]; nlinarith)
  -- Upgrade coverage of witness walks to exact equality `undirDsoQuery = (G - F).edist`.
  refine hcore.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((sampleForest _ _ _ _ _).toOuterMeasure.mono ?_))
  intro forest hfor F hFf s t
  by_cases hreach : (G.deleteEdges (F : Set (Sym2 V))).Reachable s t
  · rcases hfor F hFf s t hreach with ⟨A', hA', hdisj⟩
    have hwit_eq : wit s t F = (hexWalk s t F hFf hreach).choose.edges.toFinset := by
      dsimp only [wit]
      exact dite_eq_left_of_eq_true (eq_true ⟨hFf, hreach⟩)
    rw [hwit_eq] at hdisj
    let p := (hexWalk s t F hFf hreach).choose
    have hp_len : (G.deleteEdges (F : Set (Sym2 V))).edist s t = p.length :=
      (hexWalk s t F hFf hreach).choose_spec.1
    -- Lift `p` from `G - F` into `G - A'` since all edges of `p` are disjoint from `A'`.
    have hp_in_A' : ∀ e, e ∈ p.edges → e ∈ (G.deleteEdges (A' : Set (Sym2 V))).edgeSet := by
      intro e he
      cases e using Sym2.ind with
      | _ u v =>
        have hG : G.Adj u v :=
          (SimpleGraph.deleteEdges_adj.mp ((G.deleteEdges (F : Set (Sym2 V))).mem_edgeSet.mp
            (SimpleGraph.Walk.edges_subset_edgeSet p he))).1
        have hnot : s(u, v) ∉ (A' : Set (Sym2 V)) :=
          Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr he)
        exact (G.deleteEdges (A' : Set (Sym2 V))).mem_edgeSet.mpr
          (SimpleGraph.deleteEdges_adj.mpr ⟨hG, hnot⟩)
    let p' : (G.deleteEdges (A' : Set (Sym2 V))).Walk s t :=
      p.transfer (G.deleteEdges (A' : Set (Sym2 V))) hp_in_A'
    have hle : undirDsoQuery G forest F s t ≤ (G.deleteEdges (F : Set (Sym2 V))).edist s t := by
      calc undirDsoQuery G forest F s t
          ≤ (G.deleteEdges (A' : Set (Sym2 V))).edist s t := Finset.inf_le hA'
        _ ≤ p'.length := SimpleGraph.edist_le p'
        _ = p.length := by simp [p']
        _ = (G.deleteEdges (F : Set (Sym2 V))).edist s t := hp_len.symm
    exact le_antisymm hle (undirDsoQuery_ge_edist G forest F s t)
  · have htop : (G.deleteEdges (F : Set (Sym2 V))).edist s t = ⊤ :=
      SimpleGraph.edist_eq_top_of_not_reachable hreach
    have hge := undirDsoQuery_ge_edist G forest F s t
    rw [htop] at hge ⊢
    exact top_unique hge

/-- **Corollary 3 (`cor:bounded-diam-exact`, `main.tex:384-393`)**:
For any sequence of undirected unweighted networks on `n t ≥ 2` nodes, `m t` edges, and
diameter `D t` with `D → ∞`, any constant sensitivity `f ≥ 1`, any exponent `ω ≥ 0` (e.g.
the matrix multiplication exponent `ω < 2.371552`), and any high-probability exponent
`c' ≥ 0`, setting `L t = (f + 1) * D t + f` yields a randomized general-hop-length distance
oracle with sensitivity `f` (for edge failures `F ⊆ E`) and `ε = o(1)` such that:
1. Space: `Õ(D ^ (f + o(1)) n ^ 2)`.
2. Query time: `Õ(D ^ o(1))`.
3. Preprocessing time: `Õ(D ^ (f + o(1)) m n)` (with `T_APSP = m * n`) and
   `Õ(D ^ (f + o(1)) n ^ ω)` (with `T_APSP = n ^ ω`).
4. For every concrete graph `G` on `n t` vertices of diameter at most `D t` (`D t ≥ 1`),
   `undirDsoQuery` returns exact distances in `G - F` simultaneously for all `|F| ≤ f` and
   all `s, t' ∈ V` with probability at least `1 - (n t) ^ (-c')`. -/
theorem cor_bounded_diam_exact.{u} {n m D : ℕ → ℕ} {f : ℕ} {ω c' : ℝ}
    (hn : ∀ t, 2 ≤ n t) (hf : 1 ≤ f) (hc' : 0 ≤ c')
    (hD_top : Tendsto (fun t ↦ (D t : ℝ)) atTop atTop) :
    let L : ℕ → ℕ := fun t ↦ (f + 1) * D t + f
    let c := 4 * (c' + 5)
    ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧
      ((fun t ↦ (dsoSpaceBound c (n t) (L t) f : ℝ)) =O[atTop]
        fun t ↦ (D t : ℝ) ^ ((f : ℝ) + ε t) * (n t : ℝ) ^ 2 * Real.log (n t : ℝ)) ∧
      ((fun t ↦ (dsoQueryTimeBound c (n t) (L t) f : ℝ)) =O[atTop]
        fun t ↦ (D t : ℝ) ^ (ε t) * Real.log (n t : ℝ)) ∧
      ((fun t ↦ dsoPreprocTimeBound c (n t) (L t) f ((m t : ℝ) * (n t : ℝ))) =O[atTop]
        fun t ↦ (D t : ℝ) ^ ((f : ℝ) + ε t) * (m t : ℝ) * (n t : ℝ) * Real.log (n t : ℝ)) ∧
      ((fun t ↦ dsoPreprocTimeBound c (n t) (L t) f ((n t : ℝ) ^ ω)) =O[atTop]
        fun t ↦ (D t : ℝ) ^ ((f : ℝ) + ε t) * (n t : ℝ) ^ ω * Real.log (n t : ℝ)) ∧
      (∀ t, 1 ≤ D t → ∀ {V : Type u} [Fintype V] [DecidableEq V],
        Fintype.card V = n t →
        ∀ (G : SimpleGraph V), (∀ u v : V, G.edist u v ≤ D t) →
          1 - (n t : ℝ) ^ (-c') ≤
            ((sampleForest (rpcNumTrees c (n t) (L t) f) (rpcAlpha (L t) f) (rpcProb (L t) f)
                (Finset.univ : Finset (Sym2 V)) (rpcHeight (L t) f)).toOuterMeasure
              {forest | ∀ F : Finset (Sym2 V), F.card ≤ f → ∀ s t' : V,
                undirDsoQuery G forest F s t' =
                  (G.deleteEdges (F : Set (Sym2 V))).edist s t'}).toReal) := by
  intro L c
  have hL_top : Tendsto (fun t ↦ (L t : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ ?_) hD_top
    have : D t ≤ L t := by
      dsimp only [L]
      nlinarith
    exact_mod_cast this
  have hf_o : (fun _ : ℕ ↦ (f : ℝ)) =o[atTop] (fun t ↦ Real.log (L t : ℝ)) := by
    rw [Asymptotics.isLittleO_const_left]
    right
    have hlog := Real.tendsto_log_atTop.comp hL_top
    exact tendsto_norm_atTop_atTop.comp hlog
  -- Use `ε t = rpcSubExp (L t) f` and note `L t ≤ (2 * f + 1) * D t` for `D t ≥ 1`.
  let ε : ℕ → ℝ := fun t ↦ rpcSubExp (L t) f
  have hε_tendsto : Tendsto ε atTop (nhds 0) := tendsto_rpcSubExp hL_top hf_o
  have hL_le_mul_D : ∀ t, 1 ≤ D t → (L t : ℝ) ≤ ((2 * f + 1 : ℕ) : ℝ) * (D t : ℝ) := by
    intro t hDt
    have : L t ≤ (2 * f + 1) * D t := by
      dsimp only [L]
      nlinarith
    exact_mod_cast this
  -- Eventually `0 ≤ ε t ≤ 1`, so `(L t)^(f + ε t) ≤ (2*f + 1)^(f + 1) * (D t)^(f + ε t)`
  -- and `(L t)^(ε t) ≤ (2*f + 1) * (D t)^(ε t)`.
  have hε_ev : ∀ᶠ t in atTop, 0 ≤ ε t ∧ ε t ≤ 1 ∧ 3 ≤ L t ∧ 1 ≤ D t := by
    have h1 : ∀ᶠ t in atTop, ε t ≤ 1 := hε_tendsto.eventually (ge_mem_nhds one_pos)
    have h2 : ∀ᶠ t in atTop, (3 : ℝ) ≤ (L t : ℝ) := hL_top.eventually_ge_atTop 3
    have h3 : ∀ᶠ t in atTop, (1 : ℝ) ≤ (D t : ℝ) := hD_top.eventually_ge_atTop 1
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    have hL3 : 3 ≤ L t := by exact_mod_cast ht2
    have hD1 : 1 ≤ D t := by exact_mod_cast ht3
    exact ⟨rpcSubExp_nonneg hL3, ht1, hL3, hD1⟩
  let C := Real.exp 1 / (Real.exp 1 - 1)
  have hleaf_le_tot : ∀ t, rpcLeafCount c (n t) (L t) f ≤
      rpcTotalSubnetworks c (n t) (L t) f :=
    fun t ↦ rpcLeafCount_le_rpcTotalSubnetworks c (n t) (L t) f
  -- Reusable pointwise bound on `rpcLeafCount c (n t) (L t) f` in terms of `D t`.
  have hleaf_D :
      ∀ᶠ t in atTop,
        (rpcLeafCount c (n t) (L t) f : ℝ) ≤
          (4 * (c * C + 2) * (f : ℝ) * ((2 * f + 1 : ℕ) : ℝ) ^ ((f : ℝ) + 1)) *
            ((D t : ℝ) ^ ((f : ℝ) + ε t) * Real.log (n t : ℝ)) := by
    filter_upwards [hε_ev] with t ⟨hε0, hε1, hL3, hD1⟩
    have hpt := (rpc_pointwise_bounds (c := c) (n := n t) (L := L t) (f := f)
      (by positivity) (hn t) hL3 hf).2.1
    have hleaf_r : (rpcLeafCount c (n t) (L t) f : ℝ) ≤
        (rpcTotalSubnetworks c (n t) (L t) f : ℝ) := by exact_mod_cast hleaf_le_tot t
    have hD_pos : (0 : ℝ) < (D t : ℝ) := by exact_mod_cast (by omega : 0 < D t)
    have hf2_ge1 : (1 : ℝ) ≤ ((2 * f + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * f + 1)
    have hLpow :
        (L t : ℝ) ^ ((f : ℝ) + ε t) ≤
          ((2 * f + 1 : ℕ) : ℝ) ^ ((f : ℝ) + 1) * (D t : ℝ) ^ ((f : ℝ) + ε t) := by
      calc (L t : ℝ) ^ ((f : ℝ) + ε t)
          ≤ (((2 * f + 1 : ℕ) : ℝ) * (D t : ℝ)) ^ ((f : ℝ) + ε t) :=
            Real.rpow_le_rpow (by positivity) (hL_le_mul_D t hD1) (by linarith)
        _ = ((2 * f + 1 : ℕ) : ℝ) ^ ((f : ℝ) + ε t) * (D t : ℝ) ^ ((f : ℝ) + ε t) :=
            Real.mul_rpow (by positivity) (le_of_lt hD_pos)
        _ ≤ ((2 * f + 1 : ℕ) : ℝ) ^ ((f : ℝ) + 1) * (D t : ℝ) ^ ((f : ℝ) + ε t) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hf2_ge1 (by linarith))
              (Real.rpow_nonneg (le_of_lt hD_pos) _)
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hcoef : 0 ≤ 4 * (c * C + 2) * (f : ℝ) := by
      have : 0 < C := div_pos (Real.exp_pos 1) (by linarith [Real.one_lt_exp_iff.mpr one_pos])
      positivity
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow hcoef) hlog
    have h2 := hleaf_r.trans hpt
    linarith only [h1, h2]
  refine ⟨ε, hε_tendsto, ?_, ?_, ?_, ?_, ?_⟩
  · -- Space BigO
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c * C + 2) * (f : ℝ) * ((2 * f + 1 : ℕ) : ℝ) ^ ((f : ℝ) + 1), ?_⟩
    filter_upwards [hleaf_D, hε_ev] with t ht ⟨_, _, _, _⟩
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hDp : 0 ≤ (D t : ℝ) ^ ((f : ℝ) + ε t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hcast : (dsoSpaceBound c (n t) (L t) f : ℝ) =
        (rpcLeafCount c (n t) (L t) f : ℝ) * (n t : ℝ) ^ 2 := by simp [dsoSpaceBound]
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_right ht (sq_nonneg (n t : ℝ))
    linarith only [h1]
  · -- Query time BigO
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 * (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2) * ((2 * f + 1 : ℕ) : ℝ), ?_⟩
    filter_upwards [hε_ev] with t ⟨hε0, hε1, hL3, hD1⟩
    have hpt := rpc_pointwise_bounds (c := c) (n := n t) (L := L t) (f := f)
      (by positivity) (hn t) hL3 hf
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hD_pos : (0 : ℝ) < (D t : ℝ) := by exact_mod_cast (by omega : 0 < D t)
    have hDp : 0 ≤ (D t : ℝ) ^ (ε t) := Real.rpow_nonneg (le_of_lt hD_pos) _
    have hf2_ge1 : (1 : ℝ) ≤ ((2 * f + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * f + 1)
    have hLpow : (L t : ℝ) ^ (ε t) ≤ ((2 * f + 1 : ℕ) : ℝ) * (D t : ℝ) ^ (ε t) := by
      calc (L t : ℝ) ^ (ε t)
          ≤ (((2 * f + 1 : ℕ) : ℝ) * (D t : ℝ)) ^ (ε t) :=
            Real.rpow_le_rpow (by positivity) (hL_le_mul_D t hD1) hε0
        _ = ((2 * f + 1 : ℕ) : ℝ) ^ (ε t) * (D t : ℝ) ^ (ε t) :=
            Real.mul_rpow (by positivity) (le_of_lt hD_pos)
        _ ≤ ((2 * f + 1 : ℕ) : ℝ) ^ (1 : ℝ) * (D t : ℝ) ^ (ε t) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hf2_ge1 hε1) hDp
        _ = ((2 * f + 1 : ℕ) : ℝ) * (D t : ℝ) ^ (ε t) := by rw [Real.rpow_one]
    have hf_le_f52 : (f : ℝ) ≤ (f : ℝ) ^ ((5 : ℝ) / 2) := by
      have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
    have hcoef_nn : 0 ≤ c * C + 2 := by
      have : 0 < C := div_pos (Real.exp_pos 1) (by linarith [Real.one_lt_exp_iff.mpr one_pos])
      positivity
    have hLp_nn : 0 ≤ (L t : ℝ) ^ (ε t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hfp_nn : 0 ≤ (f : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hq_sum : (dsoQueryTimeBound c (n t) (L t) f : ℝ) ≤
        3 * (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2) * (L t : ℝ) ^ (ε t) * Real.log (n t : ℝ) := by
      have hcast : (dsoQueryTimeBound c (n t) (L t) f : ℝ) =
          (rpcQueryTimeBound c (n t) (L t) f : ℝ) + (rpcNumTrees c (n t) (L t) f : ℝ) := by
        simp [dsoQueryTimeBound]
      rw [hcast]
      have hK_le : (rpcNumTrees c (n t) (L t) f : ℝ) ≤
          (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2) * (L t : ℝ) ^ (ε t) * Real.log (n t : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hf_le_f52 hcoef_nn
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hLp_nn hlog)
        linarith only [hpt.1, h2]
      linarith only [hpt.2.2, hK_le]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (mul_nonneg hDp hlog)]
    have hfin := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLpow
        (by positivity : 0 ≤ 3 * (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2)))
      hlog
    linarith only [hq_sum, hfin]
  · -- Preprocessing time with m * n
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c * C + 2) * (f : ℝ) * ((2 * f + 1 : ℕ) : ℝ) ^ ((f : ℝ) + 1), ?_⟩
    filter_upwards [hleaf_D, hε_ev] with t ht ⟨_, _, _, _⟩
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hDp : 0 ≤ (D t : ℝ) ^ ((f : ℝ) + ε t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmn : 0 ≤ (m t : ℝ) * (n t : ℝ) := by positivity
    dsimp only [dsoPreprocTimeBound]
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hmn),
      Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right ht hmn
    linarith only [h1]
  · -- Preprocessing time with n ^ ω
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c * C + 2) * (f : ℝ) * ((2 * f + 1 : ℕ) : ℝ) ^ ((f : ℝ) + 1), ?_⟩
    filter_upwards [hleaf_D, hε_ev] with t ht ⟨_, _, _, _⟩
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hDp : 0 ≤ (D t : ℝ) ^ ((f : ℝ) + ε t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnw : 0 ≤ (n t : ℝ) ^ ω := Real.rpow_nonneg (Nat.cast_nonneg _) _
    dsimp only [dsoPreprocTimeBound]
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnw),
      Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right ht hnw
    linarith only [h1]
  · -- Concrete graph w.h.p. exactness
    intro t hDt V _ _ hcard G hG
    have hex := undirDso_whp_exact G (by rw [hcard]; exact hn t) hG hDt hf hc'
    rw [hcard] at hex
    exact hex

end Papers.arxiv_2412_17776

end
