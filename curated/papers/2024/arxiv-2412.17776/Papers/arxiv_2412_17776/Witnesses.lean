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

public import Papers.arxiv_2412_17776.DistanceSensitivity
public import Papers.arxiv_2412_17776.MotifOracles

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2412.17776`)

This module provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses for the
main structures, predicates, finite-sample theorems, and asymptotic headline theorems (Theorems 1–5
and Corollary 3) formalized for Bilò, Choudhary, Cohen, Friedrich, and Schirneck
(`arXiv:2412.17776`).

## Main definitions

* `Papers.arxiv_2412_17776.witnessWeightedNet`: a 4-vertex directed network with real edge
  weights (`1` on `i → i + 1` and `3` on chords `0 → 2`, `1 → 3`).
* `Papers.arxiv_2412_17776.witnessCycle4`: the 4-cycle `C₄` on `Fin 4` of diameter `2`.
* `Papers.arxiv_2412_17776.witnessDigraph4`: the 4-vertex transitive tournament on `Fin 4`.

## Main results

* `Papers.arxiv_2412_17776.witness_thm_stand_alone_trees`: joint non-vacuity of Theorem 1 on a
  strictly growing `(n, L, f)` family with `f t = t + 1 → ∞` and `f = o(log L)`, plus concrete
  `witnessWeightedNet` instantiation.
* `Papers.arxiv_2412_17776.witness_thm_short_distance_exact`: joint non-vacuity of Theorem 2 on
  `witnessWeightedNet` under a nontrivial failing edge `{(1, 2)}`.
* `Papers.arxiv_2412_17776.witness_cor_bounded_diam_exact`: joint non-vacuity of Corollary 3 and
  `afek_edge_deletion_dist_le` on `witnessCycle4` under edge failure `{s(0, 1)}`.
* `Papers.arxiv_2412_17776.witness_thm_k_path`: joint non-vacuity of Theorem 4 on strictly
  growing `(n, k, f)` and concrete 4-vertex directed and undirected 3-path instances.
* `Papers.arxiv_2412_17776.witness_thm_k_clique`: joint non-vacuity of Theorem 5 on strictly
  growing `(n, k, f)` and a concrete 3-clique in `K₄ - {s(0, 3)}`.
-/

public section

namespace Papers.arxiv_2412_17776

open scoped ENNReal unitInterval Asymptotics
open Cslib.Algorithms.ShortestPaths Cslib.Probability.PMF Filter

/-! ### Concrete 4-vertex graph witnesses -/

/-- A 4-vertex directed network with positive real edge weights: unit-weight path `0 → 1 → 2 → 3`
plus weight-`3` bypass chords `0 → 2` and `1 → 3`. -/
def witnessWeightedNet : Matrix (Fin 4) (Fin 4) (MinTropical (WithTop ℝ)) :=
  fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then
      MinTropical.trop (1 : WithTop ℝ)
    else if (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) then
      MinTropical.trop (3 : WithTop ℝ)
    else 0

/-- Every entry of `witnessWeightedNet` is `≥ 1` in tropical ordering (nonnegative real or `+∞`). -/
theorem witnessWeightedNet_ge_one (u v : Fin 4) :
    (1 : MinTropical (WithTop ℝ)) ≤ witnessWeightedNet u v := by
  unfold witnessWeightedNet
  split_ifs
  · rw [← MinTropical.untrop_le_iff]
    change (0 : WithTop ℝ) ≤ (1 : WithTop ℝ)
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1)
  · rw [← MinTropical.untrop_le_iff]
    change (0 : WithTop ℝ) ≤ (3 : WithTop ℝ)
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 3)
  · rw [← MinTropical.untrop_le_iff]
    exact le_top

/-- `witnessWeightedNet` has no negative-weight cycles. -/
theorem noNegCycle_witnessWeightedNet : NoNegCycle witnessWeightedNet := by
  have hall : ∀ (i : Fin 4) (l : List (Fin 4)),
      (1 : MinTropical (WithTop ℝ)) ≤ walkWeight witnessWeightedNet i l := by
    intro i l
    induction l generalizing i with
    | nil => exact le_rfl
    | cons v l ih =>
      simp only [walkWeight_cons]
      calc (1 : MinTropical (WithTop ℝ))
          = 1 * 1 := (mul_one 1).symm
        _ ≤ witnessWeightedNet i v * walkWeight witnessWeightedNet v l :=
            mul_le_mul' (witnessWeightedNet_ge_one i v) (ih v)
  intro i l _
  exact hall i l

/-- Under the failing edge `F = {(1, 2)}`, the 2-hop bypass `[2, 3]` (`0 → 2 → 3`) avoids `F`
and has finite tropical weight `4`. -/
theorem witnessWeightedNet_bypass_valid :
    let F : Finset (Fin 4 ⊕ (Fin 4 × Fin 4)) := {Sum.inr (1, 2)}
    ([2, 3] : List (Fin 4)).getLastD 0 = 3 ∧
    ([2, 3] : List (Fin 4)).length ≤ 2 ∧
    Disjoint (walkElements (0 : Fin 4) [2, 3]) F ∧
    walkWeight witnessWeightedNet (0 : Fin 4) [2, 3] = MinTropical.trop (4 : WithTop ℝ) := by
  refine ⟨rfl, le_rfl, ?_, ?_⟩
  · decide
  · have h02 : witnessWeightedNet 0 2 = MinTropical.trop (3 : WithTop ℝ) := by
      simp [witnessWeightedNet]
    have h23 : witnessWeightedNet 2 3 = MinTropical.trop (1 : WithTop ℝ) := by
      simp [witnessWeightedNet]
    rw [walkWeight_cons, walkWeight_cons, walkWeight_nil, mul_one, h02, h23, ← MinTropical.trop_add]
    congr 1
    exact_mod_cast (by norm_num : (3 : ℝ) + 1 = 4)

/-- The 4-cycle `C₄` on `Fin 4`: edges `0-1`, `1-2`, `2-3`, `3-0`. -/
def witnessCycle4 : SimpleGraph (Fin 4) where
  Adj u v := (u - v = 1) ∨ (v - u = 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- The 4-cycle `C₄` has diameter at most `2`. -/
theorem witnessCycle4_diam_le_two (u v : Fin 4) : witnessCycle4.edist u v ≤ 2 := by
  have hadj : ∀ a b : Fin 4, (a - b = 1 ∨ b - a = 1) → witnessCycle4.Adj a b := fun _ _ h ↦ h
  have h1 : ∀ {a b : Fin 4}, witnessCycle4.Adj a b → witnessCycle4.edist a b ≤ 2 := fun h ↦ by
    refine (SimpleGraph.edist_le (SimpleGraph.Walk.cons h .nil)).trans ?_
    exact_mod_cast (by simp : (SimpleGraph.Walk.cons h .nil).length ≤ 2)
  have h2 : ∀ {a b c : Fin 4}, witnessCycle4.Adj a b → witnessCycle4.Adj b c →
      witnessCycle4.edist a c ≤ 2 := fun hab hbc ↦ by
    refine (SimpleGraph.edist_le (SimpleGraph.Walk.cons hab
      (SimpleGraph.Walk.cons hbc .nil))).trans ?_
    exact_mod_cast
      (by simp : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc .nil)).length ≤ 2)
  fin_cases u <;> fin_cases v
  all_goals first
    | (rw [SimpleGraph.edist_self]; exact bot_le)
    | exact h1 (hadj _ _ (by decide))
    | exact h2 (hadj _ (1 : Fin 4) (by decide)) (hadj (1 : Fin 4) _ (by decide))
    | exact h2 (hadj _ (0 : Fin 4) (by decide)) (hadj (0 : Fin 4) _ (by decide))

/-- After deleting edge `s(0, 1)` from `C₄`, vertices `0` and `1` remain connected via `0-3-2-1`,
satisfying the Afek et al. diameter bound `(1 + 1) * 2 + 1 = 5`. -/
theorem witnessCycle4_afek_example :
    let F : Finset (Sym2 (Fin 4)) := {s(0, 1)}
    (witnessCycle4.deleteEdges (F : Set (Sym2 (Fin 4)))).Reachable 0 1 ∧
    (witnessCycle4.deleteEdges (F : Set (Sym2 (Fin 4)))).edist 0 1 ≤ 5 := by
  intro F
  have hreach : (witnessCycle4.deleteEdges (F : Set (Sym2 (Fin 4)))).Reachable 0 1 := by
    refine ⟨SimpleGraph.Walk.cons (u := (0 : Fin 4)) (v := (3 : Fin 4)) ?_
      (SimpleGraph.Walk.cons (u := (3 : Fin 4)) (v := (2 : Fin 4)) ?_
        (SimpleGraph.Walk.cons (u := (2 : Fin 4)) (v := (1 : Fin 4)) ?_ .nil))⟩
    · refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inl (by decide), ?_⟩
      simp [F]
    · refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inl (by decide), ?_⟩
      simp [F]
    · refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inl (by decide), ?_⟩
      simp [F]
  have hbd := afek_edge_deletion_dist_le witnessCycle4 2 witnessCycle4_diam_le_two F hreach
  have hcard : F.card = 1 := Finset.card_singleton _
  rw [hcard] at hbd
  exact ⟨hreach, hbd⟩

/-- The 4-vertex transitive tournament `u → v` iff `u < v`. -/
def witnessDigraph4 : Digraph (Fin 4) where
  Adj u v := u < v

/-- In `witnessDigraph4`, `0 → 1 → 2 → 3` is a simple directed 3-path avoiding edge `(0, 3)`. -/
theorem witnessDigraph4_3path :
    let F : Finset (Fin 4 × Fin 4) := {(0, 3)}
    IsSimpleDirectedKPath witnessDigraph4 3 id ∧
    ∀ i : Fin 3, (id i.castSucc, id i.succ) ∉ F := by
  refine ⟨⟨Function.injective_id, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · change (i.castSucc : Fin 4) < i.succ
    fin_cases i <;> decide
  · fin_cases i <;> simp

/-- In `K₄` (`⊤ : SimpleGraph (Fin 4)`) with failing edge `F = {s(0, 3)}`, `0-1-2-3` is a simple
undirected 3-path and `{0, 1, 2}` is a 3-clique in `K₄ - F`, and `canonicalMotifSelector` returns
a valid 3-clique motif. -/
theorem witnessK4_path_and_clique :
    let G : SimpleGraph (Fin 4) := ⊤
    let F : Finset (Sym2 (Fin 4)) := {s(0, 3)}
    let E_G : Finset (Sym2 (Fin 4)) := by classical exact G.edgeFinset
    IsSimpleUndirectedKPath (G.deleteEdges (F : Set (Sym2 (Fin 4)))) 3 id ∧
    (G.deleteEdges (F : Set (Sym2 (Fin 4)))).IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) ∧
    ((canonicalMotifSelector (undirectedKCliqueMotifs G 3)).select (E_G \ F)).isSome = true := by
  intro G F E_G
  have hpath : IsSimpleUndirectedKPath (G.deleteEdges (F : Set (Sym2 (Fin 4)))) 3 id := by
    refine ⟨Function.injective_id, fun i ↦ ?_⟩
    fin_cases i <;>
      exact SimpleGraph.deleteEdges_adj.mpr ⟨by decide, by simp [F]⟩
  have hclq :
      (G.deleteEdges (F : Set (Sym2 (Fin 4)))).IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) := by
    refine ⟨?_, by decide⟩
    intro a ha b hb hab
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hab, ?_⟩
    simp only [F, Finset.coe_singleton, Set.mem_singleton_iff, Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;> simp_all
  have hsel :
      ((canonicalMotifSelector (undirectedKCliqueMotifs G 3)).select (E_G \ F)).isSome = true := by
    have hspec := (undirectedKCliqueMotifs_spec G 3).2 F
    have hex : ∃ P ∈ undirectedKCliqueMotifs G 3, P ⊆ E_G \ F := by
      convert hspec.mpr ⟨{0, 1, 2}, hclq⟩
    exact (canonicalMotifSelector _).complete (E_G \ F) hex
  exact ⟨hpath, hclq, hsel⟩

/-! ### Strictly growing asymptotic sequences witnessing Theorems 1, 2, 4, 5 and Corollary 3 -/

/-- Strictly growing exponential cut-off / motif-size sequence `2 ^ ((t + 2) ^ 2)` paired with
strictly growing sensitivity `f t = t + 1`, satisfying `f = o(log (2 ^ ((t + 2) ^ 2)))`. -/
private theorem witness_exp_seq_props :
    Tendsto (fun t : ℕ ↦ ((2 ^ ((t + 2) ^ 2) : ℕ) : ℝ)) atTop atTop ∧
    (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)) =o[atTop]
      (fun t : ℕ ↦ Real.log ((2 ^ ((t + 2) ^ 2) : ℕ) : ℝ)) := by
  have htop : Tendsto (fun t : ℕ ↦ ((2 ^ ((t + 2) ^ 2) : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ ?_) tendsto_natCast_atTop_atTop
    have h1 : t ≤ (t + 2) ^ 2 := by nlinarith
    have h2 : (t + 2) ^ 2 ≤ 2 ^ ((t + 2) ^ 2) := Nat.lt_two_pow_self.le
    exact_mod_cast h1.trans h2
  refine ⟨htop, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hN : ∃ N : ℕ, 1 / (ε * Real.log 2) ≤ (N : ℝ) := exists_nat_ge _
  rcases hN with ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with t ht
  have hcast : ((2 ^ ((t + 2) ^ 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((t + 2) ^ 2) := by push_cast; rfl
  rw [hcast, Real.log_pow]
  have hlog_nn : 0 ≤ (((t + 2) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nn]
  have hNt : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht2 : (1 : ℝ) / (ε * Real.log 2) ≤ (t : ℝ) + 2 := by linarith
  have hmul : (1 : ℝ) ≤ ε * Real.log 2 * ((t : ℝ) + 2) := by
    have := mul_le_mul_of_nonneg_left ht2 (mul_nonneg (le_of_lt hε) (le_of_lt hlog2))
    rwa [mul_div_cancel₀ _ (mul_ne_zero hε.ne' hlog2.ne')] at this
  have hsq : (((t + 2) ^ 2 : ℕ) : ℝ) = ((t : ℝ) + 2) * ((t : ℝ) + 2) := by push_cast; ring
  rw [hsq]
  have h1 : ((t + 1 : ℕ) : ℝ) ≤ (t : ℝ) + 2 := by push_cast; linarith
  have h2 : ((t : ℝ) + 2) * 1 ≤ ((t : ℝ) + 2) * (ε * Real.log 2 * ((t : ℝ) + 2)) :=
    mul_le_mul_of_nonneg_left hmul (by positivity)
  linarith only [h1, h2]

/-- Joint intended-domain non-vacuity witness for **Theorem 1 (`thm_stand_alone_trees`)** with
strictly growing `n t = t + 4`, `L t = 2 ^ ((t + 2) ^ 2)`, `f t = t + 1`, and `c' = 1`,
specialized at `t = 0` (`n = 4`) to `witnessWeightedNet`. -/
theorem witness_thm_stand_alone_trees :
    let L : ℕ → ℕ := fun t ↦ 2 ^ ((t + 2) ^ 2)
    let c : ℝ := 32 * (1 + 5)
    ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧
      1 - (4 : ℝ) ^ (-(1 : ℝ)) ≤
        ((sampleForest (rpcNumTrees c 4 (L 0) 1) (rpcAlpha (L 0) 1) (rpcProb (L 0) 1)
            (Finset.univ : Finset (Fin 4 ⊕ (Fin 4 × Fin 4))) (rpcHeight (L 0) 1)).toOuterMeasure
          {forest | ∀ F : Finset (Fin 4 ⊕ (Fin 4 × Fin 4)), F.card ≤ 1 → ∀ s t' : Fin 4,
            (∃ l, IsLHopShortestMixedPath witnessWeightedNet F (L 0) s t' l) →
            ∃ A' ∈ queryForest F forest, ∃ l,
              IsLHopShortestMixedPath witnessWeightedNet F (L 0) s t' l ∧
              Disjoint (walkElements s l) A'}).toReal := by
  have ⟨hL_top, hf_o⟩ := witness_exp_seq_props
  obtain ⟨ε, hε, _, _, _, hconc⟩ := thm_stand_alone_trees
    (n := fun t ↦ t + 4) (L := fun t ↦ 2 ^ ((t + 2) ^ 2)) (f := fun t ↦ t + 1) (c' := 1)
    (fun t ↦ by omega) (fun t ↦ by omega) hL_top hf_o (by norm_num)
  refine ⟨ε, hε, ?_⟩
  exact (hconc 0 (by decide) (V := Fin 4) (Fintype.card_fin 4) witnessWeightedNet).2.2.2

/-- Joint intended-domain non-vacuity witness for **Theorem 2 (`thm_short_distance_exact`)** on
`witnessWeightedNet` (`n = 4`, `L 0 = 16`, `f 0 = 1`, `c' = 1`). -/
theorem witness_thm_short_distance_exact :
    let L : ℕ → ℕ := fun t ↦ 2 ^ ((t + 2) ^ 2)
    let c : ℝ := 32 * (1 + 5)
    ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧
      1 - (4 : ℝ) ^ (-(1 : ℝ)) ≤
        ((sampleForest (rpcNumTrees c 4 (L 0) 1) (rpcAlpha (L 0) 1) (rpcProb (L 0) 1)
            (Finset.univ : Finset (Fin 4 ⊕ (Fin 4 × Fin 4))) (rpcHeight (L 0) 1)).toOuterMeasure
          {forest | ∀ F : Finset (Fin 4 ⊕ (Fin 4 × Fin 4)), F.card ≤ 1 → ∀ s t' : Fin 4,
            (∃ l, IsLHopShortestMixedPath witnessWeightedNet F (L 0) s t' l) →
            dsoQuery witnessWeightedNet forest F s t' =
              leafDist witnessWeightedNet F s t'}).toReal := by
  have ⟨hL_top, hf_o⟩ := witness_exp_seq_props
  obtain ⟨ε, hε, _, _, _, hconc⟩ := thm_short_distance_exact
    (n := fun t ↦ t + 4) (L := fun t ↦ 2 ^ ((t + 2) ^ 2)) (f := fun t ↦ t + 1)
    (T_APSP := fun t ↦ ((t + 4 : ℕ) : ℝ) ^ 3) (c' := 1)
    (fun t ↦ by omega) (fun t ↦ by omega) (fun t ↦ by positivity) hL_top hf_o (by norm_num)
  refine ⟨ε, hε, ?_⟩
  exact (hconc 0 (by decide) (V := Fin 4) (Fintype.card_fin 4)
    witnessWeightedNet noNegCycle_witnessWeightedNet).2

/-- Joint intended-domain non-vacuity witness for **Corollary 3 (`cor_bounded_diam_exact`)** on
`witnessCycle4` (`n = 4`, `D 0 = 2`, `f = 1`, `L 0 = 5`, `c' = 1`). -/
theorem witness_cor_bounded_diam_exact :
    let c : ℝ := 4 * (1 + 5)
    ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧
      1 - (4 : ℝ) ^ (-(1 : ℝ)) ≤
        ((sampleForest (rpcNumTrees c 4 5 1) (rpcAlpha 5 1) (rpcProb 5 1)
            (Finset.univ : Finset (Sym2 (Fin 4))) (rpcHeight 5 1)).toOuterMeasure
          {forest | ∀ F : Finset (Sym2 (Fin 4)), F.card ≤ 1 → ∀ s t' : Fin 4,
            undirDsoQuery witnessCycle4 forest F s t' =
              (witnessCycle4.deleteEdges (F : Set (Sym2 (Fin 4)))).edist s t'}).toReal := by
  have hD_top : Tendsto (fun t : ℕ ↦ ((t + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ by exact_mod_cast Nat.le_add_right t 2) tendsto_natCast_atTop_atTop
  obtain ⟨ε, hε, _, _, _, _, hconc⟩ := cor_bounded_diam_exact
    (n := fun t ↦ t + 4) (m := fun t ↦ t + 4) (D := fun t ↦ t + 2) (f := 1) (ω := 2.371552)
    (c' := 1) (fun t ↦ by omega) le_rfl (by norm_num) hD_top
  refine ⟨ε, hε, ?_⟩
  exact hconc 0 (by decide) (V := Fin 4) (Fintype.card_fin 4)
    witnessCycle4 witnessCycle4_diam_le_two

/-- Joint intended-domain non-vacuity witness for **Theorem 4 (`thm_k_path`)** on strictly growing
`n t = t + 4`, `k t = 2 ^ ((t + 2) ^ 2)`, `f t = t + 1`, `d = 2`, `c' = 1`. -/
theorem witness_thm_k_path :
    let n : ℕ → ℕ := fun t ↦ t + 4
    let k : ℕ → ℕ := fun t ↦ 2 ^ ((t + 2) ^ 2)
    let f : ℕ → ℕ := fun t ↦ t + 1
    let c : ℝ := 1 + 4
    ∃ δ η : ℕ → ℝ,
      Tendsto δ atTop (nhds 0) ∧
      Tendsto η atTop (nhds 0) ∧
      ((fun t ↦ (motifSpaceBound c (n t) (k t) (f t) : ℝ)) =O[atTop]
        fun t ↦ ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + δ t) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) * (k t : ℝ) * Real.log (n t : ℝ)) ∧
      ((fun t ↦ (motifQueryTimeBound c (n t) (k t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (4 : ℝ) ^ (f t) * (f t : ℝ) ^ (2 - η t) * (k t : ℝ) ^ (η t) *
          Real.log (n t : ℝ)) := by
  have ⟨hk_top, hf_o⟩ := witness_exp_seq_props
  obtain ⟨δ, η, hδ, hη, hsp, hq, _, _, _⟩ := thm_k_path.{0}
    (n := fun t ↦ t + 4) (k := fun t ↦ 2 ^ ((t + 2) ^ 2)) (f := fun t ↦ t + 1)
    (d := 2) (c' := 1) (fun t ↦ by omega) (fun t ↦ by omega) (by norm_num) hk_top hf_o
  exact ⟨δ, η, hδ, hη, hsp, hq⟩

/-- Joint intended-domain non-vacuity witness for **Theorem 5 (`thm_k_clique`)** on strictly growing
`n t = t + 4`, `k t = 2 ^ ((t + 2) ^ 2)`, `f t = t + 1`, `ω = 2.371552`, `c' = 1`. -/
theorem witness_thm_k_clique :
    let n : ℕ → ℕ := fun t ↦ t + 4
    let k : ℕ → ℕ := fun t ↦ 2 ^ ((t + 2) ^ 2)
    let f : ℕ → ℕ := fun t ↦ t + 1
    let M : ℕ → ℕ := fun t ↦ (k t).choose 2
    let c : ℝ := 1 + 4
    ∃ δ η₁ η₂ : ℕ → ℝ,
      Tendsto δ atTop (nhds 0) ∧
      Tendsto η₁ atTop (nhds 0) ∧
      Tendsto η₂ atTop (nhds 0) ∧
      ((fun t ↦ (motifSpaceBound c (n t) (M t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + δ t) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) * (k t : ℝ) ^ 2 * Real.log (n t : ℝ)) := by
  have ⟨hk_top, hf_o⟩ := witness_exp_seq_props
  obtain ⟨δ, η₁, η₂, hδ, hη₁, hη₂, hsp, _, _, _⟩ := thm_k_clique.{0}
    (n := fun t ↦ t + 4) (k := fun t ↦ 2 ^ ((t + 2) ^ 2)) (f := fun t ↦ t + 1)
    (ω := 2.371552) (c' := 1) (fun t ↦ by omega) (fun t ↦ by omega) (by norm_num) hk_top hf_o
  exact ⟨δ, η₁, η₂, hδ, hη₁, hη₂, hsp⟩

end Papers.arxiv_2412_17776

end
