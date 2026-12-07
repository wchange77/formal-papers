module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Minh Hang Nguyen, Ami
   Paz, "A Simple Lower Bound for Set Agreement in Dynamic Networks", arXiv:2501.07036,
   https://arxiv.org/abs/2501.07036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07036.Assignments
public import Papers.arxiv_2501_07036.KnowAll
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Papers.arxiv_2501_07036.KuhnTriangulation
import Papers.arxiv_2501_07036.Sperner

/-!
# Main Lower Bound for `k`-Set Agreement in the `KNOW-ALL` Model

This module formalizes Section 3.5 (`main.tex:586-599`), Theorem `theo:main` (`main.tex:148-151`),
and the illustrative 5-node directed cycle example `C⃗₅` (`main.tex:236-378`, Figure 2) of
Fraigniaud, Nguyen, and Paz, *A Simple Lower Bound for Set Agreement in Dynamic Networks*
(`arXiv:2501.07036`).

## Main results

* `Papers.arxiv_2501_07036.dominatingNumber_reachDigraph_le_of_solvesSetAgreement`: every
  `t`-round synchronous algorithm solving `k`-set agreement in a dynamic network `S` satisfies
  `γ(H_t) ≤ k`.
* `Papers.arxiv_2501_07036.round_complexity_lower_bound`: Theorem `theo:main`
  (`main.tex:148-151`): if `r` is the smallest integer with `γ(H_r) ≤ k`, then every algorithm
  solving `k`-set agreement in `S` requires at least `r` rounds.
* `Papers.arxiv_2501_07036.exists_solvesSetAgreement_iff_dominatingNumber_le`: exact
  characterization combining Theorem `theo:main` with the flooding upper bound
  (`main.tex:144-146`).
* `Papers.arxiv_2501_07036.directedCycle5_min_rounds_two`,
  `directedCycle5_no_one_round_twoSetAgreement`, and
  `directedCycle5_exists_two_round_twoSetAgreement`: concrete intended-domain witness on the
  5-node directed cycle `C⃗₅` (`main.tex:236-378`), showing 2-set agreement requires at least
  (and exactly) 2 rounds on `C⃗₅`.
-/

public section

namespace Papers.arxiv_2501_07036

universe u s m

/-- **Section 3.5 (`main.tex:586-599`)** on `Fin n`: if a `t`-round synchronous algorithm solves
`k`-set agreement in `S : DynamicNetwork (Fin n)`, then `γ(H_t) ≤ k`. -/
theorem dominatingNumber_reachDigraph_le_of_solvesSetAgreement_fin {n k t : ℕ}
    {State : Type s} {Msg : Type m}
    {S : DynamicNetwork (Fin n)}
    (alg : SyncAlgorithm (Fin n) (Fin (k + 1)) (Fin (k + 1)) State Msg)
    (hsol : alg.SolvesSetAgreement S t) :
    dominatingNumber (reachDigraph S t) ≤ k := by
  by_contra hlt
  push Not at hlt
  have hn : 1 ≤ n := by
    have hle : dominatingNumber (reachDigraph S t) ≤ n := by
      simpa using dominatingNumber_le_fintype_card (reachDigraph S t)
    omega
  -- Apply Sperner's lemma (`lem:Sperner`) to Kuhn's triangulation `T` and `c` (`lem:SpernerCol`).
  have hcol : IsSpernerColoring (simplexVertex n k) (kuhnSubdivision n k hn)
      (spernerColoring alg S t hlt) :=
    isSpernerColoring_spernerColoring alg hlt hn hsol
  obtain ⟨σ, hσ, hpan⟩ :=
    sperner_lemma (affineIndependent_simplexVertex (k := k) hn) (kuhnSubdivision n k hn) hcol
  -- Extract the primitive simplex `s` of `T` corresponding to `σ`.
  rw [kuhnSubdivision_simplices] at hσ
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hσ
  have hprim : IsPrimitiveInDelta n k s := mem_kuhnSimplicesInDelta.mp hs
  -- By `lem:view`, in configuration `inp(y_0)`, the nodes `node(y_0), ..., node(y_k)` output all
  -- `k + 1` distinct values in `Fin (k + 1)`.
  let I₀ : Fin n → Fin (k + 1) := inputAssignment n k (kuhnAscVertex s 0)
  have hsurj : ∀ a : Fin (k + 1), a ∈ Finset.univ.image (alg.output S I₀ t) := by
    intro a
    obtain ⟨u, hu, hcu⟩ := hpan a
    obtain ⟨j, rfl⟩ := mem_kuhnVertexSet_iff.mp hu
    rw [spernerColoring_toRealVec] at hcu
    have hsame := output_processAssignment_eq alg hlt hprim j
    refine Finset.mem_image.mpr ⟨processAssignment S t hlt (kuhnAscVertex s j), Finset.mem_univ _,
      ?_⟩
    exact hsame.symm.trans hcu
  have hcard_ge : k + 1 ≤ (Finset.univ.image (alg.output S I₀ t)).card := by
    have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ Finset.univ.image (alg.output S I₀ t) :=
      fun a _ ↦ hsurj a
    simpa using Finset.card_le_card hsub
  have hcard_le : (Finset.univ.image (alg.output S I₀ t)).card ≤ k :=
    ((SyncAlgorithm.solvesSetAgreement_iff_finset alg S t).mp hsol I₀).2
  omega

/-- **Theorem `theo:main` (round-by-round form)** (`main.tex:148-151`): for any finite process set
`V`, any dynamic network `S`, any `k : ℕ`, and any `t`-round synchronous algorithm solving `k`-set
agreement in `S`, the dominating number of `H_t` satisfies `γ(H_t) ≤ k`. -/
theorem dominatingNumber_reachDigraph_le_of_solvesSetAgreement {V : Type u} [Fintype V]
    {k t : ℕ} {State : Type s} {Msg : Type m}
    {S : DynamicNetwork V}
    (alg : SyncAlgorithm V (Fin (k + 1)) (Fin (k + 1)) State Msg)
    (hsol : alg.SolvesSetAgreement S t) :
    dominatingNumber (reachDigraph S t) ≤ k := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let S' : DynamicNetwork (Fin (Fintype.card V)) :=
    fun r ↦ ⟨fun a b ↦ (S r).Adj (e a) (e b)⟩
  let alg' := alg.comapEquiv e
  have hsol' : alg'.SolvesSetAgreement S' t := hsol.comapEquiv e
  have hle' : dominatingNumber (reachDigraph S' t) ≤ k :=
    dominatingNumber_reachDigraph_le_of_solvesSetAgreement_fin alg' hsol'
  have hreach_eq : reachDigraph S' t =
      ⟨fun a b ↦ (reachDigraph S t).Adj (e.symm.symm a) (e.symm.symm b)⟩ := by
    ext a b
    have h := reachDigraph_map_adj e.symm S t a b
    simpa [S', Equiv.symm_symm] using h
  have hdom_eq : dominatingNumber (reachDigraph S' t) = dominatingNumber (reachDigraph S t) := by
    rw [hreach_eq]
    exact dominatingNumber_comap_equiv e.symm (reachDigraph S t)
  exact hdom_eq ▸ hle'

/-- **Theorem `theo:main`** (`main.tex:148-151`): let `k : ℕ` (in particular `k ≥ 1`) and let `S`
be an instance of the `KNOW-ALL` model. If `r` is the smallest integer such that `γ(H_r) ≤ k`,
then every algorithm solving `k`-set agreement in `S` requires at least `r` rounds. -/
theorem round_complexity_lower_bound {V : Type u} [Fintype V]
    {k r t : ℕ} {State : Type s} {Msg : Type m}
    {S : DynamicNetwork V}
    (hr : IsLeast {m : ℕ | dominatingNumber (reachDigraph S m) ≤ k} r)
    (alg : SyncAlgorithm V (Fin (k + 1)) (Fin (k + 1)) State Msg)
    (hsol : alg.SolvesSetAgreement S t) :
    r ≤ t :=
  hr.2 (dominatingNumber_reachDigraph_le_of_solvesSetAgreement alg hsol)

/-- Exact round-complexity characterization (`main.tex:144-151`): there exists an `r`-round
algorithm solving `k`-set agreement in `S` iff `γ(H_r) ≤ k`. -/
theorem exists_solvesSetAgreement_iff_dominatingNumber_le {V : Type u} [Fintype V]
    (S : DynamicNetwork V) (r k : ℕ) :
    (∃ alg : SyncAlgorithm V (Fin (k + 1)) (Fin (k + 1))
        (V → Option (Fin (k + 1))) (V → Option (Fin (k + 1))),
      alg.SolvesSetAgreement S r) ↔
      dominatingNumber (reachDigraph S r) ≤ k :=
  ⟨fun ⟨alg, hsol⟩ ↦ dominatingNumber_reachDigraph_le_of_solvesSetAgreement alg hsol,
    exists_solvesSetAgreement_of_dominatingNumber_le⟩

/-! ### Concrete Intended-Domain Witness: the 5-Node Directed Cycle `C⃗₅` (`main.tex:236-378`) -/

/-- A static dynamic network repeating a single communication digraph `G` in every round. -/
def constNetwork {V : Type u} (G : Digraph V) : DynamicNetwork V :=
  fun _ ↦ G

/-- The 5-node directed cycle `C⃗₅` from Figure 2 (`main.tex:236-256`): arc `(u, v)` iff
`v ≡ u + 1 (mod 5)`. -/
def directedCycle5 : Digraph (Fin 5) where
  Adj u v := v.val = (u.val + 1) % 5

private def cycNext (u : Fin 5) : Fin 5 :=
  ⟨(u.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

private def cycNext2 (u : Fin 5) : Fin 5 :=
  ⟨(u.val + 2) % 5, Nat.mod_lt _ (by decide)⟩

private theorem reachDigraph_directedCycle5_one_adj (u v : Fin 5) :
    (reachDigraph (constNetwork directedCycle5) 1).Adj u v ↔
      u = v ∨ v.val = (u.val + 1) % 5 := by
  simp [reachDigraph_succ_adj, reachDigraph_zero_adj, constNetwork, directedCycle5]

private theorem reachDigraph_directedCycle5_two_adj (u v : Fin 5) :
    (reachDigraph (constNetwork directedCycle5) 2).Adj u v ↔
      u = v ∨ v.val = (u.val + 1) % 5 ∨ v.val = (u.val + 2) % 5 := by
  rw [reachDigraph_succ_adj]
  simp_rw [reachDigraph_directedCycle5_one_adj]
  simp only [constNetwork, directedCycle5]
  constructor
  · rintro ⟨w, rfl | h1, rfl | h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by omega))
  · rintro (rfl | h1 | h2)
    · exact ⟨u, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨v, Or.inr h1, Or.inl rfl⟩
    · refine ⟨cycNext u, Or.inr rfl, Or.inr ?_⟩
      dsimp only [cycNext]
      omega

/-- On `C⃗₅`, the 1-round reachability digraph `H_1` has dominating number `3` (`main.tex:236`). -/
theorem dominatingNumber_reachDigraph_directedCycle5_one :
    dominatingNumber (reachDigraph (constNetwork directedCycle5) 1) = 3 := by
  apply le_antisymm
  · refine dominatingNumber_le_card (D := ({0, 2, 4} : Finset (Fin 5))) ?_
    rw [isDigraphDominatingSet_reachDigraph_iff]
    intro v
    fin_cases v
    · exact ⟨0, by simp, (reachDigraph_directedCycle5_one_adj 0 0).mpr (Or.inl rfl)⟩
    · exact ⟨0, by simp, (reachDigraph_directedCycle5_one_adj 0 1).mpr (Or.inr rfl)⟩
    · exact ⟨2, by simp, (reachDigraph_directedCycle5_one_adj 2 2).mpr (Or.inl rfl)⟩
    · exact ⟨2, by simp, (reachDigraph_directedCycle5_one_adj 2 3).mpr (Or.inr rfl)⟩
    · exact ⟨4, by simp, (reachDigraph_directedCycle5_one_adj 4 4).mpr (Or.inl rfl)⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨D, hcard, hD⟩ := dominatingNumber_le_iff.mp (Nat.le_of_lt_succ hlt)
    -- Each vertex in `D` dominates at most 2 vertices in `H_1`, so `|D| ≤ 2` dominates at most 4.
    let f : Fin 5 → Finset (Fin 5) := fun u ↦ {u, cycNext u}
    let covered : Finset (Fin 5) := D.biUnion f
    have hcov_all : (Finset.univ : Finset (Fin 5)) ⊆ covered := by
      intro v _
      obtain ⟨u, hu, huv⟩ := (isDigraphDominatingSet_reachDigraph_iff.mp hD) v
      rw [reachDigraph_directedCycle5_one_adj] at huv
      refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
      rcases huv with rfl | h1
      · simp [f]
      · have hveq : v = cycNext u := Fin.ext h1
        simp [f, hveq]
    have hle : 5 ≤ covered.card := by
      simpa using Finset.card_le_card hcov_all
    have hbound : covered.card ≤ D.card * 2 := by
      calc covered.card
          ≤ ∑ u ∈ D, (f u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ D, 2 := Finset.sum_le_sum fun u _ ↦ Finset.card_le_two
        _ = D.card * 2 := by simp
    omega

/-- On `C⃗₅`, the 2-round reachability digraph `H_2` has dominating number `2`. -/
theorem dominatingNumber_reachDigraph_directedCycle5_two :
    dominatingNumber (reachDigraph (constNetwork directedCycle5) 2) = 2 := by
  apply le_antisymm
  · refine dominatingNumber_le_card (D := ({0, 3} : Finset (Fin 5))) ?_
    rw [isDigraphDominatingSet_reachDigraph_iff]
    intro v
    fin_cases v
    · exact ⟨0, by simp, (reachDigraph_directedCycle5_two_adj 0 0).mpr (Or.inl rfl)⟩
    · exact ⟨0, by simp, (reachDigraph_directedCycle5_two_adj 0 1).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨0, by simp, (reachDigraph_directedCycle5_two_adj 0 2).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨3, by simp, (reachDigraph_directedCycle5_two_adj 3 3).mpr (Or.inl rfl)⟩
    · exact ⟨3, by simp, (reachDigraph_directedCycle5_two_adj 3 4).mpr (Or.inr (Or.inl rfl))⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨D, hcard, hD⟩ := dominatingNumber_le_iff.mp (Nat.le_of_lt_succ hlt)
    let f : Fin 5 → Finset (Fin 5) := fun u ↦ {u, cycNext u, cycNext2 u}
    let covered : Finset (Fin 5) := D.biUnion f
    have hcov_all : (Finset.univ : Finset (Fin 5)) ⊆ covered := by
      intro v _
      obtain ⟨u, hu, huv⟩ := (isDigraphDominatingSet_reachDigraph_iff.mp hD) v
      rw [reachDigraph_directedCycle5_two_adj] at huv
      refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
      rcases huv with rfl | h1 | h2
      · simp [f]
      · have hveq : v = cycNext u := Fin.ext h1
        simp [f, hveq]
      · have hveq : v = cycNext2 u := Fin.ext h2
        simp [f, hveq]
    have hle : 5 ≤ covered.card := by
      simpa using Finset.card_le_card hcov_all
    have hbound : covered.card ≤ D.card * 3 := by
      calc covered.card
          ≤ ∑ u ∈ D, (f u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ D, 3 := Finset.sum_le_sum fun u _ ↦
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        _ = D.card * 3 := by simp
    omega

/-- Joint intended-domain witness for Theorem `theo:main`: on `C⃗₅` with `k = 2`, the minimum
number of rounds `r` with `γ(H_r) ≤ 2` is `r = 2`. -/
theorem directedCycle5_min_rounds_two :
    IsLeast {r : ℕ | dominatingNumber (reachDigraph (constNetwork directedCycle5) r) ≤ 2} 2 := by
  refine ⟨?_, ?_⟩
  · change dominatingNumber (reachDigraph (constNetwork directedCycle5) 2) ≤ 2
    rw [dominatingNumber_reachDigraph_directedCycle5_two]
  · intro t ht
    by_contra hlt
    push Not at hlt
    have ht_le : t ≤ 1 := by omega
    have hge := dominatingNumber_reachDigraph_antitone (constNetwork directedCycle5) ht_le
    dsimp only at hge
    rw [dominatingNumber_reachDigraph_directedCycle5_one] at hge
    have : dominatingNumber (reachDigraph (constNetwork directedCycle5) t) ≤ 2 := ht
    omega

/-- No 1-round algorithm solves 2-set agreement on `C⃗₅` (`main.tex:236`). -/
theorem directedCycle5_no_one_round_twoSetAgreement {State : Type s} {Msg : Type m}
    (alg : SyncAlgorithm (Fin 5) (Fin 3) (Fin 3) State Msg) :
    ¬ alg.SolvesSetAgreement (constNetwork directedCycle5) 1 := by
  intro hsol
  have hle := round_complexity_lower_bound (k := 2) directedCycle5_min_rounds_two alg hsol
  omega

/-- There exists a 2-round algorithm (flooding) solving 2-set agreement on `C⃗₅`. -/
theorem directedCycle5_exists_two_round_twoSetAgreement :
    ∃ alg : SyncAlgorithm (Fin 5) (Fin 3) (Fin 3)
        (Fin 5 → Option (Fin 3)) (Fin 5 → Option (Fin 3)),
      alg.SolvesSetAgreement (constNetwork directedCycle5) 2 :=
  exists_solvesSetAgreement_of_dominatingNumber_le
    (by rw [dominatingNumber_reachDigraph_directedCycle5_two])

end Papers.arxiv_2501_07036
