module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Candelier, "Graph matching based on
   similarities in structure and attributes", arXiv:2409.20212,
   https://arxiv.org/abs/2409.20212. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2409_20212.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Isomorphic Graph Matching Accuracy Theory

This module formalizes the combinatorial matching-count formula from Section 2.2 (`main.tex:96`)
and the analytical maximal average accuracy theory for isomorphic graph matching from Section 2.2
(`main.tex:100`) and Section 4.2 (`\label{sec:isomorphic_matching}`, `main.tex:468-493`) of
Raphaël Candelier,
*Graph matching based on similarities in structure and attributes* (`arXiv:2409.20212`).

## Main definitions

* `relabelGraph`, `matchingAccuracy`, `avgIsomorphicAccuracy`: unlabeled isomorphic graph matching
  experiment over uniformly random vertex permutations `π ∈ Equiv.Perm V`.
* `autSubgroup`, `AutOrbits`: automorphism subgroup of a `SimpleGraph V` inside `Equiv.Perm V`
  and its vertex orbit quotient.
* `balancedBinaryTree` (`BinaryTreeVertex h`): complete balanced binary tree of depth `h`.
* `starBranchedGraph` (`StarBranchedVertex k β`): star-branched tree with `k` branches of length
  `β`.
* `circularLadder`: circular ladder (prism) graph `SimpleGraph.cycleGraph c □ ⊤` on `2c` vertices.

## Main results

* `card_injective_matchings`: for `n_A ≥ n_B`, `|V_B ↪ V_A| = n_A! / (n_A - n_B)!`
  (`main.tex:96`).
* `avgIsomorphicAccuracy_le_orbits_div_card`: for any finite nonempty simple graph `G` and any
  unlabeled matching algorithm `Φ`, `avgIsomorphicAccuracy G Φ ≤ |AutOrbits G| / |V|`, with
  equality iff `Φ` preserves automorphism orbits (in particular, whenever `Φ` returns a graph
  isomorphism).
* `avgIsomorphicAccuracy_eq_inv_card_of_vertexTransitive`: if `G` is vertex-transitive, every
  unlabeled matching algorithm `Φ` attains the exact same average accuracy `1 / |V|`
  (`main.tex:100, 493`).
* `balancedBinaryTree_max_avgIsomorphicAccuracy`: `γ_BT(h) = (h + 1) / (2^(h + 1) - 1)`
  (`\label{eq:gamma_th_BT}`, `main.tex:471`).
* `starBranchedGraph_max_avgIsomorphicAccuracy`: for `k ≥ 2` (or `β = 0`),
  `γ_SB(k, β) = (β + 1) / (k * β + 1)` (`\label{eq:gamma_th_SB}`, `main.tex:480`), paired with
  `starBranchedGraph_one_one_eq_half` documenting the `k = 1` path-reversal symmetry edge case.
* `circularLadder_avgIsomorphicAccuracy_eq`: for every `c ≥ 1` and every unlabeled matching
  algorithm `Φ`, `avgIsomorphicAccuracy (circularLadder c) Φ = 1 / (2 * c)`
  (`\label{eq:gamma_th_CL}`, `main.tex:489, 493`).
-/

public section

namespace Papers.arxiv_2409_20212

/-! ### Counting Injective Matchings (Section 2.2, `main.tex:96`) -/

/-- For finite vertex sets with `|V_A| ≥ |V_B|`, the number of injective vertex associations
`V_B ↪ V_A` equals `n_A! / (n_A - n_B)!` (`main.tex:96`). -/
theorem card_injective_matchings {V_A V_B : Type*} [Fintype V_A] [Fintype V_B]
    [Fintype (V_B ↪ V_A)] (hle : Fintype.card V_B ≤ Fintype.card V_A) :
    Fintype.card (V_B ↪ V_A) =
      (Fintype.card V_A).factorial / (Fintype.card V_A - Fintype.card V_B).factorial := by
  rw [Fintype.card_embedding_eq, Nat.descFactorial_eq_div hle]

/-! ### General Orbit-Counting Upper Bound and Vertex-Transitive Universality -/

section OrbitAccuracyTheory

variable {V : Type*}

/-- Relabel a simple graph `G` by a vertex permutation `π`: vertex `u` is sent to `π u`, so `π`
is a graph isomorphism from `G` onto `relabelGraph G π`. -/
def relabelGraph (G : SimpleGraph V) (π : Equiv.Perm V) : SimpleGraph V :=
  G.comap π.symm

theorem relabelGraph_adj (G : SimpleGraph V) (π : Equiv.Perm V) (x y : V) :
    (relabelGraph G π).Adj x y ↔ G.Adj (π.symm x) (π.symm y) := by
  rfl

/-- The automorphism subgroup `Aut(G) ≤ Equiv.Perm V` of a simple graph `G`. -/
def autSubgroup (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := { σ : Equiv.Perm V | ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v }
  mul_mem' {σ τ} hσ hτ u v := by
    simp only [Set.mem_ofPred_eq, Equiv.Perm.mul_apply] at hσ hτ ⊢
    exact (hσ (τ u) (τ v)).trans (hτ u v)
  one_mem' _ _ := Iff.rfl
  inv_mem' {σ} hσ u v := by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    have h := hσ (σ.symm u) (σ.symm v)
    simpa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h.symm

theorem mem_autSubgroup_iff (G : SimpleGraph V) (σ : Equiv.Perm V) :
    σ ∈ autSubgroup G ↔ ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v := by
  rfl

/-- Convert an element of `autSubgroup G` to a Mathlib graph isomorphism `G ≃g G`. -/
def autSubgroupToIso (G : SimpleGraph V) (σ : autSubgroup G) : G ≃g G where
  toEquiv := σ.1
  map_rel_iff' := (mem_autSubgroup_iff G σ.1).mp σ.2 _ _

/-- Right-multiplying a relabeling `π` by an automorphism `σ ∈ Aut(G)` yields the exact same
relabeled graph (`(π * σ) · G = π · G`). -/
theorem relabelGraph_mul_aut (G : SimpleGraph V) (π : Equiv.Perm V) (σ : autSubgroup G) :
    relabelGraph G (π * σ.1) = relabelGraph G π := by
  ext x y
  rw [relabelGraph_adj, relabelGraph_adj]
  have hsymm : ∀ z : V, (π * σ.1).symm z = σ.1.symm (π.symm z) := fun _ ↦ rfl
  rw [hsymm, hsymm]
  have hinv := (mem_autSubgroup_iff G σ.1⁻¹).mp ((autSubgroup G).inv_mem σ.2)
  exact hinv (π.symm x) (π.symm y)

/-- Quotient of vertices of `G` by the action of `autSubgroup G`. -/
abbrev AutOrbits (G : SimpleGraph V) : Type _ :=
  MulAction.orbitRel.Quotient (autSubgroup G) V

/-- Accuracy `γ(π̂, π)` of a predicted bijection `π̂` against ground-truth permutation `π`:
fraction of vertices with `π̂(v) = π(v)` (`main.tex:98`). -/
noncomputable def matchingAccuracy [Fintype V] [DecidableEq V] (π_hat π : Equiv.Perm V) : ℝ :=
  ((Finset.univ.filter fun v : V ↦ π_hat v = π v).card : ℝ) / (Fintype.card V : ℝ)

theorem matchingAccuracy_eq [Fintype V] [DecidableEq V] (π_hat π : Equiv.Perm V) :
    matchingAccuracy π_hat π =
      ((Finset.univ.filter fun v : V ↦ π_hat v = π v).card : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- Average isomorphic matching accuracy of an unlabeled algorithm `Φ : SimpleGraph V → Perm V`
over all uniformly random relabelings `π ∈ Equiv.Perm V` (`main.tex:100, 458`). -/
noncomputable def avgIsomorphicAccuracy [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Φ : SimpleGraph V → Equiv.Perm V) : ℝ :=
  (∑ π : Equiv.Perm V, matchingAccuracy (Φ (relabelGraph G π)) π) /
    (Fintype.card (Equiv.Perm V) : ℝ)

/-- An unlabeled algorithm `Φ` is isomorphism-producing on `G` if for every relabeling `π`,
`Φ(π · G)` is a graph isomorphism from `G` to `π · G`. -/
def IsIsoAlgorithm (G : SimpleGraph V) (Φ : SimpleGraph V → Equiv.Perm V) : Prop :=
  ∀ (π : Equiv.Perm V) (u v : V),
    (relabelGraph G π).Adj (Φ (relabelGraph G π) u) (Φ (relabelGraph G π) v) ↔ G.Adj u v

/-- Every finite graph admits an isomorphism-producing unlabeled algorithm `Φ`. -/
theorem exists_isIsoAlgorithm (G : SimpleGraph V) :
    ∃ Φ : SimpleGraph V → Equiv.Perm V, IsIsoAlgorithm G Φ := by
  classical
  refine ⟨fun H ↦ if h : ∃ π : Equiv.Perm V, relabelGraph G π = H then h.choose else 1, ?_⟩
  intro π u v
  dsimp only
  have hex : ∃ π' : Equiv.Perm V, relabelGraph G π' = relabelGraph G π := ⟨π, rfl⟩
  simp only [hex, ↓reduceDIte]
  let π₀ : Equiv.Perm V := hex.choose
  have hspec : relabelGraph G π₀ = relabelGraph G π := hex.choose_spec
  change (relabelGraph G π).Adj (π₀ u) (π₀ v) ↔ G.Adj u v
  rw [← hspec, relabelGraph_adj]
  simp

private theorem card_fiber_smul_le_stabilizer [DecidableEq V]
    (G : SimpleGraph V) [Fintype (autSubgroup G)] (v w : V)
    [Fintype (MulAction.stabilizer (autSubgroup G) v)] :
    (Finset.univ.filter fun σ : autSubgroup G ↦ σ • v = w).card ≤
      Fintype.card (MulAction.stabilizer (autSubgroup G) v) ∧
    ((Finset.univ.filter fun σ : autSubgroup G ↦ σ • v = w).card =
      Fintype.card (MulAction.stabilizer (autSubgroup G) v) ↔
        w ∈ MulAction.orbit (autSubgroup G) v) := by
  classical
  by_cases horb : w ∈ MulAction.orbit (autSubgroup G) v
  · rcases MulAction.mem_orbit_iff.mp horb with ⟨σ₀, rfl⟩
    have hcard :
        (Finset.univ.filter fun σ : autSubgroup G ↦ σ • v = σ₀ • v).card =
          Fintype.card (MulAction.stabilizer (autSubgroup G) v) := by
      rw [Fintype.card_of_subtype (Finset.univ.filter fun τ : autSubgroup G ↦ τ • v = v)
        (fun τ ↦ by simp [MulAction.mem_stabilizer_iff])]
      refine Finset.card_bij (fun σ _ ↦ σ₀⁻¹ * σ) ?_ ?_ ?_
      · intro σ hσ
        have heq : σ • v = σ₀ • v := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [mul_smul, heq, inv_smul_smul]
      · intro σ₁ _ σ₂ _ hmul
        exact mul_left_cancel hmul
      · intro τ hτ
        have heq : τ • v = v := (Finset.mem_filter.mp hτ).2
        refine ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left _ _⟩
        rw [mul_smul, heq]
    exact ⟨le_of_eq hcard, ⟨fun _ ↦ horb, fun _ ↦ hcard⟩⟩
  · have hemp : (Finset.univ.filter fun σ : autSubgroup G ↦ σ • v = w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      exact horb (MulAction.mem_orbit_iff.mpr ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
    rw [hemp, Finset.card_empty]
    have hpos : 0 < Fintype.card (MulAction.stabilizer (autSubgroup G) v) :=
      Fintype.card_pos_iff.mpr ⟨⟨1, one_smul _ _⟩⟩
    exact ⟨Nat.zero_le _, ⟨fun h ↦ by omega, fun h ↦ absurd h horb⟩⟩

/-- Master orbit-counting upper bound for unlabeled isomorphic graph matching (Section 2.2 &
Section 4.2, `main.tex:100, 468-493`): for any finite nonempty graph `G` and any unlabeled
matching algorithm `Φ`, `avgIsomorphicAccuracy G Φ ≤ |AutOrbits G| / |V|`, with equality iff
`π⁻¹ ∘ Φ(π · G)` always maps every vertex into its own `Aut(G)`-orbit. -/
theorem avgIsomorphicAccuracy_le_orbits_div_card [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype (AutOrbits G)] (Φ : SimpleGraph V → Equiv.Perm V) :
    avgIsomorphicAccuracy G Φ ≤ (Fintype.card (AutOrbits G) : ℝ) / (Fintype.card V : ℝ) ∧
    (avgIsomorphicAccuracy G Φ = (Fintype.card (AutOrbits G) : ℝ) / (Fintype.card V : ℝ) ↔
      ∀ (π : Equiv.Perm V) (v : V),
        π⁻¹ (Φ (relabelGraph G π) v) ∈ MulAction.orbit (autSubgroup G) v) := by
  classical
  let A := autSubgroup G
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm V) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hburnside :
      (∑ v : V, Fintype.card (MulAction.stabilizer A v)) =
        Fintype.card (AutOrbits G) * Fintype.card A := by
    have h1 :
        (∑ v : V, Fintype.card (MulAction.stabilizer A v)) =
          ∑ σ : A, Fintype.card (MulAction.fixedBy V σ) := by
      have hstab : ∀ v : V,
          Fintype.card (MulAction.stabilizer A v) =
            ∑ σ : A, if σ • v = v then 1 else 0 := by
        intro v
        rw [← Finset.card_filter,
          Fintype.card_of_subtype (Finset.univ.filter fun σ : A ↦ σ • v = v)
            (fun σ ↦ by simp [MulAction.mem_stabilizer_iff])]
      have hfix : ∀ σ : A,
          Fintype.card (MulAction.fixedBy V σ) =
            ∑ v : V, if σ • v = v then 1 else 0 := by
        intro σ
        rw [← Finset.card_filter,
          Fintype.card_of_subtype (Finset.univ.filter fun v : V ↦ σ • v = v)
            (fun v ↦ by simp [MulAction.mem_fixedBy])]
      simp_rw [hstab, hfix]
      exact Finset.sum_comm
    rw [h1]
    exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A V
  let hitCount : Equiv.Perm V → ℕ :=
    fun π ↦ (Finset.univ.filter fun v : V ↦ Φ (relabelGraph G π) v = π v).card
  let fiberSum : Equiv.Perm V → ℕ :=
    fun π ↦ ∑ v : V, (Finset.univ.filter fun σ : A ↦ σ • v = π⁻¹ (Φ (relabelGraph G π) v)).card
  have hdouble :
      Fintype.card A * ∑ π : Equiv.Perm V, hitCount π = ∑ π : Equiv.Perm V, fiberSum π := by
    calc Fintype.card A * ∑ π : Equiv.Perm V, hitCount π
        = ∑ σ : A, ∑ π : Equiv.Perm V, hitCount π := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ σ : A, ∑ π : Equiv.Perm V, hitCount (π * σ.1) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          exact (Equiv.sum_comp (Equiv.mulRight σ.1) hitCount).symm
      _ = ∑ π : Equiv.Perm V, ∑ σ : A, hitCount (π * σ.1) := Finset.sum_comm
      _ = ∑ π : Equiv.Perm V, fiberSum π := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          simp only [hitCount, fiberSum, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [relabelGraph_mul_aut G π σ]
          have hiff :
              Φ (relabelGraph G π) v = (π * σ.1) v ↔ σ • v = π⁻¹ (Φ (relabelGraph G π) v) := by
            change Φ (relabelGraph G π) v = π (σ.1 v) ↔ σ.1 v = π⁻¹ (Φ (relabelGraph G π) v)
            constructor
            · intro h
              simpa [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using congr_arg π.symm h.symm
            · intro h
              simpa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using congr_arg π h.symm
          simp only [hiff]
  have hfiber_le :
      ∀ π : Equiv.Perm V, fiberSum π ≤ Fintype.card (AutOrbits G) * Fintype.card A := by
    intro π
    rw [← hburnside]
    exact Finset.sum_le_sum fun v _ ↦ (card_fiber_smul_le_stabilizer G v _).1
  have hfiber_eq_iff :
      (∑ π : Equiv.Perm V, fiberSum π) =
        Fintype.card (Equiv.Perm V) * (Fintype.card (AutOrbits G) * Fintype.card A) ↔
      ∀ (π : Equiv.Perm V) (v : V),
        π⁻¹ (Φ (relabelGraph G π) v) ∈ MulAction.orbit A v := by
    have hrhs :
        Fintype.card (Equiv.Perm V) * (Fintype.card (AutOrbits G) * Fintype.card A) =
          ∑ _π : Equiv.Perm V, (Fintype.card (AutOrbits G) * Fintype.card A) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hrhs, Finset.sum_eq_sum_iff_of_le (fun π _ ↦ hfiber_le π)]
    constructor
    · intro hall π v
      have hπ : fiberSum π = ∑ u : V, Fintype.card (MulAction.stabilizer A u) := by
        rw [hburnside]
        exact hall π (Finset.mem_univ π)
      have hv := (Finset.sum_eq_sum_iff_of_le
        (fun u _ ↦ (card_fiber_smul_le_stabilizer G u _).1)).mp hπ v (Finset.mem_univ v)
      exact (card_fiber_smul_le_stabilizer G v _).2.mp hv
    · intro hall π _
      rw [← hburnside]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact (card_fiber_smul_le_stabilizer G v _).2.mpr (hall π v)
  have havg_eq :
      avgIsomorphicAccuracy G Φ =
        ((∑ π : Equiv.Perm V, hitCount π : ℕ) : ℝ) /
          ((Fintype.card (Equiv.Perm V) : ℝ) * (Fintype.card V : ℝ)) := by
    rw [avgIsomorphicAccuracy]
    simp only [matchingAccuracy, ← Finset.sum_div, div_div, Nat.cast_sum, hitCount]
    ring
  have hsum_le :
      (∑ π : Equiv.Perm V, fiberSum π) ≤
        Fintype.card (Equiv.Perm V) * (Fintype.card (AutOrbits G) * Fintype.card A) := by
    calc ∑ π : Equiv.Perm V, fiberSum π
        ≤ ∑ _π : Equiv.Perm V, (Fintype.card (AutOrbits G) * Fintype.card A) :=
          Finset.sum_le_sum fun π _ ↦ hfiber_le π
      _ = Fintype.card (Equiv.Perm V) * (Fintype.card (AutOrbits G) * Fintype.card A) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hnat_le :
      (∑ π : Equiv.Perm V, hitCount π) ≤
        Fintype.card (Equiv.Perm V) * Fintype.card (AutOrbits G) := by
    have hmul :
        Fintype.card A * (∑ π : Equiv.Perm V, hitCount π) ≤
          Fintype.card A * (Fintype.card (Equiv.Perm V) * Fintype.card (AutOrbits G)) := by
      rw [hdouble]
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (Fintype.card_pos_iff.mpr ⟨1⟩)
  constructor
  · rw [havg_eq]
    have hcast :
        ((∑ π : Equiv.Perm V, hitCount π : ℕ) : ℝ) ≤
          (Fintype.card (Equiv.Perm V) : ℝ) * (Fintype.card (AutOrbits G) : ℝ) := by
      exact_mod_cast hnat_le
    rw [div_le_div_iff₀ (mul_pos hP_pos hV_pos) hV_pos]
    nlinarith
  · rw [havg_eq, div_eq_div_iff (ne_of_gt (mul_pos hP_pos hV_pos)) (ne_of_gt hV_pos),
      ← hfiber_eq_iff, ← hdouble]
    constructor
    · intro hreal
      have hreal' :
          ((∑ π : Equiv.Perm V, hitCount π : ℕ) : ℝ) =
            ((Fintype.card (Equiv.Perm V) * Fintype.card (AutOrbits G) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        nlinarith
      have hnat_eq : ∑ π : Equiv.Perm V, hitCount π =
          Fintype.card (Equiv.Perm V) * Fintype.card (AutOrbits G) := Nat.cast_injective hreal'
      rw [hnat_eq]
      ring
    · intro hnat
      have hnat' : ∑ π : Equiv.Perm V, hitCount π =
          Fintype.card (Equiv.Perm V) * Fintype.card (AutOrbits G) := by
        have hmul :
            Fintype.card A * (∑ π : Equiv.Perm V, hitCount π) =
              Fintype.card A * (Fintype.card (Equiv.Perm V) * Fintype.card (AutOrbits G)) := by
          linarith
        exact mul_left_cancel₀ (ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩)) hmul
      rw [hnat']
      push_cast
      ring

/-- Every isomorphism-producing algorithm attains the exact theoretical maximum average accuracy
`|AutOrbits G| / |V|`. -/
theorem avgIsomorphicAccuracy_eq_of_isIsoAlgorithm [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype (AutOrbits G)] {Φ : SimpleGraph V → Equiv.Perm V}
    (hΦ : IsIsoAlgorithm G Φ) :
    avgIsomorphicAccuracy G Φ = (Fintype.card (AutOrbits G) : ℝ) / (Fintype.card V : ℝ) := by
  rw [(avgIsomorphicAccuracy_le_orbits_div_card G Φ).2]
  intro π v
  have hmem : π⁻¹ * Φ (relabelGraph G π) ∈ autSubgroup G := by
    rw [mem_autSubgroup_iff]
    intro a b
    have h1 := hΦ π a b
    rw [relabelGraph_adj] at h1
    simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using h1
  exact MulAction.mem_orbit_iff.mpr ⟨⟨π⁻¹ * Φ (relabelGraph G π), hmem⟩, rfl⟩

/-- Vertex-transitive universality theorem (`main.tex:100, 486-493`): if `Aut(G)` acts transitively
on `V`, then EVERY unlabeled matching algorithm `Φ` achieves the exact same average accuracy
`1 / |V|`. -/
theorem avgIsomorphicAccuracy_eq_inv_card_of_vertexTransitive [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V)
    (hvt : ∀ u v : V, ∃ σ : autSubgroup G, σ.1 u = v)
    (Φ : SimpleGraph V → Equiv.Perm V) :
    avgIsomorphicAccuracy G Φ = 1 / (Fintype.card V : ℝ) := by
  classical
  have h1orb : Fintype.card (AutOrbits G) = 1 := by
    let v₀ : V := Classical.arbitrary V
    have hsub : Subsingleton (AutOrbits G) := by
      refine ⟨fun x y ↦ ?_⟩
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b =>
          apply Quotient.sound
          rcases hvt b a with ⟨σ, hσ⟩
          exact ⟨σ, hσ⟩
    have : Unique (AutOrbits G) :=
      { default := Quotient.mk _ v₀, uniq := fun x ↦ hsub.elim x _ }
    exact Fintype.card_unique
  have heq := (avgIsomorphicAccuracy_le_orbits_div_card G Φ).2.mpr fun π v ↦ by
    rcases hvt v (π⁻¹ (Φ (relabelGraph G π) v)) with ⟨σ, hσ⟩
    exact MulAction.mem_orbit_iff.mpr ⟨σ, hσ⟩
  rw [heq, h1orb, Nat.cast_one]

end OrbitAccuracyTheory

/-! ### Balanced Binary Trees (`\label{eq:gamma_th_BT}`, `main.tex:468-473`) -/

section BalancedBinaryTree

/-- Vertex type of a complete balanced binary tree of depth `h`: pairs `(d, i)` with level
`d ∈ {0, ..., h}` and index `i < 2^d`. -/
abbrev BinaryTreeVertex (h : ℕ) : Type :=
  Σ d : Fin (h + 1), Fin (2 ^ d.1)

/-- Number of vertices of a balanced binary tree of depth `h` is `2^(h + 1) - 1`
(`main.tex:468`). -/
theorem card_binaryTreeVertex (h : ℕ) : Fintype.card (BinaryTreeVertex h) = 2 ^ (h + 1) - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ n : ℕ, (∑ d : Fin (n + 1), 2 ^ d.1) = 2 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hge : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
      omega
  exact hsum h

/-- Complete balanced binary tree of depth `h` (`main.tex:468-473`). -/
def balancedBinaryTree (h : ℕ) : SimpleGraph (BinaryTreeVertex h) where
  Adj u v :=
    (u.1.1 + 1 = v.1.1 ∧ v.2.1 / 2 = u.2.1) ∨
      (v.1.1 + 1 = u.1.1 ∧ u.2.1 / 2 = v.2.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

instance instDecidableRelBalancedBinaryTree (h : ℕ) :
    DecidableRel (balancedBinaryTree h).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1.1 + 1 = v.1.1 ∧ v.2.1 / 2 = u.2.1) ∨ (v.1.1 + 1 = u.1.1 ∧ u.2.1 / 2 = v.2.1)))

/-- Root vertex `(0, 0)` of the balanced binary tree of depth `h`. -/
def binaryTreeRoot (h : ℕ) : BinaryTreeVertex h :=
  ⟨⟨0, Nat.zero_lt_succ h⟩, ⟨0, by simp⟩⟩

private def flipBits (c : ℕ → Bool) : (d : ℕ) → ℕ → ℕ
  | 0, i => i
  | d + 1, i => 2 * flipBits c d (i / 2) + if c d then 1 - i % 2 else i % 2

private theorem flipBits_lt (c : ℕ → Bool) (d : ℕ) {i : ℕ} (hi : i < 2 ^ d) :
    flipBits c d i < 2 ^ d := by
  induction d generalizing i with
  | zero => exact hi
  | succ d ih =>
    simp only [flipBits]
    have hdiv : i / 2 < 2 ^ d := by
      have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
      omega
    have hih := ih hdiv
    have hrem : (if c d then 1 - i % 2 else i % 2) < 2 := by
      cases c d <;> simp; omega
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    omega

private theorem flipBits_div_two (c : ℕ → Bool) (d i : ℕ) :
    flipBits c (d + 1) i / 2 = flipBits c d (i / 2) := by
  simp only [flipBits]
  have hrem : (if c d then 1 - i % 2 else i % 2) < 2 := by
    cases c d <;> simp; omega
  omega

private theorem flipBits_involutive (c : ℕ → Bool) (d i : ℕ) :
    flipBits c d (flipBits c d i) = i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    have hdiv : flipBits c (d + 1) i / 2 = flipBits c d (i / 2) := flipBits_div_two c d i
    have hmod : flipBits c (d + 1) i % 2 = if c d then 1 - i % 2 else i % 2 := by
      simp only [flipBits]
      cases c d <;> simp
    conv_lhs => rw [flipBits]
    rw [hdiv, ih (i / 2), hmod]
    cases c d
    · simp; omega
    · simp; omega

private theorem exists_flipBits_eq (d : ℕ) {i₁ i₂ : ℕ} (h1 : i₁ < 2 ^ d) (h2 : i₂ < 2 ^ d) :
    ∃ c : ℕ → Bool, flipBits c d i₁ = i₂ := by
  induction d generalizing i₁ i₂ with
  | zero =>
    refine ⟨fun _ ↦ false, ?_⟩
    simp only [flipBits]
    omega
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
    have h1' : i₁ / 2 < 2 ^ d := by omega
    have h2' : i₂ / 2 < 2 ^ d := by omega
    obtain ⟨c₀, hc₀⟩ := ih h1' h2'
    let c : ℕ → Bool := fun k ↦ if k = d then decide (i₁ % 2 ≠ i₂ % 2) else c₀ k
    have hagree : ∀ (k : ℕ) (x : ℕ), k ≤ d → flipBits c k x = flipBits c₀ k x := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ihk =>
        intro x hk
        have hne : k ≠ d := by omega
        simp only [flipBits, c, hne, ↓reduceIte, ihk (x / 2) (by omega)]
    refine ⟨c, ?_⟩
    simp only [flipBits, hagree d (i₁ / 2) le_rfl, hc₀]
    simp only [c, ↓reduceIte]
    by_cases hmod : i₁ % 2 = i₂ % 2
    · simp [hmod]; omega
    · simp [hmod]; omega

private def flipBitsAut (h : ℕ) (c : ℕ → Bool) : autSubgroup (balancedBinaryTree h) :=
  ⟨{ toFun := fun v ↦ ⟨v.1, ⟨flipBits c v.1.1 v.2.1, flipBits_lt c v.1.1 v.2.2⟩⟩
     invFun := fun v ↦ ⟨v.1, ⟨flipBits c v.1.1 v.2.1, flipBits_lt c v.1.1 v.2.2⟩⟩
     left_inv := fun ⟨d, i⟩ ↦ by
       refine Sigma.ext rfl (heq_of_eq (Fin.ext (flipBits_involutive c d.1 i.1)))
     right_inv := fun ⟨d, i⟩ ↦ by
       refine Sigma.ext rfl (heq_of_eq (Fin.ext (flipBits_involutive c d.1 i.1))) },
   by
     rw [mem_autSubgroup_iff]
     intro u v
     have hstep : ∀ (a b : BinaryTreeVertex h),
         (a.1.1 + 1 = b.1.1 ∧ flipBits c b.1.1 b.2.1 / 2 = flipBits c a.1.1 a.2.1) ↔
           (a.1.1 + 1 = b.1.1 ∧ b.2.1 / 2 = a.2.1) := by
       intro a b
       constructor
       · rintro ⟨hd, hdiv⟩
         refine ⟨hd, ?_⟩
         have hfl : flipBits c b.1.1 b.2.1 = flipBits c (a.1.1 + 1) b.2.1 := by rw [hd]
         rw [hfl, flipBits_div_two] at hdiv
         have hinv := congr_arg (flipBits c a.1.1) hdiv
         rwa [flipBits_involutive, flipBits_involutive] at hinv
       · rintro ⟨hd, hdiv⟩
         refine ⟨hd, ?_⟩
         have hfl : flipBits c b.1.1 b.2.1 = flipBits c (a.1.1 + 1) b.2.1 := by rw [hd]
         rw [hfl, flipBits_div_two, hdiv]
     simp only [balancedBinaryTree, Equiv.coe_fn_mk]
     exact or_congr (hstep u v) (hstep v u)⟩

private theorem balancedBinaryTree_degree_root {h : ℕ} (hh : 1 ≤ h) :
    (balancedBinaryTree h).degree (binaryTreeRoot h) = 2 := by
  rw [SimpleGraph.degree]
  let c0 : BinaryTreeVertex h := ⟨⟨1, by omega⟩, ⟨0, by norm_num⟩⟩
  let c1 : BinaryTreeVertex h := ⟨⟨1, by omega⟩, ⟨1, by norm_num⟩⟩
  have hset : (balancedBinaryTree h).neighborFinset (binaryTreeRoot h) = {c0, c1} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [balancedBinaryTree, binaryTreeRoot, Finset.mem_insert, Finset.mem_singleton, c0, c1]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · rcases v with ⟨⟨d, hd⟩, ⟨i, hi⟩⟩
        simp only at h1
        obtain rfl : d = 1 := by omega
        have hi2 : i = 0 ∨ i = 1 := by simp only [pow_one] at hi; omega
        rcases hi2 with rfl | rfl
        · left; rfl
        · right; rfl
      · omega
    · rintro (rfl | rfl) <;> left <;> simp
  rw [hset, Finset.card_pair]
  intro heq
  have hval := congr_arg (fun v : BinaryTreeVertex h ↦ v.2.1) heq
  simp [c0, c1] at hval

private theorem balancedBinaryTree_degree_ne_two {h : ℕ} (v : BinaryTreeVertex h)
    (hne : v ≠ binaryTreeRoot h) :
    (balancedBinaryTree h).degree v ≠ 2 := by
  have hd_pos : 0 < v.1.1 := by
    by_contra h0
    apply hne
    rcases v with ⟨⟨d, hd⟩, ⟨i, hi⟩⟩
    simp only at h0
    obtain rfl : d = 0 := by omega
    obtain rfl : i = 0 := by simp only [pow_zero] at hi; omega
    rfl
  have hpar_lt : v.1.1 - 1 < h + 1 := by have := v.1.2; omega
  have hpar_div : v.2.1 / 2 < 2 ^ (v.1.1 - 1) := by
    have hlt : v.2.1 < 2 ^ v.1.1 := v.2.2
    have hpow : 2 ^ v.1.1 = 2 ^ (v.1.1 - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
    omega
  let par : BinaryTreeVertex h := ⟨⟨v.1.1 - 1, hpar_lt⟩, ⟨v.2.1 / 2, hpar_div⟩⟩
  by_cases hleaf : v.1.1 = h
  · have hset : (balancedBinaryTree h).neighborFinset v = {par} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [balancedBinaryTree, Finset.mem_singleton, par]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, hdiv⟩)
        · have := w.1.2; omega
        · rcases w with ⟨⟨dw, hdw⟩, ⟨iw, hiw⟩⟩
          simp only at h1 hdiv
          obtain rfl : dw = v.1.1 - 1 := by omega
          obtain rfl : iw = v.2.1 / 2 := hdiv.symm
          rfl
      · rintro rfl
        right
        exact ⟨by dsimp; omega, rfl⟩
    rw [SimpleGraph.degree, hset, Finset.card_singleton]
    omega
  · have hlt_h : v.1.1 + 1 < h + 1 := by have := v.1.2; omega
    let cl : BinaryTreeVertex h :=
      ⟨⟨v.1.1 + 1, hlt_h⟩, ⟨2 * v.2.1, by
        have hlt : v.2.1 < 2 ^ v.1.1 := v.2.2
        have hpow : 2 ^ (v.1.1 + 1) = 2 * 2 ^ v.1.1 := pow_succ' 2 v.1.1
        dsimp; omega⟩⟩
    let cr : BinaryTreeVertex h :=
      ⟨⟨v.1.1 + 1, hlt_h⟩, ⟨2 * v.2.1 + 1, by
        have hlt : v.2.1 < 2 ^ v.1.1 := v.2.2
        have hpow : 2 ^ (v.1.1 + 1) = 2 * 2 ^ v.1.1 := pow_succ' 2 v.1.1
        dsimp; omega⟩⟩
    have hset : (balancedBinaryTree h).neighborFinset v = {par, cl, cr} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [balancedBinaryTree, Finset.mem_insert, Finset.mem_singleton, par, cl, cr]
      constructor
      · rintro (⟨h1, hdiv⟩ | ⟨h1, hdiv⟩)
        · rcases w with ⟨⟨dw, hdw⟩, ⟨iw, hiw⟩⟩
          simp only at h1 hdiv
          obtain rfl : dw = v.1.1 + 1 := h1.symm
          have hiw2 : iw = 2 * v.2.1 ∨ iw = 2 * v.2.1 + 1 := by omega
          rcases hiw2 with rfl | rfl
          · right; left; rfl
          · right; right; rfl
        · rcases w with ⟨⟨dw, hdw⟩, ⟨iw, hiw⟩⟩
          simp only at h1 hdiv
          obtain rfl : dw = v.1.1 - 1 := by omega
          obtain rfl : iw = v.2.1 / 2 := hdiv.symm
          left; rfl
      · rintro (rfl | rfl | rfl)
        · right; exact ⟨by dsimp; omega, rfl⟩
        · left; exact ⟨rfl, by dsimp; omega⟩
        · left; exact ⟨rfl, by dsimp; omega⟩
    have hne_pc : par ≠ cl := fun heq ↦ by
      have := congr_arg (fun x : BinaryTreeVertex h ↦ x.1.1) heq
      simp only [par, cl] at this; omega
    have hne_pr : par ≠ cr := fun heq ↦ by
      have := congr_arg (fun x : BinaryTreeVertex h ↦ x.1.1) heq
      simp only [par, cr] at this; omega
    have hne_cr : cl ≠ cr := fun heq ↦ by
      have := congr_arg (fun x : BinaryTreeVertex h ↦ x.2.1) heq
      simp only [cl, cr] at this; omega
    rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem (by simp [hne_pc, hne_pr]),
      Finset.card_pair hne_cr]
    omega

private theorem balancedBinaryTree_dist_root (h : ℕ) (v : BinaryTreeVertex h) :
    (balancedBinaryTree h).dist (binaryTreeRoot h) v = v.1.1 := by
  have hle_walk : ∀ {a b : BinaryTreeVertex h} (p : (balancedBinaryTree h).Walk a b),
      b.1.1 ≤ a.1.1 + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      simp only [SimpleGraph.Walk.length_cons]
      rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hex_walk : ∀ (d : ℕ) (hd : d < h + 1) (i : Fin (2 ^ d)),
      ∃ p : (balancedBinaryTree h).Walk (binaryTreeRoot h) ⟨⟨d, hd⟩, i⟩, p.length = d := by
    intro d
    induction d with
    | zero =>
      intro hd i
      have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
      subst hi
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ d ih =>
      intro hd i
      have hdiv : i.1 / 2 < 2 ^ d := by
        have hi : i.1 < 2 ^ (d + 1) := i.2
        have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
        omega
      obtain ⟨p, hp⟩ := ih (by omega) ⟨i.1 / 2, hdiv⟩
      have hadj : (balancedBinaryTree h).Adj ⟨⟨d, by omega⟩, ⟨i.1 / 2, hdiv⟩⟩ ⟨⟨d + 1, hd⟩, i⟩ :=
        Or.inl ⟨rfl, rfl⟩
      refine ⟨p.concat hadj, ?_⟩
      simp [hp]
  rcases v with ⟨⟨d, hd⟩, i⟩
  obtain ⟨p, hp⟩ := hex_walk d hd i
  have hupper : (balancedBinaryTree h).dist (binaryTreeRoot h) ⟨⟨d, hd⟩, i⟩ ≤ d := by
    have hle := SimpleGraph.dist_le p
    omega
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hlower : d ≤ (balancedBinaryTree h).dist (binaryTreeRoot h) ⟨⟨d, hd⟩, i⟩ := by
    have hqle := hle_walk q
    have hroot : (binaryTreeRoot h).1.1 = 0 := rfl
    rw [hroot, zero_add, hq] at hqle
    exact hqle
  exact le_antisymm hupper hlower

/-- Exact orbit count of the balanced binary tree of depth `h`: `|AutOrbits (T_h)| = h + 1`. -/
theorem card_autOrbits_balancedBinaryTree (h : ℕ) [Fintype (AutOrbits (balancedBinaryTree h))] :
    Fintype.card (AutOrbits (balancedBinaryTree h)) = h + 1 := by
  have hfix : ∀ (σ : autSubgroup (balancedBinaryTree h)),
      σ.1 (binaryTreeRoot h) = binaryTreeRoot h := by
    intro σ
    by_cases hh : h = 0
    · subst hh
      rcases σ.1 (binaryTreeRoot 0) with ⟨⟨d, hd⟩, ⟨i, hi⟩⟩
      have hd0 : d = 0 := by omega
      subst hd0
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rfl
    · have hh1 : 1 ≤ h := by omega
      by_contra hne
      have hdeg := SimpleGraph.Iso.degree_eq (autSubgroupToIso (balancedBinaryTree h) σ)
        (binaryTreeRoot h)
      rw [balancedBinaryTree_degree_root hh1] at hdeg
      exact balancedBinaryTree_degree_ne_two (σ.1 (binaryTreeRoot h)) hne hdeg
  have hdepth : ∀ (σ : autSubgroup (balancedBinaryTree h)) (v : BinaryTreeVertex h),
      (σ.1 v).1 = v.1 := by
    intro σ v
    apply Fin.ext
    have hdist := SimpleGraph.Iso.dist_eq (autSubgroupToIso (balancedBinaryTree h) σ)
      (binaryTreeRoot h) v
    change (balancedBinaryTree h).dist (σ.1 (binaryTreeRoot h)) (σ.1 v) =
      (balancedBinaryTree h).dist (binaryTreeRoot h) v at hdist
    rw [hfix σ, balancedBinaryTree_dist_root, balancedBinaryTree_dist_root] at hdist
    exact hdist
  let e : AutOrbits (balancedBinaryTree h) ≃ Fin (h + 1) :=
    { toFun := Quotient.lift (fun v : BinaryTreeVertex h ↦ v.1) fun a b hab ↦ by
        rcases hab with ⟨σ, rfl⟩
        exact hdepth σ b
      invFun := fun d ↦ Quotient.mk _ ⟨d, ⟨0, Nat.two_pow_pos d.1⟩⟩
      left_inv := fun q ↦ by
        induction q using Quotient.ind with
        | _ v =>
          apply Quotient.sound
          obtain ⟨c, hc⟩ := exists_flipBits_eq v.1.1 v.2.2 (Nat.two_pow_pos v.1.1)
          refine ⟨flipBitsAut h c, ?_⟩
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hc))
      right_inv := fun d ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Analytical maximal average isomorphic matching accuracy for balanced binary trees of depth `h`
(`\label{eq:gamma_th_BT}`, `main.tex:471`):
`γ_BT(h) = (h + 1) / (2^(h + 1) - 1)`. -/
theorem balancedBinaryTree_max_avgIsomorphicAccuracy (h : ℕ) :
    (∀ Φ : SimpleGraph (BinaryTreeVertex h) → Equiv.Perm (BinaryTreeVertex h),
      avgIsomorphicAccuracy (balancedBinaryTree h) Φ ≤
        ((h + 1 : ℕ) : ℝ) / ((2 ^ (h + 1) - 1 : ℕ) : ℝ)) ∧
    (∀ Φ : SimpleGraph (BinaryTreeVertex h) → Equiv.Perm (BinaryTreeVertex h),
      IsIsoAlgorithm (balancedBinaryTree h) Φ →
      avgIsomorphicAccuracy (balancedBinaryTree h) Φ =
        ((h + 1 : ℕ) : ℝ) / ((2 ^ (h + 1) - 1 : ℕ) : ℝ)) := by
  classical
  have : Nonempty (BinaryTreeVertex h) := ⟨binaryTreeRoot h⟩
  constructor
  · intro Φ
    have hle := (avgIsomorphicAccuracy_le_orbits_div_card (balancedBinaryTree h) Φ).1
    rwa [card_autOrbits_balancedBinaryTree h, card_binaryTreeVertex h] at hle
  · intro Φ hΦ
    have heq := avgIsomorphicAccuracy_eq_of_isIsoAlgorithm (balancedBinaryTree h) hΦ
    rwa [card_autOrbits_balancedBinaryTree h, card_binaryTreeVertex h] at heq

end BalancedBinaryTree

/-! ### Star-Branched Graphs (`\label{eq:gamma_th_SB}`, `main.tex:477-484`) -/

section StarBranchedGraph

/-- Vertex type of a star-branched graph with `k` branches of length `β`: `none` is the central
vertex, and `some (b, j)` is the vertex at distance `j + 1` along branch `b`. -/
abbrev StarBranchedVertex (k β : ℕ) : Type :=
  Option (Fin k × Fin β)

/-- Number of vertices of a star-branched graph with `k` branches of length `β` is `k * β + 1`
(`main.tex:477`). -/
theorem card_starBranchedVertex (k β : ℕ) :
    Fintype.card (StarBranchedVertex k β) = k * β + 1 := by
  simp

/-- Star-branched graph `S_{k, β}` with `k` branches of length `β` (`main.tex:477-484`). -/
@[expose] def starBranchedGraph (k β : ℕ) : SimpleGraph (StarBranchedVertex k β) where
  Adj u v :=
    match u, v with
    | none, some (_, j) => j.1 = 0
    | some (_, j), none => j.1 = 0
    | some (b₁, j₁), some (b₂, j₂) => b₁ = b₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)
    | none, none => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some p => rcases h.2 with h1 | h1 <;> omega⟩

instance instDecidableRelStarBranchedGraph (k β : ℕ) :
    DecidableRel (starBranchedGraph k β).Adj
  | none, none => isFalse id
  | none, some (_, j) => inferInstanceAs (Decidable (j.1 = 0))
  | some (_, j), none => inferInstanceAs (Decidable (j.1 = 0))
  | some (b₁, j₁), some (b₂, j₂) =>
    inferInstanceAs (Decidable (b₁ = b₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)))

private def branchPermAut (k β : ℕ) (τ : Equiv.Perm (Fin k)) :
    autSubgroup (starBranchedGraph k β) :=
  ⟨{ toFun := fun v ↦ v.map fun p ↦ (τ p.1, p.2)
     invFun := fun v ↦ v.map fun p ↦ (τ.symm p.1, p.2)
     left_inv := fun v ↦ by cases v <;> simp
     right_inv := fun v ↦ by cases v <;> simp },
   by
     rw [mem_autSubgroup_iff]
     intro u v
     cases u <;> cases v <;> simp [starBranchedGraph]⟩

private theorem starBranchedGraph_degree_center {k β : ℕ} (hβ : 1 ≤ β) :
    (starBranchedGraph k β).degree (none : StarBranchedVertex k β) = k := by
  rw [SimpleGraph.degree]
  have hset :
      (starBranchedGraph k β).neighborFinset none =
        Finset.univ.image fun b : Fin k ↦ (some (b, ⟨0, hβ⟩) : StarBranchedVertex k β) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    cases v with
    | none => simp [starBranchedGraph]
    | some p =>
      rcases p with ⟨bp, jp⟩
      simp only [starBranchedGraph, Option.some.injEq, Prod.mk.injEq]
      constructor
      · intro h0
        exact ⟨bp, rfl, (Fin.ext h0).symm⟩
      · rintro ⟨b, _, hj⟩
        simp [← hj]
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact (Prod.mk.inj (Option.some.inj hab)).1

private theorem starBranchedGraph_degree_branch_le_two {k β : ℕ} (p : Fin k × Fin β) :
    (starBranchedGraph k β).degree (some p) ≤ 2 := by
  rcases p with ⟨bp, jp⟩
  rw [SimpleGraph.degree]
  by_cases hj0 : jp.1 = 0
  · by_cases hβ1 : β = 1
    · have hset : (starBranchedGraph k β).neighborFinset (some (bp, jp)) = {none} := by
        ext v
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_singleton]
        cases v with
        | none => simp [starBranchedGraph, hj0]
        | some q =>
          rcases q with ⟨bq, jq⟩
          simp only [starBranchedGraph, reduceCtorEq, iff_false]
          have := jq.2
          rintro ⟨_, h1 | h1⟩ <;> omega
      rw [hset, Finset.card_singleton]
      omega
    · have h1lt : 1 < β := by have := jp.2; omega
      have hset :
          (starBranchedGraph k β).neighborFinset (some (bp, jp)) =
            {none, some (bp, ⟨1, h1lt⟩)} := by
        ext v
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases v with
        | none => simp [starBranchedGraph, hj0]
        | some q =>
          rcases q with ⟨bq, jq⟩
          simp only [starBranchedGraph, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, false_or]
          constructor
          · rintro ⟨hb, h1 | h1⟩
            · exact ⟨hb.symm, Fin.ext (by dsimp; omega)⟩
            · omega
          · rintro ⟨hb, hj⟩
            rw [← hb, hj]
            exact ⟨rfl, Or.inl (by dsimp; omega)⟩
      rw [hset]
      exact Finset.card_le_two
  · by_cases hlast : jp.1 + 1 = β
    · have hset :
          (starBranchedGraph k β).neighborFinset (some (bp, jp)) =
            {some (bp, ⟨jp.1 - 1, by have := jp.2; omega⟩)} := by
        ext v
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_singleton]
        cases v with
        | none => simp [starBranchedGraph, hj0]
        | some q =>
          rcases q with ⟨bq, jq⟩
          simp only [starBranchedGraph, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨hb, h1 | h1⟩
            · have := jq.2; omega
            · exact ⟨hb.symm, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨hb, hj⟩
            rw [← hb, hj]
            exact ⟨rfl, Or.inr (by dsimp; omega)⟩
      rw [hset, Finset.card_singleton]
      omega
    · have hnext : jp.1 + 1 < β := by have := jp.2; omega
      have hset :
          (starBranchedGraph k β).neighborFinset (some (bp, jp)) =
            {some (bp, ⟨jp.1 - 1, by have := jp.2; omega⟩), some (bp, ⟨jp.1 + 1, hnext⟩)} := by
        ext v
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases v with
        | none => simp [starBranchedGraph, hj0]
        | some q =>
          rcases q with ⟨bq, jq⟩
          simp only [starBranchedGraph, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨hb, h1 | h1⟩
            · right; exact ⟨hb.symm, Fin.ext h1.symm⟩
            · left; exact ⟨hb.symm, Fin.ext (by dsimp; omega)⟩
          · rintro (⟨hb, hj⟩ | ⟨hb, hj⟩)
            · rw [← hb, hj]; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
            · rw [← hb, hj]; exact ⟨rfl, Or.inl rfl⟩
      rw [hset]
      exact Finset.card_le_two

private theorem starBranchedGraph_degree_eq_one_iff {k β : ℕ} (hk : 2 ≤ k) (hβ : 1 ≤ β)
    (v : StarBranchedVertex k β) :
    (starBranchedGraph k β).degree v = 1 ↔ ∃ b : Fin k, v = some (b, ⟨β - 1, by omega⟩) := by
  cases v with
  | none =>
    rw [starBranchedGraph_degree_center hβ]
    simp only [reduceCtorEq, exists_false, iff_false]
    omega
  | some p =>
    rcases p with ⟨bp, jp⟩
    constructor
    · intro hdeg
      by_contra hnot
      have hne : jp.1 + 1 ≠ β := by
        intro heq
        apply hnot
        exact ⟨bp, congrArg some (Prod.ext rfl (Fin.ext (by dsimp; omega)))⟩
      have hnext : jp.1 + 1 < β := by have := jp.2; omega
      by_cases hj0 : jp.1 = 0
      · have hmem1 :
            (none : StarBranchedVertex k β) ∈
              (starBranchedGraph k β).neighborFinset (some (bp, jp)) := by
          rw [SimpleGraph.mem_neighborFinset]; exact hj0
        have hmem2 :
            some (bp, ⟨1, by omega⟩) ∈
              (starBranchedGraph k β).neighborFinset (some (bp, jp)) := by
          rw [SimpleGraph.mem_neighborFinset]; exact ⟨rfl, Or.inl (by dsimp; omega)⟩
        have hsub : ({none, some (bp, ⟨1, by omega⟩)} : Finset _) ⊆
            (starBranchedGraph k β).neighborFinset (some (bp, jp)) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ (starBranchedGraph k β).degree (some (bp, jp)) := by
          rw [SimpleGraph.degree]
          calc 2 = ({none, some (bp, ⟨1, by omega⟩)} : Finset (StarBranchedVertex k β)).card := by
                rw [Finset.card_pair (by simp)]
            _ ≤ ((starBranchedGraph k β).neighborFinset (some (bp, jp))).card :=
                Finset.card_le_card hsub
        omega
      · have hmem1 : some (bp, ⟨jp.1 - 1, by have := jp.2; omega⟩) ∈
            (starBranchedGraph k β).neighborFinset (some (bp, jp)) := by
          rw [SimpleGraph.mem_neighborFinset]; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
        have hmem2 : some (bp, ⟨jp.1 + 1, hnext⟩) ∈
            (starBranchedGraph k β).neighborFinset (some (bp, jp)) := by
          rw [SimpleGraph.mem_neighborFinset]; exact ⟨rfl, Or.inl rfl⟩
        have hne12 : (some (bp, ⟨jp.1 - 1, by have := jp.2; omega⟩) : StarBranchedVertex k β) ≠
            some (bp, ⟨jp.1 + 1, hnext⟩) := by
          intro heq
          have := congr_arg (fun x : Fin β ↦ x.1) (Prod.mk.inj (Option.some.inj heq)).2
          dsimp at this; omega
        have hsub :
            ({some (bp, ⟨jp.1 - 1, by have := jp.2; omega⟩),
              some (bp, ⟨jp.1 + 1, hnext⟩)} : Finset _) ⊆
              (starBranchedGraph k β).neighborFinset (some (bp, jp)) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ (starBranchedGraph k β).degree (some (bp, jp)) := by
          rw [SimpleGraph.degree]
          calc 2 = ({some (bp, ⟨jp.1 - 1, by have := jp.2; omega⟩),
                some (bp, ⟨jp.1 + 1, hnext⟩)} : Finset (StarBranchedVertex k β)).card :=
                (Finset.card_pair hne12).symm
            _ ≤ ((starBranchedGraph k β).neighborFinset (some (bp, jp))).card :=
                Finset.card_le_card hsub
        omega
    · rintro ⟨b, heq⟩
      have hp : (bp, jp) = (b, ⟨β - 1, by omega⟩) := Option.some.inj heq
      rw [hp, SimpleGraph.degree]
      by_cases hβ1 : β = 1
      · have hset :
            (starBranchedGraph k β).neighborFinset (some (b, ⟨β - 1, by omega⟩)) = {none} := by
          ext v
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_singleton]
          cases v with
          | none => simp [starBranchedGraph]; omega
          | some q =>
            rcases q with ⟨bq, jq⟩
            simp only [starBranchedGraph, reduceCtorEq, iff_false]
            have := jq.2
            rintro ⟨_, h1 | h1⟩ <;> omega
        rw [hset, Finset.card_singleton]
      · have hset :
            (starBranchedGraph k β).neighborFinset (some (b, ⟨β - 1, by omega⟩)) =
              {some (b, ⟨β - 2, by omega⟩)} := by
          ext v
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_singleton]
          cases v with
          | none => simp [starBranchedGraph]; omega
          | some q =>
            rcases q with ⟨bq, jq⟩
            simp only [starBranchedGraph, Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨hb, h1 | h1⟩
              · have := jq.2; omega
              · exact ⟨hb.symm, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨hb, hj⟩
              rw [← hb, hj]
              exact ⟨rfl, Or.inr (by dsimp; omega)⟩
        rw [hset, Finset.card_singleton]

private def sbDepth {k β : ℕ} : StarBranchedVertex k β → ℕ
  | none => 0
  | some (_, j) => j.1 + 1

private theorem starBranchedGraph_dist_center (k β : ℕ) (v : StarBranchedVertex k β) :
    (starBranchedGraph k β).dist none v = sbDepth v := by
  have hle_walk : ∀ {a b : StarBranchedVertex k β} (p : (starBranchedGraph k β).Walk a b),
      sbDepth b ≤ sbDepth a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hstep : sbDepth y ≤ sbDepth x + 1 := by
        cases x <;> cases y <;> simp only [starBranchedGraph, sbDepth] at hxy ⊢
        · omega
        · omega
        · rcases hxy.2 with h1 | h1 <;> omega
      omega
  have hex_walk : ∀ (b : Fin k) (j : ℕ) (hj : j < β),
      ∃ p : (starBranchedGraph k β).Walk none (some (b, ⟨j, hj⟩)), p.length = j + 1 := by
    intro b j
    induction j with
    | zero =>
      intro hj
      have hadj : (starBranchedGraph k β).Adj none (some (b, ⟨0, hj⟩)) := rfl
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : (starBranchedGraph k β).Adj
          (some (b, ⟨j, by omega⟩)) (some (b, ⟨j + 1, hj⟩)) := ⟨rfl, Or.inl rfl⟩
      refine ⟨p.concat hadj, ?_⟩
      simp [hp]
  cases v with
  | none => simp [sbDepth]
  | some p =>
    rcases p with ⟨b, ⟨j, hj⟩⟩
    obtain ⟨w, hw⟩ := hex_walk b j hj
    have hupper : (starBranchedGraph k β).dist none (some (b, ⟨j, hj⟩)) ≤ j + 1 := by
      have hle := SimpleGraph.dist_le w
      omega
    obtain ⟨q, hq⟩ := w.reachable.exists_walk_length_eq_dist
    have hlower : j + 1 ≤ (starBranchedGraph k β).dist none (some (b, ⟨j, hj⟩)) := by
      have hqle := hle_walk q
      simp only [sbDepth, zero_add] at hqle
      omega
    exact le_antisymm hupper hlower

private theorem starBranchedGraph_dist_leaf_two {β : ℕ} (hβ : 1 ≤ β) (b₀ : Fin 2)
    (v : StarBranchedVertex 2 β) :
    (starBranchedGraph 2 β).dist v (some (b₀, ⟨β - 1, by omega⟩)) =
      match v with
      | none => β
      | some (b, j) => if b = b₀ then β - 1 - j.1 else j.1 + 1 + β := by
  let coord : StarBranchedVertex 2 β → ℤ := fun x ↦
    match x with
    | none => 0
    | some (b, j) => if b = b₀ then (j.1 + 1 : ℤ) else -(j.1 + 1 : ℤ)
  have hcoord_step : ∀ {x y : StarBranchedVertex 2 β},
      (starBranchedGraph 2 β).Adj x y → |coord x - coord y| ≤ 1 := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hxy
      | some q =>
        simp only [starBranchedGraph] at hxy
        simp only [coord, hxy, Nat.cast_zero, zero_add]
        split_ifs <;> norm_num
    | some p =>
      cases y with
      | none =>
        simp only [starBranchedGraph] at hxy
        simp only [coord, hxy, Nat.cast_zero, zero_add]
        split_ifs <;> norm_num
      | some q =>
        rcases hxy with ⟨hb, h1 | h1⟩
        · simp only [coord, hb]
          split_ifs
          · have : (q.2.1 : ℤ) = (p.2.1 : ℤ) + 1 := by omega
            rw [this]; norm_num
          · have : (q.2.1 : ℤ) = (p.2.1 : ℤ) + 1 := by omega
            rw [this]; norm_num
        · simp only [coord, hb]
          split_ifs
          · have : (p.2.1 : ℤ) = (q.2.1 : ℤ) + 1 := by omega
            rw [this]; norm_num
          · have : (p.2.1 : ℤ) = (q.2.1 : ℤ) + 1 := by omega
            rw [this]; norm_num
  have hcoord_walk : ∀ {x y : StarBranchedVertex 2 β} (p : (starBranchedGraph 2 β).Walk x y),
      |coord x - coord y| ≤ (p.length : ℤ) := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hcoord_step hxy
      calc |coord x - coord z| = |(coord x - coord y) + (coord y - coord z)| := by ring_nf
        _ ≤ |coord x - coord y| + |coord y - coord z| := abs_add_le _ _
        _ ≤ 1 + (p.length : ℤ) := add_le_add h1 ih
        _ = (p.length : ℤ) + 1 := by ring
  have hwalk_same : ∀ (b : Fin 2) (j₁ j₂ : ℕ) (h1 : j₁ < β) (h2 : j₂ < β) (hle : j₁ ≤ j₂),
      ∃ p : (starBranchedGraph 2 β).Walk (some (b, ⟨j₁, h1⟩)) (some (b, ⟨j₂, h2⟩)),
        p.length = j₂ - j₁ := by
    intro b j₁ j₂ h1 h2 hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ d ih =>
      obtain ⟨p, hp⟩ := ih (by omega) (by omega)
      have hadj : (starBranchedGraph 2 β).Adj
          (some (b, ⟨j₁ + d, by omega⟩)) (some (b, ⟨j₁ + d + 1, h2⟩)) := ⟨rfl, Or.inl rfl⟩
      exact ⟨p.concat hadj, by simp [hp]⟩
  have hreach_center : ∀ x : StarBranchedVertex 2 β, (starBranchedGraph 2 β).Reachable none x := by
    intro x
    cases x with
    | none => exact SimpleGraph.Reachable.refl none
    | some p =>
      obtain ⟨w, _⟩ := hwalk_same p.1 0 p.2.1 hβ p.2.2 (Nat.zero_le _)
      have hadj : (starBranchedGraph 2 β).Adj none (some (p.1, ⟨0, hβ⟩)) := rfl
      exact (SimpleGraph.Walk.cons hadj w).reachable
  have hreach_leaf :
      (starBranchedGraph 2 β).Reachable v (some (b₀, ⟨β - 1, by omega⟩)) :=
    (hreach_center v).symm.trans (hreach_center (some (b₀, ⟨β - 1, by omega⟩)))
  obtain ⟨q, hq⟩ := hreach_leaf.exists_walk_length_eq_dist
  have hlow_int := hcoord_walk q
  rw [hq] at hlow_int
  cases v with
  | none =>
    have hupper : (starBranchedGraph 2 β).dist none (some (b₀, ⟨β - 1, by omega⟩)) ≤ β := by
      rw [starBranchedGraph_dist_center]
      simp only [sbDepth]
      omega
    have hlower : β ≤ (starBranchedGraph 2 β).dist none (some (b₀, ⟨β - 1, by omega⟩)) := by
      simp only [coord, ↓reduceIte] at hlow_int
      have hpos : (0 : ℤ) ≤ ((β - 1 : ℕ) : ℤ) + 1 := by positivity
      rw [zero_sub, abs_neg, abs_of_nonneg hpos] at hlow_int
      omega
    exact le_antisymm hupper hlower
  | some p =>
    rcases p with ⟨b, ⟨j, hj⟩⟩
    by_cases hbb : b = b₀
    · subst hbb
      obtain ⟨w, hw⟩ := hwalk_same b j (β - 1) hj (by omega) (by omega)
      have hupper :
          (starBranchedGraph 2 β).dist (some (b, ⟨j, hj⟩)) (some (b, ⟨β - 1, by omega⟩)) ≤
            β - 1 - j := by
        have hle := SimpleGraph.dist_le w
        omega
      have hlower :
          β - 1 - j ≤
            (starBranchedGraph 2 β).dist (some (b, ⟨j, hj⟩)) (some (b, ⟨β - 1, by omega⟩)) := by
        simp only [coord, ↓reduceIte] at hlow_int
        have hneg : ((j : ℤ) + 1) - (((β - 1 : ℕ) : ℤ) + 1) = -((β - 1 - j : ℕ) : ℤ) := by omega
        rw [hneg, abs_neg, abs_of_nonneg (by positivity)] at hlow_int
        omega
      simpa using le_antisymm hupper hlower
    · have hupper :
          (starBranchedGraph 2 β).dist (some (b, ⟨j, hj⟩)) (some (b₀, ⟨β - 1, by omega⟩)) ≤
            j + 1 + β := by
        obtain ⟨w1, hw1⟩ := hwalk_same b 0 j hβ hj (Nat.zero_le _)
        obtain ⟨w2, hw2⟩ := hwalk_same b₀ 0 (β - 1) hβ (by omega) (Nat.zero_le _)
        have ha1 : (starBranchedGraph 2 β).Adj none (some (b, ⟨0, hβ⟩)) := rfl
        have ha2 : (starBranchedGraph 2 β).Adj none (some (b₀, ⟨0, hβ⟩)) := rfl
        let p1 := (SimpleGraph.Walk.cons ha1 w1).reverse
        let p2 := SimpleGraph.Walk.cons ha2 w2
        have hle := SimpleGraph.dist_le (p1.append p2)
        simp only [SimpleGraph.Walk.length_append, p1, p2, SimpleGraph.Walk.length_reverse,
          SimpleGraph.Walk.length_cons, hw1, hw2] at hle
        omega
      have hlower :
          j + 1 + β ≤
            (starBranchedGraph 2 β).dist (some (b, ⟨j, hj⟩)) (some (b₀, ⟨β - 1, by omega⟩)) := by
        simp only [coord, hbb, ↓reduceIte] at hlow_int
        have hneg : -((j : ℤ) + 1) - (((β - 1 : ℕ) : ℤ) + 1) = -((j + 1 + β : ℕ) : ℤ) := by omega
        rw [hneg, abs_neg, abs_of_nonneg (by positivity)] at hlow_int
        omega
      simpa [hbb] using le_antisymm hupper hlower

/-- Exact orbit count of the star-branched graph `S_{k, β}` when `k ≥ 2` or `β = 0`:
`|AutOrbits (S_{k, β})| = β + 1`. -/
theorem card_autOrbits_starBranchedGraph {k β : ℕ} (hk : 2 ≤ k ∨ β = 0)
    [Fintype (AutOrbits (starBranchedGraph k β))] :
    Fintype.card (AutOrbits (starBranchedGraph k β)) = β + 1 := by
  have hfix : ∀ (σ : autSubgroup (starBranchedGraph k β)), σ.1 none = none := by
    intro σ
    by_cases hβ0 : β = 0
    · subst hβ0
      cases h : σ.1 none with
      | none => rfl
      | some p => exact Fin.elim0 p.2
    · have hβ1 : 1 ≤ β := by omega
      have hk2 : 2 ≤ k := hk.resolve_right hβ0
      by_cases hk3 : 3 ≤ k
      · by_contra hne
        cases h : σ.1 none with
        | none => exact hne h
        | some p =>
          have hdeg := SimpleGraph.Iso.degree_eq (autSubgroupToIso (starBranchedGraph k β) σ) none
          change (starBranchedGraph k β).degree (σ.1 none) =
            (starBranchedGraph k β).degree none at hdeg
          rw [h, starBranchedGraph_degree_center hβ1] at hdeg
          have hle := starBranchedGraph_degree_branch_le_two p
          omega
      · have hk_eq : k = 2 := by omega
        subst hk_eq
        let l0 : StarBranchedVertex 2 β := some (0, ⟨β - 1, by omega⟩)
        let l1 : StarBranchedVertex 2 β := some (1, ⟨β - 1, by omega⟩)
        have hl0_deg : (starBranchedGraph 2 β).degree (σ.1 l0) = 1 := by
          have hdeg := SimpleGraph.Iso.degree_eq (autSubgroupToIso (starBranchedGraph 2 β) σ) l0
          change (starBranchedGraph 2 β).degree (σ.1 l0) = (starBranchedGraph 2 β).degree l0 at hdeg
          rw [hdeg, starBranchedGraph_degree_eq_one_iff (by omega) hβ1]
          exact ⟨0, rfl⟩
        have hl1_deg : (starBranchedGraph 2 β).degree (σ.1 l1) = 1 := by
          have hdeg := SimpleGraph.Iso.degree_eq (autSubgroupToIso (starBranchedGraph 2 β) σ) l1
          change (starBranchedGraph 2 β).degree (σ.1 l1) = (starBranchedGraph 2 β).degree l1 at hdeg
          rw [hdeg, starBranchedGraph_degree_eq_one_iff (by omega) hβ1]
          exact ⟨1, rfl⟩
        obtain ⟨b0, hb0⟩ := (starBranchedGraph_degree_eq_one_iff (by omega) hβ1 (σ.1 l0)).mp hl0_deg
        obtain ⟨b1, hb1⟩ := (starBranchedGraph_degree_eq_one_iff (by omega) hβ1 (σ.1 l1)).mp hl1_deg
        have hbne : b0 ≠ b1 := by
          intro heq
          have hlne : l0 ≠ l1 := by intro h; simp [l0, l1] at h
          apply hlne
          apply σ.1.injective
          rw [hb0, hb1, heq]
        have hd0 : (starBranchedGraph 2 β).dist (σ.1 none) (some (b0, ⟨β - 1, by omega⟩)) = β := by
          rw [← hb0]
          have hdist := SimpleGraph.Iso.dist_eq (autSubgroupToIso (starBranchedGraph 2 β) σ) none l0
          change (starBranchedGraph 2 β).dist (σ.1 none) (σ.1 l0) =
            (starBranchedGraph 2 β).dist none l0 at hdist
          rw [hdist, starBranchedGraph_dist_leaf_two hβ1 0 none]
        have hd1 : (starBranchedGraph 2 β).dist (σ.1 none) (some (b1, ⟨β - 1, by omega⟩)) = β := by
          rw [← hb1]
          have hdist := SimpleGraph.Iso.dist_eq (autSubgroupToIso (starBranchedGraph 2 β) σ) none l1
          change (starBranchedGraph 2 β).dist (σ.1 none) (σ.1 l1) =
            (starBranchedGraph 2 β).dist none l1 at hdist
          rw [hdist, starBranchedGraph_dist_leaf_two hβ1 1 none]
        cases h : σ.1 none with
        | none => rfl
        | some p =>
          rcases p with ⟨bp, jp⟩
          rw [h, starBranchedGraph_dist_leaf_two hβ1 b0] at hd0
          rw [h, starBranchedGraph_dist_leaf_two hβ1 b1] at hd1
          by_cases hpb : bp = b0
          · simp only [hpb, ↓reduceIte] at hd0
            omega
          · simp only [hpb, ↓reduceIte] at hd0
            omega
  have hdepth : ∀ (σ : autSubgroup (starBranchedGraph k β)) (v : StarBranchedVertex k β),
      sbDepth (σ.1 v) = sbDepth v := by
    intro σ v
    have hdist := SimpleGraph.Iso.dist_eq (autSubgroupToIso (starBranchedGraph k β) σ) none v
    change (starBranchedGraph k β).dist (σ.1 none) (σ.1 v) =
      (starBranchedGraph k β).dist none v at hdist
    rw [hfix σ, starBranchedGraph_dist_center, starBranchedGraph_dist_center] at hdist
    exact hdist
  have hdepth_lt : ∀ v : StarBranchedVertex k β, sbDepth v < β + 1 := by
    intro v
    cases v with
    | none => simp [sbDepth]
    | some p => simp only [sbDepth]; have := p.2.2; omega
  by_cases hβ0 : β = 0
  · subst hβ0
    have hsub : Subsingleton (AutOrbits (starBranchedGraph k 0)) := by
      refine ⟨fun x y ↦ ?_⟩
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b =>
          cases a with
          | none =>
            cases b with
            | none => rfl
            | some p => exact Fin.elim0 p.2
          | some p => exact Fin.elim0 p.2
    have : Unique (AutOrbits (starBranchedGraph k 0)) :=
      { default := Quotient.mk _ none, uniq := fun x ↦ hsub.elim x _ }
    exact Fintype.card_unique
  · have hk_pos : 0 < k := by
      have := hk.resolve_right hβ0
      omega
    let e : AutOrbits (starBranchedGraph k β) ≃ Fin (β + 1) :=
      { toFun := Quotient.lift (fun v ↦ ⟨sbDepth v, hdepth_lt v⟩) fun a b hab ↦ by
          rcases hab with ⟨σ, rfl⟩
          exact Fin.ext (hdepth σ b)
        invFun := fun d ↦
          if hd : d.1 = 0 then Quotient.mk _ none
          else Quotient.mk _ (some (⟨0, hk_pos⟩, ⟨d.1 - 1, by omega⟩))
        left_inv := fun q ↦ by
          induction q using Quotient.ind with
          | _ v =>
            cases v with
            | none => simp [sbDepth]
            | some p =>
              rcases p with ⟨bp, jp⟩
              simp only [sbDepth]
              apply Quotient.sound
              refine ⟨branchPermAut k β (Equiv.swap ⟨0, hk_pos⟩ bp), ?_⟩
              change (some (Equiv.swap ⟨0, hk_pos⟩ bp bp, jp) : StarBranchedVertex k β) =
                some (⟨0, hk_pos⟩, jp)
              simp
        right_inv := fun d ↦ by
          by_cases hd : d.1 = 0
          · simp only [hd, ↓reduceDIte]
            exact Fin.ext hd.symm
          · simp only [hd, ↓reduceDIte]
            apply Fin.ext
            simp [sbDepth]
            omega }
    rw [Fintype.card_congr e, Fintype.card_fin]

/-- Analytical maximal average isomorphic matching accuracy for star-branched graphs `S_{k, β}`
with `k ≥ 2` branches (or `β = 0`) (`\label{eq:gamma_th_SB}`, `main.tex:480`):
`γ_SB(k, β) = (β + 1) / (k * β + 1)`. -/
theorem starBranchedGraph_max_avgIsomorphicAccuracy {k β : ℕ} (hk : 2 ≤ k ∨ β = 0) :
    (∀ Φ : SimpleGraph (StarBranchedVertex k β) → Equiv.Perm (StarBranchedVertex k β),
      avgIsomorphicAccuracy (starBranchedGraph k β) Φ ≤
        ((β + 1 : ℕ) : ℝ) / ((k * β + 1 : ℕ) : ℝ)) ∧
    (∀ Φ : SimpleGraph (StarBranchedVertex k β) → Equiv.Perm (StarBranchedVertex k β),
      IsIsoAlgorithm (starBranchedGraph k β) Φ →
      avgIsomorphicAccuracy (starBranchedGraph k β) Φ =
        ((β + 1 : ℕ) : ℝ) / ((k * β + 1 : ℕ) : ℝ)) := by
  classical
  have : Nonempty (StarBranchedVertex k β) := ⟨none⟩
  constructor
  · intro Φ
    have hle := (avgIsomorphicAccuracy_le_orbits_div_card (starBranchedGraph k β) Φ).1
    rwa [card_autOrbits_starBranchedGraph hk, card_starBranchedVertex k β] at hle
  · intro Φ hΦ
    have heq := avgIsomorphicAccuracy_eq_of_isIsoAlgorithm (starBranchedGraph k β) hΦ
    rwa [card_autOrbits_starBranchedGraph hk, card_starBranchedVertex k β] at heq

/-- Edge-case clarification for `k = 1, β = 1` (`main.tex:480, 484`): the 1-branch star `S_{1, 1}`
is a single edge `K_2` (vertex-transitive), so EVERY algorithm has exact average accuracy `1 / 2`,
strictly less than `(1 + 1) / (1 * 1 + 1) = 1`. -/
theorem starBranchedGraph_one_one_eq_half
    (Φ : SimpleGraph (StarBranchedVertex 1 1) → Equiv.Perm (StarBranchedVertex 1 1)) :
    avgIsomorphicAccuracy (starBranchedGraph 1 1) Φ = 1 / 2 := by
  have hvt :
      ∀ u v : StarBranchedVertex 1 1, ∃ σ : autSubgroup (starBranchedGraph 1 1), σ.1 u = v := by
    let swapAut : autSubgroup (starBranchedGraph 1 1) :=
      ⟨Equiv.swap none (some (0, 0)), by
        rw [mem_autSubgroup_iff]
        intro a b
        rcases a with _ | ⟨a1, a2⟩ <;> rcases b with _ | ⟨b1, b2⟩
        all_goals
          try (fin_cases a1)
          try (fin_cases a2)
          try (fin_cases b1)
          try (fin_cases b2)
          simp [starBranchedGraph]⟩
    intro u v
    rcases u with _ | ⟨u1, u2⟩ <;> rcases v with _ | ⟨v1, v2⟩
    · exact ⟨1, rfl⟩
    · fin_cases v1; fin_cases v2; exact ⟨swapAut, by simp [swapAut]⟩
    · fin_cases u1; fin_cases u2; exact ⟨swapAut, by simp [swapAut]⟩
    · fin_cases u1; fin_cases u2; fin_cases v1; fin_cases v2; exact ⟨1, rfl⟩
  have heq := avgIsomorphicAccuracy_eq_inv_card_of_vertexTransitive (starBranchedGraph 1 1) hvt Φ
  rw [card_starBranchedVertex] at heq
  simpa using heq

end StarBranchedGraph

/-! ### Circular Ladders (`\label{eq:gamma_th_CL}`, `main.tex:100, 486-493`) -/

section CircularLadder

/-- Circular ladder (prism) graph `C_c □ K_2` on `2c` vertices, constructed from Mathlib's
`SimpleGraph.cycleGraph c` and Cartesian product `SimpleGraph.boxProd` (`main.tex:486-493`). -/
def circularLadder (c : ℕ) : SimpleGraph (Fin c × Fin 2) :=
  SimpleGraph.cycleGraph c □ (⊤ : SimpleGraph (Fin 2))

/-- The circular ladder `C_c □ K_2` has `2c` vertices. -/
private theorem card_circularLadder_vertices (c : ℕ) : Fintype.card (Fin c × Fin 2) = 2 * c := by
  simp [mul_comm]

/-- Every circular ladder `C_c □ K_2` is vertex-transitive (`main.tex:486`): rotations along the
`c`-cycle combined with swapping the two rings transitively map any vertex to any other. -/
theorem circularLadder_vertexTransitive (c : ℕ) (u v : Fin c × Fin 2) :
    ∃ σ : autSubgroup (circularLadder c), σ.1 u = v := by
  cases c with
  | zero => exact Fin.elim0 u.1
  | succ c =>
    let rot : Equiv.Perm (Fin (c + 1) × Fin 2) :=
      { toFun := fun p ↦ (p.1 + (v.1 - u.1), p.2 + (v.2 - u.2))
        invFun := fun p ↦ (p.1 - (v.1 - u.1), p.2 - (v.2 - u.2))
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    have hmem : rot ∈ autSubgroup (circularLadder (c + 1)) := by
      rw [mem_autSubgroup_iff]
      intro p q
      simp only [circularLadder, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, rot,
        Equiv.coe_fn_mk]
      have hcycle :
          (SimpleGraph.cycleGraph (c + 1)).Adj (p.1 + (v.1 - u.1)) (q.1 + (v.1 - u.1)) ↔
            (SimpleGraph.cycleGraph (c + 1)).Adj p.1 q.1 := by
        simp only [SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]
      have heq1 : p.1 + (v.1 - u.1) = q.1 + (v.1 - u.1) ↔ p.1 = q.1 := add_left_inj _
      have heq2 : p.2 + (v.2 - u.2) = q.2 + (v.2 - u.2) ↔ p.2 = q.2 := add_left_inj _
      have hne2 : p.2 + (v.2 - u.2) ≠ q.2 + (v.2 - u.2) ↔ p.2 ≠ q.2 := not_congr heq2
      rw [hcycle, heq1, heq2, hne2]
    refine ⟨⟨rot, hmem⟩, ?_⟩
    ext <;> simp [rot]

/-- Analytical universal accuracy theorem for circular ladders (`\label{eq:gamma_th_CL}`,
`main.tex:100, 489, 493`): for every `c ≥ 1` (in particular every circular ladder `c ≥ 3`) and
EVERY unlabeled matching algorithm `Φ`, the average isomorphic matching accuracy is identically
`1 / (2 * c)`. -/
theorem circularLadder_avgIsomorphicAccuracy_eq {c : ℕ} (hc : 1 ≤ c)
    (Φ : SimpleGraph (Fin c × Fin 2) → Equiv.Perm (Fin c × Fin 2)) :
    avgIsomorphicAccuracy (circularLadder c) Φ = 1 / (2 * (c : ℝ)) := by
  have : Nonempty (Fin c × Fin 2) := ⟨(⟨0, hc⟩, 0)⟩
  have heq := avgIsomorphicAccuracy_eq_inv_card_of_vertexTransitive (circularLadder c)
    (circularLadder_vertexTransitive c) Φ
  rw [card_circularLadder_vertices] at heq
  simpa [Nat.cast_mul, Nat.cast_ofNat] using heq

end CircularLadder

end Papers.arxiv_2409_20212
