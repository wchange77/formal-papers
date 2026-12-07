/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, Bernhard Haeupler, Goran
   Zuzic, "Hop-Constrained Oblivious Routing", arXiv:2011.10446v2,
   https://arxiv.org/abs/2011.10446, DOI: https://doi.org/10.1137/21m1443467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ObliviousRouting.HopTreeEmbedding

import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# $\mathcal{D}^{(1)}$-Routers via Linear Programming Duality

This module formalizes Section 3.2 of Ghaffari, Haeupler, and Zuzic (*Hop-Constrained Oblivious
Routing*), defining $\mathcal{D}^{(1)}$-routers (`IsD1Router`) and proving their
existence on polynomially bounded complete capacitated graphs (`exists_d1Router`) via
linear programming duality (`geometric_hahn_banach_compact_closed`) and the
Haeupler–Hershkowitz–Zuzic $1$-hop partial tree embedding theorem.

## Main declarations

- `IsD1Router`: distribution over partial tree embeddings with dilation `β`,
  exclusion probability `ε`, and congestion `α` on unit-capacity demand $\mathcal{D}^{(1)}$.
- `isD1Router_def`, `isD1Router_iff`, `IsD1Router.mono`,
  `IsD1Router.one_le_dilation`, `IsD1Router.exclusion_pos`,
  `IsD1Router.one_le_congestion`,
  `IsD1Router.tsum_partialWalkEdgeCount_le`,
  `IsD1Router.sum_edgeFinset_partialWalkEdgeCount_le`,
  `IsD1Router.walk_length_le`, `IsD1Router.prob_mem_vertices_ge`.
- `exists_nontrivial_isD1Router`, `exists_nontrivial_not_isD1Router`:
  nontrivial positive and negative witnesses on `completeGraph (Fin 2)`.
- `exists_d1Router`: existence of $\mathcal{D}^{(1)}$-routers with dilation
  `O((log n)^3 / ε)` and congestion `O(log n * log (log n / ε))`.

## Source correspondence

Corresponds to `main2.tex` Section 3.2 (Definition 3.6, Lemma 3.7).

## Formalization notes

None.
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.«arxiv_2011_10446»

section D1RouterDef

variable {V : Type*}

/-- A **$\mathcal{D}^{(1)}$-router** on a graph `G` with edge capacities `c` is a
probability distribution `𝒯` over partial tree embeddings of `G` with dilation `β ≥ 1`, exclusion
probability `ε > 0`, and congestion `α ≥ 1` on the unit-capacity demand. -/
@[expose] def IsD1Router (G : SimpleGraph V) (c : Sym2 V → ℝ) (β ε α : ℝ)
    (𝒯 : PMF G.PartialTreeEmbedding) : Prop :=
  1 ≤ β ∧ 0 < ε ∧ 1 ≤ α ∧
    (∀ T ∈ 𝒯.support, ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ β) ∧
    (∀ v : V, 1 - ε ≤
      (∑' T : G.PartialTreeEmbedding,
        ({T : G.PartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal) ∧
    (∀ e ∈ G.edgeSet,
      (∑' f : G.edgeSet, ENNReal.ofReal (c f.1) *
        ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f.1 : ℝ≥0∞)) ≤
        ENNReal.ofReal α * ENNReal.ofReal (c e))

lemma isD1Router_def (G : SimpleGraph V) (c : Sym2 V → ℝ) (β ε α : ℝ)
    (𝒯 : PMF G.PartialTreeEmbedding) :
    IsD1Router G c β ε α 𝒯 =
      (1 ≤ β ∧ 0 < ε ∧ 1 ≤ α ∧
        (∀ T ∈ 𝒯.support, ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ β) ∧
        (∀ v : V, 1 - ε ≤
          (∑' T : G.PartialTreeEmbedding,
            ({T : G.PartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal) ∧
        (∀ e ∈ G.edgeSet,
          (∑' f : G.edgeSet, ENNReal.ofReal (c f.1) *
            ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f.1 : ℝ≥0∞)) ≤
            ENNReal.ofReal α * ENNReal.ofReal (c e))) := rfl

@[simp, grind =]
lemma isD1Router_iff (G : SimpleGraph V) (c : Sym2 V → ℝ) (β ε α : ℝ)
    (𝒯 : PMF G.PartialTreeEmbedding) :
    IsD1Router G c β ε α 𝒯 ↔
      1 ≤ β ∧ 0 < ε ∧ 1 ≤ α ∧
        (∀ T ∈ 𝒯.support, ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ β) ∧
        (∀ v : V, 1 - ε ≤
          (∑' T : G.PartialTreeEmbedding,
            ({T : G.PartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal) ∧
        (∀ e ∈ G.edgeSet,
          (∑' f : G.edgeSet, ENNReal.ofReal (c f.1) *
            ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f.1 : ℝ≥0∞)) ≤
            ENNReal.ofReal α * ENNReal.ofReal (c e)) := Iff.rfl

/-- Dilation parameter lower bound `1 ≤ β` of a $\mathcal{D}^{(1)}$-router. -/
lemma IsD1Router.one_le_dilation {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {β ε α : ℝ} {𝒯 : PMF G.PartialTreeEmbedding} (h𝒯 : IsD1Router G c β ε α 𝒯) :
    1 ≤ β :=
  h𝒯.1

/-- Positivity `0 < ε` of the exclusion probability of a $\mathcal{D}^{(1)}$-router. -/
lemma IsD1Router.exclusion_pos {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {β ε α : ℝ} {𝒯 : PMF G.PartialTreeEmbedding} (h𝒯 : IsD1Router G c β ε α 𝒯) :
    0 < ε :=
  h𝒯.2.1

/-- Congestion parameter lower bound `1 ≤ α` of a $\mathcal{D}^{(1)}$-router. -/
lemma IsD1Router.one_le_congestion {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {β ε α : ℝ} {𝒯 : PMF G.PartialTreeEmbedding} (h𝒯 : IsD1Router G c β ε α 𝒯) :
    1 ≤ α :=
  h𝒯.2.2.1

/-- Every tree in the support of a $\mathcal{D}^{(1)}$-router routes all embedded pairs within
`β` hops. -/
lemma IsD1Router.walk_length_le {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {β ε α : ℝ} {𝒯 : PMF G.PartialTreeEmbedding} (h𝒯 : IsD1Router G c β ε α 𝒯)
    {T : G.PartialTreeEmbedding} (hT : T ∈ 𝒯.support) (u v : T.vertices) :
    ((T.walk u v).length : ℝ) ≤ β :=
  h𝒯.2.2.2.1 T hT u v

/-- Every vertex lies in a sampled tree of a $\mathcal{D}^{(1)}$-router with probability at least
`1 - ε`. -/
lemma IsD1Router.prob_mem_vertices_ge {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {β ε α : ℝ} {𝒯 : PMF G.PartialTreeEmbedding} (h𝒯 : IsD1Router G c β ε α 𝒯) (v : V) :
    1 - ε ≤
      (∑' T : G.PartialTreeEmbedding,
        ({T : G.PartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal :=
  h𝒯.2.2.2.2.1 v

/-- Expected `ℝ≥0∞` edge-flow bound of a $\mathcal{D}^{(1)}$-router over `G.edgeSet`. -/
lemma IsD1Router.tsum_partialWalkEdgeCount_le {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {β ε α : ℝ} {𝒯 : PMF G.PartialTreeEmbedding} (h𝒯 : IsD1Router G c β ε α 𝒯)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (∑' f : G.edgeSet, ENNReal.ofReal (c f.1) *
      ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f.1 : ℝ≥0∞)) ≤
      ENNReal.ofReal α * ENNReal.ofReal (c e) :=
  h𝒯.2.2.2.2.2 e he

private lemma sum_edgeFinset_eq_tsum_edgeSet [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : Sym2 V → ℝ≥0∞) :
    (∑ f ∈ G.edgeFinset, g f) = ∑' f : G.edgeSet, g f.1 := by
  have hcoe : (G.edgeSet : Set (Sym2 V)) = (G.edgeFinset : Set (Sym2 V)) := by ext f; simp
  calc
    ∑ f ∈ G.edgeFinset, g f = ∑' f : G.edgeFinset, g f.1 := by
      rw [tsum_fintype, Finset.sum_coe_sort]
    _ = ∑' f : Sym2 V, (G.edgeFinset : Set (Sym2 V)).indicator g f :=
      _root_.tsum_subtype _ g
    _ = ∑' f : Sym2 V, G.edgeSet.indicator g f := by rw [hcoe]
    _ = ∑' f : G.edgeSet, g f.1 := (_root_.tsum_subtype G.edgeSet g).symm

/-- Finite-sum form over `G.edgeFinset` of the $\mathcal{D}^{(1)}$-router edge-flow bound. -/
lemma IsD1Router.sum_edgeFinset_partialWalkEdgeCount_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : Sym2 V → ℝ} {β ε α : ℝ} {𝒯 : PMF G.PartialTreeEmbedding}
    (h𝒯 : IsD1Router G c β ε α 𝒯) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (∑ f ∈ G.edgeFinset, ENNReal.ofReal (c f) *
      ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) ≤
      ENNReal.ofReal α * ENNReal.ofReal (c e) := by
  rw [sum_edgeFinset_eq_tsum_edgeSet G]
  exact h𝒯.tsum_partialWalkEdgeCount_le he

/-- Relaxing `(β, ε, α)` upward preserves `IsD1Router`. -/
theorem IsD1Router.mono {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {β₁ β₂ ε₁ ε₂ α₁ α₂ : ℝ} {𝒯 : PMF G.PartialTreeEmbedding}
    (h𝒯 : IsD1Router G c β₁ ε₁ α₁ 𝒯) (hβ : β₁ ≤ β₂) (hε : ε₁ ≤ ε₂) (hα : α₁ ≤ α₂) :
    IsD1Router G c β₂ ε₂ α₂ 𝒯 := by
  refine ⟨h𝒯.one_le_dilation.trans hβ, lt_of_lt_of_le h𝒯.exclusion_pos hε,
    h𝒯.one_le_congestion.trans hα, ?_, ?_, ?_⟩
  · intro T hT u v
    exact (h𝒯.walk_length_le hT u v).trans hβ
  · intro v
    exact (by linarith : 1 - ε₂ ≤ 1 - ε₁).trans (h𝒯.prob_mem_vertices_ge v)
  · intro e he
    refine (h𝒯.tsum_partialWalkEdgeCount_le he).trans ?_
    gcongr

end D1RouterDef

section Witnesses

private noncomputable def finTwoStarEmbedding : (completeGraph (Fin 2)).PartialTreeEmbedding :=
  PartialTreeEmbedding.ofSpanningTree (isTree_starGraph (0 : Fin 2))
    (starGraph_le_iff.mpr fun _ hne ↦ hne)

private lemma finTwoStarEmbedding_walk_length_le_one
    (u v : finTwoStarEmbedding.vertices) :
    ((finTwoStarEmbedding.walk u v).length : ℝ) ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have hzero : ∀ a b : Fin 2, a ≠ b → a = 0 ∨ b = 0 := by decide
    have hadj : finTwoStarEmbedding.tree.Adj u v :=
      starGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr huv, hzero u.1 v.1 (Subtype.coe_ne_coe.mpr huv)⟩
    rw [finTwoStarEmbedding.walk_adj hadj]
    have hlen : (finTwoStarEmbedding.edgePath hadj).length = 1 := rfl
    rw [hlen, Nat.cast_one]

private def finTwoSingletonEmbedding : (completeGraph (Fin 2)).PartialTreeEmbedding where
  vertices := {(0 : Fin 2)}
  tree := starGraph (⟨0, rfl⟩ : ({(0 : Fin 2)} : Set (Fin 2)))
  isTree := isTree_starGraph _
  edgePath := fun {a b} h ↦ False.elim (h.ne (Subsingleton.elim a b))
  edgePath_reverse := fun {a b} h ↦ False.elim (h.ne (Subsingleton.elim a b))

/-- Concrete `[Nontrivial]` positive witness: the star spanning tree on `completeGraph (Fin 2)`
gives a $\mathcal{D}^{(1)}$-router with dilation `1`, exclusion probability `1 / 2`, and
congestion `1`. -/
theorem exists_nontrivial_isD1Router :
    ∃ 𝒯 : PMF ((completeGraph (Fin 2)).PartialTreeEmbedding),
      IsD1Router (completeGraph (Fin 2)) (fun _ ↦ 1) 1 (1 / 2) 1 𝒯 := by
  refine ⟨PMF.pure finTwoStarEmbedding, le_rfl, by norm_num, le_rfl, ?_, ?_, ?_⟩
  · intro T hT u v
    rw [PMF.support_pure, Set.mem_singleton_iff] at hT
    subst hT
    exact finTwoStarEmbedding_walk_length_le_one u v
  · intro v
    have hmem : finTwoStarEmbedding ∈
        ({T : (completeGraph (Fin 2)).PartialTreeEmbedding | v ∈ T.vertices} : Set _) := by
      simp [finTwoStarEmbedding]
    rw [tsum_eq_single finTwoStarEmbedding (fun T hT ↦ by simp [hT])]
    simp [hmem]
  · intro e he
    have hedge_eq : ∀ f : Sym2 (Fin 2), f ∈ (completeGraph (Fin 2)).edgeSet →
        f = s((0 : Fin 2), 1) := by
      intro f hf
      induction f using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := (mem_edgeSet (G := completeGraph (Fin 2))).mp hf
        fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    have he01 : e = s((0 : Fin 2), 1) := hedge_eq e he
    subst he01
    have h01_mem : s((0 : Fin 2), 1) ∈ (completeGraph (Fin 2)).edgeSet := by simp
    let f0 : (completeGraph (Fin 2)).edgeSet := ⟨s((0 : Fin 2), 1), h01_mem⟩
    have huniq : ∀ f : (completeGraph (Fin 2)).edgeSet, f = f0 := fun f ↦
      Subtype.ext (hedge_eq f.1 f.2)
    rw [tsum_eq_single f0 (fun f hf ↦ absurd (huniq f) hf)]
    have hinner :
        (∑' T : (completeGraph (Fin 2)).PartialTreeEmbedding,
          (PMF.pure finTwoStarEmbedding) T *
            (T.partialWalkEdgeCount s((0 : Fin 2), 1) f0.1 : ℝ≥0∞)) = 1 := by
      rw [tsum_eq_single finTwoStarEmbedding (fun T hT ↦ by simp [hT])]
      have h0 : (0 : Fin 2) ∈ finTwoStarEmbedding.vertices := by simp [finTwoStarEmbedding]
      have h1 : (1 : Fin 2) ∈ finTwoStarEmbedding.vertices := by simp [finTwoStarEmbedding]
      have hadj : finTwoStarEmbedding.tree.Adj ⟨0, h0⟩ ⟨1, h1⟩ :=
        starGraph_adj.mpr ⟨by simp, Or.inl rfl⟩
      have hcnt : finTwoStarEmbedding.partialWalkEdgeCount s((0 : Fin 2), 1) s(0, 1) = 1 := by
        rw [finTwoStarEmbedding.partialWalkEdgeCount_mk _ h0 h1, finTwoStarEmbedding.walk_adj hadj]
        have hpath : finTwoStarEmbedding.edgePath hadj =
            (by decide : (completeGraph (Fin 2)).Adj 0 1).toWalk := rfl
        rw [hpath, Adj.toWalk, Walk.edgeCount_cons, Walk.edgeCount_nil]
        simp
      simp [f0, hcnt]
    rw [hinner]
    simp

/-- Concrete `[Nontrivial]` negative witness: the singleton partial tree embedding on `{0}` inside
`completeGraph (Fin 2)` fails `IsD1Router` at `ε = 1 / 2` because vertex `1` is never covered. -/
theorem exists_nontrivial_not_isD1Router :
    ∃ 𝒯 : PMF ((completeGraph (Fin 2)).PartialTreeEmbedding),
      ¬ IsD1Router (completeGraph (Fin 2)) (fun _ ↦ 1) 1 (1 / 2) 1 𝒯 := by
  refine ⟨PMF.pure finTwoSingletonEmbedding, fun h𝒯 ↦ ?_⟩
  have hcov := h𝒯.prob_mem_vertices_ge 1
  have hzero : (∑' T : (completeGraph (Fin 2)).PartialTreeEmbedding,
      ({T : (completeGraph (Fin 2)).PartialTreeEmbedding | (1 : Fin 2) ∈ T.vertices} :
        Set _).indicator (PMF.pure finTwoSingletonEmbedding) T) = 0 := by
    refine tsum_eq_zero_iff.mpr fun T ↦ ?_
    by_cases hT : T = finTwoSingletonEmbedding
    · subst hT
      have hnot : (1 : Fin 2) ∉ finTwoSingletonEmbedding.vertices := by
        simp [finTwoSingletonEmbedding]
      simp [hnot]
    · simp [hT]
  rw [hzero, ENNReal.toReal_zero] at hcov
  norm_num at hcov

end Witnesses

section D1RouterExistence

private lemma pmf_map_tsum_mul {α β : Type*} (μ : PMF α) (φ : α → β) (g : β → ℝ≥0∞) :
    ∑' b : β, (μ.map φ) b * g b = ∑' a : α, μ a * g (φ a) := by
  classical
  have h1 : ∀ b : β, (μ.map φ) b * g b =
      ∑' a : α, if b = φ a then μ a * g (φ a) else 0 := fun b ↦ by
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (φ a) (fun _ hb ↦ by simp [hb])]
  simp

private lemma pmf_map_indicator_tsum {α β : Type*} (μ : PMF α) (φ : α → β) (S : Set β) :
    ∑' b : β, S.indicator (μ.map φ) b = ∑' a : α, (φ ⁻¹' S).indicator μ a := by
  classical
  have h1 : ∀ b : β, S.indicator (μ.map φ) b =
      (μ.map φ) b * (if b ∈ S then (1 : ℝ≥0∞) else 0) := fun b ↦ by
    by_cases hb : b ∈ S <;> simp [hb]
  have h2 : ∀ a : α, (φ ⁻¹' S).indicator μ a =
      μ a * (if φ a ∈ S then (1 : ℝ≥0∞) else 0) := fun a ↦ by
    by_cases ha : φ a ∈ S <;> simp [ha]
  simp_rw [h1, h2]
  exact pmf_map_tsum_mul μ φ (fun b ↦ if b ∈ S then (1 : ℝ≥0∞) else 0)

private lemma exists_le_of_compact_convex_minimax {E : Type*} [Fintype E]
    {K : Set (E → ℝ)} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {B : ℝ} (hB : 0 ≤ B)
    (horacle : ∀ ℓ : E → ℝ, (∀ e, 0 ≤ ℓ e) → ∑ e : E, ℓ e = 1 →
      ∃ y ∈ K, ∑ e : E, ℓ e * y e ≤ B) :
    ∃ y ∈ K, ∀ e : E, y e ≤ B := by
  classical
  let C : Set (E → ℝ) := {y : E → ℝ | ∀ e : E, y e ≤ B}
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab e ↦ by
    have hax : a * x e ≤ a * B := mul_le_mul_of_nonneg_left (hx e) ha
    have hby : b * y e ≤ b * B := mul_le_mul_of_nonneg_left (hy e) hb
    calc (a • x + b • y) e = a * x e + b * y e := rfl
      _ ≤ a * B + b * B := add_le_add hax hby
      _ = B := by rw [← add_mul, hab, one_mul]
  have hC_closed : IsClosed C := by
    have hC_eq : C = ⋂ e : E, (fun y : E → ℝ ↦ y e) ⁻¹' Set.Iic B := by ext y; simp [C]
    rw [hC_eq]
    exact isClosed_iInter fun e ↦ isClosed_Iic.preimage (continuous_apply e)
  by_contra hnot
  push Not at hnot
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]
    intro y hyK hyC
    obtain ⟨e, he⟩ := hnot y hyK
    exact absurd (hyC e) (not_le.mpr he)
  obtain ⟨f, u, v, hfK, huv, hfC⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed hdisj
  let basis : E → (E → ℝ) := fun e e' ↦ if e' = e then 1 else 0
  let w : E → ℝ := fun e ↦ - f (basis e)
  have hf_eq : ∀ y : E → ℝ, f y = - ∑ e : E, w e * y e := fun y ↦ by
    have hy_sum : y = ∑ e : E, y e • basis e := by
      ext e'; simp [basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hy_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, w]
    simp [Finset.sum_neg_distrib, mul_comm]
  have hw_nn : ∀ e : E, 0 ≤ w e := fun e ↦ by
    by_contra hlt
    push Not at hlt
    have hneg : 0 < - w e := neg_pos.mpr hlt
    let t : ℝ := (max 0 (-v) + 1) / (- w e)
    have ht_nn : 0 ≤ t := div_nonneg (by positivity) hneg.le
    let b : E → ℝ := (-t) • basis e
    have hbC : b ∈ C := fun e' ↦ by
      dsimp only [b, basis, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · linarith
      · simpa using hB
    have hfb := hfC b hbC
    rw [hf_eq] at hfb
    have hsum_b : ∑ e' : E, w e' * b e' = -t * w e := by
      rw [Finset.sum_eq_single e]
      · simp [b, basis, mul_comm]
      · intro e' _ hne; simp [b, basis, hne]
      · intro he_mem; exact absurd (Finset.mem_univ e) he_mem
    rw [hsum_b] at hfb
    have htv : t * (- w e) = max 0 (-v) + 1 := div_mul_cancel₀ _ hneg.ne'
    linarith [le_max_right (0 : ℝ) (-v)]
  have hb0_mem : (fun _ : E ↦ B) ∈ C := fun _ ↦ le_rfl
  have hfb0 := hfC (fun _ ↦ B) hb0_mem
  rw [hf_eq] at hfb0
  have hsum_pos : 0 < ∑ e : E, w e := by
    by_contra hle
    push Not at hle
    have hsum0 : ∑ e : E, w e = 0 := le_antisymm hle (Finset.sum_nonneg fun e _ ↦ hw_nn e)
    have hw0 : ∀ e : E, w e = 0 := fun e ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ ↦ hw_nn e')).mp hsum0 e (Finset.mem_univ e)
    obtain ⟨a₀, ha₀⟩ := hK_ne
    have hfa₀ := hfK a₀ ha₀
    rw [hf_eq] at hfa₀
    simp only [hw0, zero_mul, Finset.sum_const_zero, neg_zero] at hfa₀ hfb0
    linarith
  let ℓ : E → ℝ := fun e ↦ w e / ∑ e' : E, w e'
  obtain ⟨y, hyK, hy_le⟩ := horacle ℓ (fun e ↦ div_nonneg (hw_nn e) hsum_pos.le) (by
    simp_rw [ℓ, ← Finset.sum_div]; exact div_self hsum_pos.ne')
  have hfy := hfK y hyK
  rw [hf_eq] at hfy
  have h1 : B * ∑ e : E, w e < ∑ e : E, w e * y e := by
    have hsum_B : ∑ e : E, w e * B = B * ∑ e : E, w e := by rw [← Finset.sum_mul, mul_comm]
    rw [hsum_B] at hfb0; linarith
  have h2 : ∑ e : E, w e * y e ≤ B * ∑ e : E, w e := by
    have hmul := mul_le_mul_of_nonneg_right hy_le hsum_pos.le
    have hlhs : (∑ e : E, ℓ e * y e) * ∑ e' : E, w e' = ∑ e : E, w e * y e := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [ℓ]
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hsum_pos.ne']
    rw [hlhs] at hmul; linarith
  linarith

private lemma subsingleton_d1Router_exists {V : Type*} [Nonempty V] [Subsingleton V]
    (c : Sym2 V → ℝ) {β ε α : ℝ} (hβ : 1 ≤ β) (hε : 0 < ε) (hα : 1 ≤ α) :
    ∃ 𝒯 : PMF ((completeGraph V).PartialTreeEmbedding),
      IsD1Router (completeGraph V) c β ε α 𝒯 := by
  let r : V := Classical.arbitrary V
  let T₀ : (completeGraph V).PartialTreeEmbedding :=
    { vertices := Set.univ
      tree := starGraph (⟨r, Set.mem_univ r⟩ : (Set.univ : Set V))
      isTree := isTree_starGraph _
      edgePath := fun {a b} h ↦ False.elim (h.ne (Subsingleton.elim a b))
      edgePath_reverse := fun {a b} h ↦ False.elim (h.ne (Subsingleton.elim a b)) }
  refine ⟨PMF.pure T₀, hβ, hε, hα, ?_, ?_, ?_⟩
  · intro T hT u v
    rw [PMF.support_pure, Set.mem_singleton_iff] at hT
    subst hT
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp only [PartialTreeEmbedding.walk_self, Walk.length_nil, Nat.cast_zero]
    linarith
  · intro v
    have hmem : T₀ ∈ ({T : (completeGraph V).PartialTreeEmbedding | v ∈ T.vertices} : Set _) :=
      Set.mem_univ v
    rw [tsum_eq_single T₀ (fun T hT ↦ by simp [hT])]
    simp [hmem, hε.le]
  · intro e he
    exfalso
    induction e using Sym2.ind with
    | _ a b => simp at he

private noncomputable def perturbedEdgeWeight {V : Type*} [Fintype V]
    [DecidableRel (completeGraph V).Adj] (C : ℝ) (c : Sym2 V → ℝ)
    (ℓ : (completeGraph V).edgeFinset → ℝ) (e : Sym2 V) : ℝ :=
  (by classical exact if he : e ∈ (completeGraph V).edgeFinset then ℓ ⟨e, he⟩ / c e else 0) +
    (Fintype.card V : ℝ) ^ (-(C + 2))

private lemma hasPolyBoundedWeights_perturbedEdgeWeight {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableRel (completeGraph V).Adj] {C : ℝ} {c : Sym2 V → ℝ}
    (hw : (completeGraph V).HasPolyBoundedWeights C c)
    {ℓ : (completeGraph V).edgeFinset → ℝ} (hℓ_nn : ∀ e, 0 ≤ ℓ e)
    (hℓ_sum : ∑ e : (completeGraph V).edgeFinset, ℓ e = 1) :
    (completeGraph V).HasPolyBoundedWeights (C + 2) (perturbedEdgeWeight C c ℓ) ∧
      ∑ f : (completeGraph V).edgeFinset, c f.1 * perturbedEdgeWeight C c ℓ f.1 ≤ 2 := by
  classical
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hn_ge2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
  obtain ⟨hC_nn, hc_bounds⟩ := (hasPolyBoundedWeights_iff _ _ _).mp hw
  refine ⟨(hasPolyBoundedWeights_iff _ _ _).mpr ⟨by linarith, fun e he ↦ ?_⟩, ?_⟩
  · have he_fin : e ∈ (completeGraph V).edgeFinset := mem_edgeFinset.mpr he
    have hc_pos : 0 < c e := hw.pos he
    obtain ⟨hc_lb, _⟩ := hc_bounds e he
    have hℓ_le : ℓ ⟨e, he_fin⟩ ≤ 1 := by
      rw [← hℓ_sum]
      exact Finset.single_le_sum (fun f _ ↦ hℓ_nn f)
        (Finset.mem_univ (⟨e, he_fin⟩ : (completeGraph V).edgeFinset))
    have hterm_nn : 0 ≤ ℓ ⟨e, he_fin⟩ / c e := div_nonneg (hℓ_nn _) hc_pos.le
    have hterm_le : ℓ ⟨e, he_fin⟩ / c e ≤ (Fintype.card V : ℝ) ^ C := by
      calc ℓ ⟨e, he_fin⟩ / c e ≤ 1 / c e := div_le_div_of_nonneg_right hℓ_le hc_pos.le
        _ ≤ 1 / (Fintype.card V : ℝ) ^ (-C) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos (-C)) hc_lb
        _ = (Fintype.card V : ℝ) ^ C := by rw [one_div, Real.rpow_neg hn_pos.le, inv_inv]
    have hpert_le : (Fintype.card V : ℝ) ^ (-(C + 2)) ≤ (Fintype.card V : ℝ) ^ C :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h2_le_sq : (2 : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 : ℝ) := by
      have hsq : (2 : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 : ℕ) := by nlinarith
      simpa [Real.rpow_natCast] using hsq
    have hpow_eq : (Fintype.card V : ℝ) ^ (C + 2) =
        (Fintype.card V : ℝ) ^ C * (Fintype.card V : ℝ) ^ (2 : ℝ) := Real.rpow_add hn_pos C 2
    have hpert_eq : perturbedEdgeWeight C c ℓ e =
        ℓ ⟨e, he_fin⟩ / c e + (Fintype.card V : ℝ) ^ (-(C + 2)) := by
      rw [perturbedEdgeWeight]
      split_ifs
      rfl
    rw [hpert_eq]
    refine ⟨le_add_of_nonneg_left hterm_nn, ?_⟩
    calc ℓ ⟨e, he_fin⟩ / c e + (Fintype.card V : ℝ) ^ (-(C + 2))
        ≤ (Fintype.card V : ℝ) ^ C + (Fintype.card V : ℝ) ^ C := add_le_add hterm_le hpert_le
      _ = (Fintype.card V : ℝ) ^ C * 2 := by ring
      _ ≤ (Fintype.card V : ℝ) ^ C * (Fintype.card V : ℝ) ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left h2_le_sq (Real.rpow_nonneg hn_pos.le C)
      _ = (Fintype.card V : ℝ) ^ (C + 2) := hpow_eq.symm
  · have hterm_eq : ∀ f : (completeGraph V).edgeFinset,
        c f.1 * perturbedEdgeWeight C c ℓ f.1 =
          ℓ f + c f.1 * (Fintype.card V : ℝ) ^ (-(C + 2)) := fun f ↦ by
      have hc_ne : c f.1 ≠ 0 := (hw.pos (mem_edgeFinset.mp f.2)).ne'
      rw [perturbedEdgeWeight]
      split_ifs with h'
      · rw [mul_add, mul_div_cancel₀ _ hc_ne]
      · exact absurd f.2 h'
    simp_rw [hterm_eq, Finset.sum_add_distrib, hℓ_sum]
    have hbound_each : ∀ f : (completeGraph V).edgeFinset,
        c f.1 * (Fintype.card V : ℝ) ^ (-(C + 2)) ≤ ((Fintype.card V : ℝ) ^ 2)⁻¹ := fun f ↦ by
      have hcf := (hc_bounds f.1 (mem_edgeFinset.mp f.2)).2
      calc c f.1 * (Fintype.card V : ℝ) ^ (-(C + 2))
          ≤ (Fintype.card V : ℝ) ^ C * (Fintype.card V : ℝ) ^ (-(C + 2)) :=
            mul_le_mul_of_nonneg_right hcf (Real.rpow_nonneg hn_pos.le _)
        _ = (Fintype.card V : ℝ) ^ (-((2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
        _ = ((Fintype.card V : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    have hcard_edges : (completeGraph V).edgeFinset.card ≤ Fintype.card V ^ 2 := by
      have hsurj : Function.Surjective (fun p : V × V ↦ s(p.1, p.2)) := by
        rintro ⟨a, b⟩; exact ⟨(a, b), rfl⟩
      have h1 : (completeGraph V).edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      have h2 : Fintype.card (Sym2 V) ≤ Fintype.card (V × V) :=
        Fintype.card_le_of_surjective _ hsurj
      simpa [sq, Fintype.card_prod] using h1.trans h2
    have hsum_err : ∑ f : (completeGraph V).edgeFinset,
        c f.1 * (Fintype.card V : ℝ) ^ (-(C + 2)) ≤ 1 := by
      calc ∑ f : (completeGraph V).edgeFinset, c f.1 * (Fintype.card V : ℝ) ^ (-(C + 2))
          ≤ ∑ _f : (completeGraph V).edgeFinset, ((Fintype.card V : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun f _ ↦ hbound_each f
        _ = ((completeGraph V).edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) ^ 2)⁻¹ := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_edges) (by positivity)
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hn_pos.ne')
    linarith

private noncomputable def treeWalkWeight {V : Type*} (G : SimpleGraph V)
    (T : G.PartialTreeEmbedding) (w : Sym2 V → ℝ) (u v : V) : ℝ := by
  classical
  exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then
    (T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩).weight (fun x y ↦ w s(x, y))
  else 0

private lemma pair_sum_partialWalkEdgeCount_eq_weight {V : Type*} [Fintype V]
    [DecidableRel (completeGraph V).Adj] (T : (completeGraph V).PartialTreeEmbedding)
    (w : Sym2 V → ℝ) (u v : V) :
    ∑ e : (completeGraph V).edgeFinset,
        (T.partialWalkEdgeCount e.1 s(u, v) : ℝ) * w e.1 =
      treeWalkWeight (completeGraph V) T w u v := by
  classical
  rw [treeWalkWeight]
  split_ifs with huv
  · have hwt : (T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩).weight (fun x y ↦ w s(x, y)) =
        ∑ e ∈ (completeGraph V).edgeFinset,
          ((T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩).edgeCount e : ℝ) * w e :=
      Walk.weight_eq_sum_edgeCount (G := completeGraph V) (fun _ _ _ ↦ rfl) _
    rw [hwt, ← Finset.sum_coe_sort (completeGraph V).edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [T.partialWalkEdgeCount_mk e.1 huv.1 huv.2]
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hu : u ∈ T.vertices
    · have hv : v ∉ T.vertices := fun hv ↦ huv ⟨hu, hv⟩
      rw [T.partialWalkEdgeCount_eq_zero_of_notMem_right e.1 u hv, Nat.cast_zero, zero_mul]
    · rw [T.partialWalkEdgeCount_eq_zero_of_notMem_left e.1 v hu, Nat.cast_zero, zero_mul]

private lemma tsum_toReal_eq_sum_subtype {V : Type*} {G : SimpleGraph V} (B : ℕ)
    [Fintype {T : G.PartialTreeEmbedding // ∀ u v : T.vertices, (T.walk u v).length ≤ B}]
    {𝒯' : PMF G.PartialTreeEmbedding}
    (hsupp : ∀ T ∈ 𝒯'.support, ∀ u v : T.vertices, (T.walk u v).length ≤ B)
    (g : G.PartialTreeEmbedding → ℝ) :
    (∑' T : G.PartialTreeEmbedding, (𝒯' T).toReal * g T) =
      ∑ T : {T : G.PartialTreeEmbedding // ∀ u v : T.vertices, (T.walk u v).length ≤ B},
        (𝒯' T.1).toReal * g T.1 := by
  let U : Set G.PartialTreeEmbedding := {T | ∀ u v : T.vertices, (T.walk u v).length ≤ B}
  have hind : ∀ T : G.PartialTreeEmbedding,
      U.indicator (fun T ↦ (𝒯' T).toReal * g T) T = (𝒯' T).toReal * g T := fun T ↦ by
    by_cases hT : T ∈ U
    · exact Set.indicator_of_mem hT _
    · have hnotin : T ∉ 𝒯'.support := fun hs ↦ hT (hsupp T hs)
      rw [Set.indicator_of_notMem hT, (𝒯'.apply_eq_zero_iff T).2 hnotin, ENNReal.toReal_zero,
        zero_mul]
  calc ∑' T : G.PartialTreeEmbedding, (𝒯' T).toReal * g T
      = ∑' T : G.PartialTreeEmbedding, U.indicator (fun T ↦ (𝒯' T).toReal * g T) T := by
        simp_rw [hind]
    _ = ∑' T : U, (𝒯' T.1).toReal * g T.1 := (_root_.tsum_subtype U _).symm
    _ = ∑ T : U, (𝒯' T.1).toReal * g T.1 := tsum_fintype _

private lemma exists_dual_feasible_of_hhz {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableRel (completeGraph V).Adj] {C : ℝ} {c : Sym2 V → ℝ}
    (hw : (completeGraph V).HasPolyBoundedWeights C c)
    {ε B_hop B_dist : ℝ}
    [Fintype {T : (completeGraph V).PartialTreeEmbedding //
      ∀ u v : T.vertices, (T.walk u v).length ≤ ⌊B_hop⌋₊}]
    (hHHZ_inst : ∀ {w : Sym2 V → ℝ},
      (completeGraph V).HasPolyBoundedWeights (C + 2) w →
      ∃ 𝒯' : PMF ((completeGraph V).PartialTreeEmbedding),
        (∀ T ∈ 𝒯'.support, ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ B_hop) ∧
        (∀ v : V, 1 - ε ≤
          (∑' T : (completeGraph V).PartialTreeEmbedding,
            ({T : (completeGraph V).PartialTreeEmbedding | v ∈ T.vertices} :
              Set _).indicator 𝒯' T).toReal) ∧
        (∀ u v : V, u ≠ v →
          Summable (fun T : (completeGraph V).PartialTreeEmbedding ↦
            (𝒯' T).toReal * treeWalkWeight (completeGraph V) T w u v) ∧
          (∑' T : (completeGraph V).PartialTreeEmbedding,
            (𝒯' T).toReal * treeWalkWeight (completeGraph V) T w u v) ≤ B_dist * w s(u, v)))
    (ℓ : (completeGraph V).edgeFinset → ℝ) (hℓ_nn : ∀ e, 0 ≤ ℓ e)
    (hℓ_sum : ∑ e : (completeGraph V).edgeFinset, ℓ e = 1) :
    ∃ x : {T : (completeGraph V).PartialTreeEmbedding //
        ∀ u v : T.vertices, (T.walk u v).length ≤ ⌊B_hop⌋₊} → ℝ,
      ((∀ T, 0 ≤ x T) ∧ (∑ T, x T = 1) ∧
        ∀ v : V, 1 - ε ≤ ∑ T, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v) ∧
      ∑ e : (completeGraph V).edgeFinset, ℓ e *
        ((c e.1)⁻¹ * ∑ f : (completeGraph V).edgeFinset, c f.1 *
          ∑ T, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ)) ≤ 2 * B_dist := by
  classical
  let S := {T : (completeGraph V).PartialTreeEmbedding //
    ∀ u v : T.vertices, (T.walk u v).length ≤ ⌊B_hop⌋₊}
  obtain ⟨hw_pert, hsum_pert⟩ := hasPolyBoundedWeights_perturbedEdgeWeight hw hℓ_nn hℓ_sum
  obtain ⟨𝒯', hlen', hcov', hwt'⟩ := hHHZ_inst hw_pert
  have hB_hop_nn : 0 ≤ B_hop := by
    obtain ⟨T₀, hT₀⟩ := 𝒯'.support_nonempty
    obtain ⟨x₀⟩ := (inferInstance : Nonempty T₀.vertices)
    exact (Nat.cast_nonneg _).trans (hlen' T₀ hT₀ x₀ x₀)
  have hsupp : ∀ T ∈ 𝒯'.support, ∀ u v : T.vertices, (T.walk u v).length ≤ ⌊B_hop⌋₊ :=
    fun T hT u v ↦ (Nat.le_floor_iff hB_hop_nn).mpr (hlen' T hT u v)
  let x : S → ℝ := fun T ↦ (𝒯' T.1).toReal
  have hx_nn : ∀ T : S, 0 ≤ x T := fun _ ↦ ENNReal.toReal_nonneg
  have hx_sum : ∑ T : S, x T = 1 := by
    have h1 : (∑' T : (completeGraph V).PartialTreeEmbedding, (𝒯' T).toReal * (1 : ℝ)) = 1 := by
      simp_rw [mul_one]
      rw [← ENNReal.tsum_toReal_eq 𝒯'.apply_ne_top, 𝒯'.tsum_coe, ENNReal.toReal_one]
    simpa [x] using (tsum_toReal_eq_sum_subtype ⌊B_hop⌋₊ hsupp (fun _ ↦ (1 : ℝ))).symm.trans h1
  have hx_cov : ∀ v : V, 1 - ε ≤ ∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v := by
    intro v
    let Av : Set ((completeGraph V).PartialTreeEmbedding) := {T | v ∈ T.vertices}
    have hAv_eq : (∑' T : (completeGraph V).PartialTreeEmbedding, Av.indicator 𝒯' T).toReal =
        ∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v := by
      let U : Set ((completeGraph V).PartialTreeEmbedding) :=
        {T | ∀ u w : T.vertices, (T.walk u w).length ≤ ⌊B_hop⌋₊}
      have hind : ∀ T : (completeGraph V).PartialTreeEmbedding,
          U.indicator (Av.indicator 𝒯') T = Av.indicator 𝒯' T := fun T ↦ by
        by_cases hT : T ∈ U
        · exact Set.indicator_of_mem hT _
        · have hnotin : T ∉ 𝒯'.support := fun hs ↦ hT (hsupp T hs)
          rw [Set.indicator_of_notMem hT, eq_comm, Set.indicator_apply_eq_zero]
          exact fun _ ↦ (𝒯'.apply_eq_zero_iff T).2 hnotin
      have htsum_enn : (∑' T : (completeGraph V).PartialTreeEmbedding, Av.indicator 𝒯' T) =
          ∑ T : S, if v ∈ T.1.vertices then 𝒯' T.1 else 0 := by
        calc ∑' T, Av.indicator 𝒯' T
            = ∑' T, U.indicator (Av.indicator 𝒯') T := by simp_rw [hind]
          _ = ∑' T : U, Av.indicator 𝒯' T.1 := (_root_.tsum_subtype U (Av.indicator 𝒯')).symm
          _ = ∑ T : S, if v ∈ T.1.vertices then 𝒯' T.1 else 0 := by
            rw [tsum_fintype]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            by_cases hv : v ∈ T.1.vertices <;> simp [Av, hv]
      rw [htsum_enn, ENNReal.toReal_sum (fun T _ ↦ by
        split_ifs
        · exact 𝒯'.apply_ne_top T.1
        · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hv : v ∈ T.1.vertices <;> simp [hv, x]
    rw [← hAv_eq]
    exact hcov' v
  refine ⟨x, ⟨hx_nn, hx_sum, hx_cov⟩, ?_⟩
  have hB_dist_nn : 0 ≤ B_dist := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have hw_pos : 0 < perturbedEdgeWeight C c ℓ s(a, b) :=
      hw_pert.pos ((mem_edgeSet (G := completeGraph V)).mpr hab)
    have hsum_nn : 0 ≤ ∑' T : (completeGraph V).PartialTreeEmbedding,
        (𝒯' T).toReal * treeWalkWeight (completeGraph V) T (perturbedEdgeWeight C c ℓ) a b := by
      refine tsum_nonneg fun T ↦ mul_nonneg ENNReal.toReal_nonneg ?_
      rw [treeWalkWeight]
      split_ifs
      · refine Walk.weight_nonneg (fun _ _ hadj ↦ ?_) _
        exact (hw_pert.pos ((mem_edgeSet (G := completeGraph V)).mpr hadj)).le
      · exact le_rfl
    exact nonneg_of_mul_nonneg_left (hsum_nn.trans (hwt' a b hab).2) hw_pos
  have hswap1 :
      ∑ e : (completeGraph V).edgeFinset, ℓ e * ((c e.1)⁻¹ *
          ∑ f : (completeGraph V).edgeFinset, c f.1 *
            ∑ T : S, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ)) =
        ∑ f : (completeGraph V).edgeFinset, c f.1 *
          ∑ T : S, x T * ∑ e : (completeGraph V).edgeFinset,
            (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) * (ℓ e / c e.1) := by
    calc ∑ e : (completeGraph V).edgeFinset, ℓ e * ((c e.1)⁻¹ *
            ∑ f : (completeGraph V).edgeFinset, c f.1 *
              ∑ T : S, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ))
        = ∑ e : (completeGraph V).edgeFinset,
            ∑ f : (completeGraph V).edgeFinset,
              (ℓ e / c e.1) * c f.1 *
                ∑ T : S, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [div_eq_mul_inv]; ring
      _ = ∑ f : (completeGraph V).edgeFinset,
            ∑ e : (completeGraph V).edgeFinset,
              (ℓ e / c e.1) * c f.1 *
                ∑ T : S, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) := Finset.sum_comm
      _ = ∑ f : (completeGraph V).edgeFinset, c f.1 *
            ∑ e : (completeGraph V).edgeFinset,
              ∑ T : S, x T * ((T.1.partialWalkEdgeCount e.1 f.1 : ℝ) * (ℓ e / c e.1)) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ ↦ by ring
      _ = ∑ f : (completeGraph V).edgeFinset, c f.1 *
            ∑ T : S, x T * ∑ e : (completeGraph V).edgeFinset,
              (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) * (ℓ e / c e.1) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.mul_sum]
  have hle_pert : ∀ f : (completeGraph V).edgeFinset,
      ∑ T : S, x T * ∑ e : (completeGraph V).edgeFinset,
          (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) * (ℓ e / c e.1) ≤
        B_dist * perturbedEdgeWeight C c ℓ f.1 := by
    intro f
    have hstep_le :
        ∑ T : S, x T * ∑ e : (completeGraph V).edgeFinset,
            (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) * (ℓ e / c e.1) ≤
          ∑ T : S, x T * ∑ e : (completeGraph V).edgeFinset,
            (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) * perturbedEdgeWeight C c ℓ e.1 := by
      refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (hx_nn T)
      rw [perturbedEdgeWeight]
      split_ifs with h'
      · exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact absurd e.2 h'
    rcases f with ⟨f_val, hf_fin⟩
    induction f_val using Sym2.ind with
    | _ u v =>
      have huv_ne : u ≠ v := by simpa using mem_edgeFinset.mp hf_fin
      refine hstep_le.trans ?_
      simp_rw [pair_sum_partialWalkEdgeCount_eq_weight]
      let g : (completeGraph V).PartialTreeEmbedding → ℝ := fun T ↦
        treeWalkWeight (completeGraph V) T (perturbedEdgeWeight C c ℓ) u v
      change ∑ T : S, (𝒯' T.1).toReal * g T.1 ≤ B_dist * perturbedEdgeWeight C c ℓ s(u, v)
      rw [← tsum_toReal_eq_sum_subtype ⌊B_hop⌋₊ hsupp g]
      exact (hwt' u v huv_ne).2
  calc ∑ e : (completeGraph V).edgeFinset, ℓ e * ((c e.1)⁻¹ *
          ∑ f : (completeGraph V).edgeFinset, c f.1 *
            ∑ T : S, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ))
      = ∑ f : (completeGraph V).edgeFinset, c f.1 *
          ∑ T : S, x T * ∑ e : (completeGraph V).edgeFinset,
            (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) * (ℓ e / c e.1) := hswap1
    _ ≤ ∑ f : (completeGraph V).edgeFinset, c f.1 * (B_dist * perturbedEdgeWeight C c ℓ f.1) :=
        Finset.sum_le_sum fun f _ ↦
          mul_le_mul_of_nonneg_left (hle_pert f) (hw.pos (mem_edgeFinset.mp f.2)).le
    _ = B_dist * ∑ f : (completeGraph V).edgeFinset, c f.1 * perturbedEdgeWeight C c ℓ f.1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ B_dist * 2 := mul_le_mul_of_nonneg_left hsum_pert hB_dist_nn
    _ = 2 * B_dist := by ring

private lemma isD1Router_of_dual_feasible {V : Type*} [Fintype V]
    [DecidableRel (completeGraph V).Adj] {c : Sym2 V → ℝ}
    (hc_nn : ∀ e ∈ (completeGraph V).edgeSet, 0 ≤ c e)
    (hc_pos : ∀ e ∈ (completeGraph V).edgeSet, 0 < c e)
    {B_hop B_dist ε : ℝ} (hB_hop : 1 ≤ B_hop) (hε0 : 0 < ε) (hB_dist : 1 ≤ 2 * B_dist)
    [Fintype {T : (completeGraph V).PartialTreeEmbedding //
      ∀ u v : T.vertices, (T.walk u v).length ≤ ⌊B_hop⌋₊}]
    (x : {T : (completeGraph V).PartialTreeEmbedding //
      ∀ u v : T.vertices, (T.walk u v).length ≤ ⌊B_hop⌋₊} → ℝ)
    (hx_nn : ∀ T, 0 ≤ x T) (hx_sum : ∑ T, x T = 1)
    (hx_cov : ∀ v : V, 1 - ε ≤ ∑ T, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v)
    (hx_cong : ∀ e : (completeGraph V).edgeFinset,
      (c e.1)⁻¹ * ∑ f : (completeGraph V).edgeFinset, c f.1 *
        ∑ T, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) ≤ 2 * B_dist) :
    ∃ 𝒯 : PMF ((completeGraph V).PartialTreeEmbedding),
      IsD1Router (completeGraph V) c B_hop ε (2 * B_dist) 𝒯 := by
  classical
  let S := {T : (completeGraph V).PartialTreeEmbedding //
    ∀ u v : T.vertices, (T.walk u v).length ≤ ⌊B_hop⌋₊}
  have hsum_enn : ∑ T : S, ENNReal.ofReal (x T) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ ↦ hx_nn T), hx_sum, ENNReal.ofReal_one]
  let μ : PMF S := PMF.ofFintype (fun T : S ↦ ENNReal.ofReal (x T)) hsum_enn
  let 𝒯 : PMF ((completeGraph V).PartialTreeEmbedding) := μ.map Subtype.val
  refine ⟨𝒯, hB_hop, hε0, hB_dist, ?_, ?_, ?_⟩
  · intro T hT u v
    rw [PMF.mem_support_map_iff] at hT
    obtain ⟨s, _, rfl⟩ := hT
    exact (Nat.le_floor_iff (by linarith)).mp (s.2 u v)
  · intro v
    have hind : ∑' T : (completeGraph V).PartialTreeEmbedding,
        ({T : (completeGraph V).PartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T =
        ∑ T : S, if v ∈ T.1.vertices then ENNReal.ofReal (x T) else 0 := by
      rw [pmf_map_indicator_tsum, tsum_fintype]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      change ((Subtype.val ⁻¹' {T' | v ∈ T'.vertices}) : Set S).indicator μ T =
        if v ∈ T.1.vertices then ENNReal.ofReal (x T) else 0
      by_cases hv : v ∈ T.1.vertices <;> simp [hv, μ]
    rw [hind, ENNReal.toReal_sum (fun T _ ↦ by split_ifs <;> simp)]
    have hreal : (∑ T : S, (if v ∈ T.1.vertices then ENNReal.ofReal (x T) else 0).toReal) =
        ∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hv : v ∈ T.1.vertices
      · simp [hv, hx_nn T]
      · simp [hv]
    rw [hreal]
    exact hx_cov v
  · intro e he
    let e' : (completeGraph V).edgeFinset := ⟨e, mem_edgeFinset.mpr he⟩
    have hinner : ∀ f : (completeGraph V).edgeFinset,
        ENNReal.ofReal (c f.1) *
          ∑' T : (completeGraph V).PartialTreeEmbedding,
            𝒯 T * (T.partialWalkEdgeCount e f.1 : ℝ≥0∞) =
        ENNReal.ofReal (c f.1 * ∑ T : S, x T * (T.1.partialWalkEdgeCount e f.1 : ℝ)) := by
      intro f
      have hmap : (∑' T : (completeGraph V).PartialTreeEmbedding,
            𝒯 T * (T.partialWalkEdgeCount e f.1 : ℝ≥0∞)) =
          ∑ T : S, ENNReal.ofReal (x T * (T.1.partialWalkEdgeCount e f.1 : ℝ)) := by
        rw [pmf_map_tsum_mul μ Subtype.val (fun T ↦ (T.partialWalkEdgeCount e f.1 : ℝ≥0∞)),
          tsum_fintype]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        simp only [μ, PMF.ofFintype_apply, ENNReal.ofReal_mul (hx_nn T), ENNReal.ofReal_natCast]
      rw [hmap, ← ENNReal.ofReal_sum_of_nonneg (fun T _ ↦ mul_nonneg (hx_nn T) (Nat.cast_nonneg _)),
        ← ENNReal.ofReal_mul (hc_nn f.1 (mem_edgeFinset.mp f.2))]
    let g_enn : Sym2 V → ℝ≥0∞ := fun f ↦ ENNReal.ofReal (c f) *
      ∑' T : (completeGraph V).PartialTreeEmbedding,
        𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)
    have hcoe_sum :
        (∑' f : (completeGraph V).edgeSet, g_enn f.1) =
        ∑ f : (completeGraph V).edgeFinset,
          ENNReal.ofReal (c f.1 * ∑ T : S, x T * (T.1.partialWalkEdgeCount e f.1 : ℝ)) := by
      rw [← sum_edgeFinset_eq_tsum_edgeSet (completeGraph V) g_enn,
        ← Finset.sum_coe_sort (completeGraph V).edgeFinset]
      exact Finset.sum_congr rfl fun f _ ↦ hinner f
    change (∑' f : (completeGraph V).edgeSet, g_enn f.1) ≤
      ENNReal.ofReal (2 * B_dist) * ENNReal.ofReal (c e)
    rw [hcoe_sum, ← ENNReal.ofReal_sum_of_nonneg (fun f _ ↦ mul_nonneg
      (hc_nn f.1 (mem_edgeFinset.mp f.2))
      (Finset.sum_nonneg fun T _ ↦ mul_nonneg (hx_nn T) (Nat.cast_nonneg _)))]
    have hc_pos_e : 0 < c e := hc_pos e he
    have hreal_bound :
        (∑ f : (completeGraph V).edgeFinset,
          c f.1 * ∑ T : S, x T * (T.1.partialWalkEdgeCount e f.1 : ℝ)) ≤
        (2 * B_dist) * c e := by
      have heq : ∑ f : (completeGraph V).edgeFinset,
          c f.1 * ∑ T : S, x T * (T.1.partialWalkEdgeCount e f.1 : ℝ) =
          c e * ((c e)⁻¹ * ∑ f : (completeGraph V).edgeFinset,
            c f.1 * ∑ T : S, x T * (T.1.partialWalkEdgeCount e f.1 : ℝ)) := by
        rw [mul_inv_cancel_left₀ hc_pos_e.ne']
      rw [heq]
      calc c e * ((c e)⁻¹ * ∑ f : (completeGraph V).edgeFinset,
            c f.1 * ∑ T : S, x T * (T.1.partialWalkEdgeCount e f.1 : ℝ))
          ≤ c e * (2 * B_dist) := mul_le_mul_of_nonneg_left (hx_cong e') hc_pos_e.le
        _ = (2 * B_dist) * c e := by ring
    exact (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq (ENNReal.ofReal_mul (by linarith))

/-- **Existence of $\mathcal{D}^{(1)}$-Routers**: for every polynomial weight-bound exponent `C`,
there exist universal constants `c_dil, c_cong ≥ 1` such that every nonempty finite complete
capacitated graph `(completeGraph V, c)` with `HasPolyBoundedWeights C c` and every exclusion
parameter `0 < ε < 1 / 3` admits a $\mathcal{D}^{(1)}$-router with dilation
`c_dil * (Real.log (|V| + 2)) ^ 3 / ε`, exclusion probability `ε`, and congestion
`c_cong * Real.log (|V| + 2) * Real.log (Real.log (|V| + 2) / ε)`. -/
theorem exists_d1Router (C : ℝ) :
    ∃ c_dil c_cong : ℝ, 1 ≤ c_dil ∧ 1 ≤ c_cong ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] {c : Sym2 V → ℝ},
        (completeGraph V).HasPolyBoundedWeights C c →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 / 3 →
          ∃ 𝒯 : PMF ((completeGraph V).PartialTreeEmbedding),
            IsD1Router (completeGraph V) c
              (c_dil * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 / ε)
              ε
              (c_cong * Real.log ((Fintype.card V : ℝ) + 2) *
                Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε))
              𝒯 := by
  obtain ⟨c_hop, c_dist, hc_hop, hc_dist, hHHZ⟩ :=
    haeuplerHershkowitzZuzic_partialTreeEmbedding_expected_walk_weight (max C 0 + 2)
  refine ⟨c_hop, 2 * c_dist, hc_hop, by linarith, ?_⟩
  intro V _ _ c hw ε hε0 hε1
  have hlog1 : 1 < Real.log ((Fintype.card V : ℝ) + 2) := one_lt_log_card_add_two
  have hlog2 : 1 < Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε) :=
    one_lt_log_log_card_add_two_div hε0 hε1
  set B_hop : ℝ := c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 / ε
  set B_dist : ℝ := c_dist * Real.log ((Fintype.card V : ℝ) + 2) *
    Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε)
  have hB_hop : 1 ≤ B_hop := by
    have hpow : 1 ≤ (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 := one_le_pow₀ hlog1.le
    have hnum : 1 ≤ c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 := by nlinarith
    rw [le_div_iff₀ hε0]; linarith
  have hB_dist : 1 ≤ B_dist := by
    have h1 : 1 ≤ c_dist * Real.log ((Fintype.card V : ℝ) + 2) := by nlinarith
    nlinarith
  have hcong_eq : (2 * c_dist) * Real.log ((Fintype.card V : ℝ) + 2) *
      Real.log (Real.log ((Fintype.card V : ℝ) + 2) / ε) = 2 * B_dist := by
    simp only [B_dist]; ring
  rw [hcong_eq]
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · exact subsingleton_d1Router_exists c hB_hop hε0 (by linarith)
  · classical
    let E := (completeGraph V).edgeFinset
    have hE_ne : Nonempty E := by
      obtain ⟨a, b, hab⟩ := exists_pair_ne V
      exact ⟨⟨s(a, b), mem_edgeFinset.mpr hab⟩⟩
    let S := {T : (completeGraph V).PartialTreeEmbedding //
      ∀ u v : T.vertices, (T.walk u v).length ≤ ⌊B_hop⌋₊}
    have _ : Finite S := PartialTreeEmbedding.finite_walk_length_le (completeGraph V) ⌊B_hop⌋₊
    let _ : Fintype S := Fintype.ofFinite S
    let Λ : Set (S → ℝ) :=
      {x : S → ℝ | (∀ T : S, 0 ≤ x T) ∧ (∑ T : S, x T = 1) ∧
        ∀ v : V, 1 - ε ≤ ∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v}
    have hΛ_conv : Convex ℝ Λ := fun x hx y hy a b ha hb hab ↦ by
      refine ⟨fun T ↦ add_nonneg (mul_nonneg ha (hx.1 T)) (mul_nonneg hb (hy.1 T)), ?_, ?_⟩
      · calc ∑ T : S, (a • x + b • y) T = ∑ T : S, (a * x T + b * y T) := rfl
          _ = a * (∑ T : S, x T) + b * (∑ T : S, y T) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 1 := by rw [hx.2.1, hy.2.1]; linarith
      · intro v
        have hsum_v :
            (∑ T : S, (a • x + b • y) T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v) =
              a * (∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v) +
                b * (∑ T : S, y T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v) := by
          have hpt : ∀ T : S,
              (a • x + b • y) T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v =
                a * (x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v) +
                  b * (y T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v) := fun T ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum_v]
        have hax := mul_le_mul_of_nonneg_left (hx.2.2 v) ha
        have hby := mul_le_mul_of_nonneg_left (hy.2.2 v) hb
        linarith [show a * (1 - ε) + b * (1 - ε) = 1 - ε by rw [← add_mul, hab, one_mul]]
    have hΛ_comp : IsCompact Λ := by
      have hsub_box : Λ ⊆ Set.pi Set.univ (fun _ : S ↦ Set.Icc (0 : ℝ) 1) := by
        intro x hx T _
        exact ⟨hx.1 T, hx.2.1 ▸ Finset.single_le_sum (fun T' _ ↦ hx.1 T') (Finset.mem_univ T)⟩
      have hΛ_closed : IsClosed Λ := by
        have h1 : IsClosed {x : S → ℝ | ∀ T : S, 0 ≤ x T} := by
          have heq : {x : S → ℝ | ∀ T : S, 0 ≤ x T} =
              ⋂ T : S, (fun x : S → ℝ ↦ x T) ⁻¹' Set.Ici 0 := by ext x; simp
          rw [heq]; exact isClosed_iInter fun T ↦ isClosed_Ici.preimage (continuous_apply T)
        have h2 : IsClosed {x : S → ℝ | ∑ T : S, x T = 1} :=
          isClosed_singleton.preimage
            (continuous_finsetSum Finset.univ fun T _ ↦ continuous_apply T)
        have h3 : IsClosed {x : S → ℝ | ∀ v : V,
            1 - ε ≤ ∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v} := by
          have heq : {x : S → ℝ | ∀ v : V,
              1 - ε ≤ ∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v} =
              ⋂ v : V, (fun x : S → ℝ ↦
                ∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v) ⁻¹'
                  Set.Ici (1 - ε) := by ext x; simp
          rw [heq]
          refine isClosed_iInter fun v ↦ isClosed_Ici.preimage ?_
          exact continuous_finsetSum Finset.univ fun T _ ↦
            (continuous_apply T).mul continuous_const
        have hΛ_eq : Λ = {x : S → ℝ | ∀ T : S, 0 ≤ x T} ∩
            ({x : S → ℝ | ∑ T : S, x T = 1} ∩ {x : S → ℝ | ∀ v : V,
              1 - ε ≤ ∑ T : S, x T * T.1.vertices.indicator (fun _ ↦ (1 : ℝ)) v}) := by
          ext x; simp [Λ]
        rw [hΛ_eq]; exact h1.inter (h2.inter h3)
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΛ_closed hsub_box
    let ΦLM : (S → ℝ) →ₗ[ℝ] (E → ℝ) :=
      { toFun := fun x e ↦ (c e.1)⁻¹ * ∑ f : E, c f.1 *
          ∑ T : S, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ)
        map_add' := fun x y ↦ by
          ext e; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
        map_smul' := fun r x ↦ by
          ext e
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hr : (∑ f : E, c f.1 *
              ∑ T : S, (r * x T) * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ)) =
              r * ∑ f : E, c f.1 *
                ∑ T : S, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            have hr2 : (∑ T : S, (r * x T) * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ)) =
                r * ∑ T : S, x T * (T.1.partialWalkEdgeCount e.1 f.1 : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ by ring
            rw [hr2]; ring
          rw [hr]; ring }
    have hΦ_cont : Continuous ΦLM := by
      refine continuous_pi fun e ↦ continuous_const.mul ?_
      refine continuous_finsetSum Finset.univ fun f _ ↦ continuous_const.mul ?_
      exact continuous_finsetSum Finset.univ fun T _ ↦ (continuous_apply T).mul continuous_const
    have hmaxC : max C 0 + 2 = C + 2 := by
      rw [max_eq_left ((hasPolyBoundedWeights_iff _ _ _).mp hw).1]
    have hHHZ_inst : ∀ {w : Sym2 V → ℝ},
        (completeGraph V).HasPolyBoundedWeights (C + 2) w →
        ∃ 𝒯' : PMF ((completeGraph V).PartialTreeEmbedding),
          (∀ T ∈ 𝒯'.support, ∀ u v : T.vertices, ((T.walk u v).length : ℝ) ≤ B_hop) ∧
          (∀ v : V, 1 - ε ≤
            (∑' T : (completeGraph V).PartialTreeEmbedding,
              ({T : (completeGraph V).PartialTreeEmbedding | v ∈ T.vertices} :
                Set _).indicator 𝒯' T).toReal) ∧
          (∀ u v : V, u ≠ v →
            Summable (fun T : (completeGraph V).PartialTreeEmbedding ↦
              (𝒯' T).toReal * treeWalkWeight (completeGraph V) T w u v) ∧
            (∑' T : (completeGraph V).PartialTreeEmbedding,
              (𝒯' T).toReal * treeWalkWeight (completeGraph V) T w u v) ≤ B_dist * w s(u, v)) := by
      intro w hw_w
      rw [← hmaxC] at hw_w
      obtain ⟨𝒯', hlen', hcov', hwt'⟩ := hHHZ hw_w hε0 hε1
      exact ⟨𝒯', hlen', hcov', fun u v huv ↦ by simpa [treeWalkWeight] using hwt' u v huv⟩
    have horacle : ∀ ℓ : E → ℝ, (∀ e, 0 ≤ ℓ e) → ∑ e : E, ℓ e = 1 →
        ∃ y ∈ ΦLM '' Λ, ∑ e : E, ℓ e * y e ≤ 2 * B_dist := by
      intro ℓ hℓ_nn hℓ_sum
      obtain ⟨x, hxΛ, hx_bound⟩ :=
        exists_dual_feasible_of_hhz hw hHHZ_inst ℓ hℓ_nn hℓ_sum
      exact ⟨ΦLM x, ⟨x, hxΛ, rfl⟩, hx_bound⟩
    have hℓ₀_nn : ∀ _ : E, (0 : ℝ) ≤ (Fintype.card E : ℝ)⁻¹ := fun _ ↦ by positivity
    have hℓ₀_sum : ∑ _ : E, (Fintype.card E : ℝ)⁻¹ = 1 := by
      have hcard_ne : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
    obtain ⟨y₀, hy₀, _⟩ := horacle (fun _ ↦ (Fintype.card E : ℝ)⁻¹) hℓ₀_nn hℓ₀_sum
    obtain ⟨y, ⟨x, hxΛ, rfl⟩, hy_bound⟩ := exists_le_of_compact_convex_minimax ⟨y₀, hy₀⟩
      (hΛ_conv.linear_image ΦLM) (hΛ_comp.image hΦ_cont) (by linarith) horacle
    exact isD1Router_of_dual_feasible (fun e he ↦ (hw.pos he).le) (fun e he ↦ hw.pos he)
      hB_hop hε0 (by linarith) x hxΛ.1 hxΛ.2.1 hxΛ.2.2 hy_bound

end D1RouterExistence

end Papers.«arxiv_2011_10446»
