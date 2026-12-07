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

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2011_10446.GeneralRouting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Integral Packet Routing, Chernoff Concentration, and Concrete Witnesses

This module formalizes Section 2.2 (lines 351–356) and Section 1.3 (Theorem 1.3)
of Ghaffari, Haeupler, and Zuzic (*Hop-Constrained Oblivious Routing*, `arXiv:2011.10446v2`),
lifting
fractional hop-constrained oblivious routings (`thmGeneralRouting`) to integral random
path sampling (`walkPiMeasure`) with Chernoff tail bounds, expected maximum congestion
guarantees, and concrete `[Nontrivial]` witnesses:

1. **Simple-path cycle elimination and integral demand embedding**:
   `IsHopObliviousRouting.bypassScheme`, `requestDemand`, and
   `optHopCongestion_requestDemand_le_of_walks`.
2. **Independent integral sampling and Chernoff bounds (`Section 2.2`)**:
   `walkPiMeasure`, `maxWalkCongestion`,
   `integral_routing_chernoff_edge_le`,
   `integral_routing_chernoff_union_le`, and
   `integral_routing_expected_max_le` (exponential moment bound via Jensen's
   inequality).
3. **Informal main theorems (Theorem 1.3)**:
   `thm_main_informal_unit` (unconditional on unit-capacity connected graphs),
   `thm_main_informal_capacitated` (expected maximum congestion on polynomially
   capacitated connected graphs under `1 ≤ C_star * c_min`), and
   `thm_main_whp_capacitated` (with-high-probability `O(α) * C_star` bound).
4. **Joint and formalization-note witnesses**:
   `exists_cycleGraph_four_joint_routing_witness` on `cycleGraph 4` and
   `exists_bot_fin_two_partial_vs_total_routing` on `⊥ : SimpleGraph (Fin 2)`.

## Main declarations

- `IsHopObliviousRouting.bypassScheme`
- `requestDemand`, `optHopCongestion_requestDemand_le_of_walks`
- `walkPiMeasure`, `maxWalkCongestion`
- `integral_routing_chernoff_edge_le`, `integral_routing_chernoff_union_le`,
  `integral_routing_expected_max_le`
- `thm_main_informal_unit`, `thm_main_informal_capacitated`,
  `thm_main_whp_capacitated`
- `exists_cycleGraph_four_joint_routing_witness`,
  `exists_bot_fin_two_partial_vs_total_routing`

## Source correspondence

Corresponds to `main2.tex` Section 1.3 (Theorem 1.3)
and Section 2.2 (lines 351–356).

## Formalization notes

See `README.md ## Formalization Notes`:
1. Totality on disconnected graphs (`⊥ : SimpleGraph (Fin 2)`) requires `G.Connected` for total
   `HopRoutingScheme`s, while `thmGeneralRouting_partial` holds without connectivity.
2. All-pairs hop-stretch bounds (`main2.tex:345,390-392,568`) require the `G.edist s t ≤ h` guard
   even on connected graphs (`not_exists_unrestricted_hop_stretch_thmGeneralRouting` on
   `pathGraph n`), whereas requested pairs `req i` routed by `p_opt i` satisfy `G.edist ≤ h`
   automatically and carry the unguarded hop bound.
3. Section 2.2 (line 355) uses `1 ≤ C_star * c_min` on capacitated graphs (`thm_main_informal_unit`
   derives this automatically for all non-diagonal unit-capacity demands, while
   `thm_main_informal_capacitated` and `thm_main_whp_capacitated` keep it explicit).
-/

public section

open Finset Function MeasureTheory SimpleGraph
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.«arxiv_2011_10446»

/-! ### 1. Cycle Simplification and Integral Request Demands -/

section FractionalToIntegral

private lemma walk_eq_nil_of_isPath_self' {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsPath) : p = Walk.nil := by
  cases p with
  | nil => rfl
  | @cons _ v _ hadj q =>
    exfalso
    have hnodup : (Walk.cons hadj q).support.Nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1 q.end_mem_support

private def walkCast {V : Type*} {G : SimpleGraph V} {u v s t : V}
    (hu : u = s) (hv : v = t) (p : G.Walk u v) : G.Walk s t :=
  hu ▸ hv ▸ p

private lemma walkCast_length {V : Type*} {G : SimpleGraph V} {u v s t : V}
    (hu : u = s) (hv : v = t) (p : G.Walk u v) :
    (walkCast hu hv p).length = p.length := by
  subst hu hv; rfl

private lemma walkCast_edgeCount {V : Type*} {G : SimpleGraph V} {u v s t : V}
    (hu : u = s) (hv : v = t) (p : G.Walk u v) (e : Sym2 V) :
    (walkCast hu hv p).edgeCount e = p.edgeCount e := by
  subst hu hv; rfl

/-- Simplifying every sampled walk via `SimpleGraph.bypassScheme` preserves
`IsHopObliviousRouting` and guarantees that every support walk is a simple path. -/
theorem IsHopObliviousRouting.bypassScheme {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} {h : ℕ} {β α : ℝ} {R : G.HopRoutingScheme}
    (hR : IsHopObliviousRouting G c h β α R) :
    IsHopObliviousRouting G c h β α (SimpleGraph.bypassScheme R) ∧
      ∀ s t : V, ∀ p ∈ (SimpleGraph.bypassScheme R s t).support, p.IsPath := by
  refine ⟨⟨hR.1, hR.2.1, fun s t hst p hp ↦ bypassScheme_length_le R (hR.2.2.1 s t hst) hp,
    fun D hD ↦ ?_⟩, fun s t p hp ↦ bypassScheme_isPath R s t hp⟩
  exact (hopCongestionENN_bypassScheme_le G c D R).trans (hR.2.2.2 D hD)

/-- Demand matrix induced by an integral list of `(s_i, t_i)` requests: `requestDemand req u v`
counts `{i : Fin k | req i = (u, v)}`. -/
@[expose] noncomputable def requestDemand {V : Type*} {k : ℕ} (req : Fin k → V × V)
    (u v : V) : ℝ := by
  classical exact ((Finset.univ.filter fun i : Fin k ↦ req i = (u, v)).card : ℝ)

lemma requestDemand_def {V : Type*} {k : ℕ} (req : Fin k → V × V) (u v : V) :
    requestDemand req u v =
      by classical exact ((Finset.univ.filter fun i : Fin k ↦ req i = (u, v)).card : ℝ) := rfl

/-- Every entry of `requestDemand req` is nonnegative. -/
lemma requestDemand_nonneg {V : Type*} {k : ℕ} (req : Fin k → V × V) (u v : V) :
    0 ≤ requestDemand req u v := by
  classical
  exact Nat.cast_nonneg _

/-- Any deterministic collection `p_opt` of `≤ h`-hop walks routing `req` with congestion at most
`C_star` certifies `optHopCongestion G c h (requestDemand req) ≤ C_star`. -/
theorem optHopCongestion_requestDemand_le_of_walks {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) {h k : ℕ} (req : Fin k → V × V)
    (p_opt : ∀ i : Fin k, G.Walk (req i).1 (req i).2)
    (hp_len : ∀ i : Fin k, (p_opt i).length ≤ h)
    {C_star : ℝ} (hC_star : 0 ≤ C_star)
    (hp_cong : ∀ e ∈ G.edgeSet, ((∑ i : Fin k, (p_opt i).edgeCount e : ℕ) : ℝ) ≤ C_star * c e) :
    G.optHopCongestion c (h : ℕ∞) (requestDemand req) ≤ ENNReal.ofReal C_star := by
  classical
  let S : V → V → Finset (Fin k) := fun u v ↦ Finset.univ.filter fun i : Fin k ↦ req i = (u, v)
  have hS_ne : ∀ u v : V, 0 < requestDemand req u v → (S u v).Nonempty := fun u v huv ↦ by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : requestDemand req u v = 0 := by simp [requestDemand_def, S, hemp]
    linarith
  let uPMF : ∀ u v : V, 0 < requestDemand req u v → PMF (Fin k) := fun u v huv ↦
    PMF.ofFintype (fun i ↦ if i ∈ S u v then ((S u v).card : ℝ≥0∞)⁻¹ else 0) (by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hS_ne u v huv)).ne')
        (ENNReal.natCast_ne_top _))
  let g : ∀ u v : V, (S u v).Nonempty → Fin k → G.Walk u v := fun u v hne i ↦
    if hi : req i = (u, v) then walkCast (congrArg Prod.fst hi) (congrArg Prod.snd hi) (p_opt i)
    else
      have hch := (Finset.mem_filter.mp hne.choose_spec).2
      walkCast (congrArg Prod.fst hch) (congrArg Prod.snd hch) (p_opt hne.choose)
  let P : ∀ s t : V, 0 < requestDemand req s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ (h : ℕ∞)} :=
    fun s t hst ↦ ⟨(uPMF s t hst).map (g s t (hS_ne s t hst)), fun p hp ↦ by
      rw [PMF.mem_support_map_iff] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      have hi_ne : (uPMF s t hst) i ≠ 0 := (PMF.mem_support_iff _ i).mp hi
      have hiS : i ∈ S s t := by
        by_contra hnot
        exact hi_ne (by simp [uPMF, hnot])
      have hreq : req i = (s, t) := (Finset.mem_filter.mp hiS).2
      simp only [g, hreq, ↓reduceDIte, walkCast_length]
      exact Nat.cast_le.mpr (hp_len i)⟩
  rw [optHopCongestion_def]
  refine (iInf_le (fun Q : ∀ s t : V, 0 < requestDemand req s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ (h : ℕ∞)} ↦
    hopCongestionENN G c fun e ↦ ∑ s : V, ∑ t : V,
      if hst : 0 < requestDemand req s t then
        ENNReal.ofReal (requestDemand req s t) * walkExpectedEdgeCount (Q s t hst).1 e
      else 0) P).trans ?_
  rw [hopCongestionENN_le_iff hc]
  intro e he
  have hterm : ∀ s t : V,
      (if hst : 0 < requestDemand req s t then
        ENNReal.ofReal (requestDemand req s t) * walkExpectedEdgeCount (P s t hst).1 e
      else 0) = ∑ i ∈ S s t, ((p_opt i).edgeCount e : ℝ≥0∞) := fun s t ↦ by
    by_cases hst : 0 < requestDemand req s t
    · simp only [hst, ↓reduceDIte, P]
      rw [walkExpectedEdgeCount_map, tsum_fintype]
      have hsum_i : ∑ i : Fin k, (uPMF s t hst) i *
            (((g s t (hS_ne s t hst) i).edgeCount e : ℝ≥0∞)) =
          ((S s t).card : ℝ≥0∞)⁻¹ * ∑ i ∈ S s t, ((p_opt i).edgeCount e : ℝ≥0∞) := by
        have hpt : ∀ i : Fin k, (uPMF s t hst) i *
              ((g s t (hS_ne s t hst) i).edgeCount e : ℝ≥0∞) =
            if i ∈ S s t then ((S s t).card : ℝ≥0∞)⁻¹ * ((p_opt i).edgeCount e : ℝ≥0∞)
            else 0 := fun i ↦ by
          by_cases hiS : i ∈ S s t
          · have hreq : req i = (s, t) := (Finset.mem_filter.mp hiS).2
            simp only [uPMF, PMF.ofFintype_apply, hiS, ↓reduceIte, g, hreq, ↓reduceDIte,
              walkCast_edgeCount]
          · simp [uPMF, hiS]
        simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      rw [hsum_i]
      have hcard_eq : ENNReal.ofReal (requestDemand req s t) = ((S s t).card : ℝ≥0∞) := by
        rw [requestDemand_def]; simp [S]
      have hcard_ne0 : ((S s t).card : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hS_ne s t hst)).ne'
      rw [hcard_eq, ← mul_assoc, ENNReal.mul_inv_cancel hcard_ne0 (ENNReal.natCast_ne_top _),
        one_mul]
    · have hemp : S s t = ∅ := by
        by_contra hne
        have hpos : 0 < (S s t).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        exact hst (by simp [requestDemand_def, S, hpos])
      simp [hst, hemp]
  have hsum_all : (∑ s : V, ∑ t : V,
        if hst : 0 < requestDemand req s t then
          ENNReal.ofReal (requestDemand req s t) * walkExpectedEdgeCount (P s t hst).1 e
        else 0) = ((∑ i : Fin k, (p_opt i).edgeCount e : ℕ) : ℝ≥0∞) := by
    simp_rw [hterm]
    have hpair : ∑ s : V, ∑ t : V, ∑ i ∈ S s t, ((p_opt i).edgeCount e : ℝ≥0∞) =
        ∑ p : V × V, ∑ i ∈ Finset.univ with req i = p, ((p_opt i).edgeCount e : ℝ≥0∞) := by
      rw [Fintype.sum_prod_type]
    rw [hpair, Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := req) (f := fun i : Fin k ↦ ((p_opt i).edgeCount e : ℝ≥0∞))
      (fun _ _ ↦ Finset.mem_univ _), Nat.cast_sum]
  rw [hsum_all]
  calc ((∑ i : Fin k, (p_opt i).edgeCount e : ℕ) : ℝ≥0∞)
      = ENNReal.ofReal ((∑ i : Fin k, (p_opt i).edgeCount e : ℕ) : ℝ) :=
        (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (C_star * c e) := ENNReal.ofReal_le_ofReal (hp_cong e he)
    _ = ENNReal.ofReal C_star * ENNReal.ofReal (c e) := ENNReal.ofReal_mul hC_star

end FractionalToIntegral

/-! ### 2. Independent Integral Sampling, Chernoff Bounds, and Exponential Moment Method -/

section IntegralSampling

/-- Scoped discrete measurable space on graph walks `G.Walk u v`. -/
scoped instance instMeasurableSpaceWalk {V : Type*} {G : SimpleGraph V} {u v : V} :
    MeasurableSpace (G.Walk u v) := ⊤

/-- Scoped `MeasurableSingletonClass` for the discrete measurable space on graph walks. -/
scoped instance instMeasurableSingletonClassWalk {V : Type*} {G : SimpleGraph V} {u v : V} :
    MeasurableSingletonClass (G.Walk u v) := ⟨fun _ ↦ trivial⟩

/-- Independent product probability measure over sampled walks `ω : ∀ i : Fin k, G.Walk s_i t_i`
induced by a routing scheme `R` and request sequence `req : Fin k → V × V`. -/
@[expose] noncomputable def walkPiMeasure {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (req : Fin k → V × V) (R : G.HopRoutingScheme) :
    MeasureTheory.Measure (∀ i : Fin k, G.Walk (req i).1 (req i).2) :=
  MeasureTheory.Measure.pi fun i ↦ (R (req i).1 (req i).2).toMeasure

lemma walkPiMeasure_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (req : Fin k → V × V) (R : G.HopRoutingScheme) :
    walkPiMeasure req R = MeasureTheory.Measure.pi fun i ↦ (R (req i).1 (req i).2).toMeasure := rfl

/-- `walkPiMeasure req R` is a probability measure on sampled walk tuples. -/
instance instIsProbabilityMeasureWalkPiMeasure {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (req : Fin k → V × V) (R : G.HopRoutingScheme) :
    MeasureTheory.IsProbabilityMeasure (walkPiMeasure req R) := by
  dsimp only [walkPiMeasure]
  infer_instance

/-- Maximum edge congestion `max_{e ∈ E(G)} (∑ i, flow(ω_i)_e) / c_e` of an integral collection of
walks `ω`, defaulting to `0` on edgeless graphs. -/
@[expose] noncomputable def maxWalkCongestion {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) {k : ℕ} {req : Fin k → V × V}
    (ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2) : ℝ := by
  classical exact if hE : G.edgeFinset.Nonempty then
    G.edgeFinset.sup' hE fun e ↦ (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e
  else 0

lemma maxWalkCongestion_def {V : Type*} [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    {k : ℕ} {req : Fin k → V × V} (ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2) :
    maxWalkCongestion G c ω = by
      classical exact if hE : G.edgeFinset.Nonempty then
        G.edgeFinset.sup' hE fun e ↦ (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e
      else 0 := rfl

/-- `maxWalkCongestion G c ω` is nonnegative whenever all edge capacities are positive. -/
lemma maxWalkCongestion_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 < c e) {k : ℕ} {req : Fin k → V × V}
    (ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2) :
    0 ≤ maxWalkCongestion G c ω := by
  classical
  rw [maxWalkCongestion_def]
  split_ifs with hE
  · obtain ⟨e, he⟩ := hE
    exact le_trans (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (hc e (mem_edgeFinset.mp he)).le) (Finset.le_sup' (fun f ↦
        (∑ i : Fin k, ((ω i).edgeCount f : ℝ)) / c f) he)
  · exact le_rfl

lemma maxWalkCongestion_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 < c e) {k : ℕ} {req : Fin k → V × V}
    (ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2) {B : ℝ} (hB : 0 ≤ B) :
    maxWalkCongestion G c ω ≤ B ↔
      ∀ e ∈ G.edgeSet, (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) ≤ B * c e := by
  classical
  rw [maxWalkCongestion_def]
  split_ifs with hE
  · rw [Finset.sup'_le_iff]
    constructor
    · intro h e he
      exact (div_le_iff₀ (hc e he)).mp (h e (mem_edgeFinset.mpr he))
    · intro h e he
      exact (div_le_iff₀ (hc e (mem_edgeFinset.mp he))).mpr (h e (mem_edgeFinset.mp he))
  · constructor
    · intro _ e he
      exact absurd ⟨e, mem_edgeFinset.mpr he⟩ hE
    · intro _; exact hB

/-- Any edge's fractional congestion `(∑ i, (ω i).edgeCount e) / c e` is at most
`maxWalkCongestion G c ω`. -/
lemma div_edgeCount_le_maxWalkCongestion {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : Sym2 V → ℝ) {k : ℕ} {req : Fin k → V × V}
    (ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e ≤ maxWalkCongestion G c ω := by
  classical
  rw [maxWalkCongestion_def]
  split_ifs with hE
  · exact Finset.le_sup' (fun f ↦ (∑ i : Fin k, ((ω i).edgeCount f : ℝ)) / c f)
      (by simpa [mem_edgeFinset] using he)
  · exact absurd ⟨e, by simpa [mem_edgeFinset] using he⟩ hE

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hfn : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert ht (f := fun i ↦ f i x)
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have ht_emp : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht_emp
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma measurable_edgeLoad_div {V : Type*} {G : SimpleGraph V} (c : Sym2 V → ℝ)
    {k : ℕ} (req : Fin k → V × V) (e : Sym2 V) :
    Measurable (fun ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2 ↦
      (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e) := by
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const (c e)
  exact (measurable_from_top (f := fun p : G.Walk (req i).1 (req i).2 ↦
    ((p.edgeCount e : ℝ)))).comp (measurable_pi_apply i)

private lemma measurable_maxWalkCongestion {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) {k : ℕ} (req : Fin k → V × V) :
    Measurable (fun ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2 ↦ maxWalkCongestion G c ω) := by
  classical
  by_cases hE : G.edgeFinset.Nonempty
  · have heq : (fun ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2 ↦ maxWalkCongestion G c ω) =
        fun ω ↦ G.edgeFinset.sup' hE fun e ↦ (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e := by
      ext ω; simp [maxWalkCongestion_def, hE]
    rw [heq]
    exact measurable_finset_sup' G.edgeFinset hE _ fun e _ ↦ measurable_edgeLoad_div c req e
  · have heq : (fun ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2 ↦ maxWalkCongestion G c ω) =
        fun _ ↦ 0 := by
      ext ω; simp [maxWalkCongestion_def, hE]
    rw [heq]
    exact measurable_const

private lemma ae_isPath_walkPiMeasure {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (req : Fin k → V × V) {R : G.HopRoutingScheme}
    (hpath : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath) :
    ∀ᵐ ω ∂(walkPiMeasure req R), ∀ i : Fin k, (ω i).IsPath := by
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ p ∂(R (req i).1 (req i).2).toMeasure, p.IsPath := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff (R (req i).1 (req i).2) (by trivial)]
    exact Set.disjoint_left.mpr fun p hp hpnot ↦ hpnot (hpath _ _ p hp)
  have hmp := measurePreserving_eval (fun j : Fin k ↦ (R (req j).1 (req j).2).toMeasure) i
  exact hmp.quasiMeasurePreserving.ae h1

private lemma iIndepFun_edgeCount_walkPiMeasure {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (req : Fin k → V × V) (R : G.HopRoutingScheme) (e : Sym2 V) :
    ProbabilityTheory.iIndepFun
      (fun (i : Fin k) (ω : ∀ j : Fin k, G.Walk (req j).1 (req j).2) ↦
        ((ω i).edgeCount e : ℝ))
      (walkPiMeasure req R) :=
  ProbabilityTheory.iIndepFun_pi (X := fun _ p ↦ ((Walk.edgeCount p e : ℝ)))
    fun _ ↦ measurable_from_top.aemeasurable

private lemma ae_mem_Icc_edgeCount_walkPiMeasure {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (req : Fin k → V × V) {R : G.HopRoutingScheme}
    (hpath : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath) (e : Sym2 V) (i : Fin k) :
    ∀ᵐ ω ∂(walkPiMeasure req R), ((ω i).edgeCount e : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_isPath_walkPiMeasure req hpath] with ω hω
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast (hω i).edgeCount_le_one e⟩

private lemma integral_edgeCount_eq_walkExpected {V : Type*} {G : SimpleGraph V}
    {u v : V} {μ : PMF (G.Walk u v)} (hpath : ∀ p ∈ μ.support, p.IsPath) (e : Sym2 V) :
    ENNReal.ofReal (∫ p : G.Walk u v, (p.edgeCount e : ℝ) ∂μ.toMeasure) =
      walkExpectedEdgeCount μ e := by
  have hint : Integrable (fun p : G.Walk u v ↦ (p.edgeCount e : ℝ)) μ.toMeasure := by
    refine Integrable.of_mem_Icc 0 1 measurable_from_top.aemeasurable ?_
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff μ (by trivial)]
    exact Set.disjoint_left.mpr fun p hp hpnot ↦
      hpnot ⟨Nat.cast_nonneg _, by exact_mod_cast (hpath p hp).edgeCount_le_one e⟩
  have hts : ∫ p : G.Walk u v, (p.edgeCount e : ℝ) ∂μ.toMeasure =
      ∑' p : G.Walk u v, (μ p).toReal * (p.edgeCount e : ℝ) := by
    simpa [smul_eq_mul] using PMF.integral_eq_tsum μ (fun p ↦ (p.edgeCount e : ℝ)) hint
  have hsumm : Summable (fun p : G.Walk u v ↦ (μ p).toReal * (p.edgeCount e : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
      (fun p ↦ ?_) (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top))
    by_cases hp : p ∈ μ.support
    · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by exact_mod_cast (hpath p hp).edgeCount_le_one e)
    · simp [(μ.apply_eq_zero_iff p).2 hp]
  rw [hts, ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hsumm,
    walkExpectedEdgeCount_def]
  refine tsum_congr fun p ↦ ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top p),
    ENNReal.ofReal_natCast]

private lemma sum_integral_edgeCount_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) {h : ℕ} {β α : ℝ} {R : G.HopRoutingScheme}
    (hR : IsHopObliviousRouting G c h β α R)
    (hpath : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath)
    {k : ℕ} (req : Fin k → V × V)
    {C_star : ℝ} (hC_star : 0 ≤ C_star)
    (hopt : G.optHopCongestion c (h : ℕ∞) (requestDemand req) ≤ ENNReal.ofReal C_star)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (∑ i : Fin k, ∫ ω, ((ω i).edgeCount e : ℝ) ∂(walkPiMeasure req R)) ≤ α * C_star * c e := by
  classical
  have hα : 0 ≤ α := by linarith [hR.2.1]
  have hce : 0 ≤ c e := (hc e he).le
  have hcoord : ∀ i : Fin k, ∫ ω, ((ω i).edgeCount e : ℝ) ∂(walkPiMeasure req R) =
      ∫ p : G.Walk (req i).1 (req i).2, (p.edgeCount e : ℝ) ∂(R (req i).1 (req i).2).toMeasure :=
    fun i ↦ by
      have hmp := measurePreserving_eval (fun j : Fin k ↦ (R (req j).1 (req j).2).toMeasure) i
      rw [walkPiMeasure_def, ← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        measurable_from_top.aestronglyMeasurable]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hα hC_star) hce),
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
      rw [hcoord i]; exact integral_nonneg fun _ ↦ Nat.cast_nonneg _]
  have hsum_enn : (∑ i : Fin k,
        ENNReal.ofReal (∫ ω, ((ω i).edgeCount e : ℝ) ∂(walkPiMeasure req R))) =
      hopFlowENN G (requestDemand req) R e := by
    have hpt : ∀ i : Fin k, ENNReal.ofReal (∫ ω, ((ω i).edgeCount e : ℝ) ∂(walkPiMeasure req R)) =
        walkExpectedEdgeCount (R (req i).1 (req i).2) e := fun i ↦ by
      rw [hcoord i]
      exact integral_edgeCount_eq_walkExpected (hpath _ _) e
    simp_rw [hpt]
    rw [hopFlowENN_def, ← Fintype.sum_prod_type']
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := req) (f := fun i : Fin k ↦ walkExpectedEdgeCount (R (req i).1 (req i).2) e)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun ⟨s, t⟩ _ ↦ ?_
    have hconst : ∑ i ∈ Finset.univ with req i = (s, t),
          walkExpectedEdgeCount (R (req i).1 (req i).2) e =
        ∑ _i ∈ Finset.univ with req _i = (s, t), walkExpectedEdgeCount (R s t) e :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hreq : req i = (s, t) := (Finset.mem_filter.mp hi).2
        rw [hreq]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, requestDemand_def]
    simp
  rw [hsum_enn]
  have hflow_le := (hopCongestionENN_le_iff hc).mp
    (hR.2.2.2 (requestDemand req) (requestDemand_nonneg req)) e he
  calc hopFlowENN G (requestDemand req) R e
      ≤ (ENNReal.ofReal α * G.optHopCongestion c (h : ℕ∞) (requestDemand req)) *
          ENNReal.ofReal (c e) := hflow_le
    _ ≤ (ENNReal.ofReal α * ENNReal.ofReal C_star) * ENNReal.ofReal (c e) := by gcongr
    _ = ENNReal.ofReal (α * C_star * c e) := by
        rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul (mul_nonneg hα hC_star)]

/-- **Single-edge multiplicative Chernoff tail bound** (`Section 2.2`): under independent sampling
from any simple-path-supported $h$-hop oblivious routing `R`, the number of sampled paths crossing
edge `e ∈ G.edgeSet` exceeds `(1 + δ) * M` (for any `M ≥ α * C_star * c e` and `δ ≥ 0`) with
probability at most `exp (-M * bennettRate δ)`. -/
theorem integral_routing_chernoff_edge_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) {h k : ℕ} {β α : ℝ} {R : G.HopRoutingScheme}
    (hR : IsHopObliviousRouting G c h β α R)
    (hpath : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath)
    (req : Fin k → V × V) {C_star : ℝ} (hC_star : 0 ≤ C_star)
    (hopt : G.optHopCongestion c (h : ℕ∞) (requestDemand req) ≤ ENNReal.ofReal C_star)
    {e : Sym2 V} (he : e ∈ G.edgeSet) {M : ℝ} (hM : α * C_star * c e ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (walkPiMeasure req R).real {ω | (1 + δ) * M ≤ ∑ i : Fin k, ((ω i).edgeCount e : ℝ)} ≤
      Real.exp (-M * ProbabilityTheory.bennettRate δ) := by
  let P := walkPiMeasure req R
  let X : Fin k → (∀ j : Fin k, G.Walk (req j).1 (req j).2) → ℝ :=
    fun i ω ↦ ((ω i).edgeCount e : ℝ)
  have hind : ProbabilityTheory.iIndepFun X P := iIndepFun_edgeCount_walkPiMeasure req R e
  have hX : ∀ i ∈ (Finset.univ : Finset (Fin k)), AEMeasurable (X i) P :=
    fun i _ ↦ (measurable_from_top (f := fun p : G.Walk (req i).1 (req i).2 ↦
      ((p.edgeCount e : ℝ)))).comp (measurable_pi_apply i) |>.aemeasurable
  have h01 : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_mem_Icc_edgeCount_walkPiMeasure req hpath e i
  let m : ℝ := ∑ i : Fin k, P[X i]
  have hm_le : m ≤ M := (sum_integral_edgeCount_le hc hR hpath req hC_star hopt he).trans hM
  let t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have h1d : 0 < 1 + δ := by linarith
  have hmgf_le : ProbabilityTheory.mgf (fun ω ↦ ∑ i : Fin k, X i ω) P t ≤
      Real.exp (M * (Real.exp t - 1)) := by
    refine (hind.mgf_sum_le_exp_mul_exp_sub_one hX h01 t).trans ?_
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hm_le (sub_nonneg.mpr (Real.one_le_exp ht)))
  calc P.real {ω | (1 + δ) * M ≤ ∑ i : Fin k, X i ω}
      ≤ Real.exp (-t * ((1 + δ) * M)) *
          ProbabilityTheory.mgf (fun ω ↦ ∑ i : Fin k, X i ω) P t :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf ((1 + δ) * M) ht
          (hind.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 t)
    _ ≤ Real.exp (-t * ((1 + δ) * M)) * Real.exp (M * (Real.exp t - 1)) := by gcongr
    _ = Real.exp (-M * ProbabilityTheory.bennettRate δ) := by
        rw [← Real.exp_add]; congr 1
        dsimp only [t]; rw [Real.exp_log h1d, ProbabilityTheory.bennettRate_def]; ring

/-- **Union-bound Chernoff congestion tail** (`Section 2.2`): under independent sampling from a
simple-path-supported $h$-hop oblivious routing, if `M e ≥ α * C_star * c e` and `T ≤ M e` across
all edges `e ∈ G.edgeSet`, the probability that any edge exceeds `(1 + δ) * M e` is at most
`G.edgeSet.ncard * exp (-T * bennettRate δ)`. -/
theorem integral_routing_chernoff_union_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) {h k : ℕ} {β α : ℝ} {R : G.HopRoutingScheme}
    (hR : IsHopObliviousRouting G c h β α R)
    (hpath : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath)
    (req : Fin k → V × V) {C_star : ℝ} (hC_star : 0 ≤ C_star)
    (hopt : G.optHopCongestion c (h : ℕ∞) (requestDemand req) ≤ ENNReal.ofReal C_star)
    {T : ℝ} {M : Sym2 V → ℝ}
    (hM : ∀ e ∈ G.edgeSet, α * C_star * c e ≤ M e ∧ T ≤ M e)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (walkPiMeasure req R).real
        {ω | ∃ e ∈ G.edgeSet, (1 + δ) * M e ≤ ∑ i : Fin k, ((ω i).edgeCount e : ℝ)} ≤
      (G.edgeSet.ncard : ℝ) * Real.exp (-T * ProbabilityTheory.bennettRate δ) := by
  classical
  let S : Sym2 V → Set (∀ j : Fin k, G.Walk (req j).1 (req j).2) :=
    fun e ↦ {ω | (1 + δ) * M e ≤ ∑ i : Fin k, ((ω i).edgeCount e : ℝ)}
  have hset : {ω | ∃ e ∈ G.edgeSet, (1 + δ) * M e ≤ ∑ i : Fin k, ((ω i).edgeCount e : ℝ)} =
      ⋃ e ∈ G.edgeFinset, S e := by
    ext ω; simp [S]
  rw [hset]
  have hbr : 0 ≤ ProbabilityTheory.bennettRate δ := ProbabilityTheory.bennettRate_nonneg hδ
  have hunion_enn : (walkPiMeasure req R) (⋃ e ∈ G.edgeFinset, S e) ≤
      ∑ e ∈ G.edgeFinset, (walkPiMeasure req R) (S e) := measure_biUnion_finset_le _ _
  have hsum_ne : ∑ e ∈ G.edgeFinset, (walkPiMeasure req R) (S e) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
  have hunion_real : (walkPiMeasure req R).real (⋃ e ∈ G.edgeFinset, S e) ≤
      ∑ e ∈ G.edgeFinset, (walkPiMeasure req R).real (S e) := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono hsum_ne hunion_enn
  calc (walkPiMeasure req R).real (⋃ e ∈ G.edgeFinset, S e)
      ≤ ∑ e ∈ G.edgeFinset, (walkPiMeasure req R).real (S e) := hunion_real
    _ ≤ ∑ _e ∈ G.edgeFinset, Real.exp (-T * ProbabilityTheory.bennettRate δ) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have he' : e ∈ G.edgeSet := mem_edgeFinset.mp he
        refine (integral_routing_chernoff_edge_le hc hR hpath req hC_star hopt he'
          (hM e he').1 hδ).trans (Real.exp_le_exp.mpr ?_)
        nlinarith [(hM e he').2]
    _ = (G.edgeFinset.card : ℝ) * Real.exp (-T * ProbabilityTheory.bennettRate δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (G.edgeSet.ncard : ℝ) * Real.exp (-T * ProbabilityTheory.bennettRate δ) := by
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- **Exponential-moment expected maximum congestion bound**: for any simple-path-supported $h$-hop
oblivious routing `R` and any demand with `optHopCongestion ≤ C_star`, `maxWalkCongestion` is
integrable under `walkPiMeasure req R` and satisfies
`∫ ω, maxWalkCongestion G c ω ∂(walkPiMeasure req R) ≤ 2 * α * C_star + 2 * log |V| / c_min`. -/
theorem integral_routing_expected_max_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {c_min : ℝ} (hc_min_pos : 0 < c_min) (hc_min : ∀ e ∈ G.edgeSet, c_min ≤ c e)
    {h k : ℕ} {β α : ℝ} {R : G.HopRoutingScheme}
    (hR : IsHopObliviousRouting G c h β α R)
    (hpath : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath)
    (req : Fin k → V × V) {C_star : ℝ} (hC_star : 0 ≤ C_star)
    (hopt : G.optHopCongestion c (h : ℕ∞) (requestDemand req) ≤ ENNReal.ofReal C_star) :
    MeasureTheory.Integrable (fun ω ↦ maxWalkCongestion G c ω) (walkPiMeasure req R) ∧
      ∫ ω, maxWalkCongestion G c ω ∂(walkPiMeasure req R) ≤
        2 * α * C_star + 2 * Real.log (Fintype.card V : ℝ) / c_min := by
  classical
  let P := walkPiMeasure req R
  have hae_bd : ∀ᵐ ω ∂P, 0 ≤ maxWalkCongestion G c ω ∧
      maxWalkCongestion G c ω ≤ (k : ℝ) / c_min := by
    filter_upwards [ae_isPath_walkPiMeasure req hpath] with ω hω
    refine ⟨maxWalkCongestion_nonneg hc ω, ?_⟩
    rw [maxWalkCongestion_le_iff hc ω (by positivity)]
    intro e he
    have hsum_le : ∑ i : Fin k, ((ω i).edgeCount e : ℝ) ≤ (k : ℝ) := by
      calc ∑ i : Fin k, ((ω i).edgeCount e : ℝ) ≤ ∑ _i : Fin k, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by exact_mod_cast (hω i).edgeCount_le_one e
        _ = (k : ℝ) := by simp
    calc ∑ i : Fin k, ((ω i).edgeCount e : ℝ) ≤ (k : ℝ) := hsum_le
      _ = ((k : ℝ) / c_min) * c_min := by field_simp
      _ ≤ ((k : ℝ) / c_min) * c e := mul_le_mul_of_nonneg_left (hc_min e he) (by positivity)
  have hmeas_max : Measurable (fun ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2 ↦
      maxWalkCongestion G c ω) := measurable_maxWalkCongestion G c req
  have hint_max : Integrable (fun ω ↦ maxWalkCongestion G c ω) P :=
    Integrable.of_mem_Icc 0 ((k : ℝ) / c_min) hmeas_max.aemeasurable hae_bd
  refine ⟨hint_max, ?_⟩
  have hα : 0 ≤ α := by linarith [hR.2.1]
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases hE : G.edgeFinset.Nonempty
  · have hint_exp : Integrable (fun ω ↦ Real.exp (c_min * maxWalkCongestion G c ω)) P := by
      refine Integrable.of_mem_Icc 0 (Real.exp (c_min * ((k : ℝ) / c_min)))
        (Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_max)).aemeasurable ?_
      filter_upwards [hae_bd] with ω hω
      exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2
        hc_min_pos.le)⟩
    have hedge_mgf : ∀ e ∈ G.edgeFinset,
        ∫ ω, Real.exp (c_min * ((∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e)) ∂P ≤
          Real.exp (2 * α * C_star * c_min) := by
      intro e he
      have he' : e ∈ G.edgeSet := mem_edgeFinset.mp he
      have hce_pos : 0 < c e := hc e he'
      let u : ℝ := c_min / c e
      have hu0 : 0 ≤ u := div_nonneg hc_min_pos.le hce_pos.le
      have hu1 : u ≤ 1 := (div_le_one hce_pos).mpr (hc_min e he')
      have hexp_u : Real.exp u - 1 ≤ 2 * u := by
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 1)
          (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
        have h1e : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
        have hsub_u : Real.exp u - 1 ≤ (1 - u + u * Real.exp 1) - 1 := by linarith
        calc Real.exp u - 1 ≤ (1 - u + u * Real.exp 1) - 1 := hsub_u
          _ = (Real.exp 1 - 1) * u := by ring
          _ ≤ 2 * u := mul_le_mul_of_nonneg_right h1e hu0
      let X : Fin k → (∀ j : Fin k, G.Walk (req j).1 (req j).2) → ℝ :=
        fun i ω ↦ ((ω i).edgeCount e : ℝ)
      have hind : ProbabilityTheory.iIndepFun X P := iIndepFun_edgeCount_walkPiMeasure req R e
      have hX : ∀ i ∈ (Finset.univ : Finset (Fin k)), AEMeasurable (X i) P :=
        fun i _ ↦ (measurable_from_top (f := fun p : G.Walk (req i).1 (req i).2 ↦
          ((p.edgeCount e : ℝ)))).comp (measurable_pi_apply i) |>.aemeasurable
      have h01 : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
        fun i _ ↦ ae_mem_Icc_edgeCount_walkPiMeasure req hpath e i
      have hmgf := hind.mgf_sum_le_exp_mul_exp_sub_one hX h01 u
      have hm_le : ∑ i : Fin k, P[X i] ≤ α * C_star * c e :=
        sum_integral_edgeCount_le hc hR hpath req hC_star hopt he'
      have hfun_eq : (fun ω ↦ Real.exp (c_min * ((∑ i : Fin k, X i ω) / c e))) =
          fun ω ↦ Real.exp (u * ∑ i : Fin k, X i ω) := by
        ext ω; congr 1; dsimp only [u]; ring
      rw [hfun_eq]
      refine hmgf.trans (Real.exp_le_exp.mpr ?_)
      calc (∑ i : Fin k, P[X i]) * (Real.exp u - 1)
          ≤ (α * C_star * c e) * (2 * u) :=
            mul_le_mul hm_le hexp_u (sub_nonneg.mpr (Real.one_le_exp hu0)) (by positivity)
        _ = 2 * α * C_star * c_min := by dsimp only [u]; field_simp [hce_pos.ne']
    have hpt_sum : ∀ ω : ∀ j : Fin k, G.Walk (req j).1 (req j).2,
        Real.exp (c_min * maxWalkCongestion G c ω) ≤
          ∑ e ∈ G.edgeFinset, Real.exp (c_min * ((∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e)) :=
      fun ω ↦ by
        simp only [maxWalkCongestion_def, hE, ↓reduceDIte]
        obtain ⟨e₀, he₀, hsup⟩ := Finset.exists_mem_eq_sup' hE
          (fun e ↦ (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e)
        rw [hsup]
        exact Finset.single_le_sum (f := fun e ↦
          Real.exp (c_min * ((∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e)))
          (fun _ _ ↦ (Real.exp_pos _).le) he₀
    have hint_e : ∀ e ∈ G.edgeFinset,
        Integrable (fun ω ↦ Real.exp (c_min * ((∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e)))
          P := fun e he ↦ by
      have hce_pos : 0 < c e := hc e (mem_edgeFinset.mp he)
      refine Integrable.of_mem_Icc 0 (Real.exp (c_min * ((k : ℝ) / c e)))
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_edgeLoad_div c req e))).aemeasurable ?_
      filter_upwards [ae_isPath_walkPiMeasure req hpath] with ω hω
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
        hc_min_pos.le)⟩
      refine div_le_div_of_nonneg_right ?_ hce_pos.le
      calc ∑ i : Fin k, ((ω i).edgeCount e : ℝ) ≤ ∑ _i : Fin k, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by exact_mod_cast (hω i).edgeCount_le_one e
        _ = (k : ℝ) := by simp
    have hint_rhs : Integrable (fun ω ↦ ∑ e ∈ G.edgeFinset,
        Real.exp (c_min * ((∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e))) P :=
      integrable_finsetSum G.edgeFinset hint_e
    have hcard_le : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have hsurj : Function.Surjective (fun p : V × V ↦ s(p.1, p.2)) := by
        rintro ⟨a, b⟩; exact ⟨(a, b), rfl⟩
      have h1 : G.edgeFinset.card ≤ Fintype.card V ^ 2 :=
        (Finset.card_le_univ _).trans
          (by simpa [sq, Fintype.card_prod] using Fintype.card_le_of_surjective _ hsurj)
      exact_mod_cast h1
    have hjen : Real.exp (c_min * ∫ ω, maxWalkCongestion G c ω ∂P) ≤
        ∫ ω, Real.exp (c_min * maxWalkCongestion G c ω) ∂P := by
      have h1 := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all P fun _ ↦ Set.mem_univ _) (hint_max.const_mul c_min) hint_exp
      simpa only [integral_const_mul] using h1
    have hsum_int : ∫ ω, Real.exp (c_min * maxWalkCongestion G c ω) ∂P ≤
        (Fintype.card V : ℝ) ^ 2 * Real.exp (2 * α * C_star * c_min) := by
      calc ∫ ω, Real.exp (c_min * maxWalkCongestion G c ω) ∂P
          ≤ ∫ ω, ∑ e ∈ G.edgeFinset,
              Real.exp (c_min * ((∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e)) ∂P :=
            integral_mono hint_exp hint_rhs hpt_sum
        _ = ∑ e ∈ G.edgeFinset,
              ∫ ω, Real.exp (c_min * ((∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e)) ∂P :=
            integral_finsetSum G.edgeFinset hint_e
        _ ≤ ∑ _e ∈ G.edgeFinset, Real.exp (2 * α * C_star * c_min) :=
            Finset.sum_le_sum hedge_mgf
        _ = (G.edgeFinset.card : ℝ) * Real.exp (2 * α * C_star * c_min) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card V : ℝ) ^ 2 * Real.exp (2 * α * C_star * c_min) := by gcongr
    have hlog := Real.log_le_log (Real.exp_pos _) (hjen.trans hsum_int)
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Real.log_exp, Real.log_mul (pow_ne_zero 2 hn_pos.ne') (Real.exp_pos _).ne',
      Real.log_pow, Nat.cast_ofNat, Real.log_exp] at hlog
    rw [← le_div_iff₀' hc_min_pos] at hlog
    refine hlog.trans_eq ?_
    field_simp [hc_min_pos.ne']
    ring
  · have hzero : (fun ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2 ↦ maxWalkCongestion G c ω) =
        fun _ ↦ 0 := by
      ext ω; simp [maxWalkCongestion_def, hE]
    rw [hzero, integral_zero]
    have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg hn1
    positivity

end IntegralSampling

/-! ### 3. Informal Main Theorems (`\label{thm:main-informal}` and Section 2.2) -/

section InformalMainTheorems

private lemma edgeCount_eq_zero_of_isPath_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u = v) {p : G.Walk u v} (hp : p.IsPath) (e : Sym2 V) : p.edgeCount e = 0 := by
  subst huv
  rw [walk_eq_nil_of_isPath_self' hp, Walk.edgeCount_nil]

private lemma diag_requests_maxWalkCongestion_ae_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : Sym2 V → ℝ) {k : ℕ} (req : Fin k → V × V) {R : G.HopRoutingScheme}
    (hpath : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath)
    (hdiag : ∀ i : Fin k, (req i).1 = (req i).2) :
    (fun ω ↦ maxWalkCongestion G c ω) =ᵐ[walkPiMeasure req R] 0 := by
  classical
  filter_upwards [ae_isPath_walkPiMeasure req hpath] with ω hω
  have hnil : ∀ i : Fin k, ∀ e : Sym2 V, (ω i).edgeCount e = 0 := fun i e ↦
    edgeCount_eq_zero_of_isPath_eq (hdiag i) (hω i) e
  simp only [Pi.zero_apply, maxWalkCongestion_def]
  split_ifs with hE
  · have hall : ∀ e ∈ G.edgeFinset, (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e = 0 :=
      fun e _ ↦ by simp [hnil]
    refine le_antisymm (Finset.sup'_le hE _ fun e he ↦ (hall e he).le) ?_
    obtain ⟨e₀, he₀⟩ := hE
    exact (hall e₀ he₀).symm.le.trans (Finset.le_sup' (f := fun e ↦
      (∑ i : Fin k, ((ω i).edgeCount e : ℝ)) / c e) he₀)
  · rfl

private lemma log_log_three_pos : 0 < Real.log (Real.log 3) := by
  have hlog3 : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  exact Real.log_pos hlog3

private lemma exists_edge_one_le_edgeCount_of_ne {V : Type*} {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (p : G.Walk u v) :
    ∃ e ∈ G.edgeSet, 1 ≤ p.edgeCount e := by
  classical
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    exact ⟨s(u, w), hadj, by simp [Walk.edgeCount_cons]⟩

private lemma log_card_le_inv_L0_sq_mul {V : Type*} [Fintype V] [Nonempty V] {h : ℕ} (hh : 1 ≤ h)
    {c_cong0 : ℝ} (hc_cong0 : 1 ≤ c_cong0) :
    let L₀ := Real.log (Real.log 3)
    let logN := Real.log ((Fintype.card V : ℝ) + 2)
    Real.log (Fintype.card V : ℝ) ≤ logN ∧
      logN ≤ (1 / L₀ ^ 2) * (c_cong0 * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) := by
  intro L₀ logN
  have hL0_pos : 0 < L₀ := log_log_three_pos
  have hlog3 : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hlogN1 : 1 < logN := one_lt_log_card_add_two
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlog_hl_ge : L₀ ≤ Real.log ((h : ℝ) * logN) := by
    refine Real.log_le_log (zero_lt_one.trans hlog3) ?_
    have hl3 : Real.log 3 ≤ logN := Real.log_le_log (by norm_num) (by linarith)
    exact hl3.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hh))
  refine ⟨Real.log_le_log hn_pos (by linarith), ?_⟩
  have hL0_sq : L₀ ^ 2 ≤ (Real.log ((h : ℝ) * logN)) ^ 2 := by
    have hle := hL0_pos.le.trans hlog_hl_ge
    nlinarith
  have hlog_sq : logN ≤ c_cong0 * logN ^ 2 := by nlinarith [hlogN1.le]
  calc logN ≤ c_cong0 * logN ^ 2 := hlog_sq
    _ = (1 / L₀ ^ 2) * (c_cong0 * logN ^ 2 * L₀ ^ 2) := by field_simp
    _ ≤ (1 / L₀ ^ 2) * (c_cong0 * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) := by gcongr

/-- **Informal Main Theorem (Theorem 1.3 & `Section 2.2`, Capacitated Graphs)**:
on every connected nonempty finite graph `(G, c)` with polynomially bounded capacities
(`c_min ≤ c e`), under Section 2.2's standard condition `1 ≤ C_star * c_min` (for non-diagonal
demands), the sampled simple paths have hop length at most `c_hop * (log (|V| + 2))^7 * h` and
expected maximum congestion at most
`c_cong * (log (|V| + 2))^2 * (log (h * log (|V| + 2)))^2 * C_star`. -/
theorem thm_main_informal_capacitated (C : ℝ) :
    ∃ c_hop c_cong : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_cong ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}, G.Connected →
        ∀ {c : Sym2 V → ℝ}, G.HasPolyBoundedWeights C c →
        ∀ {c_min : ℝ}, 0 < c_min → (∀ e ∈ G.edgeSet, c_min ≤ c e) →
        ∀ {h : ℕ}, 1 ≤ h →
          ∃ R : G.HopRoutingScheme,
            (∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath ∧
              (G.edist s t ≤ h → (p.length : ℝ) ≤
                c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7 * (h : ℝ))) ∧
            ∀ {k : ℕ} (req : Fin k → V × V)
              (p_opt : ∀ i : Fin k, G.Walk (req i).1 (req i).2),
              (∀ i : Fin k, (p_opt i).length ≤ h) →
              ∀ {C_star : ℝ}, 0 ≤ C_star →
              ((∃ i : Fin k, (req i).1 ≠ (req i).2) → 1 ≤ C_star * c_min) →
              (∀ e ∈ G.edgeSet, ((∑ i : Fin k, (p_opt i).edgeCount e : ℕ) : ℝ) ≤ C_star * c e) →
              (∀ i : Fin k, ∀ p ∈ (R (req i).1 (req i).2).support,
                (p.length : ℝ) ≤
                  c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7 * (h : ℝ)) ∧
              MeasureTheory.Integrable (fun ω ↦ maxWalkCongestion G c ω) (walkPiMeasure req R) ∧
                ∫ ω, maxWalkCongestion G c ω ∂(walkPiMeasure req R) ≤
                  c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
                    (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2 * C_star := by
  obtain ⟨c_hop, c_cong0, hc_hop, hc_cong0, hMain⟩ := thmGeneralRouting C
  let L₀ := Real.log (Real.log 3)
  have hL0_pos : 0 < L₀ := log_log_three_pos
  let c_cong := (2 + 2 / L₀ ^ 2) * c_cong0
  have hc_cong : 1 ≤ c_cong := by
    have h2 : 2 ≤ 2 + 2 / L₀ ^ 2 := le_add_of_nonneg_right (by positivity)
    calc (1 : ℝ) ≤ 2 * 1 := by norm_num
      _ ≤ (2 + 2 / L₀ ^ 2) * c_cong0 := by gcongr
  refine ⟨c_hop, c_cong, hc_hop, hc_cong, ?_⟩
  intro V _ _ G hconn c hw c_min hc_min_pos hc_min h hh
  obtain ⟨R, hR, hR_path⟩ := hMain hconn hw hh
  refine ⟨R, fun s t p hp ↦ ⟨hR_path s t p hp, fun hst ↦ hR.2.2.1 s t hst p hp⟩, ?_⟩
  intro k req p_opt hp_len C_star hC_star hC_min hp_cong
  have hlen_i : ∀ i : Fin k, ∀ p ∈ (R (req i).1 (req i).2).support,
      (p.length : ℝ) ≤ c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7 * (h : ℝ) :=
    fun i p hp ↦ hR.2.2.1 _ _ ((p_opt i).edist_le.trans (Nat.cast_le.mpr (hp_len i))) p hp
  refine ⟨hlen_i, ?_⟩
  by_cases hdiag : ∀ i : Fin k, (req i).1 = (req i).2
  · have hae0 := diag_requests_maxWalkCongestion_ae_zero c req hR_path hdiag
    have hint : Integrable (fun ω ↦ maxWalkCongestion G c ω) (walkPiMeasure req R) :=
      (integrable_zero _ _ _).congr hae0.symm
    have hzero : ∫ ω, maxWalkCongestion G c ω ∂(walkPiMeasure req R) = 0 :=
      (integral_congr_ae hae0).trans (integral_zero _ _)
    refine ⟨hint, hzero.le.trans ?_⟩
    have hlogN_nn : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
      zero_le_one.trans one_lt_log_card_add_two.le
    positivity
  · push Not at hdiag
    have h1 : 1 ≤ C_star * c_min := hC_min hdiag
    have hinv_le : 1 / c_min ≤ C_star := (div_le_iff₀ hc_min_pos).mpr h1
    have hc : ∀ e ∈ G.edgeSet, 0 < c e := fun _ he ↦ hw.pos he
    have hopt := optHopCongestion_requestDemand_le_of_walks hc req p_opt hp_len hC_star hp_cong
    obtain ⟨hint, hexp⟩ :=
      integral_routing_expected_max_le hc hc_min_pos hc_min hR hR_path req hC_star hopt
    refine ⟨hint, hexp.trans ?_⟩
    let logN := Real.log ((Fintype.card V : ℝ) + 2)
    let α₀ := c_cong0 * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2
    obtain ⟨hlog_n, hlog_bd⟩ := log_card_le_inv_L0_sq_mul (V := V) hh hc_cong0
    have hlog_le_α : Real.log (Fintype.card V : ℝ) ≤ (1 / L₀ ^ 2) * α₀ := hlog_n.trans hlog_bd
    have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    calc 2 * α₀ * C_star + 2 * Real.log (Fintype.card V : ℝ) / c_min
        = 2 * α₀ * C_star + 2 * Real.log (Fintype.card V : ℝ) * (1 / c_min) := by ring
      _ ≤ 2 * α₀ * C_star + 2 * ((1 / L₀ ^ 2) * α₀) * C_star := by gcongr
      _ = c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 * C_star := by
          dsimp only [c_cong, α₀]; ring

/-- **Informal Main Theorem (Theorem 1.3, Unit-Capacity Graphs)**: for every
connected nonempty finite graph `G` with unit capacities and every dilation bound `h ≥ 1`, there
exists a simple-path-supported routing scheme `R = R(G, h)` such that for every integral demand
`req : Fin k → V × V` routable in `≤ h` hops with optimal congestion `C_star`, the independently
sampled paths have hop length at most `c_hop * (log (|V| + 2))^7 * h` and expected maximum
congestion at most `c_cong * (log (|V| + 2))^2 * (log (h * log (|V| + 2)))^2 * C_star`. -/
theorem thm_main_informal_unit :
    ∃ c_hop c_cong : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_cong ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}, G.Connected →
        ∀ {h : ℕ}, 1 ≤ h →
          ∃ R : G.HopRoutingScheme,
            (∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath ∧
              (G.edist s t ≤ h → (p.length : ℝ) ≤
                c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7 * (h : ℝ))) ∧
            ∀ {k : ℕ} (req : Fin k → V × V)
              (p_opt : ∀ i : Fin k, G.Walk (req i).1 (req i).2),
              (∀ i : Fin k, (p_opt i).length ≤ h) →
              ∀ {C_star : ℝ}, 0 ≤ C_star →
              (∀ e ∈ G.edgeSet, ((∑ i : Fin k, (p_opt i).edgeCount e : ℕ) : ℝ) ≤ C_star) →
              (∀ i : Fin k, ∀ p ∈ (R (req i).1 (req i).2).support,
                (p.length : ℝ) ≤
                  c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7 * (h : ℝ)) ∧
              MeasureTheory.Integrable (fun ω ↦ maxWalkCongestion G (fun _ ↦ 1) ω)
                  (walkPiMeasure req R) ∧
                ∫ ω, maxWalkCongestion G (fun _ ↦ 1) ω ∂(walkPiMeasure req R) ≤
                  c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
                    (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2 * C_star := by
  classical
  obtain ⟨c_hop, c_cong, hc_hop, hc_cong, hMain⟩ := thm_main_informal_capacitated 0
  refine ⟨c_hop, c_cong, hc_hop, hc_cong, ?_⟩
  intro V _ _ G hconn h hh
  have hw : G.HasPolyBoundedWeights 0 (fun _ ↦ 1) :=
    (hasPolyBoundedWeights_iff G 0 _).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩
  obtain ⟨R, hR_path_len, hR_int⟩ := hMain hconn hw zero_lt_one (fun _ _ ↦ le_rfl) hh
  refine ⟨R, hR_path_len, fun {k} req p_opt hp_len {C_star} hC_star hp_cong ↦ ?_⟩
  refine hR_int req p_opt hp_len hC_star (fun ⟨i₀, hi₀⟩ ↦ ?_)
    (fun e he ↦ by simpa using hp_cong e he)
  obtain ⟨e₀, he₀_mem, hcnt1⟩ := exists_edge_one_le_edgeCount_of_ne hi₀ (p_opt i₀)
  have hsum_ge : 1 ≤ ∑ i : Fin k, (p_opt i).edgeCount e₀ :=
    hcnt1.trans (Finset.single_le_sum (f := fun i ↦ (p_opt i).edgeCount e₀)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  calc (1 : ℝ) ≤ ((∑ i : Fin k, (p_opt i).edgeCount e₀ : ℕ) : ℝ) := by exact_mod_cast hsum_ge
    _ ≤ C_star := hp_cong e₀ he₀_mem
    _ = C_star * 1 := (mul_one C_star).symm

/-- **With-High-Probability Integral Congestion Bound (`Section 2.2`)**: for every capacity
exponent `C : ℝ` and failure exponent `r ≥ 0`, there exist constants `c_hop, c_cong ≥ 1` such that
on every connected nonempty finite graph `(G, c)` with `c_min ≤ c e` and non-diagonal optimal
congestion satisfying `1 ≤ C_star * c_min`, the independently sampled simple paths have congestion
exceeding `c_cong * (log (|V| + 2))^2 * (log (h * log (|V| + 2)))^2 * C_star` with probability at
most `(|V| + 2) ^ (-r)`. -/
theorem thm_main_whp_capacitated (C r : ℝ) (hr : 0 ≤ r) :
    ∃ c_hop c_cong : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_cong ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}, G.Connected →
        ∀ {c : Sym2 V → ℝ}, G.HasPolyBoundedWeights C c →
        ∀ {c_min : ℝ}, 0 < c_min → (∀ e ∈ G.edgeSet, c_min ≤ c e) →
        ∀ {h : ℕ}, 1 ≤ h →
          ∃ R : G.HopRoutingScheme,
            (∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath ∧
              (G.edist s t ≤ h → (p.length : ℝ) ≤
                c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7 * (h : ℝ))) ∧
            ∀ {k : ℕ} (req : Fin k → V × V)
              (p_opt : ∀ i : Fin k, G.Walk (req i).1 (req i).2),
              (∀ i : Fin k, (p_opt i).length ≤ h) →
              ∀ {C_star : ℝ}, 0 ≤ C_star →
              ((∃ i : Fin k, (req i).1 ≠ (req i).2) → 1 ≤ C_star * c_min) →
              (∀ e ∈ G.edgeSet, ((∑ i : Fin k, (p_opt i).edgeCount e : ℕ) : ℝ) ≤ C_star * c e) →
              (walkPiMeasure req R).real
                {ω | c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
                  (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2 * C_star <
                  maxWalkCongestion G c ω} ≤ ((Fintype.card V : ℝ) + 2) ^ (-r) := by
  classical
  obtain ⟨c_hop, c_cong0, hc_hop, hc_cong0, hMain⟩ := thmGeneralRouting C
  let L₀ := Real.log (Real.log 3)
  have hL0_pos : 0 < L₀ := log_log_three_pos
  have h2r_nn : 0 ≤ 2 + r := add_nonneg (by norm_num) hr
  let c_cong := 2 * (1 + 3 * (2 + r) / L₀ ^ 2) * c_cong0
  have hc_cong : 1 ≤ c_cong := by
    have hpos : 0 ≤ 3 * (2 + r) / L₀ ^ 2 := by positivity
    have hge1 : 1 ≤ 1 + 3 * (2 + r) / L₀ ^ 2 := le_add_of_nonneg_right hpos
    calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
      _ ≤ 2 * (1 + 3 * (2 + r) / L₀ ^ 2) * c_cong0 := by gcongr
  refine ⟨c_hop, c_cong, hc_hop, hc_cong, ?_⟩
  intro V _ _ G hconn c hw c_min hc_min_pos hc_min h hh
  obtain ⟨R, hR, hR_path⟩ := hMain hconn hw hh
  refine ⟨R, fun s t p hp ↦ ⟨hR_path s t p hp, fun hst ↦ hR.2.2.1 s t hst p hp⟩, ?_⟩
  intro k req p_opt hp_len C_star hC_star hC_min hp_cong
  have hnp2_pos : (0 : ℝ) < (Fintype.card V : ℝ) + 2 := by positivity
  by_cases hdiag : ∀ i : Fin k, (req i).1 = (req i).2
  · have hae0 := diag_requests_maxWalkCongestion_ae_zero c req hR_path hdiag
    have h0 : (walkPiMeasure req R)
        {ω | c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
          (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2 * C_star <
          maxWalkCongestion G c ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae0)
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω ⊢
      have hthr : 0 ≤ c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
          (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2 * C_star := by
        positivity
      linarith
    simp only [measureReal_def, h0, ENNReal.toReal_zero]
    exact (Real.rpow_pos_of_pos hnp2_pos _).le
  · push Not at hdiag
    have h1 : 1 ≤ C_star * c_min := hC_min hdiag
    have hc : ∀ e ∈ G.edgeSet, 0 < c e := fun _ he ↦ hw.pos he
    have hopt := optHopCongestion_requestDemand_le_of_walks hc req p_opt hp_len hC_star hp_cong
    let logN := Real.log ((Fintype.card V : ℝ) + 2)
    let α₀ := c_cong0 * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2
    have hlogN1 : 1 < logN := one_lt_log_card_add_two
    have hlog_le := (log_card_le_inv_L0_sq_mul (V := V) hh hc_cong0).2
    let M : Sym2 V → ℝ := fun e ↦ (α₀ + 3 * (2 + r) * logN) * C_star * c e
    let T : ℝ := 3 * (2 + r) * logN
    have hM : ∀ e ∈ G.edgeSet, α₀ * C_star * c e ≤ M e ∧ T ≤ M e := fun e he ↦ by
      have hce_nn : 0 ≤ c e := (hc e he).le
      have hα_nn : 0 ≤ α₀ := by dsimp only [α₀]; positivity
      have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
      have hmin_e : 1 ≤ C_star * c e := h1.trans (mul_le_mul_of_nonneg_left (hc_min e he) hC_star)
      refine ⟨by dsimp only [M]; nlinarith [mul_nonneg hC_star hce_nn], ?_⟩
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * (C_star * c e) := mul_le_mul_of_nonneg_left hmin_e hT_nn
        _ ≤ (α₀ + T) * (C_star * c e) := by nlinarith [mul_nonneg hC_star hce_nn]
        _ = M e := by dsimp only [M, T]; ring
    have hsub : {ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2 |
          c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 * C_star <
            maxWalkCongestion G c ω} ⊆
        {ω : ∀ i : Fin k, G.Walk (req i).1 (req i).2 |
          ∃ e ∈ G.edgeSet, (1 + 1) * M e ≤ ∑ i : Fin k, ((ω i).edgeCount e : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hthr_nn : 0 ≤ c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 * C_star := by
        positivity
      have hnot : ¬ (maxWalkCongestion G c ω ≤
          c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 * C_star) := not_le_of_gt hω
      rw [maxWalkCongestion_le_iff hc ω hthr_nn] at hnot
      push Not at hnot
      obtain ⟨e, he, hgt⟩ := hnot
      refine ⟨e, he, ?_⟩
      have hcoef : (1 + 1) * (α₀ + 3 * (2 + r) * logN) ≤
          c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
        calc (1 + 1) * (α₀ + 3 * (2 + r) * logN)
            ≤ 2 * (α₀ + 3 * (2 + r) * ((1 / L₀ ^ 2) * α₀)) := by gcongr; norm_num
          _ = c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
              dsimp only [c_cong, α₀]; ring
      have hle_m : (1 + 1) * M e ≤
          c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 * C_star * c e := by
        calc (1 + 1) * M e = ((1 + 1) * (α₀ + 3 * (2 + r) * logN)) * (C_star * c e) := by
              dsimp only [M]; ring
          _ ≤ (c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) * (C_star * c e) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg hC_star (hc e he).le)
          _ = c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 * C_star * c e := by ring
      exact hle_m.trans hgt.le
    have hunion := integral_routing_chernoff_union_le hc hR hR_path req hC_star hopt hM zero_le_one
    have hbr1 : (1 : ℝ) / 3 ≤ ProbabilityTheory.bennettRate 1 := by
      have h := ProbabilityTheory.bernstein_rate_le_bennettRate (zero_le_one : (0 : ℝ) ≤ 1)
      linarith [show (1 : ℝ) ^ 2 / (2 * (1 + 1 / 3)) = 3 / 8 by norm_num]
    have hcard_le : (G.edgeSet.ncard : ℝ) ≤ ((Fintype.card V : ℝ) + 2) ^ 2 := by
      have hsurj : Function.Surjective (fun p : V × V ↦ s(p.1, p.2)) := by
        rintro ⟨a, b⟩; exact ⟨(a, b), rfl⟩
      have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
      have h1 : (G.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        rw [hnc]
        exact_mod_cast (Finset.card_le_univ _).trans
          (by simpa [sq, Fintype.card_prod] using Fintype.card_le_of_surjective _ hsurj)
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2)
    have hexp_le : Real.exp (-T * ProbabilityTheory.bennettRate 1) ≤
        ((Fintype.card V : ℝ) + 2) ^ (-(2 + r)) := by
      have hrate : (2 + r) * logN ≤ T * ProbabilityTheory.bennettRate 1 := by
        dsimp only [T]
        calc (2 + r) * logN = 3 * (2 + r) * logN * (1 / 3) := by ring
          _ ≤ 3 * (2 + r) * logN * ProbabilityTheory.bennettRate 1 :=
              mul_le_mul_of_nonneg_left hbr1 (by positivity)
      calc Real.exp (-T * ProbabilityTheory.bennettRate 1)
          ≤ Real.exp (-((2 + r) * logN)) := Real.exp_le_exp.mpr (by linarith)
        _ = ((Fintype.card V : ℝ) + 2) ^ (-(2 + r)) := by
            rw [Real.rpow_def_of_pos hnp2_pos]; congr 1; dsimp only [logN]; ring
    calc (walkPiMeasure req R).real
          {ω | c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
            (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2 * C_star <
            maxWalkCongestion G c ω}
        ≤ (walkPiMeasure req R).real
            {ω | ∃ e ∈ G.edgeSet, (1 + 1) * M e ≤ ∑ i : Fin k, ((ω i).edgeCount e : ℝ)} :=
          measureReal_mono hsub
      _ ≤ (G.edgeSet.ncard : ℝ) * Real.exp (-T * ProbabilityTheory.bennettRate 1) := hunion
      _ ≤ ((Fintype.card V : ℝ) + 2) ^ 2 * ((Fintype.card V : ℝ) + 2) ^ (-(2 + r)) := by gcongr
      _ = ((Fintype.card V : ℝ) + 2) ^ (-r) := by
          rw [← Real.rpow_natCast ((Fintype.card V : ℝ) + 2) 2, ← Real.rpow_add hnp2_pos]
          congr 1; push_cast; ring

end InformalMainTheorems

/-! ### 4. Concrete `[Nontrivial]` Joint & Errata Witnesses -/

section ConcreteWitnesses

/-- **Concrete `[Nontrivial]` Joint Witness on `C_4`**: on `cycleGraph 4` (`h = 2`, unit
capacities, and the `2`-packet demand `req : Fin 2 → Fin 4 × Fin 4 := fun _ ↦ (0, 2)` routed by
the two edge-disjoint `2`-hop paths `0 → 1 → 2` and `0 → 3 → 2` with `C_star = 1`), both
`SimpleGraph.thmGeneralRouting` and `SimpleGraph.thm_main_informal_unit` produce valid oblivious
and integral schemes, and the sampled integral routing realizes strictly positive expected maximum
congestion. -/
theorem exists_cycleGraph_four_joint_routing_witness :
    let req : Fin 2 → Fin 4 × Fin 4 := fun _ ↦ (0, 2)
    Nontrivial (Fin 4) ∧
      (cycleGraph 4).Connected ∧
      (cycleGraph 4).HasPolyBoundedWeights 0 (fun _ ↦ 1) ∧
      (∃ (p_opt : ∀ i : Fin 2, (cycleGraph 4).Walk (req i).1 (req i).2),
        (∀ i, (p_opt i).length ≤ 2) ∧
        (∀ e ∈ (cycleGraph 4).edgeSet, ((∑ i : Fin 2, (p_opt i).edgeCount e : ℕ) : ℝ) ≤ 1) ∧
        (cycleGraph 4).optHopCongestion (fun _ ↦ 1) (2 : ℕ∞) (requestDemand req) ≤ 1) ∧
      (∃ R_gen : (cycleGraph 4).HopRoutingScheme, ∃ β α : ℝ,
        IsHopObliviousRouting (cycleGraph 4) (fun _ ↦ 1) 2 β α R_gen ∧
        ∀ s t : Fin 4, ∀ p ∈ (R_gen s t).support, p.IsPath) ∧
      (∃ R_int : (cycleGraph 4).HopRoutingScheme, ∃ M_int : ℝ,
        0 < ∫ ω, maxWalkCongestion (cycleGraph 4) (fun _ ↦ 1) ω ∂(walkPiMeasure req R_int) ∧
        ∫ ω, maxWalkCongestion (cycleGraph 4) (fun _ ↦ 1) ω ∂(walkPiMeasure req R_int) ≤
          M_int) := by
  intro req
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hw : (cycleGraph 4).HasPolyBoundedWeights 0 (fun _ ↦ 1) :=
    (hasPolyBoundedWeights_iff _ 0 _).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩
  have hadj01 : (cycleGraph 4).Adj 0 1 := by rw [cycleGraph_adj]; decide
  have hadj12 : (cycleGraph 4).Adj 1 2 := by rw [cycleGraph_adj]; decide
  have hadj03 : (cycleGraph 4).Adj 0 3 := by rw [cycleGraph_adj]; decide
  have hadj32 : (cycleGraph 4).Adj 3 2 := by rw [cycleGraph_adj]; decide
  let w012 : (cycleGraph 4).Walk 0 2 := Walk.cons hadj01 (Walk.cons hadj12 Walk.nil)
  let w032 : (cycleGraph 4).Walk 0 2 := Walk.cons hadj03 (Walk.cons hadj32 Walk.nil)
  have hdisj : ∀ e : Sym2 (Fin 4), w012.edgeCount e + w032.edgeCount e ≤ 1 := fun e ↦ by
    dsimp only [w012, w032]
    rw [Walk.edgeCount_cons, Walk.edgeCount_cons, Walk.edgeCount_nil,
      Walk.edgeCount_cons, Walk.edgeCount_cons, Walk.edgeCount_nil]
    by_cases h1 : s((0 : Fin 4), 1) = e
    · subst h1
      simp [show s((1 : Fin 4), 2) ≠ s(0, 1) by decide,
        show s((0 : Fin 4), 3) ≠ s(0, 1) by decide,
        show s((3 : Fin 4), 2) ≠ s(0, 1) by decide]
    · by_cases h2 : s((1 : Fin 4), 2) = e
      · subst h2
        simp [show s((0 : Fin 4), 1) ≠ s(1, 2) by decide,
          show s((0 : Fin 4), 3) ≠ s(1, 2) by decide,
          show s((3 : Fin 4), 2) ≠ s(1, 2) by decide]
      · by_cases h3 : s((0 : Fin 4), 3) = e
        · subst h3
          simp [show s((0 : Fin 4), 1) ≠ s(0, 3) by decide,
            show s((1 : Fin 4), 2) ≠ s(0, 3) by decide,
            show s((3 : Fin 4), 2) ≠ s(0, 3) by decide]
        · simp [h1, h2, h3]
          split_ifs <;> norm_num
  let p_opt : ∀ i : Fin 2, (cycleGraph 4).Walk (req i).1 (req i).2
    | 0 => w012
    | 1 => w032
  have hp_len : ∀ i, (p_opt i).length ≤ 2 := fun i ↦ by fin_cases i <;> simp [p_opt, w012, w032]
  have hp_cong : ∀ e ∈ (cycleGraph 4).edgeSet,
      ((∑ i : Fin 2, (p_opt i).edgeCount e : ℕ) : ℝ) ≤ 1 := fun e _ ↦ by
    have hnat : ∑ i : Fin 2, (p_opt i).edgeCount e ≤ 1 := by
      rw [Fin.sum_univ_two]; exact hdisj e
    exact_mod_cast hnat
  have hopt_le : (cycleGraph 4).optHopCongestion (fun _ ↦ 1) (2 : ℕ∞) (requestDemand req) ≤ 1 := by
    simpa [ENNReal.ofReal_one] using optHopCongestion_requestDemand_le_of_walks
      (fun _ _ ↦ zero_lt_one) req p_opt hp_len zero_le_one (fun e he ↦ by simpa using hp_cong e he)
  obtain ⟨c_hop, c_cong, _, _, hGen⟩ := thmGeneralRouting 0
  obtain ⟨R_gen, hR_gen, hR_gen_path⟩ := hGen hconn hw (by norm_num : 1 ≤ 2)
  obtain ⟨c_hop', c_cong', _, _, hInf⟩ := thm_main_informal_unit
  obtain ⟨R_int, _, hInt⟩ := hInf hconn (by norm_num : 1 ≤ 2)
  obtain ⟨_, hint, hexp⟩ := hInt req p_opt hp_len zero_le_one hp_cong
  have hpos_int : 0 < ∫ ω, maxWalkCongestion (cycleGraph 4) (fun _ ↦ 1) ω
      ∂(walkPiMeasure req R_int) := by
    have hae_ge1 : ∀ᵐ ω ∂(walkPiMeasure req R_int),
        (1 : ℝ) ≤ maxWalkCongestion (cycleGraph 4) (fun _ ↦ 1) ω := by
      refine ae_iff.mpr ?_
      have hemp : {ω : ∀ i : Fin 2, (cycleGraph 4).Walk (req i).1 (req i).2 |
          ¬ (1 : ℝ) ≤ maxWalkCongestion (cycleGraph 4) (fun _ ↦ 1) ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        obtain ⟨e₀, he₀_edge, hcnt⟩ :=
          exists_edge_one_le_edgeCount_of_ne (by decide : (0 : Fin 4) ≠ 2) (ω 0)
        have h0le : (ω 0).edgeCount e₀ ≤ ∑ i : Fin 2, (ω i).edgeCount e₀ :=
          Finset.single_le_sum (f := fun i ↦ (ω i).edgeCount e₀)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        have h1 : (1 : ℝ) ≤ (∑ i : Fin 2, ((ω i).edgeCount e₀ : ℝ)) / 1 := by
          rw [div_one]
          exact_mod_cast (hcnt.trans h0le)
        exact h1.trans (div_edgeCount_le_maxWalkCongestion (fun _ ↦ 1) ω he₀_edge)
      rw [hemp, measure_empty]
    have hconst : ∫ _ω : ∀ i : Fin 2, (cycleGraph 4).Walk (req i).1 (req i).2, (1 : ℝ)
        ∂(walkPiMeasure req R_int) = 1 := by simp
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ∫ _ω, (1 : ℝ) ∂(walkPiMeasure req R_int) := hconst.symm
      _ ≤ ∫ ω, maxWalkCongestion (cycleGraph 4) (fun _ ↦ 1) ω
          ∂(walkPiMeasure req R_int) := integral_mono_ae (integrable_const 1) hint hae_ge1
  refine ⟨inferInstance, hconn, hw, ⟨p_opt, hp_len, hp_cong, hopt_le⟩,
    ⟨R_gen, _, _, hR_gen, hR_gen_path⟩, ⟨R_int, _, hpos_int, hexp⟩⟩

/-- **Concrete `[Nontrivial]` Partial-vs-Total Errata Witness on `⊥ : SimpleGraph (Fin 2)`**:
although no total `HopRoutingScheme` exists on the disconnected graph `⊥ : SimpleGraph (Fin 2)`,
unit capacities trivially satisfy `HasPolyBoundedWeights 0` and
`SimpleGraph.thmGeneralRouting_partial` yields a valid simple-path-supported partial $h$-hop
oblivious routing scheme. -/
theorem exists_bot_fin_two_partial_vs_total_routing :
    Nontrivial (Fin 2) ∧
      IsEmpty (⊥ : SimpleGraph (Fin 2)).HopRoutingScheme ∧
      (⊥ : SimpleGraph (Fin 2)).HasPolyBoundedWeights 0 (fun _ ↦ 1) ∧
      ∃ (R : (⊥ : SimpleGraph (Fin 2)).PartialHopRoutingScheme 1) (β α : ℝ),
        IsPartialHopObliviousRouting (⊥ : SimpleGraph (Fin 2)) (fun _ ↦ 1) 1 β α R ∧
        ∀ s t hst, ∀ p ∈ (R s t hst).support, p.IsPath := by
  have hw : (⊥ : SimpleGraph (Fin 2)).HasPolyBoundedWeights 0 (fun _ ↦ 1) :=
    (hasPolyBoundedWeights_iff _ 0 _).mpr ⟨le_rfl, fun _ he ↦ by simp at he⟩
  obtain ⟨c_hop, c_cong, _, _, hPart⟩ := thmGeneralRouting_partial 0
  obtain ⟨R, hR, hR_path⟩ := hPart hw le_rfl
  exact ⟨inferInstance, not_exists_hopRoutingScheme_bot_fin_two.1, hw, R, _, _, hR, hR_path⟩

end ConcreteWitnesses

end Papers.«arxiv_2011_10446»
