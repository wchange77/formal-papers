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

public import Papers.arxiv_2011_10446.SubflowCorrection

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hop-Constrained Oblivious Routing on General Graphs (Theorem 3.1)

This module formalizes Section 4.3 of Ghaffari, Haeupler, and Zuzic (*Hop-Constrained Oblivious
Routing*, `arXiv:2011.10446v2`), lifting inverse-polynomial subflow routings on complete completions
to general capacitated graphs:

1. **Complete-graph completion (`thmGeneralRouting_partial`,
   `thmGeneralRouting`)**:
   completes any polynomially capacitated graph `(G, c)` to `completeGraph V` with virtual
   non-edge capacities `c_min * n ^ (-7)`, converts `(n ^ (-(2 * C₀ + 9)))`-subflow routings into
   complete-graph oblivious routings, conditions out virtual edges on reachable pairs via
   `Walk.transfer`, and handles small vertex sets `|V| < N₀` via shortest simple paths. Both the
   connectivity-free partial-scheme theorem (`thmGeneralRouting_partial`) and the
   connected total-scheme theorem (`thmGeneralRouting`) achieve hop stretch
   `O((log n)^7)` and congestion approximation `O((log n)^2 * (log (h * log n))^2)` with
   simple-path supports.
2. **Connected-graph hop-stretch formalization notes and counterexamples
   (`pathGraph_unrestricted_hop_stretch_ge`,
   `not_exists_unrestricted_hop_stretch_thmGeneralRouting`)**:
   shows on `SimpleGraph.pathGraph n` (`h = 1`, unit capacities, `G.Connected`) that without the
   `G.edist s t ≤ h` guard, even connected graphs cannot admit polylogarithmic all-pairs hop
   stretch.

## Main declarations

- `thmGeneralRouting_partial`
- `thmGeneralRouting`
- `pathGraph_unrestricted_hop_stretch_ge`
- `not_exists_unrestricted_hop_stretch_thmGeneralRouting`

## Source correspondence

Corresponds to `main2.tex` Section 4.3 (Theorem 3.1).

## Formalization notes

See `README.md ## Formalization Notes`:
1. Theorem 3.1 (`main2.tex:390-392`) omits `G.Connected` for total
   `HopRoutingScheme`s (refuted on `⊥ : SimpleGraph (Fin 2)` by
   `SimpleGraph.not_exists_hopRoutingScheme_bot_fin_two` and repaired cleanly by both
   `thmGeneralRouting_partial` without `G.Connected` and `thmGeneralRouting`
   with `G.Connected`).
2. `main2.tex:345,390-392,568` state the hop-stretch bound for all `s, t ∈ V` without the
   `G.edist s t ≤ h` guard (refuted even on connected `pathGraph n` by
   `not_exists_unrestricted_hop_stretch_thmGeneralRouting`).
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.«arxiv_2011_10446»

section GeneralGraphCompletion

private lemma exists_isPath_length_le_of_edist_le {V : Type*} {G : SimpleGraph V}
    {s t : V} {h : ℕ} (hed : G.edist s t ≤ h) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.length ≤ h := by
  classical
  have hne : G.edist s t ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top h) hed
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
  have hqlen : q.length ≤ h := Nat.cast_le.mp (hq.symm ▸ hed)
  exact ⟨q.bypass, q.bypass_isPath, (Walk.length_bypass_le_length q).trans hqlen⟩

private lemma edist_le_min_card_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : V} {h : ℕ} :
    G.edist s t ≤ (min h (Fintype.card V) : ℕ) ↔ G.edist s t ≤ h := by
  constructor
  · exact fun hed ↦ hed.trans (by exact_mod_cast min_le_left h (Fintype.card V))
  · intro hed
    obtain ⟨p, hp, hplen⟩ := exists_isPath_length_le_of_edist_le hed
    have hp_lt : p.length < Fintype.card V := hp.length_lt
    exact p.edist_le.trans (by exact_mod_cast le_min hplen hp_lt.le)

private lemma walk_eq_nil_of_isPath_self {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsPath) : p = Walk.nil := by
  cases p with
  | nil => rfl
  | @cons _ v _ hadj q =>
    exfalso
    have hnodup : (Walk.cons hadj q).support.Nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1 q.end_mem_support

private lemma walkExpectedEdgeCount_self_eq_zero_of_isPath {V : Type*} {G : SimpleGraph V}
    {u : V} {μ : PMF (G.Walk u u)} (hpath : ∀ p ∈ μ.support, p.IsPath) (e : Sym2 V) :
    walkExpectedEdgeCount μ e = 0 := by
  rw [walkExpectedEdgeCount_def, tsum_eq_zero_iff]
  intro p
  by_cases hp : p ∈ μ.support
  · rw [walk_eq_nil_of_isPath_self (hpath p hp), Walk.edgeCount_nil, Nat.cast_zero, mul_zero]
  · simp [(μ.apply_eq_zero_iff p).2 hp]

private lemma completedWeights_hasPolyBoundedWeights {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : ℝ} {c : Sym2 V → ℝ} (hw : G.HasPolyBoundedWeights C c)
    {K : ℝ} (hK : 0 ≤ K) :
    let C₀ := max C 0
    let c_H : Sym2 V → ℝ := fun e ↦ by
      classical exact if e ∈ G.edgeSet then c e else (Fintype.card V : ℝ) ^ (-(C₀ + K))
    (completeGraph V).HasPolyBoundedWeights (C₀ + K) c_H := by
  classical
  intro C₀ c_H
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨add_nonneg hC₀ hK, fun e _ ↦ ?_⟩
  dsimp only [c_H]
  split_ifs with he
  · have hC_le : C ≤ C₀ := le_max_left C 0
    have hlow : (Fintype.card V : ℝ) ^ (-(C₀ + K)) ≤ (Fintype.card V : ℝ) ^ (-C) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hhigh : (Fintype.card V : ℝ) ^ C ≤ (Fintype.card V : ℝ) ^ (C₀ + K) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact ⟨hlow.trans (hw.2 e he).1, (hw.2 e he).2.trans hhigh⟩
  · exact ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)⟩

private lemma subflow_to_complete_oblivious {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : ℝ} {c : Sym2 V → ℝ} (hw : G.HasPolyBoundedWeights C c)
    {h' : ℕ} {β₀ α₀ : ℝ} {R : (completeGraph V).HopRoutingScheme}
    (hpath : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath)
    (hR : let C₀ := max C 0
      let c_H : Sym2 V → ℝ := fun e ↦ by
        classical exact if e ∈ G.edgeSet then c e else (Fintype.card V : ℝ) ^ (-(C₀ + 7))
      IsHopSubflowRouting (completeGraph V) c_H h'
        ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) β₀ α₀ R) :
    let C₀ := max C 0
    let c_H : Sym2 V → ℝ := fun e ↦ by
      classical exact if e ∈ G.edgeSet then c e else (Fintype.card V : ℝ) ^ (-(C₀ + 7))
    IsHopObliviousRouting (completeGraph V) c_H h' β₀ (α₀ + 1) R := by
  classical
  intro C₀ c_H
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hwH := completedWeights_hasPolyBoundedWeights hw (K := 7) (by norm_num)
  have hcH_pos : ∀ e ∈ (completeGraph V).edgeSet, 0 < c_H e := fun _ he ↦ hwH.pos he
  have hcH_le : ∀ e ∈ (completeGraph V).edgeSet, c_H e ≤ (Fintype.card V : ℝ) ^ C₀ := by
    intro e _
    dsimp only [c_H]
    split_ifs with heG
    · exact (hw.2 e heG).2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left C 0))
    · exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [le_max_right C 0])
  have hcH_ge : ∀ e ∈ (completeGraph V).edgeSet, (Fintype.card V : ℝ) ^ (-(C₀ + 7)) ≤ c_H e :=
    fun e he ↦ by simpa [c_H] using (hwH.2 e he).1
  refine ⟨hR.2.1, by linarith [hR.2.2.1], hR.2.2.2.1, fun D hD ↦ ?_⟩
  let D_off : V → V → ℝ := fun s t ↦ if s = t then 0 else D s t
  have hD_off : ∀ s t, 0 ≤ D_off s t := fun s t ↦ by
    dsimp only [D_off]; split_ifs <;> [exact le_rfl; exact hD s t]
  have hD_off_le : ∀ s t, D_off s t ≤ D s t := fun s t ↦ by
    dsimp only [D_off]; split_ifs <;> [exact hD s t; exact le_rfl]
  have hflow_eq : hopFlowENN (completeGraph V) D R = hopFlowENN (completeGraph V) D_off R := by
    ext e
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hst : s = t
    · subst hst
      simp [D_off, walkExpectedEdgeCount_self_eq_zero_of_isPath (hpath s s) e]
    · simp [D_off, hst]
  have hopt_le : optHopCongestion (completeGraph V) c_H h' D_off ≤
      optHopCongestion (completeGraph V) c_H h' D :=
    optHopCongestion_mono_demand (completeGraph V) c_H h' hD_off_le
  obtain ⟨R', hR'_sub, hR'_cong⟩ := hR.2.2.2.2 D_off hD_off
  rw [hflow_eq, hopCongestionENN_le_iff hcH_pos]
  intro e he
  have hR'_e : subflowFlowENN (completeGraph V) D_off R' e ≤
      ENNReal.ofReal α₀ * optHopCongestion (completeGraph V) c_H h' D * ENNReal.ofReal (c_H e) := by
    calc subflowFlowENN (completeGraph V) D_off R' e
        ≤ (ENNReal.ofReal α₀ * optHopCongestion (completeGraph V) c_H h' D_off) *
            ENNReal.ofReal (c_H e) := by
          exact (hopCongestionENN_le_iff hcH_pos).mp hR'_cong e he
      _ ≤ ENNReal.ofReal α₀ * optHopCongestion (completeGraph V) c_H h' D *
            ENNReal.ofReal (c_H e) := by gcongr
  have hwalk_split : ∀ s t : V,
      walkExpectedEdgeCount (R s t) e ≤
        (∑' p : (completeGraph V).Walk s t, R' s t (some p) * (p.edgeCount e : ℝ≥0∞)) +
          ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) := fun s t ↦ by
    have hpt_eq : ∀ p : (completeGraph V).Walk s t,
        R s t p * (p.edgeCount e : ℝ≥0∞) =
          R' s t (some p) * (p.edgeCount e : ℝ≥0∞) +
            (R s t p - R' s t (some p)) * (p.edgeCount e : ℝ≥0∞) := fun p ↦ by
      rw [← add_mul, add_comm, tsub_add_cancel_of_le ((hR'_sub s t).apply_some_le_ennreal p)]
    have hrem_le : ∑' p : (completeGraph V).Walk s t,
          (R s t p - R' s t (some p)) * (p.edgeCount e : ℝ≥0∞) ≤
        ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) := by
      have h1 : ∀ p : (completeGraph V).Walk s t,
          (R s t p - R' s t (some p)) * (p.edgeCount e : ℝ≥0∞) ≤ R s t p - R' s t (some p) :=
        fun p ↦ by
          by_cases hp : p ∈ (R s t).support
          · exact mul_le_of_le_one_right' (by exact_mod_cast (hpath s t p hp).edgeCount_le_one e)
          · simp [((R s t).apply_eq_zero_iff p).2 hp]
      calc ∑' p : (completeGraph V).Walk s t,
            (R s t p - R' s t (some p)) * (p.edgeCount e : ℝ≥0∞)
          ≤ ∑' p : (completeGraph V).Walk s t, (R s t p - R' s t (some p)) := tsum_le_tsum h1
        _ = R' s t none := PMF.tsum_sub_some_eq_none (hR'_sub s t)
        _ ≤ ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) := by
            rw [← ENNReal.ofReal_toReal ((R' s t).apply_ne_top none)]
            exact ENNReal.ofReal_le_ofReal (hR'_sub s t).apply_none_le
    rw [walkExpectedEdgeCount_def, tsum_congr hpt_eq, tsum_add]
    exact add_le_add_right hrem_le _
  have hsum_off : ENNReal.ofReal (∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s,
        max 0 (D s t)) ≤
      ((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((Fintype.card V : ℝ) ^ C₀)) *
        optHopCongestion (completeGraph V) c_H h' D :=
    sum_offDiag_le_optHopCongestion hcH_pos (Real.rpow_pos_of_pos hn_pos C₀) hcH_le h' D
  have hsum_Doff : ∑ s : V, ∑ t : V, ENNReal.ofReal (D_off s t) =
      ENNReal.ofReal (∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s, max 0 (D s t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_left _ _),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    simp only [D_off, ↓reduceIte, ENNReal.ofReal_zero, add_zero]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp [(Finset.ne_of_mem_erase ht).symm, max_eq_right (hD s t)]
  have hfactor : ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) *
      ((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((Fintype.card V : ℝ) ^ C₀)) ≤
      ENNReal.ofReal (c_H e) := by
    have hpow2 : ((Fintype.card V : ℝ≥0∞) ^ 2) =
        ENNReal.ofReal ((Fintype.card V : ℝ) ^ (2 : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), Real.rpow_two]
    rw [hpow2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (Fintype.card V : ℝ) ^ (-(2 * C₀ + 9)) *
          ((Fintype.card V : ℝ) ^ (2 : ℝ) * (Fintype.card V : ℝ) ^ C₀)
        = (Fintype.card V : ℝ) ^ (-(C₀ + 7)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ c_H e := hcH_ge e he
  calc hopFlowENN (completeGraph V) D_off R e
      ≤ ∑ s : V, ∑ t : V, ENNReal.ofReal (D_off s t) *
          ((∑' p : (completeGraph V).Walk s t, R' s t (some p) * (p.edgeCount e : ℝ≥0∞)) +
            ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9)))) :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (hwalk_split s t) bot_le
    _ = subflowFlowENN (completeGraph V) D_off R' e +
          ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) *
            ∑ s : V, ∑ t : V, ENNReal.ofReal (D_off s t) := by
        simp_rw [mul_add, Finset.sum_add_distrib, subflowFlowENN_def, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ENNReal.ofReal α₀ * optHopCongestion (completeGraph V) c_H h' D * ENNReal.ofReal (c_H e) +
          ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) *
            (((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((Fintype.card V : ℝ) ^ C₀)) *
              optHopCongestion (completeGraph V) c_H h' D) := by
        gcongr
        rw [hsum_Doff]
        exact hsum_off
    _ ≤ ENNReal.ofReal α₀ * optHopCongestion (completeGraph V) c_H h' D * ENNReal.ofReal (c_H e) +
          1 * optHopCongestion (completeGraph V) c_H h' D * ENNReal.ofReal (c_H e) := by
        refine add_le_add le_rfl ?_
        calc ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) *
              (((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((Fintype.card V : ℝ) ^ C₀)) *
                optHopCongestion (completeGraph V) c_H h' D)
            = (ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9))) *
                ((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((Fintype.card V : ℝ) ^ C₀))) *
                optHopCongestion (completeGraph V) c_H h' D := by ring
          _ ≤ ENNReal.ofReal (c_H e) * optHopCongestion (completeGraph V) c_H h' D := by gcongr
          _ = 1 * optHopCongestion (completeGraph V) c_H h' D * ENNReal.ofReal (c_H e) := by ring
    _ = ENNReal.ofReal (α₀ + 1) * optHopCongestion (completeGraph V) c_H h' D *
          ENNReal.ofReal (c_H e) := by
        rw [← add_mul, ← add_mul, ENNReal.ofReal_add (by linarith [hR.2.2.1]) zero_le_one,
          ENNReal.ofReal_one]

private lemma single_pair_optHopCongestion_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : ℝ} {c : Sym2 V → ℝ} (hw : G.HasPolyBoundedWeights C c)
    {h' : ℕ} {s t : V} (hst : G.edist s t ≤ h') :
    let C₀ := max C 0
    optHopCongestion G c h' (fun u v ↦ by classical exact if u = s ∧ v = t then 1 else 0) ≤
      ENNReal.ofReal ((Fintype.card V : ℝ) ^ C₀) := by
  classical
  intro C₀
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Fintype.card_pos
  have hcG_pos : ∀ e ∈ G.edgeSet, 0 < c e := fun _ he ↦ hw.pos he
  let Dst : V → V → ℝ := fun u v ↦ by classical exact if u = s ∧ v = t then 1 else 0
  obtain ⟨p₀, hp₀_path, hp₀_len⟩ := exists_isPath_length_le_of_edist_le hst
  let w : ∀ u v, 0 < Dst u v → G.Walk u v := fun u v huv ↦ by
    have hst_uv : u = s ∧ v = t := by
      dsimp only [Dst] at huv; split_ifs at huv with h <;> [exact h; linarith]
    exact hst_uv.1.symm ▸ hst_uv.2.symm ▸ p₀
  refine (optHopCongestion_le_of_walks c w fun u v huv ↦ by
    dsimp only [w]
    have hst_uv : u = s ∧ v = t := by
      dsimp only [Dst] at huv; split_ifs at huv with h <;> [exact h; linarith]
    rcases hst_uv with ⟨rfl, rfl⟩
    exact Nat.cast_le.mpr hp₀_len).trans ?_
  rw [hopCongestionENN_le_iff hcG_pos]
  intro f hf
  have hc_f : n ^ (-C₀) ≤ c f :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_left C 0))).trans (hw.2 f hf).1
  have hsum_f : (∑ u : V, ∑ v : V, if huv : 0 < Dst u v then ENNReal.ofReal (Dst u v) *
        ((w u v huv).edgeCount f : ℝ≥0∞) else 0) = (p₀.edgeCount f : ℝ≥0∞) := by
    rw [Finset.sum_eq_single s _ (fun hs ↦ absurd (Finset.mem_univ s) hs),
      Finset.sum_eq_single t _ (fun ht ↦ absurd (Finset.mem_univ t) ht)]
    · simp [Dst, w]
    · intro v _ hvt; simp [Dst, hvt]
    · intro u _ hus; exact Finset.sum_eq_zero fun v _ ↦ by simp [Dst, hus]
  rw [hsum_f]
  calc (p₀.edgeCount f : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp₀_path.edgeCount_le_one f
    _ ≤ ENNReal.ofReal (n ^ C₀) * ENNReal.ofReal (c f) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 : ℝ) = n ^ C₀ * n ^ (-C₀) := by
              rw [← Real.rpow_add hn_pos]; simp
          _ ≤ n ^ C₀ * c f := mul_le_mul_of_nonneg_left hc_f (Real.rpow_nonneg hn_pos.le _)

private lemma prob_not_subset_graph_le_half {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : ℝ} {c : Sym2 V → ℝ} (hw : G.HasPolyBoundedWeights C c)
    {h' : ℕ} (hh'_pos : 1 ≤ h') (hh' : h' ≤ Fintype.card V) {c_cong : ℝ} (hc_cong : 1 ≤ c_cong)
    (hn_large : (max 2 ⌈2 * (64 * c_cong + 1)⌉₊ : ℝ) ≤ (Fintype.card V : ℝ))
    {β₀ : ℝ} {R : (completeGraph V).HopRoutingScheme}
    (hR : let C₀ := max C 0
      let c_H : Sym2 V → ℝ := fun e ↦ by
        classical exact if e ∈ G.edgeSet then c e else (Fintype.card V : ℝ) ^ (-(C₀ + 7))
      let α₀ := c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
        (Real.log ((h' : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2
      IsHopObliviousRouting (completeGraph V) c_H h' β₀ (α₀ + 1) R)
    {s t : V} (hst : G.edist s t ≤ h') :
    let good : Set ((completeGraph V).Walk s t) := {p | ∀ e ∈ p.edges, e ∈ G.edgeSet}
    (∃ p ∈ good, p ∈ (R s t).support) ∧
      ENNReal.ofReal (1 / 2) ≤ ∑' p : (completeGraph V).Walk s t, good.indicator (R s t) p := by
  classical
  intro good
  have hc_cong_nn : 0 ≤ c_cong := zero_le_one.trans hc_cong
  let C₀ := max C 0
  let c_H : Sym2 V → ℝ := fun e ↦ by
    classical exact if e ∈ G.edgeSet then c e else (Fintype.card V : ℝ) ^ (-(C₀ + 7))
  let n : ℝ := (Fintype.card V : ℝ)
  let logN : ℝ := Real.log (n + 2)
  let α₀ : ℝ := c_cong * logN ^ 2 * (Real.log ((h' : ℝ) * logN)) ^ 2
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast Fintype.card_pos
  have hlogN1 : 1 < logN := one_lt_log_card_add_two
  have hh'_real : (1 : ℝ) ≤ (h' : ℝ) := by exact_mod_cast hh'_pos
  have hh'_le : (h' : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hh'
  have hcG_pos : ∀ e ∈ G.edgeSet, 0 < c e := fun _ he ↦ hw.pos he
  have hα_bd : α₀ + 1 ≤ (64 * c_cong + 1) * n ^ (4 : ℝ) := by
    have hlogN_le : logN ≤ 2 * n :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlog_hl_nn : 0 ≤ Real.log ((h' : ℝ) * logN) := Real.log_nonneg (by nlinarith)
    have hlog_hl_le : Real.log ((h' : ℝ) * logN) ≤ 4 * n := by
      have harg : (h' : ℝ) * logN ≤ (2 * n) ^ 2 := by
        calc (h' : ℝ) * logN ≤ n * (2 * n) := by gcongr
          _ ≤ (2 * n) ^ 2 := by nlinarith
      calc Real.log ((h' : ℝ) * logN) ≤ Real.log ((2 * n) ^ 2) :=
            Real.log_le_log (by positivity) harg
        _ = 2 * Real.log (2 * n) := by rw [Real.log_pow, Nat.cast_ofNat]
        _ ≤ 2 * (2 * n - 1) := by gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ 4 * n := by linarith
    have hn4 : 1 ≤ n ^ (4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    calc α₀ + 1 = c_cong * logN ^ 2 * (Real.log ((h' : ℝ) * logN)) ^ 2 + 1 := rfl
      _ ≤ c_cong * (2 * n) ^ 2 * (4 * n) ^ 2 + 1 := by gcongr
      _ = 64 * c_cong * (n ^ 4) + 1 := by ring
      _ = 64 * c_cong * n ^ (4 : ℝ) + 1 := by rw [← Real.rpow_natCast n 4, Nat.cast_ofNat]
      _ ≤ 64 * c_cong * n ^ (4 : ℝ) + n ^ (4 : ℝ) := add_le_add le_rfl hn4
      _ = (64 * c_cong + 1) * n ^ (4 : ℝ) := by ring
  have hD_opt : ∀ e ∈ (completeGraph V).edgeFinset \ G.edgeFinset,
      walkExpectedEdgeCount (R s t) e ≤ ENNReal.ofReal ((64 * c_cong + 1) * n ^ (-3 : ℝ)) := by
    intro e he
    have heH : e ∈ (completeGraph V).edgeSet := mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
    have he_notG : e ∉ G.edgeSet := fun hg ↦ (Finset.mem_sdiff.mp he).2 (mem_edgeFinset.mpr hg)
    let Dst : V → V → ℝ := fun u v ↦ by classical exact if u = s ∧ v = t then 1 else 0
    have hDst_nn : ∀ u v, 0 ≤ Dst u v := fun u v ↦ by
      dsimp only [Dst]; split_ifs <;> norm_num
    have hoptG := single_pair_optHopCongestion_le hw hst
    have hoptH : optHopCongestion (completeGraph V) c_H h' Dst ≤ ENNReal.ofReal (n ^ C₀) := by
      have hGH : G ≤ completeGraph V := fun _ _ h ↦ h.ne
      have hcH_pos : ∀ f ∈ (completeGraph V).edgeSet, 0 < c_H f :=
        fun _ hf ↦ (completedWeights_hasPolyBoundedWeights hw (K := 7) (by norm_num)).pos hf
      have hc_le : ∀ f ∈ G.edgeSet, c f ≤ c_H f := fun f hf ↦ by
        simp only [c_H, hf, ↓reduceIte, le_rfl]
      exact (optHopCongestion_mono_graph hGH hcG_pos hcH_pos hc_le h' Dst).trans hoptG
    have hflow_e : walkExpectedEdgeCount (R s t) e ≤
        ENNReal.ofReal (α₀ + 1) * ENNReal.ofReal (n ^ C₀) * ENNReal.ofReal (c_H e) := by
      have hcH_pos : ∀ f ∈ (completeGraph V).edgeSet, 0 < c_H f :=
        fun _ hf ↦ (completedWeights_hasPolyBoundedWeights hw (K := 7) (by norm_num)).pos hf
      have hcong := (hopCongestionENN_le_iff hcH_pos).mp (hR.2.2.2 Dst hDst_nn) e heH
      have hterm : walkExpectedEdgeCount (R s t) e ≤ hopFlowENN (completeGraph V) Dst R e := by
        rw [hopFlowENN_def]
        calc walkExpectedEdgeCount (R s t) e
            = ENNReal.ofReal (Dst s t) * walkExpectedEdgeCount (R s t) e := by simp [Dst]
          _ ≤ ∑ v : V, ENNReal.ofReal (Dst s v) * walkExpectedEdgeCount (R s v) e :=
              Finset.single_le_sum (f := fun v ↦ ENNReal.ofReal (Dst s v) *
                walkExpectedEdgeCount (R s v) e) (fun _ _ ↦ bot_le) (Finset.mem_univ t)
          _ ≤ ∑ u : V, ∑ v : V, ENNReal.ofReal (Dst u v) * walkExpectedEdgeCount (R u v) e :=
              Finset.single_le_sum (f := fun u ↦ ∑ v : V, ENNReal.ofReal (Dst u v) *
                walkExpectedEdgeCount (R u v) e) (fun _ _ ↦ bot_le) (Finset.mem_univ s)
      exact hterm.trans (hcong.trans (by gcongr))
    have hcHe_eq : c_H e = n ^ (-(C₀ + 7)) := by simp [c_H, he_notG, n]
    refine hflow_e.trans ?_
    rw [hcHe_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (α₀ + 1) * n ^ C₀ * n ^ (-(C₀ + 7))
        = (α₀ + 1) * (n ^ C₀ * n ^ (-(C₀ + 7))) := by ring
      _ = (α₀ + 1) * n ^ (-7 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ ((64 * c_cong + 1) * n ^ (4 : ℝ)) * n ^ (-7 : ℝ) := by gcongr
      _ = (64 * c_cong + 1) * n ^ (-3 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
  have hbad_pt : ∀ p : (completeGraph V).Walk s t,
      goodᶜ.indicator (R s t) p ≤
        ∑ e ∈ (completeGraph V).edgeFinset \ G.edgeFinset, R s t p * (p.edgeCount e : ℝ≥0∞) :=
    fun p ↦ by
      by_cases hp : p ∈ goodᶜ
      · have hnot : ¬ ∀ e ∈ p.edges, e ∈ G.edgeSet := hp
        push Not at hnot
        obtain ⟨e, he_p, he_notG⟩ := hnot
        have he_H : e ∈ (completeGraph V).edgeFinset :=
          mem_edgeFinset.mpr (p.edges_subset_edgeSet he_p)
        have he_diff : e ∈ (completeGraph V).edgeFinset \ G.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨he_H, fun hg ↦ he_notG (mem_edgeFinset.mp hg)⟩
        have hcnt : 1 ≤ p.edgeCount e := by
          rw [Walk.edgeCount_def]; exact Nat.succ_le_of_lt (List.count_pos_iff.mpr he_p)
        rw [Set.indicator_of_mem hp]
        calc R s t p ≤ R s t p * (p.edgeCount e : ℝ≥0∞) := le_mul_of_one_le_right'
              (by exact_mod_cast hcnt)
          _ ≤ ∑ f ∈ (completeGraph V).edgeFinset \ G.edgeFinset,
                R s t p * (p.edgeCount f : ℝ≥0∞) :=
              Finset.single_le_sum (f := fun f ↦ R s t p * (p.edgeCount f : ℝ≥0∞))
                (fun _ _ ↦ bot_le) he_diff
      · rw [Set.indicator_of_notMem hp]; exact bot_le
  have hbad_sum : ∑' p : (completeGraph V).Walk s t, goodᶜ.indicator (R s t) p ≤
      ENNReal.ofReal (1 / 2) := by
    have hcard_diff : (((completeGraph V).edgeFinset \ G.edgeFinset).card : ℝ) ≤ n ^ (2 : ℝ) := by
      have hsurj : Function.Surjective (fun p : V × V ↦ s(p.1, p.2)) := by
        rintro ⟨a, b⟩; exact ⟨(a, b), rfl⟩
      have h1 : ((completeGraph V).edgeFinset \ G.edgeFinset).card ≤ Fintype.card V ^ 2 := by
        refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
        exact (Finset.card_le_univ _).trans (by
          simpa [sq, Fintype.card_prod] using Fintype.card_le_of_surjective _ hsurj)
      simpa [Real.rpow_two, n] using (Nat.cast_le (α := ℝ)).mpr h1
    have hn_large' : 2 * (64 * c_cong + 1) ≤ n := by
      have hceil : 2 * (64 * c_cong + 1) ≤ (⌈2 * (64 * c_cong + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have hmax : (⌈2 * (64 * c_cong + 1)⌉₊ : ℝ) ≤ n :=
        (le_max_right (2 : ℝ) _).trans hn_large
      exact hceil.trans hmax
    have hfrac_le : n ^ (2 : ℝ) * ((64 * c_cong + 1) * n ^ (-3 : ℝ)) ≤ 1 / 2 := by
      calc n ^ (2 : ℝ) * ((64 * c_cong + 1) * n ^ (-3 : ℝ))
          = (64 * c_cong + 1) * (n ^ (2 : ℝ) * n ^ (-3 : ℝ)) := by ring
        _ = (64 * c_cong + 1) * n ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
        _ = (64 * c_cong + 1) / n := by rw [Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    calc ∑' p : (completeGraph V).Walk s t, goodᶜ.indicator (R s t) p
        ≤ ∑' p, ∑ e ∈ (completeGraph V).edgeFinset \ G.edgeFinset,
            R s t p * (p.edgeCount e : ℝ≥0∞) := tsum_le_tsum hbad_pt
      _ = ∑ e ∈ (completeGraph V).edgeFinset \ G.edgeFinset, walkExpectedEdgeCount (R s t) e := by
          rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]; rfl
      _ ≤ ∑ _e ∈ (completeGraph V).edgeFinset \ G.edgeFinset,
            ENNReal.ofReal ((64 * c_cong + 1) * n ^ (-3 : ℝ)) := Finset.sum_le_sum hD_opt
      _ = (((completeGraph V).edgeFinset \ G.edgeFinset).card : ℝ≥0∞) *
            ENNReal.ofReal ((64 * c_cong + 1) * n ^ (-3 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (n ^ (2 : ℝ)) * ENNReal.ofReal ((64 * c_cong + 1) * n ^ (-3 : ℝ)) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hcard_diff
      _ ≤ ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
          exact ENNReal.ofReal_le_ofReal hfrac_le
  have hgood_ge : ENNReal.ofReal (1 / 2) ≤ ∑' p, good.indicator (R s t) p := by
    have hsplit : ∑' p, good.indicator (R s t) p + ∑' p, goodᶜ.indicator (R s t) p = 1 := by
      rw [← tsum_add, ← (R s t).tsum_coe]
      exact tsum_congr fun p ↦ by by_cases hp : p ∈ good <;> simp [hp]
    have hS_le : ∑' p, good.indicator (R s t) p ≤ 1 :=
      (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq (R s t).tsum_coe
    have hSc_le : ∑' p, goodᶜ.indicator (R s t) p ≤ 1 :=
      (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq (R s t).tsum_coe
    have hreal : (∑' p, good.indicator (R s t) p).toReal +
        (∑' p, goodᶜ.indicator (R s t) p).toReal = 1 := by
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top hS_le)
        (ne_top_of_le_ne_top ENNReal.one_ne_top hSc_le), hsplit, ENNReal.toReal_one]
    have hbad_real : (∑' p, goodᶜ.indicator (R s t) p).toReal ≤ 1 / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) hbad_sum
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hS_le)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨?_, hgood_ge⟩
  have hpos : 0 < ∑' p, good.indicator (R s t) p :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hgood_ge
  by_contra hnone
  push Not at hnone
  exact hpos.ne' (tsum_eq_zero_iff.mpr fun p ↦ by
    by_cases hp : p ∈ good
    · simp [hp, ((R s t).apply_eq_zero_iff p).2 (hnone p hp)]
    · simp [hp])

private lemma large_graph_partial_oblivious {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : ℝ} {c : Sym2 V → ℝ} (hw : G.HasPolyBoundedWeights C c)
    {h : ℕ} (hh : 1 ≤ h) {c_hop c_cong : ℝ} (hc_hop : 1 ≤ c_hop) (hc_cong : 1 ≤ c_cong)
    (hn_large : (max 2 ⌈2 * (64 * c_cong + 1)⌉₊ : ℝ) ≤ (Fintype.card V : ℝ))
    (hsub : let C₀ := max C 0
      let c_H : Sym2 V → ℝ := fun e ↦ by
        classical exact if e ∈ G.edgeSet then c e else (Fintype.card V : ℝ) ^ (-(C₀ + 7))
      let h' := min h (Fintype.card V)
      ∃ R : (completeGraph V).HopRoutingScheme,
        IsHopSubflowRouting (completeGraph V) c_H h'
          ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9)))
          (c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7)
          (c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
            (Real.log ((h' : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2)
          R) :
    let L₀ := Real.log (Real.log 3)
    let logN := Real.log ((Fintype.card V : ℝ) + 2)
    ∃ R : G.PartialHopRoutingScheme h,
      IsPartialHopObliviousRouting G c h (c_hop * logN ^ 7)
        ((2 * c_cong + 2 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) R ∧
      ∀ s t hst, ∀ p ∈ (R s t hst).support, p.IsPath := by
  classical
  intro L₀ logN
  let C₀ := max C 0
  let c_H : Sym2 V → ℝ := fun e ↦ by
    classical exact if e ∈ G.edgeSet then c e else (Fintype.card V : ℝ) ^ (-(C₀ + 7))
  let h' := min h (Fintype.card V)
  have hh'_pos : 1 ≤ h' := le_min hh Fintype.card_pos
  have hh'_le : h' ≤ Fintype.card V := min_le_right h (Fintype.card V)
  have hlogN1 : 1 < logN := one_lt_log_card_add_two
  have hlog3 : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hL0_pos : 0 < L₀ := Real.log_pos hlog3
  have hlog_hl'_ge : L₀ ≤ Real.log ((h' : ℝ) * logN) := by
    refine Real.log_le_log (zero_lt_one.trans hlog3) ?_
    have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hl3 : Real.log 3 ≤ logN := Real.log_le_log (by norm_num) (by linarith)
    exact hl3.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hh'_pos))
  have hlog_hl_ge : Real.log ((h' : ℝ) * logN) ≤ Real.log ((h : ℝ) * logN) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
    exact_mod_cast min_le_left h (Fintype.card V)
  obtain ⟨R₀, hR₀⟩ := hsub
  let R := bypassScheme R₀
  have hR_path : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath := fun s t p hp ↦
    bypassScheme_isPath R₀ s t hp
  have hR_sub : IsHopSubflowRouting (completeGraph V) c_H h'
      ((Fintype.card V : ℝ) ^ (-(2 * C₀ + 9)))
      (c_hop * logN ^ 7)
      (c_cong * logN ^ 2 * (Real.log ((h' : ℝ) * logN)) ^ 2) R := hR₀.bypassScheme
  have hR_obl := subflow_to_complete_oblivious hw hR_path hR_sub
  let good : ∀ s t : V, Set ((completeGraph V).Walk s t) :=
    fun s t ↦ {p | ∀ e ∈ p.edges, e ∈ G.edgeSet}
  have hgood : ∀ s t : V, (hst : G.edist s t ≤ h') →
      (∃ p ∈ good s t, p ∈ (R s t).support) ∧
        ENNReal.ofReal (1 / 2) ≤
          ∑' p : (completeGraph V).Walk s t, (good s t).indicator (R s t) p :=
    fun s t hst ↦ prob_not_subset_graph_le_half hw hh'_pos hh'_le hc_cong hn_large hR_obl hst
  let F : G.PartialHopRoutingScheme h := fun s t hst ↦
    have hst' : G.edist s t ≤ h' := edist_le_min_card_iff.mpr hst
    ((R s t).filter (good s t) (hgood s t hst').1).map fun p ↦
      if hp : ∀ e ∈ p.edges, e ∈ G.edgeSet then p.transfer G hp
      else (exists_isPath_length_le_of_edist_le hst).choose
  have hF_path : ∀ s t hst, ∀ p ∈ (F s t hst).support, p.IsPath := by
    intro s t hst p hp
    dsimp only [F] at hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨q, hq_filt, rfl⟩ := hp
    rw [PMF.support_filter, Set.mem_inter_iff] at hq_filt
    have hq_good : ∀ e ∈ q.edges, e ∈ G.edgeSet := hq_filt.1
    split_ifs
    exact (hR_path s t q hq_filt.2).transfer hq_good
  have hF_len : ∀ s t hst, ∀ p ∈ (F s t hst).support,
      (p.length : ℝ) ≤ (c_hop * logN ^ 7) * (h : ℝ) := by
    intro s t hst p hp
    dsimp only [F] at hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨q, hq_filt, rfl⟩ := hp
    rw [PMF.support_filter, Set.mem_inter_iff] at hq_filt
    have hq_good : ∀ e ∈ q.edges, e ∈ G.edgeSet := hq_filt.1
    split_ifs
    rw [Walk.length_transfer]
    have hed : (completeGraph V).edist s t ≤ h' := by
      by_cases hst_eq : s = t
      · subst hst_eq; simp
      · exact ((by exact hst_eq : (completeGraph V).Adj s t).toWalk.edist_le).trans
          (by simpa [Adj.toWalk] using hh'_pos)
    have hq_len := hR_obl.2.2.1 s t hed q hq_filt.2
    have hle_h : (h' : ℝ) ≤ (h : ℝ) := by exact_mod_cast min_le_left h (Fintype.card V)
    exact hq_len.trans (mul_le_mul_of_nonneg_left hle_h (by positivity))
  have hcong_ge1 : 1 ≤ (2 * c_cong + 2 / L₀ ^ 2) * logN ^ 2 *
      (Real.log ((h : ℝ) * logN)) ^ 2 := by
    have h1 : 1 ≤ c_cong * logN ^ 2 * (Real.log ((h' : ℝ) * logN)) ^ 2 + 1 :=
      le_add_of_nonneg_of_le (by positivity) le_rfl
    have h2 : c_cong * logN ^ 2 * (Real.log ((h' : ℝ) * logN)) ^ 2 + 1 ≤
        (c_cong + 1 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
      have hl_sq : 1 ≤ logN ^ 2 := one_le_pow₀ hlogN1.le
      have hL0_sq : L₀ ^ 2 ≤ (Real.log ((h : ℝ) * logN)) ^ 2 := by
        have hle := hL0_pos.le.trans (hlog_hl'_ge.trans hlog_hl_ge)
        nlinarith [hlog_hl'_ge.trans hlog_hl_ge]
      have hinv_bd : 1 ≤ (1 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
        calc (1 : ℝ) = (1 / L₀ ^ 2) * 1 * L₀ ^ 2 := by field_simp
          _ ≤ (1 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by gcongr
      have hcong_bd : c_cong * logN ^ 2 * (Real.log ((h' : ℝ) * logN)) ^ 2 ≤
          c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
        gcongr; exact hL0_pos.le.trans hlog_hl'_ge
      linarith
    have h3 : (c_cong + 1 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 ≤
        (2 * c_cong + 2 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
      have hnn : 0 ≤ logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by positivity
      have hcoef : c_cong + 1 / L₀ ^ 2 ≤ 2 * c_cong + 2 / L₀ ^ 2 := by
        have hinv_nn : 0 ≤ (L₀ ^ 2)⁻¹ := by positivity
        calc c_cong + 1 / L₀ ^ 2 = c_cong + (L₀ ^ 2)⁻¹ := by rw [one_div]
          _ ≤ 2 * c_cong + 2 * (L₀ ^ 2)⁻¹ := by linarith
          _ = 2 * c_cong + 2 / L₀ ^ 2 := by rw [div_eq_mul_inv]
      calc (c_cong + 1 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2
          = (c_cong + 1 / L₀ ^ 2) * (logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) := by ring
        _ ≤ (2 * c_cong + 2 / L₀ ^ 2) * (logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = (2 * c_cong + 2 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by ring
    exact h1.trans (h2.trans h3)
  refine ⟨F, ⟨by
    have hp : 1 ≤ logN ^ 7 := one_le_pow₀ hlogN1.le
    calc (1 : ℝ) ≤ 1 * 1 := by norm_num
      _ ≤ c_hop * logN ^ 7 := by gcongr, hcong_ge1, hF_len, fun D hD hreach ↦ ?_⟩, hF_path⟩
  have hcG_pos : ∀ e ∈ G.edgeSet, 0 < c e := fun _ he ↦ hw.pos he
  have hcH_pos : ∀ e ∈ (completeGraph V).edgeSet, 0 < c_H e :=
    fun _ hf ↦ (completedWeights_hasPolyBoundedWeights hw (K := 7) (by norm_num)).pos hf
  have hF_exp_le : ∀ (s t : V) (hst : G.edist s t ≤ h) (e : Sym2 V),
      walkExpectedEdgeCount (F s t hst) e ≤ 2 * walkExpectedEdgeCount (R s t) e := by
    intro s t hst e
    have hst' : G.edist s t ≤ h' := edist_le_min_card_iff.mpr hst
    have hfilt_le : ∀ p : (completeGraph V).Walk s t,
        ((R s t).filter (good s t) (hgood s t hst').1) p ≤ 2 * R s t p := fun p ↦ by
      rw [PMF.filter_apply]
      have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ ∑' q, (good s t).indicator (R s t) q := by
        refine le_trans ?_ (hgood s t hst').2
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      have hinv : (∑' q, (good s t).indicator (R s t) q)⁻¹ ≤ 2 := by
        calc (∑' q, (good s t).indicator (R s t) q)⁻¹ ≤ (2⁻¹ : ℝ≥0∞)⁻¹ :=
              ENNReal.inv_le_inv.mpr hhalf
          _ = 2 := inv_inv 2
      calc (good s t).indicator (R s t) p * (∑' q, (good s t).indicator (R s t) q)⁻¹
          ≤ R s t p * 2 := mul_le_mul' (Set.indicator_apply_le fun _ ↦ le_rfl) hinv
        _ = 2 * R s t p := mul_comm _ _
    dsimp only [F]
    rw [walkExpectedEdgeCount_map]
    calc ∑' q : (completeGraph V).Walk s t,
          ((R s t).filter (good s t) (hgood s t hst').1) q *
            ((if hp : ∀ f ∈ q.edges, f ∈ G.edgeSet then q.transfer G hp
              else (exists_isPath_length_le_of_edist_le hst).choose).edgeCount e : ℝ≥0∞)
        ≤ ∑' q : (completeGraph V).Walk s t, 2 * (R s t q * (q.edgeCount e : ℝ≥0∞)) := by
          refine tsum_le_tsum fun q ↦ ?_
          by_cases hq : q ∈ ((R s t).filter (good s t) (hgood s t hst').1).support
          · have hq' := hq
            rw [PMF.support_filter, Set.mem_inter_iff] at hq'
            have hq_good : ∀ e ∈ q.edges, e ∈ G.edgeSet := hq'.1
            split_ifs
            rw [Walk.edgeCount_transfer]
            calc ((R s t).filter (good s t) (hgood s t hst').1) q * (q.edgeCount e : ℝ≥0∞)
                ≤ (2 * R s t q) * (q.edgeCount e : ℝ≥0∞) :=
                  mul_le_mul_of_nonneg_right (hfilt_le q) bot_le
              _ = 2 * (R s t q * (q.edgeCount e : ℝ≥0∞)) := mul_assoc _ _ _
          · simp [(((R s t).filter (good s t) (hgood s t hst').1).apply_eq_zero_iff q).2 hq]
      _ = 2 * walkExpectedEdgeCount (R s t) e := by
          rw [ENNReal.tsum_mul_left, walkExpectedEdgeCount_def]
  let α₀ := c_cong * logN ^ 2 * (Real.log ((h' : ℝ) * logN)) ^ 2
  have hα_bd : 2 * (α₀ + 1) ≤ (2 * c_cong + 2 / L₀ ^ 2) * logN ^ 2 *
      (Real.log ((h : ℝ) * logN)) ^ 2 := by
    have h1 : α₀ ≤ c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
      dsimp only [α₀]; gcongr; exact hL0_pos.le.trans hlog_hl'_ge
    have hlog_sq : 1 ≤ logN ^ 2 := one_le_pow₀ hlogN1.le
    have hinv : 1 ≤ (1 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
      calc (1 : ℝ) = (1 / L₀ ^ 2) * 1 * L₀ ^ 2 := by field_simp
        _ ≤ (1 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
            gcongr
            exact hlog_hl'_ge.trans hlog_hl_ge
    calc 2 * (α₀ + 1)
        ≤ 2 * (c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 +
            (1 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) := by linarith
      _ = (2 * c_cong + 2 / L₀ ^ 2) * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by ring
  rw [hopCongestionENN_le_iff hcG_pos]
  intro e he
  have hflow_le : (∑ s : V, ∑ t : V, if hst : 0 < D s t then
        ENNReal.ofReal (D s t) * walkExpectedEdgeCount (F s t (hreach s t hst)) e else 0) ≤
      2 * hopFlowENN (completeGraph V) D R e := by
    rw [hopFlowENN_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hst : 0 < D s t
    · simp only [hst, ↓reduceDIte]
      calc ENNReal.ofReal (D s t) * walkExpectedEdgeCount (F s t (hreach s t hst)) e
          ≤ ENNReal.ofReal (D s t) * (2 * walkExpectedEdgeCount (R s t) e) :=
            mul_le_mul_of_nonneg_left (hF_exp_le s t (hreach s t hst) e) bot_le
        _ = 2 * (ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t) e) := by ring
    · simp [le_antisymm (not_lt.mp hst) (hD s t)]
  have heH : e ∈ (completeGraph V).edgeSet := by
    induction e using Sym2.ind with
    | _ a b => exact ((mem_edgeSet (G := G)).mp he).ne
  have hR_e := (hopCongestionENN_le_iff hcH_pos).mp (hR_obl.2.2.2 D hD) e heH
  have hcHe : c_H e = c e := by simp [c_H, he]
  have hopt_GH : optHopCongestion (completeGraph V) c_H h' D ≤ optHopCongestion G c h D := by
    rw [optHopCongestion_eq_min_card G c h D]
    exact optHopCongestion_mono_graph (fun _ _ hadj ↦ hadj.ne) hcG_pos hcH_pos
      (fun f hf ↦ by simp [c_H, hf]) h' D
  calc (∑ s : V, ∑ t : V, if hst : 0 < D s t then
          ENNReal.ofReal (D s t) * walkExpectedEdgeCount (F s t (hreach s t hst)) e else 0)
      ≤ 2 * hopFlowENN (completeGraph V) D R e := hflow_le
    _ ≤ 2 * ((ENNReal.ofReal (α₀ + 1) * optHopCongestion (completeGraph V) c_H h' D) *
          ENNReal.ofReal (c_H e)) := by
        exact mul_le_mul_of_nonneg_left hR_e bot_le
    _ = (2 * ENNReal.ofReal (α₀ + 1)) * optHopCongestion (completeGraph V) c_H h' D *
          ENNReal.ofReal (c e) := by rw [hcHe]; ring
    _ ≤ ENNReal.ofReal ((2 * c_cong + 2 / L₀ ^ 2) * logN ^ 2 *
          (Real.log ((h : ℝ) * logN)) ^ 2) * optHopCongestion G c h D *
          ENNReal.ofReal (c e) := by
        gcongr
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hα_bd

private lemma small_graph_partial_oblivious {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : ℝ} {c : Sym2 V → ℝ} (hw : G.HasPolyBoundedWeights C c)
    {h : ℕ} (hh : 1 ≤ h) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (hn_small : Fintype.card V ≤ N₀)
    {c_hop c_cong : ℝ} (hc_hop : 1 ≤ c_hop)
    (hc_cong_ge : (N₀ : ℝ) ^ (2 * max C 0 + 2) / (Real.log (Real.log 3)) ^ 2 + 1 ≤ c_cong) :
    let logN := Real.log ((Fintype.card V : ℝ) + 2)
    ∃ R : G.PartialHopRoutingScheme h,
      IsPartialHopObliviousRouting G c h (c_hop * logN ^ 7)
        (c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) R ∧
      ∀ s t hst, ∀ p ∈ (R s t hst).support, p.IsPath := by
  classical
  intro logN
  let C₀ := max C 0
  let L₀ := Real.log (Real.log 3)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlogN1 : 1 < logN := one_lt_log_card_add_two
  have hlog3 : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hL0_pos : 0 < L₀ := Real.log_pos hlog3
  have hc_cong_nn : 0 ≤ c_cong := le_trans (by positivity) hc_cong_ge
  have hlog_hl_ge : L₀ ≤ Real.log ((h : ℝ) * logN) := by
    refine Real.log_le_log (zero_lt_one.trans hlog3) ?_
    have hl3 : Real.log 3 ≤ logN := Real.log_le_log (by norm_num) (by linarith)
    exact hl3.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hh))
  let F : G.PartialHopRoutingScheme h := fun s t hst ↦
    PMF.pure (exists_isPath_length_le_of_edist_le hst).choose
  have hF_path : ∀ s t hst, ∀ p ∈ (F s t hst).support, p.IsPath := by
    intro s t hst p hp
    rw [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact (exists_isPath_length_le_of_edist_le hst).choose_spec.1
  have hF_len : ∀ s t hst, ∀ p ∈ (F s t hst).support,
      (p.length : ℝ) ≤ (c_hop * logN ^ 7) * (h : ℝ) := by
    intro s t hst p hp
    rw [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    have hlen : ((exists_isPath_length_le_of_edist_le hst).choose.length : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (exists_isPath_length_le_of_edist_le hst).choose_spec.2
    have hpow : 1 ≤ logN ^ 7 := one_le_pow₀ hlogN1.le
    have hc1 : 1 ≤ c_hop * logN ^ 7 := one_le_mul_of_one_le_of_one_le hc_hop hpow
    calc ((exists_isPath_length_le_of_edist_le hst).choose.length : ℝ)
        ≤ 1 * (h : ℝ) := by linarith
      _ ≤ (c_hop * logN ^ 7) * (h : ℝ) := by gcongr
  have hcong_ge1 : 1 ≤ c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
    have hN₀1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
    have hpow : 1 ≤ (N₀ : ℝ) ^ (2 * C₀ + 2) := Real.one_le_rpow hN₀1 (by positivity)
    have hdiv : (1 : ℝ) ≤ c_cong * L₀ ^ 2 := by
      have hpos : 0 < L₀ ^ 2 := sq_pos_of_pos hL0_pos
      calc (1 : ℝ) ≤ (N₀ : ℝ) ^ (2 * C₀ + 2) + L₀ ^ 2 := by linarith [sq_nonneg L₀]
        _ = ((N₀ : ℝ) ^ (2 * C₀ + 2) / L₀ ^ 2 + 1) * L₀ ^ 2 := by field_simp
        _ ≤ c_cong * L₀ ^ 2 := by gcongr
    have hL0_sq : L₀ ^ 2 ≤ (Real.log ((h : ℝ) * logN)) ^ 2 := by
      have hle := hL0_pos.le.trans hlog_hl_ge
      nlinarith
    have hlog_sq : 1 ≤ logN ^ 2 := one_le_pow₀ hlogN1.le
    calc (1 : ℝ) ≤ c_cong * 1 * L₀ ^ 2 := by linarith
      _ ≤ c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by gcongr
  refine ⟨F, ⟨by
    have hpow : 1 ≤ logN ^ 7 := one_le_pow₀ hlogN1.le
    calc (1 : ℝ) ≤ 1 * 1 := by norm_num
      _ ≤ c_hop * logN ^ 7 := by gcongr, hcong_ge1, hF_len, fun D hD hreach ↦ ?_⟩, hF_path⟩
  have hcG_pos : ∀ e ∈ G.edgeSet, 0 < c e := fun _ he ↦ hw.pos he
  have hcG_le : ∀ e ∈ G.edgeSet, c e ≤ (Fintype.card V : ℝ) ^ C₀ := fun e he ↦
    (hw.2 e he).2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left C 0))
  have hcG_ge : ∀ e ∈ G.edgeSet, (Fintype.card V : ℝ) ^ (-C₀) ≤ c e := fun e he ↦
    (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_left C 0))).trans (hw.2 e he).1
  rw [hopCongestionENN_le_iff hcG_pos]
  intro e he
  have hflow_le : (∑ s : V, ∑ t : V, if hst : 0 < D s t then
        ENNReal.ofReal (D s t) * walkExpectedEdgeCount (F s t (hreach s t hst)) e else 0) ≤
      ENNReal.ofReal (∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s, max 0 (D s t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_left _ _),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    have hdiag : (if hss : 0 < D s s then
        ENNReal.ofReal (D s s) * walkExpectedEdgeCount (F s s (hreach s s hss)) e else 0) = 0 := by
      split_ifs with hss
      · rw [walkExpectedEdgeCount_self_eq_zero_of_isPath (hF_path s s (hreach s s hss)) e,
          mul_zero]
      · rfl
    rw [hdiag, add_zero]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    by_cases hst : 0 < D s t
    · simp only [hst, ↓reduceDIte, max_eq_right hst.le]
      have hcnt : walkExpectedEdgeCount (F s t (hreach s t hst)) e ≤ 1 := by
        dsimp only [F]
        rw [walkExpectedEdgeCount_pure]
        exact_mod_cast (exists_isPath_length_le_of_edist_le
          (hreach s t hst)).choose_spec.1.edgeCount_le_one e
      exact mul_le_of_le_one_right' hcnt
    · simp [le_antisymm (not_lt.mp hst) (hD s t)]
  have hsum_off := sum_offDiag_le_optHopCongestion hcG_pos
    (Real.rpow_pos_of_pos hn_pos C₀) hcG_le h D
  have hn_le_N₀ : (Fintype.card V : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn_small
  have hfactor : ((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((Fintype.card V : ℝ) ^ C₀)) ≤
      ENNReal.ofReal (c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) *
        ENNReal.ofReal (c e) := by
    have hpow2 : ((Fintype.card V : ℝ≥0∞) ^ 2) =
        ENNReal.ofReal ((Fintype.card V : ℝ) ^ (2 : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), Real.rpow_two]
    rw [hpow2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (Fintype.card V : ℝ) ^ (2 : ℝ) * (Fintype.card V : ℝ) ^ C₀ ≤
        (Fintype.card V : ℝ) ^ (2 * C₀ + 2) * c e := by
      calc (Fintype.card V : ℝ) ^ (2 : ℝ) * (Fintype.card V : ℝ) ^ C₀
          = (Fintype.card V : ℝ) ^ (2 + C₀) := (Real.rpow_add hn_pos 2 C₀).symm
        _ = (Fintype.card V : ℝ) ^ (2 * C₀ + 2) * (Fintype.card V : ℝ) ^ (-C₀) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ (Fintype.card V : ℝ) ^ (2 * C₀ + 2) * c e :=
            mul_le_mul_of_nonneg_left (hcG_ge e he) (Real.rpow_nonneg hn_pos.le _)
    have h2 : (Fintype.card V : ℝ) ^ (2 * C₀ + 2) ≤ (N₀ : ℝ) ^ (2 * C₀ + 2) :=
      Real.rpow_le_rpow hn_pos.le hn_le_N₀ (by positivity)
    have h3 : (N₀ : ℝ) ^ (2 * C₀ + 2) ≤ c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
      have hL0_sq : L₀ ^ 2 ≤ (Real.log ((h : ℝ) * logN)) ^ 2 := by
        have hle := hL0_pos.le.trans hlog_hl_ge
        nlinarith
      have hlog_sq : 1 ≤ logN ^ 2 := one_le_pow₀ hlogN1.le
      calc (N₀ : ℝ) ^ (2 * C₀ + 2) = ((N₀ : ℝ) ^ (2 * C₀ + 2) / L₀ ^ 2) * 1 * L₀ ^ 2 := by
            field_simp
        _ ≤ c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2 := by
            gcongr; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (hw.pos he).le)
  calc (∑ s : V, ∑ t : V, if hst : 0 < D s t then
          ENNReal.ofReal (D s t) * walkExpectedEdgeCount (F s t (hreach s t hst)) e else 0)
      ≤ ENNReal.ofReal (∑ s : V, ∑ t ∈ (Finset.univ : Finset V).erase s, max 0 (D s t)) := hflow_le
    _ ≤ ((Fintype.card V : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((Fintype.card V : ℝ) ^ C₀)) *
          optHopCongestion G c h D := hsum_off
    _ ≤ (ENNReal.ofReal (c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) *
          ENNReal.ofReal (c e)) * optHopCongestion G c h D := by gcongr
    _ = ENNReal.ofReal (c_cong * logN ^ 2 * (Real.log ((h : ℝ) * logN)) ^ 2) *
          optHopCongestion G c h D * ENNReal.ofReal (c e) := by ring

/-- **Main Theorem (Partial-Scheme Form, Theorem 3.1)**: for every polynomial
capacity exponent `C : ℝ`, there exist universal constants `c_hop, c_cong ≥ 1` such that every
nonempty finite capacitated graph `(G, c)` with `HasPolyBoundedWeights C c` and every hop bound
`h ≥ 1` admits a simple-path-supported partial $h$-hop oblivious routing with hop stretch
`c_hop * (Real.log (|V| + 2)) ^ 7` and congestion approximation
`c_cong * (Real.log (|V| + 2)) ^ 2 * (Real.log (h * Real.log (|V| + 2))) ^ 2`, without any
connectedness assumption on `G`. -/
theorem thmGeneralRouting_partial (C : ℝ) :
    ∃ c_hop c_cong : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_cong ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {c : Sym2 V → ℝ},
        G.HasPolyBoundedWeights C c →
        ∀ {h : ℕ}, 1 ≤ h →
          ∃ R : G.PartialHopRoutingScheme h,
            IsPartialHopObliviousRouting G c h
              (c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7)
              (c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
                (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2)
              R ∧
            ∀ s t hst, ∀ p ∈ (R s t hst).support, p.IsPath := by
  let C₀ := max C 0
  obtain ⟨c_hop0, c_cong0, hc_hop0, hc_cong0, hSub⟩ :=
    exists_inv_poly_subflowRouting (C₀ + 7) (2 * C₀ + 9) (by positivity)
  let L₀ := Real.log (Real.log 3)
  let N₀ : ℕ := max 2 ⌈2 * (64 * c_cong0 + 1)⌉₊
  let c_cong_final : ℝ := max (2 * c_cong0 + 2 / L₀ ^ 2) ((N₀ : ℝ) ^ (2 * C₀ + 2) / L₀ ^ 2 + 1)
  have hc_cong_final : 1 ≤ c_cong_final :=
    le_max_of_le_left (by linarith [show 0 ≤ 2 / L₀ ^ 2 by positivity])
  refine ⟨c_hop0, c_cong_final, hc_hop0, hc_cong_final, ?_⟩
  intro V _ _ G c hw h hh
  by_cases hn_large : (N₀ : ℝ) ≤ (Fintype.card V : ℝ)
  · have hn_large' : (max 2 ⌈2 * (64 * c_cong0 + 1)⌉₊ : ℝ) ≤ (Fintype.card V : ℝ) := by
      simpa [N₀, Nat.cast_max] using hn_large
    obtain ⟨R, hR, hR_path⟩ := large_graph_partial_oblivious hw hh hc_hop0 hc_cong0 hn_large'
      (hSub (completedWeights_hasPolyBoundedWeights hw (K := 7) (by norm_num))
        (le_min hh Fintype.card_pos))
    refine ⟨R, ⟨hR.1, hR.2.1.trans ?_, hR.2.2.1, fun D hD hreach ↦ (hR.2.2.2 D hD hreach).trans ?_⟩,
      hR_path⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
  · push Not at hn_large
    have hn_small : Fintype.card V ≤ N₀ := by
      have : (Fintype.card V : ℝ) ≤ (N₀ : ℝ) := hn_large.le
      exact_mod_cast this
    exact small_graph_partial_oblivious hw hh (by omega) hn_small hc_hop0 (le_max_right _ _)

/-- **Main Theorem (Theorem 3.1)**: for every polynomial capacity exponent `C : ℝ`,
there exist universal constants `c_hop, c_cong ≥ 1` such that every connected nonempty finite
capacitated graph `(G, c)` with `HasPolyBoundedWeights C c` and every hop bound `h ≥ 1` admits a
simple-path-supported $h$-hop oblivious routing with hop stretch `c_hop * (Real.log (|V| + 2)) ^ 7`
and congestion approximation
`c_cong * (Real.log (|V| + 2)) ^ 2 * (Real.log (h * Real.log (|V| + 2))) ^ 2`. -/
theorem thmGeneralRouting (C : ℝ) :
    ∃ c_hop c_cong : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_cong ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V},
        G.Connected →
        ∀ {c : Sym2 V → ℝ}, G.HasPolyBoundedWeights C c →
        ∀ {h : ℕ}, 1 ≤ h →
          ∃ R : G.HopRoutingScheme,
            IsHopObliviousRouting G c h
              (c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7)
              (c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
                (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2)
              R ∧
            ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath := by
  classical
  obtain ⟨c_hop, c_cong, hc_hop, hc_cong, hmain⟩ := thmGeneralRouting_partial C
  refine ⟨c_hop, c_cong, hc_hop, hc_cong, ?_⟩
  intro V _ _ G hconn c hw h hh
  obtain ⟨R₀, hR₀, hR₀_path⟩ := hmain hw hh
  let R : G.HopRoutingScheme := fun u v ↦
    if huv : G.edist u v ≤ h then R₀ u v huv else PMF.pure (hconn u v).some.bypass
  have hR_path : ∀ s t : V, ∀ p ∈ (R s t).support, p.IsPath := by
    intro s t p hp
    dsimp only [R] at hp
    split_ifs at hp with huv
    · exact hR₀_path s t huv p hp
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact Walk.bypass_isPath _
  refine ⟨R, ⟨hR₀.1, hR₀.2.1, fun s t hst p hp ↦ ?_, fun D hD ↦ ?_⟩, hR_path⟩
  · simp only [R, hst, ↓reduceDIte] at hp
    exact hR₀.2.2.1 s t hst p hp
  · by_cases hreach : ∀ s t, 0 < D s t → G.edist s t ≤ h
    · refine le_trans ?_ (hR₀.2.2.2 D hD hreach)
      refine iSup₂_le fun e he ↦ le_iSup₂_of_le e he ?_
      refine ENNReal.div_le_div_right (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_) _
      by_cases hst : 0 < D s t
      · simp [R, hreach s t hst, hst]
      · simp [le_antisymm (not_lt.mp hst) (hD s t)]
    · push Not at hreach
      obtain ⟨s, t, hst, hed⟩ := hreach
      rw [optHopCongestion_eq_top_of_lt_edist G c hst hed,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith [hR₀.2.1])).ne']
      exact le_top

end GeneralGraphCompletion

section ConnectedErrataCounterexamples

private lemma pathGraph_walk_length_ge {n : ℕ} :
    ∀ {u v : Fin n} (p : (pathGraph n).Walk u v), (u.val : ℤ) - v.val ≤ p.length
  | _, _, Walk.nil => by simp
  | _, _, Walk.cons hadj q => by
    have ih := pathGraph_walk_length_ge q
    rcases pathGraph_adj.mp hadj with h1 | h2 <;>
      · rw [Walk.length_cons, Nat.cast_succ]; omega

/-- **Connected High-Diameter Hop-Stretch Lower Bound**: for every `n ≥ 2`, `pathGraph n` is
connected with `HasPolyBoundedWeights 0 (fun _ ↦ 1)`, yet any `HopRoutingScheme` on `pathGraph n`
whose support walks between *all* pairs `s, t` have length at most `β * 1` must satisfy
`(n : ℝ) - 1 ≤ β`. -/
theorem pathGraph_unrestricted_hop_stretch_ge {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (R : (pathGraph n).HopRoutingScheme)
    (hstretch : ∀ s t : Fin n, ∀ p ∈ (R s t).support, (p.length : ℝ) ≤ β * 1) :
    (pathGraph n).Connected ∧ (pathGraph n).HasPolyBoundedWeights 0 (fun _ ↦ 1) ∧
      (n : ℝ) - 1 ≤ β := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hw : (pathGraph n).HasPolyBoundedWeights 0 (fun _ ↦ 1) :=
    (hasPolyBoundedWeights_iff _ 0 _).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩
  refine ⟨hconn, hw, ?_⟩
  let u : Fin n := ⟨n - 1, by omega⟩
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨p, hp⟩ := (R u v).support_nonempty
  have hlen : ((p.length : ℤ) : ℝ) ≤ β := by simpa using hstretch u v p hp
  have hdiff : (n : ℝ) - 1 ≤ (p.length : ℝ) := by
    have hZ : ((n : ℤ) - 1) ≤ (p.length : ℤ) := by
      have h0 := pathGraph_walk_length_ge p
      simp only [u, v] at h0
      omega
    exact_mod_cast hZ
  exact hdiff.trans hlen

/-- **Connected-Graph Counterexample to Unrestricted Hop Stretch (Theorem 3.1)**:
even when restricting to connected unit-capacity graphs `(G, c)` satisfying `G.Connected` and
`G.HasPolyBoundedWeights 0 c` with `h = 1`, no constant `c_hop` can bound the walk length across
*all* vertex pairs `(s, t)` (without the `G.edist s t ≤ h` guard) by
`c_hop * (Real.log (|V| + 2)) ^ 7 * h`. -/
theorem not_exists_unrestricted_hop_stretch_thmGeneralRouting :
    ¬ ∃ c_hop : ℝ, ∀ {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V},
      G.Connected → ∀ {c : Sym2 V → ℝ}, G.HasPolyBoundedWeights 0 c → ∀ {h : ℕ}, 1 ≤ h →
        ∃ R : G.HopRoutingScheme,
          ∀ s t : V, ∀ p ∈ (R s t).support,
            (p.length : ℝ) ≤ c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7 * (h : ℝ) := by
  rintro ⟨c_hop, hMain⟩
  let C : ℝ := max c_hop 0
  let B : ℝ := C * 16 ^ 7
  let n : ℕ := max 2 (⌈(B + 4) ^ 2⌉₊ + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_pos : 0 < n := by omega
  have hneV : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hw : (pathGraph n).HasPolyBoundedWeights 0 (fun _ ↦ 1) :=
    (hasPolyBoundedWeights_iff _ 0 _).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩
  obtain ⟨R, hR⟩ := @hMain (Fin n) _ hneV (pathGraph n) hconn _ hw 1 le_rfl
  have hlb := (pathGraph_unrestricted_hop_stretch_ge hn2 R fun s t p hp ↦ by
    simpa using hR s t p hp).2.2
  have hx : (4 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hx_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ 16 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 16) := by
    have hpow_pos : (0 : ℝ) < ((n : ℝ) + 2) ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hx_pos _
    have h1 := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hpow7 : (Real.log ((n : ℝ) + 2)) ^ 7 ≤ 16 ^ 7 * Real.sqrt ((n : ℝ) + 2) := by
    have hpow7_le : (Real.log ((n : ℝ) + 2)) ^ 7 ≤
        (16 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 16)) ^ 7 := pow_le_pow_left₀ hlog_nn hlog_le 7
    have hrpow7 : (((n : ℝ) + 2) ^ ((1 : ℝ) / 16)) ^ 7 = ((n : ℝ) + 2) ^ ((7 : ℝ) / 16) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hhalf : ((n : ℝ) + 2) ^ ((7 : ℝ) / 16) ≤ Real.sqrt ((n : ℝ) + 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (Real.log ((n : ℝ) + 2)) ^ 7
        ≤ (16 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 16)) ^ 7 := hpow7_le
      _ = 16 ^ 7 * (((n : ℝ) + 2) ^ ((1 : ℝ) / 16)) ^ 7 := by ring
      _ = 16 ^ 7 * ((n : ℝ) + 2) ^ ((7 : ℝ) / 16) := by rw [hrpow7]
      _ ≤ 16 ^ 7 * Real.sqrt ((n : ℝ) + 2) := by gcongr
  have hC : c_hop ≤ C := le_max_left _ _
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hlog7_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ 7 := pow_nonneg hlog_nn 7
  have hub : c_hop * (Real.log ((n : ℝ) + 2)) ^ 7 ≤ B * Real.sqrt ((n : ℝ) + 2) := by
    calc c_hop * (Real.log ((n : ℝ) + 2)) ^ 7
        ≤ C * (Real.log ((n : ℝ) + 2)) ^ 7 := by gcongr
      _ ≤ C * (16 ^ 7 * Real.sqrt ((n : ℝ) + 2)) := by gcongr
      _ = B * Real.sqrt ((n : ℝ) + 2) := by dsimp only [B]; ring
  have hn_big : (B + 4) ^ 2 < (n : ℝ) + 2 := by
    have hceil : (B + 4) ^ 2 ≤ (⌈(B + 4) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hn_ge : (⌈(B + 4) ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith
  have hB_nn : 0 ≤ B := mul_nonneg hC_nn (by positivity)
  have hsqrt_gt : B + 4 < Real.sqrt ((n : ℝ) + 2) := by
    rw [Real.lt_sqrt (by linarith)]
    exact hn_big
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) + 2) := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]
    linarith
  have hcontra : B * Real.sqrt ((n : ℝ) + 2) < (n : ℝ) - 1 := by
    have h1 : B * Real.sqrt ((n : ℝ) + 2) <
        (Real.sqrt ((n : ℝ) + 2) - 4) * Real.sqrt ((n : ℝ) + 2) := by
      gcongr; linarith
    have h2 : Real.sqrt ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2) = (n : ℝ) + 2 :=
      Real.mul_self_sqrt hx_pos.le
    nlinarith
  linarith

end ConnectedErrataCounterexamples

end Papers.«arxiv_2011_10446»
