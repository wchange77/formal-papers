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

public import Papers.arxiv_2011_10446.Subflow

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subflow Failure Amplification and Inverse-Polynomial Subflow Routings

This module formalizes Section 4.2 of Ghaffari, Haeupler, and Zuzic (*Hop-Constrained Oblivious
Routing*, `arXiv:2011.10446v2`), amplifying the failure rate of an $h$-hop subflow routing from
$\gamma$ down to $\gamma^r$ and specializing to inverse-polynomial failure rate $n^{-r}$:

1. **Subflow failure correction (`exists_pow_subflowRouting_of_subflowRouting`)**:
   given an $h$-hop $\gamma$-subflow routing ($\gamma < 1$) on a complete polynomially capacitated
   graph `(completeGraph V, c)` with hop stretch `β` and congestion approximation `α`, and any
   `r ≥ 2`, sampling `r` cover paths and routing inside a $\mathcal{D}^{(1)}$-router conditioned on
   covering all `r` paths produces an $h$-hop `γ ^ r`-subflow routing with hop stretch
   `O(r * β * (log n)^3)` and congestion approximation
   `O((α / (1 - γ)) * log n * log (r * h * β * log n))`.
2. **Inverse-polynomial subflow routing (`exists_inv_poly_subflowRouting`)**:
   combining $\mathcal{D}^{(1)}$-router existence (`exists_d1Router`), the
   $1/2$-subflow reduction (`exists_half_subflowRouting_of_isD1Router`), and subflow
   failure amplification with `r_rep = max 2 ⌈r * log n / log 2⌉₊` yields an $h$-hop
   `n ^ (-r)`-subflow routing with hop stretch `O((log n)^7)` and congestion approximation
   `O((log n)^2 * (log (h * log n))^2)`.
3. **Nontrivial witness (`exists_nontrivial_inv_poly_subflowRouting_fin_two`)**:
   exhibits the instantiated inverse-polynomial subflow routing on unit-capacity
   `completeGraph (Fin 2)`.

## Main declarations

- `exists_pow_subflowRouting_of_subflowRouting`
- `exists_inv_poly_subflowRouting`
- `exists_nontrivial_inv_poly_subflowRouting_fin_two`

## Source correspondence

Corresponds to `main2.tex` Section 4.2 (Lemma 4.4, Corollary 4.5).

## Formalization notes

None.
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.«arxiv_2011_10446»

section Helpers

private lemma card_support_sdiff_endpoints_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s t : V} (q : G.Walk s t) :
    ((q.support.toFinset \ {s, t}) : Finset V).card ≤ q.length - 1 := by
  cases q with
  | nil => simp
  | @cons _ y _ hadj w' =>
    have hsub : (Walk.cons hadj w').support.toFinset \ {s, t} ⊆ w'.support.toFinset.erase t := by
      intro x hx
      simp only [Finset.mem_sdiff, List.mem_toFinset, Walk.support_cons, List.mem_cons,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rcases hx with ⟨rfl | hxw', hxs, hxt⟩
      · exact absurd rfl hxs
      · exact Finset.mem_erase.mpr ⟨hxt, List.mem_toFinset.mpr hxw'⟩
    have ht_mem : t ∈ w'.support.toFinset := List.mem_toFinset.mpr w'.end_mem_support
    have h1 : (w'.support.toFinset.erase t).card = w'.support.toFinset.card - 1 :=
      Finset.card_erase_of_mem ht_mem
    have h2 : w'.support.toFinset.card ≤ w'.length + 1 := by
      simpa [Walk.length_support] using List.toFinset_card_le w'.support
    have hlen : (Walk.cons hadj w').length = w'.length + 1 := Walk.length_cons hadj w'
    have hle := Finset.card_le_card hsub
    omega

private lemma card_biUnion_walk_support_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s t : V} {r : ℕ} (hr : 2 ≤ r) {B : ℝ} (hB : 1 ≤ B) (q : Fin r → G.Walk s t)
    (hq : ∀ i, ((q i).length : ℝ) ≤ B) :
    (((Finset.univ : Finset (Fin r)).biUnion (fun i ↦ (q i).support.toFinset)).card : ℝ) ≤
      (r : ℝ) * B := by
  let S : Finset V := (Finset.univ : Finset (Fin r)).biUnion (fun i ↦ (q i).support.toFinset)
  have hS_sub : S ⊆ {s, t} ∪
      (Finset.univ : Finset (Fin r)).biUnion (fun i ↦ (q i).support.toFinset \ {s, t}) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, _, hxi⟩ := hx
    by_cases hst : x ∈ ({s, t} : Finset V)
    · exact Finset.mem_union_left _ hst
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_sdiff.mpr ⟨hxi, hst⟩⟩)
  have hcard_nat : S.card ≤ 2 + ∑ i : Fin r, ((q i).support.toFinset \ {s, t}).card := by
    refine (Finset.card_le_card hS_sub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    exact add_le_add Finset.card_le_two Finset.card_biUnion_le
  have hcard_real : (S.card : ℝ) ≤ 2 + ∑ _i : Fin r, (B - 1) := by
    have hnat' : (S.card : ℝ) ≤ (2 : ℝ) + ∑ i : Fin r,
        (((q i).support.toFinset \ {s, t}).card : ℝ) := by
      exact_mod_cast hcard_nat
    refine hnat'.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_))
    have hcs := card_support_sdiff_endpoints_le (q i)
    by_cases h0 : (q i).length = 0
    · have hzero : ((q i).support.toFinset \ {s, t}).card = 0 := by omega
      rw [hzero, Nat.cast_zero]
      linarith
    · have hpos : 1 ≤ (q i).length := Nat.pos_of_ne_zero h0
      have hcast : (((q i).length - 1 : ℕ) : ℝ) = ((q i).length : ℝ) - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      calc (((q i).support.toFinset \ {s, t}).card : ℝ)
          ≤ (((q i).length - 1 : ℕ) : ℝ) := by exact_mod_cast hcs
        _ = ((q i).length : ℝ) - 1 := hcast
        _ ≤ B - 1 := sub_le_sub_right (hq i) 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcard_real
  nlinarith

private lemma map_comp_iidPMF {α β : Type*} (r : ℕ) (μ : PMF α) (g : α → β) :
    (PMF.iidPMF r μ).map (fun f i ↦ g (f i)) = PMF.iidPMF r (μ.map g) := by
  induction r with
  | zero =>
    rw [PMF.iidPMF_zero, PMF.iidPMF_zero, PMF.pure_map]
    congr 1
    exact Subsingleton.elim _ _
  | succ r ih =>
    rw [PMF.iidPMF_succ, PMF.iidPMF_succ, PMF.map_bind, PMF.bind_map]
    refine congr_arg (μ.bind ·) (funext fun hd ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← ih, PMF.map_comp, PMF.map_comp]
    congr 1
    funext tl
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

private lemma pmf_tsum_indicator_subset_ge {V : Type*} {G : SimpleGraph V}
    (𝒯 : PMF G.PartialTreeEmbedding) {ε : ℝ}
    (hcov : ∀ v : V, 1 - ε ≤
      (∑' T : G.PartialTreeEmbedding,
        ({T : G.PartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal)
    (S : Finset V) {δ : ℝ} (hδ : (S.card : ℝ) * ε ≤ δ) (hδ1 : δ < 1) :
    (∃ T ∈ ({T : G.PartialTreeEmbedding | (S : Set V) ⊆ T.vertices} : Set _), T ∈ 𝒯.support) ∧
      ENNReal.ofReal (1 - δ) ≤ ∑' T : G.PartialTreeEmbedding,
        ({T : G.PartialTreeEmbedding | (S : Set V) ⊆ T.vertices} : Set _).indicator 𝒯 T := by
  classical
  let E_good : Set G.PartialTreeEmbedding := {T | (S : Set V) ⊆ T.vertices}
  have hS_le : ∑' T, E_good.indicator 𝒯 T ≤ 1 :=
    (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe
  have hSc_le : ∑' T, E_goodᶜ.indicator 𝒯 T ≤ 1 :=
    (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe
  have hsplit : ∑' T, E_good.indicator 𝒯 T + ∑' T, E_goodᶜ.indicator 𝒯 T = 1 := by
    rw [← tsum_add, ← 𝒯.tsum_coe]
    exact tsum_congr fun T ↦ by by_cases hT : T ∈ E_good <;> simp [hT]
  have hE_not : ∀ T : G.PartialTreeEmbedding,
      E_goodᶜ.indicator 𝒯 T ≤ ∑ v ∈ S,
        ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T := fun T ↦ by
    by_cases hT : T ∈ E_goodᶜ
    · have hnot : ¬ ((S : Set V) ⊆ T.vertices) := hT
      rw [Set.not_subset] at hnot
      obtain ⟨v, hvS, hvT⟩ := hnot
      rw [Set.indicator_of_mem hT]
      calc 𝒯 T = ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T := by
            simp [hvT]
        _ ≤ ∑ v' ∈ S, ({T' : G.PartialTreeEmbedding | v' ∉ T'.vertices} :
            Set _).indicator 𝒯 T :=
            Finset.single_le_sum (f := fun v' ↦
              ({T' : G.PartialTreeEmbedding | v' ∉ T'.vertices} : Set _).indicator 𝒯 T)
              (fun _ _ ↦ bot_le) (Finset.mem_coe.mp hvS)
    · rw [Set.indicator_of_notMem hT]; exact bot_le
  have hbad_le_sum : ∑' T, E_goodᶜ.indicator 𝒯 T ≤
      ∑ v ∈ S, ∑' T, ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T :=
    (tsum_le_tsum hE_not).trans_eq (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable)
  have hv_le : ∀ v : V,
      (∑' T : G.PartialTreeEmbedding,
        ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T).toReal ≤ ε :=
    fun v ↦ by
      let A : Set G.PartialTreeEmbedding := {T | v ∈ T.vertices}
      have hA_le : ∑' T, A.indicator 𝒯 T ≤ 1 :=
        (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe
      have hAc_le : ∑' T, Aᶜ.indicator 𝒯 T ≤ 1 :=
        (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe
      have hAsplit : ∑' T, A.indicator 𝒯 T + ∑' T, Aᶜ.indicator 𝒯 T = 1 := by
        rw [← tsum_add, ← 𝒯.tsum_coe]
        exact tsum_congr fun T ↦ by by_cases hv : T ∈ A <;> simp [hv]
      have hAreal : (∑' T, A.indicator 𝒯 T).toReal + (∑' T, Aᶜ.indicator 𝒯 T).toReal = 1 := by
        rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top hA_le)
          (ne_top_of_le_ne_top ENNReal.one_ne_top hAc_le), hAsplit, ENNReal.toReal_one]
      have hc : Aᶜ = {T : G.PartialTreeEmbedding | v ∉ T.vertices} := rfl
      have hv1 := hcov v
      dsimp only [A] at hAreal
      rw [hc] at hAreal
      linarith
  have hterm_ne : ∀ v ∈ S, ∑' T : G.PartialTreeEmbedding,
      ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T ≠ ⊤ :=
    fun v _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
      ((tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe)
  have hbad_real : (∑' T, E_goodᶜ.indicator 𝒯 T).toReal ≤ δ := by
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hterm_ne) hbad_le_sum
    rw [ENNReal.toReal_sum hterm_ne] at h1
    calc (∑' T, E_goodᶜ.indicator 𝒯 T).toReal
        ≤ ∑ v ∈ S, (∑' T, ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} :
            Set _).indicator 𝒯 T).toReal := h1
      _ ≤ ∑ _v ∈ S, ε := Finset.sum_le_sum fun v _ ↦ hv_le v
      _ = (S.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ := hδ
  have hgood_real : 1 - δ ≤ (∑' T, E_good.indicator 𝒯 T).toReal := by
    have hreal : (∑' T, E_good.indicator 𝒯 T).toReal +
        (∑' T, E_goodᶜ.indicator 𝒯 T).toReal = 1 := by
      rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top hS_le)
        (ne_top_of_le_ne_top ENNReal.one_ne_top hSc_le), hsplit, ENNReal.toReal_one]
    linarith
  have hgood_enn : ENNReal.ofReal (1 - δ) ≤ ∑' T, E_good.indicator 𝒯 T := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hS_le)]
    exact ENNReal.ofReal_le_ofReal hgood_real
  have hpos : 0 < ∑' T, E_good.indicator 𝒯 T :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ1)) hgood_enn
  refine ⟨?_, hgood_enn⟩
  by_contra hnone
  push Not at hnone
  have hzero : ∑' T, E_good.indicator 𝒯 T = 0 := tsum_eq_zero_iff.mpr fun T ↦ by
    by_cases hT : T ∈ E_good
    · have hnotin : T ∉ 𝒯.support := fun hs ↦ hnone T hT hs
      simp [hT, (𝒯.apply_eq_zero_iff T).2 hnotin]
    · simp [hT]
  exact hpos.ne' hzero

end Helpers

/-! ### 1. Subflow Failure Amplification (Lemma 4.4) -/

section GammaCorrecting

private noncomputable def completeProjWalk {V : Type*} (u v : V)
    (T : (completeGraph V).PartialTreeEmbedding) : (completeGraph V).Walk u v := by
  classical
  exact if huv : u ∈ T.vertices ∧ v ∈ T.vertices then T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩
  else if h : u = v then h ▸ Walk.nil
  else (by exact h : (completeGraph V).Adj u v).toWalk

private lemma completeProjWalk_of_mem {V : Type*} {u v : V}
    {T : (completeGraph V).PartialTreeEmbedding} (hu : u ∈ T.vertices) (hv : v ∈ T.vertices) :
    completeProjWalk u v T = T.walk ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  unfold completeProjWalk
  simp [hu, hv]

private lemma filter_pmf_apply_le_two_mul {α : Type*} (μ : PMF α) (S : Set α)
    (h : ∃ a ∈ S, a ∈ μ.support) (hmass : ENNReal.ofReal (1 / 2) ≤ ∑' a, S.indicator μ a)
    (a : α) :
    μ.filter S h a ≤ 2 * μ a := by
  rw [PMF.filter_apply]
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ ∑' a', S.indicator μ a' := by
    refine le_trans ?_ hmass
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hinv : (∑' a', S.indicator μ a')⁻¹ ≤ 2 := by
    calc (∑' a', S.indicator μ a')⁻¹ ≤ (2⁻¹ : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hhalf
      _ = 2 := inv_inv 2
  calc S.indicator μ a * (∑' a', S.indicator μ a')⁻¹
      ≤ μ a * 2 := mul_le_mul' (Set.indicator_apply_le fun _ ↦ le_rfl) hinv
    _ = 2 * μ a := mul_comm _ _

private lemma gamma_correcting_edge_bound {V : Type*} [Fintype V]
    [DecidableRel (completeGraph V).Adj] {r : ℕ}
    {𝒯 : PMF ((completeGraph V).PartialTreeEmbedding)} {u v : V}
    (S_of : (Fin r → (completeGraph V).Walk u v) → Finset V)
    (hS_sub : ∀ q i x, x ∈ (q i).support → x ∈ S_of q)
    (condTree : (Fin r → (completeGraph V).Walk u v) →
      PMF ((completeGraph V).PartialTreeEmbedding))
    (hcond_le : ∀ q T, condTree q T ≤ 2 * 𝒯 T)
    (R : PMF ((completeGraph V).Walk u v))
    (hcond_supp : ∀ q, (∀ i, q i ∈ R.support) →
      ∀ T ∈ (condTree q).support, (S_of q : Set V) ⊆ T.vertices)
    (π : PMF (Option ((completeGraph V).Walk u v) × (completeGraph V).Walk u v))
    (R' : PMF (Option ((completeGraph V).Walk u v)))
    (hfst : π.map Prod.fst = R') (hsnd : π.map Prod.snd = R)
    (hπ_supp : ∀ x ∈ π.support, x.1 = some x.2 ∨ x.1 = none)
    {γ : ℝ} (hγ1 : γ < 1) (hnone : (R' none).toReal ≤ γ) (e : Sym2 V) :
    let F' := (PMF.iidPMF r π).bind fun y ↦
      match PMF.firstSomeVal (fun i ↦ (y i).1) with
      | none => PMF.pure none
      | some _ => (condTree fun i ↦ (y i).2).map (some ∘ completeProjWalk u v)
    ∑' p : (completeGraph V).Walk u v, F' (some p) * (p.edgeCount e : ℝ≥0∞) ≤
      2 * ENNReal.ofReal ((1 - γ)⁻¹) *
        ∑ f ∈ (completeGraph V).edgeFinset,
          (∑' l : (completeGraph V).Walk u v, R' (some l) * (l.edgeCount f : ℝ≥0∞)) *
            ∑' T : (completeGraph V).PartialTreeEmbedding,
              𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
  classical
  intro F'
  let stepF' : (Fin r → Option ((completeGraph V).Walk u v) × (completeGraph V).Walk u v) →
      PMF (Option ((completeGraph V).Walk u v)) := fun y ↦
    match PMF.firstSomeVal (fun i ↦ (y i).1) with
    | none => PMF.pure none
    | some _ => (condTree fun i ↦ (y i).2).map (some ∘ completeProjWalk u v)
  have hstep_edge : ∀ y ∈ (PMF.iidPMF r π).support,
      ∑' p : (completeGraph V).Walk u v, stepF' y (some p) * (p.edgeCount e : ℝ≥0∞) ≤
        match PMF.firstSomeVal (fun i ↦ (y i).1) with
        | none => 0
        | some l => 2 * ∑ f ∈ (completeGraph V).edgeFinset, (l.edgeCount f : ℝ≥0∞) *
            ∑' T : (completeGraph V).PartialTreeEmbedding,
              𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
    intro y hy
    cases hfs : PMF.firstSomeVal (fun i ↦ (y i).1) with
    | none => simp [stepF', hfs]
    | some l =>
      obtain ⟨i₀, hi₀⟩ := PMF.exists_eq_some_of_firstSomeVal_eq_some hfs
      have hy_i : ∀ i : Fin r, y i ∈ π.support := fun i ↦ by
        rw [PMF.mem_support_iff, PMF.iidPMF_apply] at hy
        exact (Finset.prod_ne_zero_iff.mp hy) i (Finset.mem_univ i)
      have hq_mem : ∀ i : Fin r, (y i).2 ∈ R.support := fun i ↦ by
        rw [← hsnd, PMF.mem_support_map_iff]
        exact ⟨y i, hy_i i, rfl⟩
      have hl_eq : l = (y i₀).2 := by
        rcases hπ_supp (y i₀) (hy_i i₀) with hsome | hno
        · exact Option.some.inj (hi₀.symm.trans hsome)
        · simp [hi₀] at hno
      have hl_sub : ∀ T ∈ (condTree fun i ↦ (y i).2).support,
          ∀ x ∈ l.support, x ∈ T.vertices := fun T hT x hx ↦
        hcond_supp (fun i ↦ (y i).2) hq_mem T hT
          (Finset.mem_coe.mpr (hS_sub (fun i ↦ (y i).2) i₀ x (hl_eq ▸ hx)))
      have hmap_e : ∑' p : (completeGraph V).Walk u v,
            ((condTree fun i ↦ (y i).2).map (some ∘ completeProjWalk u v)) (some p) *
              (p.edgeCount e : ℝ≥0∞) =
          ∑' T : (completeGraph V).PartialTreeEmbedding,
            (condTree fun i ↦ (y i).2) T * ((completeProjWalk u v T).edgeCount e : ℝ≥0∞) := by
        simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        refine tsum_congr fun T ↦ ?_
        rw [tsum_eq_single (completeProjWalk u v T)]
        · simp
        · intro p hp; simp [hp]
      have hsum_step : ∑' T : (completeGraph V).PartialTreeEmbedding,
            (condTree fun i ↦ (y i).2) T * ((completeProjWalk u v T).edgeCount e : ℝ≥0∞) ≤
          2 * ∑' T : (completeGraph V).PartialTreeEmbedding, 𝒯 T *
            ∑ f ∈ (completeGraph V).edgeFinset,
              (l.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
        calc ∑' T : (completeGraph V).PartialTreeEmbedding,
              (condTree fun i ↦ (y i).2) T * ((completeProjWalk u v T).edgeCount e : ℝ≥0∞)
            ≤ ∑' T : (completeGraph V).PartialTreeEmbedding,
                (2 * 𝒯 T) * ∑ f ∈ (completeGraph V).edgeFinset,
                  (l.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
              refine tsum_le_tsum fun T ↦ ?_
              by_cases hT : T ∈ (condTree fun i ↦ (y i).2).support
              · refine mul_le_mul' (hcond_le _ T) ?_
                have hsupp_l := hl_sub T hT
                have huT : u ∈ T.vertices := hsupp_l u l.start_mem_support
                have hvT : v ∈ T.vertices := hsupp_l v l.end_mem_support
                rw [completeProjWalk_of_mem huT hvT]
                exact_mod_cast T.edgeCount_walk_le_sum_partialWalkEdgeCount e l hsupp_l huT hvT
              · simp [((condTree fun i ↦ (y i).2).apply_eq_zero_iff T).2 hT]
          _ = 2 * ∑' T : (completeGraph V).PartialTreeEmbedding, 𝒯 T *
                ∑ f ∈ (completeGraph V).edgeFinset,
                  (l.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
              simp_rw [mul_assoc]
              exact ENNReal.tsum_mul_left
      have hswap_e : ∑' T : (completeGraph V).PartialTreeEmbedding, 𝒯 T *
            ∑ f ∈ (completeGraph V).edgeFinset,
              (l.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞) =
          ∑ f ∈ (completeGraph V).edgeFinset, (l.edgeCount f : ℝ≥0∞) *
            ∑' T : (completeGraph V).PartialTreeEmbedding,
              𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
        have hT : ∀ T : (completeGraph V).PartialTreeEmbedding,
            𝒯 T * ∑ f ∈ (completeGraph V).edgeFinset,
              (l.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞) =
            ∑ f ∈ (completeGraph V).edgeFinset, (l.edgeCount f : ℝ≥0∞) *
              (𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := fun T ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hT, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.tsum_mul_left
      dsimp only [stepF']
      rw [hfs]
      exact (hmap_e.le.trans hsum_step).trans_eq (by rw [hswap_e])
  have hmain : ∑' p : (completeGraph V).Walk u v, F' (some p) * (p.edgeCount e : ℝ≥0∞) ≤
      2 * ∑ f ∈ (completeGraph V).edgeFinset,
        (∑' l : (completeGraph V).Walk u v,
          (PMF.firstSome r R') (some l) * (l.edgeCount f : ℝ≥0∞)) *
        ∑' T : (completeGraph V).PartialTreeEmbedding,
          𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
    calc ∑' p : (completeGraph V).Walk u v, F' (some p) * (p.edgeCount e : ℝ≥0∞)
        = ∑' p : (completeGraph V).Walk u v,
            ∑' y : Fin r → Option ((completeGraph V).Walk u v) × (completeGraph V).Walk u v,
              PMF.iidPMF r π y * (stepF' y (some p) * (p.edgeCount e : ℝ≥0∞)) := by
          refine tsum_congr fun p ↦ ?_
          rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun y ↦ mul_assoc _ _ _
      _ = ∑' y : Fin r → Option ((completeGraph V).Walk u v) × (completeGraph V).Walk u v,
            PMF.iidPMF r π y * ∑' p : (completeGraph V).Walk u v,
              stepF' y (some p) * (p.edgeCount e : ℝ≥0∞) := by
          rw [tsum_comm]
          exact tsum_congr fun y ↦ ENNReal.tsum_mul_left
      _ ≤ ∑' y : Fin r → Option ((completeGraph V).Walk u v) × (completeGraph V).Walk u v,
            PMF.iidPMF r π y *
              match PMF.firstSomeVal (fun i ↦ (y i).1) with
              | none => 0
              | some l => 2 * ∑ f ∈ (completeGraph V).edgeFinset, (l.edgeCount f : ℝ≥0∞) *
                  ∑' T : (completeGraph V).PartialTreeEmbedding,
                    𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
          refine tsum_le_tsum fun y ↦ ?_
          by_cases hy : y ∈ (PMF.iidPMF r π).support
          · exact mul_le_mul_of_nonneg_left (hstep_edge y hy) bot_le
          · simp [((PMF.iidPMF r π).apply_eq_zero_iff y).2 hy]
      _ = ∑' l_opt : Option ((completeGraph V).Walk u v),
            PMF.firstSome r R' l_opt *
              match l_opt with
              | none => 0
              | some l => 2 * ∑ f ∈ (completeGraph V).edgeFinset, (l.edgeCount f : ℝ≥0∞) *
                  ∑' T : (completeGraph V).PartialTreeEmbedding,
                    𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
          have hlaw : (PMF.iidPMF r π).map (fun y ↦ PMF.firstSomeVal (fun i ↦ (y i).1)) =
              PMF.firstSome r R' := by
            have hcomp : (fun y : Fin r → Option ((completeGraph V).Walk u v) ×
                  (completeGraph V).Walk u v ↦ PMF.firstSomeVal (fun i ↦ (y i).1)) =
                PMF.firstSomeVal ∘ (fun y i ↦ (y i).1) := rfl
            rw [hcomp, ← PMF.map_comp, map_comp_iidPMF r π Prod.fst, hfst, PMF.firstSome_def]
          rw [← hlaw]
          let g : Option ((completeGraph V).Walk u v) → ℝ≥0∞ := fun l_opt ↦
            match l_opt with
            | none => 0
            | some l => 2 * ∑ f ∈ (completeGraph V).edgeFinset, (l.edgeCount f : ℝ≥0∞) *
                ∑' T : (completeGraph V).PartialTreeEmbedding,
                  𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)
          change (∑' y, PMF.iidPMF r π y * g (PMF.firstSomeVal (fun i ↦ (y i).1))) =
            ∑' l_opt, ((PMF.iidPMF r π).map (fun y ↦ PMF.firstSomeVal (fun i ↦ (y i).1))) l_opt *
              g l_opt
          simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          refine tsum_congr fun y ↦ ?_
          rw [tsum_eq_single (PMF.firstSomeVal fun i ↦ (y i).1)]
          · simp
          · intro b hb; simp [hb]
      _ = 2 * ∑ f ∈ (completeGraph V).edgeFinset,
            (∑' l : (completeGraph V).Walk u v,
              PMF.firstSome r R' (some l) * (l.edgeCount f : ℝ≥0∞)) *
            ∑' T : (completeGraph V).PartialTreeEmbedding,
              𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
          rw [← tsum_comp_eq_tsum_of_equiv
              (Equiv.optionEquivSumPUnit.{0} ((completeGraph V).Walk u v)).symm,
            Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
          simp only [tsum_fintype, Fintype.sum_unique,
            Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, mul_zero,
            add_zero]
          have hl_rw : ∀ l : (completeGraph V).Walk u v,
              PMF.firstSome r R' (some l) *
                (2 * ∑ f ∈ (completeGraph V).edgeFinset, (l.edgeCount f : ℝ≥0∞) *
                  ∑' T : (completeGraph V).PartialTreeEmbedding,
                    𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) =
              ∑ f ∈ (completeGraph V).edgeFinset,
                2 * ((PMF.firstSome r R' (some l) * (l.edgeCount f : ℝ≥0∞)) *
                  ∑' T : (completeGraph V).PartialTreeEmbedding,
                    𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := fun l ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hl_rw, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hfs_le : ∀ l : (completeGraph V).Walk u v,
      PMF.firstSome r R' (some l) ≤ ENNReal.ofReal ((1 - γ)⁻¹) * R' (some l) := fun l ↦ by
    have hreal := PMF.toReal_firstSome_some_le hnone hγ1 r l
    rw [← ENNReal.ofReal_toReal ((PMF.firstSome r R').apply_ne_top (some l)),
      ← ENNReal.ofReal_toReal (R'.apply_ne_top (some l)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hγ1).le)]
    exact ENNReal.ofReal_le_ofReal hreal
  refine hmain.trans ?_
  calc 2 * ∑ f ∈ (completeGraph V).edgeFinset,
        (∑' l : (completeGraph V).Walk u v,
          PMF.firstSome r R' (some l) * (l.edgeCount f : ℝ≥0∞)) *
        ∑' T : (completeGraph V).PartialTreeEmbedding,
          𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)
      ≤ 2 * ∑ f ∈ (completeGraph V).edgeFinset,
          (ENNReal.ofReal ((1 - γ)⁻¹) *
            ∑' l : (completeGraph V).Walk u v, R' (some l) * (l.edgeCount f : ℝ≥0∞)) *
          ∑' T : (completeGraph V).PartialTreeEmbedding,
            𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦
          mul_le_mul_of_nonneg_right ?_ bot_le) bot_le
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun l ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfs_le l) bot_le
    _ = 2 * ENNReal.ofReal ((1 - γ)⁻¹) * ∑ f ∈ (completeGraph V).edgeFinset,
          (∑' l : (completeGraph V).Walk u v, R' (some l) * (l.edgeCount f : ℝ≥0∞)) *
          ∑' T : (completeGraph V).PartialTreeEmbedding,
            𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Lemma 4.4**: for any polynomial weight-bound exponent `C`,
there exist universal constants `c_hop, c_cong ≥ 1` such that for any finite nonempty complete
graph `(completeGraph V, c)` with `C`-polynomially bounded capacities, any `h ≥ 1`, any `r ≥ 2`,
and any $h$-hop $\gamma$-subflow routing `R` with `γ < 1`, hop stretch `β`, and congestion
approximation `α`, there exists an $h$-hop `(γ ^ r)`-subflow routing `F` with hop stretch
`c_hop * r * β * (Real.log (|V| + 2)) ^ 3` and congestion approximation
`c_cong * (α / (1 - γ)) * Real.log (|V| + 2) * Real.log (r * h * β * Real.log (|V| + 2))`. -/
theorem exists_pow_subflowRouting_of_subflowRouting (C : ℝ) :
    ∃ c_hop c_cong : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_cong ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] {c : Sym2 V → ℝ},
        (completeGraph V).HasPolyBoundedWeights C c →
        ∀ {h : ℕ}, 1 ≤ h → ∀ {γ β α : ℝ}, γ < 1 →
          ∀ {R : (completeGraph V).HopRoutingScheme},
            IsHopSubflowRouting (completeGraph V) c h γ β α R →
            ∀ {r : ℕ}, 2 ≤ r →
              ∃ F : (completeGraph V).HopRoutingScheme,
                IsHopSubflowRouting (completeGraph V) c h (γ ^ r)
                  (c_hop * (r : ℝ) * β * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3)
                  (c_cong * (α / (1 - γ)) * Real.log ((Fintype.card V : ℝ) + 2) *
                    Real.log ((r : ℝ) * (h : ℝ) * β * Real.log ((Fintype.card V : ℝ) + 2)))
                  F := by
  obtain ⟨c_dil, c_cong1, hc_dil, hc_cong1, hD1⟩ := exists_d1Router C
  refine ⟨2 * c_dil, 4 * c_cong1, by linarith, by linarith, ?_⟩
  intro V _ _ c hw h hh γ β α hγ1 R hR r hr
  classical
  have hc : ∀ e ∈ (completeGraph V).edgeSet, 0 < c e := fun _ he ↦ hw.pos he
  have hγ0 : 0 ≤ γ := hR.1
  have hβ : 1 ≤ β := hR.2.1
  have hα : 1 ≤ α := hR.2.2.1
  have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlogN : 1 < Real.log ((Fintype.card V : ℝ) + 2) := one_lt_log_card_add_two
  let logN := Real.log ((Fintype.card V : ℝ) + 2)
  let B_hop := β * (h : ℝ)
  have hB_hop : 1 ≤ B_hop := one_le_mul_of_one_le_of_one_le hβ hh_real
  let ε : ℝ := 1 / (2 * (r : ℝ) * B_hop)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 3 := by
    calc ε = (2 * (r : ℝ) * B_hop)⁻¹ := one_div _
      _ < 3⁻¹ := inv_strictAnti₀ (by positivity) (by nlinarith)
      _ = 1 / 3 := (one_div 3).symm
  obtain ⟨𝒯, h𝒯⟩ := hD1 hw hε_pos hε_lt
  have hdil_eq : c_dil * logN ^ 3 / ε =
      (2 * c_dil * (r : ℝ) * β * logN ^ 3) * (h : ℝ) := by
    dsimp only [ε, B_hop]; field_simp
  have hlog_bd : Real.log (logN / ε) ≤ 2 * Real.log ((r : ℝ) * (h : ℝ) * β * logN) := by
    have harg : logN / ε = 2 * ((r : ℝ) * (h : ℝ) * β * logN) := by
      dsimp only [ε, B_hop]; field_simp
    have hprod_ge : 2 ≤ (r : ℝ) * (h : ℝ) * β * logN := by
      calc (2 : ℝ) = 2 * 1 * 1 * 1 := by ring
        _ ≤ (r : ℝ) * (h : ℝ) * β * logN := by gcongr
    have hlog_ge : Real.log 2 ≤ Real.log ((r : ℝ) * (h : ℝ) * β * logN) :=
      Real.log_le_log (by norm_num) hprod_ge
    rw [harg, Real.log_mul (by norm_num) (by positivity)]
    linarith
  let α_𝒯 : ℝ := c_cong1 * logN * Real.log (logN / ε)
  have hα_𝒯_le : α_𝒯 ≤ 2 * c_cong1 * logN * Real.log ((r : ℝ) * (h : ℝ) * β * logN) := by
    dsimp only [α_𝒯]
    calc c_cong1 * logN * Real.log (logN / ε)
        ≤ c_cong1 * logN * (2 * Real.log ((r : ℝ) * (h : ℝ) * β * logN)) := by gcongr
      _ = 2 * c_cong1 * logN * Real.log ((r : ℝ) * (h : ℝ) * β * logN) := by ring
  let S_of : ∀ {u v : V}, (Fin r → (completeGraph V).Walk u v) → Finset V :=
    fun q ↦ Finset.univ.biUnion fun i ↦ (q i).support.toFinset
  have hS_sub : ∀ {u v : V} (q : Fin r → (completeGraph V).Walk u v) (i : Fin r) (x : V),
      x ∈ (q i).support → x ∈ S_of q := fun q i x hx ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hx⟩
  have hS_witness : ∀ {u v : V} (q : Fin r → (completeGraph V).Walk u v),
      (∀ i, ((q i).length : ℝ) ≤ B_hop) →
        (∃ T ∈ ({T : (completeGraph V).PartialTreeEmbedding |
            (S_of q : Set V) ⊆ T.vertices} : Set _), T ∈ 𝒯.support) ∧
        ENNReal.ofReal (1 / 2) ≤ ∑' T : (completeGraph V).PartialTreeEmbedding,
          ({T : (completeGraph V).PartialTreeEmbedding |
            (S_of q : Set V) ⊆ T.vertices} : Set _).indicator 𝒯 T := by
    intro u v q hq
    have hcard : ((S_of q).card : ℝ) * ε ≤ 1 / 2 := by
      have hc1 := card_biUnion_walk_support_le hr hB_hop q hq
      calc ((S_of q).card : ℝ) * ε ≤ ((r : ℝ) * B_hop) * (1 / (2 * (r : ℝ) * B_hop)) :=
            mul_le_mul_of_nonneg_right hc1 hε_pos.le
        _ = 1 / 2 := by field_simp
    have hres := pmf_tsum_indicator_subset_ge 𝒯 h𝒯.prob_mem_vertices_ge (S_of q) hcard (by norm_num)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hres
  let condTree : ∀ {u v : V}, (Fin r → (completeGraph V).Walk u v) →
      PMF ((completeGraph V).PartialTreeEmbedding) := fun {u v} q ↦
    if hq : ∀ i, ((q i).length : ℝ) ≤ B_hop then
      𝒯.filter {T | (S_of q : Set V) ⊆ T.vertices} (hS_witness q hq).1
    else 𝒯
  have hcond_le : ∀ {u v : V} (q : Fin r → (completeGraph V).Walk u v)
      (T : (completeGraph V).PartialTreeEmbedding), condTree q T ≤ 2 * 𝒯 T := by
    intro u v q T
    dsimp only [condTree]
    split_ifs with hq
    · exact filter_pmf_apply_le_two_mul 𝒯 {T | (S_of q : Set V) ⊆ T.vertices}
        (hS_witness q hq).1 (hS_witness q hq).2 T
    · exact le_mul_of_one_le_left' (by norm_num)
  have hcond_supp : ∀ {u v : V} (q : Fin r → (completeGraph V).Walk u v),
      (∀ i, q i ∈ (R u v).support) →
        ∀ T ∈ (condTree q).support, (S_of q : Set V) ⊆ T.vertices := by
    intro u v q hq_mem T hT
    have hq_len : ∀ i, ((q i).length : ℝ) ≤ B_hop := fun i ↦
      hR.walk_length_le_of_completeGraph hh u v (hq_mem i)
    dsimp only [condTree] at hT
    split_ifs at hT
    rw [PMF.support_filter, Set.mem_inter_iff] at hT
    exact hT.1
  let F : (completeGraph V).HopRoutingScheme := fun u v ↦
    (PMF.iidPMF r (R u v)).bind fun q ↦ (condTree q).map (completeProjWalk u v)
  have hF_len : ∀ s t : V, (completeGraph V).edist s t ≤ h →
      ∀ p ∈ (F s t).support,
        (p.length : ℝ) ≤ (2 * c_dil * (r : ℝ) * β * logN ^ 3) * (h : ℝ) := by
    intro s t _ p hp
    rw [PMF.mem_support_bind_iff] at hp
    obtain ⟨q, hq_supp, hp_map⟩ := hp
    rw [PMF.mem_support_map_iff] at hp_map
    obtain ⟨T, hT_cond, rfl⟩ := hp_map
    have hq_mem : ∀ i, q i ∈ (R s t).support := fun i ↦ by
      rw [PMF.mem_support_iff, PMF.iidPMF_apply] at hq_supp
      exact (R s t).mem_support_iff (q i) |>.mpr
        ((Finset.prod_ne_zero_iff.mp hq_supp) i (Finset.mem_univ i))
    have hq_len : ∀ i, ((q i).length : ℝ) ≤ B_hop := fun i ↦
      hR.walk_length_le_of_completeGraph hh s t (hq_mem i)
    have hST : (S_of q : Set V) ⊆ T.vertices := hcond_supp q hq_mem T hT_cond
    have hT_supp : T ∈ 𝒯.support := by
      dsimp only [condTree] at hT_cond
      split_ifs at hT_cond
      rw [PMF.support_filter, Set.mem_inter_iff] at hT_cond
      exact hT_cond.2
    have hsT : s ∈ T.vertices :=
      hST (Finset.mem_coe.mpr (hS_sub q ⟨0, by omega⟩ s (q ⟨0, by omega⟩).start_mem_support))
    have htT : t ∈ T.vertices :=
      hST (Finset.mem_coe.mpr (hS_sub q ⟨0, by omega⟩ t (q ⟨0, by omega⟩).end_mem_support))
    rw [completeProjWalk_of_mem hsT htT]
    exact (h𝒯.walk_length_le hT_supp ⟨s, hsT⟩ ⟨t, htT⟩).trans_eq hdil_eq
  have hF_hop_ge : 1 ≤ 2 * c_dil * (r : ℝ) * β * logN ^ 3 := by
    have hpow : 1 ≤ logN ^ 3 := one_le_pow₀ hlogN.le
    calc (1 : ℝ) ≤ 2 * 1 * 2 * 1 * 1 := by norm_num
      _ ≤ 2 * c_dil * (r : ℝ) * β * logN ^ 3 := by gcongr
  have hF_cong_ge : 1 ≤ 4 * c_cong1 * (α / (1 - γ)) * logN *
      Real.log ((r : ℝ) * (h : ℝ) * β * logN) := by
    have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
    have hfrac : 1 ≤ α / (1 - γ) := by rw [le_div_iff₀ h1g]; linarith
    have hlog2_pos : 1 / 2 < Real.log ((r : ℝ) * (h : ℝ) * β * logN) := by
      have hprod : 2 ≤ (r : ℝ) * (h : ℝ) * β * logN := by
        calc (2 : ℝ) = 2 * 1 * 1 * 1 := by ring
          _ ≤ (r : ℝ) * (h : ℝ) * β * logN := by gcongr
      exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hprod)
    have h1 : 1 ≤ 4 * c_cong1 * (α / (1 - γ)) * logN * (1 / 2) := by
      calc (1 : ℝ) ≤ 4 * 1 * 1 * 1 * (1 / 2) := by norm_num
        _ ≤ 4 * c_cong1 * (α / (1 - γ)) * logN * (1 / 2) := by gcongr
    have h2 : 0 ≤ 4 * c_cong1 * (α / (1 - γ)) * logN := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hlog2_pos.le h2)
  refine ⟨F, pow_nonneg hγ0 r, hF_hop_ge, hF_cong_ge, hF_len, fun D hD ↦ ?_⟩
  obtain ⟨R', hR'_sub, hR'_cong⟩ := hR.2.2.2.2 D hD
  let π : ∀ u v : V, PMF (Option ((completeGraph V).Walk u v) × (completeGraph V).Walk u v) :=
    fun u v ↦ PMF.subdistributionCoupling (R' u v) (R u v)
      (fun p ↦ (hR'_sub u v).apply_some_le_ennreal p)
  let stepF' : ∀ u v : V,
      (Fin r → Option ((completeGraph V).Walk u v) × (completeGraph V).Walk u v) →
        PMF (Option ((completeGraph V).Walk u v)) := fun u v y ↦
    match PMF.firstSomeVal (fun i ↦ (y i).1) with
    | none => PMF.pure none
    | some _ => (condTree fun i ↦ (y i).2).map (some ∘ completeProjWalk u v)
  let F' : ∀ u v : V, PMF (Option ((completeGraph V).Walk u v)) := fun u v ↦
    (PMF.iidPMF r (π u v)).bind (stepF' u v)
  refine ⟨F', fun u v ↦ ?_, ?_⟩
  · rw [PMF.isSubdistribution_iff_ennreal]
    refine ⟨fun p ↦ ?_, ?_⟩
    · have hpt_le : ∀ y : Fin r → Option ((completeGraph V).Walk u v) × (completeGraph V).Walk u v,
          stepF' u v y (some p) ≤ ((condTree fun i ↦ (y i).2).map (completeProjWalk u v)) p := by
        intro y
        dsimp only [stepF']
        cases hfs : PMF.firstSomeVal (fun i ↦ (y i).1) with
        | none => simp
        | some _ =>
          rw [PMF.map_apply, PMF.map_apply]
          refine le_of_eq (tsum_congr fun T ↦ ?_)
          simp [Function.comp_apply]
      calc F' u v (some p)
          = ∑' y, PMF.iidPMF r (π u v) y * stepF' u v y (some p) := PMF.bind_apply _ _ _
        _ ≤ ∑' y, PMF.iidPMF r (π u v) y *
              ((condTree fun i ↦ (y i).2).map (completeProjWalk u v)) p :=
            tsum_le_tsum fun y ↦ mul_le_mul_of_nonneg_left (hpt_le y) bot_le
        _ = ((PMF.iidPMF r (π u v)).map (fun y i ↦ (y i).2)).bind
              (fun q ↦ (condTree q).map (completeProjWalk u v)) p := by
            rw [PMF.bind_apply]
            have hleft : ∀ q, (((PMF.iidPMF r (π u v)).map (fun y i ↦ (y i).2)) q *
                  ((condTree q).map (completeProjWalk u v)) p) =
                ∑' y, if q = (fun i ↦ (y i).2) then
                  PMF.iidPMF r (π u v) y *
                    ((condTree fun i ↦ (y i).2).map (completeProjWalk u v)) p
                else 0 := fun q ↦ by
              rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
              refine tsum_congr fun y ↦ ?_
              split_ifs with hq
              · subst hq; rfl
              · simp
            simp_rw [hleft]
            rw [tsum_comm]
            refine (tsum_congr fun y ↦ ?_).symm
            rw [tsum_eq_single (fun i ↦ (y i).2)]
            · simp
            · intro q hq; simp [hq]
        _ = F u v p := by
            rw [map_comp_iidPMF r (π u v) Prod.snd, PMF.map_snd_subdistributionCoupling]
    · have hnone_eq : F' u v none = (PMF.firstSome r (R' u v)) none := by
        have hlaw : (PMF.iidPMF r (π u v)).map (fun y ↦ PMF.firstSomeVal (fun i ↦ (y i).1)) =
            PMF.firstSome r (R' u v) := by
          have hcomp : (fun y : Fin r → Option ((completeGraph V).Walk u v) ×
                (completeGraph V).Walk u v ↦ PMF.firstSomeVal (fun i ↦ (y i).1)) =
              PMF.firstSomeVal ∘ (fun y i ↦ (y i).1) := rfl
          rw [hcomp, ← PMF.map_comp, map_comp_iidPMF r (π u v) Prod.fst,
            PMF.map_fst_subdistributionCoupling, PMF.firstSome_def]
        rw [← hlaw, PMF.map_apply]
        dsimp only [F']
        rw [PMF.bind_apply]
        refine tsum_congr fun y ↦ ?_
        dsimp only [stepF']
        cases hfs : PMF.firstSomeVal (fun i ↦ (y i).1) with
        | none => simp
        | some _ =>
          have hnone0 :
              ((condTree fun i ↦ (y i).2).map (some ∘ completeProjWalk u v)) none = 0 := by
            rw [PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun _ ↦ by simp
          simp [hnone0]
      rw [hnone_eq]
      exact PMF.toReal_firstSome_none_le (hR'_sub u v).apply_none_le r
  · rw [hopCongestionENN_le_iff hc]
    intro e he
    have hR'_edge : ∀ f ∈ (completeGraph V).edgeSet,
        subflowFlowENN (completeGraph V) D R' f ≤
          ENNReal.ofReal α * optHopCongestion (completeGraph V) c h D * ENNReal.ofReal (c f) :=
      fun f hf ↦ by simpa [mul_assoc] using (hopCongestionENN_le_iff hc).mp hR'_cong f hf
    have hedge_F' : subflowFlowENN (completeGraph V) D F' e ≤
        2 * ENNReal.ofReal ((1 - γ)⁻¹) *
          ∑ f ∈ (completeGraph V).edgeFinset,
            subflowFlowENN (completeGraph V) D R' f *
              ∑' T : (completeGraph V).PartialTreeEmbedding,
                𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
      have hpair_bd : ∀ u v : V,
          ENNReal.ofReal (D u v) *
              ∑' p : (completeGraph V).Walk u v, F' u v (some p) * (p.edgeCount e : ℝ≥0∞) ≤
            2 * ENNReal.ofReal ((1 - γ)⁻¹) * ∑ f ∈ (completeGraph V).edgeFinset,
              (ENNReal.ofReal (D u v) *
                ∑' l : (completeGraph V).Walk u v, R' u v (some l) * (l.edgeCount f : ℝ≥0∞)) *
              ∑' T : (completeGraph V).PartialTreeEmbedding,
                𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := fun u v ↦ by
        have hbase := gamma_correcting_edge_bound S_of hS_sub condTree hcond_le (R u v)
          hcond_supp (π u v) (R' u v) (PMF.map_fst_subdistributionCoupling _ _ _)
          (PMF.map_snd_subdistributionCoupling _ _ _)
          (fun _ hp ↦ PMF.mem_support_subdistributionCoupling _ hp) hγ1
          (hR'_sub u v).apply_none_le e
        calc ENNReal.ofReal (D u v) *
              ∑' p : (completeGraph V).Walk u v, F' u v (some p) * (p.edgeCount e : ℝ≥0∞)
            ≤ ENNReal.ofReal (D u v) *
                (2 * ENNReal.ofReal ((1 - γ)⁻¹) * ∑ f ∈ (completeGraph V).edgeFinset,
                  (∑' l : (completeGraph V).Walk u v,
                    R' u v (some l) * (l.edgeCount f : ℝ≥0∞)) *
                  ∑' T : (completeGraph V).PartialTreeEmbedding,
                    𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) :=
              mul_le_mul_of_nonneg_left hbase bot_le
          _ = 2 * ENNReal.ofReal ((1 - γ)⁻¹) * ∑ f ∈ (completeGraph V).edgeFinset,
                (ENNReal.ofReal (D u v) *
                  ∑' l : (completeGraph V).Walk u v, R' u v (some l) * (l.edgeCount f : ℝ≥0∞)) *
                ∑' T : (completeGraph V).PartialTreeEmbedding,
                  𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [subflowFlowENN_def]
      calc ∑ u : V, ∑ v : V, ENNReal.ofReal (D u v) *
              ∑' p : (completeGraph V).Walk u v, F' u v (some p) * (p.edgeCount e : ℝ≥0∞)
          ≤ ∑ u : V, ∑ v : V,
              2 * ENNReal.ofReal ((1 - γ)⁻¹) * ∑ f ∈ (completeGraph V).edgeFinset,
                (ENNReal.ofReal (D u v) *
                  ∑' l : (completeGraph V).Walk u v, R' u v (some l) * (l.edgeCount f : ℝ≥0∞)) *
                ∑' T : (completeGraph V).PartialTreeEmbedding,
                  𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair_bd u v
        _ = 2 * ENNReal.ofReal ((1 - γ)⁻¹) * ∑ f ∈ (completeGraph V).edgeFinset,
              subflowFlowENN (completeGraph V) D R' f *
              ∑' T : (completeGraph V).PartialTreeEmbedding,
                𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
            simp_rw [← Finset.mul_sum]
            refine congrArg (2 * ENNReal.ofReal ((1 - γ)⁻¹) * ·) ?_
            have hswap : ∀ u : V,
                (∑ v : V, ∑ f ∈ (completeGraph V).edgeFinset,
                  (ENNReal.ofReal (D u v) *
                    ∑' l : (completeGraph V).Walk u v, R' u v (some l) * (l.edgeCount f : ℝ≥0∞)) *
                  ∑' T : (completeGraph V).PartialTreeEmbedding,
                    𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) =
                ∑ f ∈ (completeGraph V).edgeFinset, ∑ v : V,
                  (ENNReal.ofReal (D u v) *
                    ∑' l : (completeGraph V).Walk u v, R' u v (some l) * (l.edgeCount f : ℝ≥0∞)) *
                  ∑' T : (completeGraph V).PartialTreeEmbedding,
                    𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := fun _ ↦ Finset.sum_comm
            simp_rw [hswap]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [subflowFlowENN_def, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have hconst_le : 2 * ENNReal.ofReal ((1 - γ)⁻¹) * ENNReal.ofReal α * ENNReal.ofReal α_𝒯 ≤
        ENNReal.ofReal (4 * c_cong1 * (α / (1 - γ)) * logN *
          Real.log ((r : ℝ) * (h : ℝ) * β * logN)) := by
      have hα_𝒯_nn : 0 ≤ α_𝒯 := mul_nonneg (mul_nonneg (by positivity) (by linarith))
        (Real.log_nonneg (by
          dsimp only [ε, B_hop]
          have h1 : 1 ≤ logN := hlogN.le
          have h2 : 1 ≤ 2 * (r : ℝ) * (β * (h : ℝ)) := by nlinarith
          calc 1 = 1 * 1 := (mul_one 1).symm
            _ ≤ logN * (2 * (r : ℝ) * (β * (h : ℝ))) := mul_le_mul h1 h2 zero_le_one (by positivity)
            _ = logN / (1 / (2 * (r : ℝ) * (β * (h : ℝ)))) := by field_simp))
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_pos.mpr hγ1).le)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num)
          (inv_nonneg.mpr (sub_pos.mpr hγ1).le)) (by linarith))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv_eq : 2 * (1 - γ)⁻¹ * α * α_𝒯 = 2 * α_𝒯 * (α / (1 - γ)) := by
        rw [div_eq_mul_inv]; ring
      rw [hdiv_eq]
      calc 2 * α_𝒯 * (α / (1 - γ))
          ≤ 2 * (2 * c_cong1 * logN * Real.log ((r : ℝ) * (h : ℝ) * β * logN)) *
              (α / (1 - γ)) := by
            gcongr
        _ = 4 * c_cong1 * (α / (1 - γ)) * logN * Real.log ((r : ℝ) * (h : ℝ) * β * logN) := by
            ring
    calc subflowFlowENN (completeGraph V) D F' e
        ≤ 2 * ENNReal.ofReal ((1 - γ)⁻¹) * ∑ f ∈ (completeGraph V).edgeFinset,
            (ENNReal.ofReal α * optHopCongestion (completeGraph V) c h D * ENNReal.ofReal (c f)) *
              ∑' T : (completeGraph V).PartialTreeEmbedding,
                𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
          refine hedge_F'.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f hf ↦
            mul_le_mul_of_nonneg_right (hR'_edge f (mem_edgeFinset.mp hf)) bot_le) bot_le)
      _ = (2 * ENNReal.ofReal ((1 - γ)⁻¹) * ENNReal.ofReal α *
            optHopCongestion (completeGraph V) c h D) *
            ∑ f ∈ (completeGraph V).edgeFinset, ENNReal.ofReal (c f) *
              ∑' T : (completeGraph V).PartialTreeEmbedding,
                𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 * ENNReal.ofReal ((1 - γ)⁻¹) * ENNReal.ofReal α *
            optHopCongestion (completeGraph V) c h D) *
            (ENNReal.ofReal α_𝒯 * ENNReal.ofReal (c e)) := by
          gcongr
          exact h𝒯.sum_edgeFinset_partialWalkEdgeCount_le he
      _ = (2 * ENNReal.ofReal ((1 - γ)⁻¹) * ENNReal.ofReal α * ENNReal.ofReal α_𝒯) *
            optHopCongestion (completeGraph V) c h D * ENNReal.ofReal (c e) := by ring
      _ ≤ (ENNReal.ofReal (4 * c_cong1 * (α / (1 - γ)) * logN *
            Real.log ((r : ℝ) * (h : ℝ) * β * logN)) *
            optHopCongestion (completeGraph V) c h D) * ENNReal.ofReal (c e) := by
          gcongr

end GammaCorrecting

/-! ### 2. Inverse-Polynomial Subflow Routings (Corollary 4.5) -/

section InvPolySubflow

/-- **Corollary 4.5**: for any polynomial weight-bound
exponent `C` and target failure exponent `r ≥ 0`, there exist universal constants
`c_hop, c_cong ≥ 1` such that every finite nonempty complete graph `(completeGraph V, c)` with
`C`-polynomially bounded capacities and every hop budget `h ≥ 1` admits an $h$-hop
`(Fintype.card V : ℝ) ^ (-r)`-subflow routing `R` with hop stretch
`c_hop * (Real.log (|V| + 2)) ^ 7` and congestion approximation
`c_cong * (Real.log (|V| + 2)) ^ 2 * (Real.log (h * Real.log (|V| + 2))) ^ 2`. -/
theorem exists_inv_poly_subflowRouting (C r : ℝ) (hr : 0 ≤ r) :
    ∃ c_hop c_cong : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_cong ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] {c : Sym2 V → ℝ},
        (completeGraph V).HasPolyBoundedWeights C c →
        ∀ {h : ℕ}, 1 ≤ h →
          ∃ R : (completeGraph V).HopRoutingScheme,
            IsHopSubflowRouting (completeGraph V) c h
              ((Fintype.card V : ℝ) ^ (-r))
              (c_hop * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 7)
              (c_cong * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
                (Real.log ((h : ℝ) * Real.log ((Fintype.card V : ℝ) + 2))) ^ 2)
              R := by
  obtain ⟨c_dil, c_cong1, hc_dil, hc_cong1, hD1⟩ := exists_d1Router C
  obtain ⟨c_hop2, c_cong2, hc_hop2, hc_cong2, hCorr⟩ :=
    exists_pow_subflowRouting_of_subflowRouting C
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_r : ℝ := 3 + r / Real.log 2
  have hK_r : 3 ≤ K_r := by
    have hdiv : 0 ≤ r / Real.log 2 := div_nonneg hr hlog2_pos.le
    linarith
  let L₀ : ℝ := Real.log (Real.log 3)
  have hlog3 : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hL0_pos : 0 < L₀ := Real.log_pos hlog3
  let A₁ : ℝ := Real.log 4 / L₀ + 1
  have hA1 : 1 ≤ A₁ := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hdiv : 0 ≤ Real.log 4 / L₀ := div_nonneg hlog4 hL0_pos.le
    linarith
  let A₂ : ℝ := Real.log (4 * K_r * c_dil) / L₀ + 5
  have h4Kd : 1 ≤ 4 * K_r * c_dil := by nlinarith
  have hA2 : 5 ≤ A₂ := by
    have hdiv : 0 ≤ Real.log (4 * K_r * c_dil) / L₀ :=
      div_nonneg (Real.log_nonneg h4Kd) hL0_pos.le
    linarith
  let c_hop_final : ℝ := 4 * c_hop2 * K_r * c_dil
  let c_cong_final : ℝ := 2 * c_cong2 * c_cong1 * A₁ * A₂
  have hc_hop_ge : 1 ≤ c_hop_final := by dsimp only [c_hop_final]; nlinarith
  have hc_cong_ge : 1 ≤ c_cong_final := by
    calc (1 : ℝ) ≤ 2 * 1 * 1 * 1 * 5 := by norm_num
      _ ≤ 2 * c_cong2 * c_cong1 * A₁ * A₂ := by gcongr
  refine ⟨c_hop_final, c_cong_final, hc_hop_ge, hc_cong_ge, ?_⟩
  intro V _ _ c hw h hh
  have hc : ∀ e ∈ (completeGraph V).edgeSet, 0 < c e := fun _ he ↦ hw.pos he
  have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlogN : 1 < Real.log ((Fintype.card V : ℝ) + 2) := one_lt_log_card_add_two
  let logN := Real.log ((Fintype.card V : ℝ) + 2)
  have hlog_hl_ge : L₀ ≤ Real.log ((h : ℝ) * logN) := by
    refine Real.log_le_log (zero_lt_one.trans hlog3) ?_
    have h3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) + 2 := by linarith
    have hl3 : Real.log 3 ≤ logN := Real.log_le_log (by norm_num) h3
    calc Real.log 3 ≤ logN := hl3
      _ ≤ (h : ℝ) * logN := le_mul_of_one_le_left (by positivity) hh_real
  have hlog_hl_pos : 0 < Real.log ((h : ℝ) * logN) := hL0_pos.trans_le hlog_hl_ge
  let ε₁ : ℝ := 1 / (4 * (h : ℝ))
  have hε1_pos : 0 < ε₁ := by positivity
  have hε1_lt : ε₁ < 1 / 3 := by
    calc ε₁ = (4 * (h : ℝ))⁻¹ := one_div _
      _ < 3⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
      _ = 1 / 3 := (one_div 3).symm
  obtain ⟨𝒯₁, h𝒯₁⟩ := hD1 hw hε1_pos hε1_lt
  let β₁ : ℝ := 4 * c_dil * logN ^ 3
  let α₁ : ℝ := c_cong1 * logN * Real.log (logN / ε₁)
  have hdil₁ : c_dil * logN ^ 3 / ε₁ = β₁ * (h : ℝ) := by
    dsimp only [β₁, ε₁]; field_simp
  have hβ₁ : 1 ≤ β₁ := by
    have hpow : 1 ≤ logN ^ 3 := one_le_pow₀ hlogN.le
    dsimp only [β₁]; nlinarith
  have h𝒯₁' : IsD1Router (completeGraph V) c (β₁ * (h : ℝ)) ε₁ α₁ 𝒯₁ := hdil₁ ▸ h𝒯₁
  obtain ⟨R₁, hR₁⟩ := exists_half_subflowRouting_of_isD1Router hc hh hβ₁ le_rfl h𝒯₁'
  let r_rep : ℕ := max 2 ⌈r * Real.log (Fintype.card V : ℝ) / Real.log 2⌉₊
  have hr_rep_ge2 : 2 ≤ r_rep := le_max_left _ _
  obtain ⟨F, hF⟩ := hCorr hw hh (by norm_num : (1 / 2 : ℝ) < 1) hR₁ hr_rep_ge2
  have hγ_le : (1 / 2 : ℝ) ^ r_rep ≤ (Fintype.card V : ℝ) ^ (-r) := by
    by_cases hcard1 : Fintype.card V = 1
    · rw [hcard1, Nat.cast_one, Real.one_rpow]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · have hcard2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (by have := Fintype.card_pos (α := V); omega : 2 ≤ Fintype.card V)
      have hceil_le : r * Real.log (Fintype.card V : ℝ) / Real.log 2 ≤ (r_rep : ℝ) := by
        have h1 : r * Real.log (Fintype.card V : ℝ) / Real.log 2 ≤
            (⌈r * Real.log (Fintype.card V : ℝ) / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
        exact h1.trans (by exact_mod_cast le_max_right 2 _)
      have hexp_le : r * Real.log (Fintype.card V : ℝ) ≤ (r_rep : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp hceil_le
      calc (1 / 2 : ℝ) ^ r_rep
          = ((1 / 2 : ℝ) ^ (r_rep : ℝ)) := (Real.rpow_natCast (1 / 2) r_rep).symm
        _ = Real.exp ((r_rep : ℝ) * Real.log (1 / 2)) := by
            rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
        _ = Real.exp (-((r_rep : ℝ) * Real.log 2)) := by
            rw [one_div, Real.log_inv]; ring_nf
        _ ≤ Real.exp (-(r * Real.log (Fintype.card V : ℝ))) :=
            Real.exp_le_exp.mpr (neg_le_neg hexp_le)
        _ = (Fintype.card V : ℝ) ^ (-r) := by
            rw [Real.rpow_def_of_pos (by linarith)]
            congr 1
            ring
  have hr_rep_le : (r_rep : ℝ) ≤ K_r * logN := by
    have hlog_le : Real.log (Fintype.card V : ℝ) ≤ logN :=
      Real.log_le_log (by linarith) (by linarith)
    have hceil_lt : (⌈r * Real.log (Fintype.card V : ℝ) / Real.log 2⌉₊ : ℝ) <
        r * Real.log (Fintype.card V : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hr (Real.log_nonneg hn_ge1)) hlog2_pos.le)
    have hmax_le : (r_rep : ℝ) ≤
        max (2 : ℝ) (r * Real.log (Fintype.card V : ℝ) / Real.log 2 + 1) := by
      rw [Nat.cast_max]; exact max_le_max le_rfl hceil_lt.le
    refine hmax_le.trans (max_le (by nlinarith) ?_)
    have hdiv_le : r * Real.log (Fintype.card V : ℝ) / Real.log 2 ≤ (r / Real.log 2) * logN := by
      rw [div_mul_eq_mul_div]; gcongr
    have hK_eq : K_r * logN = (r / Real.log 2) * logN + 3 * logN := by
      dsimp only [K_r]; ring
    rw [hK_eq]
    linarith
  have hβ_le : c_hop2 * (r_rep : ℝ) * β₁ * logN ^ 3 ≤ c_hop_final * logN ^ 7 := by
    have hr_nn : (0 : ℝ) ≤ (r_rep : ℝ) := Nat.cast_nonneg r_rep
    calc c_hop2 * (r_rep : ℝ) * β₁ * logN ^ 3
        ≤ c_hop2 * (K_r * logN) * (4 * c_dil * logN ^ 3) * logN ^ 3 := by
          gcongr
      _ = c_hop_final * logN ^ 7 := by dsimp only [c_hop_final]; ring
  have hlog4_bd : Real.log (logN / ε₁) ≤ A₁ * Real.log ((h : ℝ) * logN) := by
    have harg : logN / ε₁ = 4 * ((h : ℝ) * logN) := by dsimp only [ε₁]; field_simp
    rw [harg, Real.log_mul (by norm_num) (by positivity)]
    have hdiv : Real.log 4 ≤ (Real.log 4 / L₀) * Real.log ((h : ℝ) * logN) := by
      calc Real.log 4 = (Real.log 4 / L₀) * L₀ := by field_simp
        _ ≤ (Real.log 4 / L₀) * Real.log ((h : ℝ) * logN) :=
            mul_le_mul_of_nonneg_left hlog_hl_ge
              (div_nonneg (Real.log_nonneg (by norm_num)) hL0_pos.le)
    dsimp only [A₁]
    linarith
  have hlog5_bd : Real.log ((r_rep : ℝ) * (h : ℝ) * β₁ * logN) ≤
      A₂ * Real.log ((h : ℝ) * logN) := by
    have hprod_le : (r_rep : ℝ) * (h : ℝ) * β₁ * logN ≤
        (4 * K_r * c_dil) * ((h : ℝ) * logN) ^ 5 := by
      have h5 : (h : ℝ) * logN ^ 5 ≤ ((h : ℝ) * logN) ^ 5 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hh_real (by norm_num)) (by positivity)
      calc (r_rep : ℝ) * (h : ℝ) * β₁ * logN
          ≤ (K_r * logN) * (h : ℝ) * (4 * c_dil * logN ^ 3) * logN := by
            gcongr
        _ = (4 * K_r * c_dil) * ((h : ℝ) * logN ^ 5) := by ring
        _ ≤ (4 * K_r * c_dil) * ((h : ℝ) * logN) ^ 5 := by gcongr
    have hpos_lhs : 0 < (r_rep : ℝ) * (h : ℝ) * β₁ * logN := by positivity
    have hlog_mono : Real.log ((r_rep : ℝ) * (h : ℝ) * β₁ * logN) ≤
        Real.log (4 * K_r * c_dil) + 5 * Real.log ((h : ℝ) * logN) := by
      calc Real.log ((r_rep : ℝ) * (h : ℝ) * β₁ * logN)
          ≤ Real.log ((4 * K_r * c_dil) * ((h : ℝ) * logN) ^ 5) :=
            Real.log_le_log hpos_lhs hprod_le
        _ = Real.log (4 * K_r * c_dil) + Real.log (((h : ℝ) * logN) ^ 5) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (4 * K_r * c_dil) + 5 * Real.log ((h : ℝ) * logN) := by
            rw [Real.log_pow, Nat.cast_ofNat]
    have hdiv : Real.log (4 * K_r * c_dil) ≤
        (Real.log (4 * K_r * c_dil) / L₀) * Real.log ((h : ℝ) * logN) := by
      calc Real.log (4 * K_r * c_dil) = (Real.log (4 * K_r * c_dil) / L₀) * L₀ := by field_simp
        _ ≤ (Real.log (4 * K_r * c_dil) / L₀) * Real.log ((h : ℝ) * logN) :=
            mul_le_mul_of_nonneg_left hlog_hl_ge (div_nonneg (Real.log_nonneg h4Kd) hL0_pos.le)
    dsimp only [A₂]
    linarith
  have hα_le : c_cong2 * (α₁ / (1 - (1 / 2 : ℝ))) * logN *
      Real.log ((r_rep : ℝ) * (h : ℝ) * β₁ * logN) ≤
      c_cong_final * logN ^ 2 * Real.log ((h : ℝ) * logN) ^ 2 := by
    have hhalf : α₁ / (1 - (1 / 2 : ℝ)) = 2 * α₁ := by ring
    have hα₁_le : α₁ ≤ c_cong1 * logN * (A₁ * Real.log ((h : ℝ) * logN)) := by
      dsimp only [α₁]; gcongr
    have hlog_nn : 0 ≤ Real.log (logN / ε₁) := Real.log_nonneg (by
      dsimp only [ε₁]
      calc 1 ≤ logN := hlogN.le
        _ ≤ logN * (4 * (h : ℝ)) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = logN / (1 / (4 * (h : ℝ))) := by field_simp)
    have hα₁_nn : 0 ≤ α₁ := by dsimp only [α₁]; positivity
    have hlog5_nn : 0 ≤ Real.log ((r_rep : ℝ) * (h : ℝ) * β₁ * logN) := by
      refine Real.log_nonneg ?_
      calc (1 : ℝ) ≤ 2 * 1 * 1 * 1 := by norm_num
        _ ≤ (r_rep : ℝ) * (h : ℝ) * β₁ * logN := by
          gcongr
          exact_mod_cast hr_rep_ge2
    rw [hhalf]
    calc c_cong2 * (2 * α₁) * logN * Real.log ((r_rep : ℝ) * (h : ℝ) * β₁ * logN)
        ≤ c_cong2 * (2 * (c_cong1 * logN * (A₁ * Real.log ((h : ℝ) * logN)))) *
            logN * (A₂ * Real.log ((h : ℝ) * logN)) := by
          gcongr
      _ = c_cong_final * logN ^ 2 * Real.log ((h : ℝ) * logN) ^ 2 := by
          dsimp only [c_cong_final]; ring
  exact ⟨F, hF.mono hγ_le hβ_le hα_le⟩

/-- Concrete `[Nontrivial]` active witness on `completeGraph (Fin 2)` instantiating
`SimpleGraph.exists_inv_poly_subflowRouting` at unit capacities (`C = 0`), `h = 1`, and `r = 2`. -/
theorem exists_nontrivial_inv_poly_subflowRouting_fin_two :
    ∃ c_hop c_cong : ℝ, 1 ≤ c_hop ∧ 1 ≤ c_cong ∧
      ∃ R : (completeGraph (Fin 2)).HopRoutingScheme,
        IsHopSubflowRouting (completeGraph (Fin 2)) (fun _ ↦ 1) 1
          ((Fintype.card (Fin 2) : ℝ) ^ (-(2 : ℝ)))
          (c_hop * (Real.log ((Fintype.card (Fin 2) : ℝ) + 2)) ^ 7)
          (c_cong * (Real.log ((Fintype.card (Fin 2) : ℝ) + 2)) ^ 2 *
            (Real.log (((1 : ℕ) : ℝ) * Real.log ((Fintype.card (Fin 2) : ℝ) + 2))) ^ 2)
          R := by
  obtain ⟨c_hop, c_cong, hc_hop, hc_cong, hmain⟩ := exists_inv_poly_subflowRouting 0 2 (by norm_num)
  have hw : (completeGraph (Fin 2)).HasPolyBoundedWeights 0 (fun _ ↦ 1) :=
    (hasPolyBoundedWeights_iff _ _ _).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩
  obtain ⟨R, hR⟩ := hmain hw le_rfl
  exact ⟨c_hop, c_cong, hc_hop, hc_cong, R, hR⟩

end InvPolySubflow

end Papers.«arxiv_2011_10446»
