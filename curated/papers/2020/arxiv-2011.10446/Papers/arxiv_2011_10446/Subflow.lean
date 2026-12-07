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

public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution
public import Papers.arxiv_2011_10446.D1Router

/-!
# Hop-Constrained Subflow Routing and $\mathcal{D}^{(1)}$-Router Reduction

This module formalizes Section 4.1 of Ghaffari, Haeupler, and Zuzic (*Hop-Constrained Oblivious
Routing*, `arXiv:2011.10446v2`), introducing $h$-hop $\gamma$-subflow routings and proving that
$\mathcal{D}^{(1)}$-routers induce $1/2$-subflow routings:

1. **Optimal $h$-hop walk attainment (`exists_optimal_walks_optHopCongestion`)**:
   on any finite graph with strictly positive capacities and reachable active demand pairs,
   `optHopCongestion` is finite and attained by simple paths of length at most `h`.
2. **Subflow routing (`subflowFlowENN`, `IsHopSubflowRouting`)**:
   definition, `@[simp, grind =]` characterization, monotonicity, complete-graph walk length
   bound, cycle-bypass preservation, and nontrivial positive and negative witnesses on
   `completeGraph (Fin 2)`.
3. **$\mathcal{D}^{(1)}$-routers are $1/2$-subflow routings
   (`exists_half_subflowRouting_of_isD1Router`)**:
   every $\mathcal{D}^{(1)}$-router with dilation `β * h` and exclusion probability at most
   `1 / (4h)` induces an $h$-hop `(1 / 2)`-subflow routing with hop stretch `β` and congestion
   approximation `α`.

## Main declarations

- `exists_optimal_walks_optHopCongestion`
- `subflowFlowENN`, `subflowFlowENN_def`
- `IsHopSubflowRouting`, `isHopSubflowRouting_def`,
  `isHopSubflowRouting_iff`, `IsHopSubflowRouting.mono`,
  `IsHopSubflowRouting.walk_length_le_of_completeGraph`,
  `IsHopSubflowRouting.bypassScheme`
- `exists_nontrivial_isHopSubflowRouting`,
  `exists_nontrivial_not_isHopSubflowRouting`
- `exists_half_subflowRouting_of_isD1Router`

## Source correspondence

Corresponds to `main2.tex` Section 4.1 (Definition 4.2, Lemma 4.3).

## Formalization notes

See `README.md ## Formalization Notes`: `IsHopSubflowRouting` guards the
hop-stretch bound (`main2.tex:568`) with `G.edist s t ≤ h →` (which holds automatically on
`completeGraph V` and avoids the connected-graph `pathGraph n` impossibility), and
`exists_half_subflowRouting_of_isD1Router` uses a bounded-length (`≤ h ≤ β * h`) fallback path
with existential `∃ R` so hop stretch holds.
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.«arxiv_2011_10446»

/-! ### 1. Attainment of `optHopCongestion` on Finite Graphs -/

section WalkAttainment

private lemma continuous_finset_sup' {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hfn : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
        ext x
        exact Finset.sup'_insert ht (f := fun i ↦ f i x)
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have ht_emp : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht_emp
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma exists_isPath_length_le_of_edist_le {V : Type*} {G : SimpleGraph V}
    {s t : V} {h : ℕ} (hed : G.edist s t ≤ h) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.length ≤ h := by
  classical
  have hne : G.edist s t ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top h) hed
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
  have hqlen : q.length ≤ h := Nat.cast_le.mp (hq.symm ▸ hed)
  exact ⟨q.bypass, q.bypass_isPath, (Walk.length_bypass_le_length q).trans hqlen⟩

private lemma simplex_prod_isCompact {I : Type*} [Finite I] (W : I → Type*)
    [∀ a, Fintype (W a)] :
    IsCompact {x : ∀ a : I, W a → ℝ | ∀ a : I, (∀ p, 0 ≤ x a p) ∧ ∑ p, x a p = 1} := by
  let _ := Fintype.ofFinite I
  let X := ∀ a : I, W a → ℝ
  let K : Set X := {x : X | ∀ a : I, (∀ p, 0 ≤ x a p) ∧ ∑ p, x a p = 1}
  have hsub : K ⊆ Set.pi Set.univ fun _ : I ↦
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx a _ p _
    exact ⟨(hx a).1 p, (hx a).2 ▸ Finset.single_le_sum (fun q _ ↦ (hx a).1 q)
      (Finset.mem_univ p)⟩
  have hclosed : IsClosed K := by
    have h1 : IsClosed {x : X | ∀ a : I, ∀ p : W a, 0 ≤ x a p} := by
      have heq : {x : X | ∀ a : I, ∀ p : W a, 0 ≤ x a p} =
          ⋂ a : I, ⋂ p : W a, (fun x : X ↦ x a p) ⁻¹' Set.Ici 0 := by ext x; simp
      rw [heq]
      exact isClosed_iInter fun a ↦ isClosed_iInter fun p ↦
        isClosed_Ici.preimage ((continuous_apply p : Continuous fun f : W a → ℝ ↦ f p).comp
          (continuous_apply a))
    have h2 : IsClosed {x : X | ∀ a : I, ∑ p : W a, x a p = 1} := by
      have heq : {x : X | ∀ a : I, ∑ p : W a, x a p = 1} =
          ⋂ a : I, (fun x : X ↦ ∑ p : W a, x a p) ⁻¹' {1} := by ext x; simp
      rw [heq]
      exact isClosed_iInter fun a ↦ isClosed_singleton.preimage
        (continuous_finsetSum Finset.univ fun p _ ↦
          (continuous_apply p : Continuous fun f : W a → ℝ ↦ f p).comp (continuous_apply a))
    have heqK : K = {x : X | ∀ a : I, ∀ p : W a, 0 ≤ x a p} ∩
        {x : X | ∀ a : I, ∑ p : W a, x a p = 1} := by ext x; simp [K, forall_and]
    rw [heqK]
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hclosed hsub

private lemma finite_isPath_length_le {V : Type*} (G : SimpleGraph V) [Finite V]
    (s t : V) (h : ℕ) : Finite {p : G.Walk s t // p.IsPath ∧ p.length ≤ h} :=
  @Finite.of_injective _ {p : G.Walk s t // p.length ≤ h}
    (Walk.finite_length_le G s t h) (fun p ↦ ⟨p.1, p.2.2⟩)
    (fun _ _ hp ↦ Subtype.ext (congrArg (Subtype.val : {p : G.Walk s t // p.length ≤ h} → _) hp))

private lemma optHopCongestion_le' {V : Type*} [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (h : ℕ∞) (D : V → V → ℝ)
    (R : ∀ s t : V, 0 < D s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h}) :
    optHopCongestion G c h D ≤ hopCongestionENN G c fun e ↦
      ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).1 e
        else 0 := by
  rw [optHopCongestion_def]
  exact iInf_le (fun R : ∀ s t : V, 0 < D s t →
      {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h} ↦
    hopCongestionENN G c fun e ↦
      ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).1 e
        else 0) R

private lemma le_optHopCongestion_iff' {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} {h : ℕ∞} {D : V → V → ℝ} {B : ℝ≥0∞} :
    B ≤ optHopCongestion G c h D ↔
      ∀ R : ∀ s t : V, 0 < D s t →
          {μ : PMF (G.Walk s t) // ∀ p ∈ μ.support, (p.length : ℕ∞) ≤ h},
        B ≤ hopCongestionENN G c fun e ↦
          ∑ s : V, ∑ t : V,
            if hst : 0 < D s t then
              ENNReal.ofReal (D s t) * walkExpectedEdgeCount (R s t hst).1 e
            else 0 := by
  rw [optHopCongestion_def, le_iInf_iff]

private lemma walkExpectedEdgeCount_eq_ofReal_simplex {V : Type*} {G : SimpleGraph V}
    {s t : V} {h : ℕ}
    [Fintype {p : G.Walk s t // p.IsPath ∧ p.length ≤ h}] (P : PMF (G.Walk s t))
    (x : {p : G.Walk s t // p.IsPath ∧ p.length ≤ h} → ℝ)
    (hx : ∀ p, 0 ≤ x p)
    (hsupp : ∀ q ∈ P.support, ∃ p : {p : G.Walk s t // p.IsPath ∧ p.length ≤ h}, p.1 = q)
    (hval : ∀ p : {p : G.Walk s t // p.IsPath ∧ p.length ≤ h}, (P p.1).toReal = x p)
    (e : Sym2 V) :
    walkExpectedEdgeCount P e =
      ENNReal.ofReal (∑ p : {p : G.Walk s t // p.IsPath ∧ p.length ≤ h},
        x p * (p.1.edgeCount e : ℝ)) := by
  classical
  let W := {p : G.Walk s t // p.IsPath ∧ p.length ≤ h}
  rw [walkExpectedEdgeCount_def]
  let U : Set (G.Walk s t) := Set.range (Subtype.val : W → _)
  have hind : ∀ q : G.Walk s t,
      U.indicator (fun q ↦ P q * (q.edgeCount e : ℝ≥0∞)) q = P q * (q.edgeCount e : ℝ≥0∞) :=
    fun q ↦ by
      by_cases hq : q ∈ U
      · exact Set.indicator_of_mem hq _
      · have hnot : q ∉ P.support := fun hs ↦ by
          obtain ⟨p, hp⟩ := hsupp q hs
          exact hq ⟨p, hp⟩
        rw [Set.indicator_of_notMem hq, (P.apply_eq_zero_iff q).2 hnot, zero_mul]
  let equivU : W ≃ U := Equiv.ofInjective (Subtype.val : W → _) Subtype.val_injective
  have htsum_sub : (∑' q : G.Walk s t, P q * (q.edgeCount e : ℝ≥0∞)) =
      ∑ p : W, ENNReal.ofReal (x p * (p.1.edgeCount e : ℝ)) := by
    calc ∑' q, P q * (q.edgeCount e : ℝ≥0∞)
        = ∑' q, U.indicator (fun q ↦ P q * (q.edgeCount e : ℝ≥0∞)) q :=
          tsum_congr fun q ↦ (hind q).symm
      _ = ∑' q : U, P q.1 * (q.1.edgeCount e : ℝ≥0∞) := (_root_.tsum_subtype U _).symm
      _ = ∑' p : W, P p.1 * (p.1.edgeCount e : ℝ≥0∞) :=
          (tsum_comp_eq_tsum_of_equiv equivU _).symm
      _ = ∑ p : W, P p.1 * (p.1.edgeCount e : ℝ≥0∞) := tsum_fintype _
      _ = ∑ p : W, ENNReal.ofReal (x p * (p.1.edgeCount e : ℝ)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [ENNReal.ofReal_mul (hx p), ← hval p, ENNReal.ofReal_toReal (P.apply_ne_top p.1),
            ENNReal.ofReal_natCast]
  rw [htsum_sub, ENNReal.ofReal_sum_of_nonneg fun p _ ↦ mul_nonneg (hx p) (Nat.cast_nonneg _)]

private lemma hopCongestionENN_eq_ofReal_simplex {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) (h : ℕ)
    [∀ s t : V, Fintype {p : G.Walk s t // p.IsPath ∧ p.length ≤ h}]
    {D : V → V → ℝ} (hE : G.edgeFinset.Nonempty)
    (x : ∀ a : {st : V × V // 0 < D st.1 st.2},
      {p : G.Walk a.1.1 a.1.2 // p.IsPath ∧ p.length ≤ h} → ℝ)
    (hx : ∀ a, (∀ p, 0 ≤ x a p) ∧ ∑ p, x a p = 1)
    (P_x : ∀ s t : V, 0 < D s t → PMF (G.Walk s t))
    (hsupp_x : ∀ (a : {st : V × V // 0 < D st.1 st.2}),
      ∀ q ∈ (P_x a.1.1 a.1.2 a.2).support,
        ∃ p : {p : G.Walk a.1.1 a.1.2 // p.IsPath ∧ p.length ≤ h}, p.1 = q)
    (hval_x : ∀ (a : {st : V × V // 0 < D st.1 st.2})
      (p : {p : G.Walk a.1.1 a.1.2 // p.IsPath ∧ p.length ≤ h}),
      (P_x a.1.1 a.1.2 a.2 p.1).toReal = x a p) :
    hopCongestionENN G c (fun e ↦ ∑ s : V, ∑ t : V,
      if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P_x s t hst) e
      else 0) =
    ENNReal.ofReal (G.edgeFinset.sup' hE fun e ↦
      (c e)⁻¹ * ∑ a : {st : V × V // 0 < D st.1 st.2},
        D a.1.1 a.1.2 * ∑ p, x a p * (p.1.edgeCount e : ℝ)) := by
  classical
  let I := {st : V × V // 0 < D st.1 st.2}
  let W (s t : V) := {p : G.Walk s t // p.IsPath ∧ p.length ≤ h}
  let edgeLoad (e : Sym2 V) : ℝ :=
    (c e)⁻¹ * ∑ a : I, D a.1.1 a.1.2 * ∑ p : W a.1.1 a.1.2, x a p * (p.1.edgeCount e : ℝ)
  let congVal : ℝ := G.edgeFinset.sup' hE edgeLoad
  have hcong_nn : 0 ≤ congVal := by
    obtain ⟨e₀, he₀⟩ := hE
    have he0_nn : 0 ≤ edgeLoad e₀ :=
      mul_nonneg (inv_nonneg.mpr (hc e₀ (mem_edgeFinset.mp he₀)).le)
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg a.2.le (Finset.sum_nonneg fun p _ ↦
          mul_nonneg ((hx a).1 p) (Nat.cast_nonneg _)))
    exact he0_nn.trans (Finset.le_sup' (f := edgeLoad) he₀)
  have hterm_eq : ∀ e : Sym2 V,
      (∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P_x s t hst) e
        else 0) =
      ENNReal.ofReal (∑ a : I, D a.1.1 a.1.2 *
        ∑ p : W a.1.1 a.1.2, x a p * (p.1.edgeCount e : ℝ)) := fun e ↦ by
    have ha_eq : ∀ a : I,
        ENNReal.ofReal (D a.1.1 a.1.2) * walkExpectedEdgeCount (P_x a.1.1 a.1.2 a.2) e =
        ENNReal.ofReal (D a.1.1 a.1.2 *
          ∑ p : W a.1.1 a.1.2, x a p * (p.1.edgeCount e : ℝ)) := fun a ↦ by
      rw [walkExpectedEdgeCount_eq_ofReal_simplex (P_x a.1.1 a.1.2 a.2) (x a)
        (hx a).1 (hsupp_x a) (hval_x a) e, ENNReal.ofReal_mul a.2.le]
    rw [← Fintype.sum_prod_type' (fun s t ↦
      if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P_x s t hst) e
      else 0)]
    have hsplit : (∑ st : V × V, if hst : 0 < D st.1 st.2 then
          ENNReal.ofReal (D st.1 st.2) * walkExpectedEdgeCount (P_x st.1 st.2 hst) e else 0) =
        ∑ a : I, ENNReal.ofReal (D a.1.1 a.1.2) *
          walkExpectedEdgeCount (P_x a.1.1 a.1.2 a.2) e := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × V))
        (fun st : V × V ↦ 0 < D st.1 st.2)]
      have hzero : ∑ st ∈ Finset.univ.filter (fun st : V × V ↦ ¬ 0 < D st.1 st.2),
          (if hst : 0 < D st.1 st.2 then
            ENNReal.ofReal (D st.1 st.2) * walkExpectedEdgeCount (P_x st.1 st.2 hst) e
          else 0) = 0 :=
        Finset.sum_eq_zero fun st hst ↦ by simp [(Finset.mem_filter.mp hst).2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun st hst ↦ (⟨st, (Finset.mem_filter.mp hst).2⟩ : I))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hab ↦ congrArg Subtype.val hab)
        (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
        (fun st hst ↦ by simp [(Finset.mem_filter.mp hst).2])
    rw [hsplit]
    simp_rw [ha_eq]
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ mul_nonneg a.2.le
      (Finset.sum_nonneg fun p _ ↦ mul_nonneg ((hx a).1 p) (Nat.cast_nonneg _))]
  rw [hopCongestionENN_def]
  refine le_antisymm ?_ ?_
  · rw [iSup₂_le_iff]
    intro e he
    rw [hterm_eq e, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hc e he)).ne'
      ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hcong_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := Finset.le_sup' (f := edgeLoad) (mem_edgeFinset.mpr he)
    have hcpos : 0 < c e := hc e he
    calc ∑ a : I, D a.1.1 a.1.2 * ∑ p : W a.1.1 a.1.2, x a p * (p.1.edgeCount e : ℝ)
        = c e * edgeLoad e := by
          dsimp only [edgeLoad]; rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
      _ ≤ c e * congVal := mul_le_mul_of_nonneg_left hle hcpos.le
      _ = congVal * c e := mul_comm _ _
  · obtain ⟨e, he, he_eq⟩ := Finset.exists_mem_eq_sup' hE edgeLoad
    have he_set : e ∈ G.edgeSet := mem_edgeFinset.mp he
    have hcpos : 0 < c e := hc e he_set
    refine le_trans ?_ (le_iSup₂_of_le e he_set le_rfl)
    rw [hterm_eq e, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hcpos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hcong_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [congVal]
    rw [he_eq, mul_comm]
    dsimp only [edgeLoad]
    rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

/-- On a finite graph with strictly positive edge capacities, if every active demand pair `(s, t)`
(`0 < D s t`) satisfies `G.edist s t ≤ h`, then `optHopCongestion G c h D` is finite and attained
by a family of walk distributions supported on simple paths (`p.IsPath`) of length at most `h`. -/
theorem exists_optimal_walks_optHopCongestion {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) (h : ℕ) {D : V → V → ℝ}
    (hreach : ∀ s t, 0 < D s t → G.edist s t ≤ h) :
    optHopCongestion G c h D ≠ ⊤ ∧
      ∃ P : ∀ s t : V, 0 < D s t → PMF (G.Walk s t),
        (∀ s t hst, ∀ p ∈ (P s t hst).support, p.IsPath ∧ p.length ≤ h) ∧
        ∀ e ∈ G.edgeSet,
          (∑ s : V, ∑ t : V,
            if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) e
            else 0) ≤ optHopCongestion G c h D * ENNReal.ofReal (c e) := by
  classical
  let W (s t : V) := {p : G.Walk s t // p.IsPath ∧ p.length ≤ h}
  have _ : ∀ s t, Finite (W s t) := fun s t ↦ finite_isPath_length_le G s t h
  let _ : ∀ s t, Fintype (W s t) := fun s t ↦ Fintype.ofFinite (W s t)
  have hW_ne : ∀ s t, 0 < D s t → Nonempty (W s t) := fun s t hst ↦ by
    obtain ⟨p, hp1, hp2⟩ := exists_isPath_length_le_of_edist_le (hreach s t hst)
    exact ⟨⟨p, hp1, hp2⟩⟩
  by_cases hE : G.edgeFinset.Nonempty
  · let I := {st : V × V // 0 < D st.1 st.2}
    let X := ∀ a : I, W a.1.1 a.1.2 → ℝ
    let K : Set X := {x : X | ∀ a : I, (∀ p, 0 ≤ x a p) ∧ ∑ p, x a p = 1}
    have hK_ne : K.Nonempty := by
      refine ⟨fun a p ↦ if p = (hW_ne a.1.1 a.1.2 a.2).some then 1 else 0, fun a ↦ ⟨?_, ?_⟩⟩
      · intro p; dsimp only; split_ifs <;> norm_num
      · simp
    have hK_comp : IsCompact K := simplex_prod_isCompact (fun a : I ↦ W a.1.1 a.1.2)
    let edgeLoad : Sym2 V → X → ℝ := fun e x ↦
      (c e)⁻¹ * ∑ a : I, D a.1.1 a.1.2 * ∑ p : W a.1.1 a.1.2, x a p * (p.1.edgeCount e : ℝ)
    let congFun : X → ℝ := fun x ↦ G.edgeFinset.sup' hE fun e ↦ edgeLoad e x
    have hcont : Continuous congFun := by
      refine continuous_finset_sup' G.edgeFinset hE (fun e x ↦ edgeLoad e x) fun e _ ↦ ?_
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun a _ ↦
        continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦ ?_))
      exact ((continuous_apply p : Continuous fun f : W a.1.1 a.1.2 → ℝ ↦ f p).comp
        (continuous_apply a)).mul continuous_const
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
    have hsum_enn : ∀ a : I, ∑ p : W a.1.1 a.1.2, ENNReal.ofReal (x₀ a p) = 1 := fun a ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ (hx₀K a).1 p), (hx₀K a).2, ENNReal.ofReal_one]
    let μ₀ : ∀ a : I, PMF (W a.1.1 a.1.2) := fun a ↦
      PMF.ofFintype (fun p ↦ ENNReal.ofReal (x₀ a p)) (hsum_enn a)
    let P : ∀ s t : V, 0 < D s t → PMF (G.Walk s t) := fun s t hst ↦
      (μ₀ ⟨(s, t), hst⟩).map Subtype.val
    have hP_supp : ∀ s t hst, ∀ p ∈ (P s t hst).support, p.IsPath ∧ p.length ≤ h := by
      intro s t hst p hp
      rw [PMF.mem_support_map_iff] at hp
      obtain ⟨q, _, rfl⟩ := hp
      exact q.2
    have hP_val : ∀ a : I, ∀ p : W a.1.1 a.1.2, (P a.1.1 a.1.2 a.2 p.1).toReal = x₀ a p := by
      rintro ⟨⟨s, t⟩, hst⟩ p
      have hmap : P s t hst p.1 = μ₀ ⟨(s, t), hst⟩ p := by
        dsimp only [P]
        rw [PMF.map_apply, tsum_eq_single p]
        · simp
        · intro q hqp; simp [(Subtype.val_injective.ne hqp).symm]
      rw [hmap]
      simp only [μ₀, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((hx₀K ⟨(s, t), hst⟩).1 p)]
    have hP_cong : hopCongestionENN G c (fun e ↦ ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) e
        else 0) = ENNReal.ofReal (congFun x₀) :=
      hopCongestionENN_eq_ofReal_simplex hc h hE x₀ hx₀K P (fun a q hq ↦ by
        rw [PMF.mem_support_map_iff] at hq
        obtain ⟨p, _, rfl⟩ := hq
        exact ⟨p, rfl⟩) hP_val
    have hopt_le : optHopCongestion G c h D ≤ ENNReal.ofReal (congFun x₀) :=
      (optHopCongestion_le' G c h D fun s t hst ↦
        ⟨P s t hst, fun p hp ↦ Nat.cast_le.mpr (hP_supp s t hst p hp).2⟩).trans_eq hP_cong
    have hle_opt : ENNReal.ofReal (congFun x₀) ≤ optHopCongestion G c h D := by
      rw [le_optHopCongestion_iff']
      intro R
      let R_byp : ∀ s t, 0 < D s t → PMF (G.Walk s t) := fun s t hst ↦
        (R s t hst).1.map Walk.bypass
      let xR : X := fun a p ↦ (R_byp a.1.1 a.1.2 a.2 p.1).toReal
      have hxRK : xR ∈ K := fun a ↦ by
        refine ⟨fun p ↦ ENNReal.toReal_nonneg, ?_⟩
        let U : Set (G.Walk a.1.1 a.1.2) := Set.range (Subtype.val : W a.1.1 a.1.2 → _)
        have hind : ∀ q : G.Walk a.1.1 a.1.2,
            U.indicator (R_byp a.1.1 a.1.2 a.2) q = R_byp a.1.1 a.1.2 a.2 q := fun q ↦ by
          by_cases hq : q ∈ U
          · exact Set.indicator_of_mem hq _
          · have hnot : q ∉ (R_byp a.1.1 a.1.2 a.2).support := by
              intro hs
              rw [PMF.mem_support_map_iff] at hs
              obtain ⟨r, hr, rfl⟩ := hs
              have hlen : r.bypass.length ≤ h :=
                (Walk.length_bypass_le_length r).trans
                  (Nat.cast_le.mp ((R a.1.1 a.1.2 a.2).2 r hr))
              exact hq ⟨⟨r.bypass, r.bypass_isPath, hlen⟩, rfl⟩
            rw [Set.indicator_of_notMem hq, ((R_byp a.1.1 a.1.2 a.2).apply_eq_zero_iff q).2 hnot]
        let equivU : W a.1.1 a.1.2 ≃ U :=
          Equiv.ofInjective (Subtype.val : W a.1.1 a.1.2 → _) Subtype.val_injective
        have htsum_enn : (∑ p : W a.1.1 a.1.2, R_byp a.1.1 a.1.2 a.2 p.1) = 1 := by
          calc ∑ p : W a.1.1 a.1.2, R_byp a.1.1 a.1.2 a.2 p.1
              = ∑' p : W a.1.1 a.1.2, R_byp a.1.1 a.1.2 a.2 p.1 := (tsum_fintype _).symm
            _ = ∑' q : U, R_byp a.1.1 a.1.2 a.2 q.1 :=
                tsum_comp_eq_tsum_of_equiv equivU fun q : U ↦ R_byp a.1.1 a.1.2 a.2 q.1
            _ = ∑' q : G.Walk a.1.1 a.1.2, U.indicator (R_byp a.1.1 a.1.2 a.2) q :=
                _root_.tsum_subtype U _
            _ = ∑' q : G.Walk a.1.1 a.1.2, R_byp a.1.1 a.1.2 a.2 q :=
                tsum_congr fun q ↦ hind q
            _ = 1 := (R_byp a.1.1 a.1.2 a.2).tsum_coe
        rw [← ENNReal.toReal_sum (fun p _ ↦ (R_byp a.1.1 a.1.2 a.2).apply_ne_top p.1), htsum_enn,
          ENNReal.toReal_one]
      have hRbyp_supp : ∀ a : I, ∀ q ∈ (R_byp a.1.1 a.1.2 a.2).support,
          ∃ p : W a.1.1 a.1.2, p.1 = q := fun a q hq ↦ by
        rw [PMF.mem_support_map_iff] at hq
        obtain ⟨r, hr, rfl⟩ := hq
        exact ⟨⟨r.bypass, r.bypass_isPath, (Walk.length_bypass_le_length r).trans
          (Nat.cast_le.mp ((R a.1.1 a.1.2 a.2).2 r hr))⟩, rfl⟩
      have hRbyp_cong := hopCongestionENN_eq_ofReal_simplex hc h hE xR hxRK R_byp hRbyp_supp
        fun _ _ ↦ rfl
      refine (ENNReal.ofReal_le_ofReal (hx₀_min hxRK)).trans (hRbyp_cong.symm.trans_le ?_)
      refine iSup₂_le fun e he ↦ le_iSup₂_of_le e he ?_
      refine ENNReal.div_le_div_right (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_) _
      split_ifs with hst
      · gcongr; exact walkExpectedEdgeCount_bypass_le (R s t hst).1 e
      · exact le_rfl
    have hopt_eq : optHopCongestion G c h D = ENNReal.ofReal (congFun x₀) :=
      le_antisymm hopt_le hle_opt
    refine ⟨hopt_eq ▸ ENNReal.ofReal_ne_top, P, hP_supp, fun e he ↦ ?_⟩
    rw [← hP_cong] at hopt_eq
    have hb := (hopCongestionENN_le_iff hc).mp (le_rfl : hopCongestionENN G c (fun f ↦
      ∑ s : V, ∑ t : V, if hst : 0 < D s t then
        ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) f else 0) ≤ _) e he
    simpa [hopt_eq] using hb
  · have hE_empty : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he; exact hE ⟨e, mem_edgeFinset.mpr he⟩
    let P : ∀ s t : V, 0 < D s t → PMF (G.Walk s t) := fun s t hst ↦
      PMF.pure (exists_isPath_length_le_of_edist_le (hreach s t hst)).choose
    have hP_supp : ∀ s t hst, ∀ p ∈ (P s t hst).support, p.IsPath ∧ p.length ≤ h := by
      intro s t hst p hp
      rw [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact (exists_isPath_length_le_of_edist_le (hreach s t hst)).choose_spec
    have hcong0 : hopCongestionENN G c (fun e ↦ ∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) e
        else 0) = 0 := by
      rw [hopCongestionENN_def, hE_empty]; simp
    have hopt0 : optHopCongestion G c h D = 0 := by
      refine le_antisymm ?_ bot_le
      exact (optHopCongestion_le' G c h D fun s t hst ↦
        ⟨P s t hst, fun p hp ↦ Nat.cast_le.mpr (hP_supp s t hst p hp).2⟩).trans_eq hcong0
    refine ⟨by simp [hopt0], P, hP_supp, fun e he ↦ ?_⟩
    rw [hE_empty] at he; exact absurd he (Set.notMem_empty e)

end WalkAttainment

/-! ### 2. Subflow Flow, `IsHopSubflowRouting`, and Nontrivial Witnesses -/

section SubflowDef

variable {V : Type*}

/-- Expected multicommodity edge flow `subflowFlowENN` induced by a routing scheme with failures
`R' : ∀ u v : V, PMF (Option (G.Walk u v))`, summing over non-failed (`some p`) trajectories. -/
@[expose] noncomputable def subflowFlowENN [Fintype V] (G : SimpleGraph V) (D : V → V → ℝ)
    (R' : ∀ u v : V, PMF (Option (G.Walk u v))) (e : Sym2 V) : ℝ≥0∞ :=
  ∑ s : V, ∑ t : V,
    ENNReal.ofReal (D s t) * ∑' p : G.Walk s t, R' s t (some p) * (p.edgeCount e : ℝ≥0∞)

lemma subflowFlowENN_def [Fintype V] (G : SimpleGraph V) (D : V → V → ℝ)
    (R' : ∀ u v : V, PMF (Option (G.Walk u v))) (e : Sym2 V) :
    subflowFlowENN G D R' e = ∑ s : V, ∑ t : V,
      ENNReal.ofReal (D s t) * ∑' p : G.Walk s t, R' s t (some p) * (p.edgeCount e : ℝ≥0∞) := rfl

@[simp]
lemma subflowFlowENN_map_some [Fintype V] (G : SimpleGraph V) (D : V → V → ℝ)
    (R : G.HopRoutingScheme) (e : Sym2 V) :
    subflowFlowENN G D (fun u v ↦ (R u v).map some) e = hopFlowENN G D R e := by
  classical
  simp only [subflowFlowENN_def, hopFlowENN_def, walkExpectedEdgeCount_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  refine tsum_congr fun p ↦ ?_
  simp [PMF.map_apply]

/-- An `$h$-hop $\gamma$-subflow routing` with hop stretch `β` and congestion approximation `α` on
capacitated graph `(G, c)`: every walk in the support of `R s t` (for pairs within hop distance
`h`) has length at most `β * h`, and every nonnegative demand `D` admits `γ`-subdistributions
`R' u v` of `R u v` whose non-failed flow incurs congestion at most
`α * optHopCongestion G c h D`. -/
@[expose] def IsHopSubflowRouting [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (γ β α : ℝ) (R : G.HopRoutingScheme) : Prop :=
  0 ≤ γ ∧ 1 ≤ β ∧ 1 ≤ α ∧
    (∀ s t : V, G.edist s t ≤ h → ∀ p ∈ (R s t).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
    ∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
      ∃ R' : ∀ u v : V, PMF (Option (G.Walk u v)),
        (∀ u v, PMF.IsSubdistribution γ (R' u v) (R u v)) ∧
        hopCongestionENN G c (subflowFlowENN G D R') ≤ ENNReal.ofReal α * optHopCongestion G c h D

lemma isHopSubflowRouting_def [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (γ β α : ℝ) (R : G.HopRoutingScheme) :
    IsHopSubflowRouting G c h γ β α R =
      (0 ≤ γ ∧ 1 ≤ β ∧ 1 ≤ α ∧
        (∀ s t : V, G.edist s t ≤ h → ∀ p ∈ (R s t).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
        ∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
          ∃ R' : ∀ u v : V, PMF (Option (G.Walk u v)),
            (∀ u v, PMF.IsSubdistribution γ (R' u v) (R u v)) ∧
            hopCongestionENN G c (subflowFlowENN G D R') ≤
              ENNReal.ofReal α * optHopCongestion G c h D) := rfl

@[simp, grind =]
lemma isHopSubflowRouting_iff [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (h : ℕ)
    (γ β α : ℝ) (R : G.HopRoutingScheme) :
    IsHopSubflowRouting G c h γ β α R ↔
      0 ≤ γ ∧ 1 ≤ β ∧ 1 ≤ α ∧
        (∀ s t : V, G.edist s t ≤ h → ∀ p ∈ (R s t).support, (p.length : ℝ) ≤ β * (h : ℝ)) ∧
        ∀ D : V → V → ℝ, (∀ s t, 0 ≤ D s t) →
          ∃ R' : ∀ u v : V, PMF (Option (G.Walk u v)),
            (∀ u v, PMF.IsSubdistribution γ (R' u v) (R u v)) ∧
            hopCongestionENN G c (subflowFlowENN G D R') ≤
              ENNReal.ofReal α * optHopCongestion G c h D := Iff.rfl

/-- Relaxing `(γ, β, α)` upward preserves `IsHopSubflowRouting`. -/
theorem IsHopSubflowRouting.mono [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ} {h : ℕ}
    {γ₁ γ₂ β₁ β₂ α₁ α₂ : ℝ} {R : G.HopRoutingScheme}
    (hR : IsHopSubflowRouting G c h γ₁ β₁ α₁ R)
    (hγ : γ₁ ≤ γ₂) (hβ : β₁ ≤ β₂) (hα : α₁ ≤ α₂) :
    IsHopSubflowRouting G c h γ₂ β₂ α₂ R := by
  refine ⟨hR.1.trans hγ, hR.2.1.trans hβ, hR.2.2.1.trans hα, fun s t hst p hp ↦ ?_,
    fun D hD ↦ ?_⟩
  · exact (hR.2.2.2.1 s t hst p hp).trans (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg h))
  · obtain ⟨R', hsub, hcong⟩ := hR.2.2.2.2 D hD
    refine ⟨R', fun u v ↦ (hsub u v).mono hγ, hcong.trans ?_⟩
    gcongr

/-- On a complete graph with `1 ≤ h`, every pair `(s, t)` has `edist s t ≤ 1 ≤ h`, so every walk
in the support of an $h$-hop subflow routing has length at most `β * h`. -/
theorem IsHopSubflowRouting.walk_length_le_of_completeGraph [Fintype V] {c : Sym2 V → ℝ}
    {h : ℕ} (hh : 1 ≤ h) {γ β α : ℝ} {R : (completeGraph V).HopRoutingScheme}
    (hR : IsHopSubflowRouting (completeGraph V) c h γ β α R) (s t : V)
    {p : (completeGraph V).Walk s t} (hp : p ∈ (R s t).support) :
    (p.length : ℝ) ≤ β * (h : ℝ) := by
  have hed : (completeGraph V).edist s t ≤ h := by
    by_cases hst : s = t
    · subst hst; simp
    · exact ((by exact hst : (completeGraph V).Adj s t).toWalk.edist_le).trans
        (by simpa [Adj.toWalk] using hh)
  exact hR.2.2.2.1 s t hed p hp

/-- Simplifying cycles via `bypassScheme` preserves `IsHopSubflowRouting` and guarantees simple-path
supports. -/
theorem IsHopSubflowRouting.bypassScheme [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {h : ℕ} {γ β α : ℝ} {R : G.HopRoutingScheme}
    (hR : IsHopSubflowRouting G c h γ β α R) :
    IsHopSubflowRouting G c h γ β α (SimpleGraph.bypassScheme R) := by
  classical
  let _ := Classical.decEq V
  refine ⟨hR.1, hR.2.1, hR.2.2.1, fun s t hst p hp ↦ ?_, fun D hD ↦ ?_⟩
  · exact bypassScheme_length_le R (hR.2.2.2.1 s t hst) hp
  · obtain ⟨R', hsub, hcong⟩ := hR.2.2.2.2 D hD
    refine ⟨fun u v ↦ (R' u v).map (Option.map Walk.bypass),
      fun u v ↦ (hsub u v).map Walk.bypass, le_trans ?_ hcong⟩
    refine iSup₂_le fun e he ↦ le_iSup₂_of_le e he ?_
    refine ENNReal.div_le_div_right (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_) _
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hstep : ∑' p : G.Walk s t, ((R' s t).map (Option.map Walk.bypass)) (some p) *
          (p.edgeCount e : ℝ≥0∞) ≤
        ∑' x : Option (G.Walk s t), match x with
          | none => 0
          | some q => R' s t (some q) * (q.edgeCount e : ℝ≥0∞) := by
      simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_le_tsum fun x ↦ ?_
      cases x with
      | none => simp
      | some q =>
        rw [tsum_eq_single q.bypass]
        · simp only [Option.map_some, ↓reduceIte]
          gcongr
          exact Nat.cast_le.mpr (q.edgeCount_bypass_le e)
        · intro p hp
          simp [hp]
    refine hstep.trans_eq ?_
    rw [← tsum_comp_eq_tsum_of_equiv (Equiv.optionEquivSumPUnit.{0} (G.Walk s t)).symm,
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    simp [tsum_fintype, Equiv.optionEquivSumPUnit_symm_inl,
      Equiv.optionEquivSumPUnit_symm_inr]

end SubflowDef

section Witnesses

private lemma one_le_edgeCount_of_mem_edges_subflow {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) : 1 ≤ p.edgeCount e := by
  classical
  rw [Walk.edgeCount_def]
  exact Nat.succ_le_of_lt (List.count_pos_iff.mpr he)

private lemma mem_edges_top_fin2_subflow {a b : Fin 2} (hab : a ≠ b)
    (q : (completeGraph (Fin 2)).Walk a b) : s((0 : Fin 2), 1) ∈ q.edges := by
  induction q with
  | nil => exact absurd rfl hab
  | @cons u x v _ q' ih =>
    by_cases hxv : x = v
    · subst hxv
      fin_cases u <;> fin_cases x <;> simp_all [Sym2.eq_swap]
    · exact List.mem_cons_of_mem _ (ih hxv)

/-- Concrete `[Nontrivial]` positive witness: direct edge routing on `completeGraph (Fin 2)` is a
`1`-hop `0`-subflow routing with `β = 1` and `α = 1`. -/
theorem exists_nontrivial_isHopSubflowRouting :
    ∃ R : (completeGraph (Fin 2)).HopRoutingScheme,
      IsHopSubflowRouting (completeGraph (Fin 2)) (fun _ ↦ 1) 1 0 1 1 R := by
  let R : (completeGraph (Fin 2)).HopRoutingScheme := fun u v ↦
    if h : u = v then h ▸ PMF.pure Walk.nil
    else PMF.pure ((by exact h : (completeGraph (Fin 2)).Adj u v).toWalk)
  refine ⟨R, le_rfl, le_rfl, le_rfl, fun s t _ p hp ↦ ?_, fun D hD ↦ ?_⟩
  · by_cases hst : s = t
    · subst hst
      simp only [R, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp; simp
    · simp only [R, hst, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp; simp [Adj.toWalk]
  · refine ⟨fun u v ↦ (R u v).map some, fun u v ↦ PMF.isSubdistribution_map_some (R u v), ?_⟩
    have hflow_eq : subflowFlowENN (completeGraph (Fin 2)) D (fun u v ↦ (R u v).map some) =
        hopFlowENN (completeGraph (Fin 2)) D R :=
      funext fun e ↦ subflowFlowENN_map_some (completeGraph (Fin 2)) D R e
    rw [hflow_eq, ENNReal.ofReal_one, one_mul, optHopCongestion_def, le_iInf_iff]
    intro P
    refine iSup₂_le fun e he ↦ le_iSup₂_of_le e he ?_
    refine ENNReal.div_le_div_right ?_ _
    have hed : e = s((0 : Fin 2), 1) := by
      obtain ⟨a, b⟩ := e
      have hab : a ≠ b := by simpa using he
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    subst hed
    have hRflow : hopFlowENN (completeGraph (Fin 2)) D R s(0, 1) =
        ENNReal.ofReal (D 0 1) + ENNReal.ofReal (D 1 0) := by
      have h00 : walkExpectedEdgeCount (R 0 0) s((0 : Fin 2), 1) = 0 := by simp [R]
      have h11 : walkExpectedEdgeCount (R 1 1) s((0 : Fin 2), 1) = 0 := by simp [R]
      have h01 : walkExpectedEdgeCount (R 0 1) s((0 : Fin 2), 1) = 1 := by
        have hne : (0 : Fin 2) ≠ 1 := by decide
        simp [R, hne, Adj.toWalk, Walk.edgeCount_cons]
      have h10 : walkExpectedEdgeCount (R 1 0) s((0 : Fin 2), 1) = 1 := by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp [R, hne, Adj.toWalk, Walk.edgeCount_cons, Sym2.eq_swap]
      simp [hopFlowENN_def, Fin.sum_univ_two, h00, h01, h10, h11]
    have hpair : ∀ a b : Fin 2, a ≠ b →
        ENNReal.ofReal (D a b) ≤
          (if hab : 0 < D a b then
            ENNReal.ofReal (D a b) * walkExpectedEdgeCount (P a b hab).1 s(0, 1)
          else 0) := fun a b hab ↦ by
      by_cases hpos : 0 < D a b
      · simp only [hpos, ↓reduceDIte]
        have hge : 1 ≤ walkExpectedEdgeCount (P a b hpos).1 s(0, 1) := by
          rw [walkExpectedEdgeCount_def]
          calc 1 = ∑' p : (completeGraph (Fin 2)).Walk a b, (P a b hpos).1 p :=
                ((P a b hpos).1.tsum_coe).symm
            _ ≤ ∑' p : (completeGraph (Fin 2)).Walk a b,
                  (P a b hpos).1 p * (p.edgeCount s(0, 1) : ℝ≥0∞) := by
                refine tsum_le_tsum fun p ↦ le_mul_of_one_le_right' ?_
                exact_mod_cast one_le_edgeCount_of_mem_edges_subflow
                  (mem_edges_top_fin2_subflow hab p)
        exact le_mul_of_one_le_right' hge
      · simp [le_antisymm (not_lt.mp hpos) (hD a b)]
    rw [hRflow]
    simp only [Fin.sum_univ_two]
    exact (add_le_add (hpair 0 1 (by decide)) (hpair 1 0 (by decide))).trans
      (add_le_add le_add_self le_self_add)

/-- Concrete `[Nontrivial]` negative witness: no routing scheme on `completeGraph (Fin 2)` can be
a subflow routing with `β < 1` or `γ < 0`. -/
theorem exists_nontrivial_not_isHopSubflowRouting :
    ∃ R : (completeGraph (Fin 2)).HopRoutingScheme,
      ¬ IsHopSubflowRouting (completeGraph (Fin 2)) (fun _ ↦ 1) 1 (1 / 2) (1 / 2) 1 R ∧
      ¬ IsHopSubflowRouting (completeGraph (Fin 2)) (fun _ ↦ 1) 1 (-1) 1 1 R := by
  obtain ⟨R, _⟩ := exists_nontrivial_isHopSubflowRouting
  exact ⟨R, fun hR ↦ by linarith [hR.2.1], fun hR ↦ by linarith [hR.1]⟩

end Witnesses

/-! ### 3. $\mathcal{D}^{(1)}$-Routers are $1/2$-Subflow Routings -/

section D1RouterToSubflow

private lemma pmf_tsum_indicator_not_mem_vertices_le {V : Type*} {G : SimpleGraph V}
    (𝒯 : PMF G.PartialTreeEmbedding) {ε : ℝ}
    (hcov : ∀ v : V, 1 - ε ≤
      (∑' T : G.PartialTreeEmbedding,
        ({T : G.PartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal)
    (v : V) :
    (∑' T : G.PartialTreeEmbedding,
      ({T : G.PartialTreeEmbedding | v ∉ T.vertices} : Set _).indicator 𝒯 T).toReal ≤ ε := by
  let S : Set G.PartialTreeEmbedding := {T | v ∈ T.vertices}
  have hS_le : ∑' T, S.indicator 𝒯 T ≤ 1 :=
    (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe
  have hSc_le : ∑' T, Sᶜ.indicator 𝒯 T ≤ 1 :=
    (tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe
  have hsplit : ∑' T, S.indicator 𝒯 T + ∑' T, Sᶜ.indicator 𝒯 T = 1 := by
    rw [← tsum_add, ← 𝒯.tsum_coe]
    exact tsum_congr fun T ↦ by by_cases hv : T ∈ S <;> simp [hv]
  have hreal : (∑' T, S.indicator 𝒯 T).toReal + (∑' T, Sᶜ.indicator 𝒯 T).toReal = 1 := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top hS_le)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hSc_le), hsplit, ENNReal.toReal_one]
  have h1 := hcov v
  dsimp only [S] at hreal
  have hc : Sᶜ = {T : G.PartialTreeEmbedding | v ∉ T.vertices} := rfl
  rw [hc] at hreal
  linarith

private lemma tsum_indicator_not_subset_le {V : Type*} {G : SimpleGraph V}
    (𝒯 : PMF G.PartialTreeEmbedding) {ε : ℝ}
    (hcov : ∀ v : V, 1 - ε ≤
      (∑' T : G.PartialTreeEmbedding,
        ({T : G.PartialTreeEmbedding | v ∈ T.vertices} : Set _).indicator 𝒯 T).toReal)
    (S : Finset V) :
    (∑' T : G.PartialTreeEmbedding,
      ({T : G.PartialTreeEmbedding | ¬ ((S : Set V) ⊆ T.vertices)} :
        Set _).indicator 𝒯 T).toReal ≤ (S.card : ℝ) * ε := by
  classical
  let E_all : Set G.PartialTreeEmbedding := {T | ¬ ((S : Set V) ⊆ T.vertices)}
  have hpt : ∀ T : G.PartialTreeEmbedding,
      E_all.indicator 𝒯 T ≤ ∑ v ∈ S,
        ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T := fun T ↦ by
    by_cases hT : T ∈ E_all
    · have hnot : ¬ ((S : Set V) ⊆ T.vertices) := hT
      rw [Set.not_subset] at hnot
      obtain ⟨v, hvS, hvT⟩ := hnot
      have hvS' : v ∈ S := Finset.mem_coe.mp hvS
      rw [Set.indicator_of_mem hT]
      calc 𝒯 T = ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T := by
            simp [hvT]
        _ ≤ ∑ v' ∈ S, ({T' : G.PartialTreeEmbedding | v' ∉ T'.vertices} :
            Set _).indicator 𝒯 T :=
            Finset.single_le_sum (f := fun v' ↦
              ({T' : G.PartialTreeEmbedding | v' ∉ T'.vertices} : Set _).indicator 𝒯 T)
              (fun _ _ ↦ bot_le) hvS'
    · rw [Set.indicator_of_notMem hT]
      exact bot_le
  have htsum_le : ∑' T : G.PartialTreeEmbedding, E_all.indicator 𝒯 T ≤
      ∑ v ∈ S, ∑' T : G.PartialTreeEmbedding,
        ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T :=
    (tsum_le_tsum hpt).trans_eq (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable)
  have hterm_ne : ∀ v ∈ S,
      ∑' T : G.PartialTreeEmbedding,
        ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} : Set _).indicator 𝒯 T ≠ ⊤ :=
    fun v _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
      ((tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe)
  have hreal_le := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hterm_ne) htsum_le
  rw [ENNReal.toReal_sum hterm_ne] at hreal_le
  calc (∑' T, E_all.indicator 𝒯 T).toReal
      ≤ ∑ v ∈ S, (∑' T, ({T' : G.PartialTreeEmbedding | v ∉ T'.vertices} :
          Set _).indicator 𝒯 T).toReal := hreal_le
    _ ≤ ∑ _v ∈ S, ε :=
        Finset.sum_le_sum fun v _ ↦ pmf_tsum_indicator_not_mem_vertices_le 𝒯 hcov v
    _ = (S.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]

private noncomputable def treeRestrictStep {V : Type*} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (T : G.PartialTreeEmbedding) : Option (G.Walk s t) := by
  classical
  exact if hsub : ∀ x ∈ p.support, x ∈ T.vertices then
    some (T.walk ⟨s, hsub s p.start_mem_support⟩ ⟨t, hsub t p.end_mem_support⟩)
  else none

private lemma treeRestrictStep_of_subset {V : Type*} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (T : G.PartialTreeEmbedding)
    (hsub : ∀ x ∈ p.support, x ∈ T.vertices) :
    treeRestrictStep p T =
      some (T.walk ⟨s, hsub s p.start_mem_support⟩ ⟨t, hsub t p.end_mem_support⟩) := by
  unfold treeRestrictStep
  split_ifs
  rfl

private lemma treeRestrictStep_of_not_subset {V : Type*} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (T : G.PartialTreeEmbedding)
    (hsub : ¬ ∀ x ∈ p.support, x ∈ T.vertices) :
    treeRestrictStep p T = none := by
  unfold treeRestrictStep
  split_ifs
  rfl

private lemma d1Router_subflow_edge_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {𝒯 : PMF G.PartialTreeEmbedding} {s t : V} (Pst : PMF (G.Walk s t))
    (e : Sym2 V) :
    (∑' q : G.Walk s t,
      (Pst.bind fun p ↦ 𝒯.map (treeRestrictStep p)) (some q) * (q.edgeCount e : ℝ≥0∞)) ≤
    ∑ f ∈ G.edgeFinset, walkExpectedEdgeCount Pst f *
      ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
  classical
  calc ∑' q : G.Walk s t,
        (Pst.bind fun p ↦ 𝒯.map (treeRestrictStep p)) (some q) * (q.edgeCount e : ℝ≥0∞)
      = ∑' q : G.Walk s t, ∑' p : G.Walk s t,
          Pst p * ((𝒯.map (treeRestrictStep p)) (some q) * (q.edgeCount e : ℝ≥0∞)) := by
          refine tsum_congr fun q ↦ ?_
          rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun p ↦ mul_assoc _ _ _
    _ = ∑' p : G.Walk s t, Pst p * ∑' q : G.Walk s t,
          (𝒯.map (treeRestrictStep p)) (some q) * (q.edgeCount e : ℝ≥0∞) := by
          rw [tsum_comm]
          exact tsum_congr fun p ↦ ENNReal.tsum_mul_left
    _ = ∑' p : G.Walk s t, ∑' T : G.PartialTreeEmbedding, Pst p *
          match treeRestrictStep p T with
          | none => 0
          | some w => 𝒯 T * (w.edgeCount e : ℝ≥0∞) := by
          refine tsum_congr fun p ↦ ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          refine tsum_congr fun T ↦ ?_
          cases hx : treeRestrictStep p T with
          | none => simp
          | some w =>
            rw [tsum_eq_single w]
            · simp
            · intro q hq
              simp [hq]
    _ ≤ ∑' p : G.Walk s t, ∑' T : G.PartialTreeEmbedding, Pst p *
          (𝒯 T * ∑ f ∈ G.edgeFinset,
            (p.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := by
          refine tsum_le_tsum fun p ↦ tsum_le_tsum fun T ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          by_cases hsub : ∀ x ∈ p.support, x ∈ T.vertices
          · have hs : s ∈ T.vertices := hsub s p.start_mem_support
            have ht : t ∈ T.vertices := hsub t p.end_mem_support
            rw [treeRestrictStep_of_subset p T hsub]
            dsimp only
            gcongr
            exact_mod_cast T.edgeCount_walk_le_sum_partialWalkEdgeCount e p hsub hs ht
          · rw [treeRestrictStep_of_not_subset p T hsub]
            exact bot_le
    _ = ∑ f ∈ G.edgeFinset, walkExpectedEdgeCount Pst f *
          ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
          have hinner : ∀ p : G.Walk s t,
              ∑' T : G.PartialTreeEmbedding, Pst p * (𝒯 T * ∑ f ∈ G.edgeFinset,
                (p.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞)) =
              ∑ f ∈ G.edgeFinset, (Pst p * (p.edgeCount f : ℝ≥0∞)) *
                ∑' T : G.PartialTreeEmbedding, 𝒯 T *
                  (T.partialWalkEdgeCount e f : ℝ≥0∞) := fun p ↦ by
            have hswap_T : ∀ T : G.PartialTreeEmbedding,
                Pst p * (𝒯 T * ∑ f ∈ G.edgeFinset,
                  (p.edgeCount f : ℝ≥0∞) * (T.partialWalkEdgeCount e f : ℝ≥0∞)) =
                ∑ f ∈ G.edgeFinset, (Pst p * (p.edgeCount f : ℝ≥0∞)) *
                  (𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) := fun T ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
            simp_rw [hswap_T, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            exact ENNReal.tsum_mul_left
          simp_rw [hinner, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [walkExpectedEdgeCount_def, ENNReal.tsum_mul_right]

private lemma d1Router_subflow_cong_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) (h : ℕ)
    {β ε α : ℝ} {𝒯 : PMF G.PartialTreeEmbedding} (h𝒯 : IsD1Router G c (β * (h : ℝ)) ε α 𝒯)
    {D : V → V → ℝ} (hD : ∀ s t, 0 ≤ D s t)
    (P : ∀ s t : V, 0 < D s t → PMF (G.Walk s t))
    (hP_cong : ∀ e ∈ G.edgeSet,
      (∑ s : V, ∑ t : V,
        if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) e
        else 0) ≤ optHopCongestion G c h D * ENNReal.ofReal (c e))
    (R : G.HopRoutingScheme) :
    let R' : ∀ s t : V, PMF (Option (G.Walk s t)) := fun s t ↦
      if hst : 0 < D s t then (P s t hst).bind fun p ↦ 𝒯.map (treeRestrictStep p)
      else (R s t).map some
    hopCongestionENN G c (subflowFlowENN G D R') ≤
      ENNReal.ofReal α * optHopCongestion G c h D := by
  classical
  intro R'
  rw [hopCongestionENN_le_iff hc]
  intro e he
  have hflow_le : subflowFlowENN G D R' e ≤
      ∑ f ∈ G.edgeFinset,
        (∑ s : V, ∑ t : V,
          if hst : 0 < D s t then ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) f
          else 0) *
        ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
    rw [subflowFlowENN_def]
    calc ∑ s : V, ∑ t : V, ENNReal.ofReal (D s t) *
            ∑' q : G.Walk s t, R' s t (some q) * (q.edgeCount e : ℝ≥0∞)
        ≤ ∑ s : V, ∑ t : V, ∑ f ∈ G.edgeFinset,
            (if hst : 0 < D s t then
              ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) f
            else 0) *
            ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
          by_cases hst : 0 < D s t
          · simp only [R', hst, ↓reduceDIte]
            calc ENNReal.ofReal (D s t) *
                  ∑' q : G.Walk s t,
                    ((P s t hst).bind fun p ↦ 𝒯.map (treeRestrictStep p)) (some q) *
                      (q.edgeCount e : ℝ≥0∞)
                ≤ ENNReal.ofReal (D s t) * ∑ f ∈ G.edgeFinset,
                    walkExpectedEdgeCount (P s t hst) f *
                      ∑' T : G.PartialTreeEmbedding,
                        𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) :=
                  mul_le_mul_of_nonneg_left (d1Router_subflow_edge_bound (P s t hst) e) bot_le
              _ = ∑ f ∈ G.edgeFinset,
                    (ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) f) *
                      ∑' T : G.PartialTreeEmbedding,
                        𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun _ _ ↦ by ring
          · have hd0 : D s t = 0 := le_antisymm (not_lt.mp hst) (hD s t)
            simp [hd0]
      _ = ∑ f ∈ G.edgeFinset,
            (∑ s : V, ∑ t : V,
              if hst : 0 < D s t then
                ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) f
              else 0) *
            ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
          have hswap1 : ∀ s : V,
              (∑ t : V, ∑ f ∈ G.edgeFinset,
                (if hst : 0 < D s t then
                  ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) f
                else 0) *
                ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞)) =
              ∑ f ∈ G.edgeFinset, ∑ t : V,
                (if hst : 0 < D s t then
                  ENNReal.ofReal (D s t) * walkExpectedEdgeCount (P s t hst) f
                else 0) *
                ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) :=
            fun _ ↦ Finset.sum_comm
          simp_rw [hswap1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  calc subflowFlowENN G D R' e
      ≤ ∑ f ∈ G.edgeFinset,
          (optHopCongestion G c h D * ENNReal.ofReal (c f)) *
            ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
        refine hflow_le.trans (Finset.sum_le_sum fun f hf ↦ ?_)
        gcongr
        exact hP_cong f (mem_edgeFinset.mp hf)
    _ = optHopCongestion G c h D *
          ∑ f ∈ G.edgeFinset, ENNReal.ofReal (c f) *
            ∑' T : G.PartialTreeEmbedding, 𝒯 T * (T.partialWalkEdgeCount e f : ℝ≥0∞) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ optHopCongestion G c h D * (ENNReal.ofReal α * ENNReal.ofReal (c e)) := by
        gcongr
        exact h𝒯.sum_edgeFinset_partialWalkEdgeCount_le he
    _ = (ENNReal.ofReal α * optHopCongestion G c h D) * ENNReal.ofReal (c e) := by ring

/-- **Lemma 4.3**: every $\mathcal{D}^{(1)}$-router `𝒯` on a
finite graph `(G, c)` with positive edge capacities, dilation `β * h` (`1 ≤ h`, `1 ≤ β`), exclusion
probability `ε ≤ 1 / (4h)`, and congestion `α` induces an $h$-hop `(1 / 2)`-subflow routing `R`
with hop stretch `β` and congestion approximation `α`. -/
theorem exists_half_subflowRouting_of_isD1Router {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e) {h : ℕ}
    (hh : 1 ≤ h) {β ε α : ℝ} (hβ : 1 ≤ β) (hε : ε ≤ 1 / (4 * (h : ℝ)))
    {𝒯 : PMF G.PartialTreeEmbedding} (h𝒯 : IsD1Router G c (β * (h : ℝ)) ε α 𝒯) :
    ∃ R : G.HopRoutingScheme, IsHopSubflowRouting G c h (1 / 2) β α R := by
  classical
  have hV : Nonempty V := by
    obtain ⟨T, _⟩ := 𝒯.support_nonempty
    obtain ⟨x⟩ := (inferInstance : Nonempty T.vertices)
    exact ⟨x.1⟩
  have hconn : G.Connected := by
    have hε4 : ε ≤ 1 / 4 := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      exact hε.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    refine { preconnected := fun u v ↦ ?_, nonempty := hV }
    by_contra hnot
    let Su : Set G.PartialTreeEmbedding := {T | u ∈ T.vertices}
    let Sv : Set G.PartialTreeEmbedding := {T | v ∈ T.vertices}
    have hdisj : Disjoint Su Sv := Set.disjoint_left.mpr fun T hu hv ↦
      hnot ⟨T.walk ⟨u, hu⟩ ⟨v, hv⟩⟩
    have hsum_le : ∑' T : G.PartialTreeEmbedding, Su.indicator 𝒯 T +
        ∑' T : G.PartialTreeEmbedding, Sv.indicator 𝒯 T ≤ 1 := by
      rw [← tsum_add, ← 𝒯.tsum_coe]
      refine tsum_le_tsum fun T ↦ ?_
      by_cases hu : T ∈ Su
      · have hv : T ∉ Sv := Set.disjoint_left.mp hdisj hu
        simp [hu, hv]
      · by_cases hv : T ∈ Sv <;> simp [hu, hv]
    have hne : ∑' T : G.PartialTreeEmbedding, Su.indicator 𝒯 T +
        ∑' T : G.PartialTreeEmbedding, Sv.indicator 𝒯 T ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hsum_le
    have hne_u : ∑' T : G.PartialTreeEmbedding, Su.indicator 𝒯 T ≠ ⊤ :=
      (ENNReal.add_ne_top.mp hne).1
    have hne_v : ∑' T : G.PartialTreeEmbedding, Sv.indicator 𝒯 T ≠ ⊤ :=
      (ENNReal.add_ne_top.mp hne).2
    have hreal_le : (∑' T, Su.indicator 𝒯 T).toReal + (∑' T, Sv.indicator 𝒯 T).toReal ≤ 1 := by
      rw [← ENNReal.toReal_add hne_u hne_v]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_le)
    linarith [h𝒯.prob_mem_vertices_ge u, h𝒯.prob_mem_vertices_ge v, hε4]
  let fallback : ∀ u v : V, G.Walk u v := fun u v ↦
    if hed : G.edist u v ≤ h then (exists_isPath_length_le_of_edist_le hed).choose
    else (hconn u v).some
  have hfallback_len : ∀ u v (hed : G.edist u v ≤ h),
      ((fallback u v).length : ℝ) ≤ β * (h : ℝ) := by
    intro u v hed
    simp only [fallback, hed, ↓reduceDIte]
    have hlen : ((exists_isPath_length_le_of_edist_le hed).choose.length : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (exists_isPath_length_le_of_edist_le hed).choose_spec.2
    exact hlen.trans (le_mul_of_one_le_left (Nat.cast_nonneg h) hβ)
  let proj : ∀ u v : V, G.PartialTreeEmbedding → G.Walk u v := fun u v T ↦
    if huv : u ∈ T.vertices ∧ v ∈ T.vertices then T.walk ⟨u, huv.1⟩ ⟨v, huv.2⟩
    else fallback u v
  let R : G.HopRoutingScheme := fun u v ↦ 𝒯.map (proj u v)
  refine ⟨R, by norm_num, hβ, h𝒯.one_le_congestion, ?_, ?_⟩
  · intro s t hst p hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨T, hT, rfl⟩ := hp
    dsimp only [proj]
    split_ifs with huv
    · exact h𝒯.walk_length_le hT ⟨s, huv.1⟩ ⟨t, huv.2⟩
    · exact hfallback_len s t hst
  · intro D hD
    by_cases hreach : ∀ s t, 0 < D s t → G.edist s t ≤ h
    · obtain ⟨_, P, hP_supp, hP_cong⟩ := exists_optimal_walks_optHopCongestion hc h hreach
      let R' : ∀ s t : V, PMF (Option (G.Walk s t)) := fun s t ↦
        if hst : 0 < D s t then (P s t hst).bind fun p ↦ 𝒯.map (treeRestrictStep p)
        else (R s t).map some
      refine ⟨R', fun s t ↦ ?_, d1Router_subflow_cong_le hc h h𝒯 hD P hP_cong R⟩
      by_cases hst : 0 < D s t
      · simp only [R', hst, ↓reduceDIte]
        rw [PMF.isSubdistribution_iff_ennreal]
        refine ⟨fun q ↦ ?_, ?_⟩
        · rw [PMF.bind_apply]
          have hle_pt : ∀ p : G.Walk s t, (𝒯.map (treeRestrictStep p)) (some q) ≤ R s t q :=
            fun p ↦ by
              rw [PMF.map_apply, PMF.map_apply]
              refine tsum_le_tsum fun T ↦ ?_
              by_cases hsub : ∀ x ∈ p.support, x ∈ T.vertices
              · have hs : s ∈ T.vertices := hsub s p.start_mem_support
                have ht : t ∈ T.vertices := hsub t p.end_mem_support
                have hproj : proj s t T = T.walk ⟨s, hs⟩ ⟨t, ht⟩ := by
                  simp only [proj, hs, ht, and_self, ↓reduceDIte]
                rw [treeRestrictStep_of_subset p T hsub, hproj]
                by_cases hq : q = T.walk ⟨s, hs⟩ ⟨t, ht⟩
                · subst hq; simp
                · have hsq : some q ≠ some (T.walk ⟨s, hs⟩ ⟨t, ht⟩) := fun h ↦
                    hq (Option.some.inj h)
                  simp [hq, hsq]
              · rw [treeRestrictStep_of_not_subset p T hsub]
                simp
          calc ∑' p : G.Walk s t, P s t hst p * (𝒯.map (treeRestrictStep p)) (some q)
              ≤ ∑' p : G.Walk s t, P s t hst p * R s t q :=
                tsum_le_tsum fun p ↦ mul_le_mul_of_nonneg_left (hle_pt p) bot_le
            _ = R s t q := by rw [ENNReal.tsum_mul_right, (P s t hst).tsum_coe, one_mul]
        · have hset_eq : ∀ p : G.Walk s t,
              ({T : G.PartialTreeEmbedding | ¬ ∀ x ∈ p.support, x ∈ T.vertices} : Set _) =
              {T : G.PartialTreeEmbedding | ¬ ((p.support.toFinset : Set V) ⊆ T.vertices)} :=
            fun p ↦ by ext T; simp [Set.subset_def]
          have hnone_eq : ((P s t hst).bind fun p ↦ 𝒯.map (treeRestrictStep p)) none =
              ∑' p : G.Walk s t, P s t hst p *
                ∑' T : G.PartialTreeEmbedding,
                  ({T : G.PartialTreeEmbedding |
                    ¬ ∀ x ∈ p.support, x ∈ T.vertices} : Set _).indicator 𝒯 T := by
            rw [PMF.bind_apply]
            refine tsum_congr fun p ↦ congrArg (P s t hst p * ·) ?_
            rw [PMF.map_apply]
            refine tsum_congr fun T ↦ ?_
            by_cases hsub : ∀ x ∈ p.support, x ∈ T.vertices
            · rw [treeRestrictStep_of_subset p T hsub, Set.indicator_of_notMem (not_not.mpr hsub)]
              simp
            · rw [treeRestrictStep_of_not_subset p T hsub, Set.indicator_of_mem hsub]
              simp
          have hpt_none : ∀ p ∈ (P s t hst).support,
              (∑' T : G.PartialTreeEmbedding,
                ({T : G.PartialTreeEmbedding |
                  ¬ ∀ x ∈ p.support, x ∈ T.vertices} : Set _).indicator 𝒯 T) ≤
                ENNReal.ofReal (1 / 2) := fun p hp ↦ by
            rw [hset_eq p]
            have hbound := tsum_indicator_not_subset_le 𝒯
              h𝒯.prob_mem_vertices_ge p.support.toFinset
            have hcard : (p.support.toFinset.card : ℝ) ≤ (h : ℝ) + 1 := by
              have hc1 := List.toFinset_card_le p.support
              rw [Walk.length_support] at hc1
              exact_mod_cast hc1.trans (Nat.add_le_add_right (hP_supp s t hst p hp).2 1)
            have hcalc : (p.support.toFinset.card : ℝ) * ε ≤ 1 / 2 := by
              have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
              have h1 : (p.support.toFinset.card : ℝ) * ε ≤ ((h : ℝ) + 1) * (1 / (4 * (h : ℝ))) :=
                mul_le_mul hcard hε h𝒯.exclusion_pos.le (by positivity)
              have h2 : ((h : ℝ) + 1) * (1 / (4 * (h : ℝ))) ≤ 1 / 2 := by
                rw [mul_one_div, div_le_iff₀ (by positivity)]
                have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
                linarith
              exact h1.trans h2
            have hne : ∑' T : G.PartialTreeEmbedding,
                ({T : G.PartialTreeEmbedding |
                  ¬ ((p.support.toFinset : Set V) ⊆ T.vertices)} :
                  Set _).indicator 𝒯 T ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top
                ((tsum_le_tsum fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq 𝒯.tsum_coe)
            rw [← ENNReal.ofReal_toReal hne]
            exact ENNReal.ofReal_le_ofReal (hbound.trans hcalc)
          have hnone_le : ((P s t hst).bind fun p ↦ 𝒯.map (treeRestrictStep p)) none ≤
              ENNReal.ofReal (1 / 2) := by
            rw [hnone_eq]
            calc ∑' p : G.Walk s t, P s t hst p * ∑' T : G.PartialTreeEmbedding,
                  ({T : G.PartialTreeEmbedding |
                    ¬ ∀ x ∈ p.support, x ∈ T.vertices} : Set _).indicator 𝒯 T
                ≤ ∑' p : G.Walk s t, P s t hst p * ENNReal.ofReal (1 / 2) := by
                  refine tsum_le_tsum fun p ↦ ?_
                  by_cases hp : p ∈ (P s t hst).support
                  · exact mul_le_mul_of_nonneg_left (hpt_none p hp) bot_le
                  · simp [((P s t hst).apply_eq_zero_iff p).2 hp]
              _ = ENNReal.ofReal (1 / 2) := by
                  rw [ENNReal.tsum_mul_right, (P s t hst).tsum_coe, one_mul]
          exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hnone_le
      · simp only [R', hst, ↓reduceDIte]
        exact (PMF.isSubdistribution_map_some (R s t)).mono (by norm_num)
    · push Not at hreach
      obtain ⟨s, t, hst, hed⟩ := hreach
      refine ⟨fun u v ↦ (R u v).map some,
        fun u v ↦ (PMF.isSubdistribution_map_some (R u v)).mono (by norm_num), ?_⟩
      rw [optHopCongestion_eq_top_of_lt_edist G c hst hed,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith [h𝒯.one_le_congestion])).ne']
      exact le_top

end D1RouterToSubflow

end Papers.«arxiv_2011_10446»
