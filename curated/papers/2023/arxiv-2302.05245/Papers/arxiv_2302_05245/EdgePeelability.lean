module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Count-min
   sketch with variable number of hash functions: an experimental study", arXiv:2302.05245,
   https://arxiv.org/abs/2302.05245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05245.LocalPeeling

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcritical Edge Peelability and Local Ball Bounds

This module derives the subcritical edge peelability and local-neighborhood size bound for mixed
random hash hypergraphs below the peelability threshold `peelabilityThreshold k₁ k₂ α` by
combining:

1. `tendsto_eventProb_forall_vertTreeSurv` at `s = 1` (from `LocalPeeling`),
2. `vertTreeSurv_of_mem_peelIter_of_no_witnessCycle` (from `TreeSurvival`), and
3. `eventProb_hasWitnessCycle_le` and `eventProb_card_edgeBall_gt_le` (from `LocalStructure`).

## Main results

* `Papers.arxiv_2302_05245.exists_peel_round_and_ball_bound`: below the mixed peelability
  threshold `peelabilityThreshold k₁ k₂ α`, there exist constants `r, M` (independent of `|V|`)
  such that for every fixed edge `e₀`, the probability that `e₀` fails to peel within `r` rounds
  or has radius-`r` edge neighborhood larger than `M` is at most `δ` for all sufficiently large
  vertex sets `V`.
-/

open scoped BigOperators Finset
open Filter Topology

public section

namespace Papers.arxiv_2302_05245

section EdgePeelability

private def splitEdgeInlEquiv {V : Type*} {m₁ m₂ k₁ k₂ : ℕ} (i₀ : Fin m₁)
    (eRem : {i : Fin m₁ // i ≠ i₀} ≃ Fin (m₁ - 1)) :
    MixedHashMap V m₁ m₂ k₁ k₂ ≃ (Fin k₁ → V) × MixedHashMap V (m₁ - 1) m₂ k₁ k₂ where
  toFun h := (h.1 i₀, (fun j => h.1 (eRem.symm j).1, h.2))
  invFun p := (fun i => if hi : i = i₀ then p.1 else p.2.1 (eRem ⟨i, hi⟩), p.2.2)
  left_inv h := by
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only
    split_ifs with hi
    · subst hi; rfl
    · simp
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) rfl)
    · simp
    · dsimp only
      split_ifs with hi
      · exact absurd hi (eRem.symm j).2
      · simp

private def splitEdgeInrEquiv {V : Type*} {m₁ m₂ k₁ k₂ : ℕ} (i₀ : Fin m₂)
    (eRem : {i : Fin m₂ // i ≠ i₀} ≃ Fin (m₂ - 1)) :
    MixedHashMap V m₁ m₂ k₁ k₂ ≃ (Fin k₂ → V) × MixedHashMap V m₁ (m₂ - 1) k₁ k₂ where
  toFun h := (h.2 i₀, (h.1, fun j => h.2 (eRem.symm j).1))
  invFun p := (p.2.1, fun i => if hi : i = i₀ then p.1 else p.2.2 (eRem ⟨i, hi⟩))
  left_inv h := by
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only
    split_ifs with hi
    · subst hi; rfl
    · simp
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext rfl (funext fun j => ?_))
    · simp
    · dsimp only
      split_ifs with hi
      · exact absurd hi (eRem.symm j).2
      · simp

private lemma card_subtype_ne_fin {m : ℕ} (i₀ : Fin m) :
    Fintype.card {i : Fin m // i ≠ i₀} = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  simp

private lemma eraseEdge_eq_mapEdges_inl {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (i₀ : Fin m₁) (eRem : {i : Fin m₁ // i ≠ i₀} ≃ Fin (m₁ - 1))
    (f₀ : Fin k₁ → V) (h' : MixedHashMap V (m₁ - 1) m₂ k₁ k₂) :
    let ψ : (Fin (m₁ - 1) ⊕ Fin m₂) ↪ (Fin m₁ ⊕ Fin m₂) :=
      { toFun := Sum.elim (fun j => Sum.inl (eRem.symm j).1) Sum.inr
        inj' := fun a b hEq => by
          cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr] at hEq
          · exact congrArg Sum.inl (eRem.symm.injective (Subtype.ext (Sum.inl.inj hEq)))
          · cases hEq
          · cases hEq
          · exact congrArg Sum.inr (Sum.inr.inj hEq) }
    eraseEdge ((splitEdgeInlEquiv i₀ eRem).symm (f₀, h')).toMultiHypergraph (Sum.inl i₀) =
      mapEdges ψ h'.toMultiHypergraph := by
  classical
  intro ψ
  let h := (splitEdgeInlEquiv i₀ eRem).symm (f₀, h')
  apply MultiHypergraph.ext
  · simp [eraseEdge_verts, mapEdges_verts, MixedHashMap.toMultiHypergraph_verts]
  · ext e
    rw [mem_eraseEdge_edges_iff, mapEdges_edges, Finset.mem_map,
      MixedHashMap.toMultiHypergraph_edges, MixedHashMap.toMultiHypergraph_edges]
    cases e with
    | inl i =>
      constructor
      · rintro ⟨hne, _⟩
        have hi : i ≠ i₀ := fun hEq => hne (congrArg Sum.inl hEq)
        refine ⟨Sum.inl (eRem ⟨i, hi⟩), Finset.mem_univ _, ?_⟩
        change Sum.inl (eRem.symm (eRem ⟨i, hi⟩)).1 = Sum.inl i
        simp
      · rintro ⟨x, _, hx⟩
        refine ⟨fun hEq => ?_, Finset.mem_univ _⟩
        cases x with
        | inl j => exact (eRem.symm j).2 (Sum.inl.inj (hx.trans hEq))
        | inr j => cases hx
    | inr j =>
      exact ⟨fun _ => ⟨Sum.inr j, Finset.mem_univ _, rfl⟩,
        fun _ => ⟨(by intro hEq; cases hEq), Finset.mem_univ _⟩⟩
  · funext e
    cases e with
    | inl i =>
      by_cases hi : i = i₀
      · subst hi
        have hnot : Sum.inl i ∉ (mapEdges ψ h'.toMultiHypergraph).edges := by
          rw [mapEdges_edges, Finset.mem_map]
          rintro ⟨x, _, hx⟩
          cases x with
          | inl j => exact (eRem.symm j).2 (Sum.inl.inj hx)
          | inr j => cases hx
        have hnot2 : Sum.inl i ∉ (eraseEdge h.toMultiHypergraph (Sum.inl i)).edges := by
          rw [mem_eraseEdge_edges_iff]; simp
        rw [(eraseEdge h.toMultiHypergraph (Sum.inl i)).inc_eq_empty_of_notMem hnot2,
          (mapEdges ψ h'.toMultiHypergraph).inc_eq_empty_of_notMem hnot]
      · have hne : (Sum.inl i : Fin m₁ ⊕ Fin m₂) ≠ Sum.inl i₀ := fun hEq => hi (Sum.inl.inj hEq)
        have hpsi : Sum.inl i = ψ (Sum.inl (eRem ⟨i, hi⟩)) := by
          change Sum.inl i = Sum.inl (eRem.symm (eRem ⟨i, hi⟩)).1
          simp
        rw [eraseEdge_inc_of_ne hne, hpsi, mapEdges_inc_apply]
        ext v
        rw [← hpsi, MixedHashMap.mem_inc_inl_iff, MixedHashMap.mem_inc_inl_iff]
        simp [splitEdgeInlEquiv, hi]
    | inr j =>
      have hne : (Sum.inr j : Fin m₁ ⊕ Fin m₂) ≠ Sum.inl i₀ := by intro hEq; cases hEq
      have hpsi : (Sum.inr j : Fin m₁ ⊕ Fin m₂) = ψ (Sum.inr j) := rfl
      rw [eraseEdge_inc_of_ne hne, hpsi, mapEdges_inc_apply, ← hpsi]
      ext v
      rw [MixedHashMap.mem_inc_inr_iff, MixedHashMap.mem_inc_inr_iff]
      simp [splitEdgeInlEquiv]

private lemma eraseEdge_eq_mapEdges_inr {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (i₀ : Fin m₂) (eRem : {i : Fin m₂ // i ≠ i₀} ≃ Fin (m₂ - 1))
    (f₀ : Fin k₂ → V) (h' : MixedHashMap V m₁ (m₂ - 1) k₁ k₂) :
    let ψ : (Fin m₁ ⊕ Fin (m₂ - 1)) ↪ (Fin m₁ ⊕ Fin m₂) :=
      { toFun := Sum.elim Sum.inl (fun j => Sum.inr (eRem.symm j).1)
        inj' := fun a b hEq => by
          cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr] at hEq
          · exact congrArg Sum.inl (Sum.inl.inj hEq)
          · cases hEq
          · cases hEq
          · exact congrArg Sum.inr (eRem.symm.injective (Subtype.ext (Sum.inr.inj hEq))) }
    eraseEdge ((splitEdgeInrEquiv i₀ eRem).symm (f₀, h')).toMultiHypergraph (Sum.inr i₀) =
      mapEdges ψ h'.toMultiHypergraph := by
  classical
  intro ψ
  let h := (splitEdgeInrEquiv i₀ eRem).symm (f₀, h')
  apply MultiHypergraph.ext
  · simp [eraseEdge_verts, mapEdges_verts, MixedHashMap.toMultiHypergraph_verts]
  · ext e
    rw [mem_eraseEdge_edges_iff, mapEdges_edges, Finset.mem_map,
      MixedHashMap.toMultiHypergraph_edges, MixedHashMap.toMultiHypergraph_edges]
    cases e with
    | inl j =>
      exact ⟨fun _ => ⟨Sum.inl j, Finset.mem_univ _, rfl⟩,
        fun _ => ⟨(by intro hEq; cases hEq), Finset.mem_univ _⟩⟩
    | inr i =>
      constructor
      · rintro ⟨hne, _⟩
        have hi : i ≠ i₀ := fun hEq => hne (congrArg Sum.inr hEq)
        refine ⟨Sum.inr (eRem ⟨i, hi⟩), Finset.mem_univ _, ?_⟩
        change Sum.inr (eRem.symm (eRem ⟨i, hi⟩)).1 = Sum.inr i
        simp
      · rintro ⟨x, _, hx⟩
        refine ⟨fun hEq => ?_, Finset.mem_univ _⟩
        cases x with
        | inl j => cases hx
        | inr j => exact (eRem.symm j).2 (Sum.inr.inj (hx.trans hEq))
  · funext e
    cases e with
    | inl j =>
      have hne : (Sum.inl j : Fin m₁ ⊕ Fin m₂) ≠ Sum.inr i₀ := by intro hEq; cases hEq
      have hpsi : (Sum.inl j : Fin m₁ ⊕ Fin m₂) = ψ (Sum.inl j) := rfl
      rw [eraseEdge_inc_of_ne hne, hpsi, mapEdges_inc_apply, ← hpsi]
      ext v
      rw [MixedHashMap.mem_inc_inl_iff, MixedHashMap.mem_inc_inl_iff]
      simp [splitEdgeInrEquiv]
    | inr i =>
      by_cases hi : i = i₀
      · subst hi
        have hnot : Sum.inr i ∉ (mapEdges ψ h'.toMultiHypergraph).edges := by
          rw [mapEdges_edges, Finset.mem_map]
          rintro ⟨x, _, hx⟩
          cases x with
          | inl j => cases hx
          | inr j => exact (eRem.symm j).2 (Sum.inr.inj hx)
        have hnot2 : Sum.inr i ∉ (eraseEdge h.toMultiHypergraph (Sum.inr i)).edges := by
          rw [mem_eraseEdge_edges_iff]; simp
        rw [(eraseEdge h.toMultiHypergraph (Sum.inr i)).inc_eq_empty_of_notMem hnot2,
          (mapEdges ψ h'.toMultiHypergraph).inc_eq_empty_of_notMem hnot]
      · have hne : (Sum.inr i : Fin m₁ ⊕ Fin m₂) ≠ Sum.inr i₀ := fun hEq => hi (Sum.inr.inj hEq)
        have hpsi : Sum.inr i = ψ (Sum.inr (eRem ⟨i, hi⟩)) := by
          change Sum.inr i = Sum.inr (eRem.symm (eRem ⟨i, hi⟩)).1
          simp
        rw [eraseEdge_inc_of_ne hne, hpsi, mapEdges_inc_apply]
        ext v
        rw [← hpsi, MixedHashMap.mem_inc_inr_iff, MixedHashMap.mem_inc_inr_iff]
        simp [splitEdgeInrEquiv, hi]

private lemma expect_le_const_of_nonempty {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    {f : ι → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    (𝔼 x : ι, f x) ≤ c := by
  rw [Fintype.expect_eq_sum_div_card]
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  rw [div_le_iff₀ hpos]
  calc ∑ x : ι, f x ≤ ∑ _x : ι, c := Finset.sum_le_sum fun x _ => h x
    _ = (Fintype.card ι : ℝ) * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = c * (Fintype.card ι : ℝ) := mul_comm _ _

/-- **Subcritical edge-peelability and local ball bound**: for arities `k₁, k₂ ≥ 2`, mixing
fraction `α ∈ [0, 1]`, and subcritical load `0 ≤ lam < peelabilityThreshold k₁ k₂ α`, there exist
constants `r, M` (independent of `|V|`) and `δ_m > 0`, `n₀ > 0` such that whenever `|V| ≥ n₀` and
the type densities `m₁ / |V|`, `m₂ / |V|` are within `δ_m` of `lam * α` and `lam * (1 - α)`,
every fixed edge `e₀` fails to peel within `r` rounds or has radius-`r` edge neighborhood larger
than `M` with probability at most `δ`. -/
theorem exists_peel_round_and_ball_bound.{u} (k₁ k₂ : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam0 : 0 ≤ lam)
    (hlam_lt : lam < peelabilityThreshold k₁ k₂ α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r M : ℕ) (δ_m : ℝ) (n₀ : ℕ), 0 < M ∧ 0 < δ_m ∧ 0 < n₀ ∧
      ∀ (V : Type u) [Fintype V], n₀ ≤ Fintype.card V →
        ∀ (m₁ m₂ : ℕ),
          |(m₁ : ℝ) / (Fintype.card V : ℝ) - lam * α| ≤ δ_m →
          |(m₂ : ℝ) / (Fintype.card V : ℝ) - lam * (1 - α)| ≤ δ_m →
          ∀ (e₀ : Fin m₁ ⊕ Fin m₂),
            eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
              e₀ ∈ (peelIter h.toMultiHypergraph r).edges ∨
                M < #(edgeBall h.toMultiHypergraph r e₀)) ≤ δ := by
  have hδ8 : 0 < δ / 8 := by positivity
  have hδ4 : 0 < δ / 4 := by positivity
  -- Step 1: Choose depth `r` so that `peelingSeq k₁ k₂ α lam r ≤ δ / 8`.
  have htend := tendsto_peelingSeq_zero hk₁ hk₂ hα0 hα1 hlam0 hlam_lt
  rcases Metric.tendsto_atTop.mp htend (δ / 8) hδ8 with ⟨r, hr⟩
  have hqr_le : peelingSeq k₁ k₂ α lam r ≤ δ / 8 := by
    have h0 := hr r le_rfl
    have hnn := (peelingSeq_mem_Icc (k₁ := k₁) (k₂ := k₂) hα0 hα1 hlam0 r).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
    exact h0.le
  -- Step 2: Apply single-vertex (`s = 1`) local peeling convergence at depth `r`.
  rcases tendsto_eventProb_forall_vertTreeSurv.{u} k₁ k₂ hk₁ hk₂ hα0 hα1 hlam0 r 1 hδ8 with
    ⟨δ₁, hδ₁, n₁, hn₁, hsurv⟩
  let δ_m : ℝ := min (δ₁ / 2) 1
  have hδm_pos : 0 < δ_m := lt_min (half_pos hδ₁) one_pos
  -- Step 3: Choose ball-size threshold `M` and size lower bounds `n_cyc`, `n_shift`.
  let Cball : ℝ :=
    ∑ L ∈ Finset.range (r + 1), ((lam + 2) * ((max k₁ k₂ : ℕ) : ℝ) ^ 2) ^ L
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Cball / (δ / 4))
  let M : ℕ := max M₀ 1
  have hM_pos : 0 < M := by omega
  let Ccyc : ℝ :=
    ∑ L ∈ Finset.Icc 1 (r + 1),
      (L : ℝ) * ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * L + 2) * (lam + 2) ^ L
  obtain ⟨n_cyc, hn_cyc⟩ := exists_nat_gt (Ccyc / (δ / 4))
  obtain ⟨n_shift, hn_shift⟩ := exists_nat_gt (2 / δ₁)
  let n₀ : ℕ := max (max n₁ 1) (max n_cyc n_shift)
  refine ⟨r, M, δ_m, n₀, hM_pos, hδm_pos, by omega, fun V _ hn m₁ m₂ hm₁ hm₂ e₀ => ?_⟩
  classical
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hδm_le1 : δ_m ≤ 1 := min_le_right _ _
  have hδm_half : δ_m ≤ δ₁ / 2 := min_le_left _ _
  have hsum_ratio : (((m₁ + m₂ : ℕ) : ℝ) / (n : ℝ)) ≤ lam + 2 := by
    have h1 : (m₁ : ℝ) / (n : ℝ) ≤ lam * α + 1 := by linarith [(abs_le.mp (hm₁.trans hδm_le1)).2]
    have h2 : (m₂ : ℝ) / (n : ℝ) ≤ lam * (1 - α) + 1 := by
      linarith [(abs_le.mp (hm₂.trans hδm_le1)).2]
    push_cast
    rw [add_div]
    linarith
  -- Bound 1: Markov tail on `#(edgeBall H r e₀)` is `≤ δ / 4`.
  have hball_le :
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        M < #(edgeBall h.toMultiHypergraph r e₀)) ≤ δ / 4 := by
    have hmk := eventProb_card_edgeBall_gt_le (V := V) m₁ m₂ k₁ k₂ r M hM_pos e₀
    have hsum_le :
        (∑ L ∈ Finset.range (r + 1),
          (((m₁ + m₂ : ℕ) : ℝ) * ((max k₁ k₂ : ℕ) : ℝ) ^ 2 / (n : ℝ)) ^ L) ≤ Cball := by
      refine Finset.sum_le_sum fun L _ => pow_le_pow_left₀ (by positivity) ?_ L
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hsum_ratio (by positivity)
    have hM_gt : Cball / (δ / 4) < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_left _ _))
    have hdiv_le : Cball / (M : ℝ) ≤ δ / 4 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have h1 := (div_lt_iff₀ hδ4).mp hM_gt
      linarith
    exact hmk.trans ((div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg M)).trans hdiv_le)
  -- Bound 2: Local witness cycle probability is `≤ δ / 4`.
  have hcyc_le :
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        HasWitnessCycle h.toMultiHypergraph r e₀) ≤ δ / 4 := by
    have hwc := eventProb_hasWitnessCycle_le (V := V) m₁ m₂ k₁ k₂ r e₀
    have hsum_le :
        (∑ L ∈ Finset.Icc 1 (r + 1),
          (L : ℝ) * ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * L + 2) *
            (((m₁ + m₂ : ℕ) : ℝ) / (n : ℝ)) ^ L) ≤ Ccyc := by
      refine Finset.sum_le_sum fun L _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_ratio L) (by positivity)
    have h1 : (1 / (n : ℝ)) *
        (∑ L ∈ Finset.Icc 1 (r + 1),
          (L : ℝ) * ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * L + 2) *
            (((m₁ + m₂ : ℕ) : ℝ) / (n : ℝ)) ^ L) ≤ Ccyc / (n : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hsum_le hn_pos.le
    have hn_gt : Ccyc / (δ / 4) < (n : ℝ) :=
      lt_of_lt_of_le hn_cyc (Nat.cast_le.mpr (by omega))
    have h2 : Ccyc / (n : ℝ) ≤ δ / 4 := by
      rw [div_le_iff₀ hn_pos]
      have h3 := (div_lt_iff₀ hδ4).mp hn_gt
      linarith
    exact hwc.trans (h1.trans h2)
  -- Helper: subtracting 1 edge keeps the density within `δ₁`.
  have hinv_le : (1 : ℝ) / (n : ℝ) ≤ δ₁ / 2 := by
    have hn_gt : 2 / δ₁ < (n : ℝ) := lt_of_lt_of_le hn_shift (Nat.cast_le.mpr (by omega))
    rw [div_le_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ hδ₁).mp hn_gt
    linarith
  have hsub_one_close : ∀ (m : ℕ) (c : ℝ), 1 ≤ m → |(m : ℝ) / (n : ℝ) - c| ≤ δ_m →
      |((m - 1 : ℕ) : ℝ) / (n : ℝ) - c| ≤ δ₁ := by
    intro m c hm1 hm_c
    rw [Nat.cast_sub hm1, Nat.cast_one, sub_div]
    have hrew : (m : ℝ) / (n : ℝ) - 1 / (n : ℝ) - c = ((m : ℝ) / (n : ℝ) - c) - 1 / (n : ℝ) := by
      ring
    rw [hrew]
    have htri := abs_sub ((m : ℝ) / (n : ℝ) - c) (1 / (n : ℝ))
    have h1n : |1 / (n : ℝ)| = 1 / (n : ℝ) := abs_of_nonneg (by positivity)
    linarith [htri, h1n, hm_c.trans hδm_half, hinv_le]
  -- Bound 3: Probability that `e₀ ∈ (peelIter H r).edges` without a witness cycle is `≤ δ / 4`.
  have hpeel_no_cyc :
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        e₀ ∈ (peelIter h.toMultiHypergraph r).edges ∧
          ¬ HasWitnessCycle h.toMultiHypergraph r e₀) ≤ δ / 4 := by
    cases e₀ with
    | inl i₀ =>
      have hm1_pos : 1 ≤ m₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
      let eRem : {i : Fin m₁ // i ≠ i₀} ≃ Fin (m₁ - 1) :=
        Fintype.equivFinOfCardEq (card_subtype_ne_fin i₀)
      let eSplit := splitEdgeInlEquiv (V := V) (m₂ := m₂) (k₁ := k₁) (k₂ := k₂) i₀ eRem
      have hmono :
          eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
            Sum.inl i₀ ∈ (peelIter h.toMultiHypergraph r).edges ∧
              ¬ HasWitnessCycle h.toMultiHypergraph r (Sum.inl i₀)) ≤
          eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
            VertTreeSurv (eraseEdge h.toMultiHypergraph (Sum.inl i₀)) r
              (h.1 i₀ ⟨0, by omega⟩)) := by
        refine eventProb_mono fun h ⟨hpeel, hno⟩ => ?_
        have hv : h.1 i₀ ⟨0, by omega⟩ ∈ h.toMultiHypergraph.inc (Sum.inl i₀) :=
          (MixedHashMap.mem_inc_inl_iff h i₀ _).mpr ⟨⟨0, by omega⟩, rfl⟩
        exact vertTreeSurv_of_mem_peelIter_of_no_witnessCycle hpeel hno hv
      refine hmono.trans ?_
      rw [← eventProb_equiv eSplit.symm, eventProb_prod_eq_expect]
      have hfne : Nonempty (Fin k₁ → V) := ⟨fun _ => Classical.arbitrary V⟩
      refine expect_le_const_of_nonempty hfne fun f₀ => ?_
      let v₀ : V := f₀ ⟨0, by omega⟩
      let w1 : Fin 1 ↪ V := ⟨fun _ => v₀, fun a b _ => Subsingleton.elim a b⟩
      have hcongr :
          eventProb (fun h' : MixedHashMap V (m₁ - 1) m₂ k₁ k₂ =>
            VertTreeSurv
              (eraseEdge ((eSplit.symm (f₀, h')).toMultiHypergraph) (Sum.inl i₀)) r
              ((eSplit.symm (f₀, h')).1 i₀ ⟨0, by omega⟩)) =
          eventProb (fun h' : MixedHashMap V (m₁ - 1) m₂ k₁ k₂ =>
            ∀ i : Fin 1, VertTreeSurv h'.toMultiHypergraph r (w1 i)) := by
        refine eventProb_congr fun h' => ?_
        have hslot : (eSplit.symm (f₀, h')).1 i₀ ⟨0, by omega⟩ = v₀ := by
          simp [eSplit, splitEdgeInlEquiv, v₀]
        rw [hslot, eraseEdge_eq_mapEdges_inl i₀ eRem f₀ h', vertTreeSurv_mapEdges_iff]
        constructor
        · intro h i
          have h0 : w1 i = v₀ := rfl
          rw [h0]; exact h
        · intro h
          have h0 : w1 0 = v₀ := rfl
          rw [← h0]; exact h 0
      rw [hcongr]
      have hconv := hsurv V (by omega) (m₁ - 1) m₂
        (hsub_one_close m₁ (lam * α) hm1_pos hm₁) (hm₂.trans (hδm_half.trans (by linarith))) w1
      rw [pow_one] at hconv
      linarith [(abs_le.mp hconv).2, hqr_le]
    | inr i₀ =>
      have hm2_pos : 1 ≤ m₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
      let eRem : {i : Fin m₂ // i ≠ i₀} ≃ Fin (m₂ - 1) :=
        Fintype.equivFinOfCardEq (card_subtype_ne_fin i₀)
      let eSplit := splitEdgeInrEquiv (V := V) (m₁ := m₁) (k₁ := k₁) (k₂ := k₂) i₀ eRem
      have hmono :
          eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
            Sum.inr i₀ ∈ (peelIter h.toMultiHypergraph r).edges ∧
              ¬ HasWitnessCycle h.toMultiHypergraph r (Sum.inr i₀)) ≤
          eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
            VertTreeSurv (eraseEdge h.toMultiHypergraph (Sum.inr i₀)) r
              (h.2 i₀ ⟨0, by omega⟩)) := by
        refine eventProb_mono fun h ⟨hpeel, hno⟩ => ?_
        have hv : h.2 i₀ ⟨0, by omega⟩ ∈ h.toMultiHypergraph.inc (Sum.inr i₀) :=
          (MixedHashMap.mem_inc_inr_iff h i₀ _).mpr ⟨⟨0, by omega⟩, rfl⟩
        exact vertTreeSurv_of_mem_peelIter_of_no_witnessCycle hpeel hno hv
      refine hmono.trans ?_
      rw [← eventProb_equiv eSplit.symm, eventProb_prod_eq_expect]
      have hfne : Nonempty (Fin k₂ → V) := ⟨fun _ => Classical.arbitrary V⟩
      refine expect_le_const_of_nonempty hfne fun f₀ => ?_
      let v₀ : V := f₀ ⟨0, by omega⟩
      let w1 : Fin 1 ↪ V := ⟨fun _ => v₀, fun a b _ => Subsingleton.elim a b⟩
      have hcongr :
          eventProb (fun h' : MixedHashMap V m₁ (m₂ - 1) k₁ k₂ =>
            VertTreeSurv
              (eraseEdge ((eSplit.symm (f₀, h')).toMultiHypergraph) (Sum.inr i₀)) r
              ((eSplit.symm (f₀, h')).2 i₀ ⟨0, by omega⟩)) =
          eventProb (fun h' : MixedHashMap V m₁ (m₂ - 1) k₁ k₂ =>
            ∀ i : Fin 1, VertTreeSurv h'.toMultiHypergraph r (w1 i)) := by
        refine eventProb_congr fun h' => ?_
        have hslot : (eSplit.symm (f₀, h')).2 i₀ ⟨0, by omega⟩ = v₀ := by
          simp [eSplit, splitEdgeInrEquiv, v₀]
        rw [hslot, eraseEdge_eq_mapEdges_inr i₀ eRem f₀ h', vertTreeSurv_mapEdges_iff]
        constructor
        · intro h i
          have h0 : w1 i = v₀ := rfl
          rw [h0]; exact h
        · intro h
          have h0 : w1 0 = v₀ := rfl
          rw [← h0]; exact h 0
      rw [hcongr]
      have hconv := hsurv V (by omega) m₁ (m₂ - 1)
        (hm₁.trans (hδm_half.trans (by linarith)))
        (hsub_one_close m₂ (lam * (1 - α)) hm2_pos hm₂) w1
      rw [pow_one] at hconv
      linarith [(abs_le.mp hconv).2, hqr_le]
  -- Combine all three bounds by union bound.
  have hpeel_le :
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        e₀ ∈ (peelIter h.toMultiHypergraph r).edges) ≤ δ / 2 := by
    have hsplit :
        eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
          e₀ ∈ (peelIter h.toMultiHypergraph r).edges) ≤
        eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
          HasWitnessCycle h.toMultiHypergraph r e₀ ∨
            (e₀ ∈ (peelIter h.toMultiHypergraph r).edges ∧
              ¬ HasWitnessCycle h.toMultiHypergraph r e₀)) :=
      eventProb_mono fun h hp => by
        by_cases hc : HasWitnessCycle h.toMultiHypergraph r e₀
        · exact Or.inl hc
        · exact Or.inr ⟨hp, hc⟩
    exact hsplit.trans ((eventProb_or_le _ _).trans (by linarith))
  exact (eventProb_or_le _ _).trans (by linarith)

end EdgePeelability

end Papers.arxiv_2302_05245
