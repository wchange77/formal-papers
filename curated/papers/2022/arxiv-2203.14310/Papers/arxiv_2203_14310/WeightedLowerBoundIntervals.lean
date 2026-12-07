module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.Defs
public import Papers.arxiv_2203_14310.WeightedLowerBoundClique
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static Interval Reduction from Layered `(2ℓ + 1)`-Cycle to WIS (Appendix B)

This module formalizes the static weighted-interval gadget of Appendix B (`main.tex:1387-1427`):

- All coordinates of `main.tex:1395-1403` are shifted by `+1` into `ℕ` so that `[-1, (2ℓ + 1)n)`
  becomes `[0, k * n₀ + 1)` with span `cycleTotalLen k n₀ = k * n₀ + 1`, length multiplier
  `cycleLenWeight k W = k * (W + 1)`, and threshold `(k * n₀ + 1) * k * (W + 1)`.
- `anchorInterval`, `midInterval`, `closeInterval`, `baseIntervalPairs`, `closeIntervalPairs`, and
  exact edge accounting `base_add_sum_close_eq_numEdges`.
- `optWIS_layeredInstance_spec`: exact 1-to-1 correspondence between `k`-cycles through start node
  `s` in `H` and pairwise-compatible subsets of `layeredIntervalSet` of total weight at least
  `cycleThreshold k n₀ W`.

## Main definitions

- `emptyDwisState`, `cycleLenWeight`, `cycleTotalLen`, `cycleThreshold`.
- `anchorInterval`, `midInterval`, `closeInterval`, `baseIntervalPairs`, `closeIntervalPairs`.
- `layeredIntervalSet`, `IsLayeredWeightFn`, `canonicalLayeredWeightFn`.

## Main results

- `base_add_sum_close_eq_numEdges`, `optWIS_layeredInstance_spec`,
  `optWIS_eq_of_isLayeredWeightFn`, `canonicalLayeredWeightFn_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section TilingHelpers

/-- Exact length bound and tiling characterization for a compatible sorted list of `ℕ`-intervals
contained in `[lo, hi)`. -/
private theorem chain_length_le_and_eq_iff (lo hi : ℕ) (xs : List (Interval ℕ))
    (hchain : xs.IsChain (fun I J => I.finish ≤ J.start))
    (hbounds : ∀ I ∈ xs, lo ≤ I.start ∧ I.finish ≤ hi) :
    (xs.map (fun I => I.finish - I.start)).sum ≤ hi - lo ∧
    ((xs.map (fun I => I.finish - I.start)).sum = hi - lo → lo < hi →
      ∃ first rest, xs = first :: rest ∧ first.start = lo ∧
        ((first :: rest).getLast (List.cons_ne_nil _ _)).finish = hi ∧
        xs.IsChain (fun I J => I.finish = J.start)) := by
  induction xs generalizing lo with
  | nil =>
    refine ⟨Nat.zero_le _, fun heq hlt => ?_⟩
    simp only [List.map_nil, List.sum_nil] at heq
    omega
  | cons I rest ih =>
    have hIb := hbounds I (List.mem_cons_self ..)
    have hIlt : I.start < I.finish := I.lt
    cases rest with
    | nil =>
      refine ⟨by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero]; omega, fun heq _ => ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at heq
      refine ⟨I, [], rfl, by omega, by simp; omega, List.IsChain.singleton I⟩
    | cons J tail =>
      have hIJ : I.finish ≤ J.start := (List.isChain_cons_cons.mp hchain).1
      have hchain_tail : (J :: tail).IsChain (fun A B => A.finish ≤ B.start) :=
        (List.isChain_cons_cons.mp hchain).2
      have hbounds_tail : ∀ K ∈ J :: tail, I.finish ≤ K.start ∧ K.finish ≤ hi := by
        intro K hK
        have hKb := hbounds K (List.mem_cons_of_mem I hK)
        refine ⟨?_, hKb.2⟩
        have hstep : ∀ (L : List (Interval ℕ)) (A : Interval ℕ),
            (A :: L).IsChain (fun X Y => X.finish ≤ Y.start) →
            ∀ B ∈ A :: L, A.start ≤ B.start := by
          intro L
          induction L with
          | nil =>
            intro A _ B hB
            simp only [List.mem_singleton] at hB
            rw [hB]
          | cons C L' ihL =>
            intro A hch B hB
            rcases List.mem_cons.mp hB with rfl | hB'
            · exact le_rfl
            · have hAC := (List.isChain_cons_cons.mp hch).1
              have hCB := ihL C (List.isChain_cons_cons.mp hch).2 B hB'
              have hA := A.lt
              omega
        exact le_trans hIJ (hstep tail J hchain_tail K hK)
      obtain ⟨hsum_le, hsum_eq⟩ := ih I.finish hchain_tail hbounds_tail
      have hsum_tail_def :
          ((I :: J :: tail).map (fun K => K.finish - K.start)).sum =
          (I.finish - I.start) + ((J :: tail).map (fun K => K.finish - K.start)).sum := rfl
      have htot_le : ((I :: J :: tail).map (fun K => K.finish - K.start)).sum ≤ hi - lo := by
        rw [hsum_tail_def]; omega
      refine ⟨htot_le, fun heq _ => ?_⟩
      rw [hsum_tail_def] at heq
      have hI_start : I.start = lo := by omega
      have htail_sum : ((J :: tail).map (fun K => K.finish - K.start)).sum = hi - I.finish := by
        omega
      have hIf_lt : I.finish < hi := by
        have hJb := hbounds J (List.mem_cons_of_mem I (List.mem_cons_self ..))
        have hJlt := J.lt
        omega
      obtain ⟨first', rest', hcons', hfirst'_start, hlast', hchain_eq'⟩ :=
        hsum_eq htail_sum hIf_lt
      injection hcons' with hJ_eq htail_eq
      subst hJ_eq; subst htail_eq
      refine ⟨I, J :: tail, rfl, hI_start, ?_, ?_⟩
      · simpa [List.getLast_cons (List.cons_ne_nil J tail)] using hlast'
      · exact List.isChain_cons_cons.mpr ⟨hfirst'_start.symm, hchain_eq'⟩

/-- Sorting a pairwise compatible finset of intervals by `· ≤ ·` yields a chain satisfying
`I.finish ≤ J.start`. -/
private theorem sort_isChain_compatible {T : Finset (Interval ℕ)} (hc : IsCompatibleSet T) :
    (T.sort (· ≤ ·)).IsChain (fun I J => I.finish ≤ J.start) := by
  have hpw_le : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hnodup : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  have hpw_lt : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hpw_le.and hnodup).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hpw_comp : (T.sort (· ≤ ·)).Pairwise (fun I J => I.finish ≤ J.start) := by
    refine List.Pairwise.imp_of_mem ?_ hpw_lt
    intro I J hI hJ hlt
    have hIT : I ∈ T := (Finset.mem_sort _).mp hI
    have hJT : J ∈ T := (Finset.mem_sort _).mp hJ
    have hne : I ≠ J := ne_of_lt hlt
    rcases hc hIT hJT hne with h1 | h2
    · exact h1
    · exfalso
      have hfin : I.finish ≤ J.finish := Interval.finish_le_of_lt hlt
      have hIlt := I.lt
      have hJlt := J.lt
      omega
  exact hpw_comp.isChain

end TilingHelpers

section LayeredIntervalConstruction

/-- Empty initial `DwisState`. -/
@[expose] def emptyDwisState : DwisState := ⟨∅, fun _ => 0⟩

/-- `emptyDwisState` has empty interval set. -/
theorem emptyDwisState_intervals : emptyDwisState.intervals = ∅ := rfl

/-- `emptyDwisState` has identically zero weight function. -/
theorem emptyDwisState_weight : emptyDwisState.weight = fun _ => 0 := rfl

/-- Length multiplier `(2ℓ + 1) * (W + 1) = k * (W + 1)` (`main.tex:1396`). -/
@[expose] def cycleLenWeight (k W : ℕ) : ℕ := k * (W + 1)

/-- Formula for `cycleLenWeight`. -/
theorem cycleLenWeight_eq (k W : ℕ) : cycleLenWeight k W = k * (W + 1) := rfl

/-- Total span of the shifted coordinate domain `[0, k * n₀ + 1)` (`main.tex:1416`). -/
@[expose] def cycleTotalLen (k n₀ : ℕ) : ℕ := k * n₀ + 1

/-- Formula for `cycleTotalLen`. -/
theorem cycleTotalLen_eq (k n₀ : ℕ) : cycleTotalLen k n₀ = k * n₀ + 1 := rfl

/-- Exact threshold `(k * n₀ + 1) * k * (W + 1)` separating full tilings (`k`-cycles) from
non-tilings. -/
@[expose] def cycleThreshold (k n₀ W : ℕ) : ℕ :=
  cycleTotalLen k n₀ * cycleLenWeight k W

/-- Formula for `cycleThreshold`. -/
theorem cycleThreshold_eq (k n₀ W : ℕ) :
    cycleThreshold k n₀ W = cycleTotalLen k n₀ * cycleLenWeight k W := rfl

/-- Anchor interval `[0, s + 1)` representing the guessed start node `s` in layer `0`
(`main.tex:1399`, shifted by `+1`). -/
@[expose] def anchorInterval {n₀ : ℕ} (s : Fin n₀) : Interval ℕ :=
  ⟨0, s.1 + 1, Nat.succ_pos s.1⟩

/-- Base inter-layer edge interval `[p * n₀ + u + 1, (p + 1) * n₀ + v + 1)` for `p < k - 1`
(`main.tex:1395`, shifted by `+1`). -/
@[expose] def midInterval {k n₀ : ℕ} (p : Fin (k - 1)) (u v : Fin n₀) : Interval ℕ :=
  ⟨p.1 * n₀ + u.1 + 1, (p.1 + 1) * n₀ + v.1 + 1, by
    have hu := u.2; rw [add_mul, one_mul]; omega⟩

/-- Closing edge interval `[(k - 1) * n₀ + u + 1, k * n₀ + 1)` for edges from layer `k - 1` to
layer `0` (`main.tex:1402`, shifted by `+1`). -/
@[expose] def closeInterval {k n₀ : ℕ} (hk : 1 ≤ k) (u : Fin n₀) : Interval ℕ :=
  ⟨(k - 1) * n₀ + u.1 + 1, k * n₀ + 1, by
    have hu := u.2
    have hmul : (k - 1) * n₀ + n₀ = k * n₀ := by
      calc (k - 1) * n₀ + n₀ = (k - 1 + 1) * n₀ := by ring
        _ = k * n₀ := by rw [Nat.sub_add_cancel hk]
    omega⟩

/-- Weight of `anchorInterval s`: `(s + 1) * k * (W + 1)` (`main.tex:1400`). -/
@[expose] def anchorWeight (k W : ℕ) {n₀ : ℕ} (s : Fin n₀) : ℕ :=
  (s.1 + 1) * cycleLenWeight k W

/-- Weight of `midInterval p u v` for an edge of weight `w`: `len * k * (W + 1) + (W - w)`
(`main.tex:1396`). -/
@[expose] def midWeight (k n₀ W : ℕ) (p : Fin (k - 1)) (u v : Fin n₀) (w : ℕ) : ℕ :=
  ((midInterval p u v).finish - (midInterval p u v).start) * cycleLenWeight k W + (W - w)

/-- Weight of `closeInterval hk u` for a closing edge of weight `w`: `len * k * (W + 1) + (W - w)`
(`main.tex:1403`). -/
@[expose] def closeWeight (k n₀ W : ℕ) (hk : 1 ≤ k) (u : Fin n₀) (w : ℕ) : ℕ :=
  ((closeInterval hk u).finish - (closeInterval hk u).start) * cycleLenWeight k W + (W - w)

theorem midInterval_injective {k n₀ : ℕ} {p₁ p₂ : Fin (k - 1)} {u₁ u₂ v₁ v₂ : Fin n₀}
    (h : midInterval p₁ u₁ v₁ = midInterval p₂ u₂ v₂) :
    p₁ = p₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hs : p₁.1 * n₀ + u₁.1 + 1 = p₂.1 * n₀ + u₂.1 + 1 := congrArg Interval.start h
  have hf : (p₁.1 + 1) * n₀ + v₁.1 + 1 = (p₂.1 + 1) * n₀ + v₂.1 + 1 := congrArg Interval.finish h
  have hn₀ : 0 < n₀ := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 u₁)
  have hs' : p₁.1 * n₀ + u₁.1 = p₂.1 * n₀ + u₂.1 := by omega
  have hp_eq : p₁.1 = p₂.1 := by
    have h1 : (p₁.1 * n₀ + u₁.1) / n₀ = p₁.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u₁.2, Nat.add_zero]
    have h2 : (p₂.1 * n₀ + u₂.1) / n₀ = p₂.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u₂.2, Nat.add_zero]
    rw [← h1, hs', h2]
  have hp : p₁ = p₂ := Fin.ext hp_eq
  subst hp
  exact ⟨rfl, Fin.ext (by omega), Fin.ext (by omega)⟩

theorem closeInterval_injective {k n₀ : ℕ} {hk : 1 ≤ k} {u₁ u₂ : Fin n₀}
    (h : closeInterval hk u₁ = closeInterval hk u₂) : u₁ = u₂ := by
  have hs : (k - 1) * n₀ + u₁.1 + 1 = (k - 1) * n₀ + u₂.1 + 1 := congrArg Interval.start h
  exact Fin.ext (by omega)

theorem anchorInterval_ne_midInterval {k n₀ : ℕ} (s : Fin n₀) (p : Fin (k - 1)) (u v : Fin n₀) :
    anchorInterval s ≠ midInterval p u v := by
  intro h; have hs := congrArg Interval.start h; simp [anchorInterval, midInterval] at hs

theorem anchorInterval_ne_closeInterval {k n₀ : ℕ} (hk : 1 ≤ k) (s u : Fin n₀) :
    anchorInterval s ≠ closeInterval hk u := by
  intro h; have hs := congrArg Interval.start h; simp [anchorInterval, closeInterval] at hs

theorem midInterval_ne_closeInterval {k n₀ : ℕ} (hk : 1 ≤ k) (p : Fin (k - 1)) (u v u' : Fin n₀) :
    midInterval p u v ≠ closeInterval hk u' := by
  intro h
  have hs := congrArg Interval.start h
  simp only [midInterval, closeInterval] at hs
  have hp : p.1 + 1 ≤ k - 1 := p.2
  have hmul : p.1 * n₀ + n₀ ≤ (k - 1) * n₀ := by
    calc p.1 * n₀ + n₀ = (p.1 + 1) * n₀ := by ring
      _ ≤ (k - 1) * n₀ := Nat.mul_le_mul_right n₀ hp
  have hu := u.2
  omega

/-- All base inter-layer `(interval, weight)` pairs for `H : LayeredCircleGraph k n₀`
(`p < k - 1`). -/
@[expose] def baseIntervalPairs {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) (W : ℕ) :
    List (Interval ℕ × ℕ) :=
  (List.finRange (k - 1)).flatMap fun p =>
    (List.finRange n₀).flatMap fun u =>
      (List.finRange n₀).filterMap fun v =>
        match H.edge ⟨p.1, by omega⟩ u v with
        | some w => some (midInterval p u v, midWeight k n₀ W p u v w)
        | none => none

/-- All closing-edge `(interval, weight)` pairs into start vertex `s` in layer `0`. -/
@[expose] def closeIntervalPairs {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (s : Fin n₀) : List (Interval ℕ × ℕ) :=
  (List.finRange n₀).filterMap fun u =>
    match H.edge ⟨k - 1, by omega⟩ u s with
    | some w => some (closeInterval hk u, closeWeight k n₀ W hk u w)
    | none => none

theorem mem_baseIntervalPairs_iff {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) (W : ℕ)
    (x : Interval ℕ × ℕ) :
    x ∈ baseIntervalPairs H W ↔
      ∃ (p : Fin (k - 1)) (u v : Fin n₀) (w : ℕ),
        H.edge ⟨p.1, by omega⟩ u v = some w ∧
        x = (midInterval p u v, midWeight k n₀ W p u v w) := by
  unfold baseIntervalPairs
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨p, u, v, hv⟩
    cases he : H.edge ⟨p.1, by omega⟩ u v with
    | none => simp [he] at hv
    | some w =>
      simp only [he, Option.some.injEq] at hv
      exact ⟨p, u, v, w, he, hv.symm⟩
  · rintro ⟨p, u, v, w, he, rfl⟩
    exact ⟨p, u, v, by simp [he]⟩

theorem mem_closeIntervalPairs_iff {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (s : Fin n₀) (x : Interval ℕ × ℕ) :
    x ∈ closeIntervalPairs hk H W s ↔
      ∃ (u : Fin n₀) (w : ℕ),
        H.edge ⟨k - 1, by omega⟩ u s = some w ∧
        x = (closeInterval hk u, closeWeight k n₀ W hk u w) := by
  unfold closeIntervalPairs
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    cases he : H.edge ⟨k - 1, by omega⟩ u s with
    | none => simp [he] at hu
    | some w =>
      simp only [he, Option.some.injEq] at hu
      exact ⟨u, w, he, hu.symm⟩
  · rintro ⟨u, w, he, rfl⟩
    exact ⟨u, by simp [he]⟩

theorem nodup_map_fst_baseIntervalPairs {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) (W : ℕ) :
    ((baseIntervalPairs H W).map Prod.fst).Nodup := by
  unfold baseIntervalPairs
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · have hnd : (List.finRange n₀).Nodup := List.nodup_finRange n₀
      rw [List.nodup_iff_injective_getElem]
      -- Direct induction on `List.finRange n₀` via `Nodup.filterMap`
      have hfm : ∀ (L : List (Fin n₀)), L.Nodup →
          ((L.filterMap fun v =>
            match H.edge ⟨p.1, by omega⟩ u v with
            | some w => some (midInterval p u v, midWeight k n₀ W p u v w)
            | none => none).map Prod.fst).Nodup := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons v vs ih =>
          intro hL
          rw [List.nodup_cons] at hL
          simp only [List.filterMap_cons]
          cases H.edge ⟨p.1, by omega⟩ u v with
          | none => exact ih hL.2
          | some w =>
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hL.2⟩
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨⟨I, wt⟩, hpair, hI⟩ := hmem
            rw [List.mem_filterMap] at hpair
            obtain ⟨v', hv', he'⟩ := hpair
            cases heq' : H.edge ⟨p.1, by omega⟩ u v' with
            | none => simp [heq'] at he'
            | some w' =>
              simp only [heq', Option.some.injEq, Prod.mk.injEq] at he'
              have hmid : midInterval p u v' = midInterval p u v := he'.1.trans hI
              have hv_eq := (midInterval_injective hmid).2.2
              exact hL.1 (hv_eq ▸ hv')
      exact (List.nodup_iff_injective_getElem).mp (hfm _ hnd)
    · refine (List.nodup_finRange n₀).imp_of_mem ?_
      intro u₁ u₂ _ _ hne I hI₁ hI₂
      rw [List.mem_map] at hI₁ hI₂
      obtain ⟨⟨I₁, w₁⟩, hm₁, rfl⟩ := hI₁
      obtain ⟨⟨I₂, w₂⟩, hm₂, heq⟩ := hI₂
      rw [List.mem_filterMap] at hm₁ hm₂
      obtain ⟨v₁, _, he₁⟩ := hm₁; obtain ⟨v₂, _, he₂⟩ := hm₂
      cases h1 : H.edge ⟨p.1, by omega⟩ u₁ v₁ with
      | none => simp [h1] at he₁
      | some w₁' =>
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at he₁
        cases h2 : H.edge ⟨p.1, by omega⟩ u₂ v₂ with
        | none => simp [h2] at he₂
        | some w₂' =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at he₂
          have hmid : midInterval p u₁ v₁ = midInterval p u₂ v₂ :=
            he₁.1.trans (heq.symm.trans he₂.1.symm)
          exact hne (midInterval_injective hmid).2.1
  · refine (List.nodup_finRange (k - 1)).imp_of_mem ?_
    intro p₁ p₂ _ _ hne I hI₁ hI₂
    rw [List.mem_map] at hI₁ hI₂
    obtain ⟨⟨I₁, w₁⟩, hm₁, rfl⟩ := hI₁
    obtain ⟨⟨I₂, w₂⟩, hm₂, heq⟩ := hI₂
    rw [List.mem_flatMap] at hm₁ hm₂
    obtain ⟨u₁, _, hm₁⟩ := hm₁; obtain ⟨u₂, _, hm₂⟩ := hm₂
    rw [List.mem_filterMap] at hm₁ hm₂
    obtain ⟨v₁, _, he₁⟩ := hm₁; obtain ⟨v₂, _, he₂⟩ := hm₂
    cases h1 : H.edge ⟨p₁.1, by omega⟩ u₁ v₁ with
    | none => simp [h1] at he₁
    | some w₁' =>
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at he₁
      cases h2 : H.edge ⟨p₂.1, by omega⟩ u₂ v₂ with
      | none => simp [h2] at he₂
      | some w₂' =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at he₂
        have hmid : midInterval p₁ u₁ v₁ = midInterval p₂ u₂ v₂ :=
          he₁.1.trans (heq.symm.trans he₂.1.symm)
        exact hne (midInterval_injective hmid).1

theorem nodup_map_fst_closeIntervalPairs {k n₀ : ℕ} (hk : 1 ≤ k)
    (H : LayeredCircleGraph k n₀) (W : ℕ) (s : Fin n₀) :
    ((closeIntervalPairs hk H W s).map Prod.fst).Nodup := by
  have hfm : ∀ (L : List (Fin n₀)), L.Nodup →
      ((L.filterMap fun u =>
        match H.edge ⟨k - 1, by omega⟩ u s with
        | some w => some (closeInterval hk u, closeWeight k n₀ W hk u w)
        | none => none).map Prod.fst).Nodup := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons u us ih =>
      intro hL
      rw [List.nodup_cons] at hL
      simp only [List.filterMap_cons]
      cases H.edge ⟨k - 1, by omega⟩ u s with
      | none => exact ih hL.2
      | some w =>
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hL.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨I, wt⟩, hpair, hI⟩ := hmem
        rw [List.mem_filterMap] at hpair
        obtain ⟨u', hu', he'⟩ := hpair
        cases heq' : H.edge ⟨k - 1, by omega⟩ u' s with
        | none => simp [heq'] at he'
        | some w' =>
          simp only [heq', Option.some.injEq, Prod.mk.injEq] at he'
          have hcl : closeInterval hk u' = closeInterval hk u := he'.1.trans hI
          exact hL.1 ((closeInterval_injective hcl) ▸ hu')
  exact hfm _ (List.nodup_finRange n₀)

/-- Exact length of `baseIntervalPairs H W`: the number of edges of `H` in layers `p < k - 1`. -/
theorem baseIntervalPairs_length_eq_filter_lt {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) (W : ℕ) :
    (baseIntervalPairs H W).length = (H.edgeSet.filter (fun e => e.1.1 < k - 1)).card := by
  have hnd : (baseIntervalPairs H W).Nodup :=
    List.Nodup.of_map Prod.fst (nodup_map_fst_baseIntervalPairs H W)
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij
    (fun e he =>
      let p : Fin (k - 1) := ⟨e.1.1, (Finset.mem_filter.mp he).2⟩
      (midInterval p e.2.1 e.2.2,
        midWeight k n₀ W p e.2.1 e.2.2 ((H.edge e.1 e.2.1 e.2.2).getD 0)))
    ?_ ?_ ?_
  · intro ⟨p, u, v⟩ he
    rw [Finset.mem_filter, LayeredCircleGraph.mem_edgeSet_iff] at he
    obtain ⟨hsome, hplt⟩ := he
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    rw [List.mem_toFinset, mem_baseIntervalPairs_iff]
    refine ⟨⟨p.1, hplt⟩, u, v, w, ?_, ?_⟩
    · simpa using hw
    · simp [hw]
  · intro ⟨p₁, u₁, v₁⟩ h₁ ⟨p₂, u₂, v₂⟩ h₂ heq
    have hmid : midInterval (k := k) ⟨p₁.1, (Finset.mem_filter.mp h₁).2⟩ u₁ v₁ =
        midInterval (k := k) ⟨p₂.1, (Finset.mem_filter.mp h₂).2⟩ u₂ v₂ := congrArg Prod.fst heq
    obtain ⟨hp, hu, hv⟩ := midInterval_injective hmid
    have hp_val := congrArg Fin.val hp
    dsimp only at hp_val
    exact Prod.ext (Fin.ext hp_val) (Prod.ext hu hv)
  · intro x hx
    rw [List.mem_toFinset, mem_baseIntervalPairs_iff] at hx
    obtain ⟨p, u, v, w, hw, rfl⟩ := hx
    refine ⟨(⟨p.1, by omega⟩, u, v), ?_, ?_⟩
    · rw [Finset.mem_filter, LayeredCircleGraph.mem_edgeSet_iff]
      exact ⟨by simp [hw], p.2⟩
    · simp [hw]

/-- Exact edge accounting: the total number of base intervals plus closing intervals across all
start vertices `s : Fin n₀` equals `H.numEdges`. -/
theorem base_add_sum_close_eq_numEdges {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) :
    (baseIntervalPairs H W).length +
      ∑ s : Fin n₀, (closeIntervalPairs hk H W s).length = H.numEdges := by
  have hbase_card : (baseIntervalPairs H W).length =
      (H.edgeSet.filter (fun e => e.1.1 < k - 1)).card :=
    baseIntervalPairs_length_eq_filter_lt H W
  have hclose_card : ∀ s : Fin n₀, (closeIntervalPairs hk H W s).length =
      (H.edgeSet.filter (fun e => e.1.1 = k - 1 ∧ e.2.2 = s)).card := by
    intro s
    have hnd : (closeIntervalPairs hk H W s).Nodup :=
      List.Nodup.of_map Prod.fst (nodup_map_fst_closeIntervalPairs hk H W s)
    rw [← List.toFinset_card_of_nodup hnd]
    symm
    refine Finset.card_bij
      (fun e _ => (closeInterval hk e.2.1,
        closeWeight k n₀ W hk e.2.1 ((H.edge e.1 e.2.1 e.2.2).getD 0)))
      ?_ ?_ ?_
    · intro ⟨p, u, v⟩ he
      rw [Finset.mem_filter, LayeredCircleGraph.mem_edgeSet_iff] at he
      obtain ⟨hsome, hp, rfl⟩ := he
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      rw [List.mem_toFinset, mem_closeIntervalPairs_iff]
      refine ⟨u, w, ?_, ?_⟩
      · have hp' : (⟨k - 1, by omega⟩ : Fin k) = p := Fin.ext hp.symm
        rw [hp']; exact hw
      · simp [hw]
    · intro ⟨p₁, u₁, v₁⟩ h₁ ⟨p₂, u₂, v₂⟩ h₂ heq
      have hcl : closeInterval hk u₁ = closeInterval hk u₂ := congrArg Prod.fst heq
      have hu := closeInterval_injective hcl
      have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2
      exact Prod.ext (Fin.ext (by omega)) (Prod.ext hu (h1.2.trans h2.2.symm))
    · intro x hx
      rw [List.mem_toFinset, mem_closeIntervalPairs_iff] at hx
      obtain ⟨u, w, hw, rfl⟩ := hx
      refine ⟨(⟨k - 1, by omega⟩, u, s), ?_, ?_⟩
      · rw [Finset.mem_filter, LayeredCircleGraph.mem_edgeSet_iff]
        exact ⟨by simp [hw], rfl, rfl⟩
      · simp [hw]
  have hsum_close : ∑ s : Fin n₀, (closeIntervalPairs hk H W s).length =
      (H.edgeSet.filter (fun e => e.1.1 = k - 1)).card := by
    simp_rw [hclose_card]
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨p, u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨s, h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨v, h1, h2, rfl⟩
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  rw [hbase_card, hsum_close, LayeredCircleGraph.numEdges_eq_card]
  have hdisj : Disjoint (H.edgeSet.filter (fun e => e.1.1 < k - 1))
      (H.edgeSet.filter (fun e => e.1.1 = k - 1)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    have hp := e.1.2
    by_cases hlt : e.1.1 < k - 1
    · exact Or.inl ⟨he, hlt⟩
    · exact Or.inr ⟨he, by omega⟩

/-- Exact static weighted interval set for start node `s : Fin n₀`. -/
@[expose] def layeredIntervalSet {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (s : Fin n₀) : Finset (Interval ℕ) :=
  insert (anchorInterval s)
    (((baseIntervalPairs H W).map Prod.fst).toFinset ∪
     ((closeIntervalPairs hk H W s).map Prod.fst).toFinset)

/-- Explicit union formula for `layeredIntervalSet`. -/
theorem layeredIntervalSet_eq {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (s : Fin n₀) :
    layeredIntervalSet hk H W s =
      insert (anchorInterval s)
        (((baseIntervalPairs H W).map Prod.fst).toFinset ∪
         ((closeIntervalPairs hk H W s).map Prod.fst).toFinset) := rfl

/-- Exact weight specification for `layeredIntervalSet hk H W s`. -/
@[expose] def IsLayeredWeightFn {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (s : Fin n₀) (wf : Interval ℕ → ℕ) : Prop :=
  wf (anchorInterval s) = anchorWeight k W s ∧
  (∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
    wf (midInterval p u v) = midWeight k n₀ W p u v w) ∧
  (∀ u w, H.edge ⟨k - 1, by omega⟩ u s = some w →
    wf (closeInterval hk u) = closeWeight k n₀ W hk u w)

/-- **Core 1-to-1 WIS / `k`-Cycle Theorem (`main.tex:1407-1427`)**:
For any `k`-circle layered graph `H` (`k ≥ 2`, `n₀ ≥ 1`) with edge weights `≤ W` and any start
vertex `s : Fin n₀`:
1. Every `k`-cycle `c` in `H` with `c 0 = s` gives
   `cycleThreshold k n₀ W + k * W - layeredCycleWeight H c ≤ optWIS S_s wf`.
2. Whenever `cycleThreshold k n₀ W ≤ optWIS S_s wf`, there exists a `k`-cycle `c` in `H` with
   `c 0 = s` such that `optWIS S_s wf = cycleThreshold k n₀ W + k * W - layeredCycleWeight H c`
   (and `layeredCycleWeight H c ≤ k * W`). -/
theorem optWIS_layeredInstance_spec {k n₀ W : ℕ} (hk : 2 ≤ k) (hn₀ : 1 ≤ n₀)
    {H : LayeredCircleGraph k n₀} (hW : H.edgeWeightBound W)
    (s : Fin n₀) {wf : Interval ℕ → ℕ} (hwf : IsLayeredWeightFn (by omega) H W s wf) :
    (∀ c : Fin k → Fin n₀, IsLayeredCycle H c → c ⟨0, by omega⟩ = s →
      layeredCycleWeight H c ≤ k * W ∧
      cycleThreshold k n₀ W + k * W - layeredCycleWeight H c ≤
        optWIS (layeredIntervalSet (by omega) H W s) wf) ∧
    (cycleThreshold k n₀ W ≤ optWIS (layeredIntervalSet (by omega) H W s) wf →
      ∃ c : Fin k → Fin n₀, IsLayeredCycle H c ∧ c ⟨0, by omega⟩ = s ∧
        layeredCycleWeight H c ≤ k * W ∧
        optWIS (layeredIntervalSet (by omega) H W s) wf =
          cycleThreshold k n₀ W + k * W - layeredCycleWeight H c) := by
  have hk1 : 1 ≤ k := by omega
  set S := layeredIntervalSet hk1 H W s
  set B := cycleLenWeight k W
  set L := cycleTotalLen k n₀
  -- Helper: decompose membership in `S`.
  have hmem_S : ∀ I ∈ S,
      I = anchorInterval s ∨
      (∃ (p : Fin (k - 1)) (u v : Fin n₀) (w : ℕ),
        H.edge ⟨p.1, by omega⟩ u v = some w ∧ I = midInterval p u v) ∨
      (∃ (u : Fin n₀) (w : ℕ),
        H.edge ⟨k - 1, by omega⟩ u s = some w ∧ I = closeInterval hk1 u) := by
    intro I hI
    simp only [S, layeredIntervalSet, Finset.mem_insert, Finset.mem_union,
      List.mem_toFinset, List.mem_map] at hI
    rcases hI with rfl | ⟨⟨J, wt⟩, hpair, hJ⟩ | ⟨⟨J, wt⟩, hpair, hJ⟩
    · exact Or.inl rfl
    · rw [mem_baseIntervalPairs_iff] at hpair
      obtain ⟨p, u, v, w, hw, heq⟩ := hpair
      have hIeq : I = midInterval p u v := by
        have := congrArg Prod.fst heq; dsimp only at this hJ; rw [← hJ, this]
      exact Or.inr (Or.inl ⟨p, u, v, w, hw, hIeq⟩)
    · rw [mem_closeIntervalPairs_iff] at hpair
      obtain ⟨u, w, hw, heq⟩ := hpair
      have hIeq : I = closeInterval hk1 u := by
        have := congrArg Prod.fst heq; dsimp only at this hJ; rw [← hJ, this]
      exact Or.inr (Or.inr ⟨u, w, hw, hIeq⟩)
  -- Helper: cycle weight bound `≤ k * W`.
  have hcyc_le_kW : ∀ c : Fin k → Fin n₀, IsLayeredCycle H c → layeredCycleWeight H c ≤ k * W := by
    intro c hc
    calc layeredCycleWeight H c
        = ∑ p : Fin k, (H.edge p (c p) (c (nextLayer p))).getD 0 := rfl
      _ ≤ ∑ _p : Fin k, W := Finset.sum_le_sum fun p _ => by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc p)
          rw [hw, Option.getD_some]; exact hW p _ _ w hw
      _ = k * W := by simp
  constructor
  · -- Direction 1: cycle `c` through `s` → compatible subset `T_c ⊆ S` of exact weight.
    intro c hc hc0
    refine ⟨hcyc_le_kW c hc, ?_⟩
    -- Build the `k + 1` intervals of `T_c` as a `Fin (k + 1) → Interval ℕ`.
    let iv : Fin (k + 1) → Interval ℕ := fun i =>
      if hi0 : i.1 = 0 then anchorInterval s
      else if hil : i.1 < k then
        midInterval (k := k) ⟨i.1 - 1, by omega⟩ (c ⟨i.1 - 1, by omega⟩) (c ⟨i.1, hil⟩)
      else
        closeInterval hk1 (c ⟨k - 1, by omega⟩)
    have hiv_start : ∀ i : Fin (k + 1),
        (iv i).start =
          if hi0 : i.1 = 0 then 0 else (i.1 - 1) * n₀ + (c ⟨i.1 - 1, by omega⟩).1 + 1 := by
      intro i
      dsimp only [iv]
      by_cases hi0 : i.1 = 0
      · simp [hi0, anchorInterval]
      · by_cases hil : i.1 < k
        · simp [hi0, hil, midInterval]
        · have hik : i.1 = k := by omega
          simp only [hi0, hil, ↓reduceDIte, closeInterval]
          have hfin_eq : (⟨k - 1, by omega⟩ : Fin k) = ⟨i.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hc_eq : c ⟨k - 1, by omega⟩ = c ⟨i.1 - 1, by omega⟩ := congrArg c hfin_eq
          have hmul_eq : (k - 1) * n₀ = (i.1 - 1) * n₀ := by rw [hik]
          rw [hc_eq, hmul_eq]
    have hiv_finish : ∀ i : Fin (k + 1),
        (iv i).finish = if hil : i.1 < k then i.1 * n₀ + (c ⟨i.1, hil⟩).1 + 1 else k * n₀ + 1 := by
      intro i
      dsimp only [iv]
      by_cases hi0 : i.1 = 0
      · have h0k : 0 < k := by omega
        simp only [hi0, ↓reduceDIte, anchorInterval, h0k, hc0]
        omega
      · by_cases hil : i.1 < k
        · simp only [hi0, hil, ↓reduceDIte, midInterval]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ i.1)]
        · simp [hi0, hil, closeInterval]
    have hiv_step : ∀ i : Fin k, (iv ⟨i.1, by omega⟩).finish = (iv ⟨i.1 + 1, by omega⟩).start := by
      intro i
      rw [hiv_finish, hiv_start]
      simp [i.2]
    have hiv_lt_start : ∀ i j : Fin (k + 1), i < j → (iv i).finish ≤ (iv j).start := by
      intro i j hij
      have hchain_fin : ∀ d : ℕ, ∀ (a : Fin (k + 1)) (h : a.1 + d < k + 1),
          (iv a).start ≤ (iv ⟨a.1 + d, h⟩).start ∧
          (d ≠ 0 → (iv a).finish ≤ (iv ⟨a.1 + d, h⟩).start) := by
        intro d
        induction d with
        | zero =>
          intro a h
          exact ⟨le_rfl, fun h0 => absurd rfl h0⟩
        | succ d ih =>
          intro a h
          have ha : a.1 < k := by omega
          have h1 : (iv a).finish = (iv ⟨a.1 + 1, by omega⟩).start := by
            have := hiv_step ⟨a.1, ha⟩
            have ha_eq : (⟨a.1, by omega⟩ : Fin (k + 1)) = a := Fin.ext rfl
            rwa [ha_eq] at this
          obtain ⟨h2, _⟩ := ih ⟨a.1 + 1, by omega⟩ (by dsimp only; omega)
          have hfin_eq : (⟨a.1 + 1 + d, by omega⟩ : Fin (k + 1)) = ⟨a.1 + (d + 1), h⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin_eq] at h2
          have halt := (iv a).lt
          exact ⟨by omega, fun _ => by omega⟩
      have hd : j.1 - i.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
      have hlt : i.1 + (j.1 - i.1) < k + 1 := by have := j.2; omega
      have hres := (hchain_fin (j.1 - i.1) i hlt).2 hd
      have hjeq : (⟨i.1 + (j.1 - i.1), hlt⟩ : Fin (k + 1)) = j := by
        apply Fin.ext; dsimp only; have : i.1 < j.1 := hij; omega
      rw [hjeq] at hres
      exact hres
    have hiv_inj : Function.Injective iv := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle := hiv_lt_start i j hlt
        rw [hij] at hle; exact not_le_of_gt (iv j).lt hle
      · have hle := hiv_lt_start j i hgt
        rw [← hij] at hle; exact not_le_of_gt (iv i).lt hle
    let T : Finset (Interval ℕ) := Finset.univ.image iv
    have hT_sub : T ⊆ S := by
      intro I hI
      rw [Finset.mem_image] at hI
      obtain ⟨i, _, rfl⟩ := hI
      dsimp only [iv]
      by_cases hi0 : i.1 = 0
      · simp [hi0, S, layeredIntervalSet]
      · by_cases hil : i.1 < k
        · simp only [hi0, hil, ↓reduceDIte, S, layeredIntervalSet, Finset.mem_insert,
            Finset.mem_union, List.mem_toFinset, List.mem_map]
          have he := hc ⟨i.1 - 1, by omega⟩
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he
          have hnext : nextLayer (⟨i.1 - 1, by omega⟩ : Fin k) = ⟨i.1, hil⟩ := by
            apply Fin.ext; rw [nextLayer_val]
            rw [Nat.sub_add_cancel (by omega : 1 ≤ i.1), Nat.mod_eq_of_lt hil]
          rw [hnext] at hw
          refine Or.inr (Or.inl ⟨(midInterval (k := k) ⟨i.1 - 1, by omega⟩ (c ⟨i.1 - 1, by omega⟩)
              (c ⟨i.1, hil⟩), midWeight k n₀ W ⟨i.1 - 1, by omega⟩
              (c ⟨i.1 - 1, by omega⟩) (c ⟨i.1, hil⟩) w), ?_, rfl⟩)
          rw [mem_baseIntervalPairs_iff]
          exact ⟨⟨i.1 - 1, by omega⟩, c ⟨i.1 - 1, by omega⟩, c ⟨i.1, hil⟩, w, hw, rfl⟩
        · simp only [hi0, hil, ↓reduceDIte, S, layeredIntervalSet, Finset.mem_insert,
            Finset.mem_union, List.mem_toFinset, List.mem_map]
          have he := hc ⟨k - 1, by omega⟩
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp he
          have hnext : nextLayer (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
            apply Fin.ext; rw [nextLayer_val]
            rw [Nat.sub_add_cancel hk1, Nat.mod_self]
          rw [hnext, hc0] at hw
          refine Or.inr (Or.inr ⟨(closeInterval hk1 (c ⟨k - 1, by omega⟩),
              closeWeight k n₀ W hk1 (c ⟨k - 1, by omega⟩) w), ?_, rfl⟩)
          rw [mem_closeIntervalPairs_iff]
          exact ⟨c ⟨k - 1, by omega⟩, w, hw, rfl⟩
    have hT_comp : IsCompatibleSet T := by
      intro I hI J hJ hne
      rw [Finset.mem_coe, Finset.mem_image] at hI hJ
      obtain ⟨i, _, rfl⟩ := hI; obtain ⟨j, _, rfl⟩ := hJ
      have hij : i ≠ j := fun h => hne (congrArg iv h)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact Or.inl (hiv_lt_start i j hlt)
      · exact Or.inr (hiv_lt_start j i hgt)
    -- Compute total weight of `T`.
    have hsum_len : ∑ i : Fin (k + 1), ((iv i).finish - (iv i).start) = L := by
      have htele : ∀ m (hm : m ≤ k),
          ∑ i : Fin (m + 1), ((iv ⟨i.1, by omega⟩).finish - (iv ⟨i.1, by omega⟩).start) =
            (iv ⟨m, by omega⟩).finish := by
        intro m
        induction m with
        | zero =>
          intro hm
          rw [Fin.sum_univ_one]
          have h0 : (iv ⟨0, by omega⟩).start = 0 := by simp [iv, anchorInterval]
          change (iv ⟨0, by omega⟩).finish - (iv ⟨0, by omega⟩).start = (iv ⟨0, by omega⟩).finish
          rw [h0, Nat.sub_zero]
        | succ m ih =>
          intro hm
          rw [Fin.sum_univ_castSucc]
          change (∑ i : Fin (m + 1), ((iv ⟨i.1, by omega⟩).finish - (iv ⟨i.1, by omega⟩).start)) +
              ((iv ⟨m + 1, by omega⟩).finish - (iv ⟨m + 1, by omega⟩).start) = _
          rw [ih (by omega)]
          have hst := hiv_step ⟨m, by omega⟩
          dsimp only at hst
          have hlt := (iv ⟨m + 1, by omega⟩).lt
          omega
      have hres := htele k le_rfl
      have hlast := hiv_finish ⟨k, by omega⟩
      simp only [lt_irrefl, ↓reduceDIte] at hlast
      simpa [L, cycleTotalLen, hlast] using hres
    have hsum_wf : ∑ I ∈ T, wf I = cycleThreshold k n₀ W + k * W - layeredCycleWeight H c := by
      rw [Finset.sum_image (fun a _ b _ h => hiv_inj h)]
      rw [Fin.sum_univ_succ]
      have h0 : wf (iv 0) = ((iv 0).finish - (iv 0).start) * B := by
        have hiv0 : iv 0 = anchorInterval s := by simp [iv]
        rw [hiv0, hwf.1]; simp [anchorInterval, anchorWeight, B]
      have hsucc : ∀ p : Fin k,
          wf (iv p.succ) = ((iv p.succ).finish - (iv p.succ).start) * B +
            (W - (H.edge p (c p) (c (nextLayer p))).getD 0) := by
        intro p
        have hp_ne0 : p.succ.1 ≠ 0 := Nat.succ_ne_zero p.1
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc p)
        by_cases hpl : p.1 + 1 < k
        · have hnext : nextLayer p = ⟨p.1 + 1, hpl⟩ := by
            apply Fin.ext; rw [nextLayer_val]; exact Nat.mod_eq_of_lt hpl
          have hw' : H.edge ⟨p.1, by omega⟩ (c p) (c ⟨p.1 + 1, hpl⟩) = some w := by
            simpa [hnext] using hw
          have hivp : iv p.succ =
              midInterval (k := k) ⟨p.1, by omega⟩ (c p) (c ⟨p.1 + 1, hpl⟩) := by
            dsimp only [iv]
            have h1 : p.succ.1 ≠ 0 := Nat.succ_ne_zero p.1
            have h2 : p.succ.1 < k := hpl
            simp only [h1, h2, ↓reduceDIte]
            have hpf : (⟨p.succ.1 - 1, by omega⟩ : Fin (k - 1)) = ⟨p.1, by omega⟩ :=
              Fin.ext (by simp)
            have hpc : (⟨p.succ.1 - 1, by omega⟩ : Fin k) = p := Fin.ext (by simp)
            have hpn : (⟨p.succ.1, h2⟩ : Fin k) = ⟨p.1 + 1, hpl⟩ := Fin.ext rfl
            rw [hpf, hpc, hpn]
          rw [hivp, hwf.2.1 ⟨p.1, by omega⟩ (c p) (c ⟨p.1 + 1, hpl⟩) w hw', hw, Option.getD_some]
          rfl
        · have hpk : p.1 = k - 1 := by omega
          have hnext : nextLayer p = ⟨0, by omega⟩ := by
            apply Fin.ext; rw [nextLayer_val]
            rw [hpk, Nat.sub_add_cancel hk1, Nat.mod_self]
          have hw' : H.edge ⟨k - 1, by omega⟩ (c ⟨k - 1, by omega⟩) s = some w := by
            have hp_eq : p = ⟨k - 1, by omega⟩ := Fin.ext hpk
            rw [← hp_eq, ← hc0, ← hnext]; exact hw
          have hivp : iv p.succ = closeInterval hk1 (c ⟨k - 1, by omega⟩) := by
            simp [iv, hpl]
          rw [hivp, hwf.2.2 (c ⟨k - 1, by omega⟩) w hw', hw, Option.getD_some]
          rfl
      rw [h0]
      simp_rw [hsucc]
      rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_mul]
      have hlen_split : ((iv 0).finish - (iv 0).start) * B +
          (∑ p : Fin k, ((iv p.succ).finish - (iv p.succ).start)) * B = L * B := by
        rw [← add_mul,
          ← Fin.sum_univ_succ (f := fun i : Fin (k + 1) => (iv i).finish - (iv i).start),
          hsum_len]
      rw [hlen_split]
      have hsub_sum : ∑ p : Fin k, (W - (H.edge p (c p) (c (nextLayer p))).getD 0) +
          layeredCycleWeight H c = k * W := by
        rw [layeredCycleWeight_eq_sum]
        rw [← Finset.sum_add_distrib]
        calc ∑ p : Fin k,
              (W - (H.edge p (c p) (c (nextLayer p))).getD 0 +
                (H.edge p (c p) (c (nextLayer p))).getD 0)
            = ∑ _p : Fin k, W := Finset.sum_congr rfl fun p _ => by
                obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc p)
                rw [hw, Option.getD_some]
                exact Nat.sub_add_cancel (hW p _ _ w hw)
          _ = k * W := by simp
      have hle_kW := hcyc_le_kW c hc
      change L * B + ∑ p : Fin k, (W - (H.edge p (c p) (c (nextLayer p))).getD 0) =
        L * B + k * W - layeredCycleWeight H c
      omega
    rw [← hsum_wf]
    exact sum_weight_le_optWIS hT_sub hT_comp
  · -- Direction 2: `cycleThreshold k n₀ W ≤ optWIS S wf` → extract a `k`-cycle `c` achieving opt.
    intro hopt_ge
    obtain ⟨T, hTS, hTc, hT_eq⟩ := exists_isCompatibleSet_weight_eq_optWIS S wf
    -- Every interval `I ∈ S` has a bonus `≤ W` (and `0` for `anchorInterval s`), and lies in
    -- `[0, k * n₀ + 1)`.
    let bonus : Interval ℕ → ℕ := fun I => wf I - (I.finish - I.start) * B
    have hI_spec : ∀ I ∈ S,
        I.finish ≤ L ∧
        wf I = (I.finish - I.start) * B + bonus I ∧
        (I = anchorInterval s → bonus I = 0) ∧
        bonus I ≤ W := by
      intro I hI
      rcases hmem_S I hI with rfl | ⟨p, u, v, w, hw, rfl⟩ | ⟨u, w, hw, rfl⟩
      · have hwf_a : wf (anchorInterval s) =
            ((anchorInterval s).finish - (anchorInterval s).start) * B := by
          rw [hwf.1]; simp [anchorInterval, anchorWeight, B]
        refine ⟨?_, ?_, fun _ => by simp [bonus, hwf_a], by simp [bonus, hwf_a]⟩
        · have hs := s.2
          have h1 : n₀ ≤ k * n₀ := Nat.le_mul_of_pos_left n₀ (by omega)
          simp only [anchorInterval, L, cycleTotalLen]; omega
        · simp [bonus, hwf_a]
      · have hwf_m : wf (midInterval p u v) =
            ((midInterval p u v).finish - (midInterval p u v).start) * B + (W - w) :=
          hwf.2.1 p u v w hw
        have hbon : bonus (midInterval p u v) = W - w := by
          dsimp only [bonus]; rw [hwf_m]; omega
        refine ⟨?_, by rw [hwf_m, hbon],
          fun heq => absurd heq.symm (anchorInterval_ne_midInterval s p u v), by omega⟩
        simp only [midInterval, L, cycleTotalLen]
        have hp : p.1 + 1 ≤ k - 1 := p.2
        have hmul : (p.1 + 1) * n₀ + n₀ ≤ k * n₀ := by
          calc (p.1 + 1) * n₀ + n₀ = (p.1 + 2) * n₀ := by ring
            _ ≤ k * n₀ := Nat.mul_le_mul_right n₀ (by omega)
        have hv := v.2; omega
      · have hwf_c : wf (closeInterval hk1 u) =
            ((closeInterval hk1 u).finish - (closeInterval hk1 u).start) * B + (W - w) :=
          hwf.2.2 u w hw
        have hbon : bonus (closeInterval hk1 u) = W - w := by
          dsimp only [bonus]; rw [hwf_c]; omega
        refine ⟨by simp [closeInterval, L, cycleTotalLen], by rw [hwf_c, hbon],
          fun heq => absurd heq.symm (anchorInterval_ne_closeInterval hk1 s u), by omega⟩
    -- At most `k` non-anchor intervals in `T` because each layer `q : Fin k` has a common
    -- piercing point `(q + 1) * n₀ + 1/2`.
    let layerOf : Interval ℕ → Fin k := fun I =>
      ⟨min ((I.start - 1) / n₀) (k - 1), by omega⟩
    have hlayer_pierce : ∀ I ∈ T.erase (anchorInterval s),
        I.start ≤ ((layerOf I).1 + 1) * n₀ ∧ ((layerOf I).1 + 1) * n₀ + 1 ≤ I.finish := by
      intro I hI
      rw [Finset.mem_erase] at hI
      rcases hmem_S I (hTS hI.2) with h_eq | ⟨p, u, v, _, _, rfl⟩ | ⟨u, _, _, rfl⟩
      · exact absurd h_eq hI.1
      · have hdiv : ((midInterval p u v).start - 1) / n₀ = p.1 := by
          simp only [midInterval, Nat.add_sub_cancel]
          rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u.2, Nat.add_zero]
        have hlay : (layerOf (midInterval p u v)).1 = p.1 := by
          simp only [layerOf, hdiv]; omega
        rw [hlay]; simp only [midInterval]
        have hu := u.2; rw [add_mul, one_mul]; omega
      · have hdiv : ((closeInterval hk1 u).start - 1) / n₀ = k - 1 := by
          simp only [closeInterval, Nat.add_sub_cancel]
          rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u.2, Nat.add_zero]
        have hlay : (layerOf (closeInterval hk1 u)).1 = k - 1 := by
          simp only [layerOf, hdiv]; omega
        rw [hlay, Nat.sub_add_cancel hk1]; simp only [closeInterval]
        have hmul : (k - 1) * n₀ + n₀ = k * n₀ := by
          calc (k - 1) * n₀ + n₀ = (k - 1 + 1) * n₀ := by ring
            _ = k * n₀ := by rw [Nat.sub_add_cancel hk1]
        have hu := u.2; omega
    have hlayer_inj : Set.InjOn layerOf (T.erase (anchorInterval s) : Set (Interval ℕ)) := by
      intro I hI J hJ hlay
      by_contra hne
      have hIT := (Finset.mem_erase.mp hI).2
      have hJT := (Finset.mem_erase.mp hJ).2
      have hPI := hlayer_pierce I hI
      have hPJ := hlayer_pierce J hJ
      rw [← hlay] at hPJ
      rcases hTc hIT hJT hne with h1 | h2 <;> omega
    have hnon_anchor_card : (T.erase (anchorInterval s)).card ≤ k := by
      have h := Finset.card_le_card_of_injOn layerOf (fun _ _ => Finset.mem_univ _) hlayer_inj
      simpa using h
    have hbonus_sum_le : ∑ I ∈ T, bonus I ≤ k * W := by
      have hsub : ∑ I ∈ T, bonus I = ∑ I ∈ T.erase (anchorInterval s), bonus I := by
        by_cases ha : anchorInterval s ∈ T
        · rw [← Finset.add_sum_erase T bonus ha, (hI_spec _ (hTS ha)).2.2.1 rfl, Nat.zero_add]
        · rw [Finset.erase_eq_of_notMem ha]
      rw [hsub]
      calc ∑ I ∈ T.erase (anchorInterval s), bonus I
          ≤ ∑ _I ∈ T.erase (anchorInterval s), W :=
            Finset.sum_le_sum fun I hI => (hI_spec I (hTS (Finset.mem_erase.mp hI).2)).2.2.2
        _ = (T.erase (anchorInterval s)).card * W := by simp
        _ ≤ k * W := Nat.mul_le_mul_right W hnon_anchor_card
    -- Total length of `T` via `T.sort (· ≤ ·)`.
    set xs := T.sort (· ≤ ·)
    have hxs_chain := sort_isChain_compatible hTc
    have hxs_bounds : ∀ I ∈ xs, 0 ≤ I.start ∧ I.finish ≤ L := fun I hI =>
      ⟨Nat.zero_le _, (hI_spec I (hTS ((Finset.mem_sort _).mp hI))).1⟩
    obtain ⟨hlen_le, hlen_eq_imp⟩ := chain_length_le_and_eq_iff 0 L xs hxs_chain hxs_bounds
    have hsum_len_eq_xs : ∑ I ∈ T, (I.finish - I.start) =
        (xs.map (fun I => I.finish - I.start)).sum := by
      have hnd := Finset.sort_nodup T (· ≤ ·)
      have hto : xs.toFinset = T := by ext I; rw [List.mem_toFinset, Finset.mem_sort]
      rw [← hto, List.sum_toFinset _ hnd]
    have hT_wt_split : ∑ I ∈ T, wf I = (∑ I ∈ T, (I.finish - I.start)) * B + ∑ I ∈ T, bonus I := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun I hI => (hI_spec I (hTS hI)).2.1
    have hsum_len_eq : ∑ I ∈ T, (I.finish - I.start) = L := by
      have hle : ∑ I ∈ T, (I.finish - I.start) ≤ L := by
        rw [hsum_len_eq_xs]; simpa using hlen_le
      have hB_gt : ∑ I ∈ T, bonus I < B := by
        have : B = k * W + k := by simp only [B, cycleLenWeight]; ring
        omega
      have hge : L * B ≤ (∑ I ∈ T, (I.finish - I.start)) * B + ∑ I ∈ T, bonus I := by
        rw [← hT_wt_split, hT_eq]; exact hopt_ge
      by_contra hne
      have hlt : ∑ I ∈ T, (I.finish - I.start) + 1 ≤ L := by omega
      have hmul : (∑ I ∈ T, (I.finish - I.start) + 1) * B ≤ L * B :=
        Nat.mul_le_mul_right B hlt
      rw [add_mul, one_mul] at hmul
      omega
    -- Apply tiling characterization to `xs`!
    have hxs_sum_eq : (xs.map (fun I => I.finish - I.start)).sum = L - 0 := by
      rw [← hsum_len_eq_xs, hsum_len_eq, Nat.sub_zero]
    obtain ⟨first, rest, hxs_cons, hfirst_start, hlast_finish, hxs_tile⟩ :=
      hlen_eq_imp hxs_sum_eq (by simp [L, cycleTotalLen])
    have hxs_ne : xs ≠ [] := by rw [hxs_cons]; exact List.cons_ne_nil _ _
    have hlast_xs : (xs.getLast hxs_ne).finish = L := by
      simpa [hxs_cons] using hlast_finish
    -- Extract the exact `(k + 1)` intervals of `xs` by induction on position `p ≤ k`.
    have hxs_mem_S : ∀ i (hi : i < xs.length), xs[i]'hi ∈ S := fun i hi =>
      hTS ((Finset.mem_sort _).mp (List.getElem_mem hi))
    have hxs_adj : ∀ i (hi : i + 1 < xs.length),
        (xs[i]'(by omega)).finish = (xs[i + 1]'hi).start := fun i hi =>
      List.isChain_iff_getElem.mp hxs_tile i hi
    have hxs0_lt : 0 < xs.length := by rw [hxs_cons]; simp
    have hxs0_start : (xs[0]'hxs0_lt).start = 0 := by simp [hxs_cons, hfirst_start]
    have hxs0_eq : xs[0]'hxs0_lt = anchorInterval s := by
      rcases hmem_S (xs[0]'hxs0_lt) (hxs_mem_S 0 hxs0_lt) with h | ⟨p, u, v, _, _, h⟩ | ⟨u, _, _, h⟩
      · exact h
      · exfalso; have := congrArg Interval.start h; simp [midInterval, hxs0_start] at this
      · exfalso; have := congrArg Interval.start h; simp [closeInterval, hxs0_start] at this
    -- Step-by-step induction: for every `r < k`, `r < xs.length` and `xs[r]` ends at
    -- `r * n₀ + v_r + 1` for a unique vertex `v_r : Fin n₀` (with `v_0 = s`), and every step
    -- `p → p + 1` is a valid edge in `H`!
    have hreach : ∀ r (hr : r < k),
        ∃ (h_lt : r < xs.length) (v : Fin n₀), (xs[r]'h_lt).finish = r * n₀ + v.1 + 1 := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨hxs0_lt, s, ?_⟩
        rw [hxs0_eq]; simp [anchorInterval]
      | succ r ih =>
        intro hr
        obtain ⟨hr_lt, u, hu_fin⟩ := ih (by omega)
        have hnot_last : r + 1 < xs.length := by
          by_contra hge
          have hlast_idx : xs.length - 1 = r := by omega
          have hgl : xs.getLast hxs_ne = xs[r]'hr_lt := by
            rw [List.getLast_eq_getElem]; congr 1
          rw [hgl, hu_fin] at hlast_xs
          have hmul : r * n₀ + n₀ ≤ (k - 1) * n₀ := by
            calc r * n₀ + n₀ = (r + 1) * n₀ := by ring
              _ ≤ (k - 1) * n₀ := Nat.mul_le_mul_right n₀ (by omega)
          have hmul2 : (k - 1) * n₀ + n₀ = k * n₀ := by
            calc (k - 1) * n₀ + n₀ = (k - 1 + 1) * n₀ := by ring
              _ = k * n₀ := by rw [Nat.sub_add_cancel hk1]
          have hu2 := u.2; simp only [L, cycleTotalLen] at hlast_xs; omega
        have hst_next : (xs[r + 1]'hnot_last).start = r * n₀ + u.1 + 1 := by
          rw [← hxs_adj r hnot_last, hu_fin]
        rcases hmem_S _ (hxs_mem_S (r + 1) hnot_last) with h | ⟨p, u', v', _, _, h⟩ | ⟨u', _, _, h⟩
        · exfalso; have := congrArg Interval.start h; simp [anchorInterval] at this; omega
        · have hs' := congrArg Interval.start h
          simp only [midInterval] at hs'
          have hp_eq : p.1 = r := by
            have h1 : (p.1 * n₀ + u'.1) / n₀ = p.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u'.2, Nat.add_zero]
            have h2 : (r * n₀ + u.1) / n₀ = r := by
              rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u.2, Nat.add_zero]
            have heq : p.1 * n₀ + u'.1 = r * n₀ + u.1 := by omega
            rw [← h1, heq, h2]
          refine ⟨hnot_last, v', ?_⟩
          rw [h]; simp only [midInterval, hp_eq]
        · exfalso
          have hs' := congrArg Interval.start h
          simp only [closeInterval] at hs'
          have hmul : r * n₀ + n₀ ≤ (k - 1) * n₀ := by
            calc r * n₀ + n₀ = (r + 1) * n₀ := by ring
              _ ≤ (k - 1) * n₀ := Nat.mul_le_mul_right n₀ (by omega)
          have hu2 := u.2; omega
    -- Extract `c : Fin k → Fin n₀` deterministically from `(xs[p].finish - 1) % n₀`.
    have hxs_len_ge_k : k ≤ xs.length := by
      obtain ⟨hlt, _, _⟩ := hreach (k - 1) (by omega); omega
    let c : Fin k → Fin n₀ := fun p =>
      ⟨((xs[p.1]'(by omega)).finish - 1) % n₀, Nat.mod_lt _ hn₀⟩
    have hc_fin : ∀ p : Fin k, (xs[p.1]'(by omega)).finish = p.1 * n₀ + (c p).1 + 1 := by
      intro p
      obtain ⟨hlt, v, hv⟩ := hreach p.1 p.2
      have hmod : (p.1 * n₀ + v.1) % n₀ = v.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
      have hcv : (c p).1 = v.1 := by
        dsimp only [c]; rw [hv, Nat.add_sub_cancel, hmod]
      rw [hcv]; exact hv
    have hc0 : c ⟨0, by omega⟩ = s := by
      have h := hc_fin ⟨0, by omega⟩
      rw [hxs0_eq] at h; simp only [anchorInterval, Nat.zero_mul, Nat.zero_add] at h
      exact Fin.ext (by omega)
    -- Show `xs.length = k + 1` and identify `xs[k]` as `closeInterval hk1 (c ⟨k - 1, _⟩)`.
    have hxs_len_gt_k : k < xs.length := by
      by_contra hle
      have hlast_idx : xs.length - 1 = k - 1 := by omega
      have hgl : xs.getLast hxs_ne = xs[k - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [hgl, hc_fin ⟨k - 1, by omega⟩] at hlast_xs
      have hmul : (k - 1) * n₀ + n₀ = k * n₀ := by
        calc (k - 1) * n₀ + n₀ = (k - 1 + 1) * n₀ := by ring
          _ = k * n₀ := by rw [Nat.sub_add_cancel hk1]
      have hlt2 := (c ⟨k - 1, by omega⟩).2
      simp only [L, cycleTotalLen] at hlast_xs; omega
    have hxs_k_start : (xs[k]'hxs_len_gt_k).start = (k - 1) * n₀ + (c ⟨k - 1, by omega⟩).1 + 1 := by
      have h := hxs_adj (k - 1) (by omega)
      have hxe : xs[k - 1 + 1]'(by omega) = xs[k]'hxs_len_gt_k := by
        congr 1; exact Nat.sub_add_cancel hk1
      rw [hxe, hc_fin ⟨k - 1, by omega⟩] at h
      exact h.symm
    have hxs_k_spec : ∃ w, H.edge ⟨k - 1, by omega⟩ (c ⟨k - 1, by omega⟩) s = some w ∧
        xs[k]'hxs_len_gt_k = closeInterval hk1 (c ⟨k - 1, by omega⟩) := by
      rcases hmem_S _ (hxs_mem_S k hxs_len_gt_k) with h | ⟨p, u, v, _, _, h⟩ | ⟨u, w, hw, h⟩
      · exfalso; have := congrArg Interval.start h; simp [anchorInterval] at this; omega
      · exfalso
        have hs' := congrArg Interval.start h; simp only [midInterval] at hs'
        have hmul : p.1 * n₀ + n₀ ≤ (k - 1) * n₀ := by
          calc p.1 * n₀ + n₀ = (p.1 + 1) * n₀ := by ring
            _ ≤ (k - 1) * n₀ := Nat.mul_le_mul_right n₀ p.2
        have hu := u.2; omega
      · have hs' := congrArg Interval.start h; simp only [closeInterval] at hs'
        have hu_eq : u = c ⟨k - 1, by omega⟩ := Fin.ext (by omega)
        rw [hu_eq] at hw h
        exact ⟨w, hw, h⟩
    have hxs_len_eq : xs.length = k + 1 := by
      by_contra hne
      have hgt : k + 1 < xs.length := by omega
      have hst := hxs_adj k hgt
      obtain ⟨_, _, hxk⟩ := hxs_k_spec
      rw [hxk] at hst; simp only [closeInterval] at hst
      have hb := (hI_spec _ (hxs_mem_S (k + 1) hgt)).1
      have hlt := (xs[k + 1]'hgt).lt
      simp only [L, cycleTotalLen] at hb; omega
    -- Identify every `xs[p + 1]` for `p < k - 1` and prove `IsLayeredCycle H c` + exact bonus sum.
    have hmid_spec : ∀ (p : Fin (k - 1)),
        ∃ w, H.edge ⟨p.1, by omega⟩ (c ⟨p.1, by omega⟩) (c ⟨p.1 + 1, by omega⟩) = some w ∧
          xs[p.1 + 1]'(by omega) =
            midInterval p (c ⟨p.1, by omega⟩) (c ⟨p.1 + 1, by omega⟩) := by
      intro p
      have hst : (xs[p.1 + 1]'(by omega)).start = p.1 * n₀ + (c ⟨p.1, by omega⟩).1 + 1 := by
        rw [← hxs_adj p.1 (by omega), hc_fin ⟨p.1, by omega⟩]
      have hfn : (xs[p.1 + 1]'(by omega)).finish =
          (p.1 + 1) * n₀ + (c ⟨p.1 + 1, by omega⟩).1 + 1 :=
        hc_fin ⟨p.1 + 1, by omega⟩
      rcases hmem_S _ (hxs_mem_S (p.1 +
        1) (by omega)) with h | ⟨p', u', v', w, hw, h⟩ | ⟨u', _, _, h⟩
      · exfalso; have := congrArg Interval.start h; simp [anchorInterval] at this; omega
      · have hs' := congrArg Interval.start h; have hf' := congrArg Interval.finish h
        simp only [midInterval] at hs' hf'
        have hp_eq : p' = p := by
          apply Fin.ext
          have h1 : (p'.1 * n₀ + u'.1) / n₀ = p'.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u'.2, Nat.add_zero]
          have h2 : (p.1 * n₀ + (c ⟨p.1, by omega⟩).1) / n₀ = p.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hn₀,
              Nat.div_eq_of_lt (c ⟨p.1, by omega⟩).2, Nat.add_zero]
          have heq : p'.1 * n₀ + u'.1 = p.1 * n₀ + (c ⟨p.1, by omega⟩).1 := by omega
          rw [← h1, heq, h2]
        subst hp_eq
        have hu_eq : u' = c ⟨p'.1, by omega⟩ := Fin.ext (by omega)
        have hv_eq : v' = c ⟨p'.1 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hu_eq, hv_eq] at hw h
        exact ⟨w, hw, h⟩
      · exfalso
        have hs' := congrArg Interval.start h; simp only [closeInterval] at hs'
        have hmul : p.1 * n₀ + n₀ ≤ (k - 1) * n₀ := by
          calc p.1 * n₀ + n₀ = (p.1 + 1) * n₀ := by ring
            _ ≤ (k - 1) * n₀ := Nat.mul_le_mul_right n₀ p.2
        have hc2 := (c ⟨p.1, by omega⟩).2; omega
    have hc_valid : IsLayeredCycle H c := by
      intro p
      by_cases hlt : p.1 + 1 < k
      · obtain ⟨w, hw, _⟩ := hmid_spec ⟨p.1, by omega⟩
        have hnext : nextLayer p = ⟨p.1 + 1, hlt⟩ := by
          apply Fin.ext; rw [nextLayer_val]; exact Nat.mod_eq_of_lt hlt
        rw [hnext]; simpa using Option.isSome_iff_exists.mpr ⟨w, hw⟩
      · have hpk : p = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; have := p.2; omega)
        obtain ⟨w, hw, _⟩ := hxs_k_spec
        have hnext : nextLayer p = ⟨0, by omega⟩ := by
          apply Fin.ext; rw [nextLayer_val, congrArg Fin.val hpk]
          dsimp only; rw [Nat.sub_add_cancel hk1, Nat.mod_self]
        rw [hnext, hc0, hpk]; exact Option.isSome_iff_exists.mpr ⟨w, hw⟩
    -- Compute the exact bonus sum `∑ I ∈ T, bonus I = k * W - layeredCycleWeight H c`!
    have hbonus_eq : ∑ I ∈ T, bonus I = k * W - layeredCycleWeight H c := by
      have hnd := Finset.sort_nodup T (· ≤ ·)
      have hto : xs.toFinset = T := by ext I; rw [List.mem_toFinset, Finset.mem_sort]
      rw [← hto, List.sum_toFinset _ hnd]
      have hlist_sum : (xs.map bonus).sum =
          ∑ i : Fin (k + 1), bonus (xs[i.1]'(by omega)) := by
        rw [← Fin.sum_univ_getElem (l := xs.map bonus)]
        refine Finset.sum_nbij'
          (fun i : Fin (xs.map bonus).length =>
            ⟨i.1, by have hi := i.2; simp only [List.length_map, hxs_len_eq] at hi; exact hi⟩)
          (fun i : Fin (k + 1) =>
            ⟨i.1, by rw [List.length_map, hxs_len_eq]; exact i.2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) ?_
        intro i _; simp
      rw [hlist_sum, Fin.sum_univ_succ]
      have hb0 : bonus (xs[(0 : Fin (k + 1)).1]'(by omega)) = 0 :=
        (hI_spec _ (hxs_mem_S 0 (by omega))).2.2.1 hxs0_eq
      rw [hb0, Nat.zero_add]
      have hbp : ∀ p : Fin k,
          bonus (xs[p.succ.1]'(by omega)) = W - (H.edge p (c p) (c (nextLayer p))).getD 0 := by
        intro p
        by_cases hlt : p.1 + 1 < k
        · obtain ⟨w, hw, hxp⟩ := hmid_spec ⟨p.1, by omega⟩
          have hnext : nextLayer p = ⟨p.1 + 1, hlt⟩ := by
            apply Fin.ext; rw [nextLayer_val]; exact Nat.mod_eq_of_lt hlt
          have hw' : H.edge p (c p) (c (nextLayer p)) = some w := by
            rw [hnext]; exact hw
          rw [hw', Option.getD_some]
          dsimp only [bonus, B, Fin.val_succ]
          rw [hxp, hwf.2.1 ⟨p.1, by omega⟩ _ _ w hw]
          unfold midWeight; omega
        · have hpk : p = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; have := p.2; omega)
          obtain ⟨w, hw, hxk⟩ := hxs_k_spec
          have hnext : nextLayer p = ⟨0, by omega⟩ := by
            apply Fin.ext; rw [nextLayer_val, congrArg Fin.val hpk]
            dsimp only; rw [Nat.sub_add_cancel hk1, Nat.mod_self]
          have hw' : H.edge p (c p) (c (nextLayer p)) = some w := by
            rw [hnext, hc0, hpk]; exact hw
          have hxp_eq : xs[p.succ.1]'(by omega) = xs[k]'hxs_len_gt_k := by
            congr 1; have : p.1 = k - 1 := congrArg Fin.val hpk; simp [this]; omega
          rw [hw', Option.getD_some]
          dsimp only [bonus, B]
          rw [hxp_eq, hxk, hwf.2.2 _ w hw]
          unfold closeWeight; omega
      simp_rw [hbp]
      have hsum_add : ∑ p : Fin k, (W - (H.edge p (c p) (c (nextLayer p))).getD 0) +
          layeredCycleWeight H c = k * W := by
        rw [layeredCycleWeight_eq_sum]
        rw [← Finset.sum_add_distrib]
        calc ∑ p : Fin k,
              (W - (H.edge p (c p) (c (nextLayer p))).getD 0 +
                (H.edge p (c p) (c (nextLayer p))).getD 0)
            = ∑ _p : Fin k, W := Finset.sum_congr rfl fun p _ => by
                obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc_valid p)
                rw [hw, Option.getD_some]
                exact Nat.sub_add_cancel (hW p _ _ w hw)
          _ = k * W := by simp
      omega
    have hcyc_le := hcyc_le_kW c hc_valid
    refine ⟨c, hc_valid, hc0, hcyc_le, ?_⟩
    rw [← hT_eq, hT_wt_split, hsum_len_eq, hbonus_eq]
    change L * B + (k * W - layeredCycleWeight H c) = L * B + k * W - layeredCycleWeight H c
    omega


theorem optWIS_eq_of_isLayeredWeightFn {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (s : Fin n₀) {wf₁ wf₂ : Interval ℕ → ℕ}
    (h1 : IsLayeredWeightFn hk H W s wf₁) (h2 : IsLayeredWeightFn hk H W s wf₂) :
    optWIS (layeredIntervalSet hk H W s) wf₁ = optWIS (layeredIntervalSet hk H W s) wf₂ := by
  have hag : ∀ I ∈ layeredIntervalSet hk H W s, wf₁ I = wf₂ I := by
    intro I hI
    simp only [layeredIntervalSet, Finset.mem_insert, Finset.mem_union,
      List.mem_toFinset, List.mem_map] at hI
    rcases hI with rfl | ⟨⟨J, wt⟩, hpair, hJ⟩ | ⟨⟨J, wt⟩, hpair, hJ⟩
    · rw [h1.1, h2.1]
    · rw [mem_baseIntervalPairs_iff] at hpair
      obtain ⟨p, u, v, w, hw, heq⟩ := hpair
      have hIeq : I = midInterval p u v := by
        have := congrArg Prod.fst heq; dsimp only at this hJ; rw [← hJ, this]
      rw [hIeq, h1.2.1 p u v w hw, h2.2.1 p u v w hw]
    · rw [mem_closeIntervalPairs_iff] at hpair
      obtain ⟨u, w, hw, heq⟩ := hpair
      have hIeq : I = closeInterval hk u := by
        have := congrArg Prod.fst heq; dsimp only at this hJ; rw [← hJ, this]
      rw [hIeq, h1.2.2 u w hw, h2.2.2 u w hw]
  rw [optWIS_eq_sup, optWIS_eq_sup]
  refine Finset.sup_congr rfl fun T hT => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  exact Finset.sum_congr rfl fun I hI => hag I (hT.1 hI)

/-- Canonical weight function satisfying `IsLayeredWeightFn hk H W s` for every `s : Fin n₀`. -/
@[expose] def canonicalLayeredWeightFn {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (s : Fin n₀) (I : Interval ℕ) : ℕ :=
  if I = anchorInterval s then
    anchorWeight k W s
  else if hcl : I.finish = k * n₀ + 1 then
    let u : Fin n₀ := ⟨(I.start - 1) % n₀,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 s))⟩
    match H.edge ⟨k - 1, by omega⟩ u s with
    | some w => closeWeight k n₀ W hk u w
    | none => 0
  else
    let p : ℕ := (I.start - 1) / n₀
    let u : Fin n₀ := ⟨(I.start - 1) % n₀,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 s))⟩
    let v : Fin n₀ := ⟨(I.finish - 1) % n₀,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 s))⟩
    if hp : p < k - 1 then
      match H.edge ⟨p, by omega⟩ u v with
      | some w => midWeight k n₀ W ⟨p, hp⟩ u v w
      | none => 0
    else
      0

theorem canonicalLayeredWeightFn_spec {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (s : Fin n₀) :
    IsLayeredWeightFn hk H W s (canonicalLayeredWeightFn hk H W s) := by
  have hn₀ : 0 < n₀ := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 s)
  refine ⟨?_, ?_, ?_⟩
  · simp [canonicalLayeredWeightFn]
  · intro p u v w hw
    have hne_a : midInterval p u v ≠ anchorInterval s :=
      (anchorInterval_ne_midInterval s p u v).symm
    have hne_f : (midInterval p u v).finish ≠ k * n₀ + 1 := by
      simp only [midInterval]
      have hp : p.1 + 1 ≤ k - 1 := p.2
      have hmul : (p.1 + 1) * n₀ + n₀ ≤ k * n₀ := by
        calc (p.1 + 1) * n₀ + n₀ = (p.1 + 2) * n₀ := by ring
          _ ≤ k * n₀ := Nat.mul_le_mul_right n₀ (by omega)
      have hv := v.2; omega
    have hdiv : ((midInterval p u v).start - 1) / n₀ = p.1 := by
      simp only [midInterval, Nat.add_sub_cancel]
      rw [Nat.mul_comm, Nat.mul_add_div hn₀, Nat.div_eq_of_lt u.2, Nat.add_zero]
    have hmod_u : ((midInterval p u v).start - 1) % n₀ = u.1 := by
      simp only [midInterval, Nat.add_sub_cancel]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
    have hmod_v : ((midInterval p u v).finish - 1) % n₀ = v.1 := by
      simp only [midInterval, Nat.add_sub_cancel]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
    unfold canonicalLayeredWeightFn
    simp only [hne_a, ↓reduceIte, hne_f, ↓reduceDIte, hdiv, p.2]
    have hu_eq : (⟨((midInterval p u v).start - 1) % n₀, Nat.mod_lt _ hn₀⟩ : Fin n₀) = u :=
      Fin.ext hmod_u
    have hv_eq : (⟨((midInterval p u v).finish - 1) % n₀, Nat.mod_lt _ hn₀⟩ : Fin n₀) = v :=
      Fin.ext hmod_v
    rw [hu_eq, hv_eq, hw]
  · intro u w hw
    have hne_a : closeInterval hk u ≠ anchorInterval s :=
      (anchorInterval_ne_closeInterval hk s u).symm
    have hf : (closeInterval hk u).finish = k * n₀ + 1 := rfl
    have hmod_u : ((closeInterval hk u).start - 1) % n₀ = u.1 := by
      simp only [closeInterval, Nat.add_sub_cancel]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
    unfold canonicalLayeredWeightFn
    simp only [hne_a, ↓reduceIte, hf, ↓reduceDIte]
    have hu_eq : (⟨((closeInterval hk u).start - 1) % n₀, Nat.mod_lt _ hn₀⟩ : Fin n₀) = u :=
      Fin.ext hmod_u
    rw [hu_eq, hw]

end LayeredIntervalConstruction

end Papers.arxiv_2203_14310
