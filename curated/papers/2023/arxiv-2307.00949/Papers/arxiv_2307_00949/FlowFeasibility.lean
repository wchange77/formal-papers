module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunther Bidlingmaier, "Greedy
   Minimum-Energy Scheduling", arXiv:2307.00949, https://arxiv.org/abs/2307.00949. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2307_00949.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Flow-Network Feasibility Characterization (`arXiv:2307.00949`)

Formalizes the flow network of Figure 1 (`fig:flow`, `main.tex:265–282`) on the canonical
upstream carrier `Cslib.Algorithms.Lean.MaxFlow.Network`, together with:

- **Lemma `lemma:flow_feasibility`** (`main.tex:284–286, 782–812`): an instance of
  *deadline-scheduling-with-processor-bounds* is feasible iff the maximum `α`-`ω` flow has
  value `P` (with explicit extraction of a stair-property schedule from any integral max flow).
- **Lemma `lemma:cut`** (`main.tex:344–347, 814–843`): every `α`-`ω` cut `S` has capacity
  at least `P - def(Q(S))` or `P - exc(Q(Sᶜ))`.
- **Lemma `lemma:feasibility`** (`main.tex:349–351, 845–853`): an instance of
  *deadline-scheduling-with-processor-bounds* is feasible iff `def(Q) ≤ 0` and `exc(Q) ≤ 0`
  for every `Q ⊆ T`, proved via `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut`.
-/

public section

namespace Papers.arxiv_2307_00949

open Cslib.Algorithms.Lean.MaxFlow

/-- Vertex set of the feasibility flow network in Figure 1 (`main.tex:265–282`): source `α`,
job nodes `u_j`, time-slot nodes `v_t`, auxiliary node `γ`, and sink `ω`. -/
inductive FlowVertex (J : Type*) (d : ℕ) where
  /-- Source node `α`. -/
  | source
  /-- Job node `u_j`. -/
  | job (j : J)
  /-- Time-slot node `v_t`. -/
  | slot (t : Fin (d + 1))
  /-- Auxiliary slack node `γ`. -/
  | aux
  /-- Sink node `ω`. -/
  | sink
  deriving DecidableEq

namespace FlowVertex

/-- `Fintype` instance on `FlowVertex J d`. -/
instance instFintype {J : Type*} [Fintype J] {d : ℕ} : Fintype (FlowVertex J d) :=
  Fintype.ofEquiv (Unit ⊕ J ⊕ Fin (d + 1) ⊕ Unit ⊕ Unit)
    { toFun := fun
        | .inl () => .source
        | .inr (.inl j) => .job j
        | .inr (.inr (.inl t)) => .slot t
        | .inr (.inr (.inr (.inl ()))) => .aux
        | .inr (.inr (.inr (.inr ()))) => .sink
      invFun := fun
        | .source => .inl ()
        | .job j => .inr (.inl j)
        | .slot t => .inr (.inr (.inl t))
        | .aux => .inr (.inr (.inr (.inl ())))
        | .sink => .inr (.inr (.inr (.inr ())))
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | j | t | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := fun x ↦ by
        cases x <;> rfl }

/-- Sum over all `FlowVertex J d` split by the five vertex kinds. -/
theorem sum_univ {J : Type*} [Fintype J] {d : ℕ} {M : Type*} [AddCommMonoid M]
    (g : FlowVertex J d → M) :
    ∑ v : FlowVertex J d, g v =
      g .source + (∑ j : J, g (.job j)) + (∑ t : Fin (d + 1), g (.slot t)) + g .aux + g .sink := by
  classical
  let e : (Unit ⊕ J ⊕ Fin (d + 1) ⊕ Unit ⊕ Unit) ≃ FlowVertex J d :=
    { toFun := fun
        | .inl () => .source
        | .inr (.inl j) => .job j
        | .inr (.inr (.inl t)) => .slot t
        | .inr (.inr (.inr (.inl ()))) => .aux
        | .inr (.inr (.inr (.inr ()))) => .sink
      invFun := fun
        | .source => .inl ()
        | .job j => .inr (.inl j)
        | .slot t => .inr (.inr (.inl t))
        | .aux => .inr (.inr (.inr (.inl ())))
        | .sink => .inr (.inr (.inr (.inr ())))
      left_inv := fun x ↦ by rcases x with ⟨⟩ | j | t | ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [← Fintype.sum_equiv e (fun x ↦ g (e x)) g (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_mk]
  abel

end FlowVertex

/-- The flow network of Figure 1 (`fig:flow`, `main.tex:265–282`) for checking feasibility of
*deadline-scheduling-with-processor-bounds* `(l, u)`. -/
def schedFlowNetwork {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) : Network (FlowVertex J I.horizon) where
  s := .source
  t := .sink
  cap
    | .source, .job j => I.procVol j
    | .job j, .slot t => if t ∈ I.execInterval j then 1 else 0
    | .slot t, .aux => u t - l t
    | .slot t, .sink => l t
    | .aux, .sink => I.totalProcVol - ∑ t : Fin (I.horizon + 1), l t
    | _, _ => 0

private theorem schedFlowNetwork_s_ne_t {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    (schedFlowNetwork I l u).s ≠ (schedFlowNetwork I l u).t := by
  simp [schedFlowNetwork]

/-- Outgoing cut capacity of `{α}` equals `P = I.totalProcVol`. -/
theorem cutCapacity_singleton_source {J : Type*} [Fintype J] [DecidableEq J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) :
    (schedFlowNetwork I l u).cutCapacity {.source} = I.totalProcVol := by
  simp only [Network.cutCapacity, Finset.sum_singleton]
  have h1 : ∑ v ∈ Finset.univ \ ({FlowVertex.source} : Finset (FlowVertex J I.horizon)),
      (schedFlowNetwork I l u).cap .source v =
      ∑ v : FlowVertex J I.horizon, (schedFlowNetwork I l u).cap .source v := by
    have hsplit := Finset.sum_sdiff
      (s₁ := ({FlowVertex.source} : Finset (FlowVertex J I.horizon)))
      (s₂ := Finset.univ) (f := fun v ↦ (schedFlowNetwork I l u).cap .source v)
      (Finset.subset_univ _)
    simp only [Finset.sum_singleton, schedFlowNetwork, add_zero] at hsplit
    exact hsplit
  rw [h1, FlowVertex.sum_univ, Instance.totalProcVol_eq_sum]
  simp [schedFlowNetwork]

/-- Every feasible flow in `schedFlowNetwork I l u` has value at most `P`. -/
theorem flow_value_le_totalProcVol {J : Type*} [Fintype J] (I : Instance J)
    (l u : Fin (I.horizon + 1) → ℕ) (f : (schedFlowNetwork I l u).Flow) :
    f.value ≤ (I.totalProcVol : ℤ) := by
  classical
  have hle := f.value_le_source_outCap
  have hcap := cutCapacity_singleton_source I l u
  change f.value ≤ ((schedFlowNetwork I l u).cutCapacity {.source} : ℤ) at hle
  rw [hcap] at hle
  exact hle

/-- Extracts a schedule satisfying the stair property from an integral flow `f` in
`schedFlowNetwork I l u` (`main.tex:786`). -/
noncomputable def scheduleOfFlow {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ} (f : (schedFlowNetwork I l u).Flow) : Schedule I := by
  classical
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  exact
    { assign := fun k t ↦
        let active : Finset (Fin (Fintype.card J)) :=
          Finset.univ.filter fun idx ↦ f (.job (eJ idx)) (.slot t) = 1
        if h : k.val < active.card then
          some (eJ (active.orderEmbOfFin rfl ⟨k.val, h⟩))
        else
          none }

/-- The schedule extracted from an integral flow of value `P` is bounded-feasible and fulfills
the stair property (`main.tex:783–796`). -/
theorem scheduleOfFlow_isBoundedFeasible_and_stair {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ}
    (hl_le_u : ∀ t, l t ≤ u t) (hu_le_m : ∀ t, u t ≤ I.numProcs)
    (hsum : ∑ t : Fin (I.horizon + 1), l t ≤ I.totalProcVol)
    {f : (schedFlowNetwork I l u).Flow} (hval : f.value = (I.totalProcVol : ℤ)) :
    (scheduleOfFlow I f).IsBoundedFeasible l u ∧
      HasStairProperty (scheduleOfFlow I f).busyPattern := by
  classical
  let N := schedFlowNetwork I l u
  have hzero_in_source : ∀ v, f v .source = 0 := fun v ↦
    Nat.eq_zero_of_le_zero
      (by have := f.le_cap v .source; cases v <;> simpa [schedFlowNetwork] using this)
  have hzero_out_sink : ∀ v, f .sink v = 0 := fun v ↦
    Nat.eq_zero_of_le_zero
      (by have := f.le_cap .sink v; cases v <;> simpa [schedFlowNetwork] using this)
  have hsrc_sum : ∑ j : J, f .source (.job j) = I.totalProcVol := by
    have hval' : f.value = (∑ w : FlowVertex J I.horizon, (f .source w : ℤ)) -
        ∑ v : FlowVertex J I.horizon, (f v .source : ℤ) := rfl
    rw [hval'] at hval
    have hin : ∑ v : FlowVertex J I.horizon, (f v .source : ℤ) = 0 := by
      simp [hzero_in_source]
    rw [hin, sub_zero, FlowVertex.sum_univ] at hval
    have h0s : f .source .source = 0 := hzero_in_source .source
    have h0t : ∀ t, f .source (.slot t) = 0 := fun t ↦
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap .source (.slot t))
    have h0a : f .source .aux = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap .source .aux)
    have h0w : f .source .sink = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap .source .sink)
    simp only [h0s, h0t, h0a, h0w, Nat.cast_zero, Finset.sum_const_zero, add_zero, zero_add] at hval
    have hcast : ((∑ j : J, f .source (.job j) : ℕ) : ℤ) = (I.totalProcVol : ℤ) := by
      simpa [Nat.cast_sum] using hval
    exact Int.ofNat.inj hcast
  have hsrc_job : ∀ j : J, f .source (.job j) = I.procVol j := by
    have hle : ∀ j ∈ (Finset.univ : Finset J), f .source (.job j) ≤ I.procVol j := fun j _ ↦
      by simpa [schedFlowNetwork] using f.le_cap .source (.job j)
    rw [Instance.totalProcVol_eq_sum] at hsrc_sum
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsrc_sum
    exact fun j ↦ heq j (Finset.mem_univ j)
  have hjob_out : ∀ j : J, ∑ t : Fin (I.horizon + 1), f (.job j) (.slot t) = I.procVol j := by
    intro j
    have hcons := f.conserve (.job j) (by simp [schedFlowNetwork]) (by simp [schedFlowNetwork])
    rw [FlowVertex.sum_univ, FlowVertex.sum_univ] at hcons
    have hin_j : ∀ j', f (.job j') (.job j) = 0 := fun j' ↦
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.job j') (.job j))
    have hin_t : ∀ t, f (.slot t) (.job j) = 0 := fun t ↦
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.slot t) (.job j))
    have hin_a : f .aux (.job j) = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap .aux (.job j))
    have hin_w : f .sink (.job j) = 0 := hzero_out_sink (.job j)
    have hout_s : f (.job j) .source = 0 := hzero_in_source (.job j)
    have hout_j : ∀ j', f (.job j) (.job j') = 0 := fun j' ↦
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.job j) (.job j'))
    have hout_a : f (.job j) .aux = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.job j) .aux)
    have hout_w : f (.job j) .sink = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.job j) .sink)
    simp only [hin_j, hin_t, hin_a, hin_w, hout_s, hout_j, hout_a, hout_w, Finset.sum_const_zero,
      add_zero, zero_add] at hcons
    rw [← hcons, hsrc_job j]
  have hsink_sum : (∑ t : Fin (I.horizon + 1), f (.slot t) .sink) + f .aux .sink =
      I.totalProcVol := by
    let S : Finset (FlowVertex J I.horizon) := Finset.univ.erase .sink
    have hScut : N.IsCut S := by
      simp [Network.IsCut, N, schedFlowNetwork, S]
    have hnet := f.value_eq_netFlow_across_cut hScut
    have hsdiff : Finset.univ \ S = ({FlowVertex.sink} : Finset (FlowVertex J I.horizon)) := by
      ext v
      simp [S]
    rw [hsdiff, hval] at hnet
    simp only [Finset.sum_singleton, hzero_out_sink, Nat.cast_zero, Finset.sum_const_zero,
      sub_zero] at hnet
    have hsum_all : ∑ u ∈ S, (f u .sink : ℤ) =
        ∑ u : FlowVertex J I.horizon, (f u .sink : ℤ) := by
      have := Finset.add_sum_erase (Finset.univ : Finset (FlowVertex J I.horizon))
        (fun u ↦ (f u .sink : ℤ)) (Finset.mem_univ .sink)
      simp only [hzero_out_sink, Nat.cast_zero, zero_add] at this
      exact this
    rw [hsum_all, FlowVertex.sum_univ] at hnet
    have h0s : f .source .sink = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap .source .sink)
    have h0j : ∀ j, f (.job j) .sink = 0 := fun j ↦
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.job j) .sink)
    have h0w : f .sink .sink = 0 := hzero_out_sink .sink
    simp only [h0s, h0j, h0w, Nat.cast_zero, Finset.sum_const_zero, add_zero, zero_add] at hnet
    have hcast : (((∑ t : Fin (I.horizon + 1), f (.slot t) .sink) + f .aux .sink : ℕ) : ℤ) =
        (I.totalProcVol : ℤ) := by
      simpa [Nat.cast_add, Nat.cast_sum] using hnet.symm
    exact Int.ofNat.inj hcast
  have hslot_sink : ∀ t : Fin (I.horizon + 1), f (.slot t) .sink = l t := by
    have hle_t : ∀ t : Fin (I.horizon + 1), f (.slot t) .sink ≤ l t := fun t ↦
      by simpa [schedFlowNetwork] using f.le_cap (.slot t) .sink
    have hle_a : f .aux .sink ≤ I.totalProcVol - ∑ t, l t := by
      simpa [schedFlowNetwork] using f.le_cap .aux .sink
    have hsum_le : ∑ t : Fin (I.horizon + 1), f (.slot t) .sink ≤ ∑ t, l t :=
      Finset.sum_le_sum fun t _ ↦ hle_t t
    have hsum_eq : ∑ t : Fin (I.horizon + 1), f (.slot t) .sink = ∑ t, l t := by omega
    have heq := (Finset.sum_eq_sum_iff_of_le fun t _ ↦ hle_t t).mp hsum_eq
    exact fun t ↦ heq t (Finset.mem_univ t)
  have hslot_bounds : ∀ t : Fin (I.horizon + 1),
      l t ≤ (∑ j : J, f (.job j) (.slot t)) ∧ (∑ j : J, f (.job j) (.slot t)) ≤ u t := by
    intro t
    have hcons := f.conserve (.slot t) (by simp [schedFlowNetwork]) (by simp [schedFlowNetwork])
    rw [FlowVertex.sum_univ, FlowVertex.sum_univ] at hcons
    have hin_s : f .source (.slot t) = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap .source (.slot t))
    have hin_t : ∀ t', f (.slot t') (.slot t) = 0 := fun t' ↦
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.slot t') (.slot t))
    have hin_a : f .aux (.slot t) = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap .aux (.slot t))
    have hin_w : f .sink (.slot t) = 0 := hzero_out_sink (.slot t)
    have hout_s : f (.slot t) .source = 0 := hzero_in_source (.slot t)
    have hout_j : ∀ j, f (.slot t) (.job j) = 0 := fun j ↦
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.slot t) (.job j))
    have hout_t : ∀ t', f (.slot t) (.slot t') = 0 := fun t' ↦
      Nat.eq_zero_of_le_zero (by simpa [schedFlowNetwork] using f.le_cap (.slot t) (.slot t'))
    simp only [hin_s, hin_t, hin_a, hin_w, hout_s, hout_j, hout_t, Finset.sum_const_zero,
      add_zero, zero_add] at hcons
    have hcap_a : f (.slot t) .aux ≤ u t - l t := by
      simpa [schedFlowNetwork] using f.le_cap (.slot t) .aux
    have hws := hslot_sink t
    have hl_le := hl_le_u t
    omega
  have hjob_slot_le_one : ∀ j t, f (.job j) (.slot t) ≤ 1 := by
    intro j t
    have hc := f.le_cap (.job j) (.slot t)
    simp only [schedFlowNetwork] at hc
    split_ifs at hc <;> omega
  have hjob_slot_exec : ∀ j t, f (.job j) (.slot t) = 1 → t ∈ I.execInterval j := by
    intro j t h1
    have hc := f.le_cap (.job j) (.slot t)
    simp only [schedFlowNetwork] at hc
    split_ifs at hc with hmem
    · exact hmem
    · omega
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let active (t : Fin (I.horizon + 1)) : Finset (Fin (Fintype.card J)) :=
    Finset.univ.filter fun idx ↦ f (.job (eJ idx)) (.slot t) = 1
  have hactive_card : ∀ t, (active t).card = ∑ j : J, f (.job j) (.slot t) := by
    intro t
    rw [← Fintype.sum_equiv eJ (fun idx ↦ f (.job (eJ idx)) (.slot t))
      (fun j ↦ f (.job j) (.slot t)) (fun _ ↦ rfl)]
    simp only [active, Finset.card_filter]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hle := hjob_slot_le_one (eJ idx) t
    split_ifs with h1 <;> omega
  have hactive_le_m : ∀ t, (active t).card ≤ I.numProcs := fun t ↦
    le_trans (hactive_card t ▸ (hslot_bounds t).2) (hu_le_m t)
  have hruns : ∀ j t, (scheduleOfFlow I f).runsAt j t ↔ f (.job j) (.slot t) = 1 := by
    intro j t
    constructor
    · rintro ⟨k, hk⟩
      simp only [scheduleOfFlow] at hk
      split_ifs at hk with h
      have hj : eJ ((active t).orderEmbOfFin rfl ⟨k.val, h⟩) = j := Option.some.inj hk
      have hmem := Finset.orderEmbOfFin_mem (active t) rfl ⟨k.val, h⟩
      have h1 : f (.job (eJ ((active t).orderEmbOfFin rfl ⟨k.val, h⟩))) (.slot t) = 1 :=
        (Finset.mem_filter.mp hmem).2
      rwa [hj] at h1
    · intro h1
      have hidx_mem : eJ.symm j ∈ active t := by
        simp [active, h1]
      have hrange : eJ.symm j ∈ Set.range ((active t).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hidx_mem
      obtain ⟨r, hr⟩ := hrange
      let k : Fin I.numProcs := ⟨r.val, lt_of_lt_of_le r.isLt (hactive_le_m t)⟩
      refine ⟨k, ?_⟩
      change (if h : r.val < (active t).card then
          some (eJ ((active t).orderEmbOfFin rfl ⟨r.val, h⟩)) else none) = some j
      rw [dite_eq_left r.isLt]
      have hr' : (active t).orderEmbOfFin rfl ⟨r.val, r.isLt⟩ = eJ.symm j := hr
      rw [hr', Equiv.apply_symm_apply]
  have hbusy : ∀ k t, (scheduleOfFlow I f).busyPattern k t = decide (k.val < (active t).card) := by
    intro k t
    rw [Schedule.busyPattern_eq_isSome]
    change (if h : k.val < (active t).card then
        some (eJ ((active t).orderEmbOfFin rfl ⟨k.val, h⟩)) else none).isSome =
      decide (k.val < (active t).card)
    split_ifs with h <;> simp [h]
  have hbusyCount : ∀ t, busyCount (scheduleOfFlow I f).busyPattern t = (active t).card := by
    intro t
    rw [busyCount_eq_card]
    simp only [hbusy, decide_eq_true_eq]
    have hle := hactive_le_m t
    have hbij : (Finset.univ.filter fun k : Fin I.numProcs ↦ k.val < (active t).card).card =
        (Finset.range (active t).card).card := by
      refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
      · intro n hn
        have hn' := Finset.mem_range.mp hn
        exact ⟨⟨n, lt_of_lt_of_le hn' hle⟩, by simp [hn'], rfl⟩
    rw [hbij, Finset.card_range]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro k t j hk
    exact hjob_slot_exec j t ((hruns j t).mp ⟨k, hk⟩)
  · intro t k₁ k₂ j h1 h2
    simp only [scheduleOfFlow] at h1 h2
    split_ifs at h1 with hk1
    split_ifs at h2 with hk2
    have heq := eJ.injective (Option.some.inj (h1.trans h2.symm))
    have hidx := ((active t).orderEmbOfFin rfl).injective heq
    have hval : k₁.val = k₂.val := by simpa using congrArg Fin.val hidx
    exact Fin.ext hval
  · intro j
    rw [Schedule.volJob_eq_card]
    have hfilt : (Finset.univ.filter fun t ↦ (scheduleOfFlow I f).runsAt j t).card =
        ∑ t : Fin (I.horizon + 1), f (.job j) (.slot t) := by
      simp only [Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [hruns j t]
      have hle := hjob_slot_le_one j t
      split_ifs with h1 <;> omega
    rw [hfilt, hjob_out j]
  · intro t
    rw [hbusyCount t, hactive_card t]
    exact hslot_bounds t
  · rw [hasStairProperty_iff]
    intro t k₁ k₂ hle hk₂
    rw [hbusy] at hk₂ ⊢
    simp only [decide_eq_true_eq] at hk₂ ⊢
    exact lt_of_le_of_lt hle hk₂

/-- Constructs an integral flow of value `P` in `schedFlowNetwork I l u` from any bounded-feasible
schedule `S` (`main.tex:797–811`). -/
noncomputable def flowOfSchedule {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ} {S : Schedule I}
    (hS : S.IsBoundedFeasible l u) :
    (schedFlowNetwork I l u).Flow := by
  classical
  refine
    { toFun := fun
        | .source, .job j => I.procVol j
        | .job j, .slot t => if S.runsAt j t then 1 else 0
        | .slot t, .aux => busyCount S.busyPattern t - l t
        | .slot t, .sink => l t
        | .aux, .sink => I.totalProcVol - ∑ t : Fin (I.horizon + 1), l t
        | _, _ => 0
      le_cap := ?_
      conserve := ?_ }
  · intro x y
    cases x <;> cases y <;> simp only [schedFlowNetwork, le_refl]
    · rename_i j t
      split_ifs with hr hm
      · exact le_rfl
      · obtain ⟨k, hk⟩ := hr
        exact absurd (hS.feasible.in_exec k t j hk) hm
      · exact Nat.zero_le 1
      · exact le_rfl
    · rename_i t
      have := (hS.bounds t).2
      omega
  · intro v hvs hvt
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | job j =>
      rw [FlowVertex.sum_univ, FlowVertex.sum_univ]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      have hcomp := hS.feasible.complete j
      rw [Schedule.volJob_eq_card, Finset.card_filter] at hcomp
      exact hcomp.symm
    | slot t =>
      rw [FlowVertex.sum_univ, FlowVertex.sum_univ]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      have hvol : ∑ j : J, (if S.runsAt j t then 1 else 0) = busyCount S.busyPattern t := by
        have hv := hS.feasible.vol_singleton t
        rw [Schedule.vol_eq_sum] at hv
        have hv' : ∑ j : J, S.volJob j {t} = ∑ j : J, (if S.runsAt j t then 1 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Schedule.volJob_eq_card, Finset.card_filter, Finset.sum_singleton]
        rw [← hv', hv]
      rw [hvol]
      have hl := (hS.bounds t).1
      omega
    | aux =>
      rw [FlowVertex.sum_univ, FlowVertex.sum_univ]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      have hsum_bc : ∑ t : Fin (I.horizon + 1), busyCount S.busyPattern t = I.totalProcVol := by
        rw [← hS.feasible.vol_eq_sum_busyCount, hS.feasible.vol_univ]
      have hsum_add : (∑ t : Fin (I.horizon + 1), (busyCount S.busyPattern t - l t)) +
          (∑ t : Fin (I.horizon + 1), l t) = I.totalProcVol := by
        rw [← Finset.sum_add_distrib, ← hsum_bc]
        refine Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hS.bounds t).1
      omega

/-- The flow built from a bounded-feasible schedule has value `P`. -/
theorem flowOfSchedule_value {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ} {S : Schedule I} (hS : S.IsBoundedFeasible l u) :
    (flowOfSchedule I hS).value = (I.totalProcVol : ℤ) := by
  classical
  simp only [Network.Flow.value, Network.Flow.netOut]
  rw [FlowVertex.sum_univ, FlowVertex.sum_univ, Instance.totalProcVol_eq_sum (I := I)]
  simp [flowOfSchedule, schedFlowNetwork]

/-- **Lemma `lemma:flow_feasibility`** (`main.tex:284–286, 782–812`): there exists a feasible
solution to *deadline-scheduling-with-processor-bounds* `(l, u)` if and only if the maximum
`α`-`ω` flow in the flow network of Figure 1 has value `P`. -/
theorem lemma_flow_feasibility {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ}
    (hl_le_u : ∀ t, l t ≤ u t) (hu_le_m : ∀ t, u t ≤ I.numProcs)
    (hsum : ∑ t : Fin (I.horizon + 1), l t ≤ I.totalProcVol) :
    Schedule.BoundedInstanceFeasible I l u ↔
      ∃ f : (schedFlowNetwork I l u).Flow, f.IsMaxFlow ∧ f.value = (I.totalProcVol : ℤ) := by
  rw [Schedule.boundedInstanceFeasible_iff]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨flowOfSchedule I hS, ?_, flowOfSchedule_value I hS⟩
    intro g
    rw [flowOfSchedule_value I hS]
    exact flow_value_le_totalProcVol I l u g
  · rintro ⟨f, _, hval⟩
    exact ⟨scheduleOfFlow I f,
      (scheduleOfFlow_isBoundedFeasible_and_stair I hl_le_u hu_le_m hsum hval).1⟩

/-- **Lemma `lemma:cut`** (`main.tex:344–347, 814–843`): for every `α`-`ω` cut `S` in the
flow network of Figure 1, letting `Q(S) = {t | v_t ∈ S}` and `Q(Sᶜ) = {t | v_t ∉ S}`, the
cut capacity satisfies `c(S) ≥ P - def(Q(S))` or `c(S) ≥ P - exc(Q(Sᶜ))`. -/
theorem lemma_cut {J : Type*} [Fintype J] [DecidableEq J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ}
    (hl_le_u : ∀ t, l t ≤ u t) (hsum : ∑ t : Fin (I.horizon + 1), l t ≤ I.totalProcVol)
    {S : Finset (FlowVertex J I.horizon)} (hS : (schedFlowNetwork I l u).IsCut S) :
    let Q_S : Finset (Fin (I.horizon + 1)) := Finset.univ.filter fun t ↦ FlowVertex.slot t ∈ S
    let Q_Sbar : Finset (Fin (I.horizon + 1)) := Finset.univ.filter fun t ↦ FlowVertex.slot t ∉ S
    (I.totalProcVol : ℤ) - I.deficiency u Q_S ≤ ((schedFlowNetwork I l u).cutCapacity S : ℤ) ∨
      (I.totalProcVol : ℤ) - I.excess l Q_Sbar ≤ ((schedFlowNetwork I l u).cutCapacity S : ℤ) := by
  intro Q_S Q_Sbar
  let N := schedFlowNetwork I l u
  have hs_mem : FlowVertex.source ∈ S := hS.1
  have ht_not : FlowVertex.sink ∉ S := hS.2
  let J_S : Finset J := Finset.univ.filter fun j ↦ FlowVertex.job j ∈ S
  let J_Sbar : Finset J := Finset.univ.filter fun j ↦ FlowVertex.job j ∉ S
  have hcap_expand : N.cutCapacity S =
      (∑ j ∈ J_Sbar, I.procVol j) +
      (∑ j ∈ J_S, (I.execInterval j \ Q_S).card) +
      (∑ t ∈ Q_S, if FlowVertex.aux ∈ S then l t else u t) +
      (if FlowVertex.aux ∈ S then I.totalProcVol - ∑ t, l t else 0) := by
    simp only [Network.cutCapacity]
    have hrew : ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, N.cap x y =
        ∑ x : FlowVertex J I.horizon,
          if x ∈ S then ∑ y : FlowVertex J I.horizon, if y ∉ S then N.cap x y else 0 else 0 := by
      rw [← Finset.sum_filter]
      have hSf : Finset.univ.filter (· ∈ S) = S := by ext x; simp
      rw [hSf]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      have hScf : Finset.univ.filter (· ∉ S) = Finset.univ \ S := by ext y; simp
      rw [hScf]
    rw [hrew, FlowVertex.sum_univ]
    simp only [hs_mem, ↓reduceIte, ht_not, add_zero]
    have hsrc : (∑ y : FlowVertex J I.horizon, if y ∉ S then N.cap .source y else 0) =
        ∑ j ∈ J_Sbar, I.procVol j := by
      rw [FlowVertex.sum_univ]
      simp only [N, schedFlowNetwork, ite_self, Finset.sum_const_zero, add_zero, zero_add]
      rw [← Finset.sum_filter]
    have hjob : (∑ j : J, if FlowVertex.job j ∈ S then
        ∑ y : FlowVertex J I.horizon, if y ∉ S then N.cap (.job j) y else 0 else 0) =
        ∑ j ∈ J_S, (I.execInterval j \ Q_S).card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [FlowVertex.sum_univ]
      simp only [N, schedFlowNetwork, ite_self, Finset.sum_const_zero, add_zero, zero_add]
      have heq : (I.execInterval j \ Q_S) =
          Finset.univ.filter fun t ↦ FlowVertex.slot t ∉ S ∧ t ∈ I.execInterval j := by
        ext t
        simp [Q_S, and_comm]
      rw [heq, Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp_all
    have hslot : (∑ t : Fin (I.horizon + 1), if FlowVertex.slot t ∈ S then
        ∑ y : FlowVertex J I.horizon, if y ∉ S then N.cap (.slot t) y else 0 else 0) =
        ∑ t ∈ Q_S, if FlowVertex.aux ∈ S then l t else u t := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [FlowVertex.sum_univ]
      simp only [N, schedFlowNetwork, ht_not, not_false_eq_true, ↓reduceIte, ite_self,
        Finset.sum_const_zero, add_zero, zero_add]
      by_cases ha : FlowVertex.aux ∈ S
      · simp [ha]
      · simp only [ha, not_false_eq_true, ↓reduceIte]
        have := hl_le_u t
        omega
    have haux : (if FlowVertex.aux ∈ S then
        ∑ y : FlowVertex J I.horizon, if y ∉ S then N.cap .aux y else 0 else 0) =
        if FlowVertex.aux ∈ S then I.totalProcVol - ∑ t, l t else 0 := by
      split_ifs with ha
      · rw [FlowVertex.sum_univ]
        simp [N, schedFlowNetwork, ht_not]
      · rfl
    rw [hsrc, hjob, hslot, haux]
  have hP_split : I.totalProcVol = (∑ j ∈ J_Sbar, I.procVol j) + ∑ j ∈ J_S, I.procVol j := by
    rw [Instance.totalProcVol_eq_sum]
    simp only [J_Sbar, J_S]
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ FlowVertex.job j ∈ S) _).symm
  by_cases haux : FlowVertex.aux ∈ S
  · right
    simp only [haux, ↓reduceIte] at hcap_expand
    have hbar : ∀ j : J, (I.execInterval j \ Q_S) = I.execInterval j ∩ Q_Sbar := by
      intro j
      ext t
      simp [Q_S, Q_Sbar]
    have h1 : ∑ j ∈ J_Sbar, I.pvJob j Q_Sbar ≤ ∑ j ∈ J_Sbar, I.procVol j :=
      Finset.sum_le_sum fun j _ ↦ I.pvJob_le_procVol j Q_Sbar
    have h2 : ∑ j ∈ J_S, I.pvJob j Q_Sbar ≤ ∑ j ∈ J_S, (I.execInterval j \ Q_S).card := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hbar j]
      exact I.pvJob_le_card_inter j Q_Sbar
    have hpv_split : I.pv Q_Sbar = (∑ j ∈ J_Sbar, I.pvJob j Q_Sbar) +
        ∑ j ∈ J_S, I.pvJob j Q_Sbar := by
      rw [Instance.pv_eq_sum]
      simp only [J_Sbar, J_S]
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ FlowVertex.job j ∈ S) _).symm
    have hl_split : ∑ t : Fin (I.horizon + 1), l t = (∑ t ∈ Q_S, l t) + ∑ t ∈ Q_Sbar, l t := by
      simp only [Q_S, Q_Sbar]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t ↦ FlowVertex.slot t ∈ S) _).symm
    have hnat : I.totalProcVol + I.pv Q_Sbar ≤ N.cutCapacity S + ∑ t ∈ Q_Sbar, l t := by
      omega
    rw [Instance.excess_eq_sub]
    have hcast : ((I.totalProcVol + I.pv Q_Sbar : ℕ) : ℤ) ≤
        ((N.cutCapacity S + ∑ t ∈ Q_Sbar, l t : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  · left
    simp only [haux, ↓reduceIte, add_zero] at hcap_expand
    have h2 : ∑ j ∈ J_S, I.procVol j ≤
        (∑ j ∈ J_S, (I.execInterval j \ Q_S).card) + ∑ j ∈ J_S, I.fvJob j Q_S := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ I.procVol_le_card_sdiff_add_fvJob j Q_S
    have hfv_le : ∑ j ∈ J_S, I.fvJob j Q_S ≤ I.fv Q_S := by
      rw [Instance.fv_eq_sum]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ J_S)
    have hnat : I.totalProcVol + ∑ t ∈ Q_S, u t ≤ N.cutCapacity S + I.fv Q_S := by
      omega
    rw [Instance.deficiency_eq_sub]
    have hcast : ((I.totalProcVol + ∑ t ∈ Q_S, u t : ℕ) : ℤ) ≤
        ((N.cutCapacity S + I.fv Q_S : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith

/-- **Lemma `lemma:feasibility`** (`main.tex:349–351, 845–853`): an instance of
*deadline-scheduling-with-processor-bounds* `(l, u)` (with `l t ≤ u t ≤ m`) is feasible if
and only if `def(Q) ≤ 0` and `exc(Q) ≤ 0` for every subset `Q ⊆ T`. -/
theorem lemma_feasibility {J : Type*} [Fintype J] (I : Instance J)
    {l u : Fin (I.horizon + 1) → ℕ}
    (hl_le_u : ∀ t, l t ≤ u t) (hu_le_m : ∀ t, u t ≤ I.numProcs) :
    Schedule.BoundedInstanceFeasible I l u ↔
      ∀ Q : Finset (Fin (I.horizon + 1)), I.deficiency u Q ≤ 0 ∧ I.excess l Q ≤ 0 := by
  classical
  constructor
  · intro hfeas Q
    obtain ⟨S, hS⟩ := (Schedule.boundedInstanceFeasible_iff I l u).mp hfeas
    constructor
    · rw [Instance.deficiency_eq_sub]
      have h1 : I.fv Q ≤ S.vol Q := hS.feasible.fv_le_vol Q
      have h2 : S.vol Q ≤ ∑ t ∈ Q, u t := by
        rw [hS.feasible.vol_eq_sum_busyCount]
        exact Finset.sum_le_sum fun t _ ↦ (hS.bounds t).2
      have hcast : (I.fv Q : ℤ) ≤ ((∑ t ∈ Q, u t : ℕ) : ℤ) := by exact_mod_cast le_trans h1 h2
      push_cast at hcast
      omega
    · rw [Instance.excess_eq_sub]
      have h1 : ∑ t ∈ Q, l t ≤ S.vol Q := by
        rw [hS.feasible.vol_eq_sum_busyCount]
        exact Finset.sum_le_sum fun t _ ↦ (hS.bounds t).1
      have h2 : S.vol Q ≤ I.pv Q := hS.feasible.vol_le_pv Q
      have hcast : ((∑ t ∈ Q, l t : ℕ) : ℤ) ≤ (I.pv Q : ℤ) := by exact_mod_cast le_trans h1 h2
      push_cast at hcast
      omega
  · intro hall
    have hsum : ∑ t : Fin (I.horizon + 1), l t ≤ I.totalProcVol := by
      have hexc := (hall Finset.univ).2
      rw [Instance.excess_eq_sub] at hexc
      have hpv_le : I.pv Finset.univ ≤ I.totalProcVol := by
        rw [Instance.pv_eq_sum, Instance.totalProcVol_eq_sum]
        exact Finset.sum_le_sum fun j _ ↦ I.pvJob_le_procVol j Finset.univ
      have hcast : ((∑ t : Fin (I.horizon + 1), l t : ℕ) : ℤ) ≤ (I.pv Finset.univ : ℤ) := by
        push_cast
        omega
      have hle : ∑ t : Fin (I.horizon + 1), l t ≤ I.pv Finset.univ := by exact_mod_cast hcast
      exact le_trans hle hpv_le
    obtain ⟨f, S, hfmax, hSmin, hval_eq⟩ :=
      Network.exists_maxFlow_eq_minCut (N := schedFlowNetwork I l u)
        (schedFlowNetwork_s_ne_t I l u)
    have hcut := lemma_cut I hl_le_u hsum hSmin.1
    have hge : (I.totalProcVol : ℤ) ≤ ((schedFlowNetwork I l u).cutCapacity S : ℤ) := by
      rcases hcut with h1 | h2
      · have hdef := (hall (Finset.univ.filter fun t ↦ FlowVertex.slot t ∈ S)).1
        omega
      · have hexc := (hall (Finset.univ.filter fun t ↦ FlowVertex.slot t ∉ S)).2
        omega
    have hle := flow_value_le_totalProcVol I l u f
    have hfval : f.value = (I.totalProcVol : ℤ) := by omega
    exact (lemma_flow_feasibility I hl_le_u hu_le_m hsum).mpr ⟨f, hfmax, hfval⟩

attribute [nolint defsWithUnderscore]
  instDecidableEqFlowVertex instDecidableEqFlowVertex.decEq FlowVertex.instFintype
  schedFlowNetwork scheduleOfFlow flowOfSchedule

end Papers.arxiv_2307_00949

end
