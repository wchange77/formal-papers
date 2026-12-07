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

public import Papers.arxiv_2203_14310.MultiMachineTwoEntry
public import Papers.arxiv_2203_14310.MultiMachinePartition
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Two-Machine `O(√n log² n)` Dynamic Interval Scheduling (§3.1, `theorem:n12_two`)

This module completes Section 3.1 (`main.tex:899-1084`) on top of `MultiMachineTwoEntry` and
`MultiMachinePartition` as an executable `Cslib.DataStructure.StateTransitionImpl` of `disSpec α 2`
together with a `Cslib.DataStructure.Amortized` certificate proving
`O((√|S| + 1) * (log₂(|S| + 2) + 1)²)` amortized visit cost per insert, delete, and query.

## Main definitions

- `twoB`, `twoLim`, `twoLog`: epoch block-size and rebuild parameters (`B = √E + 1`).
- `TwoMachineDisState`, `TwoMachineDisState.CoreRep`, `TwoMachineDisState.Rep`,
  `TwoMachineDisState.empty`.
- `twoMachineDisQueryWithCost`, `rebuildTwoEpochWithCost`, `twoMachineDisInsertLocalWithCost`,
  `twoMachineDisDeleteLocalWithCost`, `maybeRebuildTwoEpochWithCost`, `twoMachineDisStep`.
- `twoDisPotential`, `twoDisCharge`, `twoMachineDisImpl`.

## Main results

- `twoMachineDisQueryWithCost_spec`: exact `optISPlus 2 S` in `O(√E log² E)` worst-case visits.
- `theorem_n12_two`: `Amortized` certificate for 2-machine DIS (`O(√n log² n)` amortized).
- `theorem_n12_two_client`: adaptive-client corollary from the empty state.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section TwoMachineDynamic

variable {α : Type} [LinearOrder α]

/-! ### Epoch Parameters & Arithmetic Lemmas -/

/-- Target part block size `B = ⌊√E⌋ + 1` for the 2-machine algorithm. -/
@[expose] def twoB (E : ℕ) : ℕ := Nat.sqrt E + 1

/-- Epoch rebuild interval `min (twoB E) (max 1 (E / 2))` ensuring both `|S| = Θ(E)` and part sizes
stay `≤ 2 * twoB E` without splits or merges. -/
@[expose] def twoLim (E : ℕ) : ℕ := min (twoB E) (max 1 (E / 2))

/-- Uniform logarithmic factor `Nat.log 2 (4 * E + 8) + 6` for epoch size `E`. -/
@[expose] def twoLog (E : ℕ) : ℕ := Nat.log 2 (4 * E + 8) + 6

theorem one_le_twoB (E : ℕ) : 1 ≤ twoB E := by unfold twoB; omega

theorem one_le_twoLim (E : ℕ) : 1 ≤ twoLim E := by
  unfold twoLim twoB; omega

theorem twoLim_le_twoB (E : ℕ) : twoLim E ≤ twoB E := min_le_left _ _

theorem twoLim_le_half {E : ℕ} (hE : 2 ≤ E) : twoLim E ≤ E / 2 := by
  have h1 : twoLim E ≤ max 1 (E / 2) := min_le_right _ _
  have h2 : max 1 (E / 2) = E / 2 := max_eq_right (by omega)
  omega

theorem lt_twoB_sq (E : ℕ) : E < twoB E * twoB E := by
  unfold twoB
  exact Nat.lt_succ_sqrt E

theorem epoch_le_four_mul_twoB_mul_twoLim {E : ℕ} (hE : 1 ≤ E) :
    E ≤ 4 * twoB E * twoLim E := by
  unfold twoLim
  by_cases hle : twoB E ≤ max 1 (E / 2)
  · rw [min_eq_left hle]
    have hsq := lt_twoB_sq E
    nlinarith only [hsq]
  · rw [min_eq_right (le_of_not_ge hle)]
    have hB2 : 2 ≤ twoB E := by
      unfold twoB
      have : 1 ≤ Nat.sqrt E := Nat.le_sqrt.mpr (by omega)
      omega
    by_cases h4 : 4 ≤ E
    · have hm : max 1 (E / 2) = E / 2 := max_eq_right (by omega)
      rw [hm]
      nlinarith only [hB2, h4, show E ≤ 2 * (E / 2) + 1 by omega]
    · have hm : 1 ≤ max 1 (E / 2) := le_max_left _ _
      nlinarith only [hB2, h4, hm]

theorem twoB_le_two_mul {E n : ℕ} (hE : E ≤ 2 * n + 1) :
    twoB E ≤ 2 * (Nat.sqrt n + 1) := by
  unfold twoB
  have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have h1 : 1 ≤ Nat.sqrt n + 1 := by omega
  have hlt : E < (2 * (Nat.sqrt n + 1)) * (2 * (Nat.sqrt n + 1)) := by
    nlinarith only [hE, hsq, h1]
  have hsqrt : Nat.sqrt E < 2 * (Nat.sqrt n + 1) := Nat.sqrt_lt.mpr hlt
  omega

private theorem log2_mul_two_pow (n k : ℕ) (hn : 0 < n) :
    Nat.log 2 (n * 2 ^ k) = Nat.log 2 n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.log_mul_base Nat.one_lt_two (by positivity), ih]
    omega

theorem twoLog_le_six_mul {E n : ℕ} (hE : E ≤ 2 * n + 1) :
    twoLog E ≤ 6 * (Nat.log 2 (n + 2) + 1) := by
  unfold twoLog
  have hbound : 4 * E + 8 ≤ (n + 2) * 2 ^ 3 := by omega
  have hlog1 : Nat.log 2 (4 * E + 8) ≤ Nat.log 2 ((n + 2) * 2 ^ 3) :=
    Nat.log_mono_right hbound
  have hlog2 : Nat.log 2 ((n + 2) * 2 ^ 3) = Nat.log 2 (n + 2) + 3 :=
    log2_mul_two_pow (n + 2) 3 (by omega)
  have hpos : 1 ≤ Nat.log 2 (n + 2) := by
    have h1 : (1 : ℕ) = Nat.log 2 2 := by decide
    rw [h1]
    exact Nat.log_mono_right (by omega)
  omega

theorem twoLog_le_two_mul_of_le_two_mul {E E' : ℕ} (hE : E' ≤ 2 * E) :
    twoLog E' ≤ twoLog E + 1 := by
  unfold twoLog
  have hbound : 4 * E' + 8 ≤ (4 * E + 8) * 2 ^ 1 := by omega
  have hlog1 : Nat.log 2 (4 * E' + 8) ≤ Nat.log 2 ((4 * E + 8) * 2 ^ 1) :=
    Nat.log_mono_right hbound
  have hlog2 : Nat.log 2 ((4 * E + 8) * 2 ^ 1) = Nat.log 2 (4 * E + 8) + 1 :=
    log2_mul_two_pow (4 * E + 8) 1 (by omega)
  omega

theorem twoLim_le_self {E : ℕ} (hE : 1 ≤ E) : twoLim E ≤ E := by
  by_cases h2 : 2 ≤ E
  · have := twoLim_le_half h2; omega
  · have hE1 : E = 1 := by omega
    subst hE1; simp [twoLim, twoB]

end TwoMachineDynamic

/-! ### Global State & Representation Invariant -/

/-- Global state of the `O(√n log² n)` 2-machine DIS structure (§3.1). -/
structure TwoMachineDisState (α : Type) [LinearOrder α] where
  /-- Epoch reference size `E ≥ 1`. -/
  epochN : ℕ
  /-- Number of updates executed in the current epoch (`< twoLim epochN`). -/
  opsInEpoch : ℕ
  /-- Current active interval set `S`. -/
  allItems : Finset (Interval α)
  /-- Strictly sorted finish-time separators partitioning `S` into `≤ twoB epochN` parts. -/
  seps : List (Interval α)
  /-- Balanced static index over `seps`. -/
  sepMap : StaticMap (Interval α) ℕ
  /-- Per-part `(items, TwoMachinePart)` array. -/
  parts : Array (Finset (Interval α) × TwoMachinePart α)

section TwoMachineDynamic

variable {α : Type} [LinearOrder α]

/-- Core representation invariant allowing `opsInEpoch ≤ twoLim epochN` right before an optional
epoch rebuild. -/
@[expose] def TwoMachineDisState.CoreRep (S : Finset (Interval α))
    (c : TwoMachineDisState α) : Prop :=
  1 ≤ c.epochN ∧
  c.opsInEpoch ≤ twoLim c.epochN ∧
  S.card ≤ c.epochN + c.opsInEpoch ∧
  (2 ≤ c.epochN → c.epochN ≤ S.card + c.opsInEpoch) ∧
  c.allItems = S ∧
  c.seps.Pairwise (· < ·) ∧
  FinSepMapValid c.seps c.sepMap ∧
  c.parts.size = c.seps.length + 1 ∧
  c.parts.size ≤ twoB c.epochN ∧
  (∀ (j : Fin (c.seps.length + 1)) (hj : j.1 < c.parts.size),
    (c.parts[j.1]'hj).1 = S.filter (fun I => finPartIndex c.seps I = j) ∧
    (c.parts[j.1]'hj).1.card ≤ twoB c.epochN + c.opsInEpoch ∧
    (c.parts[j.1]'hj).2.Rep (c.parts[j.1]'hj).1)

/-- Full steady-state invariant (`opsInEpoch < twoLim epochN`). -/
@[expose] def TwoMachineDisState.Rep (S : Finset (Interval α))
    (c : TwoMachineDisState α) : Prop :=
  c.opsInEpoch < twoLim c.epochN ∧ TwoMachineDisState.CoreRep S c

/-- Initial empty state representing `∅`. -/
@[expose] noncomputable def TwoMachineDisState.empty : TwoMachineDisState α :=
  let p0 := (TwoMachinePart.buildWithCost (α := α) ∅).1
  ⟨1, 0, ∅, [], (buildFinSepMapWithCost (α := α) []).1, #[(∅, p0)]⟩

/-- Initial empty state satisfies `TwoMachineDisState.Rep ∅`. -/
theorem TwoMachineDisState.rep_empty :
    TwoMachineDisState.Rep (∅ : Finset (Interval α)) (TwoMachineDisState.empty (α := α)) := by
  have hp0 := (TwoMachinePart.buildWithCost_spec (α := α) distinctEndpoints_empty).1
  have hsep := (buildFinSepMapWithCost_spec (α := α) List.Pairwise.nil).1
  unfold TwoMachineDisState.Rep TwoMachineDisState.CoreRep TwoMachineDisState.empty
  dsimp only
  refine ⟨one_le_twoLim 1, le_rfl, Nat.zero_le _, by simp, fun h => by omega,
    rfl, List.Pairwise.nil, hsep, rfl, by unfold twoB; simp, fun j hj => ?_⟩
  have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
  have hfe : (∅ : Finset (Interval α)).filter (fun I => finPartIndex [] I = j) = ∅ := by simp
  refine ⟨by simp, by simp, ?_⟩
  simpa [hj0] using hp0

/-- Steady-state epoch size satisfies `c.epochN ≤ 2 * S.card + 1`. -/
theorem TwoMachineDisState.Rep.epochN_le {S : Finset (Interval α)} {c : TwoMachineDisState α}
    (hr : c.Rep S) : c.epochN ≤ 2 * S.card + 1 := by
  by_cases h2 : 2 ≤ c.epochN
  · have hlim : c.opsInEpoch < c.epochN / 2 := lt_of_lt_of_le hr.1 (twoLim_le_half h2)
    have hlo := hr.2.2.2.2.1 h2
    omega
  · have := hr.2.1; omega

/-! ### Exact 2-Machine Query (`twoMachineDisQueryWithCost`) in `O(√n log² n)` Worst-Case -/

/-- Extract and sort a 2-element list of machine end times into a monotone pair `(e₀, e₁)`. -/
@[expose] def sortTwoEnds (l : List (WithBot α)) : WithBot α × WithBot α :=
  match l with
  | [a, b] => (min a b, max a b)
  | _ => (⊥, ⊥)

private theorem sortTwoEnds_spec {l : List (WithBot α)} {ends : Fin 2 → WithBot α}
    (hm : (l : Multiset (WithBot α)) = endsMultiset ends) :
    let pr := sortTwoEnds l
    pr.1 ≤ pr.2 ∧ endsMultiset ![pr.1, pr.2] = endsMultiset ends := by
  have hlen : l.length = 2 := by
    have hc := congrArg Multiset.card hm
    simp only [Multiset.coe_card, endsMultiset_eq_map, List.length_map, List.length_finRange] at hc
    exact hc
  match l, hlen with
  | [a, b], _ =>
    simp only [sortTwoEnds]
    refine ⟨min_le_max, ?_⟩
    rw [← hm]
    have hfin : List.finRange 2 = [0, 1] := by decide
    simp only [endsMultiset_eq_map, hfin, List.map_cons, List.map_nil, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hba, max_eq_left hba]
      change (b ::ₘ a ::ₘ 0) = (a ::ₘ b ::ₘ 0)
      exact Multiset.cons_swap b a 0

/-- One part transition in the 2-machine query: round `(e₀, e₁)`, call `evalEntryWithCost`,
unround, and sort the resulting 2 end times. -/
@[expose] def twoPartQueryStep (p : TwoMachinePart α)
    (e₀ e₁ : WithBot α) : ((WithBot α × WithBot α) × ℕ) × ℕ :=
  let r0 := roundEndWithCost p.base.t1 e₀
  let r1 := roundEndWithCost p.base.t1 e₁
  let ev := p.evalEntryWithCost r0.1 r1.1
  let raw := unroundList [r0.1, r1.1] [e₀, e₁] [ev.1.1.1, ev.1.1.2]
  let nxt := sortTwoEnds raw
  ((nxt, ev.1.2), r0.2 + r1.2 + ev.2 + 1)

/-- Fold `twoPartQueryStep` over parts `0, 1, ..., c.parts.size - 1`. -/
@[expose] def twoMachineDisQueryWithCost (c : TwoMachineDisState α) : ℕ × ℕ :=
  let init : (WithBot α × WithBot α) × ℕ × ℕ := ((⊥, ⊥), 0, 1)
  let res := c.parts.toList.foldl
    (fun acc entry =>
      let st := twoPartQueryStep entry.2 acc.1.1 acc.1.2
      (st.1.1, acc.2.1 + st.1.2, acc.2.2 + st.2))
    init
  (res.2.1, res.2.2)

/-- Exact specification and `O(√E log² E)` worst-case visit bound for
`twoMachineDisQueryWithCost`. -/
theorem twoMachineDisQueryWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {c : TwoMachineDisState α} (hr : c.Rep S) :
    (twoMachineDisQueryWithCost c).1 = optISPlus 2 S ∧
    (twoMachineDisQueryWithCost c).2 ≤ 700 * twoB c.epochN * (twoLog c.epochN) ^ 2 := by
  obtain ⟨hops_lt, hE1, hops_le, hS_hi, _, _, hsort, _, hsz, hpsz, hparts⟩ := hr
  set E := c.epochN
  set L := twoLog E
  have hL6 : 6 ≤ L := by unfold L twoLog; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL6]
  have hB1 : 1 ≤ twoB E := one_le_twoB E
  have hLimB : twoLim E ≤ twoB E := twoLim_le_twoB E
  have hLimE : twoLim E ≤ E := twoLim_le_self hE1
  let partOf : Fin (c.seps.length + 1) → Finset (Interval α) :=
    fun j => S.filter (fun I => finPartIndex c.seps I = j)
  let prefixOf : ℕ → List (Interval α) := fun k =>
    ((List.finRange (c.seps.length + 1)).take k).flatMap fun j => (partOf j).sort (· ≤ ·)
  have hfold : ∀ k (hk : k ≤ c.parts.size),
      let r := (c.parts.toList.take k).foldl
        (fun (acc : (WithBot α × WithBot α) × ℕ × ℕ) entry =>
          let st := twoPartQueryStep entry.2 acc.1.1 acc.1.2
          (st.1.1, acc.2.1 + st.1.2, acc.2.2 + st.2))
        ((⊥, ⊥), 0, 1)
      let sim := simList 2 (fun _ => ⊥) (prefixOf k)
      r.1.1 ≤ r.1.2 ∧
      endsMultiset ![r.1.1, r.1.2] = endsMultiset sim.1 ∧
      r.2.1 = sim.2 ∧
      r.2.2 ≤ 1 + k * (660 * L ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil, prefixOf, List.flatMap_nil, simList_nil]
      refine ⟨le_rfl, ?_, trivial, by omega⟩
      have hfin : List.finRange 2 = [0, 1] := by decide
      simp only [endsMultiset_eq_map, hfin, List.map_cons, List.map_nil, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    | succ k ih =>
      intro hk
      have hk_lt : k < c.parts.size := by omega
      have hk_len : k < c.seps.length + 1 := by omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have htake_p : c.parts.toList.take (k + 1) =
          c.parts.toList.take k ++ [c.parts[k]'hk_lt] := by
        have hk_l : k < c.parts.toList.length := by simp [hk_lt]
        rw [List.take_succ_eq_append_getElem hk_l]
        rfl
      have htake_f : (List.finRange (c.seps.length + 1)).take (k + 1) =
          (List.finRange (c.seps.length + 1)).take k ++ [⟨k, hk_len⟩] := by
        have hk_fl : k < (List.finRange (c.seps.length + 1)).length := by simp [hk_len]
        rw [List.take_succ_eq_append_getElem hk_fl]
        simp
      have hpre_eq : prefixOf (k + 1) = prefixOf k ++ (partOf ⟨k, hk_len⟩).sort (· ≤ ·) := by
        simp only [prefixOf, htake_f, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      set acc := (c.parts.toList.take k).foldl
        (fun (acc : (WithBot α × WithBot α) × ℕ × ℕ) entry =>
          let st := twoPartQueryStep entry.2 acc.1.1 acc.1.2
          (st.1.1, acc.2.1 + st.1.2, acc.2.2 + st.2))
        ((⊥, ⊥), 0, 1)
      set P := partOf ⟨k, hk_len⟩
      have hpk := hparts ⟨k, hk_len⟩ hk_lt
      have hP_eq : (c.parts[k]'hk_lt).1 = P := hpk.1
      have hP_card_S : P.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hP_rep : (c.parts[k]'hk_lt).2.Rep P := hP_eq ▸ hpk.2.2
      have hP_hd : DistinctEndpoints P := hd.subset (Finset.filter_subset _ _)
      have hmono : Monotone (![acc.1.1, acc.1.2] : Fin 2 → WithBot α) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      have hlt_P : ∀ j : Fin 2, ∀ K ∈ P, ![acc.1.1, acc.1.2] j < (K.finish : WithBot α) := by
        intro j K hKP
        have hmem_ms : ![acc.1.1, acc.1.2] j ∈
            endsMultiset (simList 2 (fun _ => ⊥) (prefixOf k)).1 := by
          rw [← h2]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        rw [endsMultiset_eq_map, Multiset.mem_coe, List.mem_map] at hmem_ms
        obtain ⟨i, _, hi_eq⟩ := hmem_ms
        rw [← hi_eq]
        rcases simList_end_mem (fun _ => (⊥ : WithBot α)) (prefixOf k) i with
          ⟨_, hbot⟩ | ⟨I, hIpre, hIfin⟩
        · rw [hbot]; exact WithBot.bot_lt_coe K.finish
        · rw [hIfin, WithBot.coe_lt_coe]
          simp only [prefixOf, List.mem_flatMap] at hIpre
          obtain ⟨j0, hj0_take, hI_sort⟩ := hIpre
          rw [Finset.mem_sort, Finset.mem_filter] at hI_sort
          have hj0_lt : j0.1 < k := by
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj0_take
            rw [List.length_take] at hidx
            rw [List.getElem_take] at hget
            have hlt_idx : idx < k := by omega
            have hj0_eq : j0.1 = idx := by
              have h1 := congrArg Fin.val hget
              simp at h1; exact h1.symm
            omega
          have hKPf := Finset.mem_filter.mp hKP
          exact finish_lt_of_finPartIndex_lt hd hsort hI_sort.1 hKPf.1
            (by rw [hI_sort.2, hKPf.2]; exact hj0_lt)
      have ht1_eq : (c.parts[k]'hk_lt).2.base.t1 = (buildPartStartTreeWithCost P).1 :=
        hP_rep.1.2.1
      obtain ⟨hr0_eq, hr0_c⟩ := roundEndWithCost_spec P acc.1.1
      obtain ⟨hr1_eq, hr1_c⟩ := roundEndWithCost_spec P acc.1.2
      rw [← ht1_eq] at hr0_eq hr0_c hr1_eq hr1_c
      set u0 := (roundEndWithCost (c.parts[k]'hk_lt).2.base.t1 acc.1.1).1
      set u1 := (roundEndWithCost (c.parts[k]'hk_lt).2.base.t1 acc.1.2).1
      have hu_le : u0 ≤ u1 := by rw [hr0_eq, hr1_eq]; exact roundEnd_mono P h1
      have hv0 : ValidOrig P u0 := by rw [hr0_eq]; exact validOrig_roundEnd (hlt_P 0)
      have hv1 : ValidOrig P u1 := by rw [hr1_eq]; exact validOrig_roundEnd (hlt_P 1)
      obtain ⟨hev_ms, hev_cnt, hev_c⟩ :=
        TwoMachinePart.evalEntryWithCost_spec hP_hd hP_rep hu_le hv0 hv1
      have hru := round_unround_exact hP_hd ![acc.1.1, acc.1.2] hmono hlt_P
        (P.sort (· ≤ ·)) (fun K hK => (Finset.mem_sort _).mp hK)
      have hinit_eq : (fun j : Fin 2 => Slot.orig (roundEnd P (![acc.1.1, acc.1.2] j))) =
          pairSlots (Slot.orig u0, Slot.orig u1) := by
        funext j; fin_cases j
        · simp [pairSlots_zero, hr0_eq]
        · simp [pairSlots_one, hr1_eq]
      dsimp only at hru
      rw [hinit_eq] at hru
      have hms_eq_list : (([((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).1.1.1,
            ((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).1.1.2] : List (Slot α)) :
            Multiset (Slot α)) =
          (((List.finRange 2).map
            (slotSimList 2 (pairSlots (Slot.orig u0, Slot.orig u1)) (P.sort (· ≤ ·))).1 :
            List (Slot α)) : Multiset (Slot α)) := by
        have hfin : List.finRange 2 = [0, 1] := by decide
        have hL : slotsMultiset (pairSlots ((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).1.1) =
            (([((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).1.1.1,
              ((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).1.1.2] : List (Slot α)) :
              Multiset (Slot α)) := by
          simp [slotsMultiset_eq_map, pairSlots_eq, hfin]
        rw [← hL, hev_ms]; rfl
      have hfin2 : List.finRange 2 = [0, 1] := by decide
      have hunr_eq : (unroundList [u0, u1] [acc.1.1, acc.1.2]
            [((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).1.1.1,
             ((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).1.1.2] : Multiset (WithBot α)) =
          endsMultiset (simList 2 ![acc.1.1, acc.1.2] (P.sort (· ≤ ·))).1 := by
        have hu_map : [u0, u1] = [acc.1.1, acc.1.2].map (roundEnd P) := by
          simp [hr0_eq, hr1_eq]
        rw [hu_map, unroundList_eq_unroundEnds, unroundEnds_perm P [acc.1.1, acc.1.2] hms_eq_list]
        have he_map : [acc.1.1, acc.1.2] = (List.finRange 2).map ![acc.1.1, acc.1.2] := by
          simp [hfin2]
        rw [he_map]; exact hru.2
      obtain ⟨hsort_le, hsort_ms⟩ := sortTwoEnds_spec hunr_eq
      have hsim_ms := simList_multiset h2 (P.sort (· ≤ ·))
      have hlogP : Nat.log 2 (2 * P.card + 4) + 5 ≤ L := by
        have hP2 : 2 * P.card + 4 ≤ 4 * E + 8 := by omega
        have hlm := Nat.log_mono_right (b := 2) hP2
        unfold L twoLog; omega
      have hlogP1 : Nat.log 2 (P.card + 1) + 3 ≤ L := by
        have hlm := Nat.log_mono_right (b := 2) (show P.card + 1 ≤ 4 * E + 8 by omega)
        unfold L twoLog; omega
      have hev_cL : ((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).2 ≤ 650 * L ^ 2 :=
        hev_c.trans (Nat.mul_le_mul_left 650 (Nat.pow_le_pow_left hlogP 2))
      dsimp only
      rw [htake_p, List.foldl_append, List.foldl_cons, List.foldl_nil, hpre_eq, simList_append]
      dsimp only [twoPartQueryStep]
      refine ⟨hsort_le, hsort_ms.trans hsim_ms.2, ?_, ?_⟩
      · change acc.2.1 + ((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).1.2 =
          (simList 2 (fun _ => ⊥) (prefixOf k)).2 +
          (simList 2 (simList 2 (fun _ => ⊥) (prefixOf k)).1 (P.sort (· ≤ ·))).2
        rw [h3, hev_cnt, hru.1, hsim_ms.1]
      · change acc.2.2 + ((roundEndWithCost (c.parts[k]'hk_lt).2.base.t1 acc.1.1).2 +
          (roundEndWithCost (c.parts[k]'hk_lt).2.base.t1 acc.1.2).2 +
          ((c.parts[k]'hk_lt).2.evalEntryWithCost u0 u1).2 + 1) ≤ 1 + (k + 1) * (660 * L ^ 2)
        rw [Nat.succ_mul]
        nlinarith only [h4, hr0_c, hr1_c, hlogP1, hev_cL, hL6, hLsq]
  have htake_all : c.parts.toList.take c.parts.size = c.parts.toList := by
    rw [List.take_of_length_le (by simp)]
  have hpre_all : prefixOf c.parts.size = S.sort (· ≤ ·) := by
    have htake_f : (List.finRange (c.seps.length + 1)).take c.parts.size =
        List.finRange (c.seps.length + 1) := by
      rw [List.take_of_length_le (by simp [hsz])]
    simp only [prefixOf, htake_f, partOf]
    exact (sort_eq_flatMap_finPartIndex S hsort).symm
  obtain ⟨_, _, hcnt, hcost⟩ := hfold c.parts.size le_rfl
  dsimp only at hcnt hcost
  rw [htake_all] at hcnt hcost
  rw [hpre_all] at hcnt
  unfold twoMachineDisQueryWithCost
  dsimp only
  refine ⟨hcnt.trans (optISPlus_eq_simList 2 S).symm, ?_⟩
  have hmul : c.parts.size * (660 * L ^ 2) ≤ twoB E * (660 * L ^ 2) :=
    Nat.mul_le_mul_right _ hpsz
  have h1L : 1 ≤ twoB E * L ^ 2 := by nlinarith only [hB1, hL6, hLsq]
  nlinarith only [hcost, hmul, h1L]

/-! ### Epoch Rebuild, Local Updates & Potential Accounting -/

/-- Build an array of `(chunkFinset, TwoMachinePart)` pairs from finish-time chunks in
`O((|S| + |chunks|) * log² |S|)` visits. -/
@[expose] noncomputable def buildTwoPartsListWithCost (chunks : List (List (Interval α))) :
    List (Finset (Interval α) × TwoMachinePart α) × ℕ :=
  chunks.foldr
    (fun ch acc =>
      let P := ch.toFinset
      let bp := TwoMachinePart.buildWithCost P
      ((P, bp.1) :: acc.1, bp.2 + acc.2 + 1))
    ([], 1)

private theorem buildTwoPartsListWithCost_spec {S : Finset (Interval α)}
    (hd : DistinctEndpoints S) {L : ℕ} (hL6 : 6 ≤ L)
    (chunks : List (List (Interval α)))
    (hsub : ∀ ch ∈ chunks, ch.toFinset ⊆ S)
    (hlog : ∀ ch ∈ chunks, Nat.log 2 (2 * ch.toFinset.card + 4) + 5 ≤ L) :
    let res := buildTwoPartsListWithCost chunks
    res.1.length = chunks.length ∧
    (∀ i (hi : i < chunks.length) (hi' : i < res.1.length),
      (res.1[i]'hi').1 = (chunks[i]'hi).toFinset ∧
      (res.1[i]'hi').2.Rep (chunks[i]'hi).toFinset) ∧
    res.2 ≤ 1 + ((chunks.map List.length).sum + chunks.length) * (4201 * L ^ 2) := by
  induction chunks with
  | nil =>
    refine ⟨rfl, fun i hi _ => by simp at hi, by simp [buildTwoPartsListWithCost]⟩
  | cons ch tl ih =>
    have hch_sub : ch.toFinset ⊆ S := hsub ch (List.mem_cons_self ..)
    have hch_log : Nat.log 2 (2 * ch.toFinset.card + 4) + 5 ≤ L := hlog ch (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3⟩ := ih (fun c hc => hsub c (List.mem_cons_of_mem ch hc))
      (fun c hc => hlog c (List.mem_cons_of_mem ch hc))
    obtain ⟨hb_rep, hb_c⟩ := TwoMachinePart.buildWithCost_spec (hd.subset hch_sub)
    have hcard_le : ch.toFinset.card ≤ ch.length := List.toFinset_card_le ch
    have hsq : (Nat.log 2 (2 * ch.toFinset.card + 4) + 5) ^ 2 ≤ L ^ 2 :=
      Nat.pow_le_pow_left hch_log 2
    have hb_cL : (TwoMachinePart.buildWithCost ch.toFinset).2 ≤
        4200 * (ch.length + 1) * L ^ 2 := by
      calc (TwoMachinePart.buildWithCost ch.toFinset).2
          ≤ 4200 * (ch.toFinset.card + 1) * (Nat.log 2 (2 * ch.toFinset.card + 4) + 5) ^ 2 := hb_c
        _ ≤ 4200 * (ch.length + 1) * L ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4200 (by omega)) hsq
    have hLsq : 1 ≤ L ^ 2 := by nlinarith only [hL6]
    have hcons : buildTwoPartsListWithCost (ch :: tl) =
        ((ch.toFinset, (TwoMachinePart.buildWithCost ch.toFinset).1) ::
          (buildTwoPartsListWithCost tl).1,
          (TwoMachinePart.buildWithCost ch.toFinset).2 +
            (buildTwoPartsListWithCost tl).2 + 1) := rfl
    rw [hcons]
    dsimp only
    refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro i hi hi'
      cases i with
      | zero => exact ⟨rfl, hb_rep⟩
      | succ i' => exact h2 i' (by simpa using hi) (by simpa using hi')
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hexp : ((ch.length + (tl.map List.length).sum) + (tl.length + 1)) * (4201 * L ^ 2) =
          (ch.length + 1) * (4201 * L ^ 2) +
            ((tl.map List.length).sum + tl.length) * (4201 * L ^ 2) := by ring
      rw [hexp]
      have hch_tot : 4200 * (ch.length + 1) * L ^ 2 + 1 ≤ (ch.length + 1) * (4201 * L ^ 2) := by
        nlinarith only [hLsq]
      omega

/-- Full epoch rebuild of `TwoMachineDisState` from `S` in `O(|S| log² |S|)` visits. -/
@[expose] noncomputable def rebuildTwoEpochWithCost (S : Finset (Interval α)) :
    TwoMachineDisState α × ℕ :=
  let E' := max 1 S.card
  let B' := twoB E'
  let xs := S.sort (· ≤ ·)
  let sortCost := S.card * (Nat.log 2 (S.card + 2) + 1) + 1
  let chRes := chunkSortedWithCost B' xs
  let chunks := chRes.1.1
  let seps := chRes.1.2
  let smRes := buildFinSepMapWithCost seps
  let bpRes := buildTwoPartsListWithCost chunks
  (⟨E', 0, S, seps, smRes.1, bpRes.1.toArray⟩, sortCost + chRes.2 + smRes.2 + bpRes.2)

/-- Exact specification and `O(E' log² E')` visit bound for `rebuildTwoEpochWithCost`. -/
theorem rebuildTwoEpochWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S) :
    let res := rebuildTwoEpochWithCost S
    res.1.Rep S ∧
    res.1.opsInEpoch = 0 ∧
    res.2 ≤ 13000 * max 1 S.card * (twoLog (max 1 S.card)) ^ 2 := by
  set E' := max 1 S.card
  set B' := twoB E'
  set L' := twoLog E'
  have hE'1 : 1 ≤ E' := le_max_left 1 S.card
  have hB'1 : 1 ≤ B' := one_le_twoB E'
  have hB'_le : B' ≤ E' + 1 := by
    unfold B' twoB
    have : Nat.sqrt E' ≤ E' := Nat.sqrt_le_self E'
    omega
  have hL'6 : 6 ≤ L' := by unfold L' twoLog; omega
  have hL'sq : L' ≤ L' ^ 2 := by nlinarith only [hL'6]
  have hSE' : S.card ≤ E' := le_max_right 1 S.card
  obtain ⟨hch_len, hch_flat, hseps_pw, hseps_mul, hch_spec, hch_c⟩ :=
    chunkSortedWithCost_spec S hB'1
  obtain ⟨hsm_v, hsm_c⟩ := buildFinSepMapWithCost_spec hseps_pw
  set chunks := (chunkSortedWithCost B' (S.sort (· ≤ ·))).1.1
  set seps := (chunkSortedWithCost B' (S.sort (· ≤ ·))).1.2
  have hseps_lt : seps.length < B' := by
    have hsq := lt_twoB_sq E'
    nlinarith only [hseps_mul, hSE', hsq]
  have hch_sub : ∀ ch ∈ chunks, ch.toFinset ⊆ S := by
    intro ch hch
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch
    have hi_s : i < seps.length + 1 := by omega
    rw [(hch_spec ⟨i, hi_s⟩ hi).2]
    exact Finset.filter_subset _ _
  have hch_log : ∀ ch ∈ chunks, Nat.log 2 (2 * ch.toFinset.card + 4) + 5 ≤ L' := by
    intro ch hch
    have hc : ch.toFinset.card ≤ S.card := Finset.card_le_card (hch_sub ch hch)
    have hlm := Nat.log_mono_right (b := 2) (show 2 * ch.toFinset.card + 4 ≤ 4 * E' + 8 by omega)
    unfold L' twoLog; omega
  obtain ⟨hbp_len, hbp_spec, hbp_c⟩ := buildTwoPartsListWithCost_spec hd hL'6 chunks hch_sub hch_log
  have hsum_ch : (chunks.map List.length).sum = S.card := by
    rw [← List.length_flatten, hch_flat, Finset.length_sort]
  unfold rebuildTwoEpochWithCost
  dsimp only
  refine ⟨⟨one_le_twoLim E', hE'1, Nat.zero_le _, by omega,
    fun h2 => by dsimp only [E'] at h2 ⊢; omega, rfl,
    hseps_pw, hsm_v, by rw [List.size_toArray]; exact hbp_len.trans hch_len,
    by rw [List.size_toArray, hbp_len, hch_len]; exact hseps_lt,
    fun j hj => ?_⟩, rfl, ?_⟩
  · have hj_bp : j.1 < (buildTwoPartsListWithCost chunks).1.length := by
      simpa only [List.size_toArray] using hj
    have hj_ch : j.1 < chunks.length := by omega
    have hget : ((buildTwoPartsListWithCost chunks).1.toArray[j.1]'hj) =
        (buildTwoPartsListWithCost chunks).1[j.1]'hj_bp := rfl
    rw [hget]
    obtain ⟨h1, h2⟩ := hbp_spec j.1 hj_ch hj_bp
    obtain ⟨hc_le, hc_eq⟩ := hch_spec j hj_ch
    have hcard_le : (chunks[j.1]'hj_ch).toFinset.card ≤ B' :=
      (List.toFinset_card_le _).trans hc_le
    refine ⟨h1.trans hc_eq, by rw [h1]; omega, h1.symm ▸ h2⟩
  · have hlogS : Nat.log 2 (S.card + 2) + 1 ≤ L' := by
      have hlm := Nat.log_mono_right (b := 2) (show S.card + 2 ≤ 4 * E' + 8 by omega)
      unfold L' twoLog; omega
    have hsort_c : S.card * (Nat.log 2 (S.card + 2) + 1) + 1 ≤ E' * L' + 1 := by
      have := Nat.mul_le_mul hSE' hlogS
      omega
    have hch_tot : (chunks.map List.length).sum + chunks.length ≤ 3 * E' := by omega
    have hbp_c' : (buildTwoPartsListWithCost chunks).2 ≤ 1 + 3 * E' * (4201 * L' ^ 2) :=
      hbp_c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hch_tot) 1)
    have h1L : 1 ≤ E' * L' ^ 2 := by nlinarith only [hE'1, hL'6, hL'sq]
    have hEL : E' * L' ≤ E' * L' ^ 2 := Nat.mul_le_mul_left E' hL'sq
    have hE_le : E' ≤ E' * L' ^ 2 := by nlinarith only [hE'1, hL'6, hL'sq]
    nlinarith only [hsort_c, hch_c, hsm_c, hbp_c', hseps_lt, hB'_le, hSE', h1L, hEL, hE_le]

/-- Potential function for the 2-machine DIS structure:
`420000 * twoB c.epochN * (twoLog c.epochN)² * c.opsInEpoch`. -/
@[expose] def twoDisPotential (_ : Finset (Interval α)) (c : TwoMachineDisState α) : ℕ :=
  420000 * twoB c.epochN * (twoLog c.epochN) ^ 2 * c.opsInEpoch

/-- Initial potential of `TwoMachineDisState.empty` on `∅` is `0`. -/
theorem twoDisPotential_empty :
    twoDisPotential (∅ : Finset (Interval α)) TwoMachineDisState.empty = 0 := by
  simp [twoDisPotential, TwoMachineDisState.empty]

/-- Trigger an epoch rebuild whenever `c.opsInEpoch ≥ twoLim c.epochN`. -/
@[expose] noncomputable def maybeRebuildTwoEpochWithCost (S : Finset (Interval α))
    (c : TwoMachineDisState α) : TwoMachineDisState α × ℕ :=
  if c.opsInEpoch < twoLim c.epochN then
    (c, 0)
  else
    rebuildTwoEpochWithCost S

theorem maybeRebuildTwoEpochWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {c : TwoMachineDisState α} (hc : c.CoreRep S) :
    let res := maybeRebuildTwoEpochWithCost S c
    res.1.Rep S ∧
    res.2 + twoDisPotential S res.1 ≤ twoDisPotential S c := by
  unfold maybeRebuildTwoEpochWithCost
  by_cases hlt : c.opsInEpoch < twoLim c.epochN
  · simp only [hlt, ↓reduceIte, zero_add]
    exact ⟨⟨hlt, hc⟩, le_rfl⟩
  · simp only [hlt, ↓reduceIte]
    obtain ⟨hE1, hops_le, hS_hi, _⟩ := hc
    have hops_eq : c.opsInEpoch = twoLim c.epochN := by omega
    obtain ⟨hrep, hops0, hcost⟩ := rebuildTwoEpochWithCost_spec hd
    refine ⟨hrep, ?_⟩
    have hpot0 : twoDisPotential S (rebuildTwoEpochWithCost S).1 = 0 := by
      unfold twoDisPotential; rw [hops0, Nat.mul_zero]
    rw [hpot0, Nat.add_zero]
    set E := c.epochN
    set E' := max 1 S.card
    have hE'le : E' ≤ 2 * E := by
      have hlim_le : twoLim E ≤ E := twoLim_le_self hE1
      unfold E'; omega
    have hL'le : twoLog E' ≤ 2 * twoLog E := by
      have h1 := twoLog_le_two_mul_of_le_two_mul hE'le
      have h6 : 6 ≤ twoLog E := by unfold twoLog; omega
      omega
    have hL'sq : (twoLog E') ^ 2 ≤ 4 * (twoLog E) ^ 2 := by
      have h1 := Nat.pow_le_pow_left hL'le 2
      have h2 : (2 * twoLog E) ^ 2 = 4 * (twoLog E) ^ 2 := by ring
      omega
    have hcost_E : (rebuildTwoEpochWithCost S).2 ≤ 104000 * E * (twoLog E) ^ 2 := by
      calc (rebuildTwoEpochWithCost S).2
          ≤ 13000 * E' * (twoLog E') ^ 2 := hcost
        _ ≤ 13000 * (2 * E) * (4 * (twoLog E) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 13000 hE'le) hL'sq
        _ = 104000 * E * (twoLog E) ^ 2 := by ring
    have hE_prod := epoch_le_four_mul_twoB_mul_twoLim hE1
    unfold twoDisPotential
    rw [hops_eq]
    have hpot_ge : 104000 * E * (twoLog E) ^ 2 ≤
        420000 * twoB E * (twoLog E) ^ 2 * twoLim E := by
      calc 104000 * E * (twoLog E) ^ 2
          ≤ 104000 * (4 * twoB E * twoLim E) * (twoLog E) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 104000 hE_prod)
        _ = 416000 * twoB E * (twoLog E) ^ 2 * twoLim E := by ring
        _ ≤ 420000 * twoB E * (twoLog E) ^ 2 * twoLim E := by
            have h0 : 0 ≤ twoB E * (twoLog E) ^ 2 * twoLim E := Nat.zero_le _
            nlinarith only [h0]
    exact hcost_E.trans hpot_ge

/-- Local insertion into `TwoMachineDisState`: find the target finish-time part in `O(log E)`,
rebuild that single `TwoMachinePart` in `O(√E log² E)` visits, and increment `opsInEpoch`. -/
@[expose] noncomputable def twoMachineDisInsertLocalWithCost (c : TwoMachineDisState α)
    (I : Interval α) : TwoMachineDisState α × ℕ :=
  let rk := StaticMap.rankWithCost I c.sepMap
  let jIdx := rk.1
  let S' := insert I c.allItems
  if hj : jIdx < c.parts.size then
    let P' := insert I (c.parts[jIdx]'hj).1
    let bp := TwoMachinePart.buildWithCost P'
    let parts' := c.parts.set jIdx (P', bp.1) hj
    (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, parts'⟩, rk.2 + bp.2 + 1)
  else
    (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, c.parts⟩, rk.2 + 1)

theorem twoMachineDisInsertLocalWithCost_spec {S : Finset (Interval α)}
    {c : TwoMachineDisState α} (hr : c.Rep S) (I : Interval α)
    (hd' : DistinctEndpoints (insert I S)) :
    let res := twoMachineDisInsertLocalWithCost c I
    res.1.CoreRep (insert I S) ∧
    res.2 + twoDisPotential (insert I S) res.1 ≤
      twoDisPotential S c + 440000 * twoB c.epochN * (twoLog c.epochN) ^ 2 := by
  obtain ⟨hops_lt, hE1, hops_le, hS_hi, hS_lo, hall, hsort, hsepm, hsz, hpsz, hparts⟩ := hr
  set E := c.epochN
  set L := twoLog E
  have hB1 : 1 ≤ twoB E := one_le_twoB E
  have hLimB : twoLim E ≤ twoB E := twoLim_le_twoB E
  have hL6 : 6 ≤ L := by unfold L twoLog; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL6]
  obtain ⟨hrk_eq, hrk_c⟩ := hsepm.rankWithCost_spec hsort I
  set jIdx := (StaticMap.rankWithCost I c.sepMap).1
  have hj_eq : jIdx = (finPartIndex c.seps I).1 := hrk_eq
  have hj_lt : jIdx < c.parts.size := by
    have := (finPartIndex c.seps I).2; omega
  set jFin : Fin (c.seps.length + 1) := finPartIndex c.seps I
  have hP_old := hparts jFin (by rw [← hj_eq]; exact hj_lt)
  have hP_old_j : (c.parts[jIdx]'hj_lt).1 = S.filter (fun K => finPartIndex c.seps K = jFin) := by
    simpa [hj_eq] using hP_old.1
  set P' := insert I (c.parts[jIdx]'hj_lt).1
  have hP'_eq : P' = (insert I S).filter (fun K => finPartIndex c.seps K = jFin) := by
    ext K
    simp only [P', hP_old_j, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hKS, hKidx⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr hKS, hKidx⟩
    · rintro ⟨rfl | hKS, hKidx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hKS, hKidx⟩
  have hP'_sub : P' ⊆ insert I S := by rw [hP'_eq]; exact Finset.filter_subset _ _
  obtain ⟨hbp_rep, hbp_c⟩ := TwoMachinePart.buildWithCost_spec (hd'.subset hP'_sub)
  have hP'_card : P'.card ≤ twoB E + (c.opsInEpoch + 1) := by
    have h1 : P'.card ≤ (c.parts[jIdx]'hj_lt).1.card + 1 := Finset.card_insert_le _ _
    have h2 : (c.parts[jIdx]'hj_lt).1.card ≤ twoB E + c.opsInEpoch := by
      simpa [hj_eq] using hP_old.2.1
    omega
  have hS'_card : (insert I S).card ≤ S.card + 1 := Finset.card_insert_le _ _
  have hS_le_S' : S.card ≤ (insert I S).card := Finset.card_le_card (Finset.subset_insert _ _)
  unfold twoMachineDisInsertLocalWithCost
  dsimp only
  simp only [show (StaticMap.rankWithCost I c.sepMap).1 < c.parts.size from hj_lt, ↓reduceDIte]
  unfold TwoMachineDisState.CoreRep; dsimp only
  refine ⟨⟨hE1, by dsimp only [E] at *; omega, by have := hS_hi; dsimp only [E] at this; omega,
    fun h2 => by have := hS_lo h2; omega, by rw [hall],
    hsort, hsepm, by rw [Array.size_set]; exact hsz, by rw [Array.size_set]; exact hpsz,
    fun k hk => ?_⟩, ?_⟩
  · by_cases hkj : k = jFin
    · subst hkj
      have hk_eq : (StaticMap.rankWithCost I c.sepMap).1 = jFin.1 := hj_eq
      rw [Array.getElem_set]
      split_ifs
      exact ⟨hP'_eq, hP'_card, hbp_rep⟩
    · have hk_ne : (StaticMap.rankWithCost I c.sepMap).1 ≠ k.1 :=
        fun h => hkj (Fin.ext (h.symm.trans hj_eq))
      have hk_orig : k.1 < c.parts.size := by simpa using hk
      have hpk := hparts k hk_orig
      have hfilt_ne : (insert I S).filter (fun K => finPartIndex c.seps K = k) =
          S.filter (fun K => finPartIndex c.seps K = k) := by
        ext K; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hKS, hKk⟩
          · exact absurd hKk.symm hkj
          · exact ⟨hKS, hKk⟩
        · rintro ⟨hKS, hKk⟩; exact ⟨Or.inr hKS, hKk⟩
      rw [Array.getElem_set]
      simp only [hk_ne, ↓reduceIte, hfilt_ne]
      exact ⟨hpk.1, by dsimp only [E] at *; omega, hpk.2.2⟩
  · have hP'_le2B : P'.card ≤ 2 * twoB E := by omega
    have hlogP' : Nat.log 2 (2 * P'.card + 4) + 5 ≤ L := by
      have hP'S : P'.card ≤ (insert I S).card := Finset.card_le_card hP'_sub
      have hlim_le : twoLim E ≤ E := twoLim_le_self hE1
      have hP'E : 2 * P'.card + 4 ≤ 4 * E + 8 := by omega
      have hlm := Nat.log_mono_right (b := 2) hP'E
      unfold L twoLog; omega
    have hbp_cL : (TwoMachinePart.buildWithCost P').2 ≤ 12600 * twoB E * L ^ 2 := by
      calc (TwoMachinePart.buildWithCost P').2
          ≤ 4200 * (P'.card + 1) * (Nat.log 2 (2 * P'.card + 4) + 5) ^ 2 := hbp_c
        _ ≤ 4200 * (3 * twoB E) * L ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4200 (by omega)) (Nat.pow_le_pow_left hlogP' 2)
        _ = 12600 * twoB E * L ^ 2 := by ring
    have hrk_L : (StaticMap.rankWithCost I c.sepMap).2 ≤ L := by
      have hseps_le : c.seps.length ≤ 4 * E + 8 := by
        have hB_le : twoB E ≤ E + 1 := by
          unfold twoB; have := Nat.sqrt_le_self E; omega
        omega
      have hlm := Nat.log_mono_right (b := 2) hseps_le
      unfold L twoLog; omega
    have hpot_step : 420000 * twoB E * L ^ 2 * (c.opsInEpoch + 1) =
        420000 * twoB E * L ^ 2 * c.opsInEpoch + 420000 * twoB E * L ^ 2 := by ring
    have hL_le : L ≤ twoB E * L ^ 2 := by nlinarith only [hB1, hL6, hLsq]
    have h1_le : 1 ≤ twoB E * L ^ 2 := by nlinarith only [hB1, hL6, hLsq]
    unfold twoDisPotential
    dsimp only [E, L] at hbp_cL hrk_L hpot_step hL_le h1_le ⊢
    nlinarith only [hbp_cL, hrk_L, hpot_step, hL_le, h1_le]

/-- Local deletion from `TwoMachineDisState`: find the target finish-time part in `O(log E)`,
rebuild that single `TwoMachinePart` in `O(√E log² E)` visits, and increment `opsInEpoch`. -/
@[expose] noncomputable def twoMachineDisDeleteLocalWithCost (c : TwoMachineDisState α)
    (I : Interval α) : TwoMachineDisState α × ℕ :=
  let rk := StaticMap.rankWithCost I c.sepMap
  let jIdx := rk.1
  let S' := c.allItems.erase I
  if hj : jIdx < c.parts.size then
    let P' := (c.parts[jIdx]'hj).1.erase I
    let bp := TwoMachinePart.buildWithCost P'
    let parts' := c.parts.set jIdx (P', bp.1) hj
    (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, parts'⟩, rk.2 + bp.2 + 1)
  else
    (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, c.parts⟩, rk.2 + 1)

theorem twoMachineDisDeleteLocalWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {c : TwoMachineDisState α} (hr : c.Rep S) (I : Interval α) :
    let res := twoMachineDisDeleteLocalWithCost c I
    res.1.CoreRep (S.erase I) ∧
    res.2 + twoDisPotential (S.erase I) res.1 ≤
      twoDisPotential S c + 440000 * twoB c.epochN * (twoLog c.epochN) ^ 2 := by
  obtain ⟨hops_lt, hE1, hops_le, hS_hi, hS_lo, hall, hsort, hsepm, hsz, hpsz, hparts⟩ := hr
  set E := c.epochN
  set L := twoLog E
  have hB1 : 1 ≤ twoB E := one_le_twoB E
  have hLimB : twoLim E ≤ twoB E := twoLim_le_twoB E
  have hL6 : 6 ≤ L := by unfold L twoLog; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL6]
  obtain ⟨hrk_eq, hrk_c⟩ := hsepm.rankWithCost_spec hsort I
  set jIdx := (StaticMap.rankWithCost I c.sepMap).1
  have hj_eq : jIdx = (finPartIndex c.seps I).1 := hrk_eq
  have hj_lt : jIdx < c.parts.size := by
    have := (finPartIndex c.seps I).2; omega
  set jFin : Fin (c.seps.length + 1) := finPartIndex c.seps I
  have hP_old := hparts jFin (by rw [← hj_eq]; exact hj_lt)
  have hP_old_j : (c.parts[jIdx]'hj_lt).1 = S.filter (fun K => finPartIndex c.seps K = jFin) := by
    simpa [hj_eq] using hP_old.1
  set P' := (c.parts[jIdx]'hj_lt).1.erase I
  have hP'_eq : P' = (S.erase I).filter (fun K => finPartIndex c.seps K = jFin) := by
    ext K
    simp only [P', hP_old_j, Finset.mem_erase, Finset.mem_filter]
    tauto
  have hP'_sub : P' ⊆ S := by
    rw [hP'_eq]; exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  obtain ⟨hbp_rep, hbp_c⟩ := TwoMachinePart.buildWithCost_spec (hd.subset hP'_sub)
  have hP'_card : P'.card ≤ twoB E + (c.opsInEpoch + 1) := by
    have h1 : P'.card ≤ (c.parts[jIdx]'hj_lt).1.card := Finset.card_erase_le
    have h2 : (c.parts[jIdx]'hj_lt).1.card ≤ twoB E + c.opsInEpoch := by
      simpa [hj_eq] using hP_old.2.1
    omega
  have hS'_le : (S.erase I).card ≤ S.card := Finset.card_erase_le
  have hS_le_S' : S.card ≤ (S.erase I).card + 1 := by
    by_cases hIS : I ∈ S
    · have := Finset.card_erase_add_one hIS; omega
    · rw [Finset.erase_eq_of_notMem hIS]; omega
  unfold twoMachineDisDeleteLocalWithCost
  dsimp only
  simp only [show (StaticMap.rankWithCost I c.sepMap).1 < c.parts.size from hj_lt, ↓reduceDIte]
  unfold TwoMachineDisState.CoreRep; dsimp only
  refine ⟨⟨hE1, by dsimp only [E] at *; omega, by have := hS_hi; dsimp only [E] at this; omega,
    fun h2 => by have := hS_lo h2; omega, by rw [hall],
    hsort, hsepm, by rw [Array.size_set]; exact hsz, by rw [Array.size_set]; exact hpsz,
    fun k hk => ?_⟩, ?_⟩
  · by_cases hkj : k = jFin
    · subst hkj
      have hk_eq : (StaticMap.rankWithCost I c.sepMap).1 = jFin.1 := hj_eq
      rw [Array.getElem_set]
      split_ifs
      exact ⟨hP'_eq, hP'_card, hbp_rep⟩
    · have hk_ne : (StaticMap.rankWithCost I c.sepMap).1 ≠ k.1 :=
        fun h => hkj (Fin.ext (h.symm.trans hj_eq))
      have hk_orig : k.1 < c.parts.size := by simpa using hk
      have hpk := hparts k hk_orig
      have hfilt_ne : (S.erase I).filter (fun K => finPartIndex c.seps K = k) =
          S.filter (fun K => finPartIndex c.seps K = k) := by
        ext K; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hKS⟩, hKk⟩; exact ⟨hKS, hKk⟩
        · rintro ⟨hKS, hKk⟩
          exact ⟨⟨fun heq => hkj (heq ▸ hKk).symm, hKS⟩, hKk⟩
      rw [Array.getElem_set]
      simp only [hk_ne, ↓reduceIte, hfilt_ne]
      exact ⟨hpk.1, by dsimp only [E] at *; omega, hpk.2.2⟩
  · have hP'_le2B : P'.card ≤ 2 * twoB E := by omega
    have hlogP' : Nat.log 2 (2 * P'.card + 4) + 5 ≤ L := by
      have hP'S : P'.card ≤ S.card := Finset.card_le_card hP'_sub
      have hlim_le : twoLim E ≤ E := twoLim_le_self hE1
      have hP'E : 2 * P'.card + 4 ≤ 4 * E + 8 := by omega
      have hlm := Nat.log_mono_right (b := 2) hP'E
      unfold L twoLog; omega
    have hbp_cL : (TwoMachinePart.buildWithCost P').2 ≤ 12600 * twoB E * L ^ 2 := by
      calc (TwoMachinePart.buildWithCost P').2
          ≤ 4200 * (P'.card + 1) * (Nat.log 2 (2 * P'.card + 4) + 5) ^ 2 := hbp_c
        _ ≤ 4200 * (3 * twoB E) * L ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4200 (by omega)) (Nat.pow_le_pow_left hlogP' 2)
        _ = 12600 * twoB E * L ^ 2 := by ring
    have hrk_L : (StaticMap.rankWithCost I c.sepMap).2 ≤ L := by
      have hseps_le : c.seps.length ≤ 4 * E + 8 := by
        have hB_le : twoB E ≤ E + 1 := by
          unfold twoB; have := Nat.sqrt_le_self E; omega
        omega
      have hlm := Nat.log_mono_right (b := 2) hseps_le
      unfold L twoLog; omega
    have hpot_step : 420000 * twoB E * L ^ 2 * (c.opsInEpoch + 1) =
        420000 * twoB E * L ^ 2 * c.opsInEpoch + 420000 * twoB E * L ^ 2 := by ring
    have hL_le : L ≤ twoB E * L ^ 2 := by nlinarith only [hB1, hL6, hLsq]
    have h1_le : 1 ≤ twoB E * L ^ 2 := by nlinarith only [hB1, hL6, hLsq]
    unfold twoDisPotential
    dsimp only [E, L] at hbp_cL hrk_L hpot_step hL_le h1_le ⊢
    nlinarith only [hbp_cL, hrk_L, hpot_step, hL_le, h1_le]

/-! ### Executable `StateTransitionImpl` & `theorem_n12_two` -/

/-- Full executable step function for the `O(√n log² n)` 2-machine DIS structure (§3.1). -/
@[expose] noncomputable def twoMachineDisStep (c : TwoMachineDisState α) :
    (o : DisOp α) → StepResult (TwoMachineDisState α) ℕ o.Result
  | .insert I =>
    let loc := twoMachineDisInsertLocalWithCost c I
    let reb := maybeRebuildTwoEpochWithCost loc.1.allItems loc.1
    ⟨reb.1, (), loc.2 + reb.2⟩
  | .delete I =>
    let loc := twoMachineDisDeleteLocalWithCost c I
    let reb := maybeRebuildTwoEpochWithCost loc.1.allItems loc.1
    ⟨reb.1, (), loc.2 + reb.2⟩
  | .query =>
    let q := twoMachineDisQueryWithCost c
    ⟨c, q.1, q.2⟩

/-- Amortized per-operation charge: `O((√|S| + 1) * (log₂(|S| + 2) + 1)²)`. -/
@[expose] def twoDisCharge (S : Finset (Interval α)) (_ : DisOp α) : ℕ :=
  35000000 * (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 2

/-- Closed-form formula for `twoDisCharge`. -/
theorem twoDisCharge_eq (S : Finset (Interval α)) (o : DisOp α) :
    twoDisCharge S o = 35000000 * (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 2 := rfl

private theorem epoch_charge_le_twoDisCharge {S : Finset (Interval α)} {c : TwoMachineDisState α}
    (hr : c.Rep S) (o : DisOp α) :
    440000 * twoB c.epochN * (twoLog c.epochN) ^ 2 ≤ twoDisCharge S o := by
  have hE := hr.epochN_le
  have hB := twoB_le_two_mul hE
  have hL := twoLog_le_six_mul hE
  have hLsq : (twoLog c.epochN) ^ 2 ≤ 36 * (Nat.log 2 (S.card + 2) + 1) ^ 2 := by
    have h1 := Nat.pow_le_pow_left hL 2
    have h2 : (6 * (Nat.log 2 (S.card + 2) + 1)) ^ 2 =
        36 * (Nat.log 2 (S.card + 2) + 1) ^ 2 := by ring
    omega
  have hm := Nat.mul_le_mul hB hLsq
  unfold twoDisCharge
  calc 440000 * twoB c.epochN * (twoLog c.epochN) ^ 2
      = 440000 * (twoB c.epochN * (twoLog c.epochN) ^ 2) := by ring
    _ ≤ 440000 * (2 * (Nat.sqrt S.card + 1) * (36 * (Nat.log 2 (S.card + 2) + 1) ^ 2)) :=
        Nat.mul_le_mul_left 440000 hm
    _ = 31680000 * (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 2 := by ring
    _ ≤ 35000000 * (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 2 := by
        have hpos : 0 ≤ (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 2 := Nat.zero_le _
        nlinarith only [hpos]

/-- Executable `Cslib.DataStructure.StateTransitionImpl` of `disSpec α 2` for §3.1. -/
@[expose] noncomputable def twoMachineDisImpl :
    StateTransitionImpl (disSpec α 2) (Execution.ofStep (twoMachineDisStep (α := α))) :=
  StateTransitionImpl.ofStep (D := disSpec α 2) TwoMachineDisState.Rep twoMachineDisStep
    fun {S c} o hr hv => by
      cases o with
      | insert I =>
        have hd' : DistinctEndpoints (insert I S) := hv
        have hloc := (twoMachineDisInsertLocalWithCost_spec hr I hd').1
        have hall_eq : (twoMachineDisInsertLocalWithCost c I).1.allItems = insert I S :=
          hloc.2.2.2.2.1
        have hreb := (maybeRebuildTwoEpochWithCost_spec hd' hloc).1
        refine ⟨rfl, ?_⟩
        change TwoMachineDisState.Rep (insert I S)
          (maybeRebuildTwoEpochWithCost
            (twoMachineDisInsertLocalWithCost c I).1.allItems
            (twoMachineDisInsertLocalWithCost c I).1).1
        rw [hall_eq]
        exact hreb
      | delete I =>
        have hd : DistinctEndpoints S := hv
        have hloc := (twoMachineDisDeleteLocalWithCost_spec hd hr I).1
        have hall_eq : (twoMachineDisDeleteLocalWithCost c I).1.allItems = S.erase I :=
          hloc.2.2.2.2.1
        have hreb :=
          (maybeRebuildTwoEpochWithCost_spec (hd.subset (Finset.erase_subset _ _)) hloc).1
        refine ⟨rfl, ?_⟩
        change TwoMachineDisState.Rep (S.erase I)
          (maybeRebuildTwoEpochWithCost
            (twoMachineDisDeleteLocalWithCost c I).1.allItems
            (twoMachineDisDeleteLocalWithCost c I).1).1
        rw [hall_eq]
        exact hreb
      | query =>
        have hd : DistinctEndpoints S := hv
        obtain ⟨hq, _⟩ := twoMachineDisQueryWithCost_spec hd hr
        exact ⟨by simpa [twoMachineDisStep, disSpec_stepFn_query] using hq,
          hr⟩

/-- **Two-Machine Theorem (`main.tex:227-231, 899-1084`)**: The concrete structure
`twoMachineDisImpl` implements 2-machine Dynamic Interval Scheduling (`disSpec α 2`) with an
`Amortized` certificate whose per-operation charge is
`O((√|S| + 1) * (log₂(|S| + 2) + 1)²)` (covering `insert`, `delete`, and `query`). -/
theorem theorem_n12_two :
    Amortized (twoMachineDisImpl (α := α)) id twoDisPotential twoDisCharge := by
  refine Amortized.ofFn fun {S c o a c' trace} hr hv he => ?_
  have hr' : TwoMachineDisState.Rep S c := hr
  have he' : twoMachineDisStep c o = ⟨c', a, trace⟩ := he
  cases o with
  | insert I =>
    have hd' : DistinctEndpoints (insert I S) := hv
    obtain ⟨hloc, hloc_cost⟩ := twoMachineDisInsertLocalWithCost_spec hr' I hd'
    have hall_eq : (twoMachineDisInsertLocalWithCost c I).1.allItems = insert I S :=
      hloc.2.2.2.2.1
    have hreb := (maybeRebuildTwoEpochWithCost_spec hd' hloc).2
    simp only [twoMachineDisStep, hall_eq, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 2).stepFn S (.insert I)).1 = insert I S := rfl
    rw [hstep]
    have hch := epoch_charge_le_twoDisCharge hr' (.insert I)
    dsimp only [id]
    omega
  | delete I =>
    have hd : DistinctEndpoints S := hv
    obtain ⟨hloc, hloc_cost⟩ := twoMachineDisDeleteLocalWithCost_spec hd hr' I
    have hall_eq : (twoMachineDisDeleteLocalWithCost c I).1.allItems = S.erase I :=
      hloc.2.2.2.2.1
    have hreb := (maybeRebuildTwoEpochWithCost_spec (hd.subset (Finset.erase_subset _ _)) hloc).2
    simp only [twoMachineDisStep, hall_eq, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 2).stepFn S (.delete I)).1 = S.erase I := rfl
    rw [hstep]
    have hch := epoch_charge_le_twoDisCharge hr' (.delete I)
    dsimp only [id]
    omega
  | query =>
    have hd : DistinctEndpoints S := hv
    obtain ⟨_, hq_cost⟩ := twoMachineDisQueryWithCost_spec hd hr'
    simp only [twoMachineDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 2).stepFn S .query).1 = S := rfl
    rw [hstep]
    have hch := epoch_charge_le_twoDisCharge hr' .query
    have h700 : 700 * twoB c.epochN * (twoLog c.epochN) ^ 2 ≤
        440000 * twoB c.epochN * (twoLog c.epochN) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    dsimp only [id]
    omega

/-- Adaptive-client corollary of `theorem_n12_two`: starting from `∅`, any valid adaptive client
`p` executes with exact `optISPlus 2` answers and zero initial potential. -/
theorem theorem_n12_two_client {β : Type} (p : (disSpec α 2).Client β)
    (hv : (disSpec α 2).ValidHistory ∅ ((disSpec α 2).clientHistory ∅ p)) :
    ∃ c' traces,
      Executes (Execution.ofStep (twoMachineDisStep (α := α))) p TwoMachineDisState.empty
        ((disSpec α 2).clientResult ∅ p) c' traces ∧
      TwoMachineDisState.Rep ((disSpec α 2).clientState ∅ p) c' ∧
      total id traces ≤
        (disSpec α 2).totalCost twoDisCharge ∅ ((disSpec α 2).clientHistory ∅ p) := by
  obtain ⟨c', traces, hexec, hrep, hbound⟩ :=
    (theorem_n12_two (α := α)).exists_executes p TwoMachineDisState.rep_empty hv
  have hpot0 : twoDisPotential (∅ : Finset (Interval α)) TwoMachineDisState.empty = 0 := by
    unfold twoDisPotential TwoMachineDisState.empty; simp
  rw [hpot0, Nat.add_zero] at hbound
  exact ⟨c', traces, hexec, hrep, le_trans (Nat.le_add_right _ _) hbound⟩

end TwoMachineDynamic

end Papers.arxiv_2203_14310
