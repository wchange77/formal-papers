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

public import Papers.arxiv_2203_14310.MultiMachineGeneralEntry
public import Papers.arxiv_2203_14310.MultiMachinePartition
public import Papers.arxiv_2203_14310.MultiMachineTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `m`-Machine Epoch State, Query & Rebuild (§3.2)

This module defines the computable integer `m`-th root `natNthRoot`, epoch parameters (`genB`,
`genLim`, `genLog`, `genPartC`, `genPotUnit`), the excess-size invariant (`excessSum`,
`replaceWithTwo`), the global state `GeneralDisState`, the worst-case `O_m(n^{1-1/m} log³ n)`
query (`generalDisQueryWithCost`), the epoch rebuilder (`rebuildGeneralEpochWithCost`), and the
potential function (`genDisPotential`, `maybeRebuildGeneralEpochWithCost`).

## Main definitions

- `natNthRoot`, `genB`, `genLim`, `genLog`, `genPartC`, `genPotUnit`.
- `excessSum`, `replaceWithTwo`, `GeneralDisState`, `GeneralDisState.CoreRep`,
  `GeneralDisState.Rep`, `GeneralDisState.empty`.
- `genPartQueryStep`, `generalDisQueryWithCost`, `buildGenPartsListWithCost`,
  `rebuildGeneralEpochWithCost`, `genDisPotential`, `maybeRebuildGeneralEpochWithCost`.

## Main results

- `natNthRoot_pow_le`, `lt_succ_natNthRoot_pow`, `generalDisQueryWithCost_spec`.
- `rebuildGeneralEpochWithCost_spec`, `maybeRebuildGeneralEpochWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section GeneralMultiMachineDynamic

variable {α : Type} [LinearOrder α]

/-! ### Computable Integer `m`-th Root & Epoch Parameters -/

/-- Fuel-based binary search helper for `⌊n^{1/m}⌋`. -/
@[expose] def natNthRootAux (m n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if mid ^ m ≤ n then natNthRootAux m n fuel mid hi
      else natNthRootAux m n fuel lo (mid - 1)

/-- Computable integer `m`-th root `⌊n^{1/m}⌋` (returns `0` if `m = 0`). -/
@[expose] def natNthRoot (m n : ℕ) : ℕ :=
  if m = 0 then 0 else natNthRootAux m n (Nat.log 2 n + 2) 0 n

private theorem natNthRootAux_spec {m : ℕ} (n : ℕ) :
    ∀ fuel lo hi, lo ≤ hi → hi - lo < 2 ^ fuel → lo ^ m ≤ n → n < (hi + 1) ^ m →
      (natNthRootAux m n fuel lo hi) ^ m ≤ n ∧ n < (natNthRootAux m n fuel lo hi + 1) ^ m := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hspan hlo hhi
    have heq : lo = hi := by simp at hspan; omega
    subst heq; exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hle hspan hlo hhi
    simp only [natNthRootAux]
    split_ifs with hge hmid
    · have heq : lo = hi := by omega
      subst heq; exact ⟨hlo, hhi⟩
    · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      exact ih ((lo + hi + 1) / 2) hi (by omega) (by omega) hmid hhi
    · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      have hlt : n < ((lo + hi + 1) / 2) ^ m := lt_of_not_ge hmid
      have hsucc : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
      exact ih lo ((lo + hi + 1) / 2 - 1) (by omega) (by omega) hlo (by rwa [hsucc])

theorem natNthRoot_pow_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : (natNthRoot m n) ^ m ≤ n := by
  have hm0 : m ≠ 0 := by omega
  unfold natNthRoot; simp only [hm0, ↓reduceIte]
  have hspan : n - 0 < 2 ^ (Nat.log 2 n + 2) := by
    have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 n + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlo : (0 : ℕ) ^ m ≤ n := by rw [zero_pow hm0]; exact Nat.zero_le n
  have hhi : n < (n + 1) ^ m := by
    have h1 : n + 1 = (n + 1) ^ 1 := (pow_one _).symm
    have h2 : (n + 1) ^ 1 ≤ (n + 1) ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  exact (natNthRootAux_spec n (Nat.log 2 n + 2) 0 n (Nat.zero_le n) hspan hlo hhi).1

theorem lt_succ_natNthRoot_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : n < (natNthRoot m n + 1) ^ m := by
  have hm0 : m ≠ 0 := by omega
  unfold natNthRoot; simp only [hm0, ↓reduceIte]
  have hspan : n - 0 < 2 ^ (Nat.log 2 n + 2) := by
    have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 n + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlo : (0 : ℕ) ^ m ≤ n := by rw [zero_pow hm0]; exact Nat.zero_le n
  have hhi : n < (n + 1) ^ m := by
    have h1 : n + 1 = (n + 1) ^ 1 := (pow_one _).symm
    have h2 : (n + 1) ^ 1 ≤ (n + 1) ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  exact (natNthRootAux_spec n (Nat.log 2 n + 2) 0 n (Nat.zero_le n) hspan hlo hhi).2

theorem natNthRoot_unique {m n r : ℕ} (hm : 1 ≤ m)
    (h1 : r ^ m ≤ n) (h2 : n < (r + 1) ^ m) : natNthRoot m n = r := by
  have ha := natNthRoot_pow_le hm n
  have hb := lt_succ_natNthRoot_pow hm n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : natNthRoot m n + 1 ≤ r := hlt
    have := Nat.pow_le_pow_left hle m; omega
  · have hle : r + 1 ≤ natNthRoot m n := hgt
    have := Nat.pow_le_pow_left hle m; omega

/-- Target finish-time part size `B = ⌊E^{1/m}⌋ + 1`. -/
@[expose] def genB (m E : ℕ) : ℕ := natNthRoot m E + 1

/-- Formula for `genB m E`. -/
theorem genB_eq (m E : ℕ) : genB m E = natNthRoot m E + 1 := rfl

/-- Epoch rebuild interval `max 1 (E / 2)` ensuring `|S| = Θ(E)`. -/
@[expose] def genLim (E : ℕ) : ℕ := max 1 (E / 2)

/-- Uniform logarithmic factor `Nat.log 2 (4 * E + 8) + 6`. -/
@[expose] def genLog (E : ℕ) : ℕ := Nat.log 2 (4 * E + 8) + 6

/-- Formula for `genLog E`. -/
theorem genLog_eq (E : ℕ) : genLog E = Nat.log 2 (4 * E + 8) + 6 := rfl

/-- Explicit `m`-only per-part constant covering `GeneralPart.buildWithCost` on size `≤ 2 * B`. -/
@[expose] def genPartC (m : ℕ) : ℕ := 5000 * (m + 2) * (m ^ 2 + m + 1) * 5 ^ (m - 1)

/-- Formula for `genPartC m`. -/
theorem genPartC_eq (m : ℕ) :
    genPartC m = 5000 * (m + 2) * (m ^ 2 + m + 1) * 5 ^ (m - 1) := rfl

/-- Explicit `m`-only potential unit paying for full epoch rebuilds every `genLim E` ops. -/
@[expose] def genPotUnit (m : ℕ) : ℕ := 128 * 2 ^ (m - 1) * genPartC m

/-- `3 * genPartC m ≤ genPotUnit m` for every `m`. -/
theorem three_mul_genPartC_le_genPotUnit (m : ℕ) : 3 * genPartC m ≤ genPotUnit m := by
  unfold genPotUnit
  have h2m : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hc : 1 ≤ genPartC m := by
    unfold genPartC
    have h5 : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have h1 : 1 ≤ 5000 * (m + 2) * (m ^ 2 + m + 1) := by nlinarith
    exact le_trans h1 (Nat.le_mul_of_pos_right _ h5)
  nlinarith only [h2m, hc]

theorem two_le_genB {m E : ℕ} (hm : 1 ≤ m) (hE : 1 ≤ E) : 2 ≤ genB m E := by
  unfold genB
  by_contra hlt
  have h0 : natNthRoot m E = 0 := by omega
  have h := lt_succ_natNthRoot_pow hm E
  rw [h0] at h; simp at h; omega

theorem one_le_genLim (E : ℕ) : 1 ≤ genLim E := le_max_left _ _

theorem genLim_le_self {E : ℕ} (hE : 1 ≤ E) : genLim E ≤ E := by
  unfold genLim; omega

theorem genB_le_two_mul {m E n : ℕ} (hm : 1 ≤ m) (hE : E ≤ 2 * n + 1) :
    genB m E ≤ 2 * genB m n := by
  unfold genB
  have hlt_n := lt_succ_natNthRoot_pow hm n
  have h2m : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa using this
  have hpow : (2 * (natNthRoot m n + 1)) ^ m = 2 ^ m * (natNthRoot m n + 1) ^ m := mul_pow _ _ _
  have hlt_E : E < (2 * (natNthRoot m n + 1)) ^ m := by
    rw [hpow]
    have hmul := Nat.mul_le_mul h2m (show n + 1 ≤ (natNthRoot m n + 1) ^ m by omega)
    omega
  have hr : natNthRoot m E < 2 * (natNthRoot m n + 1) := by
    by_contra hge
    have hle := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) m
    have := natNthRoot_pow_le hm E
    omega
  omega

theorem genLog_le_six_mul {E n : ℕ} (hE : E ≤ 2 * n + 1) :
    genLog E ≤ 6 * (Nat.log 2 (n + 2) + 1) :=
  twoLog_le_six_mul hE

theorem genLog_le_add_one {E E' : ℕ} (hE : E' ≤ 2 * E) : genLog E' ≤ genLog E + 1 :=
  twoLog_le_two_mul_of_le_two_mul hE

theorem genPartC_pos (m : ℕ) : 1 ≤ genPartC m := by
  unfold genPartC
  have h1 : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 5000 * (m + 2) * (m ^ 2 + m + 1) := by nlinarith
  exact Nat.mul_pos h2 h1

/-! ### Array Split Helpers & Excess-Size Invariant -/

/-- Sum of positive part excesses `(P.card - B)` across all parts in `parts`. -/
@[expose] def excessSum {m : ℕ} (B : ℕ)
    (parts : Array (Finset (Interval α) × GeneralPart α m)) : ℕ :=
  (parts.toList.map (fun p => p.1.card - B)).sum

/-- Replace entry `j` of array `a` with two adjacent entries `x, y`. -/
@[expose] def replaceWithTwo {β : Type*} (a : Array β) (j : ℕ) (x y : β) : Array β :=
  (a.toList.take j ++ x :: y :: a.toList.drop (j + 1)).toArray

private theorem list_split_at_idx {β : Type*} (l : List β) {j : ℕ} (hj : j < l.length) :
    l = l.take j ++ l[j]'hj :: l.drop (j + 1) := by
  have h1 := (List.take_append_drop j l).symm
  have h2 : l.drop j = l[j]'hj :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [h2] at h1
  exact h1

theorem replaceWithTwo_size {β : Type*} (a : Array β) {j : ℕ} (hj : j < a.size) (x y : β) :
    (replaceWithTwo a j x y).size = a.size + 1 := by
  simp only [replaceWithTwo, List.size_toArray, List.length_append, List.length_cons,
    List.length_take, List.length_drop, Array.length_toList]
  omega

theorem replaceWithTwo_getElem {β : Type*} (a : Array β) {j : ℕ} (hj : j < a.size)
    (x y : β) (k : ℕ) (hk : k < (replaceWithTwo a j x y).size) :
    (replaceWithTwo a j x y)[k]'hk =
      if h1 : k < j then a[k]'(by omega)
      else if k = j then x
      else if k = j + 1 then y
      else a[k - 1]'(by rw [replaceWithTwo_size a hj x y] at hk; omega) := by
  have htk : (a.toList.take j).length = j := by rw [List.length_take, Array.length_toList]; omega
  simp only [replaceWithTwo, List.getElem_toArray]
  split_ifs with h1 h2 h3
  · rw [List.getElem_append_left (by omega), List.getElem_take]; rfl
  · subst h2
    rw [List.getElem_append_right (by omega)]
    simp [htk]
  · subst h3
    rw [List.getElem_append_right (by omega)]
    simp only [htk, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
  · rw [List.getElem_append_right (by omega)]
    have hsub : k - (a.toList.take j).length = (k - j - 2) + 2 := by omega
    simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
    have hidx : j + 1 + (k - j - 2) = k - 1 := by omega
    simp [hidx]

theorem excessSum_set_eq {m : ℕ} (B : ℕ)
    (parts : Array (Finset (Interval α) × GeneralPart α m)) {j : ℕ} (hj : j < parts.size)
    (v : Finset (Interval α) × GeneralPart α m) :
    excessSum B (parts.set j v hj) + ((parts[j]'hj).1.card - B) =
      excessSum B parts + (v.1.card - B) := by
  have hjL : j < parts.toList.length := by simpa using hj
  have h1 := list_split_at_idx parts.toList hjL
  have h2 : (parts.set j v hj).toList =
      parts.toList.take j ++ v :: parts.toList.drop (j + 1) := by
    rw [Array.toList_set]
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_cons, List.length_take,
        List.length_drop]
      omega
    · intro i hi1 hi2
      have htk : (parts.toList.take j).length = j := by rw [List.length_take]; omega
      by_cases hlt : i < j
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega), List.getElem_take]
      · by_cases heq : i = j
        · subst heq
          rw [List.getElem_set_self, List.getElem_append_right (by omega)]
          simp [htk]
        · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega)]
          have hsub : i - (parts.toList.take j).length = (i - j - 1) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          have hidx : j + 1 + (i - j - 1) = i := by omega
          simp [hidx]
  unfold excessSum
  conv_rhs => rw [h1]
  rw [h2]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have heq : parts.toList[j]'hjL = parts[j]'hj := rfl
  rw [heq]; omega

theorem excessSum_replaceWithTwo {m : ℕ} (B : ℕ)
    (parts : Array (Finset (Interval α) × GeneralPart α m)) {j : ℕ} (hj : j < parts.size)
    (x y : Finset (Interval α) × GeneralPart α m) :
    excessSum B (replaceWithTwo parts j x y) + ((parts[j]'hj).1.card - B) =
      excessSum B parts + (x.1.card - B) + (y.1.card - B) := by
  have hjL : j < parts.toList.length := by simpa using hj
  have h1 := list_split_at_idx parts.toList hjL
  unfold excessSum replaceWithTwo
  dsimp only
  conv_rhs => rw [h1]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have heq : parts.toList[j]'hjL = parts[j]'hj := rfl
  rw [heq]; omega

end GeneralMultiMachineDynamic

/-! ### Global State & Representation Invariant -/

/-- Global state of the general `m`-machine `O_m(n^{1 - 1/m} log³ n)` DIS structure (§3.2). -/
structure GeneralDisState (α : Type) [LinearOrder α] (m : ℕ) where
  /-- Snapshot instance size `n_0` at the start of the current epoch. -/
  epochN : ℕ
  /-- Number of updates executed in the current epoch. -/
  opsInEpoch : ℕ
  /-- Complete current set of intervals `S`. -/
  allItems : Finset (Interval α)
  /-- Sorted separator intervals partitioning `S` by finish time. -/
  seps : List (Interval α)
  /-- Static lookup map routing intervals to their finish-time part index. -/
  sepMap : StaticMap (Interval α) ℕ
  /-- Array of `(partFinset, GeneralPart)` entries across the finish-time partition. -/
  parts : Array (Finset (Interval α) × GeneralPart α m)

section GeneralMultiMachineDynamic

variable {α : Type} [LinearOrder α]

/-- Core representation invariant allowing `opsInEpoch ≤ genLim epochN` (right before rebuild). -/
@[expose] def GeneralDisState.CoreRep {m : ℕ} (hm : 3 ≤ m) (S : Finset (Interval α))
    (c : GeneralDisState α m) : Prop :=
  1 ≤ c.epochN ∧
  c.opsInEpoch ≤ genLim c.epochN ∧
  S.card ≤ c.epochN + c.opsInEpoch ∧
  (2 ≤ c.epochN → c.epochN ≤ S.card + c.opsInEpoch) ∧
  c.allItems = S ∧
  c.seps.Pairwise (· < ·) ∧
  FinSepMapValid c.seps c.sepMap ∧
  c.parts.size = c.seps.length + 1 ∧
  genB m c.epochN * c.parts.size + excessSum (genB m c.epochN) c.parts ≤
    c.epochN + genB m c.epochN + c.opsInEpoch ∧
  ∀ k : Fin (c.seps.length + 1), (hk : k.1 < c.parts.size) →
    (c.parts[k.1]'hk).1 = S.filter (fun I => finPartIndex c.seps I = k) ∧
    (c.parts[k.1]'hk).1.card < 2 * genB m c.epochN ∧
    (c.parts[k.1]'hk).2.Rep (c.parts[k.1]'hk).1 hm

/-- Steady-state representation invariant (`opsInEpoch < genLim epochN`). -/
@[expose] def GeneralDisState.Rep {m : ℕ} (hm : 3 ≤ m) (S : Finset (Interval α))
    (c : GeneralDisState α m) : Prop :=
  c.opsInEpoch < genLim c.epochN ∧ GeneralDisState.CoreRep hm S c

/-- Initial empty state representing `∅`. -/
@[expose] noncomputable def GeneralDisState.empty {m : ℕ} (hm : 3 ≤ m) : GeneralDisState α m :=
  let bp := GeneralPart.buildWithCost (α := α) ∅ hm
  ⟨1, 0, ∅, [], (buildFinSepMapWithCost (α := α) []).1, #[(∅, bp.1)]⟩

theorem GeneralDisState.rep_empty {m : ℕ} (hm : 3 ≤ m) :
    GeneralDisState.Rep hm (∅ : Finset (Interval α)) (GeneralDisState.empty hm) := by
  have hbp := (GeneralPart.buildWithCost_spec (α := α) distinctEndpoints_empty hm).1
  have hsep := (buildFinSepMapWithCost_spec (α := α) List.Pairwise.nil).1
  have hB2 := two_le_genB (m := m) (E := 1) (by omega) le_rfl
  unfold GeneralDisState.Rep GeneralDisState.CoreRep GeneralDisState.empty
  dsimp only
  refine ⟨one_le_genLim 1, le_rfl, Nat.zero_le _, by simp, fun h => by omega, rfl,
    List.Pairwise.nil, hsep, rfl, ?_, fun k hk => ?_⟩
  · simp [excessSum]
  · have hk0 : k.1 = 0 := Nat.lt_one_iff.mp k.2
    simp only [hk0]
    exact ⟨by simp, by simp; omega, by simpa using hbp⟩

theorem GeneralDisState.Rep.epochN_le {m : ℕ} {hm : 3 ≤ m} {S : Finset (Interval α)}
    {c : GeneralDisState α m} (hr : c.Rep hm S) : c.epochN ≤ 2 * S.card + 1 := by
  by_cases h2 : 2 ≤ c.epochN
  · have hlim : genLim c.epochN = c.epochN / 2 := max_eq_right (by omega)
    have hlo := hr.2.2.2.2.1 h2
    have hlt := hr.1
    rw [hlim] at hlt
    omega
  · have := hr.2.1; omega

theorem parts_size_le_of_core {m : ℕ} {hm : 3 ≤ m} {S : Finset (Interval α)}
    {c : GeneralDisState α m} (hr : c.CoreRep hm S) :
    c.parts.size ≤ 2 * (genB m c.epochN) ^ (m - 1) + 1 := by
  have hE1 := hr.1
  have hops := hr.2.1
  have hlim : genLim c.epochN ≤ c.epochN := genLim_le_self hE1
  have hpot := hr.2.2.2.2.2.2.2.2.1
  set B := genB m c.epochN
  have hBpos : 1 ≤ B := by have := two_le_genB (m := m) (E := c.epochN) (by omega) hE1; omega
  have hEB : c.epochN < B ^ m := lt_succ_natNthRoot_pow (by omega) c.epochN
  have hBm : B ^ m = B * B ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hmul : B * c.parts.size ≤ B * (2 * B ^ (m - 1) + 1) := by
    have h1 : B * c.parts.size ≤ 2 * c.epochN + B := by omega
    have h2 : 2 * c.epochN + B ≤ 2 * (B * B ^ (m - 1)) + B := by omega
    have h3 : 2 * (B * B ^ (m - 1)) + B = B * (2 * B ^ (m - 1) + 1) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hmul hBpos

/-! ### Part-by-Part `O_m(n^{1 - 1/m} log³ n)` Query -/

private theorem roundEnd_mem_partSlots (P : Finset (Interval α)) (t : WithBot α) :
    Slot.orig (roundEnd P t) ∈ partSlots P := by
  rw [roundEnd_eq_dite, mem_partSlots_iff]
  dsimp only
  split_ifs with hne
  · have hm := Finset.min'_mem _ hne
    rw [Finset.mem_image] at hm
    obtain ⟨K, hKf, hKs⟩ := hm
    rw [Finset.mem_filter] at hKf
    rw [← hKs]
    exact Or.inr (Or.inl ⟨K, hKf.1, rfl⟩)
  · exact Or.inr (Or.inr rfl)

private theorem sortEnds_spec {m : ℕ} {raw : List (WithBot α)} {cur : Fin m → WithBot α}
    (hms : (raw : Multiset (WithBot α)) = endsMultiset cur) :
    let sorted := insertSortList raw
    let next : Fin m → WithBot α := fun j => sorted.getD j.1 ⊥
    Monotone next ∧ endsMultiset next = endsMultiset cur := by
  set sorted := insertSortList raw
  have hperm := insertSortList_perm raw
  have hpw := insertSortList_pairwise raw
  have hlen : sorted.length = m := by
    have hcard := congrArg Multiset.card (hperm.trans hms)
    simp only [Multiset.coe_card, endsMultiset_eq_map, List.length_map,
      List.length_finRange] at hcard
    exact hcard
  have hget : ∀ j : Fin m, sorted.getD j.1 ⊥ = sorted[j.1]'(by rw [hlen]; exact j.2) := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.2)]; rfl
  refine ⟨fun i j hij => ?_, ?_⟩
  · dsimp only
    rw [hget i, hget j]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw i.1 j.1 (by rw [hlen]; exact i.2)
        (by rw [hlen]; exact j.2) hlt
  · have hmap : (List.finRange m).map (fun j : Fin m => sorted.getD j.1 ⊥) = sorted := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange]
      have hi_m : i < m := by simpa using hi1
      exact hget ⟨i, hi_m⟩
    rw [endsMultiset_eq_map]
    rw [hmap]
    exact hperm.trans hms

/-- One part-traversal step in `generalDisQueryWithCost`: rounds `m` ends via `t1`, evaluates
`gp.evalEntryWithCost`, unrounds via `unroundList`, and sorts the `m` exit ends via
`insertSortList`. -/
@[expose] noncomputable def genPartQueryStep {m : ℕ} (hm : 3 ≤ m) (gp : GeneralPart α m)
    (ends : Fin m → WithBot α) : ((Fin m → WithBot α) × ℕ) × ℕ :=
  let roundPairs := (List.finRange m).map (fun j => roundEndWithCost gp.base.t1 (ends j))
  let u : Fin m → WithTop α := fun j => (roundEndWithCost gp.base.t1 (ends j)).1
  let uList := (List.finRange m).map u
  let eList := (List.finRange m).map ends
  let rCost := (roundPairs.map Prod.snd).sum
  let ev := gp.evalEntryWithCost hm u
  let rawEnds := unroundList uList eList ev.1.1
  let sortedEnds := insertSortList rawEnds
  let nextEnds : Fin m → WithBot α := fun j => sortedEnds.getD j.1 ⊥
  ((nextEnds, ev.1.2), rCost + ev.2 + m * m + m * m + 1)

/-- Full query for `GeneralDisState`: traverses all parts in finish-time order in
`O_m(B^(m - 1) * log³ E)` worst-case visits. -/
@[expose] noncomputable def generalDisQueryWithCost {m : ℕ} (hm : 3 ≤ m)
    (c : GeneralDisState α m) : ℕ × ℕ :=
  let init : (Fin m → WithBot α) × ℕ × ℕ := (fun _ => ⊥, 0, 1)
  let res := c.parts.toList.foldl
    (fun acc entry =>
      let st := genPartQueryStep hm entry.2 acc.1
      (st.1.1, acc.2.1 + st.1.2, acc.2.2 + st.2))
    init
  (res.2.1, res.2.2)

theorem generalDisQueryWithCost_spec {m : ℕ} {hm : 3 ≤ m} {S : Finset (Interval α)}
    (hd : DistinctEndpoints S) {c : GeneralDisState α m} (hr : c.Rep hm S) :
    let res := generalDisQueryWithCost hm c
    res.1 = optISPlus m S ∧
    res.2 ≤ 3 * genPartC m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3 := by
  have hcore := hr.2
  have ⟨hE1, hops_le, hS_hi, _, _, hsort, _, hsz, _, hparts⟩ := hcore
  set E := c.epochN
  set B := genB m E
  set L := genLog E
  have hB2 : 2 ≤ B := two_le_genB (by omega) hE1
  have hL6 : 6 ≤ L := by unfold L genLog; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL6]
  have hLcb : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL6, hLsq]
  have hpsz : c.parts.size ≤ 2 * B ^ (m - 1) + 1 := parts_size_le_of_core hcore
  let partOf : Fin (c.seps.length + 1) → Finset (Interval α) :=
    fun j => S.filter (fun I => finPartIndex c.seps I = j)
  let prefixOf : ℕ → List (Interval α) := fun k =>
    ((List.finRange (c.seps.length + 1)).take k).flatMap fun j => (partOf j).sort (· ≤ ·)
  let stepQ := fun (acc : (Fin m → WithBot α) × ℕ × ℕ)
      (entry : Finset (Interval α) × GeneralPart α m) =>
    let st := genPartQueryStep hm entry.2 acc.1
    (st.1.1, acc.2.1 + st.1.2, acc.2.2 + st.2)
  have hpart_cost_le : (m + 2) * (160 * m ^ 2 + 160 * m + 120) * L ^ 3 +
      m * L + 2 * m * m + 1 ≤ genPartC m * L ^ 3 := by
    have h1 : m * L ≤ m * L ^ 3 := Nat.mul_le_mul_left m (le_trans hLsq hLcb)
    have h2 : 2 * m * m + 1 ≤ (2 * m ^ 2 + 1) * L ^ 3 := by
      have : 2 * m * m + 1 = 2 * m ^ 2 + 1 := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    have h5 : 25 ≤ 5 ^ (m - 1) := by
      have : 5 ^ 2 ≤ 5 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hcoef : (m + 2) * (160 * m ^ 2 + 160 * m + 120) + m + (2 * m ^ 2 + 1) ≤ genPartC m := by
      unfold genPartC
      have hm1 : (m + 2) * (160 * m ^ 2 + 160 * m + 120) + m + (2 * m ^ 2 + 1) ≤
          5000 * (m + 2) * (m ^ 2 + m + 1) := by nlinarith only [hm]
      exact le_trans hm1 (Nat.le_mul_of_pos_right _ (by omega))
    have hmul := Nat.mul_le_mul_right (L ^ 3) hcoef
    nlinarith only [h1, h2, hmul]
  have hfold : ∀ k, k ≤ c.parts.size →
      let acc := (c.parts.toList.take k).foldl stepQ (fun _ => ⊥, 0, 1)
      Monotone acc.1 ∧
      endsMultiset acc.1 = endsMultiset (simList m (fun _ => ⊥) (prefixOf k)).1 ∧
      acc.2.1 = (simList m (fun _ => ⊥) (prefixOf k)).2 ∧
      acc.2.2 ≤ 1 + k * (genPartC m * L ^ 3) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [prefixOf, List.take_zero, List.foldl_nil, List.flatMap_nil, simList_nil,
        Nat.zero_mul,
        Nat.add_zero]
      exact ⟨fun _ _ _ => le_rfl, trivial, trivial, le_rfl⟩
    | succ k ih =>
      intro hk
      have hk_lt : k < c.parts.size := by omega
      have hk_len : k < c.seps.length + 1 := by omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have htake_p : c.parts.toList.take (k + 1) =
          c.parts.toList.take k ++ [c.parts[k]'hk_lt] := by
        have hk_tl : k < c.parts.toList.length := by simpa using hk_lt
        rw [List.take_succ_eq_append_getElem hk_tl]; rfl
      have htake_f : (List.finRange (c.seps.length + 1)).take (k + 1) =
          (List.finRange (c.seps.length + 1)).take k ++ [⟨k, hk_len⟩] := by
        have hk_fl : k < (List.finRange (c.seps.length + 1)).length := by simp [hk_len]
        rw [List.take_succ_eq_append_getElem hk_fl]; simp
      have hpre_eq : prefixOf (k + 1) = prefixOf k ++ (partOf ⟨k, hk_len⟩).sort (· ≤ ·) := by
        simp only [prefixOf, htake_f, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      set acc := (c.parts.toList.take k).foldl stepQ (fun _ => ⊥, 0, 1)
      set P := partOf ⟨k, hk_len⟩
      have hpk := hparts ⟨k, hk_len⟩ hk_lt
      have hP_eq : (c.parts[k]'hk_lt).1 = P := hpk.1
      have hP_card_S : P.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hP_rep : (c.parts[k]'hk_lt).2.Rep P hm := hP_eq ▸ hpk.2.2
      have hP_hd : DistinctEndpoints P := hd.subset (Finset.filter_subset _ _)
      have hlt_P : ∀ j : Fin m, ∀ K ∈ P, acc.1 j < (K.finish : WithBot α) := by
        intro j K hKP
        have hmem_ms : acc.1 j ∈ endsMultiset (simList m (fun _ => ⊥) (prefixOf k)).1 := by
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
              have h1' := congrArg Fin.val hget; simp at h1'; exact h1'.symm
            omega
          have hKPf := Finset.mem_filter.mp hKP
          exact finish_lt_of_finPartIndex_lt hd hsort hI_sort.1 hKPf.1
            (by rw [hI_sort.2, hKPf.2]; exact hj0_lt)
      have ht1_eq : (c.parts[k]'hk_lt).2.base.t1 = (buildPartStartTreeWithCost P).1 := hP_rep.1.2.1
      set u : Fin m → WithTop α :=
        fun j => (roundEndWithCost (c.parts[k]'hk_lt).2.base.t1 (acc.1 j)).1
      have hu_eq : ∀ j : Fin m, u j = roundEnd P (acc.1 j) := fun j => by
        dsimp only [u]; rw [ht1_eq]; exact (roundEndWithCost_spec P (acc.1 j)).1
      have hu_mono : Monotone u := fun i j hij => by
        rw [hu_eq, hu_eq]; exact roundEnd_mono P (h1 hij)
      have hu_vo : ∀ j : Fin m, ValidOrig P (u j) := fun j => by
        rw [hu_eq]; exact validOrig_roundEnd (hlt_P j)
      have hu_ps : ∀ j : Fin m, Slot.orig (u j) ∈ partSlots P := fun j => by
        rw [hu_eq]; exact roundEnd_mem_partSlots P (acc.1 j)
      obtain ⟨hev_ms, _, hev_cnt, hev_c⟩ :=
        GeneralPart.evalEntryWithCost_spec hP_hd hm hP_rep hu_mono hu_vo hu_ps
      have hru := round_unround_exact hP_hd acc.1 h1 hlt_P (P.sort (· ≤ ·))
        (fun K hK => (Finset.mem_sort _).mp hK)
      have hinit_eq : (fun j : Fin m => Slot.orig (roundEnd P (acc.1 j))) =
          (fun j : Fin m => Slot.orig (u j)) := funext fun j => by rw [hu_eq]
      dsimp only at hru
      rw [hinit_eq] at hru
      have hunr_eq : (unroundList ((List.finRange m).map u) ((List.finRange m).map acc.1)
            ((c.parts[k]'hk_lt).2.evalEntryWithCost hm u).1.1 : Multiset (WithBot α)) =
          endsMultiset (simList m acc.1 (P.sort (· ≤ ·))).1 := by
        have hu_map : (List.finRange m).map u = ((List.finRange m).map acc.1).map (roundEnd P) := by
          rw [List.map_map]; apply List.map_congr_left; intro j _; exact hu_eq j
        rw [hu_map, unroundList_eq_unroundEnds,
          unroundEnds_perm P ((List.finRange m).map acc.1) hev_ms]
        exact hru.2
      obtain ⟨hsort_mono, hsort_ms⟩ := sortEnds_spec hunr_eq
      have hsim_ms := simList_multiset h2 (P.sort (· ≤ ·))
      have hlimE : genLim E ≤ E := genLim_le_self hE1
      have hlogP : Nat.log 2 (2 * P.card + 4) + 5 ≤ L := by
        have hP2 : 2 * P.card + 4 ≤ 4 * E + 8 := by omega
        have := Nat.log_mono_right (b := 2) hP2
        unfold L genLog; omega
      have hlogP1 : Nat.log 2 (P.card + 1) + 3 ≤ L := by
        have := Nat.log_mono_right (b := 2) (show P.card + 1 ≤ 4 * E + 8 by omega)
        unfold L genLog; omega
      have hrcost_le : (((List.finRange m).map (fun j =>
          roundEndWithCost (c.parts[k]'hk_lt).2.base.t1 (acc.1 j))).map Prod.snd).sum ≤ m * L := by
        have hsum_gen : ∀ (js : List (Fin m)),
            ((js.map (fun j => roundEndWithCost (c.parts[k]'hk_lt).2.base.t1 (acc.1 j))).map
              Prod.snd).sum ≤ js.length * L := by
          intro js
          induction js with
          | nil => simp
          | cons j tl iht =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1' := (roundEndWithCost_spec P (acc.1 j)).2
            rw [← ht1_eq] at h1'
            rw [Nat.succ_mul]
            omega
        have := hsum_gen (List.finRange m)
        simpa using this
      have hev_cL : ((c.parts[k]'hk_lt).2.evalEntryWithCost hm u).2 ≤
          (m + 2) * (160 * m ^ 2 + 160 * m + 120) * L ^ 3 :=
        hev_c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogP 3))
      dsimp only
      rw [htake_p, List.foldl_append, List.foldl_cons, List.foldl_nil, hpre_eq, simList_append]
      dsimp only [stepQ, genPartQueryStep]
      refine ⟨hsort_mono, hsort_ms.trans hsim_ms.2, ?_, ?_⟩
      · change acc.2.1 + ((c.parts[k]'hk_lt).2.evalEntryWithCost hm u).1.2 =
          (simList m (fun _ => ⊥) (prefixOf k)).2 +
          (simList m (simList m (fun _ => ⊥) (prefixOf k)).1 (P.sort (· ≤ ·))).2
        rw [h3, hev_cnt, hru.1, hsim_ms.1]
      · change acc.2.2 + ((((List.finRange m).map
            (fun j => roundEndWithCost (c.parts[k]'hk_lt).2.base.t1 (acc.1 j))).map Prod.snd).sum +
            ((c.parts[k]'hk_lt).2.evalEntryWithCost hm u).2 + m * m + m * m + 1) ≤
          1 + (k + 1) * (genPartC m * L ^ 3)
        rw [Nat.succ_mul]
        have hm2 : m * m + m * m = 2 * m * m := by ring
        omega
  have htake_all : c.parts.toList.take c.parts.size = c.parts.toList := by
    rw [List.take_of_length_le (by simp)]
  have hpre_all : prefixOf c.parts.size = S.sort (· ≤ ·) := by
    have htake_f : (List.finRange (c.seps.length + 1)).take c.parts.size =
        List.finRange (c.seps.length + 1) := by
      rw [List.take_of_length_le (by simp [hsz])]
    simp only [prefixOf, htake_f, partOf]
    exact (sort_eq_flatMap_finPartIndex S hsort).symm
  obtain ⟨_, _, hcnt, hcost⟩ := hfold c.parts.size le_rfl
  rw [htake_all] at hcnt hcost
  rw [hpre_all] at hcnt
  unfold generalDisQueryWithCost
  dsimp only
  refine ⟨hcnt.trans (optISPlus_eq_simList m S).symm, ?_⟩
  have hBpow : 1 ≤ B ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hsz2 : 1 + (2 * B ^ (m - 1) + 1) * (genPartC m * L ^ 3) ≤
      3 * genPartC m * B ^ (m - 1) * L ^ 3 := by
    have hB4 : 4 ≤ B ^ (m - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ B ^ 2 := Nat.pow_le_pow_left hB2 2
        _ ≤ B ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1' : 1 ≤ (B ^ (m - 1) - 1) * (genPartC m * L ^ 3) := by
      have hc1 := genPartC_pos m
      have hL1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_pos (by omega) (Nat.mul_pos hc1 hL1)
    have hsum : (2 * B ^ (m - 1) + 1) * (genPartC m * L ^ 3) +
        (B ^ (m - 1) - 1) * (genPartC m * L ^ 3) = 3 * genPartC m * B ^ (m - 1) * L ^ 3 := by
      rw [← Nat.add_mul, show 2 * B ^ (m - 1) + 1 + (B ^ (m - 1) - 1) = 3 * B ^ (m - 1) by omega]
      ring
    omega
  have hcost' : (c.parts.toList.foldl stepQ (fun _ => ⊥, 0, 1)).2.2 ≤
      1 + (2 * B ^ (m - 1) + 1) * (genPartC m * L ^ 3) :=
    le_trans hcost (Nat.add_le_add_left (Nat.mul_le_mul_right _ hpsz) 1)
  change (c.parts.toList.foldl stepQ (fun _ => ⊥, 0, 1)).2.2 ≤ _
  omega

/-! ### Epoch Rebuild, Split-Insert, Delete & Potential Accounting -/

/-- Build an array of `(chunkFinset, GeneralPart)` pairs from finish-time chunks. -/
@[expose] noncomputable def buildGenPartsListWithCost {m : ℕ} (hm : 3 ≤ m)
    (chunks : List (List (Interval α))) :
    List (Finset (Interval α) × GeneralPart α m) × ℕ :=
  chunks.foldr
    (fun ch acc =>
      let P := ch.toFinset
      let bp := GeneralPart.buildWithCost P hm
      ((P, bp.1) :: acc.1, bp.2 + acc.2 + 1))
    ([], 1)

private theorem buildGenPartsListWithCost_spec {m : ℕ} (hm : 3 ≤ m) {S : Finset (Interval α)}
    (hd : DistinctEndpoints S) {B L : ℕ} (hB1 : 1 ≤ B) (hL6 : 6 ≤ L)
    (chunks : List (List (Interval α)))
    (hsub : ∀ ch ∈ chunks, ch.toFinset ⊆ S)
    (hlen : ∀ ch ∈ chunks, ch.length ≤ B)
    (hlog : ∀ ch ∈ chunks, Nat.log 2 (2 * ch.toFinset.card + 4) + 5 ≤ L) :
    let res := buildGenPartsListWithCost hm chunks
    res.1.length = chunks.length ∧
    (∀ i (hi : i < chunks.length) (hi' : i < res.1.length),
      (res.1[i]'hi').1 = (chunks[i]'hi).toFinset ∧
      (res.1[i]'hi').2.Rep (chunks[i]'hi).toFinset hm) ∧
    res.2 ≤ 1 + chunks.length * (genPartC m * B ^ (m - 1) * L ^ 3) := by
  induction chunks with
  | nil =>
    refine ⟨rfl, fun i hi _ => by simp at hi, by simp [buildGenPartsListWithCost]⟩
  | cons ch tl ih =>
    have hch_sub : ch.toFinset ⊆ S := hsub ch (List.mem_cons_self ..)
    have hch_len : ch.length ≤ B := hlen ch (List.mem_cons_self ..)
    have hch_log : Nat.log 2 (2 * ch.toFinset.card + 4) + 5 ≤ L := hlog ch (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3⟩ := ih (fun c hc => hsub c (List.mem_cons_of_mem ch hc))
      (fun c hc => hlen c (List.mem_cons_of_mem ch hc))
      (fun c hc => hlog c (List.mem_cons_of_mem ch hc))
    obtain ⟨hb_rep, hb_c⟩ := GeneralPart.buildWithCost_spec (hd.subset hch_sub) hm
    have hcard_le : ch.toFinset.card ≤ B := le_trans (List.toFinset_card_le ch) hch_len
    have h2B : (2 * ch.toFinset.card + 1) ^ (m - 1) ≤ 5 ^ (m - 1) * B ^ (m - 1) := by
      have : 2 * ch.toFinset.card + 1 ≤ 5 * B := by omega
      calc (2 * ch.toFinset.card + 1) ^ (m - 1)
          ≤ (5 * B) ^ (m - 1) := Nat.pow_le_pow_left this (m - 1)
        _ = 5 ^ (m - 1) * B ^ (m - 1) := mul_pow 5 B (m - 1)
    have hcb : (Nat.log 2 (2 * ch.toFinset.card + 4) + 5) ^ 3 ≤ L ^ 3 :=
      Nat.pow_le_pow_left hch_log 3
    have hb_cL : (GeneralPart.buildWithCost ch.toFinset hm).2 + 1 ≤
        genPartC m * B ^ (m - 1) * L ^ 3 := by
      have h0 : (GeneralPart.buildWithCost ch.toFinset hm).2 ≤
          4500 * (m + 2) * (m ^ 2 + m + 1) * (5 ^ (m - 1) * B ^ (m - 1)) * L ^ 3 := by
        calc (GeneralPart.buildWithCost ch.toFinset hm).2
            ≤ 4500 * (m + 2) * (m ^ 2 + m + 1) * (2 * ch.toFinset.card + 1) ^ (m - 1) *
                (Nat.log 2 (2 * ch.toFinset.card + 4) + 5) ^ 3 := hb_c
          _ ≤ 4500 * (m + 2) * (m ^ 2 + m + 1) * (5 ^ (m - 1) * B ^ (m - 1)) * L ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h2B) hcb
      have h1_le : 1 ≤ 500 * (m + 2) * (m ^ 2 + m + 1) * 5 ^ (m - 1) * B ^ (m - 1) * L ^ 3 := by
        have hp1 : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
        have hp2 : 1 ≤ B ^ (m - 1) := Nat.one_le_pow _ _ hB1
        have hp3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
        have hp4 : 1 ≤ 500 * (m + 2) * (m ^ 2 + m + 1) := by nlinarith
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp4 hp1) hp2) hp3
      have hdiff : 4500 * (m + 2) * (m ^ 2 + m + 1) * (5 ^ (m - 1) * B ^ (m - 1)) * L ^ 3 +
          500 * (m + 2) * (m ^ 2 + m + 1) * 5 ^ (m - 1) * B ^ (m - 1) * L ^ 3 =
          genPartC m * B ^ (m - 1) * L ^ 3 := by unfold genPartC; ring
      omega
    unfold buildGenPartsListWithCost at h1 h2 h3 ⊢
    simp only [List.foldr_cons]
    refine ⟨by simp only [List.length_cons, h1], fun i hi hi' => ?_, ?_⟩
    · cases i with
      | zero => exact ⟨rfl, hb_rep⟩
      | succ j => exact h2 j (by simp at hi; omega) (by simp at hi'; omega)
    · simp only [List.length_cons]
      rw [Nat.succ_mul]
      dsimp only at h3
      omega

/-- Full epoch rebuild of `GeneralDisState` from `S` in
`O_m((S.card / B' + 1) * B'^(m - 1) * log³ E')` visits. -/
@[expose] noncomputable def rebuildGeneralEpochWithCost {m : ℕ} (hm : 3 ≤ m)
    (S : Finset (Interval α)) : GeneralDisState α m × ℕ :=
  let E' := max 1 S.card
  let B' := genB m E'
  let sorted := S.sort (· ≤ ·)
  let ch := chunkSortedWithCost B' sorted
  let sm := buildFinSepMapWithCost ch.1.2
  let bp := buildGenPartsListWithCost hm ch.1.1
  (⟨E', 0, S, ch.1.2, sm.1, bp.1.toArray⟩, 3 * S.card + ch.2 + sm.2 + bp.2 + 1)

theorem rebuildGeneralEpochWithCost_spec {m : ℕ} (hm : 3 ≤ m) {S : Finset (Interval α)}
    (hd : DistinctEndpoints S) :
    let res := rebuildGeneralEpochWithCost hm S
    let E' := max 1 S.card
    let B' := genB m E'
    let L' := genLog E'
    res.1.Rep hm S ∧
    res.2 ≤ (E' / B' + 2) * (2 * genPartC m * B' ^ (m - 1) * L' ^ 3) := by
  set E' := max 1 S.card
  set B' := genB m E'
  set L' := genLog E'
  have hE1 : 1 ≤ E' := le_max_left _ _
  have hSE : S.card ≤ E' := le_max_right _ _
  have hB2 : 2 ≤ B' := two_le_genB (by omega) hE1
  have hL6 : 6 ≤ L' := by unfold L' genLog; omega
  have hLcb : 1 ≤ L' ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hch := chunkSortedWithCost_spec S (by omega : 1 ≤ B')
  dsimp only at hch
  obtain ⟨hclen, _, hcsort, hcsep_le, hcelem, hccost⟩ := hch
  obtain ⟨hsm_v, hsm_c⟩ := buildFinSepMapWithCost_spec hcsort
  set chunks := (chunkSortedWithCost B' (S.sort (· ≤ ·))).1.1
  set seps := (chunkSortedWithCost B' (S.sort (· ≤ ·))).1.2
  have hclen_le : ∀ ch ∈ chunks, ch.length ≤ B' := by
    intro ch hch'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch'
    exact (hcelem ⟨i, by omega⟩ hi).1
  have hsub : ∀ ch ∈ chunks, ch.toFinset ⊆ S := by
    intro ch hch'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch'
    rw [(hcelem ⟨i, by omega⟩ hi).2]
    exact Finset.filter_subset _ _
  have hlog : ∀ ch ∈ chunks, Nat.log 2 (2 * ch.toFinset.card + 4) + 5 ≤ L' := by
    intro ch hch'
    have hcs : ch.toFinset.card ≤ S.card := Finset.card_le_card (hsub ch hch')
    have := Nat.log_mono_right (b := 2) (show 2 * ch.toFinset.card + 4 ≤ 4 * E' + 8 by omega)
    unfold L' genLog; omega
  obtain ⟨hbp_len, hbp_el, hbp_c⟩ :=
    buildGenPartsListWithCost_spec hm hd (by omega) hL6 chunks hsub hclen_le hlog
  have hexcess0 : excessSum B' (buildGenPartsListWithCost hm chunks).1.toArray = 0 := by
    have hsum0 : ∀ l : List ℕ, (∀ x ∈ l, x = 0) → l.sum = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl iht =>
        intro h
        simp only [List.sum_cons, h a (List.mem_cons_self ..), Nat.zero_add]
        exact iht fun x hx => h x (List.mem_cons_of_mem a hx)
    unfold excessSum
    apply hsum0
    intro x hx
    rw [List.toList_toArray, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < chunks.length := by omega
    have heq := (hbp_el i hi' hi).1
    have hle := le_trans (List.toFinset_card_le (chunks[i]'hi'))
      (hclen_le (chunks[i]'hi') (List.getElem_mem hi'))
    rw [heq]; omega
  unfold rebuildGeneralEpochWithCost GeneralDisState.Rep GeneralDisState.CoreRep
  dsimp only
  refine ⟨⟨one_le_genLim E', hE1, Nat.zero_le _, by dsimp only [E'] at *; omega, fun h2 => by
      have : E' = S.card := by unfold E'; omega
      dsimp only [E'] at *; omega,
    rfl, hcsort, hsm_v, by rw [List.size_toArray, hbp_len, hclen], ?_, fun k hk => ?_⟩, ?_⟩
  · change B' * (buildGenPartsListWithCost hm chunks).1.toArray.size +
      excessSum B' (buildGenPartsListWithCost hm chunks).1.toArray ≤ E' + B' + 0
    rw [hexcess0, Nat.add_zero, Nat.add_zero, List.size_toArray, hbp_len, hclen]
    have h1 : B' * (seps.length + 1) = seps.length * B' + B' := by ring
    omega
  · have hi_ch : k.1 < chunks.length := by
      rw [hclen]; exact k.2
    have hi_bp : k.1 < (buildGenPartsListWithCost hm chunks).1.length := by omega
    obtain ⟨heq1, hrep1⟩ := hbp_el k.1 hi_ch hi_bp
    have hfilt := (hcelem k hi_ch).2
    simp only [List.getElem_toArray]
    have hcard : (chunks[k.1]'hi_ch).toFinset.card < 2 * B' := by
      have h1 := le_trans (List.toFinset_card_le (chunks[k.1]'hi_ch)) (hcelem k hi_ch).1
      omega
    exact ⟨heq1.trans hfilt, by rw [heq1]; exact hcard, by rw [heq1]; exact hrep1⟩
  · have hseps_div : seps.length ≤ E' / B' :=
      (Nat.le_div_iff_mul_le (by omega : 0 < B')).mpr (le_trans hcsep_le hSE)
    have hseps_E : seps.length ≤ E' := by
      have : seps.length * 1 ≤ seps.length * B' := Nat.mul_le_mul_left _ (by omega)
      omega
    have hE_div : E' ≤ (E' / B' + 1) * B' := by
      have hdm := Nat.div_add_mod E' B'
      have hlt := Nat.mod_lt E' (by omega : 0 < B')
      have heq : (E' / B' + 1) * B' = B' * (E' / B') + B' := by ring
      omega
    have hB_le_pow : B' ≤ B' ^ (m - 1) := by
      calc B' = B' ^ 1 := (pow_one B').symm
        _ ≤ B' ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hc_ge : 20 ≤ genPartC m := by
      unfold genPartC
      have h1 : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 20 ≤ 5000 * (m + 2) * (m ^ 2 + m + 1) := by nlinarith
      exact le_trans h2 (Nat.le_mul_of_pos_right _ h1)
    have hoverhead : 3 * S.card + (chunkSortedWithCost B' (S.sort (· ≤ ·))).2 +
        (buildFinSepMapWithCost seps).2 + 2 ≤
        (E' / B' + 2) * (genPartC m * B' ^ (m - 1) * L' ^ 3) := by
      have h1 : 3 * S.card + (chunkSortedWithCost B' (S.sort (· ≤ ·))).2 +
          (buildFinSepMapWithCost seps).2 + 2 ≤ 10 * E' + 5 := by omega
      have h2 : 10 * E' + 5 ≤ (E' / B' + 2) * (20 * B') := by
        have h10 := Nat.mul_le_mul_left 10 hE_div
        have h5 : 5 ≤ 20 * B' := by omega
        have heq1 : 10 * ((E' / B' + 1) * B') + 20 * B' ≤ (E' / B' + 2) * (20 * B') := by
          have : (E' / B' + 2) * (20 * B') = 20 * ((E' / B' + 1) * B') + 20 * B' := by ring
          omega
        omega
      have h3 : 20 * B' ≤ genPartC m * B' ^ (m - 1) * L' ^ 3 := by
        have ha := Nat.mul_le_mul hc_ge hB_le_pow
        exact le_trans ha (Nat.le_mul_of_pos_right _ hLcb)
      exact le_trans (le_trans h1 h2) (Nat.mul_le_mul_left _ h3)
    have hbp_le : (buildGenPartsListWithCost hm chunks).2 ≤
        1 + (E' / B' + 2) * (genPartC m * B' ^ (m - 1) * L' ^ 3) := by
      have hlen2 : chunks.length ≤ E' / B' + 2 := by omega
      exact le_trans hbp_c (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen2) 1)
    have hsum_eq : (E' / B' + 2) * (genPartC m * B' ^ (m - 1) * L' ^ 3) +
        (E' / B' + 2) * (genPartC m * B' ^ (m - 1) * L' ^ 3) =
        (E' / B' + 2) * (2 * genPartC m * B' ^ (m - 1) * L' ^ 3) := by ring
    change 3 * S.card + (chunkSortedWithCost B' (S.sort (· ≤ ·))).2 +
      (buildFinSepMapWithCost seps).2 + (buildGenPartsListWithCost hm chunks).2 + 1 ≤
      (E' / B' + 2) * (2 * genPartC m * B' ^ (m - 1) * L' ^ 3)
    omega

/-! ### Potential Function & Local Updates -/

/-- Potential function for `GeneralDisState`: stores `genPotUnit m * B^(m - 1) * L³` credits per
operation in the current epoch, paying in full for `rebuildGeneralEpochWithCost` at `genLim E`. -/
@[expose] def genDisPotential (m : ℕ) (_ : Finset (Interval α)) (c : GeneralDisState α m) : ℕ :=
  genPotUnit m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3 * c.opsInEpoch

/-- Closed-form expansion of `genDisPotential`. -/
theorem genDisPotential_eq (m : ℕ) (S : Finset (Interval α)) (c : GeneralDisState α m) :
    genDisPotential m S c =
      genPotUnit m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3 * c.opsInEpoch := rfl

/-- Initial potential of `GeneralDisState.empty hm` on `∅` is `0`. -/
theorem genDisPotential_empty {m : ℕ} (hm : 3 ≤ m) :
    genDisPotential m (∅ : Finset (Interval α)) (GeneralDisState.empty hm) = 0 := by
  simp [genDisPotential, GeneralDisState.empty]

/-- Conditional epoch rebuild when `opsInEpoch ≥ genLim epochN`. -/
@[expose] noncomputable def maybeRebuildGeneralEpochWithCost {m : ℕ} (hm : 3 ≤ m)
    (S : Finset (Interval α)) (c : GeneralDisState α m) : GeneralDisState α m × ℕ :=
  if c.opsInEpoch < genLim c.epochN then (c, 0)
  else rebuildGeneralEpochWithCost hm S

theorem maybeRebuildGeneralEpochWithCost_spec {m : ℕ} {hm : 3 ≤ m} {S : Finset (Interval α)}
    (hd : DistinctEndpoints S) {c : GeneralDisState α m} (hcore : c.CoreRep hm S) :
    let res := maybeRebuildGeneralEpochWithCost hm S c
    res.1.Rep hm S ∧
    res.2 + genDisPotential m S res.1 ≤ genDisPotential m S c := by
  unfold maybeRebuildGeneralEpochWithCost
  split_ifs with hlt
  · exact ⟨⟨hlt, hcore⟩, by simp⟩
  · obtain ⟨hE1, hops_le, hS_hi, _, _, _, _, _, _, _⟩ := hcore
    have hops_eq : c.opsInEpoch = genLim c.epochN := by omega
    set E := c.epochN
    set B := genB m E
    set L := genLog E
    set E' := max 1 S.card
    set B' := genB m E'
    set L' := genLog E'
    obtain ⟨hrep', hcost'⟩ := rebuildGeneralEpochWithCost_spec hm hd
    have hpot0 : genDisPotential m S (rebuildGeneralEpochWithCost hm S).1 = 0 := by
      unfold genDisPotential rebuildGeneralEpochWithCost; simp
    refine ⟨hrep', ?_⟩
    rw [hpot0, Nat.add_zero]
    have hlim_le : genLim E ≤ E := genLim_le_self hE1
    have hE'_le : E' ≤ 2 * E := by unfold E'; omega
    have hB'2B : B' ≤ 2 * B := genB_le_two_mul (by omega) (by omega)
    have hL'2L : L' ≤ 2 * L := by
      have := genLog_le_add_one hE'_le
      have : 6 ≤ L := by unfold L genLog; omega
      omega
    have hE'_lim : E' ≤ 6 * genLim E := by
      unfold genLim
      by_cases h2 : 2 ≤ E
      · have hm' : max 1 (E / 2) = E / 2 := max_eq_right (by omega)
        rw [hm']; omega
      · have hEeq : E = 1 := by omega
        rw [hEeq]; omega
    have hB'1 : 1 ≤ B' := by
      have := two_le_genB (m := m) (E := E') (by omega) (le_max_left _ _); omega
    have hB1 : 1 ≤ B := by have := two_le_genB (m := m) (E := E) (by omega) hE1; omega
    have hdiv_pow : (E' / B' + 2) * B' ^ (m - 1) ≤ 8 * 2 ^ (m - 1) * B ^ (m - 1) * genLim E := by
      have hpow_sp : B' ^ (m - 1) = B' * B' ^ (m - 2) := by
        have : m - 1 = (m - 2) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      have hterm1 : (E' / B') * B' ^ (m - 1) ≤ E' * B' ^ (m - 2) := by
        rw [hpow_sp, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self E' B')
      have hB'm2 : B' ^ (m - 2) ≤ 2 ^ (m - 2) * B ^ (m - 1) := by
        calc B' ^ (m - 2)
            ≤ (2 * B) ^ (m - 2) := Nat.pow_le_pow_left hB'2B (m - 2)
          _ = 2 ^ (m - 2) * B ^ (m - 2) := mul_pow 2 B (m - 2)
          _ ≤ 2 ^ (m - 2) * B ^ (m - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by omega))
      have hterm1' : E' * B' ^ (m - 2) ≤ 6 * 2 ^ (m - 2) * B ^ (m - 1) * genLim E := by
        calc E' * B' ^ (m - 2)
            ≤ (6 * genLim E) * (2 ^ (m - 2) * B ^ (m - 1)) := Nat.mul_le_mul hE'_lim hB'm2
          _ = 6 * 2 ^ (m - 2) * B ^ (m - 1) * genLim E := by ring
      have hterm2 : 2 * B' ^ (m - 1) ≤ 2 * 2 ^ (m - 1) * B ^ (m - 1) * genLim E := by
        have h1 : B' ^ (m - 1) ≤ 2 ^ (m - 1) * B ^ (m - 1) := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left hB'2B (m - 1)
        have h2 : 2 * (2 ^ (m - 1) * B ^ (m - 1)) ≤
            2 * 2 ^ (m - 1) * B ^ (m - 1) * genLim E := by
          have := Nat.le_mul_of_pos_right (2 * 2 ^ (m - 1) * B ^ (m - 1)) (one_le_genLim E)
          linarith
        nlinarith only [h1, h2]
      have h2m : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
        have : m - 1 = (m - 2) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hsum : (E' / B' + 2) * B' ^ (m - 1) =
          (E' / B') * B' ^ (m - 1) + 2 * B' ^ (m - 1) := by ring
      have hcoef : 6 * 2 ^ (m - 2) * B ^ (m - 1) * genLim E +
          2 * 2 ^ (m - 1) * B ^ (m - 1) * genLim E =
          5 * 2 ^ (m - 1) * B ^ (m - 1) * genLim E := by
        have : 6 * 2 ^ (m - 2) = 3 * (2 * 2 ^ (m - 2)) := by ring
        rw [this, h2m]; ring
      have h58 : 5 * 2 ^ (m - 1) * B ^ (m - 1) * genLim E ≤
          8 * 2 ^ (m - 1) * B ^ (m - 1) * genLim E :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      omega
    have hL'cb : L' ^ 3 ≤ 8 * L ^ 3 := by
      have := Nat.pow_le_pow_left hL'2L 3
      have heq : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
      omega
    unfold genDisPotential
    dsimp only [E, B, L] at hcost' hdiv_pow hL'cb hops_eq ⊢
    rw [hops_eq]
    calc (rebuildGeneralEpochWithCost hm S).2
        ≤ (E' / B' + 2) * (2 * genPartC m * B' ^ (m - 1) * L' ^ 3) := hcost'
      _ = 2 * genPartC m * ((E' / B' + 2) * B' ^ (m - 1)) * L' ^ 3 := by ring
      _ ≤ 2 * genPartC m * (8 * 2 ^ (m - 1) * B ^ (m - 1) * genLim E) * (8 * L ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hdiv_pow) hL'cb
      _ = genPotUnit m * B ^ (m - 1) * L ^ 3 * genLim E := by unfold genPotUnit; ring

end GeneralMultiMachineDynamic

end Papers.arxiv_2203_14310
