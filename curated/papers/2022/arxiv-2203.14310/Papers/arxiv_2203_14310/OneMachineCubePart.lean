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

public import Papers.arxiv_2203_14310.OneMachineBufferDP
public import Papers.arxiv_2203_14310.OneMachineSqrtQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cube-Root Arithmetic & Per-Part Structure for 1-Machine `O(n^{1/3} log³ n)` DIS (§2.3–2.4)

This module provides the integer cube-root arithmetic (`natCubeRoot`), epoch parameters
(`cubeR`, `cubeB`, `cubeLim`, `cubeLog`), and per-part structure `CubePart` combining
`DecGreedyTree` with a bounded buffer (`< R`) and §2.4 `SwitchOracle`, supporting `buildWithCost`,
`insertWithCost` (with amortized buffer flush), and `deleteWithCost`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

/-! ### Exact Integer Cube Root & Epoch Parameters -/

section CubeRootArithmetic

/-- Binary-search helper for `⌊n^{1/3}⌋`. -/
@[expose] def natCubeRootAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if mid ^ 3 ≤ n then natCubeRootAux n fuel mid hi
      else natCubeRootAux n fuel lo (mid - 1)

/-- Exact integer cube root `⌊n^{1/3}⌋`. -/
@[expose] def natCubeRoot (n : ℕ) : ℕ :=
  natCubeRootAux n (Nat.log 2 n + 2) 0 n

private theorem natCubeRootAux_spec (n : ℕ) :
    ∀ fuel lo hi, lo ≤ hi → hi - lo < 2 ^ fuel → lo ^ 3 ≤ n → n < (hi + 1) ^ 3 →
      (natCubeRootAux n fuel lo hi) ^ 3 ≤ n ∧ n < (natCubeRootAux n fuel lo hi + 1) ^ 3 := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hspan hlo hhi
    have heq : lo = hi := by simp at hspan; omega
    subst heq; exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    intro lo hi hle hspan hlo hhi
    simp only [natCubeRootAux]
    split_ifs with hge hmid
    · have heq : lo = hi := by omega
      subst heq; exact ⟨hlo, hhi⟩
    · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      exact ih ((lo + hi + 1) / 2) hi (by omega) (by omega) hmid hhi
    · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      have hlt : n < ((lo + hi + 1) / 2) ^ 3 := lt_of_not_ge hmid
      have hsucc : (lo + hi + 1) / 2 - 1 + 1 = (lo + hi + 1) / 2 := by omega
      exact ih lo ((lo + hi + 1) / 2 - 1) (by omega) (by omega) hlo (by rwa [hsucc])

theorem natCubeRoot_pow_le (n : ℕ) : (natCubeRoot n) ^ 3 ≤ n := by
  have hspan : n - 0 < 2 ^ (Nat.log 2 n + 2) := by
    have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 n + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hhi : n < (n + 1) ^ 3 := by
    have h : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    omega
  exact (natCubeRootAux_spec n (Nat.log 2 n + 2) 0 n (Nat.zero_le n) hspan (by simp) hhi).1

theorem lt_succ_natCubeRoot_pow (n : ℕ) : n < (natCubeRoot n + 1) ^ 3 := by
  have hspan : n - 0 < 2 ^ (Nat.log 2 n + 2) := by
    have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 n + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hhi : n < (n + 1) ^ 3 := by
    have h : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    omega
  exact (natCubeRootAux_spec n (Nat.log 2 n + 2) 0 n (Nat.zero_le n) hspan (by simp) hhi).2

theorem natCubeRoot_mono {a b : ℕ} (hab : a ≤ b) : natCubeRoot a ≤ natCubeRoot b := by
  by_contra hgt
  have h1 : natCubeRoot b + 1 ≤ natCubeRoot a := by omega
  have h2 : (natCubeRoot b + 1) ^ 3 ≤ (natCubeRoot a) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 := natCubeRoot_pow_le a
  have h4 := lt_succ_natCubeRoot_pow b
  omega

theorem one_le_natCubeRoot {n : ℕ} (hn : 1 ≤ n) : 1 ≤ natCubeRoot n := by
  by_contra h
  have h0 : natCubeRoot n = 0 := by omega
  have hlt := lt_succ_natCubeRoot_pow n
  rw [h0] at hlt
  omega

theorem natCubeRoot_two_mul_le (n : ℕ) : natCubeRoot (2 * n + 1) ≤ 2 * (natCubeRoot n + 1) := by
  by_contra hgt
  have h1 : 2 * (natCubeRoot n + 1) ≤ natCubeRoot (2 * n + 1) := by omega
  have h2 : (2 * (natCubeRoot n + 1)) ^ 3 ≤ (natCubeRoot (2 * n + 1)) ^ 3 :=
    Nat.pow_le_pow_left h1 3
  have h3 : (2 * (natCubeRoot n + 1)) ^ 3 = 8 * (natCubeRoot n + 1) ^ 3 := by ring
  have h4 := natCubeRoot_pow_le (2 * n + 1)
  have h5 := lt_succ_natCubeRoot_pow n
  omega

/-- Epoch buffer threshold / part-count scale `R(E) = ⌊E^{1/3}⌋ + 1`. -/
@[expose] def cubeR (E : ℕ) : ℕ := natCubeRoot E + 1

/-- Epoch block-size target `B(E) = R(E)² ≈ E^{2/3}`. -/
@[expose] def cubeB (E : ℕ) : ℕ := cubeR E * cubeR E

/-- Epoch operation budget `min(B(E), max(1, E / 2))`. -/
@[expose] def cubeLim (E : ℕ) : ℕ := min (cubeB E) (max 1 (E / 2))

/-- Formula for `cubeLim`. -/
theorem cubeLim_eq (E : ℕ) : cubeLim E = min (cubeB E) (max 1 (E / 2)) := rfl

/-- Uniform epoch log bound `log₂(32 E + 16) + 1`. -/
@[expose] def cubeLog (E : ℕ) : ℕ := Nat.log 2 (32 * E + 16) + 1

theorem two_le_cubeR {E : ℕ} (hE : 1 ≤ E) : 2 ≤ cubeR E := by
  unfold cubeR; have := one_le_natCubeRoot hE; omega

theorem four_le_cubeB {E : ℕ} (hE : 1 ≤ E) : 4 ≤ cubeB E := by
  unfold cubeB; have := two_le_cubeR hE; nlinarith

theorem lt_cubeR_mul_cubeB (E : ℕ) : E < cubeR E * cubeB E := by
  have hcube : (cubeR E) ^ 3 = cubeR E * cubeB E := by unfold cubeB; ring
  rw [← hcube]
  exact lt_succ_natCubeRoot_pow E

theorem cubeR_le_cubeB {E : ℕ} (hE : 1 ≤ E) : cubeR E ≤ cubeB E := by
  unfold cubeB; have := two_le_cubeR hE; nlinarith

theorem cubeB_le_four_mul {E : ℕ} (hE : 1 ≤ E) : cubeB E ≤ 4 * E := by
  have hr1 : 1 ≤ natCubeRoot E := one_le_natCubeRoot hE
  have hrpow : (natCubeRoot E) ^ 3 ≤ E := natCubeRoot_pow_le E
  have hsq : (natCubeRoot E + 1) * (natCubeRoot E + 1) ≤ 4 * (natCubeRoot E) ^ 3 := by
    have h1 : natCubeRoot E + 1 ≤ 2 * natCubeRoot E := by omega
    have h2 : (natCubeRoot E + 1) * (natCubeRoot E + 1) ≤
        (2 * natCubeRoot E) * (2 * natCubeRoot E) := Nat.mul_le_mul h1 h1
    have h3 : (2 * natCubeRoot E) * (2 * natCubeRoot E) = 4 * (natCubeRoot E * natCubeRoot E) := by
      ring
    have h4 : natCubeRoot E * natCubeRoot E ≤ (natCubeRoot E) ^ 3 := by
      have : (natCubeRoot E) ^ 3 = natCubeRoot E * natCubeRoot E * natCubeRoot E := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
    nlinarith only [h2, h3, h4]
  unfold cubeB cubeR
  omega

theorem one_le_cubeLim {E : ℕ} (hE : 1 ≤ E) : 1 ≤ cubeLim E := by
  unfold cubeLim; have := four_le_cubeB hE; omega

theorem le_three_mul_cubeR_mul_cubeLim {E : ℕ} (hE : 1 ≤ E) :
    E ≤ 3 * cubeR E * cubeLim E := by
  unfold cubeLim
  by_cases h : cubeB E ≤ max 1 (E / 2)
  · rw [min_eq_left h]
    have hlt := lt_cubeR_mul_cubeB E
    nlinarith only [hlt]
  · rw [min_eq_right (le_of_not_ge h)]
    have hR := two_le_cubeR hE
    have hE3 : E ≤ 3 * max 1 (E / 2) := by omega
    nlinarith only [hR, hE3]

theorem five_le_cubeLog {E : ℕ} (hE : 1 ≤ E) : 5 ≤ cubeLog E := by
  unfold cubeLog
  have h1 : 2 ^ 4 ≤ 32 * E + 16 := by omega
  have h2 : 4 ≤ Nat.log 2 (32 * E + 16) := Nat.le_log_of_pow_le (by omega) h1
  omega

theorem cubeLog_le_seven_mul {E s : ℕ} (hE : E ≤ 2 * s + 1) :
    cubeLog E ≤ 7 * (Nat.log 2 (s + 2) + 1) := by
  unfold cubeLog
  have h1 : 32 * E + 16 ≤ 64 * (s + 2) := by omega
  have h2 : s + 2 < 2 ^ (Nat.log 2 (s + 2) + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (s + 2)
  have h3 : 64 * (s + 2) < 2 ^ (Nat.log 2 (s + 2) + 7) := by
    have : 2 ^ (Nat.log 2 (s + 2) + 7) = 64 * 2 ^ (Nat.log 2 (s + 2) + 1) := by
      rw [show Nat.log 2 (s + 2) + 7 = (Nat.log 2 (s + 2) + 1) + 6 from by omega, pow_add]
      ring
    omega
  have h4 : Nat.log 2 (32 * E + 16) ≤ Nat.log 2 (s + 2) + 6 :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt h1 h3))
  omega

theorem cubeLog_next_le_two_mul {E E' : ℕ} (hE : 1 ≤ E) (hE' : E' ≤ 3 * E) :
    cubeLog E' ≤ 2 * cubeLog E := by
  unfold cubeLog
  have h5 := five_le_cubeLog hE
  unfold cubeLog at h5
  have h1 : 32 * E' + 16 ≤ 4 * (32 * E + 16) := by omega
  have h2 : 32 * E + 16 < 2 ^ (Nat.log 2 (32 * E + 16) + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have h3 : 4 * (32 * E + 16) < 2 ^ (Nat.log 2 (32 * E + 16) + 3) := by
    have : 2 ^ (Nat.log 2 (32 * E + 16) + 3) = 4 * 2 ^ (Nat.log 2 (32 * E + 16) + 1) := by
      rw [show Nat.log 2 (32 * E + 16) + 3 = (Nat.log 2 (32 * E + 16) + 1) + 2 from by omega,
        pow_add]
      ring
    omega
  have h4 : Nat.log 2 (32 * E' + 16) ≤ Nat.log 2 (32 * E + 16) + 2 :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt h1 h3))
  omega

theorem cubeR_le_three_mul {E s : ℕ} (hE : E ≤ 2 * s + 1) :
    cubeR E ≤ 3 * (natCubeRoot s + 1) := by
  unfold cubeR
  have h1 : natCubeRoot E ≤ natCubeRoot (2 * s + 1) := natCubeRoot_mono hE
  have h2 := natCubeRoot_two_mul_le s
  omega

end CubeRootArithmetic

/-! ### `CubePart`: Per-Part Decremental Tree + Buffer + `SwitchOracle` -/

section CubePartSection

variable {α : Type} [LinearOrder α]

/-- Boolean check whether `I` is internal with respect to upper separator `upper`. -/
@[expose] def isInternalFlag (upper : Option (StartOrd α)) (I : Interval α) : Bool :=
  match upper with
  | none => true
  | some s => decide (I.finish < s.val.start)

/-- `isInternalFlag none I = true`. -/
theorem isInternalFlag_none (I : Interval α) : isInternalFlag none I = true := rfl

/-- `isInternalFlag (some s) I = decide (I.finish < s.val.start)`. -/
theorem isInternalFlag_some (s : StartOrd α) (I : Interval α) :
    isInternalFlag (some s) I = decide (I.finish < s.val.start) := rfl

private theorem internalOfUpper_insert_of_flag_true {upper : Option (StartOrd α)} {I : Interval α}
    (items : Finset (Interval α)) (h : isInternalFlag upper I = true) :
    internalOfUpper upper (insert I items) = insert I (internalOfUpper upper items) := by
  cases upper with
  | none => rfl
  | some s =>
    simp only [isInternalFlag, decide_eq_true_eq] at h
    simp [internalOfUpper_some, Finset.filter_insert, h]

private theorem internalOfUpper_insert_of_flag_false {upper : Option (StartOrd α)} {I : Interval α}
    (items : Finset (Interval α)) (h : isInternalFlag upper I = false) :
    internalOfUpper upper (insert I items) = internalOfUpper upper items := by
  cases upper with
  | none => simp [isInternalFlag] at h
  | some s =>
    simp only [isInternalFlag, decide_eq_false_iff_not] at h
    simp [internalOfUpper_some, Finset.filter_insert, h]

end CubePartSection

/-- Per-part structure for the `O(n^{1/3} log³ n)` algorithm: decremental greedy tree on `decSet`,
bounded insertion buffer `buf` (`|buf| < R`), external intervals `extSet`, and §2.4 `SwitchOracle`.
-/
structure CubePart (α : Type) [LinearOrder α] where
  /-- Decremental internal set `D_j`. -/
  decSet : Finset (Interval α)
  /-- Buffer of recently inserted internal intervals `B_j`. -/
  buf : Finset (Interval α)
  /-- External intervals in part `j` (stored for exact epoch reconstruction). -/
  extSet : Finset (Interval α)
  /-- Decremental greedy Euler-tour tree for `decSet`. -/
  dec : DecGreedyTree α
  /-- §2.4 switching oracle & buffer DP for `(decSet, buf)`. -/
  oracle : SwitchOracle α

section CubePartSection

variable {α : Type} [LinearOrder α]

/-- Representation invariant for a `CubePart`. -/
@[expose] def CubePart.Rep (upper : Option (StartOrd α)) (R B : ℕ)
    (items : Finset (Interval α)) (p : CubePart α) : Prop :=
  p.decSet ∪ p.buf = internalOfUpper upper items ∧
  p.decSet ∪ p.buf ∪ p.extSet = items ∧
  Disjoint p.decSet p.buf ∧
  p.dec.Rep p.decSet ∧
  p.oracle.Rep p.decSet p.buf ∧
  p.buf.card < R ∧
  p.dec.active.initN ≤ 3 * B

/-- Build a fresh `CubePart` with empty buffer from `items` and upper separator `upper`. -/
@[expose] noncomputable def CubePart.buildWithCost (upper : Option (StartOrd α))
    (items : Finset (Interval α)) : CubePart α × ℕ :=
  let intSet := internalOfUpper upper items
  let extSet := items \ intSet
  let dRes := DecGreedyTree.buildWithCost intSet
  let oRes := buildSwitchOracleWithCost ∅ dRes.1.ett
  (⟨intSet, ∅, extSet, dRes.1, oRes.1⟩, dRes.2 + oRes.2)

/-- Specification and `O((|items| + 1) * log² (|items| + 4))` build cost for
`CubePart.buildWithCost`. -/
theorem CubePart.buildWithCost_spec (upper : Option (StartOrd α)) {R B : ℕ}
    (hR : 1 ≤ R) {items : Finset (Interval α)} (hd : DistinctEndpoints items)
    (hsz : items.card ≤ 3 * B) :
    let res := CubePart.buildWithCost upper items
    res.1.Rep upper R B items ∧
    res.1.buf = ∅ ∧
    res.1.decSet ⊆ items ∧
    res.2 ≤ 3100 * (items.card + 1) * (Nat.log 2 (2 * items.card + 4) + 1) ^ 2 + 2 := by
  set intSet := internalOfUpper upper items
  have hint_sub : intSet ⊆ items := by
    unfold intSet
    cases upper with
    | none => rw [internalOfUpper_none]
    | some s => rw [internalOfUpper_some]; exact Finset.filter_subset _ _
  have hint_card : intSet.card ≤ items.card := Finset.card_le_card hint_sub
  have hd_spec := DecGreedyTree.buildWithCost_spec (hd.subset hint_sub)
  rcases hd_def : DecGreedyTree.buildWithCost intSet with ⟨decSt, cDec⟩
  dsimp only at hd_spec; rw [hd_def] at hd_spec; dsimp only at hd_spec
  obtain ⟨hdec_rep, hinitN, hcDec⟩ := hd_spec
  have ho_spec := buildSwitchOracleWithCost_spec (B := ∅) hdec_rep.2.1
  have ho_c : (buildSwitchOracleWithCost ∅ decSt.ett).2 = 2 :=
    buildSwitchOracleWithCost_empty decSt.ett
  rcases ho_def : buildSwitchOracleWithCost ∅ decSt.ett with ⟨orc, cOrc⟩
  dsimp only at ho_spec; rw [ho_def] at ho_spec ho_c; dsimp only at ho_spec ho_c
  have hres_eq : CubePart.buildWithCost upper items =
      (⟨intSet, ∅, items \ intSet, decSt, orc⟩, cDec + cOrc) := by
    simp only [CubePart.buildWithCost, intSet, hd_def, ho_def]
  dsimp only; rw [hres_eq]; dsimp only [CubePart.Rep]
  refine ⟨⟨Finset.union_empty _, ?_, Finset.disjoint_empty_right _, hdec_rep, ho_spec.1,
    by simp; omega, by omega⟩, rfl, hint_sub, ?_⟩
  · rw [Finset.union_empty, Finset.union_sdiff_of_subset hint_sub]
  · have hlog : Nat.log 2 (2 * intSet.card + 4) + 1 ≤ Nat.log 2 (2 * items.card + 4) + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hsq : (Nat.log 2 (2 * intSet.card + 4) + 1) ^ 2 ≤
        (Nat.log 2 (2 * items.card + 4) + 1) ^ 2 := Nat.pow_le_pow_left hlog 2
    have h1 := Nat.mul_le_mul
      (Nat.mul_le_mul_left 3100 (show intSet.card + 1 ≤ items.card + 1 by omega)) hsq
    omega

/-- Inactive-interval count never increases under deletion (`D.erase I`). -/
private theorem inactive_card_erase_le (D : Finset (Interval α)) (I : Interval α) :
    (D.erase I).card - (activeSet (D.erase I)).card ≤ D.card - (activeSet D).card := by
  by_cases hI : I ∈ D
  · have hDer : (D.erase I).card + 1 = D.card := Finset.card_erase_add_one hI
    have hsub : (activeSet D).erase I ⊆ activeSet (D.erase I) := fun K hK =>
      activeSet_subset_erase (Finset.mem_of_mem_erase hK) (Finset.mem_erase.mp hK).1
    have hcard_a : ((activeSet D).erase I).card ≤ (activeSet (D.erase I)).card :=
      Finset.card_le_card hsub
    have hAer : (activeSet D).card ≤ ((activeSet D).erase I).card + 1 := by
      by_cases hIa : I ∈ activeSet D
      · rw [Finset.card_erase_add_one hIa]
      · rw [Finset.erase_eq_of_notMem hIa]; omega
    omega
  · rw [Finset.erase_eq_of_notMem hI]

/-- Per-part potential term for epoch scale `E`. -/
@[expose] def partPot (E : ℕ) (p : CubePart α) : ℕ :=
  30000 * cubeR E * (cubeLog E) ^ 2 * p.buf.card +
    3200 * (cubeLog E) ^ 2 * (p.decSet.card - (activeSet p.decSet).card)

/-- Explicit formula for `partPot E p`. -/
theorem partPot_eq (E : ℕ) (p : CubePart α) :
    partPot E p =
      30000 * cubeR E * (cubeLog E) ^ 2 * p.buf.card +
        3200 * (cubeLog E) ^ 2 * (p.decSet.card - (activeSet p.decSet).card) := rfl

/-- `partPot` of a freshly built empty `CubePart` is `0`. -/
theorem partPot_buildWithCost_empty (E : ℕ) (upper : Option (StartOrd α)) :
    partPot E (CubePart.buildWithCost upper (∅ : Finset (Interval α))).1 = 0 := by
  unfold partPot CubePart.buildWithCost
  cases upper <;> simp [internalOfUpper_none, internalOfUpper_some, activeSet_empty]

/-- Local insert of interval `I` into `CubePart` `p` (under upper separator `upper` and buffer
threshold `R`): if internal and new, appends to `buf`, flushing into a fresh `DecGreedyTree` if
`|buf'| ≥ R`, else rebuilding `SwitchOracle`. -/
@[expose] noncomputable def CubePart.insertWithCost (upper : Option (StartOrd α)) (R : ℕ)
    (I : Interval α) (p : CubePart α) : CubePart α × ℕ :=
  if isInternalFlag upper I then
    if I ∈ p.decSet ∨ I ∈ p.buf then (p, 1)
    else
      let buf' := insert I p.buf
      if R ≤ buf'.card then
        let allInt := p.decSet ∪ buf'
        let dRes := DecGreedyTree.buildWithCost allInt
        let oRes := buildSwitchOracleWithCost ∅ dRes.1.ett
        (⟨allInt, ∅, p.extSet, dRes.1, oRes.1⟩, dRes.2 + oRes.2)
      else
        let oRes := buildSwitchOracleWithCost buf' p.dec.ett
        (⟨p.decSet, buf', p.extSet, p.dec, oRes.1⟩, oRes.2)
  else
    (⟨p.decSet, p.buf, insert I p.extSet, p.dec, p.oracle⟩, 1)

/-- Exact specification and amortized potential bound for `CubePart.insertWithCost`. -/
theorem CubePart.insertWithCost_spec (upper : Option (StartOrd α)) {E : ℕ} (hE : 1 ≤ E)
    {items : Finset (Interval α)} {p : CubePart α}
    (hp : p.Rep upper (cubeR E) (cubeB E) items) (I : Interval α)
    (hd' : DistinctEndpoints (insert I items))
    (hsz' : (insert I items).card ≤ 3 * cubeB E) :
    let res := p.insertWithCost upper (cubeR E) I
    res.1.Rep upper (cubeR E) (cubeB E) (insert I items) ∧
    res.2 + partPot E res.1 ≤
      40000 * cubeR E * (cubeLog E) ^ 3 + partPot E p := by
  obtain ⟨hint_eq, hall_eq, hdisj, hdec_rep, hor_rep, hbuf_lt, hinitN⟩ := hp
  set R := cubeR E
  set B := cubeB E
  set L := cubeLog E
  have hR2 : 2 ≤ R := two_le_cubeR hE
  have hB4 : 4 ≤ B := four_le_cubeB hE
  have hB_le : B ≤ 4 * E := cubeB_le_four_mul hE
  have hL5 : 5 ≤ L := five_le_cubeLog hE
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL5]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL5, hLsq]
  have hRL : R ≤ 4 * E := (cubeR_le_cubeB hE).trans hB_le
  unfold CubePart.insertWithCost
  dsimp only
  cases hflag : isInternalFlag upper I with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hint' := internalOfUpper_insert_of_flag_false items hflag
    refine ⟨⟨hint_eq.trans hint'.symm, ?_, hdisj, hdec_rep, hor_rep, hbuf_lt, hinitN⟩, ?_⟩
    · rw [← hall_eq]; ext x; simp only [Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h => match h with
          | Or.inl h1 => Or.inr (Or.inl h1)
          | Or.inr (Or.inl h2) => Or.inl h2
          | Or.inr (Or.inr h3) => Or.inr (Or.inr h3),
        fun h => match h with
          | Or.inl h1 => Or.inr (Or.inl h1)
          | Or.inr (Or.inl h2) => Or.inl h2
          | Or.inr (Or.inr h3) => Or.inr (Or.inr h3)⟩
    · unfold partPot; dsimp only; nlinarith only [hR2, hL5, hLsq, hLcu]
  | true =>
    simp only [↓reduceIte]
    have hint' := internalOfUpper_insert_of_flag_true items hflag
    by_cases hmem : I ∈ p.decSet ∨ I ∈ p.buf
    · simp only [hmem, ↓reduceIte]
      have hI_int : I ∈ internalOfUpper upper items := by
        rw [← hint_eq]; exact Finset.mem_union.mpr hmem
      have hins_eq : insert I (internalOfUpper upper items) = internalOfUpper upper items :=
        Finset.insert_eq_of_mem hI_int
      have hI_items : I ∈ items := by
        rw [← hall_eq]; exact Finset.mem_union_left _ (Finset.mem_union.mpr hmem)
      have hall' : insert I items = items := Finset.insert_eq_of_mem hI_items
      refine ⟨⟨by rw [hint', hins_eq, hint_eq], by rw [hall', hall_eq], hdisj, hdec_rep, hor_rep,
        hbuf_lt, hinitN⟩, by nlinarith only [hR2, hL5, hLsq, hLcu]⟩
    · simp only [hmem, ↓reduceIte]
      push Not at hmem
      set buf' := insert I p.buf
      have hbuf'_card : buf'.card = p.buf.card + 1 := Finset.card_insert_of_notMem hmem.2
      have hdisj' : Disjoint p.decSet buf' :=
        Finset.disjoint_insert_right.mpr ⟨hmem.1, hdisj⟩
      have hunion' : p.decSet ∪ buf' = internalOfUpper upper (insert I items) := by
        rw [hint', ← hint_eq]; ext x; simp only [buf', Finset.mem_union, Finset.mem_insert]
        exact ⟨fun h => match h with
            | Or.inl h1 => Or.inr (Or.inl h1)
            | Or.inr (Or.inl h2) => Or.inl h2
            | Or.inr (Or.inr h3) => Or.inr (Or.inr h3),
          fun h => match h with
            | Or.inl h1 => Or.inr (Or.inl h1)
            | Or.inr (Or.inl h2) => Or.inl h2
            | Or.inr (Or.inr h3) => Or.inr (Or.inr h3)⟩
      have hall' : p.decSet ∪ buf' ∪ p.extSet = insert I items := by
        rw [← hall_eq]; ext x; simp only [buf', Finset.mem_union, Finset.mem_insert]
        exact ⟨fun h => match h with
            | Or.inl (Or.inl h1) => Or.inr (Or.inl (Or.inl h1))
            | Or.inl (Or.inr (Or.inl h2)) => Or.inl h2
            | Or.inl (Or.inr (Or.inr h3)) => Or.inr (Or.inl (Or.inr h3))
            | Or.inr h4 => Or.inr (Or.inr h4),
          fun h => match h with
            | Or.inl h1 => Or.inl (Or.inr (Or.inl h1))
            | Or.inr (Or.inl (Or.inl h2)) => Or.inl (Or.inl h2)
            | Or.inr (Or.inl (Or.inr h3)) => Or.inl (Or.inr (Or.inr h3))
            | Or.inr (Or.inr h4) => Or.inr h4⟩
      by_cases hflush : R ≤ buf'.card
      · simp only [hflush, ↓reduceIte]
        set allInt := p.decSet ∪ buf'
        have hallInt_sub : allInt ⊆ insert I items := by
          rw [← hall']; exact Finset.subset_union_left
        have hallInt_card : allInt.card ≤ 3 * B := (Finset.card_le_card hallInt_sub).trans hsz'
        have hd_spec := DecGreedyTree.buildWithCost_spec (hd'.subset hallInt_sub)
        rcases hd_def : DecGreedyTree.buildWithCost allInt with ⟨dec', cDec⟩
        dsimp only at hd_spec; rw [hd_def] at hd_spec; dsimp only at hd_spec
        obtain ⟨hdec'_rep, hinitN', hcDec⟩ := hd_spec
        have ho_spec := buildSwitchOracleWithCost_spec (B := ∅) hdec'_rep.2.1
        have ho_c : (buildSwitchOracleWithCost ∅ dec'.ett).2 = 2 :=
          buildSwitchOracleWithCost_empty dec'.ett
        rcases ho_def : buildSwitchOracleWithCost ∅ dec'.ett with ⟨orc', cOrc⟩
        dsimp only at ho_spec; rw [ho_def] at ho_spec ho_c; dsimp only at ho_spec ho_c
        dsimp only [CubePart.Rep]
        refine ⟨⟨Finset.union_empty _ |>.trans hunion',
          by rw [Finset.union_empty]; exact hall', Finset.disjoint_empty_right _,
          hdec'_rep, ho_spec.1, by simp; omega, by omega⟩, ?_⟩
        have hlog_all : Nat.log 2 (2 * allInt.card + 4) + 1 ≤ L := by
          have : 2 * allInt.card + 4 ≤ 32 * E + 16 := by omega
          exact Nat.add_le_add_right (Nat.log_mono_right this) 1
        have hsq_all : (Nat.log 2 (2 * allInt.card + 4) + 1) ^ 2 ≤ L ^ 2 :=
          Nat.pow_le_pow_left hlog_all 2
        have hall_le_4R2 : allInt.card + 1 ≤ 4 * (R * R) := by
          change allInt.card ≤ 3 * (R * R) at hallInt_card
          nlinarith only [hallInt_card, hR2]
        have hcDec' : cDec ≤ 12400 * (R * R) * L ^ 2 := by
          have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 3100 hall_le_4R2) hsq_all
          nlinarith only [hcDec, h1]
        have hnew_pot : partPot E ⟨allInt, ∅, p.extSet, dec', orc'⟩ ≤
            9600 * (R * R) * L ^ 2 := by
          unfold partPot
          simp only [Finset.card_empty, mul_zero, zero_add]
          have hle1 : allInt.card - (activeSet allInt).card ≤ 3 * (R * R) := by
            change allInt.card ≤ 3 * (R * R) at hallInt_card; omega
          have h1 := Nat.mul_le_mul_left (3200 * L ^ 2) hle1
          calc 3200 * L ^ 2 * (allInt.card - (activeSet allInt).card)
              ≤ 3200 * L ^ 2 * (3 * (R * R)) := h1
            _ = 9600 * (R * R) * L ^ 2 := by ring
        have hbuf_eq : p.buf.card + 1 = R := by omega
        have hold_pot : 30000 * R * L ^ 2 * p.buf.card + 30000 * R * L ^ 2 =
            30000 * (R * R) * L ^ 2 := by
          calc 30000 * R * L ^ 2 * p.buf.card + 30000 * R * L ^ 2
              = 30000 * R * L ^ 2 * (p.buf.card + 1) := by ring
            _ = 30000 * R * L ^ 2 * R := by rw [hbuf_eq]
            _ = 30000 * (R * R) * L ^ 2 := by ring
        have hR2L2 : 1 ≤ (R * R) * L ^ 2 := by nlinarith only [hR2, hL5, hLsq]
        have hRL3 : 30000 * R * L ^ 2 ≤ 40000 * R * L ^ 3 := by
          have := Nat.mul_le_mul_left (30000 * R) hLcu; nlinarith only [this]
        have hpot_ge : 30000 * R * L ^ 2 * p.buf.card ≤ partPot E p := Nat.le_add_right _ _
        nlinarith only [hcDec', ho_c, hnew_pot, hold_pot, hR2L2, hRL3, hpot_ge]
      · simp only [hflush, ↓reduceIte]
        have ho_spec := buildSwitchOracleWithCost_spec (B := buf') hdec_rep.2.1
        rcases ho_def : buildSwitchOracleWithCost buf' p.dec.ett with ⟨orc', cOrc⟩
        dsimp only at ho_spec; rw [ho_def] at ho_spec; dsimp only at ho_spec
        dsimp only
        refine ⟨⟨hunion', hall', hdisj', hdec_rep, ho_spec.1,
          by dsimp only; omega, hinitN⟩, ?_⟩
        have hnid_le : p.dec.ett.tour.nextId ≤ 2 * p.dec.active.initN := by
          have := hdec_rep.2.2; omega
        have hlog_o : Nat.log 2 (p.dec.ett.tour.nextId + 2 * buf'.card + 4) + 1 ≤ L := by
          have : p.dec.ett.tour.nextId + 2 * buf'.card + 4 ≤ 32 * E + 16 := by omega
          exact Nat.add_le_add_right (Nat.log_mono_right this) 1
        have hcu_o : (Nat.log 2 (p.dec.ett.tour.nextId + 2 * buf'.card + 4) + 1) ^ 3 ≤ L ^ 3 :=
          Nat.pow_le_pow_left hlog_o 3
        have hcOrc' : cOrc ≤ 840 * R * L ^ 3 := by
          have h1 : buf'.card + 1 ≤ 2 * R := by omega
          have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 420 h1) hcu_o
          calc cOrc ≤ 420 * (buf'.card + 1) *
                (Nat.log 2 (p.dec.ett.tour.nextId + 2 * buf'.card + 4) + 1) ^ 3 := ho_spec.2
            _ ≤ 420 * (2 * R) * L ^ 3 := h2
            _ = 840 * R * L ^ 3 := by ring
        have hpot_diff : partPot E ⟨p.decSet, buf', p.extSet, p.dec, orc'⟩ =
            partPot E p + 30000 * R * L ^ 2 := by
          unfold partPot; dsimp only [R, L]; rw [hbuf'_card]; ring
        have hRL3 : 30000 * R * L ^ 2 ≤ 30000 * R * L ^ 3 :=
          Nat.mul_le_mul_left (30000 * R) hLcu
        nlinarith only [hcOrc', hpot_diff, hRL3]

/-- Local delete of interval `I` from `CubePart` `p`: erases from `buf` or `decSet` (rebuilding
`SwitchOracle`) or from `extSet`. -/
@[expose] def CubePart.deleteWithCost (I : Interval α) (p : CubePart α) : CubePart α × ℕ :=
  if I ∈ p.buf then
    let buf' := p.buf.erase I
    let oRes := buildSwitchOracleWithCost buf' p.dec.ett
    (⟨p.decSet, buf', p.extSet.erase I, p.dec, oRes.1⟩, oRes.2)
  else if I ∈ p.decSet then
    let dRes := p.dec.deleteWithCost I
    let oRes := buildSwitchOracleWithCost p.buf dRes.1.ett
    (⟨p.decSet.erase I, p.buf, p.extSet.erase I, dRes.1, oRes.1⟩, dRes.2 + oRes.2)
  else
    (⟨p.decSet, p.buf, p.extSet.erase I, p.dec, p.oracle⟩, 1)

/-- Exact specification and amortized potential bound for `CubePart.deleteWithCost`. -/
theorem CubePart.deleteWithCost_spec (upper : Option (StartOrd α)) {E : ℕ} (hE : 1 ≤ E)
    {items : Finset (Interval α)} (hd : DistinctEndpoints items) {p : CubePart α}
    (hp : p.Rep upper (cubeR E) (cubeB E) items) (I : Interval α) :
    let res := p.deleteWithCost I
    res.1.Rep upper (cubeR E) (cubeB E) (items.erase I) ∧
    res.2 + partPot E res.1 ≤
      8000 * cubeR E * (cubeLog E) ^ 3 + partPot E p := by
  obtain ⟨hint_eq, hall_eq, hdisj, hdec_rep, hor_rep, hbuf_lt, hinitN⟩ := hp
  set R := cubeR E
  set B := cubeB E
  set L := cubeLog E
  have hR2 : 2 ≤ R := two_le_cubeR hE
  have hB4 : 4 ≤ B := four_le_cubeB hE
  have hB_le : B ≤ 4 * E := cubeB_le_four_mul hE
  have hL5 : 5 ≤ L := five_le_cubeLog hE
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL5]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL5, hLsq]
  have hRL : R ≤ 4 * E := (cubeR_le_cubeB hE).trans hB_le
  have hint_er : internalOfUpper upper (items.erase I) = (internalOfUpper upper items).erase I := by
    cases upper with
    | none => rfl
    | some s =>
      ext x; simp only [internalOfUpper_some, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  unfold CubePart.deleteWithCost
  split_ifs with hIbuf hIdec
  · have hInotDec : I ∉ p.decSet := Finset.disjoint_right.mp hdisj hIbuf
    have ho_spec := buildSwitchOracleWithCost_spec (B := p.buf.erase I) hdec_rep.2.1
    rcases ho_def : buildSwitchOracleWithCost (p.buf.erase I) p.dec.ett with ⟨orc', cOrc⟩
    dsimp only at ho_spec; rw [ho_def] at ho_spec; dsimp only at ho_spec
    have hunion' : p.decSet ∪ p.buf.erase I = internalOfUpper upper (items.erase I) := by
      rw [hint_er, ← hint_eq]; ext x; simp only [Finset.mem_union, Finset.mem_erase]
      exact ⟨fun h => match h with
          | Or.inl h1 => ⟨fun heq => hInotDec (heq ▸ h1), Or.inl h1⟩
          | Or.inr ⟨hne, h2⟩ => ⟨hne, Or.inr h2⟩,
        fun ⟨hne, h⟩ => match h with
          | Or.inl h1 => Or.inl h1
          | Or.inr h2 => Or.inr ⟨hne, h2⟩⟩
    have hall' : p.decSet ∪ p.buf.erase I ∪ p.extSet.erase I = items.erase I := by
      rw [← hall_eq]; ext x; simp only [Finset.mem_union, Finset.mem_erase]
      exact ⟨fun h => match h with
          | Or.inl (Or.inl h1) => ⟨fun heq => hInotDec (heq ▸ h1), Or.inl (Or.inl h1)⟩
          | Or.inl (Or.inr ⟨hne, h2⟩) => ⟨hne, Or.inl (Or.inr h2)⟩
          | Or.inr ⟨hne, h3⟩ => ⟨hne, Or.inr h3⟩,
        fun ⟨hne, h⟩ => match h with
          | Or.inl (Or.inl h1) => Or.inl (Or.inl h1)
          | Or.inl (Or.inr h2) => Or.inl (Or.inr ⟨hne, h2⟩)
          | Or.inr h3 => Or.inr ⟨hne, h3⟩⟩
    dsimp only; rw [ho_def]; dsimp only [CubePart.Rep]
    refine ⟨⟨hunion', hall', Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisj,
      hdec_rep, ho_spec.1, lt_of_le_of_lt Finset.card_erase_le hbuf_lt, hinitN⟩, ?_⟩
    have hnid_le : p.dec.ett.tour.nextId ≤ 2 * p.dec.active.initN := by
      have := hdec_rep.2.2; omega
    have hlog_o : Nat.log 2 (p.dec.ett.tour.nextId + 2 * (p.buf.erase I).card + 4) + 1 ≤ L := by
      have h1 : (p.buf.erase I).card ≤ p.buf.card := Finset.card_erase_le
      have : p.dec.ett.tour.nextId + 2 * (p.buf.erase I).card + 4 ≤ 32 * E + 16 := by omega
      exact Nat.add_le_add_right (Nat.log_mono_right this) 1
    have hcu_o : (Nat.log 2 (p.dec.ett.tour.nextId + 2 * (p.buf.erase I).card + 4) + 1) ^ 3 ≤
        L ^ 3 := Nat.pow_le_pow_left hlog_o 3
    have hcOrc' : cOrc ≤ 840 * R * L ^ 3 := by
      have h1 : (p.buf.erase I).card + 1 ≤ 2 * R := by
        have := Finset.card_erase_le (s := p.buf) (a := I); omega
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 420 h1) hcu_o
      calc cOrc ≤ 420 * ((p.buf.erase I).card + 1) *
            (Nat.log 2 (p.dec.ett.tour.nextId + 2 * (p.buf.erase I).card + 4) + 1) ^ 3 := ho_spec.2
        _ ≤ 420 * (2 * R) * L ^ 3 := h2
        _ = 840 * R * L ^ 3 := by ring
    have hpot_le : partPot E ⟨p.decSet, p.buf.erase I, p.extSet.erase I, p.dec, orc'⟩ ≤
        partPot E p := by
      unfold partPot
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ Finset.card_erase_le) _
    nlinarith only [hcOrc', hpot_le]
  · have hdec_sub : p.decSet ⊆ items := by
      rw [← hall_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hd_dec : DistinctEndpoints p.decSet := hd.subset hdec_sub
    have hdel_spec := p.dec.deleteWithCost_spec hd_dec hdec_rep I
    rcases hdel_def : p.dec.deleteWithCost I with ⟨dec', cDel⟩
    dsimp only at hdel_spec; rw [hdel_def] at hdel_spec; dsimp only at hdel_spec
    obtain ⟨hdec'_rep, hinitN_eq, hcDel⟩ := hdel_spec
    have ho_spec := buildSwitchOracleWithCost_spec (B := p.buf) hdec'_rep.2.1
    rcases ho_def : buildSwitchOracleWithCost p.buf dec'.ett with ⟨orc', cOrc⟩
    dsimp only at ho_spec; rw [ho_def] at ho_spec; dsimp only at ho_spec
    have hunion' : p.decSet.erase I ∪ p.buf = internalOfUpper upper (items.erase I) := by
      rw [hint_er, ← hint_eq]; ext x; simp only [Finset.mem_union, Finset.mem_erase]
      exact ⟨fun h => match h with
          | Or.inl ⟨hne, h1⟩ => ⟨hne, Or.inl h1⟩
          | Or.inr h2 => ⟨fun heq => hIbuf (heq ▸ h2), Or.inr h2⟩,
        fun ⟨hne, h⟩ => match h with
          | Or.inl h1 => Or.inl ⟨hne, h1⟩
          | Or.inr h2 => Or.inr h2⟩
    have hall' : p.decSet.erase I ∪ p.buf ∪ p.extSet.erase I = items.erase I := by
      rw [← hall_eq]; ext x; simp only [Finset.mem_union, Finset.mem_erase]
      exact ⟨fun h => match h with
          | Or.inl (Or.inl ⟨hne, h1⟩) => ⟨hne, Or.inl (Or.inl h1)⟩
          | Or.inl (Or.inr h2) => ⟨fun heq => hIbuf (heq ▸ h2), Or.inl (Or.inr h2)⟩
          | Or.inr ⟨hne, h3⟩ => ⟨hne, Or.inr h3⟩,
        fun ⟨hne, h⟩ => match h with
          | Or.inl (Or.inl h1) => Or.inl (Or.inl ⟨hne, h1⟩)
          | Or.inl (Or.inr h2) => Or.inl (Or.inr h2)
          | Or.inr h3 => Or.inr ⟨hne, h3⟩⟩
    dsimp only; rw [ho_def]; dsimp only [CubePart.Rep]
    refine ⟨⟨hunion', hall', Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj,
      hdec'_rep, ho_spec.1, hbuf_lt, by omega⟩, ?_⟩
    have hlog_del : Nat.log 2 (2 * p.dec.active.initN + 4) + 1 ≤ L := by
      have : 2 * p.dec.active.initN + 4 ≤ 32 * E + 16 := by omega
      exact Nat.add_le_add_right (Nat.log_mono_right this) 1
    have hsq_del : (Nat.log 2 (2 * p.dec.active.initN + 4) + 1) ^ 2 ≤ L ^ 2 :=
      Nat.pow_le_pow_left hlog_del 2
    set c1 := 3200 * (Nat.log 2 (2 * p.dec.active.initN + 4) + 1) ^ 2
    set c2 := 3200 * L ^ 2
    have hc12 : c1 ≤ c2 := Nat.mul_le_mul_left 3200 hsq_del
    have hinact_le := inactive_card_erase_le p.decSet I
    have hcDel_scaled :
        cDel + c2 * ((p.decSet.erase I).card - (activeSet (p.decSet.erase I)).card) ≤
          2 * c2 + c2 * (p.decSet.card - (activeSet p.decSet).card) := by
      have hdiff := Nat.mul_le_mul_left (c2 - c1) hinact_le
      have hsplit1 : c2 * ((p.decSet.erase I).card - (activeSet (p.decSet.erase I)).card) =
          c1 * ((p.decSet.erase I).card - (activeSet (p.decSet.erase I)).card) +
          (c2 - c1) * ((p.decSet.erase I).card - (activeSet (p.decSet.erase I)).card) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hc12]
      have hsplit2 : c2 * (p.decSet.card - (activeSet p.decSet).card) =
          c1 * (p.decSet.card - (activeSet p.decSet).card) +
          (c2 - c1) * (p.decSet.card - (activeSet p.decSet).card) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hc12]
      rw [hsplit1, hsplit2]
      omega
    have hnid'_le : dec'.ett.tour.nextId ≤ 2 * dec'.active.initN := by
      have := hdec'_rep.2.2; omega
    have hlog_o : Nat.log 2 (dec'.ett.tour.nextId + 2 * p.buf.card + 4) + 1 ≤ L := by
      have : dec'.ett.tour.nextId + 2 * p.buf.card + 4 ≤ 32 * E + 16 := by omega
      exact Nat.add_le_add_right (Nat.log_mono_right this) 1
    have hcu_o : (Nat.log 2 (dec'.ett.tour.nextId + 2 * p.buf.card + 4) + 1) ^ 3 ≤ L ^ 3 :=
      Nat.pow_le_pow_left hlog_o 3
    have hcOrc' : cOrc ≤ 840 * R * L ^ 3 := by
      have h1 : p.buf.card + 1 ≤ 2 * R := by omega
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 420 h1) hcu_o
      calc cOrc ≤ 420 * (p.buf.card + 1) *
            (Nat.log 2 (dec'.ett.tour.nextId + 2 * p.buf.card + 4) + 1) ^ 3 := ho_spec.2
        _ ≤ 420 * (2 * R) * L ^ 3 := h2
        _ = 840 * R * L ^ 3 := by ring
    have h2c2 : 2 * c2 ≤ 6400 * R * L ^ 3 := by
      have h1 : L ^ 2 ≤ R * L ^ 3 := by nlinarith only [hR2, hLcu]
      dsimp only [c2]; nlinarith only [h1]
    unfold partPot
    dsimp only [R, L, c2] at hcDel_scaled hcOrc' h2c2 ⊢
    nlinarith only [hcDel_scaled, hcOrc', h2c2]
  · have hunion' : p.decSet ∪ p.buf = internalOfUpper upper (items.erase I) := by
      rw [hint_er, ← hint_eq]
      exact (Finset.erase_eq_of_notMem (by simp [hIdec, hIbuf])).symm
    have hall' : p.decSet ∪ p.buf ∪ p.extSet.erase I = items.erase I := by
      rw [← hall_eq]; ext x; simp only [Finset.mem_union, Finset.mem_erase]
      exact ⟨fun h => match h with
          | Or.inl (Or.inl h1) => ⟨fun heq => hIdec (heq ▸ h1), Or.inl (Or.inl h1)⟩
          | Or.inl (Or.inr h2) => ⟨fun heq => hIbuf (heq ▸ h2), Or.inl (Or.inr h2)⟩
          | Or.inr ⟨hne, h3⟩ => ⟨hne, Or.inr h3⟩,
        fun ⟨hne, h⟩ => match h with
          | Or.inl (Or.inl h1) => Or.inl (Or.inl h1)
          | Or.inl (Or.inr h2) => Or.inl (Or.inr h2)
          | Or.inr h3 => Or.inr ⟨hne, h3⟩⟩
    refine ⟨⟨hunion', hall', hdisj, hdec_rep, hor_rep, hbuf_lt, hinitN⟩, ?_⟩
    unfold partPot; dsimp only; nlinarith only [hR2, hL5, hLsq, hLcu]

end CubePartSection

end Papers.arxiv_2203_14310
