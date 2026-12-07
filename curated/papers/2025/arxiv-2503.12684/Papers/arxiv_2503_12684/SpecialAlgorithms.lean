module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Rosenkrantz, Madhav V. Marathe,
   Zirou Qiu, S. S. Ravi, Richard E. Stearns, "On Some Fundamental Problems for Multi-Agent
   Systems Over Multilayer Networks", arXiv:2503.12684, https://arxiv.org/abs/2503.12684.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12684.EncodedMSyDS
public import Papers.arxiv_2503_12684.EquivalenceLemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Foundations.Data.List.ListsUpTo
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Polynomial-Time Equivalence Algorithms for Special Classes of MSyDSs

Formalizes the polynomial-time equivalence theorems of Section 5 (`special.tex`) of
Rosenkrantz–Marathe–Qiu–Ravi–Stearns (`arXiv:2503.12684`):

* `Papers.arxiv_2503_12684.fixedLayerSymmetricEquiv_mem_P`: **Theorem 5.1**
  (`thm:fixed_number_layers`) — for any fixed layer bound `K`, MSyDS equivalence with symmetric
  local functions and arbitrary master functions belongs to `Cslib.Complexity.P`.
* `Papers.arxiv_2503_12684.boundedThresholdOrEquiv_mem_P`: **Theorem 5.4(a)**
  (`thm:bounded_threshold`) — for any fixed threshold bound `B`, equivalence of threshold/`OR`
  MSyDSs belongs to `Cslib.Complexity.P`.
* `Papers.arxiv_2503_12684.boundedNegThresholdAndEquiv_mem_P`: **Theorem 5.4(b)**
  (`thm:bounded_threshold`) — for any fixed negative-threshold bound `B`, equivalence of
  threshold/`AND` MSyDSs belongs to `Cslib.Complexity.P`.
* `Papers.arxiv_2503_12684.boundedDegreeThresholdOrEquiv_mem_P` and
  `Papers.arxiv_2503_12684.boundedDegreeThresholdAndEquiv_mem_P`: **Corollary 5.5**
  (`thm:bounded_node_degree`) — for any fixed maximum node degree `Δ`, equivalence of threshold
  MSyDSs with all `OR` or all `AND` master functions belongs to `Cslib.Complexity.P`.
-/

public section

namespace Papers.arxiv_2503_12684

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Bitmask helpers for Theorem 5.1 -/

private def bitmaskOfFn (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => bitmaskOfFn p m + if p m then 2 ^ m else 0

private theorem bitmaskOfFn_lt (p : ℕ → Bool) (m : ℕ) : bitmaskOfFn p m < 2 ^ m := by
  induction m with
  | zero => simp [bitmaskOfFn]
  | succ m ih =>
    simp only [bitmaskOfFn, pow_succ]
    cases p m <;> simp <;> omega

private theorem testBit_add_two_pow_of_lt {a m j : ℕ} (ha : a < 2 ^ m) :
    (a + 2 ^ m).testBit j = if j = m then true else a.testBit j := by
  by_cases hlt : j < m
  · have hne : j ≠ m := by omega
    simp only [hne, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hdiv : (a + 2 ^ m) / 2 ^ j = a / 2 ^ j + 2 ^ (m - j) := by
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (m - j) := by
      obtain ⟨r, hr⟩ : ∃ r, m - j = r + 1 := ⟨m - j - 1, by omega⟩
      rw [hr, pow_succ]
      exact dvd_mul_left 2 _
    rw [hdiv]
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.add_mul_mod_self_left]
  · by_cases heq : j = m
    · subst heq
      simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt ha]
      rw [hdiv]
      rfl
    · simp only [heq, ↓reduceIte]
      have hgt : m + 1 ≤ j := by omega
      have hle : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
      have h1 : a + 2 ^ m < 2 ^ j := by
        have h2 : a + 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; omega
        omega
      have h2 : a < 2 ^ j := by omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem testBit_bitmaskOfFn (p : ℕ → Bool) (m j : ℕ) :
    (bitmaskOfFn p m).testBit j = (decide (j < m) && p j) := by
  induction m with
  | zero => simp [bitmaskOfFn]
  | succ m ih =>
    simp only [bitmaskOfFn]
    cases hp : p m
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hlt : j < m
      · have hlt' : j < m + 1 := by omega
        simp [hlt, hlt']
      · by_cases heq : j = m
        · subst heq; simp [hp]
        · have hnot : ¬(j < m + 1) := by omega
          simp [hlt, hnot]
    · simp only [↓reduceIte, testBit_add_two_pow_of_lt (bitmaskOfFn_lt p m), ih]
      by_cases heq : j = m
      · subst heq; simp [hp]
      · simp only [heq, ↓reduceIte]
        have hiff : (j < m) ↔ (j < m + 1) := by omega
        simp [hiff]

private theorem testBit_add_two_pow_mul {a b K j : ℕ} (ha : a < 2 ^ K) :
    (a + 2 ^ K * b).testBit j = if j < K then a.testBit j else b.testBit (j - K) := by
  by_cases hlt : j < K
  · simp only [hlt, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hpow : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hdiv : (a + 2 ^ K * b) / 2 ^ j = a / 2 ^ j + 2 ^ (K - j) * b := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (K - j) * b := by
      obtain ⟨r, hr⟩ : ∃ r, K - j = r + 1 := ⟨K - j - 1, by omega⟩
      rw [hr, pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_left 2 _) b
    rw [hdiv]
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.add_mul_mod_self_left]
  · simp only [hlt, ↓reduceIte]
    have hle : K ≤ j := by omega
    have hj : j = K + (j - K) := by omega
    conv_lhs => rw [hj]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos K),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem bitmaskOfFn_congr {p q : ℕ → Bool} {m : ℕ} (h : ∀ j < m, p j = q j) :
    bitmaskOfFn p m = bitmaskOfFn q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [bitmaskOfFn, ih (fun j hj ↦ h j (by omega)), h m (by omega)]

private theorem bitmaskOfFn_eq_of_zero_above {p : ℕ → Bool} {k K : ℕ} (hk : k ≤ K)
    (hzero : ∀ j, k ≤ j → p j = false) :
    bitmaskOfFn p K = bitmaskOfFn p k := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ K ih =>
    by_cases hle : k ≤ K
    · simp only [bitmaskOfFn, hzero K hle, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hle
    · have : k = K + 1 := by omega
      subst this; rfl

private theorem map_finRange_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

private theorem foldl_range_bitmask (p : ℕ → Bool) (m : ℕ) :
    (List.range m).foldl (fun acc j ↦ if p j = true then acc + 2 ^ j else acc) 0 =
      bitmaskOfFn p m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    cases hpm : p m <;> simp [bitmaskOfFn, hpm]

private theorem layerBitmask_eq_bitmaskOfFn {k : ℕ} (w : Fin k → Bool) :
    layerBitmask w = bitmaskOfFn (fun j ↦ if h : j < k then w ⟨j, h⟩ else false) k := by
  rw [layerBitmask_eq, ← foldl_range_bitmask, ← map_finRange_val, List.foldl_map]
  congr 1
  funext acc l
  simp [l.isLt]

private theorem bool_beq_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x == g x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool ↦ p.1 == p.2)).comp (hf.prod hg)

/-! ### Part 2: Theorem 5.1 — Fixed number of layers with symmetric local functions -/

/-- Layer-count bound for Theorem 5.1: both MSyDSs in a `SymmetricPairInstance` have at most `K`
layers (`special.tex:60-65`). -/
def HasBoundedLayers (K : ℕ) (x : SymmetricPairInstance) : Prop :=
  x.layers₀.length ≤ K ∧ x.layers₁.length ≤ K

/-- Equivalence decision problem for pairs of MSyDSs with at most `K` layers, symmetric local
functions, and arbitrary master functions (`special.tex:60-65`). -/
def FixedLayerSymmetricEquiv (K : ℕ) : Set (Subtype (HasBoundedLayers K)) :=
  {x | x.1.toMSyDS₀.Equivalent x.1.toMSyDS₁}

/-- Bitmask of closed-neighborhood memberships of `u` in `v`'s first `m` layers. -/
def sideSigCode (layers : List SymmetricLayerSpec) (v u : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    sideSigCode layers v u m +
      if decide (m + 1 ≤ layers.length) &&
          inClosedNbrBool (layers.getD m ⟨[], []⟩).edges v u then
        2 ^ m
      else 0

/-- `2 * K`-bit anchored neighborhood signature code of node `u` with respect to node `v`. -/
def anchoredSigCode (K : ℕ) (x : SymmetricPairInstance) (v u : ℕ) : ℕ :=
  sideSigCode x.layers₀ v u K + 2 ^ K * sideSigCode x.layers₁ v u K

/-- Size of the signature partition block `V_{v, code}` for a signature bitmask `code`. -/
def blockCount (K : ℕ) (x : SymmetricPairInstance) (v code : ℕ) : ℕ :=
  (List.range x.numNodes).countP fun u ↦ decide (anchoredSigCode K x v u = code)

/-- Enumerate all valid partial `v`-profiles for signature codes `c, c + 1, ..., c + rem - 1`. -/
def genProfilesFrom (K : ℕ) (x : SymmetricPairInstance) (v : ℕ) : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | c, rem + 1 =>
    (List.range (blockCount K x v c + 1)).flatMap fun a ↦
      (genProfilesFrom K x v (c + 1) rem).map fun rest ↦ a :: rest

/-- Sum of `prof[c]` over all signature codes `c < m` whose `bitPos`-th bit is `1`. -/
def profileLayerSum (prof : List ℕ) (bitPos : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    profileLayerSum prof bitPos m +
      if m.testBit bitPos then prof.getD m 0 else 0

/-- Layer-output bitmask for the first `m` layers on one side (bit offset `off`), evaluated on
profile `prof` at node `v`. -/
def profileMasterMask (K : ℕ) (layers : List SymmetricLayerSpec) (v : ℕ) (prof : List ℕ)
    (off : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    profileMasterMask K layers v prof off m +
      if decide (m + 1 ≤ layers.length) &&
          (layers.getD m ⟨[], []⟩).evalTable v
            (profileLayerSum prof (off + m) (2 ^ (2 * K))) then
        2 ^ m
      else 0

/-- Next state of node `v` on one side evaluated from a `v`-profile `prof`. -/
def evalProfileSide (K : ℕ) (layers : List SymmetricLayerSpec) (masterTables : List (List Bool))
    (v : ℕ) (prof : List ℕ) (off : ℕ) : Bool :=
  (masterTables.getD v []).getD (profileMasterMask K layers v prof off K) false

/-- Polynomial-time decider for MSyDS equivalence with at most `K` layers, symmetric local
functions, and arbitrary master functions (Theorem 5.1, `special.tex:154-168`). -/
def decideFixedLayerEquiv (K : ℕ) (x : SymmetricPairInstance) : Bool :=
  (List.range x.numNodes).all fun v ↦
    (genProfilesFrom K x v 0 (2 ^ (2 * K))).all fun prof ↦
      evalProfileSide K x.layers₀ x.masterTables₀ v prof 0 ==
        evalProfileSide K x.layers₁ x.masterTables₁ v prof K

/-! #### Polynomial-time certification of `decideFixedLayerEquiv` -/

private theorem computableInPolyTime_sideSigCode {γ : Type} {encIn : γ ↪ List Bool}
    {layers : γ → List SymmetricLayerSpec} {v u : γ → ℕ}
    (hlayers : ComputableInPolyTime layers encIn (encList encSymmetricLayer))
    (hv : ComputableInPolyTime v encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) (m : ℕ) :
    ComputableInPolyTime (fun p ↦ sideSigCode (layers p) (v p) (u p) m) encIn encUnary := by
  induction m with
  | zero => exact const 0
  | succ m ih =>
    simp only [sideSigCode]
    have hlen : ComputableInPolyTime (fun p ↦ decide (m + 1 ≤ (layers p).length)) encIn encBool :=
      binary_le' (unary_to_binary.comp (const (m + 1)))
        (unary_to_binary.comp ((length_list encSymmetricLayer).comp hlayers))
    have hL : ComputableInPolyTime (fun p ↦ (layers p).getD m ⟨[], []⟩) encIn encSymmetricLayer :=
      listGetDWithInput hlayers (const m) ⟨[], []⟩
    have hin : ComputableInPolyTime
        (fun p ↦ inClosedNbrBool ((layers p).getD m ⟨[], []⟩).edges (v p) (u p))
        encIn encBool :=
      computableInPolyTime_inClosedNbrBool (encSymmetricLayer_edges_polyTime hL) hv hu
    have hterm : ComputableInPolyTime
        (fun p ↦ if decide (m + 1 ≤ (layers p).length) &&
            inClosedNbrBool ((layers p).getD m ⟨[], []⟩).edges (v p) (u p) then 2 ^ m else 0)
        encIn encUnary :=
      ite' (bool_and' hlen hin) (const (2 ^ m)) (const 0)
    exact unary_add' ih hterm

private theorem computableInPolyTime_anchoredSigCode (K : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → SymmetricPairInstance} {v u : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encSymmetricPair)
    (hv : ComputableInPolyTime v encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun p ↦ anchoredSigCode K (x p) (v p) (u p)) encIn encUnary := by
  unfold anchoredSigCode
  have h0 := computableInPolyTime_sideSigCode (encSymmetricPair_layers₀_polyTime hx) hv hu K
  have h1 := computableInPolyTime_sideSigCode (encSymmetricPair_layers₁_polyTime hx) hv hu K
  exact unary_add' h0 (unary_mul' (const (2 ^ K)) h1)

private theorem computableInPolyTime_blockCount (K : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → SymmetricPairInstance} {v : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encSymmetricPair)
    (hv : ComputableInPolyTime v encIn encUnary) (code : ℕ) :
    ComputableInPolyTime (fun p ↦ blockCount K (x p) (v p) code) encIn encUnary := by
  unfold blockCount
  have hrange : ComputableInPolyTime (fun p ↦ List.range (x p).numNodes)
      encIn (encList encUnary) :=
    range.comp (encSymmetricPair_numNodes_polyTime hx)
  have hsig : ComputableInPolyTime
      (fun q : γ × ℕ ↦ anchoredSigCode K (x q.1) (v q.1) q.2)
      (encPair encIn encUnary) encUnary :=
    computableInPolyTime_anchoredSigCode K
      (hx.comp (fst encIn encUnary)) (hv.comp (fst encIn encUnary)) (snd encIn encUnary)
  exact countPWithInput hrange (unary_eq' hsig (const code))

private theorem computableInPolyTime_genProfilesFrom (K : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → SymmetricPairInstance} {v : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encSymmetricPair)
    (hv : ComputableInPolyTime v encIn encUnary) (rem : ℕ) :
    ∀ c : ℕ, ComputableInPolyTime (fun p ↦ genProfilesFrom K (x p) (v p) c rem)
      encIn (encList (encList encUnary)) := by
  induction rem with
  | zero =>
    intro c
    exact const [[]]
  | succ rem ih =>
    intro c
    simp only [genProfilesFrom]
    have hrange : ComputableInPolyTime (fun p ↦ List.range (blockCount K (x p) (v p) c + 1))
        encIn (encList encUnary) :=
      range.comp (unary_add' (computableInPolyTime_blockCount K hx hv c) (const 1))
    refine flatMapWithInput hrange ?_
    have hrest : ComputableInPolyTime
        (fun q : γ × ℕ ↦ genProfilesFrom K (x q.1) (v q.1) (c + 1) rem)
        (encPair encIn encUnary) (encList (encList encUnary)) :=
      (ih (c + 1)).comp (fst encIn encUnary)
    refine mapWithInput hrest ?_
    have hq := id' (encIn := encPair (encPair encIn encUnary) (encList encUnary))
    exact cons' hq.fst'.snd' hq.snd'

private theorem computableInPolyTime_profileLayerSum {γ : Type} {encIn : γ ↪ List Bool}
    {prof : γ → List ℕ} (hprof : ComputableInPolyTime prof encIn (encList encUnary))
    (bitPos m : ℕ) :
    ComputableInPolyTime (fun p ↦ profileLayerSum (prof p) bitPos m) encIn encUnary := by
  induction m with
  | zero => exact const 0
  | succ m ih =>
    simp only [profileLayerSum]
    cases hb : m.testBit bitPos
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih
    · simp only [↓reduceIte]
      exact unary_add' ih (listGetDWithInput hprof (const m) 0)

private theorem computableInPolyTime_profileMasterMask (K : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {layers : γ → List SymmetricLayerSpec} {v : γ → ℕ} {prof : γ → List ℕ}
    (hlayers : ComputableInPolyTime layers encIn (encList encSymmetricLayer))
    (hv : ComputableInPolyTime v encIn encUnary)
    (hprof : ComputableInPolyTime prof encIn (encList encUnary))
    (off m : ℕ) :
    ComputableInPolyTime (fun p ↦ profileMasterMask K (layers p) (v p) (prof p) off m)
      encIn encUnary := by
  induction m with
  | zero => exact const 0
  | succ m ih =>
    simp only [profileMasterMask, SymmetricLayerSpec.evalTable_eq]
    have hlen : ComputableInPolyTime (fun p ↦ decide (m + 1 ≤ (layers p).length)) encIn encBool :=
      binary_le' (unary_to_binary.comp (const (m + 1)))
        (unary_to_binary.comp ((length_list encSymmetricLayer).comp hlayers))
    have hL : ComputableInPolyTime (fun p ↦ (layers p).getD m ⟨[], []⟩) encIn encSymmetricLayer :=
      listGetDWithInput hlayers (const m) ⟨[], []⟩
    have htbl : ComputableInPolyTime (fun p ↦ ((layers p).getD m ⟨[], []⟩).tables.getD (v p) [])
        encIn encBits :=
      listGetDWithInput (encSymmetricLayer_tables_polyTime hL) hv []
    have hsum : ComputableInPolyTime
        (fun p ↦ profileLayerSum (prof p) (off + m) (2 ^ (2 * K))) encIn encUnary :=
      computableInPolyTime_profileLayerSum hprof (off + m) (2 ^ (2 * K))
    have heval : ComputableInPolyTime
        (fun p ↦ (((layers p).getD m ⟨[], []⟩).tables.getD (v p) []).getD
          (profileLayerSum (prof p) (off + m) (2 ^ (2 * K))) false)
        encIn encBool :=
      bitsGetDWithInput htbl hsum false
    have hterm : ComputableInPolyTime
        (fun p ↦ if decide (m + 1 ≤ (layers p).length) &&
            (((layers p).getD m ⟨[], []⟩).tables.getD (v p) []).getD
              (profileLayerSum (prof p) (off + m) (2 ^ (2 * K))) false then 2 ^ m else 0)
        encIn encUnary :=
      ite' (bool_and' hlen heval) (const (2 ^ m)) (const 0)
    exact unary_add' ih hterm

private theorem computableInPolyTime_evalProfileSide (K : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {layers : γ → List SymmetricLayerSpec} {masterTables : γ → List (List Bool)}
    {v : γ → ℕ} {prof : γ → List ℕ}
    (hlayers : ComputableInPolyTime layers encIn (encList encSymmetricLayer))
    (hmt : ComputableInPolyTime masterTables encIn (encList encBits))
    (hv : ComputableInPolyTime v encIn encUnary)
    (hprof : ComputableInPolyTime prof encIn (encList encUnary))
    (off : ℕ) :
    ComputableInPolyTime
      (fun p ↦ evalProfileSide K (layers p) (masterTables p) (v p) (prof p) off)
      encIn encBool := by
  unfold evalProfileSide
  have hrow : ComputableInPolyTime (fun p ↦ (masterTables p).getD (v p) []) encIn encBits :=
    listGetDWithInput hmt hv []
  have hmask := computableInPolyTime_profileMasterMask K hlayers hv hprof off K
  exact bitsGetDWithInput hrow hmask false

/-- `decideFixedLayerEquiv K` is computable in polynomial time for every fixed `K`. -/
theorem computableInPolyTime_decideFixedLayerEquiv (K : ℕ) :
    ComputableInPolyTime (decideFixedLayerEquiv K) encSymmetricPair encBool := by
  unfold decideFixedLayerEquiv
  have hvRange : ComputableInPolyTime (fun x : SymmetricPairInstance ↦ List.range x.numNodes)
      encSymmetricPair (encList encUnary) :=
    range.comp (encSymmetricPair_numNodes_polyTime id')
  refine allWithInput hvRange ?_
  have hprofs : ComputableInPolyTime
      (fun p : SymmetricPairInstance × ℕ ↦ genProfilesFrom K p.1 p.2 0 (2 ^ (2 * K)))
      (encPair encSymmetricPair encUnary) (encList (encList encUnary)) :=
    computableInPolyTime_genProfilesFrom K (fst encSymmetricPair encUnary)
      (snd encSymmetricPair encUnary) (2 ^ (2 * K)) 0
  refine allWithInput hprofs ?_
  have hp := id' (encIn := encPair (encPair encSymmetricPair encUnary) (encList encUnary))
  have hx : ComputableInPolyTime
      (fun q : (SymmetricPairInstance × ℕ) × List ℕ ↦ q.1.1)
      (encPair (encPair encSymmetricPair encUnary) (encList encUnary)) encSymmetricPair :=
    hp.fst'.fst'
  have hv : ComputableInPolyTime
      (fun q : (SymmetricPairInstance × ℕ) × List ℕ ↦ q.1.2)
      (encPair (encPair encSymmetricPair encUnary) (encList encUnary)) encUnary :=
    hp.fst'.snd'
  have hprof : ComputableInPolyTime
      (fun q : (SymmetricPairInstance × ℕ) × List ℕ ↦ q.2)
      (encPair (encPair encSymmetricPair encUnary) (encList encUnary)) (encList encUnary) :=
    hp.snd'
  have h0 := computableInPolyTime_evalProfileSide K
    (encSymmetricPair_layers₀_polyTime hx) (encSymmetricPair_masterTables₀_polyTime hx) hv hprof 0
  have h1 := computableInPolyTime_evalProfileSide K
    (encSymmetricPair_layers₁_polyTime hx) (encSymmetricPair_masterTables₁_polyTime hx) hv hprof K
  exact bool_beq_polyTime h0 h1

/-! #### Semantic correctness of `decideFixedLayerEquiv` -/

private def decodeAnchorSet (K k₀ k₁ : ℕ) (code : ℕ) : Finset (AnchoredLayer k₀ k₁) :=
  Finset.univ.filter fun a ↦
    Sum.elim (fun l : Fin k₀ ↦ code.testBit l.val)
      (fun l : Fin k₁ ↦ code.testBit (K + l.val)) a = true

private def encodeAnchorSet (K : ℕ) {k₀ k₁ : ℕ} (lam : Finset (AnchoredLayer k₀ k₁)) : ℕ :=
  bitmaskOfFn (fun j ↦ if h : j < k₀ then decide (Sum.inl ⟨j, h⟩ ∈ lam) else false) K +
  2 ^ K * bitmaskOfFn (fun j ↦ if h : j < k₁ then decide (Sum.inr ⟨j, h⟩ ∈ lam) else false) K

private theorem encodeAnchorSet_lt (K : ℕ) {k₀ k₁ : ℕ} (lam : Finset (AnchoredLayer k₀ k₁)) :
    encodeAnchorSet K lam < 2 ^ (2 * K) := by
  unfold encodeAnchorSet
  have h0 := bitmaskOfFn_lt
    (fun j ↦ if h : j < k₀ then decide (Sum.inl ⟨j, h⟩ ∈ lam) else false) K
  have h1 := bitmaskOfFn_lt
    (fun j ↦ if h : j < k₁ then decide (Sum.inr ⟨j, h⟩ ∈ lam) else false) K
  have hpow : 2 ^ (2 * K) = 2 ^ K * 2 ^ K := by rw [two_mul, pow_add]
  rw [hpow]
  have hle : bitmaskOfFn (fun j ↦ if h : j < k₁ then decide (Sum.inr ⟨j, h⟩ ∈ lam) else false) K +
      1 ≤ 2 ^ K := h1
  calc _ < 2 ^ K + 2 ^ K * bitmaskOfFn
        (fun j ↦ if h : j < k₁ then decide (Sum.inr ⟨j, h⟩ ∈ lam) else false) K := by omega
    _ = 2 ^ K * (bitmaskOfFn
        (fun j ↦ if h : j < k₁ then decide (Sum.inr ⟨j, h⟩ ∈ lam) else false) K + 1) := by ring
    _ ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul_left _ hle

private theorem testBit_encodeAnchorSet_inl {K k₀ k₁ : ℕ} (hK₀ : k₀ ≤ K)
    (lam : Finset (AnchoredLayer k₀ k₁)) (l : Fin k₀) :
    (encodeAnchorSet K lam).testBit l.val = decide (Sum.inl l ∈ lam) := by
  unfold encodeAnchorSet
  have hlK : l.val < K := lt_of_lt_of_le l.isLt hK₀
  rw [testBit_add_two_pow_mul (bitmaskOfFn_lt _ K)]
  simp only [hlK, ↓reduceIte, testBit_bitmaskOfFn, decide_true, Bool.true_and, l.isLt, ↓reduceDIte]

private theorem testBit_encodeAnchorSet_inr {K k₀ k₁ : ℕ} (hK₁ : k₁ ≤ K)
    (lam : Finset (AnchoredLayer k₀ k₁)) (l : Fin k₁) :
    (encodeAnchorSet K lam).testBit (K + l.val) = decide (Sum.inr l ∈ lam) := by
  unfold encodeAnchorSet
  have hlK : l.val < K := lt_of_lt_of_le l.isLt hK₁
  have hnot : ¬(K + l.val < K) := by omega
  rw [testBit_add_two_pow_mul (bitmaskOfFn_lt _ K)]
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, testBit_bitmaskOfFn, hlK, decide_true,
    Bool.true_and, l.isLt, ↓reduceDIte]

private theorem decode_encodeAnchorSet {K k₀ k₁ : ℕ} (hK₀ : k₀ ≤ K) (hK₁ : k₁ ≤ K)
    (lam : Finset (AnchoredLayer k₀ k₁)) :
    decodeAnchorSet K k₀ k₁ (encodeAnchorSet K lam) = lam := by
  ext a
  simp only [decodeAnchorSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases a with
  | inl l =>
    simp only [Sum.elim_inl]
    rw [testBit_encodeAnchorSet_inl hK₀, decide_eq_true_eq]
  | inr l =>
    simp only [Sum.elim_inr]
    rw [testBit_encodeAnchorSet_inr hK₁, decide_eq_true_eq]

private theorem encodeAnchorSet_injective {K k₀ k₁ : ℕ} (hK₀ : k₀ ≤ K) (hK₁ : k₁ ≤ K) :
    Function.Injective (encodeAnchorSet K (k₀ := k₀) (k₁ := k₁)) := by
  intro lam₁ lam₂ h
  have := congrArg (decodeAnchorSet K k₀ k₁) h
  rwa [decode_encodeAnchorSet hK₀ hK₁, decode_encodeAnchorSet hK₀ hK₁] at this

private theorem sideSigCode_eq_bitmaskOfFn (layers : List SymmetricLayerSpec) (v u m : ℕ) :
    sideSigCode layers v u m =
      bitmaskOfFn (fun j ↦ decide (j + 1 ≤ layers.length) &&
        inClosedNbrBool (layers.getD j ⟨[], []⟩).edges v u) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sideSigCode, bitmaskOfFn, ih]

private theorem anchoredSigCode_eq_encodeAnchorSet {K : ℕ} {x : SymmetricPairInstance}
    (v u : Fin x.numNodes) :
    anchoredSigCode K x v.val u.val =
      encodeAnchorSet K (anchoredSignature x.toMSyDS₀ x.toMSyDS₁ v u) := by
  classical
  unfold anchoredSigCode encodeAnchorSet
  rw [sideSigCode_eq_bitmaskOfFn, sideSigCode_eq_bitmaskOfFn]
  congr 1
  · apply bitmaskOfFn_congr
    intro j _
    by_cases hj : j < x.layers₀.length
    · have hj' : j + 1 ≤ x.layers₀.length := by omega
      simp only [hj, hj', decide_true, Bool.true_and, ↓reduceDIte, List.getD_eq_getElem _ _ hj]
      apply Bool.eq_iff_iff.mpr
      rw [inClosedNbrBool_eq_true_iff, decide_eq_true_eq, mem_anchoredSignature_inl,
        SymmetricPairInstance.toMSyDS₀_eq, toSymmetricMSyDS_graph, SymmetricLayerSpec.toGraph_eq]
    · have hj' : ¬(j + 1 ≤ x.layers₀.length) := by omega
      simp [hj, hj']
  · congr 1
    apply bitmaskOfFn_congr
    intro j _
    by_cases hj : j < x.layers₁.length
    · have hj' : j + 1 ≤ x.layers₁.length := by omega
      simp only [hj, hj', decide_true, Bool.true_and, ↓reduceDIte, List.getD_eq_getElem _ _ hj]
      apply Bool.eq_iff_iff.mpr
      rw [inClosedNbrBool_eq_true_iff, decide_eq_true_eq, mem_anchoredSignature_inr,
        SymmetricPairInstance.toMSyDS₁_eq, toSymmetricMSyDS_graph, SymmetricLayerSpec.toGraph_eq]
    · have hj' : ¬(j + 1 ≤ x.layers₁.length) := by omega
      simp [hj, hj']

private theorem blockCount_encodeAnchorSet {K : ℕ} {x : SymmetricPairInstance}
    (hK : HasBoundedLayers K x) (v : Fin x.numNodes)
    (lam : Finset (AnchoredLayer x.layers₀.length x.layers₁.length)) :
    blockCount K x v.val (encodeAnchorSet K lam) =
      (anchoredBlock x.toMSyDS₀ x.toMSyDS₁ v lam).card := by
  unfold blockCount
  rw [anchoredBlock_eq, countP_range_eq_card_filter_fin]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    anchoredSigCode_eq_encodeAnchorSet v u]
  exact (encodeAnchorSet_injective hK.1 hK.2).eq_iff

private theorem blockCount_eq_zero_of_not_in_image {K : ℕ} {x : SymmetricPairInstance}
    (v : Fin x.numNodes) {code : ℕ}
    (hnot : ∀ lam : Finset (AnchoredLayer x.layers₀.length x.layers₁.length),
      encodeAnchorSet K lam ≠ code) :
    blockCount K x v.val code = 0 := by
  unfold blockCount
  rw [countP_range_eq_card_filter_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  simp only [decide_eq_true_eq, anchoredSigCode_eq_encodeAnchorSet v u]
  exact hnot _

private theorem mem_genProfilesFrom_iff (K : ℕ) (x : SymmetricPairInstance) (v : ℕ) (rem : ℕ) :
    ∀ (c : ℕ) (prof : List ℕ),
      prof ∈ genProfilesFrom K x v c rem ↔
        prof.length = rem ∧ ∀ i < rem, prof.getD i 0 ≤ blockCount K x v (c + i) := by
  induction rem with
  | zero =>
    intro c prof
    cases prof <;> simp [genProfilesFrom]
  | succ rem ih =>
    intro c prof
    cases prof with
    | nil =>
      simp [genProfilesFrom]
    | cons a rest =>
      simp only [genProfilesFrom, List.mem_flatMap, List.mem_map, List.mem_range, List.cons.injEq,
        List.length_cons]
      constructor
      · rintro ⟨a', ha', rest', hrest', rfl, rfl⟩
        obtain ⟨hlen, hle⟩ := (ih (c + 1) rest').mp hrest'
        refine ⟨by omega, fun i hi ↦ ?_⟩
        cases i with
        | zero => simpa using Nat.lt_succ_iff.mp ha'
        | succ i =>
          have h := hle i (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
      · rintro ⟨hlen, hle⟩
        have ha : a < blockCount K x v c + 1 := by
          have := hle 0 (by omega)
          simp only [List.getD_cons_zero, Nat.add_zero] at this
          omega
        refine ⟨a, ha, rest, ?_, rfl, rfl⟩
        apply (ih (c + 1) rest).mpr
        refine ⟨by omega, fun i hi ↦ ?_⟩
        have h := hle (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h

private theorem profileLayerSum_eq_sum (prof : List ℕ) (bitPos m : ℕ) :
    profileLayerSum prof bitPos m =
      ∑ c ∈ (Finset.range m).filter (fun c ↦ c.testBit bitPos = true), prof.getD c 0 := by
  induction m with
  | zero => simp [profileLayerSum]
  | succ m ih =>
    simp only [profileLayerSum, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : m.testBit bitPos = true
    · simp only [hb, ↓reduceIte, Finset.sum_insert
        (show m ∉ (Finset.range m).filter (fun c ↦ c.testBit bitPos = true) by simp)]
      omega
    · simp [hb]

private theorem profileLayerSum_eq_profileLayerCount_inl {K : ℕ} {x : SymmetricPairInstance}
    (hK : HasBoundedLayers K x) (v : Fin x.numNodes) {prof : List ℕ}
    (hprof : prof ∈ genProfilesFrom K x v.val 0 (2 ^ (2 * K)))
    (l : Fin x.layers₀.length) :
    profileLayerSum prof l.val (2 ^ (2 * K)) =
      profileLayerCount (k₀ := x.layers₀.length) (k₁ := x.layers₁.length)
        (fun lam ↦ prof.getD (encodeAnchorSet K lam) 0) (Sum.inl l) := by
  rw [profileLayerSum_eq_sum, profileLayerCount_eq]
  let s : Finset (Finset (AnchoredLayer x.layers₀.length x.layers₁.length)) :=
    Finset.univ.filter fun lam ↦ Sum.inl l ∈ lam
  have hinj : Set.InjOn (encodeAnchorSet K (k₀ := x.layers₀.length) (k₁ := x.layers₁.length))
      (s : Set _) :=
    fun _ _ _ _ h ↦ encodeAnchorSet_injective hK.1 hK.2 h
  rw [← Finset.sum_image (f := fun c ↦ prof.getD c 0) hinj]
  symm
  apply Finset.sum_subset
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨lam, hlam, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (encodeAnchorSet_lt K lam), ?_⟩
    rw [testBit_encodeAnchorSet_inl hK.1 lam l, decide_eq_true_eq]
    exact (Finset.mem_filter.mp hlam).2
  · intro c hc hnot
    have hcLt : c < 2 ^ (2 * K) := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hcBit : c.testBit l.val = true := (Finset.mem_filter.mp hc).2
    have hle := ((mem_genProfilesFrom_iff K x v.val (2 ^ (2 * K)) 0 prof).mp hprof).2 c hcLt
    simp only [Nat.zero_add] at hle
    have hblk0 : blockCount K x v.val c = 0 := by
      apply blockCount_eq_zero_of_not_in_image v
      intro lam hlam
      apply hnot
      refine Finset.mem_image.mpr ⟨lam, ?_, hlam⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hbit := testBit_encodeAnchorSet_inl hK.1 lam l
      rw [hlam, hcBit] at hbit
      exact of_decide_eq_true hbit.symm
    omega

private theorem profileLayerSum_eq_profileLayerCount_inr {K : ℕ} {x : SymmetricPairInstance}
    (hK : HasBoundedLayers K x) (v : Fin x.numNodes) {prof : List ℕ}
    (hprof : prof ∈ genProfilesFrom K x v.val 0 (2 ^ (2 * K)))
    (l : Fin x.layers₁.length) :
    profileLayerSum prof (K + l.val) (2 ^ (2 * K)) =
      profileLayerCount (k₀ := x.layers₀.length) (k₁ := x.layers₁.length)
        (fun lam ↦ prof.getD (encodeAnchorSet K lam) 0) (Sum.inr l) := by
  rw [profileLayerSum_eq_sum, profileLayerCount_eq]
  let s : Finset (Finset (AnchoredLayer x.layers₀.length x.layers₁.length)) :=
    Finset.univ.filter fun lam ↦ Sum.inr l ∈ lam
  have hinj : Set.InjOn (encodeAnchorSet K (k₀ := x.layers₀.length) (k₁ := x.layers₁.length))
      (s : Set _) :=
    fun _ _ _ _ h ↦ encodeAnchorSet_injective hK.1 hK.2 h
  rw [← Finset.sum_image (f := fun c ↦ prof.getD c 0) hinj]
  symm
  apply Finset.sum_subset
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨lam, hlam, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (encodeAnchorSet_lt K lam), ?_⟩
    rw [testBit_encodeAnchorSet_inr hK.2 lam l, decide_eq_true_eq]
    exact (Finset.mem_filter.mp hlam).2
  · intro c hc hnot
    have hcLt : c < 2 ^ (2 * K) := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hcBit : c.testBit (K + l.val) = true := (Finset.mem_filter.mp hc).2
    have hle := ((mem_genProfilesFrom_iff K x v.val (2 ^ (2 * K)) 0 prof).mp hprof).2 c hcLt
    simp only [Nat.zero_add] at hle
    have hblk0 : blockCount K x v.val c = 0 := by
      apply blockCount_eq_zero_of_not_in_image v
      intro lam hlam
      apply hnot
      refine Finset.mem_image.mpr ⟨lam, ?_, hlam⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hbit := testBit_encodeAnchorSet_inr hK.2 lam l
      rw [hlam, hcBit] at hbit
      exact of_decide_eq_true hbit.symm
    omega

private theorem profileMasterMask_eq_bitmaskOfFn (K : ℕ) (layers : List SymmetricLayerSpec)
    (v : ℕ) (prof : List ℕ) (off m : ℕ) :
    profileMasterMask K layers v prof off m =
      bitmaskOfFn (fun j ↦ decide (j + 1 ≤ layers.length) &&
        (layers.getD j ⟨[], []⟩).evalTable v (profileLayerSum prof (off + j) (2 ^ (2 * K)))) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [profileMasterMask, bitmaskOfFn, ih]

private theorem evalProfileSide_eq_left {K : ℕ} {x : SymmetricPairInstance}
    (hK : HasBoundedLayers K x) (v : Fin x.numNodes) {prof : List ℕ}
    (hprof : prof ∈ genProfilesFrom K x v.val 0 (2 ^ (2 * K))) :
    evalProfileSide K x.layers₀ x.masterTables₀ v.val prof 0 =
      evalProfileLeft (k₁ := x.layers₁.length) x.toMSyDS₀ v
        (fun l c ↦ (x.layers₀[l.val]).evalTable v.val c)
        (fun lam ↦ prof.getD (encodeAnchorSet K lam) 0) := by
  unfold evalProfileSide
  rw [evalProfileLeft_eq, SymmetricPairInstance.toMSyDS₀_eq, toSymmetricMSyDS_masterFn]
  congr 1
  rw [profileMasterMask_eq_bitmaskOfFn, layerBitmask_eq_bitmaskOfFn]
  rw [bitmaskOfFn_eq_of_zero_above hK.1 (fun j hj ↦ by
    have hnot : ¬(j + 1 ≤ x.layers₀.length) := by omega
    simp [hnot])]
  apply bitmaskOfFn_congr
  intro j hj
  have hj' : j + 1 ≤ x.layers₀.length := by omega
  simp only [hj, hj', decide_true, Bool.true_and, ↓reduceDIte, List.getD_eq_getElem _ _ hj,
    Nat.zero_add]
  rw [profileLayerSum_eq_profileLayerCount_inl hK v hprof ⟨j, hj⟩]

private theorem evalProfileSide_eq_right {K : ℕ} {x : SymmetricPairInstance}
    (hK : HasBoundedLayers K x) (v : Fin x.numNodes) {prof : List ℕ}
    (hprof : prof ∈ genProfilesFrom K x v.val 0 (2 ^ (2 * K))) :
    evalProfileSide K x.layers₁ x.masterTables₁ v.val prof K =
      evalProfileRight (k₀ := x.layers₀.length) x.toMSyDS₁ v
        (fun l c ↦ (x.layers₁[l.val]).evalTable v.val c)
        (fun lam ↦ prof.getD (encodeAnchorSet K lam) 0) := by
  unfold evalProfileSide
  rw [evalProfileRight_eq, SymmetricPairInstance.toMSyDS₁_eq, toSymmetricMSyDS_masterFn]
  congr 1
  rw [profileMasterMask_eq_bitmaskOfFn, layerBitmask_eq_bitmaskOfFn]
  rw [bitmaskOfFn_eq_of_zero_above hK.2 (fun j hj ↦ by
    have hnot : ¬(j + 1 ≤ x.layers₁.length) := by omega
    simp [hnot])]
  apply bitmaskOfFn_congr
  intro j hj
  have hj' : j + 1 ≤ x.layers₁.length := by omega
  simp only [hj, hj', decide_true, Bool.true_and, ↓reduceDIte, List.getD_eq_getElem _ _ hj]
  rw [profileLayerSum_eq_profileLayerCount_inr hK v hprof ⟨j, hj⟩]

/-- Soundness and completeness of `decideFixedLayerEquiv K` on instances with at most `K` layers. -/
theorem decideFixedLayerEquiv_eq_true_iff (K : ℕ) (x : SymmetricPairInstance)
    (hK : HasBoundedLayers K x) :
    x.toMSyDS₀.Equivalent x.toMSyDS₁ ↔ decideFixedLayerEquiv K x = true := by
  have htbl₀ : ∀ (v : Fin x.numNodes) (l : Fin x.layers₀.length) (C : Config (Fin x.numNodes)),
      x.toMSyDS₀.localFn l v C =
        (x.layers₀[l.val]).evalTable v.val (closedNbrCount (x.toMSyDS₀.graph l) C v) := by
    intro v l C
    rw [SymmetricPairInstance.toMSyDS₀_eq, toSymmetricMSyDS_localFn, toSymmetricMSyDS_graph]
  have htbl₁ : ∀ (v : Fin x.numNodes) (l : Fin x.layers₁.length) (C : Config (Fin x.numNodes)),
      x.toMSyDS₁.localFn l v C =
        (x.layers₁[l.val]).evalTable v.val (closedNbrCount (x.toMSyDS₁.graph l) C v) := by
    intro v l C
    rw [SymmetricPairInstance.toMSyDS₁_eq, toSymmetricMSyDS_localFn, toSymmetricMSyDS_graph]
  rw [MSyDS.equivalent_iff_forall_nodeEquivalent, decideFixedLayerEquiv, List.all_eq_true]
  constructor
  · intro heq v hv
    have hvlt : v < x.numNodes := List.mem_range.mp hv
    let vf : Fin x.numNodes := ⟨v, hvlt⟩
    rw [List.all_eq_true]
    intro prof hprof
    rw [beq_iff_eq, evalProfileSide_eq_left hK vf hprof, evalProfileSide_eq_right hK vf hprof]
    have hprof_valid :
        IsNodeProfile x.toMSyDS₀ x.toMSyDS₁ vf (fun lam ↦ prof.getD (encodeAnchorSet K lam) 0) := by
      rw [isNodeProfile_iff]
      intro lam
      have hle := ((mem_genProfilesFrom_iff K x v (2 ^ (2 * K)) 0 prof).mp hprof).2
        (encodeAnchorSet K lam) (encodeAnchorSet_lt K lam)
      simp only [Nat.zero_add] at hle
      rwa [blockCount_encodeAnchorSet hK vf lam] at hle
    exact (nodeEquivalent_iff_forall_profile_eq x.toMSyDS₀ x.toMSyDS₁ vf
      (fun l c ↦ (x.layers₀[l.val]).evalTable v c) (htbl₀ vf)
      (fun l c ↦ (x.layers₁[l.val]).evalTable v c) (htbl₁ vf)).mp (heq vf) _ hprof_valid
  · intro hall v
    apply (nodeEquivalent_iff_forall_profile_eq x.toMSyDS₀ x.toMSyDS₁ v
      (fun l c ↦ (x.layers₀[l.val]).evalTable v.val c) (htbl₀ v)
      (fun l c ↦ (x.layers₁[l.val]).evalTable v.val c) (htbl₁ v)).mpr
    intro θ hθ
    let prof : List ℕ :=
      (List.range (2 ^ (2 * K))).map fun c ↦
        if encodeAnchorSet K (decodeAnchorSet K x.layers₀.length x.layers₁.length c) = c then
          θ (decodeAnchorSet K x.layers₀.length x.layers₁.length c)
        else 0
    have hprof_mem : prof ∈ genProfilesFrom K x v.val 0 (2 ^ (2 * K)) := by
      apply (mem_genProfilesFrom_iff K x v.val (2 ^ (2 * K)) 0 prof).mpr
      refine ⟨by simp [prof], fun c hc ↦ ?_⟩
      simp only [prof, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hc, Option.map_some, Option.getD_some]
      split
      · rename_i hcan
        rw [← hcan, blockCount_encodeAnchorSet hK v, decode_encodeAnchorSet hK.1 hK.2]
        exact isNodeProfile_iff.mp hθ _
      · exact Nat.zero_le _
    have hθ_eq : (fun lam ↦ prof.getD (encodeAnchorSet K lam) 0) = θ := by
      funext lam
      have hlt := encodeAnchorSet_lt K lam
      simp only [prof, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, decode_encodeAnchorSet hK.1 hK.2, ↓reduceIte]
    have hvall := List.all_eq_true.mp (hall v.val (List.mem_range.mpr v.isLt)) prof hprof_mem
    rw [beq_iff_eq, evalProfileSide_eq_left hK v hprof_mem,
      evalProfileSide_eq_right hK v hprof_mem, hθ_eq] at hvall
    exact hvall

/-- **Theorem 5.1** (`thm:fixed_number_layers`, `special.tex:60-65`): If the number of layers in
both MSyDSs is bounded by a fixed constant `K`, then the MSyDS equivalence problem can be solved in
polynomial time (`Cslib.Complexity.P`) when all local functions are symmetric, even when each master
function is arbitrary. -/
theorem fixedLayerSymmetricEquiv_mem_P (K : ℕ) :
    FixedLayerSymmetricEquiv K ∈
      Cslib.Complexity.P (encSubtype encSymmetricPair (HasBoundedLayers K)) :=
  mem_P_subtype_of_decider (A := {x | x.toMSyDS₀.Equivalent x.toMSyDS₁})
    (decideFixedLayerEquiv K) (computableInPolyTime_decideFixedLayerEquiv K)
    (fun x hK ↦ decideFixedLayerEquiv_eq_true_iff K x hK)

/-! ### Part 3: Theorem 5.4 — Bounded threshold (`OR`) and bounded negative threshold (`AND`) -/

/-- All node thresholds in both threshold MSyDSs are at most `B` (`special.tex:242-245`). -/
def HasBoundedThresholds (B : ℕ) (x : ThresholdPairInstance) : Prop :=
  (∀ L ∈ x.layers₀, ∀ v : Fin x.numNodes, L.thresholdOf v.val ≤ B) ∧
  (∀ L ∈ x.layers₁, ∀ v : Fin x.numNodes, L.thresholdOf v.val ≤ B)

/-- Equivalence decision problem for threshold/`OR` MSyDSs with thresholds bounded by `B`. -/
def BoundedThresholdOrEquiv (B : ℕ) : Set (Subtype (HasBoundedThresholds B)) :=
  {x | x.1.toOrMSyDS₀.Equivalent x.1.toOrMSyDS₁}

/-- All node negative thresholds `(deg + 2) - t` in both threshold MSyDSs are at most `B`
(`special.tex:247-250`). -/
def HasBoundedNegThresholds (B : ℕ) (x : ThresholdPairInstance) : Prop :=
  (∀ L ∈ x.layers₀, ∀ v : Fin x.numNodes,
    negativeThreshold ((L.toGraph x.numNodes).degree v) (L.thresholdOf v.val) ≤ B) ∧
  (∀ L ∈ x.layers₁, ∀ v : Fin x.numNodes,
    negativeThreshold ((L.toGraph x.numNodes).degree v) (L.thresholdOf v.val) ≤ B)

/-- Equivalence decision problem for threshold/`AND` MSyDSs with negative thresholds bounded by
`B`. -/
def BoundedNegThresholdAndEquiv (B : ℕ) : Set (Subtype (HasBoundedNegThresholds B)) :=
  {x | x.1.toAndMSyDS₀.Equivalent x.1.toAndMSyDS₁}

/-- Configuration whose `true` nodes are exactly the indices listed in `S`. -/
def subsetConfig (n : ℕ) (S : List ℕ) : Config (Fin n) :=
  fun u ↦ decide (u.val ∈ S)

/-- Configuration whose `false` nodes are exactly the indices listed in `S`. -/
def complSubsetConfig (n : ℕ) (S : List ℕ) : Config (Fin n) :=
  fun u ↦ !decide (u.val ∈ S)

/-- Closed-neighborhood count of `v` under `subsetConfig n S`. -/
def closedNbrCountInSubset (n : ℕ) (edges : List (ℕ × ℕ)) (S : List ℕ) (v : ℕ) : ℕ :=
  (List.range n).countP fun u ↦ inClosedNbrBool edges v u && decide (u ∈ S)

/-- Local threshold layer evaluation at `v` under `subsetConfig n S`. -/
def evalThresholdLayerSubset (n : ℕ) (L : ThresholdLayerSpec) (S : List ℕ) (v : ℕ) : Bool :=
  decide (L.thresholds.getD v 0 ≤ closedNbrCountInSubset n L.edges S v)

/-- `OR`-master step evaluation at `v` under `subsetConfig n S`. -/
def evalThresholdOrSubset (n : ℕ) (layers : List ThresholdLayerSpec) (S : List ℕ) (v : ℕ) : Bool :=
  layers.any fun L ↦ evalThresholdLayerSubset n L S v

/-- Polynomial-time decider for Theorem 5.4(a) (and Corollary 5.5 `OR`): checks agreement on every
configuration with Hamming weight at most `B`. -/
def decideBoundedThresholdOrEquiv (B : ℕ) (x : ThresholdPairInstance) : Bool :=
  ((List.range x.numNodes).listsUpTo B).all fun S ↦
    (List.range x.numNodes).all fun v ↦
      evalThresholdOrSubset x.numNodes x.layers₀ S v ==
        evalThresholdOrSubset x.numNodes x.layers₁ S v

/-- Closed-neighborhood count of `v` under `complSubsetConfig n S`. -/
def closedNbrCountComplSubset (n : ℕ) (edges : List (ℕ × ℕ)) (S : List ℕ) (v : ℕ) : ℕ :=
  (List.range n).countP fun u ↦ inClosedNbrBool edges v u && !decide (u ∈ S)

/-- Local threshold layer evaluation at `v` under `complSubsetConfig n S`. -/
def evalThresholdLayerComplSubset (n : ℕ) (L : ThresholdLayerSpec) (S : List ℕ) (v : ℕ) : Bool :=
  decide (L.thresholds.getD v 0 ≤ closedNbrCountComplSubset n L.edges S v)

/-- `AND`-master step evaluation at `v` under `complSubsetConfig n S`. -/
def evalThresholdAndComplSubset (n : ℕ) (layers : List ThresholdLayerSpec) (S : List ℕ) (v : ℕ) :
    Bool :=
  layers.all fun L ↦ evalThresholdLayerComplSubset n L S v

/-- Polynomial-time decider for Theorem 5.4(b) (and Corollary 5.5 `AND`): checks agreement on every
configuration with at most `B` zeros. -/
def decideBoundedNegThresholdAndEquiv (B : ℕ) (x : ThresholdPairInstance) : Bool :=
  ((List.range x.numNodes).listsUpTo B).all fun S ↦
    (List.range x.numNodes).all fun v ↦
      evalThresholdAndComplSubset x.numNodes x.layers₀ S v ==
        evalThresholdAndComplSubset x.numNodes x.layers₁ S v

/-! #### Polynomial-time certification for Theorem 5.4(a) and 5.4(b) -/

private theorem computableInPolyTime_closedNbrCountInSubset {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {edges : γ → List (ℕ × ℕ)} {S : γ → List ℕ} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary)))
    (hS : ComputableInPolyTime S encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun p ↦ closedNbrCountInSubset (n p) (edges p) (S p) (v p))
      encIn encUnary := by
  unfold closedNbrCountInSubset
  have hrange : ComputableInPolyTime (fun p ↦ List.range (n p)) encIn (encList encUnary) :=
    range.comp hn
  have htest : ComputableInPolyTime
      (fun q : γ × ℕ ↦ inClosedNbrBool (edges q.1) (v q.1) q.2 && decide (q.2 ∈ S q.1))
      (encPair encIn encUnary) encBool := by
    have hin := computableInPolyTime_inClosedNbrBool
      (hedges.comp (fst encIn encUnary)) (hv.comp (fst encIn encUnary)) (snd encIn encUnary)
    have hmem := decide_mem (hS.comp (fst encIn encUnary)) (snd encIn encUnary)
    exact bool_and' hin hmem
  exact countPWithInput hrange htest

private theorem computableInPolyTime_evalThresholdOrSubset {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {layers : γ → List ThresholdLayerSpec} {S : γ → List ℕ} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hlayers : ComputableInPolyTime layers encIn (encList encThresholdLayer))
    (hS : ComputableInPolyTime S encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun p ↦ evalThresholdOrSubset (n p) (layers p) (S p) (v p))
      encIn encBool := by
  unfold evalThresholdOrSubset evalThresholdLayerSubset
  refine anyWithInput hlayers ?_
  have hthr : ComputableInPolyTime
      (fun q : γ × ThresholdLayerSpec ↦ q.2.thresholds.getD (v q.1) 0)
      (encPair encIn encThresholdLayer) encNat :=
    listGetDWithInput (encThresholdLayer_thresholds_polyTime (snd encIn encThresholdLayer))
      (hv.comp (fst encIn encThresholdLayer)) 0
  have hcnt : ComputableInPolyTime
      (fun q : γ × ThresholdLayerSpec ↦ closedNbrCountInSubset (n q.1) q.2.edges (S q.1) (v q.1))
      (encPair encIn encThresholdLayer) encNat :=
    unary_to_binary.comp (computableInPolyTime_closedNbrCountInSubset
      (hn.comp (fst encIn encThresholdLayer))
      (encThresholdLayer_edges_polyTime (snd encIn encThresholdLayer))
      (hS.comp (fst encIn encThresholdLayer))
      (hv.comp (fst encIn encThresholdLayer)))
  exact binary_le' hthr hcnt

/-- `decideBoundedThresholdOrEquiv B` is computable in polynomial time for every fixed `B`. -/
theorem computableInPolyTime_decideBoundedThresholdOrEquiv (B : ℕ) :
    ComputableInPolyTime (decideBoundedThresholdOrEquiv B) encThresholdPair encBool := by
  unfold decideBoundedThresholdOrEquiv
  have hlists : ComputableInPolyTime
      (fun x : ThresholdPairInstance ↦ (List.range x.numNodes).listsUpTo B)
      encThresholdPair (encList (encList encUnary)) :=
    ComputableInPolyTime.listsUpTo (range.comp (encThresholdPair_numNodes_polyTime id')) B
  refine allWithInput hlists ?_
  have hvRange : ComputableInPolyTime
      (fun p : ThresholdPairInstance × List ℕ ↦ List.range p.1.numNodes)
      (encPair encThresholdPair (encList encUnary)) (encList encUnary) :=
    range.comp (encThresholdPair_numNodes_polyTime (fst encThresholdPair (encList encUnary)))
  refine allWithInput hvRange ?_
  have hq := id' (encIn := encPair (encPair encThresholdPair (encList encUnary)) encUnary)
  have hx := hq.fst'.fst'
  have hS := hq.fst'.snd'
  have hv := hq.snd'
  have hn := encThresholdPair_numNodes_polyTime hx
  have h0 := computableInPolyTime_evalThresholdOrSubset hn (encThresholdPair_layers₀_polyTime hx)
    hS hv
  have h1 := computableInPolyTime_evalThresholdOrSubset hn (encThresholdPair_layers₁_polyTime hx)
    hS hv
  exact bool_beq_polyTime h0 h1

private theorem computableInPolyTime_closedNbrCountComplSubset {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {edges : γ → List (ℕ × ℕ)} {S : γ → List ℕ} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary)))
    (hS : ComputableInPolyTime S encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun p ↦ closedNbrCountComplSubset (n p) (edges p) (S p) (v p))
      encIn encUnary := by
  unfold closedNbrCountComplSubset
  have hrange : ComputableInPolyTime (fun p ↦ List.range (n p)) encIn (encList encUnary) :=
    range.comp hn
  have htest : ComputableInPolyTime
      (fun q : γ × ℕ ↦ inClosedNbrBool (edges q.1) (v q.1) q.2 && !decide (q.2 ∈ S q.1))
      (encPair encIn encUnary) encBool := by
    have hin := computableInPolyTime_inClosedNbrBool
      (hedges.comp (fst encIn encUnary)) (hv.comp (fst encIn encUnary)) (snd encIn encUnary)
    have hnmem := bool_not.comp (decide_mem (hS.comp (fst encIn encUnary)) (snd encIn encUnary))
    exact bool_and' hin hnmem
  exact countPWithInput hrange htest

private theorem computableInPolyTime_evalThresholdAndComplSubset {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {layers : γ → List ThresholdLayerSpec} {S : γ → List ℕ} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hlayers : ComputableInPolyTime layers encIn (encList encThresholdLayer))
    (hS : ComputableInPolyTime S encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun p ↦ evalThresholdAndComplSubset (n p) (layers p) (S p) (v p))
      encIn encBool := by
  unfold evalThresholdAndComplSubset evalThresholdLayerComplSubset
  refine allWithInput hlayers ?_
  have hthr : ComputableInPolyTime
      (fun q : γ × ThresholdLayerSpec ↦ q.2.thresholds.getD (v q.1) 0)
      (encPair encIn encThresholdLayer) encNat :=
    listGetDWithInput (encThresholdLayer_thresholds_polyTime (snd encIn encThresholdLayer))
      (hv.comp (fst encIn encThresholdLayer)) 0
  have hcnt : ComputableInPolyTime
      (fun q : γ × ThresholdLayerSpec ↦
        closedNbrCountComplSubset (n q.1) q.2.edges (S q.1) (v q.1))
      (encPair encIn encThresholdLayer) encNat :=
    unary_to_binary.comp (computableInPolyTime_closedNbrCountComplSubset
      (hn.comp (fst encIn encThresholdLayer))
      (encThresholdLayer_edges_polyTime (snd encIn encThresholdLayer))
      (hS.comp (fst encIn encThresholdLayer))
      (hv.comp (fst encIn encThresholdLayer)))
  exact binary_le' hthr hcnt

/-- `decideBoundedNegThresholdAndEquiv B` is computable in polynomial time for every fixed `B`. -/
theorem computableInPolyTime_decideBoundedNegThresholdAndEquiv (B : ℕ) :
    ComputableInPolyTime (decideBoundedNegThresholdAndEquiv B) encThresholdPair encBool := by
  unfold decideBoundedNegThresholdAndEquiv
  have hlists : ComputableInPolyTime
      (fun x : ThresholdPairInstance ↦ (List.range x.numNodes).listsUpTo B)
      encThresholdPair (encList (encList encUnary)) :=
    ComputableInPolyTime.listsUpTo (range.comp (encThresholdPair_numNodes_polyTime id')) B
  refine allWithInput hlists ?_
  have hvRange : ComputableInPolyTime
      (fun p : ThresholdPairInstance × List ℕ ↦ List.range p.1.numNodes)
      (encPair encThresholdPair (encList encUnary)) (encList encUnary) :=
    range.comp (encThresholdPair_numNodes_polyTime (fst encThresholdPair (encList encUnary)))
  refine allWithInput hvRange ?_
  have hq := id' (encIn := encPair (encPair encThresholdPair (encList encUnary)) encUnary)
  have hx := hq.fst'.fst'
  have hS := hq.fst'.snd'
  have hv := hq.snd'
  have hn := encThresholdPair_numNodes_polyTime hx
  have h0 := computableInPolyTime_evalThresholdAndComplSubset hn
    (encThresholdPair_layers₀_polyTime hx) hS hv
  have h1 := computableInPolyTime_evalThresholdAndComplSubset hn
    (encThresholdPair_layers₁_polyTime hx) hS hv
  exact bool_beq_polyTime h0 h1

/-! #### Semantic correctness for Theorem 5.4(a), Theorem 5.4(b), and Corollary 5.5 -/

private theorem closedNbrCountInSubset_eq (n : ℕ) (edges : List (ℕ × ℕ)) (S : List ℕ) (v : Fin n) :
    closedNbrCountInSubset n edges S v.val =
      closedNbrCount (edgeListToGraph n edges) (subsetConfig n S) v := by
  rw [closedNbrCountInSubset, countP_range_eq_card_filter_fin, closedNbrCount_eq_card_filter]
  congr 1
  ext u
  simp [subsetConfig, inClosedNbrBool_eq_true_iff]

private theorem evalThresholdLayerSubset_eq (n : ℕ) (L : ThresholdLayerSpec) (S : List ℕ)
    (v : Fin n) :
    evalThresholdLayerSubset n L S v.val =
      thresholdFn (L.toGraph n) v (L.thresholdOf v.val) (subsetConfig n S) := by
  rw [evalThresholdLayerSubset, ThresholdLayerSpec.toGraph_eq, ThresholdLayerSpec.thresholdOf_eq,
    thresholdFn_eq_decide, closedNbrCountInSubset_eq]

private theorem evalThresholdOrSubset_eq_step (n : ℕ) (layers : List ThresholdLayerSpec)
    (S : List ℕ) (v : Fin n) :
    evalThresholdOrSubset n layers S v.val =
      (toThresholdMSyDS n layers (fun _ ↦ orMaster _)).step (subsetConfig n S) v := by
  apply Bool.eq_iff_iff.mpr
  rw [evalThresholdOrSubset, toThresholdMSyDS_step, orMaster_eq_true_iff, List.any_eq_true]
  constructor
  · rintro ⟨L, hL, heval⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
    refine ⟨⟨i, hi⟩, ?_⟩
    rwa [← evalThresholdLayerSubset_eq]
  · rintro ⟨l, hl⟩
    refine ⟨layers[l.val], List.getElem_mem l.isLt, ?_⟩
    rwa [evalThresholdLayerSubset_eq]

private theorem closedNbrCountComplSubset_eq (n : ℕ) (edges : List (ℕ × ℕ)) (S : List ℕ)
    (v : Fin n) :
    closedNbrCountComplSubset n edges S v.val =
      closedNbrCount (edgeListToGraph n edges) (complSubsetConfig n S) v := by
  rw [closedNbrCountComplSubset, countP_range_eq_card_filter_fin, closedNbrCount_eq_card_filter]
  congr 1
  ext u
  simp [complSubsetConfig, inClosedNbrBool_eq_true_iff]

private theorem evalThresholdLayerComplSubset_eq (n : ℕ) (L : ThresholdLayerSpec) (S : List ℕ)
    (v : Fin n) :
    evalThresholdLayerComplSubset n L S v.val =
      thresholdFn (L.toGraph n) v (L.thresholdOf v.val) (complSubsetConfig n S) := by
  rw [evalThresholdLayerComplSubset, ThresholdLayerSpec.toGraph_eq,
    ThresholdLayerSpec.thresholdOf_eq, thresholdFn_eq_decide, closedNbrCountComplSubset_eq]

private theorem evalThresholdAndComplSubset_eq_step (n : ℕ) (layers : List ThresholdLayerSpec)
    (S : List ℕ) (v : Fin n) :
    evalThresholdAndComplSubset n layers S v.val =
      (toThresholdMSyDS n layers (fun _ ↦ andMaster _)).step (complSubsetConfig n S) v := by
  apply Bool.eq_iff_iff.mpr
  rw [evalThresholdAndComplSubset, toThresholdMSyDS_step, andMaster_eq_true_iff, List.all_eq_true]
  constructor
  · intro hall l
    rw [← evalThresholdLayerComplSubset_eq]
    exact hall layers[l.val] (List.getElem_mem l.isLt)
  · intro hall L hL
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
    rw [evalThresholdLayerComplSubset_eq]
    exact hall ⟨i, hi⟩

private theorem exists_list_subsetConfig_eq {n B : ℕ} (C : Config (Fin n))
    (hw : hammingWeight C ≤ B) :
    ∃ S ∈ (List.range n).listsUpTo B, subsetConfig n S = C := by
  let F : Finset (Fin n) := Finset.univ.filter fun u ↦ C u = true
  let S : List ℕ := F.toList.map Fin.val
  refine ⟨S, List.mem_listsUpTo.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    rwa [hammingWeight_eq_card_filter] at hw
  · intro a ha
    rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
    exact List.mem_range.mpr u.isLt
  · funext u
    apply Bool.eq_iff_iff.mpr
    simp only [subsetConfig, S, F, decide_eq_true_eq, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hwC, hval⟩
      rwa [Fin.ext hval.symm]
    · intro hCu
      exact ⟨u, hCu, rfl⟩

private theorem exists_list_complSubsetConfig_eq {n B : ℕ} (C : Config (Fin n))
    (hw : zeroWeight C ≤ B) :
    ∃ S ∈ (List.range n).listsUpTo B, complSubsetConfig n S = C := by
  let F : Finset (Fin n) := Finset.univ.filter fun u ↦ C u = false
  let S : List ℕ := F.toList.map Fin.val
  refine ⟨S, List.mem_listsUpTo.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    rwa [zeroWeight_eq_card_filter] at hw
  · intro a ha
    rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
    exact List.mem_range.mpr u.isLt
  · funext u
    apply Bool.eq_iff_iff.mpr
    simp only [complSubsetConfig, S, F, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hnot
      cases hCu : C u
      · exfalso; exact hnot ⟨u, hCu, rfl⟩
      · rfl
    · intro hCu
      rintro ⟨w, hwC, hval⟩
      have : w = u := Fin.ext hval
      subst this
      rw [hCu] at hwC
      exact Bool.noConfusion hwC

private theorem decideBoundedThresholdOrEquiv_iff_of_semBound (B : ℕ) (x : ThresholdPairInstance)
    (h0 : ∀ l v, ∃ t ≤ B, x.toOrMSyDS₀.localFn l v = thresholdFn (x.toOrMSyDS₀.graph l) v t)
    (h1 : ∀ l v, ∃ t ≤ B, x.toOrMSyDS₁.localFn l v = thresholdFn (x.toOrMSyDS₁.graph l) v t) :
    x.toOrMSyDS₀.Equivalent x.toOrMSyDS₁ ↔ decideBoundedThresholdOrEquiv B x = true := by
  have hor₀ : x.toOrMSyDS₀.AllOrMaster := (MSyDS.allOrMaster_iff _).mpr fun v ↦ by
    rw [ThresholdPairInstance.toOrMSyDS₀_eq, toThresholdMSyDS_masterFn]
  have hor₁ : x.toOrMSyDS₁.AllOrMaster := (MSyDS.allOrMaster_iff _).mpr fun v ↦ by
    rw [ThresholdPairInstance.toOrMSyDS₁_eq, toThresholdMSyDS_masterFn]
  rw [decideBoundedThresholdOrEquiv, List.all_eq_true]
  constructor
  · intro heq S _
    rw [List.all_eq_true]
    intro v hv
    have hvlt : v < x.numNodes := List.mem_range.mp hv
    rw [beq_iff_eq, evalThresholdOrSubset_eq_step x.numNodes x.layers₀ S ⟨v, hvlt⟩,
      evalThresholdOrSubset_eq_step x.numNodes x.layers₁ S ⟨v, hvlt⟩]
    rw [← ThresholdPairInstance.toOrMSyDS₀_eq, ← ThresholdPairInstance.toOrMSyDS₁_eq]
    exact congrFun ((MSyDS.equivalent_iff_step_eq _ _).mp heq (subsetConfig x.numNodes S)) ⟨v, hvlt⟩
  · intro hall
    by_contra hineq
    obtain ⟨C, hC, hw⟩ :=
      (inequivalent_iff_exists_witness_hammingWeight_le x.toOrMSyDS₀ x.toOrMSyDS₁ hor₀ hor₁ B
        h0 h1).mp hineq
    obtain ⟨S, hS, rfl⟩ := exists_list_subsetConfig_eq C hw
    rw [MSyDS.inequivalenceWitness_iff] at hC
    apply hC
    funext v
    have hv := List.all_eq_true.mp (hall S hS) v.val (List.mem_range.mpr v.isLt)
    rw [beq_iff_eq, evalThresholdOrSubset_eq_step x.numNodes x.layers₀ S v,
      evalThresholdOrSubset_eq_step x.numNodes x.layers₁ S v,
      ← ThresholdPairInstance.toOrMSyDS₀_eq, ← ThresholdPairInstance.toOrMSyDS₁_eq] at hv
    exact hv

private theorem decideBoundedNegThresholdAndEquiv_iff_of_semBound (B : ℕ)
    (x : ThresholdPairInstance)
    (h0 : ∀ l v, ∃ t : ℕ,
      negativeThreshold ((x.toAndMSyDS₀.graph l).degree v) t ≤ B ∧
      x.toAndMSyDS₀.localFn l v = thresholdFn (x.toAndMSyDS₀.graph l) v t)
    (h1 : ∀ l v, ∃ t : ℕ,
      negativeThreshold ((x.toAndMSyDS₁.graph l).degree v) t ≤ B ∧
      x.toAndMSyDS₁.localFn l v = thresholdFn (x.toAndMSyDS₁.graph l) v t) :
    x.toAndMSyDS₀.Equivalent x.toAndMSyDS₁ ↔ decideBoundedNegThresholdAndEquiv B x = true := by
  have hand₀ : x.toAndMSyDS₀.AllAndMaster := (MSyDS.allAndMaster_iff _).mpr fun v ↦ by
    rw [ThresholdPairInstance.toAndMSyDS₀_eq, toThresholdMSyDS_masterFn]
  have hand₁ : x.toAndMSyDS₁.AllAndMaster := (MSyDS.allAndMaster_iff _).mpr fun v ↦ by
    rw [ThresholdPairInstance.toAndMSyDS₁_eq, toThresholdMSyDS_masterFn]
  rw [decideBoundedNegThresholdAndEquiv, List.all_eq_true]
  constructor
  · intro heq S _
    rw [List.all_eq_true]
    intro v hv
    have hvlt : v < x.numNodes := List.mem_range.mp hv
    rw [beq_iff_eq, evalThresholdAndComplSubset_eq_step x.numNodes x.layers₀ S ⟨v, hvlt⟩,
      evalThresholdAndComplSubset_eq_step x.numNodes x.layers₁ S ⟨v, hvlt⟩,
      ← ThresholdPairInstance.toAndMSyDS₀_eq, ← ThresholdPairInstance.toAndMSyDS₁_eq]
    exact congrFun
      ((MSyDS.equivalent_iff_step_eq _ _).mp heq (complSubsetConfig x.numNodes S)) ⟨v, hvlt⟩
  · intro hall
    by_contra hineq
    obtain ⟨C, hC, hw⟩ :=
      (inequivalent_iff_exists_witness_zeroWeight_le x.toAndMSyDS₀ x.toAndMSyDS₁ hand₀ hand₁ B
        h0 h1).mp hineq
    obtain ⟨S, hS, rfl⟩ := exists_list_complSubsetConfig_eq C hw
    rw [MSyDS.inequivalenceWitness_iff] at hC
    apply hC
    funext v
    have hv := List.all_eq_true.mp (hall S hS) v.val (List.mem_range.mpr v.isLt)
    rw [beq_iff_eq, evalThresholdAndComplSubset_eq_step x.numNodes x.layers₀ S v,
      evalThresholdAndComplSubset_eq_step x.numNodes x.layers₁ S v,
      ← ThresholdPairInstance.toAndMSyDS₀_eq, ← ThresholdPairInstance.toAndMSyDS₁_eq] at hv
    exact hv

private theorem degree_eq_of_graph_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by
  subst h
  have : d₁ = d₂ := Subsingleton.elim _ _
  subst this
  rfl

/-- **Theorem 5.4(a)** (`thm:bounded_threshold`, `special.tex:241-245`): If all local functions are
threshold functions with maximum threshold bounded by a fixed constant `B` and all master functions
are `OR`, then the MSyDS equivalence problem belongs to `Cslib.Complexity.P`. -/
theorem boundedThresholdOrEquiv_mem_P (B : ℕ) :
    BoundedThresholdOrEquiv B ∈
      Cslib.Complexity.P (encSubtype encThresholdPair (HasBoundedThresholds B)) := by
  refine mem_P_subtype_of_decider (A := {x | x.toOrMSyDS₀.Equivalent x.toOrMSyDS₁})
    (decideBoundedThresholdOrEquiv B) (computableInPolyTime_decideBoundedThresholdOrEquiv B)
    (fun x hB ↦ ?_)
  refine decideBoundedThresholdOrEquiv_iff_of_semBound B x ?_ ?_
  · intro l v
    refine ⟨(x.layers₀[l.val]).thresholdOf v.val, hB.1 _ (List.getElem_mem l.isLt) v, ?_⟩
    rw [ThresholdPairInstance.toOrMSyDS₀_eq, toThresholdMSyDS_localFn, toThresholdMSyDS_graph]
  · intro l v
    refine ⟨(x.layers₁[l.val]).thresholdOf v.val, hB.2 _ (List.getElem_mem l.isLt) v, ?_⟩
    rw [ThresholdPairInstance.toOrMSyDS₁_eq, toThresholdMSyDS_localFn, toThresholdMSyDS_graph]

/-- **Theorem 5.4(b)** (`thm:bounded_threshold`, `special.tex:247-251`): If all local functions are
threshold functions with maximum negative threshold bounded by a fixed constant `B` and all master
functions are `AND`, then the MSyDS equivalence problem belongs to `Cslib.Complexity.P`. -/
theorem boundedNegThresholdAndEquiv_mem_P (B : ℕ) :
    BoundedNegThresholdAndEquiv B ∈
      Cslib.Complexity.P (encSubtype encThresholdPair (HasBoundedNegThresholds B)) := by
  refine mem_P_subtype_of_decider (A := {x | x.toAndMSyDS₀.Equivalent x.toAndMSyDS₁})
    (decideBoundedNegThresholdAndEquiv B)
    (computableInPolyTime_decideBoundedNegThresholdAndEquiv B) (fun x hB ↦ ?_)
  refine decideBoundedNegThresholdAndEquiv_iff_of_semBound B x ?_ ?_
  · intro l v
    refine ⟨(x.layers₀[l.val]).thresholdOf v.val, ?_, ?_⟩
    · have h := hB.1 _ (List.getElem_mem l.isLt) v
      have hdeg := degree_eq_of_graph_eq
        (show x.toAndMSyDS₀.graph l = (x.layers₀[l.val]).toGraph x.numNodes by
          rw [ThresholdPairInstance.toAndMSyDS₀_eq, toThresholdMSyDS_graph]) v
      rwa [hdeg]
    · rw [ThresholdPairInstance.toAndMSyDS₀_eq, toThresholdMSyDS_localFn, toThresholdMSyDS_graph]
  · intro l v
    refine ⟨(x.layers₁[l.val]).thresholdOf v.val, ?_, ?_⟩
    · have h := hB.2 _ (List.getElem_mem l.isLt) v
      have hdeg := degree_eq_of_graph_eq
        (show x.toAndMSyDS₁.graph l = (x.layers₁[l.val]).toGraph x.numNodes by
          rw [ThresholdPairInstance.toAndMSyDS₁_eq, toThresholdMSyDS_graph]) v
      rwa [hdeg]
    · rw [ThresholdPairInstance.toAndMSyDS₁_eq, toThresholdMSyDS_localFn, toThresholdMSyDS_graph]

/-! ### Part 4: Corollary 5.5 — Bounded maximum node degree -/

/-- Every node in every layer of both threshold MSyDSs has degree at most `Δ`
(`special.tex:270-275`). -/
def HasBoundedDegree (Δ : ℕ) (x : ThresholdPairInstance) : Prop :=
  (∀ L ∈ x.layers₀, ∀ v : Fin x.numNodes, (L.toGraph x.numNodes).degree v ≤ Δ) ∧
  (∀ L ∈ x.layers₁, ∀ v : Fin x.numNodes, (L.toGraph x.numNodes).degree v ≤ Δ)

/-- Equivalence decision problem for threshold/`OR` MSyDSs with maximum node degree at most `Δ`. -/
def BoundedDegreeThresholdOrEquiv (Δ : ℕ) : Set (Subtype (HasBoundedDegree Δ)) :=
  {x | x.1.toOrMSyDS₀.Equivalent x.1.toOrMSyDS₁}

/-- Equivalence decision problem for threshold/`AND` MSyDSs with maximum node degree at most `Δ`. -/
def BoundedDegreeThresholdAndEquiv (Δ : ℕ) : Set (Subtype (HasBoundedDegree Δ)) :=
  {x | x.1.toAndMSyDS₀.Equivalent x.1.toAndMSyDS₁}

private theorem thresholdFn_eq_min_of_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} {Δ : ℕ} (hdeg : G.degree v ≤ Δ) (t : ℕ) :
    thresholdFn G v t = thresholdFn G v (min t (Δ + 2)) := by
  funext C
  apply Bool.eq_iff_iff.mpr
  rw [thresholdFn_eq_true_iff, thresholdFn_eq_true_iff]
  have hcnt : closedNbrCount G C v ≤ Δ + 1 := by
    have hle : closedNbrCount G C v ≤ (closedNbr G v).card := by
      rw [closedNbrCount_eq_card_filter]
      exact Finset.card_filter_le _ _
    rw [card_closedNbr] at hle
    omega
  omega

/-- **Corollary 5.5 (`OR` case)** (`thm:bounded_node_degree`, `special.tex:270-275`): If the maximum
node degree of every layer graph is bounded by a fixed constant `Δ`, then the equivalence problem
for threshold/`OR` MSyDSs belongs to `Cslib.Complexity.P`. -/
theorem boundedDegreeThresholdOrEquiv_mem_P (Δ : ℕ) :
    BoundedDegreeThresholdOrEquiv Δ ∈
      Cslib.Complexity.P (encSubtype encThresholdPair (HasBoundedDegree Δ)) := by
  refine mem_P_subtype_of_decider (A := {x | x.toOrMSyDS₀.Equivalent x.toOrMSyDS₁})
    (decideBoundedThresholdOrEquiv (Δ + 2))
    (computableInPolyTime_decideBoundedThresholdOrEquiv (Δ + 2)) (fun x hΔ ↦ ?_)
  refine decideBoundedThresholdOrEquiv_iff_of_semBound (Δ + 2) x ?_ ?_
  · intro l v
    refine ⟨min ((x.layers₀[l.val]).thresholdOf v.val) (Δ + 2), Nat.min_le_right _ _, ?_⟩
    rw [ThresholdPairInstance.toOrMSyDS₀_eq, toThresholdMSyDS_localFn, toThresholdMSyDS_graph]
    exact thresholdFn_eq_min_of_degree_le _ (hΔ.1 _ (List.getElem_mem l.isLt) v) _
  · intro l v
    refine ⟨min ((x.layers₁[l.val]).thresholdOf v.val) (Δ + 2), Nat.min_le_right _ _, ?_⟩
    rw [ThresholdPairInstance.toOrMSyDS₁_eq, toThresholdMSyDS_localFn, toThresholdMSyDS_graph]
    exact thresholdFn_eq_min_of_degree_le _ (hΔ.2 _ (List.getElem_mem l.isLt) v) _

/-- **Corollary 5.5 (`AND` case)** (`thm:bounded_node_degree`, `special.tex:270-275`): If the
maximum node degree of every layer graph is bounded by a fixed constant `Δ`, then the equivalence
problem for threshold/`AND` MSyDSs belongs to `Cslib.Complexity.P`. -/
theorem boundedDegreeThresholdAndEquiv_mem_P (Δ : ℕ) :
    BoundedDegreeThresholdAndEquiv Δ ∈
      Cslib.Complexity.P (encSubtype encThresholdPair (HasBoundedDegree Δ)) := by
  refine mem_P_subtype_of_decider (A := {x | x.toAndMSyDS₀.Equivalent x.toAndMSyDS₁})
    (decideBoundedNegThresholdAndEquiv (Δ + 2))
    (computableInPolyTime_decideBoundedNegThresholdAndEquiv (Δ + 2)) (fun x hΔ ↦ ?_)
  refine decideBoundedNegThresholdAndEquiv_iff_of_semBound (Δ + 2) x ?_ ?_
  · intro l v
    refine ⟨(x.layers₀[l.val]).thresholdOf v.val, ?_, ?_⟩
    · have hdeg := hΔ.1 _ (List.getElem_mem l.isLt) v
      have hdeg_eq := degree_eq_of_graph_eq
        (show x.toAndMSyDS₀.graph l = (x.layers₀[l.val]).toGraph x.numNodes by
          rw [ThresholdPairInstance.toAndMSyDS₀_eq, toThresholdMSyDS_graph]) v
      rw [hdeg_eq, negativeThreshold_eq]
      omega
    · rw [ThresholdPairInstance.toAndMSyDS₀_eq, toThresholdMSyDS_localFn, toThresholdMSyDS_graph]
  · intro l v
    refine ⟨(x.layers₁[l.val]).thresholdOf v.val, ?_, ?_⟩
    · have hdeg := hΔ.2 _ (List.getElem_mem l.isLt) v
      have hdeg_eq := degree_eq_of_graph_eq
        (show x.toAndMSyDS₁.graph l = (x.layers₁[l.val]).toGraph x.numNodes by
          rw [ThresholdPairInstance.toAndMSyDS₁_eq, toThresholdMSyDS_graph]) v
      rw [hdeg_eq, negativeThreshold_eq]
      omega
    · rw [ThresholdPairInstance.toAndMSyDS₁_eq, toThresholdMSyDS_localFn, toThresholdMSyDS_graph]

end Papers.arxiv_2503_12684
