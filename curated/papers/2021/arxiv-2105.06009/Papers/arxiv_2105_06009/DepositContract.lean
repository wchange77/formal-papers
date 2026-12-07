module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Cassez, "Verification of the
   Incremental Merkle Tree Algorithm with Dafny", arXiv:2105.06009,
   https://arxiv.org/abs/2105.06009. Original paper copyright (c) 2021 Franck Cassez, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06009.RecursiveAlgorithms

/-!
# Deposit Smart Contract Algorithms, Optimisations, and Worked Examples

This module formalizes the imperative Deposit Smart Contract (DSC) algorithms (`init_zero_hashes`,
`constructor`, `get_deposit_root`, and `deposit`), their total-correctness and memory-safety
proofs (Section 4, Listings A.6 and A.7), the two provably correct algorithmic optimisations
from Section 5 (arbitrary initial `branch` invariance and Solidity loop-guard elimination /
`assert(false)` unreachability for Listing A.8), linear time/space complexity bounds (Section 2
IMTP), and the Figure 1 worked examples and joint-hypothesis non-vacuity witnesses for Franck
Cassez, *Verification of the Incremental Merkle Tree Algorithm with Dafny* (`arXiv:2105.06009`).

## Main definitions

* `Papers.arxiv_2105_06009.DepositState`, `Papers.arxiv_2105_06009.AreSiblingsAtIndex`,
  `Papers.arxiv_2105_06009.DepositState.Valid`: state and class invariant of the DSC.
* `Papers.arxiv_2105_06009.initZeroHashes`, `Papers.arxiv_2105_06009.initDepositState`:
  iterative `init_zero_hashes` and `constructor` accepting an arbitrary initial `branch`.
* `Papers.arxiv_2105_06009.getDepositRoot`: imperative `get_deposit_root()` loop (Listing A.6).
* `Papers.arxiv_2105_06009.deposit`, `Papers.arxiv_2105_06009.depositSeq`: simplified
  imperative `deposit(v)` loop (Listing A.7) and iterated deposit sequences.
* `Papers.arxiv_2105_06009.depositSolidity`,
  `Papers.arxiv_2105_06009.depositSolidityPlusOne`: original guarded Solidity DSC `deposit`
  algorithm with explicit `assert(false)` (`none`) failure branch (Section 5, Listing A.8).

## Main results

* `Papers.arxiv_2105_06009.initDepositState_valid`: constructor correctness for ANY initial
  `branch` of length `treeHeight` (Section 5, Optimisation 1).
* `Papers.arxiv_2105_06009.getDepositRoot_eq_buildMerkle_rootVal`: total correctness of
  `get_deposit_root()` (Listing A.6).
* `Papers.arxiv_2105_06009.depositLoop_inBounds_and_eq_insertValueWithIndex` and
  `Papers.arxiv_2105_06009.deposit_valid`: memory safety, loop invariant, and total
  correctness of `deposit(v)` (Listing A.7).
* `Papers.arxiv_2105_06009.depositSeq_getDepositRoot_eq_buildMerkle`: end-to-end incremental
  correctness from any initial `branch` after any sequence of `< 2 ^ treeHeight` deposits.
* `Papers.arxiv_2105_06009.depositSolidity_eq_some_deposit` and
  `Papers.arxiv_2105_06009.depositSolidityPlusOne_eq_some_deposit`: proof that the loop guard
  `C1` never fails, `assert(false)` is unreachable, and Listing A.7 is semantically equivalent
  to the original Solidity algorithm of Listing A.8 (Section 5, Optimisation 2).
-/

public section

namespace Papers.arxiv_2105_06009

open Cslib.BitString

universe u

variable {α : Type u}

/-! ### Deposit Smart Contract state and invariants (Section 4) -/

private theorem getD_eq_getElem {l : List α} {i : ℕ} {d : α} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- State of the Ethereum 2.0 Deposit Smart Contract (`DepositSmart.dfy`, Section 4).
`branch` and `zeroHashes` are indexed bottom-up (`branch[0]` and `zeroHashes[0]` correspond to
level `0`, as in Figure 1 and Listings A.6–A.7), while `values` is the ghost history of all
deposited values. -/
@[ext]
structure DepositState (α : Type u) : Type u where
  /-- Number of inserted deposits (`count`). -/
  count : ℕ
  /-- Left-sibling cache indexed bottom-up (`branch`). -/
  branch : List α
  /-- Precomputed zero-subtree hashes indexed bottom-up (`zero_hashes`). -/
  zeroHashes : List α
  /-- Ghost list of deposited values (`values`). -/
  values : List α
  deriving DecidableEq, Repr

/-- Sibling invariant `areSiblingsAtIndex(k, t, branch, zero_hashes)` (Listing A.7):
the top-down reversals `branch.reverse` (`rBranch` in `DepositSmart.dfy`) and
`zeroHashes.reverse` hold the left and right siblings along the path `natToBitList k t.height`
in `t`. -/
def AreSiblingsAtIndex (t : Tree α) (k : ℕ) (branch zeroHashes : List α) : Prop :=
  HasSiblingsOnPath t (natToBitList k t.height) branch.reverse zeroHashes.reverse

/-- Full class invariant `Valid` of the Deposit Smart Contract for tree height `treeHeight`
(Section 4, `DepositSmart.dfy`). -/
structure DepositState.Valid (hash : α → α → α) (zero : α) (treeHeight : ℕ)
    (s : DepositState α) : Prop where
  /-- `count` tracks the number of inserted values. -/
  count_eq : s.count = s.values.length
  /-- At most `2 ^ treeHeight - 1` deposits are present so index `count` is a valid leaf. -/
  count_lt : s.count < 2 ^ treeHeight
  /-- `branch` has length `treeHeight`. -/
  branch_length : s.branch.length = treeHeight
  /-- `zeroHashes` holds `[zero^0, ..., zero^(treeHeight - 1)]`. -/
  zeroHashes_eq : s.zeroHashes = Papers.arxiv_2105_06009.zeroHashes hash zero treeHeight
  /-- `branch` and `zeroHashes` hold the siblings along the path to leaf `count`. -/
  siblings : AreSiblingsAtIndex (buildMerkle hash zero treeHeight s.values) s.count
    s.branch s.zeroHashes

/-! ### Initialization (`init_zero_hashes` and `constructor`, Section 4 and Section 5) -/

private def initZeroHashesLoop (hash : α → α → α) : ℕ → α → List α
  | 0, _ => []
  | n + 1, cur => cur :: initZeroHashesLoop hash n (hash cur cur)

/-- Iterative computation of `zero_hashes` (`init_zero_hashes()`, Section 4). -/
def initZeroHashes (hash : α → α → α) (zero : α) (treeHeight : ℕ) : List α :=
  initZeroHashesLoop hash treeHeight zero

private theorem initZeroHashesLoop_eq (hash : α → α → α) (zero : α) (n k : ℕ) :
    initZeroHashesLoop hash n (zeroHash hash zero k) =
      (List.range n).map (fun j => zeroHash hash zero (k + j)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [initZeroHashesLoop, ← zeroHash_succ hash zero k, ih (k + 1), List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1
    omega

/-- `initZeroHashes` computes the exact specification `zeroHashes hash zero treeHeight`. -/
theorem initZeroHashes_eq_zeroHashes (hash : α → α → α) (zero : α) (treeHeight : ℕ) :
    initZeroHashes hash zero treeHeight = zeroHashes hash zero treeHeight := by
  conv_lhs => rw [initZeroHashes, ← zeroHash_zero hash zero, initZeroHashesLoop_eq]
  apply List.ext_getElem
  · simp [length_zeroHashes]
  · intro i hi hi'
    rw [getElem_zeroHashes hash zero treeHeight i hi']
    simp

/-- Constructor of the Deposit Smart Contract (`constructor`, Section 4), taking an arbitrary
initial `branch` vector of length `treeHeight` (Section 5, Optimisation 1). -/
def initDepositState (hash : α → α → α) (zero : α) (treeHeight : ℕ)
    (initBranch : List α) : DepositState α :=
  { count := 0
    branch := initBranch
    zeroHashes := initZeroHashes hash zero treeHeight
    values := [] }

/-- Section 5, Optimisation 1: the DSC constructor establishes `DepositState.Valid` for **any**
initial value of `initBranch` of length `treeHeight` (no zero-initialization of `branch` is
needed). -/
theorem initDepositState_valid (hash : α → α → α) (zero : α) (treeHeight : ℕ)
    {initBranch : List α} (hbranch : initBranch.length = treeHeight) :
    (initDepositState hash zero treeHeight initBranch).Valid hash zero treeHeight := by
  refine
    { count_eq := rfl
      count_lt := Nat.two_pow_pos treeHeight
      branch_length := hbranch
      zeroHashes_eq := initZeroHashes_eq_zeroHashes hash zero treeHeight
      siblings := ?_ }
  rw [AreSiblingsAtIndex, buildMerkle_height]
  dsimp only [initDepositState]
  rw [initZeroHashes_eq_zeroHashes]
  exact hasSiblingsOnPath_buildMerkle_nil hash zero treeHeight (by simp [hbranch])

/-! ### `get_deposit_root()` loop, invariant, memory safety, and correctness (Listing A.6) -/

/-- Imperative `while h < TREE_HEIGHT` loop of `get_deposit_root()` (Listing A.6). -/
def getDepositRootLoop (hash : α → α → α) (branch zeroHashes : List α)
    (treeHeight h size : ℕ) (r : α) : α :=
  if _hh : h < treeHeight then
    let r' :=
      if size % 2 = 1 then
        hash (branch.getD h r) r
      else
        hash r (zeroHashes.getD h r)
    getDepositRootLoop hash branch zeroHashes treeHeight (h + 1) (size / 2) r'
  else
    r
termination_by treeHeight - h

/-- Implemented DSC method `get_deposit_root()` (Listing A.6). -/
def getDepositRoot (hash : α → α → α) (zero : α) (treeHeight : ℕ)
    (s : DepositState α) : α :=
  getDepositRootLoop hash s.branch s.zeroHashes treeHeight 0 s.count zero

/-- Number of hash evaluations performed by `getDepositRootLoop`. -/
def getDepositRootSteps (treeHeight h : ℕ) : ℕ :=
  if _hh : h < treeHeight then 1 + getDepositRootSteps treeHeight (h + 1) else 0
termination_by treeHeight - h

/-- `get_deposit_root()` performs exactly `treeHeight` loop iterations / hash evaluations
(linear time in tree height, Section 2 IMTP). -/
theorem getDepositRootSteps_eq (treeHeight h : ℕ) (hh : h ≤ treeHeight) :
    getDepositRootSteps treeHeight h = treeHeight - h := by
  induction hn : treeHeight - h generalizing h with
  | zero =>
    rw [getDepositRootSteps]
    have hge : ¬ h < treeHeight := by omega
    simp [hge]
  | succ n ih =>
    rw [getDepositRootSteps]
    have hlt : h < treeHeight := by omega
    simp only [hlt, ↓reduceDIte]
    have hsub : treeHeight - (h + 1) = n := by omega
    rw [ih (h + 1) (by omega) hsub]
    omega

private theorem take_reverse_dropLast {l : List α} {m : ℕ} (hm : m + 1 ≤ l.length) :
    (l.reverse.take (m + 1)).dropLast = l.reverse.take m := by
  have hlt : m < l.reverse.length := by rw [List.length_reverse]; omega
  rw [List.take_succ_eq_append_getElem hlt, List.dropLast_concat]

private theorem take_reverse_getLastD {l : List α} {m : ℕ} {d : α} (hm : m + 1 ≤ l.length) :
    (l.reverse.take (m + 1)).getLastD d = l[l.length - 1 - m]'(by omega) := by
  have hlt : m < l.reverse.length := by rw [List.length_reverse]; omega
  rw [List.take_succ_eq_append_getElem hlt, List.getLastD_concat, List.getElem_reverse hlt]

/-- Main loop invariant of `get_deposit_root()` (Listing A.6, with `rBranch = branch.reverse` and
`rZero = zeroHashes.reverse`): at every iteration `h ≤ treeHeight`, the remaining loop computes
`computeRootUpWithIndex (treeHeight - h) size (rBranch.take (treeHeight - h)) ... r`. -/
theorem getDepositRootLoop_eq_computeRootUpWithIndex (hash : α → α → α)
    {branch zeroHashes : List α} {treeHeight : ℕ}
    (hb : branch.length = treeHeight) (hz : zeroHashes.length = treeHeight)
    (h size : ℕ) (r : α) (hh : h ≤ treeHeight) :
    getDepositRootLoop hash branch zeroHashes treeHeight h size r =
      computeRootUpWithIndex hash (treeHeight - h) size
        (branch.reverse.take (treeHeight - h))
        (zeroHashes.reverse.take (treeHeight - h)) r := by
  induction hn : treeHeight - h generalizing h size r with
  | zero =>
    rw [getDepositRootLoop]
    have hge : ¬ h < treeHeight := by omega
    simp [hge]
  | succ n ih =>
    have hlt : h < treeHeight := by omega
    rw [getDepositRootLoop]
    simp only [hlt, ↓reduceDIte]
    have hsub : treeHeight - (h + 1) = n := by omega
    have htake_b_drop : (branch.reverse.take (n + 1)).dropLast = branch.reverse.take n :=
      take_reverse_dropLast (by omega)
    have htake_z_drop : (zeroHashes.reverse.take (n + 1)).dropLast = zeroHashes.reverse.take n :=
      take_reverse_dropLast (by omega)
    have htake_b_last : (branch.reverse.take (n + 1)).getLastD r = branch.getD h r := by
      rw [take_reverse_getLastD (by omega), getD_eq_getElem (by omega)]
      congr 1
      omega
    have htake_z_last : (zeroHashes.reverse.take (n + 1)).getLastD r = zeroHashes.getD h r := by
      rw [take_reverse_getLastD (by omega), getD_eq_getElem (by omega)]
      congr 1
      omega
    rw [computeRootUpWithIndex_succ, htake_b_drop, htake_z_drop, htake_b_last, htake_z_last]
    by_cases hodd : size % 2 = 1
    · have hne : ¬ size % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte]
      have hres := ih (h + 1) (size / 2) (hash (branch.getD h r) r) (by omega) hsub
      simpa [hsub] using hres
    · have heven : size % 2 = 0 := by omega
      simp only [heven, ↓reduceIte]
      have hres := ih (h + 1) (size / 2) (hash r (zeroHashes.getD h r)) (by omega) hsub
      simpa [hsub] using hres

/-- Total correctness of `get_deposit_root()` (Listing A.6 postcondition):
for any valid DSC state `s`, `getDepositRoot hash zero treeHeight s` returns the root hash of
`buildMerkle hash zero treeHeight s.values`. -/
theorem getDepositRoot_eq_buildMerkle_rootVal {hash : α → α → α} {zero : α} {treeHeight : ℕ}
    {s : DepositState α} (hval : s.Valid hash zero treeHeight) :
    getDepositRoot hash zero treeHeight s =
      (buildMerkle hash zero treeHeight s.values).rootVal := by
  have hz_len : s.zeroHashes.length = treeHeight := by
    rw [hval.zeroHashes_eq, length_zeroHashes]
  rw [getDepositRoot, getDepositRootLoop_eq_computeRootUpWithIndex hash hval.branch_length hz_len
    0 s.count zero (Nat.zero_le _)]
  simp only [Nat.sub_zero]
  rw [List.take_of_length_le (by rw [List.length_reverse, hval.branch_length]),
    List.take_of_length_le (by rw [List.length_reverse, hz_len])]
  rw [computeRootUpWithIndex_eq_computeRootUp hash treeHeight s.count zero
    (by rw [List.length_reverse, hval.branch_length])
    (by rw [List.length_reverse, hz_len]) hval.count_lt]
  have hsib : HasSiblingsOnPath (buildMerkle hash zero treeHeight s.values)
      (natToBitList s.values.length treeHeight) s.branch.reverse
      (zeroHashes hash zero treeHeight).reverse := by
    have h := hval.siblings
    rw [AreSiblingsAtIndex, buildMerkle_height, hval.count_eq, hval.zeroHashes_eq] at h
    exact h
  rw [hval.count_eq, hval.zeroHashes_eq]
  exact (computeRootUp_buildMerkle_eq_rootVal (hval.count_eq ▸ hval.count_lt) hsib).symm

/-! ### `deposit(v)` loop, memory safety, invariant, and correctness (Listing A.7) -/

/-- Imperative `while size % 2 == 1` loop of the simplified `deposit(v)` method (Listing A.7).
Returns `(i, value)` where `branch[i] := value` is executed upon exit. Terminates by `size`
(`decreases size`). -/
def depositLoop (hash : α → α → α) (branch : List α) (i size : ℕ) (value : α) : ℕ × α :=
  if _hodd : size % 2 = 1 then
    depositLoop hash branch (i + 1) (size / 2) (hash (branch.getD i value) value)
  else
    (i, value)
termination_by size

/-- Simplified imperative DSC method `deposit(v)` (Listing A.7). -/
def deposit (hash : α → α → α) (s : DepositState α) (v : α) : DepositState α :=
  let res := depositLoop hash s.branch 0 s.count v
  { count := s.count + 1
    branch := s.branch.set res.1 res.2
    zeroHashes := s.zeroHashes
    values := s.values ++ [v] }

/-- Memory safety and main loop invariant of `deposit(v)` (Listing A.7, lines 976–987):
for `|branch| = |right| = treeHeight`, `i < treeHeight`, and `size < 2 ^ (treeHeight - i) - 1`,
`depositLoop` terminates at an index `iFinal` satisfying `i ≤ iFinal < treeHeight` (so every
array read `branch[j]` for `i ≤ j < iFinal` and the final write `branch[iFinal] := valFinal`
are strictly in-bounds), and `(branch.set iFinal valFinal).reverse` satisfies the exact
functional invariant via `insertValueWithIndex`. -/
theorem depositLoop_inBounds_and_eq_insertValueWithIndex (hash : α → α → α)
    {branch right : List α} {treeHeight : ℕ}
    (hb : branch.length = treeHeight) (hr : right.length = treeHeight)
    (i size : ℕ) (value : α)
    (hi : i < treeHeight) (hsize : size < 2 ^ (treeHeight - i) - 1) :
    let res := depositLoop hash branch i size value
    (i ≤ res.1 ∧ res.1 < treeHeight) ∧
      (branch.set res.1 res.2).reverse =
        insertValueWithIndex hash (treeHeight - i) size
          (branch.reverse.take (treeHeight - i))
          (right.reverse.take (treeHeight - i)) value ++
          branch.reverse.drop (treeHeight - i) := by
  induction size using Nat.strong_induction_on generalizing i value with
  | ind size ih =>
    rw [depositLoop]
    by_cases hodd : size % 2 = 1
    · simp only [hodd, ↓reduceDIte]
      have hsub_ge2 : 2 ≤ treeHeight - i := by
        by_contra hlt2
        have h1 : treeHeight - i = 1 := by omega
        rw [h1] at hsize
        simp at hsize
        omega
      have hi1 : i + 1 < treeHeight := by omega
      have hpow_step : 2 ^ (treeHeight - i) = 2 * 2 ^ (treeHeight - (i + 1)) := by
        rw [show treeHeight - i = (treeHeight - (i + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hsize' : size / 2 < 2 ^ (treeHeight - (i + 1)) - 1 := by omega
      have hlt_size : size / 2 < size := by omega
      have hrec := ih (size / 2) hlt_size (i + 1) (hash (branch.getD i value) value) hi1 hsize'
      refine ⟨⟨by omega, hrec.1.2⟩, ?_⟩
      rw [hrec.2]
      obtain ⟨m, hm⟩ : ∃ m, treeHeight - i = m + 2 := ⟨treeHeight - i - 2, by omega⟩
      have hm1 : treeHeight - (i + 1) = m + 1 := by omega
      rw [hm, hm1, insertValueWithIndex_add_two]
      have hne0 : ¬ size % 2 = 0 := by omega
      simp only [hne0, ↓reduceIte]
      have htake_b_drop :
          (branch.reverse.take (m + 2)).dropLast = branch.reverse.take (m + 1) :=
        take_reverse_dropLast (by omega)
      have htake_r_drop :
          (right.reverse.take (m + 2)).dropLast = right.reverse.take (m + 1) :=
        take_reverse_dropLast (by omega)
      have htake_b_last :
          (branch.reverse.take (m + 2)).getLastD value = branch.getD i value := by
        rw [take_reverse_getLastD (by omega), getD_eq_getElem (by omega)]
        congr 1
        omega
      rw [htake_b_drop, htake_r_drop, htake_b_last]
      have hdrop_split :
          branch.reverse.drop (m + 1) =
            branch.getD i value :: branch.reverse.drop (m + 2) := by
        have hidx_rev : m + 1 < branch.reverse.length := by rw [List.length_reverse]; omega
        rw [List.drop_eq_getElem_cons hidx_rev, List.getElem_reverse hidx_rev,
          getD_eq_getElem (by omega)]
        congr 2
        omega
      rw [hdrop_split, List.append_assoc, List.singleton_append]
    · simp only [hodd, ↓reduceDIte]
      have heven : size % 2 = 0 := by omega
      refine ⟨⟨le_refl i, hi⟩, ?_⟩
      have hsub_ge1 : 1 ≤ treeHeight - i := by omega
      have hset_rev : (branch.set i value).reverse =
          branch.reverse.take (treeHeight - i - 1) ++ [value] ++
            branch.reverse.drop (treeHeight - i) := by
        apply List.ext_getElem
        · simp [hb]; omega
        · intro j hj₁ hj₂
          have hj_h : j < treeHeight := by simpa [hb] using hj₁
          rw [List.getElem_reverse hj₁]
          simp only [List.length_set, hb]
          by_cases hlt : j < treeHeight - i - 1
          · rw [List.getElem_append_left (by simp [hb]; omega),
              List.getElem_append_left (by simp [hb]; omega),
              List.getElem_take, List.getElem_reverse (by simp [hb]; omega),
              List.getElem_set_ne (by omega)]
            congr 1; omega
          · by_cases heq : j = treeHeight - i - 1
            · rw [List.getElem_append_left (by simp [hb]; omega),
                List.getElem_append_right (by simp [hb]; omega)]
              have hidx_eq : treeHeight - 1 - (treeHeight - i - 1) = i := by omega
              have hmin : min (treeHeight - i - 1) treeHeight = treeHeight - i - 1 :=
                Nat.min_eq_left (by omega)
              simp only [List.length_take, List.length_reverse, hb, hmin, heq,
                Nat.sub_self, List.getElem_cons_zero]
              simp only [hidx_eq, List.getElem_set_self]
            · rw [List.getElem_append_right (by simp [hb]; omega),
                List.getElem_drop, List.getElem_reverse (by simp [hb]; omega),
                List.getElem_set_ne (by omega)]
              simp only [List.length_append, List.length_take, List.length_reverse,
                List.length_singleton, hb]
              congr 1; omega
      rw [hset_rev]
      rcases (show treeHeight - i = 1 ∨ 2 ≤ treeHeight - i by omega) with h1 | h2
      · rw [h1, insertValueWithIndex_one]
        simp [heven]
      · obtain ⟨m, hm⟩ : ∃ m, treeHeight - i = m + 2 := ⟨treeHeight - i - 2, by omega⟩
        rw [hm, insertValueWithIndex_add_two]
        simp only [heven, ↓reduceIte]
        have hdrop : (branch.reverse.take (m + 2)).dropLast = branch.reverse.take (m + 1) :=
          take_reverse_dropLast (by omega)
        rw [hdrop]
        simp

/-- Tightness of the precondition `count < 2 ^ treeHeight - 1`: when `count = 2 ^ treeHeight - 1`,
`depositLoop` exits at index `i = treeHeight`, which would be out of bounds for `branch[i]`. -/
theorem depositLoop_full_reaches_height (hash : α → α → α) (branch : List α)
    (treeHeight : ℕ) (v : α) :
    (depositLoop hash branch 0 (2 ^ treeHeight - 1) v).1 = treeHeight := by
  have haux : ∀ (n i : ℕ) (val : α),
      (depositLoop hash branch i (2 ^ n - 1) val).1 = i + n := by
    intro n
    induction n with
    | zero =>
      intro i val
      rw [depositLoop]
      simp
    | succ n ih =>
      intro i val
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hodd : (2 ^ (n + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]
        omega
      have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
        rw [Nat.pow_succ]
        omega
      rw [depositLoop]
      simp only [hodd, ↓reduceDIte, hdiv]
      rw [ih (i + 1) (hash (branch.getD i val) val)]
      omega
  simpa using haux treeHeight 0 v

/-- Total correctness of `deposit(v)` (Listing A.7 postcondition):
if `s` satisfies `DepositState.Valid hash zero treeHeight` and `s.count < 2 ^ treeHeight - 1`,
then `deposit hash s v` preserves `DepositState.Valid hash zero treeHeight` (in particular,
`areSiblingsAtIndex` holds for `s.values ++ [v]`). -/
theorem deposit_valid {hash : α → α → α} {zero : α} {treeHeight : ℕ}
    {s : DepositState α} {v : α}
    (hval : s.Valid hash zero treeHeight) (hcap : s.count < 2 ^ treeHeight - 1) :
    (deposit hash s v).Valid hash zero treeHeight := by
  have hh_pos : 1 ≤ treeHeight := by
    by_contra h0
    have hz : treeHeight = 0 := by omega
    rw [hz] at hcap
    simp at hcap
  have hz_len : s.zeroHashes.length = treeHeight := by
    rw [hval.zeroHashes_eq, length_zeroHashes]
  have hloop := depositLoop_inBounds_and_eq_insertValueWithIndex hash hval.branch_length hz_len
    0 s.count v (by omega) (by simpa using hcap)
  set res := depositLoop hash s.branch 0 s.count v
  have hres_lt : res.1 < treeHeight := hloop.1.2
  have hbranch_rev : (s.branch.set res.1 res.2).reverse =
      insertValueWithIndex hash treeHeight s.count s.branch.reverse s.zeroHashes.reverse v := by
    have h := hloop.2
    simp only [Nat.sub_zero] at h
    rw [List.take_of_length_le (by rw [List.length_reverse, hval.branch_length]),
      List.take_of_length_le (by rw [List.length_reverse, hz_len]),
      List.drop_of_length_le (by rw [List.length_reverse, hval.branch_length]),
      List.append_nil] at h
    exact h
  have hbranch_eq_iv : (s.branch.set res.1 res.2).reverse =
      insertValue hash (natToBitList s.count treeHeight)
        s.branch.reverse s.zeroHashes.reverse v := by
    rw [hbranch_rev]
    exact insertValueWithIndex_eq_insertValue hash treeHeight s.count v hh_pos
      (by rw [List.length_reverse, hval.branch_length])
      (by rw [List.length_reverse, hz_len]) hval.count_lt
  refine
    { count_eq := by simp [deposit, hval.count_eq]
      count_lt := by
        have hpow : 1 ≤ 2 ^ treeHeight := Nat.one_le_two_pow
        dsimp only [deposit]; omega
      branch_length := by simp [deposit, hval.branch_length]
      zeroHashes_eq := hval.zeroHashes_eq
      siblings := ?_ }
  rw [AreSiblingsAtIndex, buildMerkle_height]
  dsimp only [deposit]
  set t₁ := buildMerkle hash zero treeHeight s.values
  set t₂ := buildMerkle hash zero treeHeight (s.values ++ [v])
  set p := natToBitList s.count treeHeight
  have hp_len : p.length = treeHeight := Cslib.BitString.length_binaryWord hval.count_lt
  have hnext : natToBitList (s.count + 1) treeHeight = nextPath p :=
    (nextPath_natToBitList (by have := Nat.one_le_two_pow (n := treeHeight); omega)).symm
  rw [hnext]
  -- Step 1: Siblings along `p` in `t₂` match those in `t₁`.
  have hsib_t₂ : HasSiblingsOnPath t₂ p s.branch.reverse s.zeroHashes.reverse := by
    have hsib₁ := hval.siblings
    rw [AreSiblingsAtIndex, buildMerkle_height] at hsib₁
    refine ⟨hsib₁.left_length, hsib₁.right_length, ?_⟩
    intro i hi
    have hi_h : i < treeHeight := by rwa [hp_len] at hi
    have hsame : t₂.siblingAt? (p.take (i + 1)) = t₁.siblingAt? (p.take (i + 1)) := by
      simpa [t₁, t₂, p, hval.count_eq] using
        siblingAt?_buildMerkle_append_eq (hash := hash) (zero := zero) (h := treeHeight)
          (L := s.values) (v := v) (hval.count_eq ▸ hval.count_lt) hi_h
    rw [hsame]
    exact hsib₁.sibling_eq i hi
  -- Step 2: Leaf at `p` in `t₂` has value `v`.
  have hcnt := hval.count_eq
  have hL₂_le : (s.values ++ [v]).length ≤ 2 ^ treeHeight := by
    simp only [List.length_append, List.length_singleton]
    have := hval.count_lt
    omega
  have hseed_t₂ : (t₂.nodeAt? p).map Tree.rootVal = some v := by
    have hnode := Tree.nodeAt?_full_path (buildMerkle_isComplete hash zero treeHeight
      (s.values ++ [v])) (by rw [buildMerkle_height, hp_len])
    have hleaves := buildMerkle_leaves hash zero hL₂_le
    have hbv : bitListToNat p = s.values.length := by
      rw [← hcnt]
      exact Cslib.BitString.binaryValue_binaryWord treeHeight s.count
    rw [hnode, Option.map_some, Tree.rootVal_leaf, Option.some.injEq]
    have hidx : s.values.length < (padRight treeHeight zero (s.values ++ [v])).length := by
      rw [length_padRight hL₂_le]
      have := hval.count_lt
      omega
    have hget := getElem_padRight_lt (h := treeHeight) (zero := zero) (L := s.values ++ [v])
      (i := s.values.length) (by simp) hidx
    simp only [List.getElem_append_right (le_refl s.values.length), Nat.sub_self,
      List.getElem_cons_zero] at hget
    simpa [hbv, hleaves] using hget
  -- Step 3: `insertValue_isCorrect_in_tree` gives all left siblings along `nextPath p`.
  have hleft_next : HasLeftSiblingsOnPath t₂ (nextPath p) (s.branch.set res.1 res.2).reverse := by
    rw [hbranch_eq_iv]
    have hleaves_len : t₂.leaves.length = 2 ^ treeHeight := by
      rw [(buildMerkle_isComplete hash zero treeHeight (s.values ++ [v])).length_leaves,
        buildMerkle_height]
    exact (insertValue_isCorrect_in_tree (r := t₂) (k := s.count)
      (buildMerkle_isComplete hash zero treeHeight (s.values ++ [v]))
      (buildMerkle_isDecoratedWith hash zero treeHeight (s.values ++ [v]))
      (by omega) (by rw [buildMerkle_height, hp_len])
      (by rw [buildMerkle_height]) hseed_t₂ hsib_t₂).2
  -- Step 4: Right siblings along `nextPath p` in `t₂` are all `zeroHash` values.
  refine ⟨hleft_next.left_length, by rw [List.length_reverse, hz_len, length_nextPath, hp_len], ?_⟩
  intro i hi
  cases hbit : (nextPath p)[i]'hi with
  | true =>
    simp only [↓reduceIte]
    exact hleft_next.left_sibling_eq i hi hbit
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrz : ∀ j (hj : j < t₂.leaves.length),
        bitListToNat (nextPath p) < j → t₂.leaves[j]'hj = zero := by
      intro j hj hgt
      have hbv_next : bitListToNat (nextPath p) = s.count + 1 := by
        rw [← hnext]
        exact Cslib.BitString.binaryValue_binaryWord treeHeight (s.count + 1)
      have hleaves : t₂.leaves = padRight treeHeight zero (s.values ++ [v]) :=
        buildMerkle_leaves hash zero hL₂_le
      have hj' : j < (padRight treeHeight zero (s.values ++ [v])).length := by
        rwa [← hleaves]
      have hge : (s.values ++ [v]).length ≤ j := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hget := getElem_padRight_ge (h := treeHeight) (zero := zero) (L := s.values ++ [v])
        hge hj'
      simpa [hleaves] using hget
    have hrs := right_sibling_eq_zeroHash
      (buildMerkle_isComplete hash zero treeHeight (s.values ++ [v]))
      (buildMerkle_isDecoratedWith hash zero treeHeight (s.values ++ [v]))
      (by rw [buildMerkle_height, length_nextPath, hp_len]) hrz hi hbit
    rw [hrs, buildMerkle_height]
    congr 1
    have hi_h : i < treeHeight := by rwa [length_nextPath, hp_len] at hi
    rw [List.getElem_reverse (by rw [List.length_reverse, hz_len]; omega)]
    have hz_eq := hval.zeroHashes_eq
    have hi_rev : s.zeroHashes.length - 1 - i < (zeroHashes hash zero treeHeight).length := by
      rw [length_zeroHashes]; omega
    calc zeroHash hash zero (treeHeight - 1 - i)
        = (zeroHashes hash zero treeHeight)[s.zeroHashes.length - 1 - i]'hi_rev := by
          rw [getElem_zeroHashes]; congr 1; omega
      _ = s.zeroHashes[s.zeroHashes.length - 1 - i]'(by omega) := by
          simp [hz_eq]

/-! ### Iterated deposit sequences and end-to-end correctness (Sections 4 and 5) -/

/-- Apply a sequence of deposits `vs` left-to-right to a DSC state `s`. -/
def depositSeq (hash : α → α → α) (s : DepositState α) (vs : List α) : DepositState α :=
  vs.foldl (deposit hash) s

/-- Applying a sequence `vs` of deposits preserves `DepositState.Valid` whenever
`s.count + vs.length < 2 ^ treeHeight`. -/
theorem depositSeq_valid {hash : α → α → α} {zero : α} {treeHeight : ℕ}
    {s : DepositState α} (vs : List α)
    (hval : s.Valid hash zero treeHeight) (hcap : s.count + vs.length < 2 ^ treeHeight) :
    (depositSeq hash s vs).Valid hash zero treeHeight ∧
      (depositSeq hash s vs).values = s.values ++ vs := by
  induction vs generalizing s with
  | nil =>
    exact ⟨hval, by simp [depositSeq]⟩
  | cons v vs ih =>
    simp only [List.length_cons] at hcap
    have hstep_cap : s.count < 2 ^ treeHeight - 1 := by omega
    have hval' := deposit_valid (v := v) hval hstep_cap
    have hcap' : (deposit hash s v).count + vs.length < 2 ^ treeHeight := by
      dsimp only [deposit]; omega
    obtain ⟨hv_end, hvals_end⟩ := ih hval' hcap'
    refine ⟨hv_end, ?_⟩
    simpa [depositSeq, deposit, List.append_assoc] using hvals_end

/-- End-to-end total correctness of the DSC incremental Merkle tree algorithm (Sections 4 and 5):
starting from `initDepositState hash zero treeHeight initBranch` for **any** initial branch vector
`initBranch` of length `treeHeight`, after any sequence `vs` of `< 2 ^ treeHeight` deposits,
`getDepositRoot` returns `(buildMerkle hash zero treeHeight vs).rootVal`. -/
theorem depositSeq_getDepositRoot_eq_buildMerkle (hash : α → α → α) (zero : α) (treeHeight : ℕ)
    {initBranch : List α} (hbranch : initBranch.length = treeHeight)
    {vs : List α} (hvs : vs.length < 2 ^ treeHeight) :
    getDepositRoot hash zero treeHeight
        (depositSeq hash (initDepositState hash zero treeHeight initBranch) vs) =
      (buildMerkle hash zero treeHeight vs).rootVal := by
  have hinit := initDepositState_valid hash zero treeHeight hbranch
  obtain ⟨hfinal, hvals⟩ := depositSeq_valid vs hinit (by simpa [initDepositState] using hvs)
  rw [getDepositRoot_eq_buildMerkle_rootVal hfinal, hvals]
  rfl

/-! ### Original Solidity DSC `deposit` and Section 5 Optimisation 2 (Listing A.8) -/

/-- Original guarded Solidity DSC `deposit` loop (Listing A.8):
`while i < treeHeight do if size % 2 == 0 then return some (i, value) else ... od; return none`,
where `none` models reaching the post-loop `assert(false)` statement. -/
def depositSolidityLoop (hash : α → α → α) (branch : List α) (treeHeight i size : ℕ)
    (value : α) : Option (ℕ × α) :=
  if _hC1 : i < treeHeight then
    if size % 2 = 0 then
      some (i, value)
    else
      depositSolidityLoop hash branch treeHeight (i + 1) (size / 2)
        (hash (branch.getD i value) value)
  else
    none
termination_by treeHeight - i

/-- Original Solidity DSC `deposit(v)` method returning `none` iff `assert(false)` is reached
(Listing A.8). -/
def depositSolidity (hash : α → α → α) (treeHeight : ℕ) (s : DepositState α) (v : α) :
    Option (DepositState α) :=
  (depositSolidityLoop hash s.branch treeHeight 0 s.count v).map fun res =>
    { count := s.count + 1
      branch := s.branch.set res.1 res.2
      zeroHashes := s.zeroHashes
      values := s.values ++ [v] }

/-- Exact Ethereum 2.0 Solidity `deposit(v)` loop variant using `size' = count + 1` and early
return condition `size' % 2 == 1` (`(size & 1) == 1` in `deposit_contract.sol`). -/
def depositSolidityPlusOneLoop (hash : α → α → α) (branch : List α) (treeHeight i size' : ℕ)
    (value : α) : Option (ℕ × α) :=
  if _hC1 : i < treeHeight then
    if size' % 2 = 1 then
      some (i, value)
    else
      depositSolidityPlusOneLoop hash branch treeHeight (i + 1) (size' / 2)
        (hash (branch.getD i value) value)
  else
    none
termination_by treeHeight - i

/-- Ethereum 2.0 Solidity `deposit(v)` method with `size' = count + 1`, returning `none` iff
`assert(false)` is reached. -/
def depositSolidityPlusOne (hash : α → α → α) (treeHeight : ℕ) (s : DepositState α) (v : α) :
    Option (DepositState α) :=
  (depositSolidityPlusOneLoop hash s.branch treeHeight 0 (s.count + 1) v).map fun res =>
    { count := s.count + 1
      branch := s.branch.set res.1 res.2
      zeroHashes := s.zeroHashes
      values := s.values ++ [v] }

/-- Section 5, Optimisation 2 (loop level): under `i < treeHeight` and
`size < 2 ^ (treeHeight - i) - 1`, the guard `C1` (`i < treeHeight`) never fails, `assert(false)`
is unreachable, and `depositSolidityLoop` returns `some (depositLoop ...)`. -/
theorem depositSolidityLoop_eq_some_depositLoop (hash : α → α → α) (branch : List α)
    (treeHeight i size : ℕ) (value : α)
    (hi : i < treeHeight) (hsize : size < 2 ^ (treeHeight - i) - 1) :
    depositSolidityLoop hash branch treeHeight i size value =
      some (depositLoop hash branch i size value) := by
  induction size using Nat.strong_induction_on generalizing i value with
  | ind size ih =>
    rw [depositSolidityLoop, depositLoop]
    simp only [hi, ↓reduceDIte]
    by_cases heven : size % 2 = 0
    · simp [heven]
    · have hodd : size % 2 = 1 := by omega
      simp only [hodd, ↓reduceDIte, Nat.one_ne_zero, ↓reduceIte]
      have hsub_ge2 : 2 ≤ treeHeight - i := by
        by_contra hlt2
        have h1 : treeHeight - i = 1 := by omega
        rw [h1] at hsize
        simp at hsize
        omega
      have hi1 : i + 1 < treeHeight := by omega
      have hpow_step : 2 ^ (treeHeight - i) = 2 * 2 ^ (treeHeight - (i + 1)) := by
        rw [show treeHeight - i = (treeHeight - (i + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hsize' : size / 2 < 2 ^ (treeHeight - (i + 1)) - 1 := by omega
      exact ih (size / 2) (by omega) (i + 1) (hash (branch.getD i value) value) hi1 hsize'

/-- Step-for-step equivalence of the `size' = count + 1` Solidity loop and `depositSolidityLoop`. -/
theorem depositSolidityPlusOneLoop_eq_depositSolidityLoop (hash : α → α → α) (branch : List α)
    (treeHeight i size : ℕ) (value : α) :
    depositSolidityPlusOneLoop hash branch treeHeight i (size + 1) value =
      depositSolidityLoop hash branch treeHeight i size value := by
  induction hn : treeHeight - i generalizing i size value with
  | zero =>
    rw [depositSolidityPlusOneLoop, depositSolidityLoop]
    have hge : ¬ i < treeHeight := by omega
    simp [hge]
  | succ n ih =>
    have hlt : i < treeHeight := by omega
    rw [depositSolidityPlusOneLoop, depositSolidityLoop]
    simp only [hlt, ↓reduceDIte]
    by_cases heven : size % 2 = 0
    · have hodd1 : (size + 1) % 2 = 1 := by omega
      simp [heven, hodd1]
    · have hnotodd1 : ¬ (size + 1) % 2 = 1 := by omega
      have hdiv : (size + 1) / 2 = size / 2 + 1 := by omega
      simp only [heven, hnotodd1, ↓reduceIte, hdiv]
      exact ih (i + 1) (size / 2) (hash (branch.getD i value) value) (by omega)

/-- Section 5, Optimisation 2: under `s.count < 2 ^ treeHeight - 1`, the original Solidity DSC
`deposit` method (Listing A.8) never hits `assert(false)` and computes the exact same state as the
simplified unguarded `deposit` method (Listing A.7). -/
theorem depositSolidity_eq_some_deposit (hash : α → α → α) {treeHeight : ℕ}
    {s : DepositState α} (v : α) (hcap : s.count < 2 ^ treeHeight - 1) :
    depositSolidity hash treeHeight s v = some (deposit hash s v) := by
  have hh_pos : 0 < treeHeight := by
    by_contra h0
    have hz : treeHeight = 0 := by omega
    rw [hz] at hcap
    simp at hcap
  rw [depositSolidity, depositSolidityLoop_eq_some_depositLoop hash s.branch treeHeight
    0 s.count v hh_pos (by simpa using hcap)]
  rfl

/-- Exact equivalence for the `size' = count + 1` Ethereum 2.0 Solidity `deposit` convention. -/
theorem depositSolidityPlusOne_eq_some_deposit (hash : α → α → α) {treeHeight : ℕ}
    {s : DepositState α} (v : α) (hcap : s.count < 2 ^ treeHeight - 1) :
    depositSolidityPlusOne hash treeHeight s v = some (deposit hash s v) := by
  rw [depositSolidityPlusOne, depositSolidityPlusOneLoop_eq_depositSolidityLoop]
  exact depositSolidity_eq_some_deposit hash v hcap

/-! ### Worked Examples (Figure 1) and Non-Degenerate Joint-Hypothesis Witnesses -/

section Examples

/-- Example hash function `hash(x, y) = x - y - 1` from Section 2 and Figure 1. -/
def exampleHash (x y : ℤ) : ℤ := x - y - 1

/-- Example deposit list `L₂ = [3, 6, 2, -2, 4]` from Figure 1. -/
def exampleList : List ℤ := [3, 6, 2, -2, 4]

/-- Explicit height-3 Merkle tree depicted in Figure 1 for `L₂ = [3, 6, 2, -2, 4]`. -/
def exampleFigureTree : Tree ℤ :=
  .node (-12)
    (.node (-8)
      (.node (-4) (.leaf 3) (.leaf 6))
      (.node 3 (.leaf 2) (.leaf (-2))))
    (.node 3
      (.node 3 (.leaf 4) (.leaf 0))
      (.node (-1) (.leaf 0) (.leaf 0)))

/-- Figure 1: `buildMerkle exampleHash 0 3 [3, 6, 2, -2, 4]` equals the exact tree in Figure 1. -/
theorem example_buildMerkle_eq_figureTree :
    buildMerkle exampleHash 0 3 exampleList = exampleFigureTree := by
  have hc : exampleFigureTree.IsComplete := by
    simp only [exampleFigureTree, Tree.isComplete_node_iff, Tree.isComplete_leaf, Tree.height_node,
      Tree.height_leaf, max_self, and_self]
  have hd : exampleFigureTree.IsDecoratedWith exampleHash := by
    simp only [exampleFigureTree, Tree.isDecoratedWith_node_iff, Tree.isDecoratedWith_leaf,
      Tree.rootVal_node, Tree.rootVal_leaf, exampleHash]
    decide
  apply Tree.eq_of_leaves_eq (buildMerkle_isComplete exampleHash 0 3 exampleList) hc
    (buildMerkle_isDecoratedWith exampleHash 0 3 exampleList) hd
  rw [buildMerkle_leaves exampleHash 0 (by decide)]
  apply List.ext_getElem
  · rw [length_padRight (by decide)]
    simp [exampleFigureTree]
  · intro i hi hi'
    have hi8 : i < 8 := by rwa [length_padRight (by decide)] at hi
    match i with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [getElem_padRight_lt (by decide) hi]
      simp [exampleList, exampleFigureTree]
    | 5 | 6 | 7 =>
      rw [getElem_padRight_ge (by decide) hi]
      simp [exampleFigureTree]

/-- Figure 1: the root hash of the height-3 Merkle tree for `[3, 6, 2, -2, 4]` with
`hash(x, y) = x - y - 1` and default value `0` is `-12`. -/
theorem example_buildMerkle_rootVal :
    (buildMerkle exampleHash 0 3 exampleList).rootVal = -12 := by
  rw [example_buildMerkle_eq_figureTree]
  simp [exampleFigureTree]

/-- Section 3 (Figure 1, green path `π₁ = [1, 0, 0]`): `computeRootUp` returns `-12` for any
values `i₁, i₀` in the irrelevant left-sibling slots. -/
theorem example_computeRootUp_pi1 (i₁ i₀ : ℤ) :
    computeRootUp exampleHash [true, false, false] [-8, i₁, i₀] [-1, -1, 0] 4 = -12 := by
  have h1 : computeRootUp exampleHash ([true, false] ++ [false])
      ([-8, i₁] ++ [i₀]) ([-1, -1] ++ [0]) 4 =
      computeRootUp exampleHash [true, false] [-8, i₁] [-1, -1] (exampleHash 4 0) :=
    computeRootUp_snoc_false exampleHash [true, false] [-8, i₁] [-1, -1] i₀ 0 4
  have h2 : computeRootUp exampleHash ([true] ++ [false])
      ([-8] ++ [i₁]) ([-1] ++ [-1]) (exampleHash 4 0) =
      computeRootUp exampleHash [true] [-8] [-1] (exampleHash (exampleHash 4 0) (-1)) :=
    computeRootUp_snoc_false exampleHash [true] [-8] [-1] i₁ (-1) (exampleHash 4 0)
  have h3 : computeRootUp exampleHash ([] ++ [true])
      ([] ++ [-8]) ([] ++ [-1]) (exampleHash (exampleHash 4 0) (-1)) =
      computeRootUp exampleHash [] [] []
        (exampleHash (-8) (exampleHash (exampleHash 4 0) (-1))) :=
    computeRootUp_snoc_true exampleHash [] [] [] (-8) (-1) (exampleHash (exampleHash 4 0) (-1))
  calc computeRootUp exampleHash [true, false, false] [-8, i₁, i₀] [-1, -1, 0] 4
      = computeRootUp exampleHash [true, false] [-8, i₁] [-1, -1] (exampleHash 4 0) := h1
    _ = computeRootUp exampleHash [true] [-8] [-1] (exampleHash (exampleHash 4 0) (-1)) := h2
    _ = computeRootUp exampleHash [] [] []
          (exampleHash (-8) (exampleHash (exampleHash 4 0) (-1))) := h3
    _ = -12 := by rw [computeRootUp_nil]; decide

/-- Section 3 (Figure 1, blue path `π₂ = [1, 0, 1]`): `computeRootUp` with seed `0` returns `-12`
for any value `i₁` in the irrelevant left-sibling slot. -/
theorem example_computeRootUp_pi2 (i₁ : ℤ) :
    computeRootUp exampleHash [true, false, true] [-8, i₁, 4] [-1, -1, 0] 0 = -12 := by
  have h1 : computeRootUp exampleHash ([true, false] ++ [true])
      ([-8, i₁] ++ [4]) ([-1, -1] ++ [0]) 0 =
      computeRootUp exampleHash [true, false] [-8, i₁] [-1, -1] (exampleHash 4 0) :=
    computeRootUp_snoc_true exampleHash [true, false] [-8, i₁] [-1, -1] 4 0 0
  have h2 : computeRootUp exampleHash ([true] ++ [false])
      ([-8] ++ [i₁]) ([-1] ++ [-1]) (exampleHash 4 0) =
      computeRootUp exampleHash [true] [-8] [-1] (exampleHash (exampleHash 4 0) (-1)) :=
    computeRootUp_snoc_false exampleHash [true] [-8] [-1] i₁ (-1) (exampleHash 4 0)
  have h3 : computeRootUp exampleHash ([] ++ [true])
      ([] ++ [-8]) ([] ++ [-1]) (exampleHash (exampleHash 4 0) (-1)) =
      computeRootUp exampleHash [] [] []
        (exampleHash (-8) (exampleHash (exampleHash 4 0) (-1))) :=
    computeRootUp_snoc_true exampleHash [] [] [] (-8) (-1) (exampleHash (exampleHash 4 0) (-1))
  calc computeRootUp exampleHash [true, false, true] [-8, i₁, 4] [-1, -1, 0] 0
      = computeRootUp exampleHash [true, false] [-8, i₁] [-1, -1] (exampleHash 4 0) := h1
    _ = computeRootUp exampleHash [true] [-8] [-1] (exampleHash (exampleHash 4 0) (-1)) := h2
    _ = computeRootUp exampleHash [] [] []
          (exampleHash (-8) (exampleHash (exampleHash 4 0) (-1))) := h3
    _ = -12 := by rw [computeRootUp_nil]; decide

/-- Section 3 (Figure 1): `insertValue` on `π₁ = [1, 0, 0]` with seed `4` returns `[-8, i₁, 4]`. -/
theorem example_insertValue_pi1 (i₁ i₀ : ℤ) :
    insertValue exampleHash [true, false, false] [-8, i₁, i₀] [-1, -1, 0] 4 = [-8, i₁, 4] :=
  insertValue_snoc_false exampleHash [true, false] [-8, i₁] [-1, -1] i₀ 0 4

/-- Section 5, Optimisation 1 worked witness: running the DSC on `exampleList = [3, 6, 2, -2, 4]`
starting from ANY arbitrary initial branch `[a, b, c]` yields root hash `-12`. -/
theorem example_depositSeq_arbitrary_branch (a b c : ℤ) :
    getDepositRoot exampleHash 0 3
        (depositSeq exampleHash (initDepositState exampleHash 0 3 [a, b, c]) exampleList) =
      -12 := by
  rw [depositSeq_getDepositRoot_eq_buildMerkle exampleHash 0 3 (by simp) (by decide)]
  exact example_buildMerkle_rootVal

/-- Joint-hypothesis non-vacuity witness for `DepositState.Valid`, `getDepositRoot`, `deposit`,
and `depositSolidity` on the non-degenerate height-3 Figure 1 tree after 5 deposits with
non-zero initial garbage `[99, -42, 7]` in `branch`. -/
theorem example_dsc_joint_nonvacuous :
    let s₀ := initDepositState exampleHash 0 3 [99, -42, 7]
    let s₅ := depositSeq exampleHash s₀ exampleList
    s₅.Valid exampleHash 0 3 ∧
      s₅.count < 2 ^ 3 - 1 ∧
      getDepositRoot exampleHash 0 3 s₅ = -12 ∧
      depositSolidity exampleHash 3 s₅ 11 = some (deposit exampleHash s₅ 11) ∧
      (deposit exampleHash s₅ 11).Valid exampleHash 0 3 := by
  dsimp only
  have hinit := initDepositState_valid exampleHash 0 3 (initBranch := [99, -42, 7]) rfl
  obtain ⟨hval₅, hvals₅⟩ := depositSeq_valid exampleList hinit (by decide)
  have hcount₅ : (depositSeq exampleHash
      (initDepositState exampleHash 0 3 [99, -42, 7]) exampleList).count = 5 := by
    rw [hval₅.count_eq, hvals₅]
    rfl
  have hcap₅ : (depositSeq exampleHash
      (initDepositState exampleHash 0 3 [99, -42, 7]) exampleList).count < 2 ^ 3 - 1 := by
    omega
  refine ⟨hval₅, hcap₅, example_depositSeq_arbitrary_branch 99 (-42) 7,
    depositSolidity_eq_some_deposit exampleHash 11 hcap₅,
    deposit_valid hval₅ hcap₅⟩

/-- Height-2 complete leaf-indexed tree over `ℤ × ℕ` used to witness Listing A.4. -/
def exampleIndexedTree : Tree (ℤ × ℕ) :=
  .node (-8, 0)
    (.node (-4, 0) (.leaf (3, 0)) (.leaf (6, 1)))
    (.node (3, 0) (.leaf (2, 2)) (.leaf (-2, 3)))

/-- Joint-hypothesis non-vacuity witness for `insertValue_isCorrect_in_indexed_tree` (Listing A.4)
on a height-2 complete leaf-indexed tree over `ℤ × ℕ`. -/
theorem example_indexed_tree_nonvacuous :
    let hPair : (ℤ × ℕ) → (ℤ × ℕ) → (ℤ × ℕ) := fun x y => (exampleHash x.1 y.1, 0)
    let p : List Bool := [false, true]
    let left : List (ℤ × ℕ) := [(0, 0), (3, 0)]
    let right : List (ℤ × ℕ) := [(3, 0), (0, 0)]
    exampleIndexedTree.IsComplete ∧ exampleIndexedTree.IsDecoratedWith hPair ∧
      exampleIndexedTree.IsLeavesIndexedFrom 0 ∧
      1 < exampleIndexedTree.leaves.length - 1 ∧ p.length = exampleIndexedTree.height ∧
      exampleIndexedTree.nodeAt? p =
        some (.leaf (exampleIndexedTree.leaves[1]'(by simp [exampleIndexedTree]))) ∧
      (exampleIndexedTree.nodeAt? p).map Tree.rootVal = some (6, 1) ∧
      HasSiblingsOnPath exampleIndexedTree p left right := by
  dsimp only
  refine ⟨?_, ?_, ?_, by simp [exampleIndexedTree], by simp [exampleIndexedTree],
    by simp [exampleIndexedTree], by simp [exampleIndexedTree], ?_⟩
  · simp only [exampleIndexedTree, Tree.isComplete_node_iff, Tree.isComplete_leaf,
      Tree.height_node, Tree.height_leaf, max_self, and_self]
  · simp only [exampleIndexedTree, Tree.isDecoratedWith_node_iff, Tree.isDecoratedWith_leaf,
      Tree.rootVal_node, Tree.rootVal_leaf, exampleHash]
    decide
  · apply Tree.isLeavesIndexedFrom_of_getElem
    intro i hi
    simp only [exampleIndexedTree, Tree.leaves_node, Tree.leaves_leaf, List.cons_append,
      List.nil_append, List.length_cons, List.length_nil] at hi ⊢
    match i with
    | 0 | 1 | 2 | 3 => rfl
  · refine ⟨rfl, rfl, ?_⟩
    intro i hi
    match i with
    | 0 =>
      have htake : ([false, true] : List Bool).take 1 = [] ++ [false] := rfl
      rw [htake, Tree.siblingAt?_snoc]
      simp [exampleIndexedTree]
    | 1 =>
      have htake : ([false, true] : List Bool).take 2 = [false] ++ [true] := rfl
      rw [htake, Tree.siblingAt?_snoc]
      simp [exampleIndexedTree]

end Examples

end Papers.arxiv_2105_06009
