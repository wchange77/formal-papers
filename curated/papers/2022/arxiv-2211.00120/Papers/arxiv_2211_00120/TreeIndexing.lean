module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Wald, "GPU-friendly, Parallel, and
   (Almost-)In-Place Construction of Left-Balanced k-d Trees", arXiv:2211.00120,
   https://arxiv.org/abs/2211.00120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level-Order Tree Indexing, Level-l Ancestors, and Pivot Partitioning

This module formalizes Section 2 of Ingo Wald, *"GPU-friendly, Parallel, and (Almost-)In-Place
Construction of Left-Balanced k-d Trees"* (`arXiv:2211.00120`, Revision 3 / v4), including:

- Canonical 0-indexed level-order binary tree navigation (`parent`, `lChild`, `rChild`, `level`,
  `numLevels`, `fullTreeSize`) and 32-bit count-leading-zeros (`clz`) bit-arithmetic identities.
- Sub-tree membership (`InSubtree`), exact sub-tree cardinality (`subtreeSize`), and the
  recursive decomposition
  `subtreeSize N s = 1 + subtreeSize N (lChild s) + subtreeSize N (rChild s)`.
- Level-`l` ancestors (`lla`) and their preimage cardinalities.
- The canonical bridge `toBinaryTree` to Mathlib's `BinaryTree` and the k-d tree validity
  predicates (`IsKDTree`, `IsRoundRobinKDTree`).
- **Observation 2.1** (`\label{observation-pivot}`, `observation_pivot`): pivot position
  `subtreeSize N (lChild s)` for a sorted sub-tree point list.
-/

public section

namespace Papers.arxiv_2211_00120

/-! ### Level-Order Binary Tree Indexing -/

/-- Parent index `(i - 1) / 2` of a node `i` in a 0-indexed level-order binary tree. -/
@[expose]
def parent (i : ℕ) : ℕ := (i - 1) / 2

/-- Left child index `2 * i + 1` of a node `i` in a 0-indexed level-order binary tree. -/
@[expose]
def lChild (i : ℕ) : ℕ := 2 * i + 1

/-- Right child index `2 * i + 2` of a node `i` in a 0-indexed level-order binary tree. -/
@[expose]
def rChild (i : ℕ) : ℕ := 2 * i + 2

/-- Tree level `⌊log₂(i + 1)⌋` of node `i` (root `0` has level `0`). -/
@[expose]
def level (i : ℕ) : ℕ := Nat.log 2 (i + 1)

/-- Total number of levels `L = level (N - 1) + 1` in a complete binary tree of `N` nodes
(with `0` for `N = 0`). -/
@[expose]
def numLevels (N : ℕ) : ℕ := if N = 0 then 0 else level (N - 1) + 1

/-- Number of nodes `F(l) = 2 ^ l - 1` in a full binary tree of `l` levels. -/
@[expose]
def fullTreeSize (l : ℕ) : ℕ := 2 ^ l - 1

@[simp]
theorem parent_lChild (i : ℕ) : parent (lChild i) = i := by
  simp only [parent, lChild]
  omega

@[simp]
theorem parent_rChild (i : ℕ) : parent (rChild i) = i := by
  simp only [parent, rChild]
  omega

theorem parent_lt {i : ℕ} (hi : 0 < i) : parent i < i := by
  simp only [parent]
  omega

theorem lChild_or_rChild_of_pos {i : ℕ} (hi : 0 < i) :
    i = lChild (parent i) ∨ i = rChild (parent i) := by
  simp only [lChild, rChild, parent]
  omega

theorem lt_lChild (i : ℕ) : i < lChild i := by
  simp only [lChild]
  omega

theorem lt_rChild (i : ℕ) : i < rChild i := by
  simp only [rChild]
  omega

/-- Left and right child indices are disjoint (`lChild` is odd, `rChild` is even). -/
theorem lChild_ne_rChild (a b : ℕ) : lChild a ≠ rChild b := by
  simp only [lChild, rChild]
  omega

/-- Shifted identity `lChild i + 1 = 2 * (i + 1)`. -/
theorem lChild_add_one (i : ℕ) : lChild i + 1 = 2 * (i + 1) := by
  simp only [lChild]
  omega

/-- Right child immediately follows left child: `rChild i = lChild i + 1`. -/
theorem rChild_eq_lChild_add_one (i : ℕ) : rChild i = lChild i + 1 := rfl

/-- Left child of root `0` is `1`. -/
theorem lChild_zero : lChild 0 = 1 := rfl

/-- Right child of root `0` is `2`. -/
theorem rChild_zero : rChild 0 = 2 := rfl

@[simp]
theorem level_zero : level 0 = 0 := by
  simp [level]

@[simp]
theorem level_lChild (i : ℕ) : level (lChild i) = level i + 1 := by
  simp only [level, lChild]
  have h : 2 * i + 1 + 1 = (i + 1) * 2 := by omega
  rw [h, Nat.log_mul_base (by norm_num) (by omega)]

@[simp]
theorem level_rChild (i : ℕ) : level (rChild i) = level i + 1 := by
  simp only [level, rChild]
  have h1 : 2 ^ (Nat.log 2 (i + 1) + 1) ≤ 2 * i + 2 + 1 := by
    have hpow := Nat.pow_log_le_self 2 (by omega : i + 1 ≠ 0)
    rw [pow_succ']
    omega
  have h2 : 2 * i + 2 + 1 < 2 ^ (Nat.log 2 (i + 1) + 1 + 1) := by
    have hpow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (i + 1)
    rw [pow_succ']
    omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2))
    (Nat.le_log_of_pow_le (by norm_num) h1)

theorem level_parent {i : ℕ} (hi : 0 < i) : level (parent i) = level i - 1 := by
  rcases lChild_or_rChild_of_pos hi with h | h
  · conv_rhs => rw [h]
    simp
  · conv_rhs => rw [h]
    simp

theorem level_mono : Monotone level := by
  intro a b hab
  exact Nat.log_mono_right (by omega)

@[simp]
theorem fullTreeSize_zero : fullTreeSize 0 = 0 := rfl

/-- A full binary tree of `1` level has `1` node. -/
theorem fullTreeSize_one : fullTreeSize 1 = 1 := rfl

/-- `fullTreeSize l + 1 = 2 ^ l`. -/
theorem fullTreeSize_add_one (l : ℕ) : fullTreeSize l + 1 = 2 ^ l := by
  simp only [fullTreeSize]
  have h : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
  omega

theorem fullTreeSize_succ (l : ℕ) : fullTreeSize (l + 1) = 2 * fullTreeSize l + 1 := by
  simp only [fullTreeSize]
  have h : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
  rw [pow_succ']
  omega

/-- Number of nodes on level `l`: `fullTreeSize (l + 1) = fullTreeSize l + 2 ^ l`. -/
theorem fullTreeSize_succ_eq_add_pow (l : ℕ) : fullTreeSize (l + 1) = fullTreeSize l + 2 ^ l := by
  have h1 := fullTreeSize_add_one l
  have h2 := fullTreeSize_succ l
  omega

theorem fullTreeSize_strictMono : StrictMono fullTreeSize := by
  intro a b hab
  simp only [fullTreeSize]
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have ha : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
  omega

theorem fullTreeSize_le_iff {l i : ℕ} : fullTreeSize l ≤ i ↔ l ≤ level i := by
  simp only [fullTreeSize, level]
  have hpow : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
  rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
  omega

theorem lt_fullTreeSize_iff {l i : ℕ} : i < fullTreeSize l ↔ level i < l := by
  rw [← not_le, fullTreeSize_le_iff, not_le]

theorem level_eq_iff {i l : ℕ} :
    level i = l ↔ fullTreeSize l ≤ i ∧ i < fullTreeSize (l + 1) := by
  rw [fullTreeSize_le_iff, lt_fullTreeSize_iff]
  omega

theorem pow_level_le (i : ℕ) : 2 ^ level i ≤ i + 1 :=
  Nat.pow_log_le_self 2 (by omega)

theorem lt_pow_level_succ (i : ℕ) : i + 1 < 2 ^ (level i + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) (i + 1)

@[simp]
theorem numLevels_zero : numLevels 0 = 0 := rfl

theorem numLevels_eq_log_succ {N : ℕ} (hN : 0 < N) : numLevels N = Nat.log 2 N + 1 := by
  have hne : N ≠ 0 := by omega
  simp only [numLevels, hne, ↓reduceIte, level]
  have h : N - 1 + 1 = N := by omega
  rw [h]

theorem numLevels_pos {N : ℕ} (hN : 0 < N) : 0 < numLevels N := by
  rw [numLevels_eq_log_succ hN]
  omega

theorem fullTreeSize_numLevels_sub_one_lt {N : ℕ} (hN : 0 < N) :
    fullTreeSize (numLevels N - 1) < N := by
  rw [numLevels_eq_log_succ hN]
  simp only [Nat.add_sub_cancel, fullTreeSize]
  have h := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have h1 : 1 ≤ 2 ^ Nat.log 2 N := Nat.one_le_pow _ 2 (by norm_num)
  omega

theorem le_fullTreeSize_numLevels (N : ℕ) : N ≤ fullTreeSize (numLevels N) := by
  by_cases hN : N = 0
  · subst hN; simp [numLevels, fullTreeSize]
  · rw [numLevels_eq_log_succ (Nat.pos_of_ne_zero hN)]
    simp only [fullTreeSize]
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    omega

theorem level_lt_numLevels {N i : ℕ} (hi : i < N) : level i < numLevels N := by
  rw [numLevels_eq_log_succ (by omega)]
  have h : Nat.log 2 (i + 1) ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
  exact Nat.lt_succ_of_le h

theorem numLevels_sub_one_le_level {N i : ℕ} (hi : N ≤ i) : numLevels N - 1 ≤ level i := by
  by_cases hN : N = 0
  · subst hN; simp [numLevels]
  · rw [numLevels_eq_log_succ (Nat.pos_of_ne_zero hN)]
    simp only [Nat.add_sub_cancel, level]
    exact Nat.log_mono_right (by omega)

theorem fullTreeSize_lt_of_lt_numLevels {N l : ℕ} (hl : l < numLevels N) :
    fullTreeSize l < N := by
  have hN : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    simp at hl
  have hle : l ≤ numLevels N - 1 := by omega
  calc fullTreeSize l
      ≤ fullTreeSize (numLevels N - 1) := fullTreeSize_strictMono.monotone hle
    _ < N := fullTreeSize_numLevels_sub_one_lt hN

/-! ### Bit-Level Count Leading Zeros (`clz`) Identities -/

/-- Auxiliary helper counting leading zero bits among the lowest `k` bits of `x`. -/
@[expose]
def clzAux {w : ℕ} (x : BitVec w) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if x.getLsbD k then 0 else 1 + clzAux x k

/-- Count of leading zero bits of a `w`-bit vector `x` (from MSB to LSB). -/
@[expose]
def clz {w : ℕ} (x : BitVec w) : ℕ := clzAux x w

private theorem clzAux_eq_of_lt_pow {w : ℕ} (x : BitVec w) :
    ∀ k, x.toNat < 2 ^ k → x.toNat ≠ 0 → clzAux x k = k - 1 - Nat.log 2 x.toNat
  | 0, hlt, hne => by omega
  | k + 1, hlt, hne => by
    simp only [clzAux]
    have hbit : x.getLsbD k = decide (2 ^ k ≤ x.toNat) := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : x.toNat / 2 ^ k = if 2 ^ k ≤ x.toNat then 1 else 0 := by
        split_ifs with hle
        · have h1 : 1 ≤ x.toNat / 2 ^ k := Nat.div_pos hle (Nat.two_pow_pos k)
          have h2 : x.toNat / 2 ^ k < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
            simpa [pow_succ'] using hlt
          omega
        · exact Nat.div_eq_of_lt (by omega)
      rw [hdiv]
      split_ifs with hle
      · simp [hle]
      · simp [hle]
    rw [hbit]
    by_cases hle : 2 ^ k ≤ x.toNat
    · simp only [hle, decide_true, ↓reduceIte]
      have hlog : Nat.log 2 x.toNat = k := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hne hlt)
        · exact Nat.le_log_of_pow_le (by norm_num) hle
      omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlt' : x.toNat < 2 ^ k := by omega
      have ih := clzAux_eq_of_lt_pow x k hlt' hne
      have hlog : Nat.log 2 x.toNat < k := Nat.log_lt_of_lt_pow hne hlt'
      omega

private theorem clzAux_zero {w : ℕ} : ∀ k, clzAux (0 : BitVec w) k = k
  | 0 => rfl
  | k + 1 => by
    have hbit : (0 : BitVec w).getLsbD k = false := by
      rw [BitVec.getLsbD]
      simp
    simp only [clzAux, hbit, Bool.false_eq_true, ↓reduceIte]
    rw [clzAux_zero k]
    omega

/-- Leading zero count of `0` is the bit-width `w`. -/
@[simp]
theorem clz_zero (w : ℕ) : clz (0#w) = w := clzAux_zero w

/-- Leading zero count of a nonzero `w`-bit vector equals `w - 1 - ⌊log₂ x⌋`. -/
theorem clz_eq_sub_log {w : ℕ} {x : BitVec w} (hx : x ≠ 0) :
    clz x = w - 1 - Nat.log 2 x.toNat := by
  have hne : x.toNat ≠ 0 := by
    intro h0
    apply hx
    exact BitVec.eq_of_toNat_eq h0
  exact clzAux_eq_of_lt_pow x w x.isLt hne

/-- Section 2 (p. 2) / Section 4.2 bit-arithmetic identity:
`level i = 31 - clz (i + 1)` for 32-bit unsigned indices `i + 1 < 2 ^ 32`. -/
theorem level_eq_sub_clz32 {i : ℕ} (hi : i + 1 < 2 ^ 32) :
    level i = 31 - clz (BitVec.ofNat 32 (i + 1)) := by
  have hne : BitVec.ofNat 32 (i + 1) ≠ 0 := by
    intro h
    have h0 := congrArg BitVec.toNat h
    change (i + 1) % 2 ^ 32 = (0#32).toNat at h0
    rw [Nat.mod_eq_of_lt hi] at h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h0
    omega
  rw [clz_eq_sub_log hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  have hlog : Nat.log 2 (i + 1) < 32 := Nat.log_lt_of_lt_pow (by omega) hi
  simp only [level]
  omega

/-- Section 4.2 (Revision 3 / v4) bit-arithmetic identity:
`numLevels N = 32 - clz N` for all `N < 2 ^ 32` (including `N = 0`). -/
theorem numLevels_eq_sub_clz32 {N : ℕ} (hN : N < 2 ^ 32) :
    numLevels N = 32 - clz (BitVec.ofNat 32 N) := by
  by_cases h0 : N = 0
  · subst h0
    change 0 = 32 - clz (0#32)
    rw [clz_zero]
  · have hne : BitVec.ofNat 32 N ≠ 0 := by
      intro h
      have h' := congrArg BitVec.toNat h
      change N % 2 ^ 32 = (0#32).toNat at h'
      rw [Nat.mod_eq_of_lt hN] at h'
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h'
      omega
    rw [numLevels_eq_log_succ (Nat.pos_of_ne_zero h0), clz_eq_sub_log hne,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
    have hlog : Nat.log 2 N < 32 := Nat.log_lt_of_lt_pow h0 hN
    omega

/-! ### Sub-tree Membership and Exact Cardinality -/

/-- `InSubtree s n` holds when node `n` lies in the sub-tree rooted at node `s`
in the 0-indexed level-order binary tree (Section 2: `$S(s)$`). -/
inductive InSubtree (s : ℕ) : ℕ → Prop
  | refl : InSubtree s s
  | lChild {u : ℕ} : InSubtree s u → InSubtree s (lChild u)
  | rChild {u : ℕ} : InSubtree s u → InSubtree s (rChild u)

/-- Arithmetic characterization of sub-tree membership in terms of levels and binary prefixes. -/
theorem inSubtree_iff_div (s n : ℕ) :
    InSubtree s n ↔ level s ≤ level n ∧ (n + 1) / 2 ^ (level n - level s) = s + 1 := by
  constructor
  · intro h
    induction h with
    | refl => simp
    | @lChild u _ ih =>
      rcases ih with ⟨hle, hdiv⟩
      rw [level_lChild]
      refine ⟨by omega, ?_⟩
      have hsub : level u + 1 - level s = (level u - level s) + 1 := by omega
      rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul]
      have h2 : (lChild u + 1) / 2 = u + 1 := by simp only [lChild]; omega
      rw [h2, hdiv]
    | @rChild u _ ih =>
      rcases ih with ⟨hle, hdiv⟩
      rw [level_rChild]
      refine ⟨by omega, ?_⟩
      have hsub : level u + 1 - level s = (level u - level s) + 1 := by omega
      rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul]
      have h2 : (rChild u + 1) / 2 = u + 1 := by simp only [rChild]; omega
      rw [h2, hdiv]
  · intro ⟨hle, hdiv⟩
    suffices ∀ d n, level s ≤ level n → level n - level s = d →
        (n + 1) / 2 ^ d = s + 1 → InSubtree s n by
      exact this (level n - level s) n hle rfl hdiv
    intro d
    induction d with
    | zero =>
      intro n _ _ hdiv'
      simp only [pow_zero, Nat.div_one] at hdiv'
      have hns : n = s := by omega
      subst hns
      exact InSubtree.refl
    | succ d ih =>
      intro n hle' hsub hdiv'
      have hn_pos : 0 < n := by
        by_contra h0
        have h0' : n = 0 := by omega
        subst h0'
        simp only [level_zero] at hsub
        omega
      have hlev_p : level (parent n) = level n - 1 := level_parent hn_pos
      have hle_p : level s ≤ level (parent n) := by omega
      have hsub_p : level (parent n) - level s = d := by omega
      have hp_div : (parent n + 1) / 2 ^ d = s + 1 := by
        have h2 : parent n + 1 = (n + 1) / 2 := by simp only [parent]; omega
        rw [h2, Nat.div_div_eq_div_mul, ← pow_succ']
        exact hdiv'
      have hp_in : InSubtree s (parent n) := ih (parent n) hle_p hsub_p hp_div
      rcases lChild_or_rChild_of_pos hn_pos with h | h
      · rw [h]; exact InSubtree.lChild hp_in
      · rw [h]; exact InSubtree.rChild hp_in

instance instDecidableInSubtree (s n : ℕ) : Decidable (InSubtree s n) :=
  decidable_of_iff _ (inSubtree_iff_div s n).symm

theorem InSubtree.le {s n : ℕ} (h : InSubtree s n) : s ≤ n := by
  induction h with
  | refl => exact le_refl s
  | @lChild u _ ih => exact le_trans ih (le_of_lt (lt_lChild u))
  | @rChild u _ ih => exact le_trans ih (le_of_lt (lt_rChild u))

theorem InSubtree.level_le {s n : ℕ} (h : InSubtree s n) : level s ≤ level n :=
  ((inSubtree_iff_div s n).mp h).1

theorem InSubtree.trans {a b c : ℕ} (hab : InSubtree a b) (hbc : InSubtree b c) :
    InSubtree a c := by
  induction hbc with
  | refl => exact hab
  | lChild _ ih => exact InSubtree.lChild ih
  | rChild _ ih => exact InSubtree.rChild ih

theorem InSubtree.antisymm {a b : ℕ} (hab : InSubtree a b) (hba : InSubtree b a) : a = b :=
  le_antisymm hab.le hba.le

theorem InSubtree.eq_of_level_eq {s n : ℕ} (h : InSubtree s n) (hl : level n = level s) :
    n = s := by
  have hdiv := ((inSubtree_iff_div s n).mp h).2
  rw [hl, Nat.sub_self, pow_zero, Nat.div_one] at hdiv
  omega

theorem InSubtree.parent_mem {s n : ℕ} (h : InSubtree s n) (hns : s ≠ n) :
    InSubtree s (parent n) := by
  cases h with
  | refl => exact absurd rfl hns
  | lChild hu => simpa [parent_lChild] using hu
  | rChild hu => simpa [parent_rChild] using hu

/-- Interval characterization of nodes in sub-tree `s` at relative depth `d` below `s`. -/
theorem inSubtree_and_level_eq_iff (s d n : ℕ) :
    (InSubtree s n ∧ level n = level s + d) ↔
      (s + 1) * 2 ^ d - 1 ≤ n ∧ n < (s + 2) * 2 ^ d - 1 := by
  have hpos : 1 ≤ (s + 1) * 2 ^ d := Nat.mul_pos (by omega) (Nat.two_pow_pos d)
  have hpos2 : 1 ≤ (s + 2) * 2 ^ d := Nat.mul_pos (by omega) (Nat.two_pow_pos d)
  constructor
  · intro ⟨hsub, hlev⟩
    have hdiv := ((inSubtree_iff_div s n).mp hsub).2
    rw [hlev, Nat.add_sub_cancel_left] at hdiv
    have hlo : (s + 1) * 2 ^ d ≤ n + 1 := by
      have := Nat.div_mul_le_self (n + 1) (2 ^ d)
      rw [hdiv] at this
      exact this
    have hhi : n + 1 < (s + 2) * 2 ^ d := by
      have := Nat.lt_mul_div_succ (n + 1) (Nat.two_pow_pos d)
      rw [hdiv] at this
      linarith
    omega
  · intro ⟨hlo, hhi⟩
    have hlo' : (s + 1) * 2 ^ d ≤ n + 1 := by omega
    have hhi' : n + 1 < (s + 2) * 2 ^ d := by omega
    have hdiv : (n + 1) / 2 ^ d = s + 1 := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr hhi')
      · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr hlo'
    have hlev : level n = level s + d := by
      have h1 : 2 ^ (level s + d) ≤ n + 1 := by
        calc 2 ^ (level s + d) = 2 ^ level s * 2 ^ d := pow_add 2 (level s) d
          _ ≤ (s + 1) * 2 ^ d := Nat.mul_le_mul_right _ (pow_level_le s)
          _ ≤ n + 1 := hlo'
      have h2 : n + 1 < 2 ^ (level s + d + 1) := by
        have hs2 : s + 2 ≤ 2 ^ (level s + 1) := lt_pow_level_succ s
        calc n + 1 < (s + 2) * 2 ^ d := hhi'
          _ ≤ 2 ^ (level s + 1) * 2 ^ d := Nat.mul_le_mul_right _ hs2
          _ = 2 ^ (level s + d + 1) := by rw [← pow_add]; congr 1; omega
      exact le_antisymm
        (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2))
        (Nat.le_log_of_pow_le (by norm_num) h1)
    refine ⟨(inSubtree_iff_div s n).mpr ⟨by omega, ?_⟩, hlev⟩
    rw [hlev, Nat.add_sub_cancel_left]
    exact hdiv

theorem inSubtree_iff_eq_or_children (s n : ℕ) :
    InSubtree s n ↔ n = s ∨ InSubtree (lChild s) n ∨ InSubtree (rChild s) n := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @lChild u _ ih =>
      rcases ih with rfl | hl | hr
      · exact Or.inr (Or.inl InSubtree.refl)
      · exact Or.inr (Or.inl (InSubtree.lChild hl))
      · exact Or.inr (Or.inr (InSubtree.lChild hr))
    | @rChild u _ ih =>
      rcases ih with rfl | hl | hr
      · exact Or.inr (Or.inr InSubtree.refl)
      · exact Or.inr (Or.inl (InSubtree.rChild hl))
      · exact Or.inr (Or.inr (InSubtree.rChild hr))
  · rintro (rfl | hl | hr)
    · exact InSubtree.refl
    · exact (InSubtree.lChild InSubtree.refl).trans hl
    · exact (InSubtree.rChild InSubtree.refl).trans hr

theorem not_inSubtree_lChild_self (s : ℕ) : ¬ InSubtree (lChild s) s := by
  intro h
  have hle := h.le
  have hlt := lt_lChild s
  omega

theorem not_inSubtree_rChild_self (s : ℕ) : ¬ InSubtree (rChild s) s := by
  intro h
  have hle := h.le
  have hlt := lt_rChild s
  omega

theorem disjoint_lChild_rChild_inSubtree {s n : ℕ}
    (hl : InSubtree (lChild s) n) (hr : InSubtree (rChild s) n) : False := by
  have hl' := (inSubtree_iff_div (lChild s) n).mp hl
  have hr' := (inSubtree_iff_div (rChild s) n).mp hr
  rw [level_lChild] at hl'
  rw [level_rChild] at hr'
  have heq : lChild s + 1 = rChild s + 1 := hl'.2.symm.trans hr'.2
  simp only [lChild, rChild] at heq
  omega

theorem inSubtree_zero (n : ℕ) : InSubtree 0 n := by
  rw [inSubtree_iff_div]
  refine ⟨Nat.zero_le _, ?_⟩
  simp only [level_zero, Nat.sub_zero, zero_add]
  have hlo : 2 ^ level n ≤ n + 1 := pow_level_le n
  have hhi : n + 1 < 2 ^ (level n + 1) := lt_pow_level_succ n
  apply le_antisymm
  · have h2 : (n + 1) / 2 ^ level n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      simpa [pow_succ'] using hhi
    omega
  · exact Nat.div_pos hlo (Nat.two_pow_pos _)

/-- The finite set of nodes `< N` belonging to the sub-tree rooted at `s` (`S(s)` in Section 2). -/
def subtreeFinset (N s : ℕ) : Finset ℕ := (Finset.range N).filter (InSubtree s)

/-- Exact number of nodes in the sub-tree rooted at `s` in a tree of `N` nodes (`ss(s)`). -/
def subtreeSize (N s : ℕ) : ℕ := (subtreeFinset N s).card

/-- Cardinality of `subtreeFinset N s` equals `subtreeSize N s`. -/
theorem card_subtreeFinset (N s : ℕ) : (subtreeFinset N s).card = subtreeSize N s := by rfl

theorem mem_subtreeFinset {N s n : ℕ} : n ∈ subtreeFinset N s ↔ n < N ∧ InSubtree s n := by
  simp [subtreeFinset]

theorem subtreeFinset_eq_empty_of_le {N s : ℕ} (h : N ≤ s) : subtreeFinset N s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_subtreeFinset] at hn
  have hle := hn.2.le
  omega

theorem subtreeSize_eq_zero_of_le {N s : ℕ} (h : N ≤ s) : subtreeSize N s = 0 := by
  simp [subtreeSize, subtreeFinset_eq_empty_of_le h]

theorem subtreeSize_pos_iff {N s : ℕ} : 0 < subtreeSize N s ↔ s < N := by
  constructor
  · intro h
    by_contra hge
    have h0 := subtreeSize_eq_zero_of_le (Nat.le_of_not_lt hge)
    omega
  · intro hs
    exact Finset.card_pos.mpr ⟨s, mem_subtreeFinset.mpr ⟨hs, InSubtree.refl⟩⟩

theorem subtreeSize_root (N : ℕ) : subtreeSize N 0 = N := by
  have h : subtreeFinset N 0 = Finset.range N := by
    ext n
    simp [mem_subtreeFinset, inSubtree_zero]
  simp [subtreeSize, h]

/-- Recursive sub-tree size decomposition for any valid node `s < N`:
`ss(s) = 1 + ss(lChild s) + ss(rChild s)` (Section 2.1). -/
theorem subtreeSize_eq_one_add_children {N s : ℕ} (hs : s < N) :
    subtreeSize N s = 1 + subtreeSize N (lChild s) + subtreeSize N (rChild s) := by
  have hunion : subtreeFinset N s =
      insert s (subtreeFinset N (lChild s) ∪ subtreeFinset N (rChild s)) := by
    ext n
    simp only [mem_subtreeFinset, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro ⟨hn, hsub⟩
      rcases (inSubtree_iff_eq_or_children s n).mp hsub with rfl | hl | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hn, hl⟩)
      · exact Or.inr (Or.inr ⟨hn, hr⟩)
    · rintro (rfl | ⟨hn, hl⟩ | ⟨hn, hr⟩)
      · exact ⟨hs, InSubtree.refl⟩
      · exact ⟨hn, (inSubtree_iff_eq_or_children s n).mpr (Or.inr (Or.inl hl))⟩
      · exact ⟨hn, (inSubtree_iff_eq_or_children s n).mpr (Or.inr (Or.inr hr))⟩
  have hnotmem : s ∉ subtreeFinset N (lChild s) ∪ subtreeFinset N (rChild s) := by
    simp only [Finset.mem_union, mem_subtreeFinset, not_or, not_and]
    exact ⟨fun _ ↦ not_inSubtree_lChild_self s, fun _ ↦ not_inSubtree_rChild_self s⟩
  have hdisj : Disjoint (subtreeFinset N (lChild s)) (subtreeFinset N (rChild s)) := by
    rw [Finset.disjoint_left]
    intro n hnl hnr
    rw [mem_subtreeFinset] at hnl hnr
    exact disjoint_lChild_rChild_inSubtree hnl.2 hnr.2
  simp only [subtreeSize, hunion, Finset.card_insert_of_notMem hnotmem,
    Finset.card_union_of_disjoint hdisj]
  omega

/-! ### Level-`l` Ancestors (`lla`, Section 2.2) -/

/-- Level-`l` ancestor `lla(l, n)` of node `n` (Section 2.2):
the unique ancestor of `n` at level `l` if `level n ≥ l`, and `n` itself if `level n < l`. -/
@[expose]
def lla (l n : ℕ) : ℕ :=
  if level n ≤ l then n else (n + 1) / 2 ^ (level n - l) - 1

@[simp]
theorem lla_zero (n : ℕ) : lla 0 n = 0 := by
  simp only [lla]
  split_ifs with h
  · have hlev : level n = 0 := by omega
    have hlt := lt_pow_level_succ n
    rw [hlev] at hlt
    omega
  · have hlo := pow_level_le n
    have hhi := lt_pow_level_succ n
    simp only [Nat.sub_zero]
    have hdiv : (n + 1) / 2 ^ level n = 1 := by
      apply le_antisymm
      · have h2 : (n + 1) / 2 ^ level n < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
          simpa [pow_succ'] using hhi
        omega
      · exact Nat.div_pos hlo (Nat.two_pow_pos _)
    omega

theorem lla_of_level_le {l n : ℕ} (h : level n ≤ l) : lla l n = n := by
  simp [lla, h]

theorem lla_eq_self_of_ge_numLevels {N l n : ℕ} (hn : n < N) (hl : numLevels N ≤ l) :
    lla l n = n :=
  lla_of_level_le (le_trans (le_of_lt (level_lt_numLevels hn)) hl)

theorem level_lla_of_ge {l n : ℕ} (h : l ≤ level n) : level (lla l n) = l := by
  by_cases heq : level n = l
  · rw [lla_of_level_le (le_of_eq heq), heq]
  · have hlt : ¬ level n ≤ l := by omega
    simp only [lla, hlt, ↓reduceIte]
    have hd : 2 ^ l ≤ (n + 1) / 2 ^ (level n - l) := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add]
      have hadd : l + (level n - l) = level n := by omega
      rw [hadd]
      exact pow_level_le n
    have hhi : (n + 1) / 2 ^ (level n - l) < 2 ^ (l + 1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      have hadd : l + 1 + (level n - l) = level n + 1 := by omega
      rw [hadd]
      exact lt_pow_level_succ n
    have h1 : 1 ≤ (n + 1) / 2 ^ (level n - l) :=
      le_trans (Nat.one_le_pow l 2 (by norm_num)) hd
    have hadd1 : (n + 1) / 2 ^ (level n - l) - 1 + 1 = (n + 1) / 2 ^ (level n - l) := by omega
    rw [level, hadd1]
    exact le_antisymm
      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hhi))
      (Nat.le_log_of_pow_le (by norm_num) hd)

theorem lla_inSubtree (l n : ℕ) : InSubtree (lla l n) n := by
  by_cases h : level n ≤ l
  · rw [lla_of_level_le h]
    exact InSubtree.refl
  · have hge : l ≤ level n := by omega
    have hlev : level (lla l n) = l := level_lla_of_ge hge
    rw [inSubtree_iff_div, hlev]
    refine ⟨hge, ?_⟩
    simp only [lla, h, ↓reduceIte]
    have hd : 1 ≤ (n + 1) / 2 ^ (level n - l) := by
      have h1 : 2 ^ l ≤ (n + 1) / 2 ^ (level n - l) := by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add]
        have hadd : l + (level n - l) = level n := by omega
        rw [hadd]
        exact pow_level_le n
      exact le_trans (Nat.one_le_pow l 2 (by norm_num)) h1
    omega

theorem lla_le (l n : ℕ) : lla l n ≤ n := (lla_inSubtree l n).le

theorem level_lla_le (l n : ℕ) : level (lla l n) ≤ l := by
  by_cases h : level n ≤ l
  · rw [lla_of_level_le h]; exact h
  · rw [level_lla_of_ge (by omega)]

theorem lla_eq_of_inSubtree {l s n : ℕ} (hl : level s = l) (hsub : InSubtree s n) :
    lla l n = s := by
  have hge : l ≤ level n := by rw [← hl]; exact hsub.level_le
  by_cases heq : level n = l
  · rw [lla_of_level_le (le_of_eq heq)]
    exact hsub.eq_of_level_eq (heq.trans hl.symm)
  · have hnot : ¬ level n ≤ l := by omega
    have hdiv := ((inSubtree_iff_div s n).mp hsub).2
    rw [hl] at hdiv
    simp only [lla, hnot, ↓reduceIte, hdiv]
    omega

theorem lla_eq_iff_inSubtree {l s n : ℕ} (hl : level s = l) :
    lla l n = s ↔ InSubtree s n := by
  constructor
  · intro heq
    rw [← heq]
    exact lla_inSubtree l n
  · exact lla_eq_of_inSubtree hl

theorem lla_eq_iff_eq_of_level_lt {l s n : ℕ} (hl : level s < l) :
    lla l n = s ↔ n = s := by
  constructor
  · intro heq
    by_cases h : level n ≤ l
    · rw [lla_of_level_le h] at heq; exact heq
    · have hlev := level_lla_of_ge (by omega : l ≤ level n)
      rw [heq] at hlev
      omega
  · rintro rfl
    exact lla_of_level_le (le_of_lt hl)

theorem card_filter_lla_eq_of_level_eq {N l s : ℕ} (hl : level s = l) :
    ((Finset.range N).filter (fun n ↦ lla l n = s)).card = subtreeSize N s := by
  have h : (Finset.range N).filter (fun n ↦ lla l n = s) = subtreeFinset N s := by
    ext n
    simp [subtreeFinset, lla_eq_iff_inSubtree hl]
  rw [h, subtreeSize]

theorem card_filter_lla_eq_of_level_lt {N l s : ℕ} (hl : level s < l) (hs : s < N) :
    ((Finset.range N).filter (fun n ↦ lla l n = s)).card = 1 := by
  have h : (Finset.range N).filter (fun n ↦ lla l n = s) = {s} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      lla_eq_iff_eq_of_level_lt hl]
    exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq ▸ hs, heq⟩⟩
  rw [h, Finset.card_singleton]

/-! ### Left-Balanced BinaryTree Representation and k-d Tree Validity -/

/-- Auxiliary builder turning a level-order list into a `BinaryTree` starting from node `s`,
bounded by fuel `fuel`. -/
@[expose]
def toBinaryTreeAux {α : Type*} (pts : List α) : ℕ → ℕ → BinaryTree α
  | 0, _ => .nil
  | fuel + 1, s =>
    if h : s < pts.length then
      .node pts[s] (toBinaryTreeAux pts fuel (lChild s)) (toBinaryTreeAux pts fuel (rChild s))
    else
      .nil

/-- Canonical `BinaryTree` represented by a 0-indexed level-order array `pts`. -/
@[expose]
def toBinaryTree {α : Type*} (pts : List α) : BinaryTree α :=
  toBinaryTreeAux pts pts.length 0

private theorem toBinaryTreeAux_eq_of_ge {α : Type*} (pts : List α) :
    ∀ fuel s, pts.length ≤ s + fuel →
      toBinaryTreeAux pts fuel s =
        if h : s < pts.length then
          .node pts[s] (toBinaryTreeAux pts (pts.length - lChild s) (lChild s))
            (toBinaryTreeAux pts (pts.length - rChild s) (rChild s))
        else .nil
  | 0, s, hge => by
    have hnot : ¬ s < pts.length := by omega
    simp [toBinaryTreeAux, hnot]
  | fuel + 1, s, hge => by
    simp only [toBinaryTreeAux]
    split_ifs with hs
    · have hl : pts.length ≤ lChild s + fuel := by simp only [lChild]; omega
      have hr : pts.length ≤ rChild s + fuel := by simp only [rChild]; omega
      have hll : pts.length ≤ lChild s + (pts.length - lChild s) := by omega
      have hrr : pts.length ≤ rChild s + (pts.length - rChild s) := by omega
      congr 1
      · rw [toBinaryTreeAux_eq_of_ge pts fuel (lChild s) hl,
          toBinaryTreeAux_eq_of_ge pts (pts.length - lChild s) (lChild s) hll]
      · rw [toBinaryTreeAux_eq_of_ge pts fuel (rChild s) hr,
          toBinaryTreeAux_eq_of_ge pts (pts.length - rChild s) (rChild s) hrr]
    · rfl

private theorem numNodes_toBinaryTreeAux {α : Type*} (pts : List α) :
    ∀ fuel s, pts.length ≤ s + fuel →
      (toBinaryTreeAux pts fuel s).numNodes = subtreeSize pts.length s
  | 0, s, hge => by
    simp only [toBinaryTreeAux, BinaryTree.numNodes]
    exact (subtreeSize_eq_zero_of_le (by omega)).symm
  | fuel + 1, s, hge => by
    simp only [toBinaryTreeAux]
    split_ifs with hs
    · simp only [BinaryTree.numNodes]
      have hl : pts.length ≤ lChild s + fuel := by simp only [lChild]; omega
      have hr : pts.length ≤ rChild s + fuel := by simp only [rChild]; omega
      rw [numNodes_toBinaryTreeAux pts fuel (lChild s) hl,
        numNodes_toBinaryTreeAux pts fuel (rChild s) hr,
        subtreeSize_eq_one_add_children hs]
      omega
    · simp only [BinaryTree.numNodes]
      exact (subtreeSize_eq_zero_of_le (by omega)).symm

/-- Every `toBinaryTree pts` has total node count equal to `pts.length`. -/
theorem numNodes_toBinaryTree {α : Type*} (pts : List α) :
    (toBinaryTree pts).numNodes = pts.length := by
  rw [toBinaryTree, numNodes_toBinaryTreeAux pts pts.length 0 (by omega), subtreeSize_root]

/-- Left-balanced completeness predicate on a `BinaryTree` at node index `s` in a tree of `N`
nodes: every sub-tree rooted at index `s` has size `subtreeSize N s`, with left and right
sub-trees recursively matching `lChild s` and `rChild s`. -/
def IsLeftBalancedAt {α : Type*} (N : ℕ) : ℕ → BinaryTree α → Prop
  | s, .nil => N ≤ s
  | s, .node _ l r =>
    s < N ∧ l.numNodes = subtreeSize N (lChild s) ∧ r.numNodes = subtreeSize N (rChild s) ∧
      IsLeftBalancedAt N (lChild s) l ∧ IsLeftBalancedAt N (rChild s) r

private theorem isLeftBalancedAt_toBinaryTreeAux {α : Type*} (pts : List α) :
    ∀ fuel s, pts.length ≤ s + fuel →
      IsLeftBalancedAt pts.length s (toBinaryTreeAux pts fuel s)
  | 0, s, hge => by
    simp only [toBinaryTreeAux, IsLeftBalancedAt]
    omega
  | fuel + 1, s, hge => by
    simp only [toBinaryTreeAux]
    split_ifs with hs
    · have hl : pts.length ≤ lChild s + fuel := by simp only [lChild]; omega
      have hr : pts.length ≤ rChild s + fuel := by simp only [rChild]; omega
      exact ⟨hs,
        numNodes_toBinaryTreeAux pts fuel (lChild s) hl,
        numNodes_toBinaryTreeAux pts fuel (rChild s) hr,
        isLeftBalancedAt_toBinaryTreeAux pts fuel (lChild s) hl,
        isLeftBalancedAt_toBinaryTreeAux pts fuel (rChild s) hr⟩
    · simp only [IsLeftBalancedAt]; omega

/-- `IsLeftBalancedAt` characterization on an empty `BinaryTree`. -/
theorem isLeftBalancedAt_nil_iff {α : Type*} (N s : ℕ) :
    IsLeftBalancedAt N s (.nil : BinaryTree α) ↔ N ≤ s := by
  rfl

/-- Any level-order array `pts` induces a left-balanced complete `BinaryTree` at root `0`. -/
theorem isLeftBalanced_toBinaryTree {α : Type*} (pts : List α) :
    IsLeftBalancedAt pts.length 0 (toBinaryTree pts) :=
  isLeftBalancedAt_toBinaryTreeAux pts pts.length 0 (by omega)

/-- k-d tree spatial partitioning invariant for a level-order array of `k`-dimensional points
with per-node splitting dimension function `dim : ℕ → Fin k` (Section 1, p. 1). -/
def IsKDTree {α : Type*} [LinearOrder α] {k : ℕ}
    (dim : ℕ → Fin k) (pts : List (Fin k → α)) : Prop :=
  ∀ (s u : ℕ) (hs : s < pts.length) (hu : u < pts.length),
    (InSubtree (lChild s) u → pts[u] (dim s) ≤ pts[s] (dim s)) ∧
    (InSubtree (rChild s) u → pts[s] (dim s) ≤ pts[u] (dim s))

/-- Semantic characterization of `IsKDTree`. -/
theorem isKDTree_iff {α : Type*} [LinearOrder α] {k : ℕ}
    (dim : ℕ → Fin k) (pts : List (Fin k → α)) :
    IsKDTree dim pts ↔
      ∀ (s u : ℕ) (hs : s < pts.length) (hu : u < pts.length),
        (InSubtree (lChild s) u → pts[u] (dim s) ≤ pts[s] (dim s)) ∧
        (InSubtree (rChild s) u → pts[s] (dim s) ≤ pts[u] (dim s)) := by
  rfl

/-- Round-robin splitting dimension `level s % k` at node `s` (Section 2, p. 2). -/
@[expose]
def roundRobinDim {k : ℕ} (hk : 0 < k) (s : ℕ) : Fin k :=
  ⟨level s % k, Nat.mod_lt _ hk⟩

/-- The underlying natural value of `roundRobinDim hk s` is `level s % k`. -/
theorem roundRobinDim_val {k : ℕ} (hk : 0 < k) (s : ℕ) :
    (roundRobinDim hk s).val = level s % k := rfl

/-- Validity predicate for a round-robin left-balanced k-d tree (Sections 1–5). -/
def IsRoundRobinKDTree {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) : Prop :=
  IsKDTree (roundRobinDim hk) pts

/-- Semantic characterization of `IsRoundRobinKDTree`. -/
theorem isRoundRobinKDTree_iff {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (pts : List (Fin k → α)) :
    IsRoundRobinKDTree hk pts ↔ IsKDTree (roundRobinDim hk) pts := by
  rfl

/-! ### Observation 2.1 -/

/-- Local pivot index `subtreeSize N (lChild s)` within the sorted sub-tree list `S(s)`
(Section 2.1, Observation 2.1). -/
def localPivotPos (N s : ℕ) : ℕ := subtreeSize N (lChild s)

/-- General-dimension form of Observation 2.1:
for any node `s < N` and any list `S` of `subtreeSize N s` points sorted along coordinate `d`,
the index `localPivotPos N s = subtreeSize N (lChild s)` is in bounds, splits `S` into
left/right sub-tree lists of exact sizes `subtreeSize N (lChild s)` and
`subtreeSize N (rChild s)`, and satisfies the k-d tree ordering inequalities relative to
the pivot element. -/
theorem observation_pivot_dim {α : Type*} [LinearOrder α] {k : ℕ}
    {N s : ℕ} (hs : s < N) (d : Fin k) (S : List (Fin k → α))
    (hlen : S.length = subtreeSize N s)
    (hsort : S.Pairwise (fun a b ↦ a d ≤ b d)) :
    ∃ hp : localPivotPos N s < S.length,
      (S.take (localPivotPos N s)).length = subtreeSize N (lChild s) ∧
      (S.drop (localPivotPos N s + 1)).length = subtreeSize N (rChild s) ∧
      (∀ (i : ℕ) (hi : i < S.length), i < localPivotPos N s →
        S[i] d ≤ (S[localPivotPos N s]'hp) d) ∧
      (∀ (i : ℕ) (hi : i < S.length), localPivotPos N s < i →
        (S[localPivotPos N s]'hp) d ≤ S[i] d) := by
  have hdec := subtreeSize_eq_one_add_children hs
  have hp : localPivotPos N s < S.length := by simp only [localPivotPos]; omega
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · simp only [localPivotPos, List.length_take]
    omega
  · simp only [localPivotPos, List.length_drop]
    omega
  · intro i hi hilt
    exact List.pairwise_iff_getElem.mp hsort i (localPivotPos N s) hi hp hilt
  · intro i hi hpgt
    exact List.pairwise_iff_getElem.mp hsort (localPivotPos N s) i hp hi hpgt

/-- **Observation 2.1** (`\label{observation-pivot}`, `main.tex:241-251`):
for a sequential list `S` of the `subtreeSize N s` points belonging to sub-tree `s`, sorted by
their `(level s % k)`-th coordinate, `localPivotPos N s = subtreeSize N (lChild s)` is the k-d
tree pivot position: `S[localPivotPos N s]` is the root node `s`, the preceding elements satisfy
`≤` in dimension `level s % k` and form the left sub-tree of size `subtreeSize N (lChild s)`,
and the succeeding elements satisfy `≥` and form the right sub-tree of size
`subtreeSize N (rChild s)`. -/
theorem observation_pivot {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    {N s : ℕ} (hs : s < N) (S : List (Fin k → α))
    (hlen : S.length = subtreeSize N s)
    (hsort : S.Pairwise (fun a b ↦ a (roundRobinDim hk s) ≤ b (roundRobinDim hk s))) :
    ∃ hp : localPivotPos N s < S.length,
      (S.take (localPivotPos N s)).length = subtreeSize N (lChild s) ∧
      (S.drop (localPivotPos N s + 1)).length = subtreeSize N (rChild s) ∧
      (∀ (i : ℕ) (hi : i < S.length), i < localPivotPos N s →
        S[i] (roundRobinDim hk s) ≤ (S[localPivotPos N s]'hp) (roundRobinDim hk s)) ∧
      (∀ (i : ℕ) (hi : i < S.length), localPivotPos N s < i →
        (S[localPivotPos N s]'hp) (roundRobinDim hk s) ≤ S[i] (roundRobinDim hk s)) :=
  observation_pivot_dim hs (roundRobinDim hk s) S hlen hsort

end Papers.arxiv_2211_00120
