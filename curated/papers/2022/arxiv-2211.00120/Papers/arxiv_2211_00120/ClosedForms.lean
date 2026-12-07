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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2211_00120.TreeIndexing
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Time Formulas for Sub-tree Size `ss(s)` and Segment Begin `sb(s, l)`

This module formalizes Section 4 (`\label{sec:ss}` and `\label{sec:sb}`) of Ingo Wald,
*"GPU-friendly, Parallel, and (Almost-)In-Place Construction of Left-Balanced k-d Trees"*
(`arXiv:2211.00120`, Revision 3 / v4):

- First lowest-level child `fllc`, its characterization as iterated `lChild`, and the bitwise
  identity `~~~((~~~s) <<< m)` on `BitVec w` (in particular 32-bit words with no overflow for
  all `N < 2 ^ 31`).
- Closed-form $O(1)$ sub-tree size `ssFormula` and proof `ssFormula_eq_subtreeSize` that it
  equals the exact cardinality `subtreeSize N s` for all `N, s : ℕ`.
- Number of left siblings `nls`, summation definition `sbSum`, closed-form $O(1)$ formula
  `sbFormula`, and proof `sbFormula_eq_sbSum` that `sbFormula N s l = sbSum N s l` on every
  valid level `l < numLevels N` and `s ∈ [F(l), F(l + 1)]`.
- Segment partitioning and monotonicity properties used in Section 3.
-/

public section

namespace Papers.arxiv_2211_00120

/-! ### First Lowest-Level Child (`fllc`) and Bitwise Identities (Section 4.1) -/

/-- Repeatedly applying `lChild` `m` times yields `(s + 1) * 2 ^ m - 1`. -/
theorem lChild_iterate_eq (s m : ℕ) : lChild^[m] s = (s + 1) * 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hlc := lChild_add_one ((s + 1) * 2 ^ m - 1)
    have hpos : 1 ≤ (s + 1) * 2 ^ m := Nat.mul_pos (by omega) (Nat.two_pow_pos m)
    rw [pow_succ, ← mul_assoc]
    omega

/-- First lowest-level child `fllc(N, s)` of node `s` on level `numLevels N - 1`
(Section 4.1, `main.tex:490-501`). -/
@[expose]
def fllc (N s : ℕ) : ℕ :=
  (s + 1) * 2 ^ (numLevels N - level s - 1) - 1

/-- `fllc N s` equals `lChild` iterated `numLevels N - level s - 1` times from `s`. -/
theorem fllc_eq_iterate_lChild (N s : ℕ) :
    fllc N s = lChild^[numLevels N - level s - 1] s :=
  (lChild_iterate_eq s (numLevels N - level s - 1)).symm

/-- Section 4.1 bitwise identity `~((~s) << m) = (s + 1) * 2 ^ m - 1` on `w`-bit vectors
whenever `(s.toNat + 1) * 2 ^ m ≤ 2 ^ w`. -/
theorem fllc_bitvec {w : ℕ} (s : BitVec w) (m : ℕ)
    (hfit : (s.toNat + 1) * 2 ^ m ≤ 2 ^ w) :
    (~~~((~~~s) <<< m)).toNat = (s.toNat + 1) * 2 ^ m - 1 := by
  rw [BitVec.toNat_not, BitVec.toNat_shiftLeft, BitVec.toNat_not, Nat.shiftLeft_eq]
  have hs : s.toNat < 2 ^ w := s.isLt
  have hP : 1 ≤ 2 ^ m := Nat.two_pow_pos m
  have hAP : 1 ≤ (s.toNat + 1) * 2 ^ m := Nat.mul_pos (by omega) hP
  have hsub : 2 ^ w - 1 - s.toNat = 2 ^ w - (s.toNat + 1) := by omega
  rw [hsub]
  have hprod : (2 ^ w - (s.toNat + 1)) * 2 ^ m + (s.toNat + 1) * 2 ^ m = 2 ^ w * 2 ^ m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hle_mul : 2 ^ w ≤ 2 ^ w * 2 ^ m := Nat.le_mul_of_pos_right _ hP
  by_cases heq : (s.toNat + 1) * 2 ^ m = 2 ^ w
  · have hmul : (2 ^ w - (s.toNat + 1)) * 2 ^ m = 2 ^ w * (2 ^ m - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [hmul, Nat.mul_mod_right]
    omega
  · have hlt : (s.toNat + 1) * 2 ^ m < 2 ^ w := by omega
    have hmul : (2 ^ w - (s.toNat + 1)) * 2 ^ m =
        2 ^ w * (2 ^ m - 1) + (2 ^ w - (s.toNat + 1) * 2 ^ m) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

/-- No-overflow bound for 32-bit signed/unsigned `fllc`: for any tree size `N < 2 ^ 31`
and any node `s < N`, `(s + 1) * 2 ^ (numLevels N - level s - 1) < 2 ^ 31`. -/
theorem fllc_no_overflow_32 {N s : ℕ} (hN : N < 2 ^ 31) (hs : s < N) :
    (s + 1) * 2 ^ (numLevels N - level s - 1) < 2 ^ 31 := by
  have hlev : level s < numLevels N := level_lt_numLevels hs
  have hL : numLevels N ≤ 31 := by
    rw [numLevels_eq_log_succ (by omega)]
    have hlog : Nat.log 2 N < 31 := Nat.log_lt_of_lt_pow (by omega) hN
    omega
  have h1 : s + 1 < 2 ^ (level s + 1) := lt_pow_level_succ s
  calc (s + 1) * 2 ^ (numLevels N - level s - 1)
      < 2 ^ (level s + 1) * 2 ^ (numLevels N - level s - 1) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    _ = 2 ^ numLevels N := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hL

/-- Section 4.1 32-bit bitwise formula `fllc_s = ~((~s) << (L - l - 1))` matches `fllc N s`
exactly for every `N < 2 ^ 31` and `s < N`. -/
theorem fllc_eq_bitvec32 {N s : ℕ} (hN : N < 2 ^ 31) (hs : s < N) :
    (~~~((~~~(BitVec.ofNat 32 s)) <<< (numLevels N - level s - 1))).toNat = fllc N s := by
  have hs32 : s < 2 ^ 32 := by omega
  have hto : (BitVec.ofNat 32 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs32]
  have hfit : ((BitVec.ofNat 32 s).toNat + 1) * 2 ^ (numLevels N - level s - 1) ≤ 2 ^ 32 := by
    rw [hto]
    have h31 := fllc_no_overflow_32 hN hs
    omega
  rw [fllc_bitvec _ _ hfit, hto, fllc]

/-! ### Closed-Form $O(1)$ Sub-tree Size `ss(s)` (Section 4.1) -/

/-- Number of nodes of sub-tree `s` living on the lowest level `numLevels N - 1`
(Section 4.1, `main.tex:510`). -/
@[expose]
def lowestLevelCount (N s : ℕ) : ℕ :=
  min (N - fllc N s) (2 ^ (numLevels N - level s - 1))

/-- Constant-time closed-form formula for sub-tree size `ss(s)`
(Section 4.1, `main.tex:517-521`). -/
@[expose]
def ssFormula (N s : ℕ) : ℕ :=
  (2 ^ (numLevels N - level s - 1) - 1) + lowestLevelCount N s

private theorem sum_two_pow_range (m : ℕ) : ∑ d ∈ Finset.range m, 2 ^ d = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    omega

/-- **Section 4.1 Main Identity (`\label{sec:ss}`, `main.tex:517-521`)**:
the $O(1)$ closed-form expression `ssFormula N s` equals the exact sub-tree cardinality
`subtreeSize N s` for every tree size `N` and every node index `s`. -/
theorem ssFormula_eq_subtreeSize (N s : ℕ) : ssFormula N s = subtreeSize N s := by
  by_cases hs : s < N
  · let L := numLevels N
    let l := level s
    let m := L - l - 1
    have hN : 0 < N := by omega
    have hl : l < L := level_lt_numLevels hs
    have hlm : l + m = L - 1 := by omega
    let layer : ℕ → Finset ℕ := fun d ↦ Finset.Ico ((s + 1) * 2 ^ d - 1) ((s + 2) * 2 ^ d - 1)
    let inner : Finset ℕ := (Finset.range m).biUnion layer
    let bottom : Finset ℕ := Finset.Ico (fllc N s) (min N (fllc N s + 2 ^ m))
    have hlayer_card : ∀ d, (layer d).card = 2 ^ d := by
      intro d
      simp only [layer, Nat.card_Ico]
      have h1 : 1 ≤ (s + 1) * 2 ^ d := Nat.mul_pos (by omega) (Nat.two_pow_pos d)
      have h2 : (s + 2) * 2 ^ d = (s + 1) * 2 ^ d + 2 ^ d := by ring
      rw [h2]
      exact (by omega : ∀ a b : ℕ, 1 ≤ a → a + b - 1 - (a - 1) = b) _ _ h1
    have hlayer_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) layer := by
      intro d₁ _ d₂ _ hne
      change Disjoint (layer d₁) (layer d₂)
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      simp only [layer, Finset.mem_Ico] at hn₁ hn₂
      have hlev₁ := ((inSubtree_and_level_eq_iff s d₁ n).mpr hn₁).2
      have hlev₂ := ((inSubtree_and_level_eq_iff s d₂ n).mpr hn₂).2
      exact hne (by omega)
    have hinner_card : inner.card = 2 ^ m - 1 := by
      rw [Finset.card_biUnion hlayer_disj]
      simp only [hlayer_card]
      exact sum_two_pow_range m
    have hbottom_card : bottom.card = lowestLevelCount N s := by
      change (Finset.Ico (fllc N s) (min N (fllc N s + 2 ^ (numLevels N - level s - 1)))).card =
        min (N - fllc N s) (2 ^ (numLevels N - level s - 1))
      rw [Nat.card_Ico]
      generalize 2 ^ (numLevels N - level s - 1) = W
      omega
    have hbot_hi : fllc N s + 2 ^ m = (s + 2) * 2 ^ m - 1 := by
      change (s + 1) * 2 ^ m - 1 + 2 ^ m = (s + 2) * 2 ^ m - 1
      have h1 : 1 ≤ (s + 1) * 2 ^ m := Nat.mul_pos (by omega) (Nat.two_pow_pos m)
      have h2 : (s + 2) * 2 ^ m = (s + 1) * 2 ^ m + 2 ^ m := by ring
      rw [h2]
      exact (by omega : ∀ a b : ℕ, 1 ≤ a → a - 1 + b = a + b - 1) _ _ h1
    have hdisj_ib : Disjoint inner bottom := by
      rw [Finset.disjoint_left]
      intro n hni hnb
      simp only [inner, Finset.mem_biUnion, Finset.mem_range, layer, Finset.mem_Ico] at hni
      rcases hni with ⟨d, hdm, hnd⟩
      simp only [bottom, Finset.mem_Ico, lt_min_iff] at hnb
      have hlev_i := ((inSubtree_and_level_eq_iff s d n).mpr hnd).2
      have hnb' : (s + 1) * 2 ^ m - 1 ≤ n ∧ n < (s + 2) * 2 ^ m - 1 := by
        refine ⟨hnb.1, ?_⟩
        rw [← hbot_hi]
        exact hnb.2.2
      have hlev_b := ((inSubtree_and_level_eq_iff s m n).mpr hnb').2
      omega
    have hset : subtreeFinset N s = inner ∪ bottom := by
      ext n
      simp only [mem_subtreeFinset, Finset.mem_union, inner, Finset.mem_biUnion,
        Finset.mem_range, layer, bottom, Finset.mem_Ico, lt_min_iff]
      constructor
      · intro ⟨hnN, hsub⟩
        have hle_s : l ≤ level n := hsub.level_le
        have hlt_L : level n < L := level_lt_numLevels hnN
        set d := level n - l
        have hlev : level n = l + d := by omega
        have hmem := (inSubtree_and_level_eq_iff s d n).mp ⟨hsub, hlev⟩
        by_cases hdm : d < m
        · exact Or.inl ⟨d, hdm, hmem⟩
        · have hd_eq : d = m := by omega
          rw [hd_eq] at hmem
          refine Or.inr ⟨hmem.1, hnN, ?_⟩
          rw [hbot_hi]
          exact hmem.2
      · rintro (⟨d, hdm, hnd⟩ | ⟨hlo, hnN, hhi⟩)
        · have hpair := (inSubtree_and_level_eq_iff s d n).mpr hnd
          have hlt_prev : level n < L - 1 := by omega
          have hnN : n < N :=
            lt_trans (lt_fullTreeSize_iff.mpr hlt_prev) (fullTreeSize_numLevels_sub_one_lt hN)
          exact ⟨hnN, hpair.1⟩
        · have hpair : (s + 1) * 2 ^ m - 1 ≤ n ∧ n < (s + 2) * 2 ^ m - 1 := by
            refine ⟨hlo, ?_⟩
            rw [← hbot_hi]
            exact hhi
          exact ⟨hnN, ((inSubtree_and_level_eq_iff s m n).mpr hpair).1⟩
    rw [← card_subtreeFinset, hset, Finset.card_union_of_disjoint hdisj_ib,
      hinner_card, hbottom_card]
    rfl
  · have hge : N ≤ s := Nat.le_of_not_lt hs
    have hsub0 : subtreeSize N s = 0 := subtreeSize_eq_zero_of_le hge
    have hlev : numLevels N - 1 ≤ level s := numLevels_sub_one_le_level hge
    have hm0 : numLevels N - level s - 1 = 0 := by omega
    rw [hsub0]
    simp only [ssFormula, lowestLevelCount, fllc, hm0, pow_zero, mul_one,
      Nat.add_sub_cancel, Nat.sub_self, zero_add]
    have hdiff : N - s = 0 := by omega
    simp [hdiff]

/-! ### Closed-Form $O(1)$ Segment Begin `sb(s, l)` (Section 4.2) -/

/-- Number of left siblings `nls(s) = s - F(level s)` of node `s` on its level
(Section 4.2, `main.tex:552-554`). -/
@[expose]
def nls (s : ℕ) : ℕ := s - fullTreeSize (level s)

/-- Direct summation definition of segment begin `sb(s, l) = F(l) + ∑_{i=F(l)}^{s-1} ss(i)`
(Section 4.2, `main.tex:547`). -/
def sbSum (N s l : ℕ) : ℕ :=
  fullTreeSize l + ∑ i ∈ Finset.Ico (fullTreeSize l) s, subtreeSize N i

/-- Expansion of `sbSum` as `F(l)` plus the sum of left-sibling sub-tree sizes. -/
theorem sbSum_eq_add_sum (N s l : ℕ) :
    sbSum N s l = fullTreeSize l + ∑ i ∈ Finset.Ico (fullTreeSize l) s, subtreeSize N i := by
  rfl

/-- Constant-time closed-form formula for segment begin `sb(s, l)`
(Section 4.2, `main.tex:571-576`). -/
@[expose]
def sbFormula (N s l : ℕ) : ℕ :=
  fullTreeSize l
    + (s - fullTreeSize l) * (2 ^ (numLevels N - l - 1) - 1)
    + min ((s - fullTreeSize l) * 2 ^ (numLevels N - l - 1))
        (N - fullTreeSize (numLevels N - 1))

private theorem sum_min_sub_mul (B W r : ℕ) :
    ∑ j ∈ Finset.range r, min (B - j * W) W = min (r * W) B := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul]
    omega

/-- Helper identity relating `fllc` of the `j`-th node on level `l` to the start of the
lowest tree level `F(L - 1)`. -/
theorem fllc_level_node {N l j : ℕ} (hl : l < numLevels N) (hj : j < 2 ^ l) :
    fllc N (fullTreeSize l + j) =
      fullTreeSize (numLevels N - 1) + j * 2 ^ (numLevels N - l - 1) := by
  have hlm : l + (numLevels N - l - 1) = numLevels N - 1 := by omega
  have hFl := fullTreeSize_add_one l
  have hFl1 := fullTreeSize_succ_eq_add_pow l
  have hFL := fullTreeSize_add_one (numLevels N - 1)
  have hlev : level (fullTreeSize l + j) = l := by
    rw [level_eq_iff]
    omega
  rw [fllc, hlev]
  have hadd : fullTreeSize l + j + 1 = 2 ^ l + j := by omega
  rw [hadd, Nat.add_mul, ← pow_add, hlm]
  omega

/-- When `s ≤ fullTreeSize l`, `sbFormula N s l = fullTreeSize l`. -/
theorem sbFormula_of_le (N s l : ℕ) (h : s ≤ fullTreeSize l) :
    sbFormula N s l = fullTreeSize l := by
  have h0 : s - fullTreeSize l = 0 := by omega
  simp [sbFormula, h0]

/-- **Section 4.2 Main Identity (`\label{sec:sb}`, `main.tex:547, 571-576`)**:
for any tree size `N`, level `l < numLevels N`, and node index `s ∈ [F(l), F(l + 1)]`,
the $O(1)$ closed-form expression `sbFormula N s l` equals the exact prefix sum
`sbSum N s l = F(l) + ∑_{i=F(l)}^{s-1} ss(i)`. -/
theorem sbFormula_eq_sbSum {N s l : ℕ} (hl : l < numLevels N)
    (hs_lo : fullTreeSize l ≤ s) (hs_hi : s ≤ fullTreeSize (l + 1)) :
    sbFormula N s l = sbSum N s l := by
  let m := numLevels N - l - 1
  let r := s - fullTreeSize l
  let B := N - fullTreeSize (numLevels N - 1)
  have hFl1 := fullTreeSize_succ_eq_add_pow l
  have hr : r ≤ 2 ^ l := by
    change s - fullTreeSize l ≤ 2 ^ l
    omega
  have hreindex :
      ∑ i ∈ Finset.Ico (fullTreeSize l) s, subtreeSize N i =
        ∑ j ∈ Finset.range r, subtreeSize N (fullTreeSize l + j) := by
    have hs_eq : s = fullTreeSize l + r := by omega
    rw [hs_eq]
    have hbij : Finset.Ico (fullTreeSize l) (fullTreeSize l + r) =
        (Finset.range r).map ⟨(fullTreeSize l + ·), add_right_injective _⟩ := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨hlo, hhi⟩
        exact ⟨x - fullTreeSize l, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hbij, Finset.sum_map]
    rfl
  have hterm : ∀ j ∈ Finset.range r,
      subtreeSize N (fullTreeSize l + j) = (2 ^ m - 1) + min (B - j * 2 ^ m) (2 ^ m) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj2 : j < 2 ^ l := lt_of_lt_of_le hj hr
    have hlev : level (fullTreeSize l + j) = l := by
      rw [level_eq_iff]
      omega
    rw [← ssFormula_eq_subtreeSize, ssFormula, lowestLevelCount,
      fllc_level_node hl hj2, hlev]
    have hsub : N - (fullTreeSize (numLevels N - 1) + j * 2 ^ m) = B - j * 2 ^ m := by
      dsimp only [B]
      omega
    exact congrArg ((2 ^ m - 1) + min · (2 ^ m)) hsub
  have hsum :
      ∑ j ∈ Finset.range r, subtreeSize N (fullTreeSize l + j) =
        r * (2 ^ m - 1) + min (r * 2 ^ m) B := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, Nat.nsmul_eq_mul, sum_min_sub_mul]
  rw [sbSum, hreindex, hsum, sbFormula]
  dsimp only [r, m, B]
  omega

/-- At the start of level `l`, `sbSum N (F(l)) l = F(l)`. -/
theorem sbSum_start (N l : ℕ) : sbSum N (fullTreeSize l) l = fullTreeSize l := by
  simp [sbSum]

/-- Recurrence for `sbSum`: advancing `s` by 1 adds `subtreeSize N s`. -/
theorem sbSum_succ {N s l : ℕ} (hs : fullTreeSize l ≤ s) :
    sbSum N (s + 1) l = sbSum N s l + subtreeSize N s := by
  simp only [sbSum]
  rw [Finset.sum_Ico_succ_top hs]
  omega

/-- Recurrence for `sbFormula`: for any node `s` on level `l`,
`sbFormula N (s + 1) l = sbFormula N s l + subtreeSize N s`. -/
theorem sbFormula_succ {N s l : ℕ} (hl : l < numLevels N) (hsl : level s = l) :
    sbFormula N (s + 1) l = sbFormula N s l + subtreeSize N s := by
  have ⟨hlo, hhi⟩ := level_eq_iff.mp hsl
  rw [sbFormula_eq_sbSum hl (by omega) (by omega),
    sbFormula_eq_sbSum hl hlo (le_of_lt hhi), sbSum_succ hlo]

/-- At the end of level `l` (`s = F(l + 1)`), `sbFormula N (F(l + 1)) l = N`. -/
theorem sbFormula_end {N l : ℕ} (hl : l < numLevels N) :
    sbFormula N (fullTreeSize (l + 1)) l = N := by
  have hN : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    simp at hl
  have hlm : l + (numLevels N - l - 1) = numLevels N - 1 := by omega
  have hdiff : fullTreeSize (l + 1) - fullTreeSize l = 2 ^ l := by
    rw [fullTreeSize_succ_eq_add_pow, Nat.add_sub_cancel_left]
  have hN_lo : fullTreeSize (numLevels N - 1) < N := fullTreeSize_numLevels_sub_one_lt hN
  have hN_hi : N ≤ fullTreeSize (numLevels N) := le_fullTreeSize_numLevels N
  have hFL_step : fullTreeSize (numLevels N) =
      fullTreeSize (numLevels N - 1) + 2 ^ (numLevels N - 1) := by
    have hL : numLevels N = (numLevels N - 1) + 1 := by omega
    conv_lhs => rw [hL]
    exact fullTreeSize_succ_eq_add_pow (numLevels N - 1)
  have hB : N - fullTreeSize (numLevels N - 1) ≤ 2 ^ (numLevels N - 1) := by omega
  rw [sbFormula, hdiff]
  have hpow : 2 ^ l * 2 ^ (numLevels N - l - 1) = 2 ^ (numLevels N - 1) := by
    rw [← pow_add, hlm]
  rw [hpow, min_eq_right hB]
  have h1 : 1 ≤ 2 ^ (numLevels N - l - 1) := Nat.two_pow_pos _
  have h2 : 1 ≤ 2 ^ l := Nat.two_pow_pos l
  have h3 : 1 ≤ 2 ^ (numLevels N - 1) := Nat.two_pow_pos _
  have hmul : 2 ^ l * (2 ^ (numLevels N - l - 1) - 1) = 2 ^ (numLevels N - 1) - 2 ^ l := by
    rw [Nat.mul_sub_left_distrib, mul_one, hpow]
  rw [hmul]
  have hFl_add := fullTreeSize_add_one l
  have hFL_add := fullTreeSize_add_one (numLevels N - 1)
  have hle_pow : 2 ^ l ≤ 2 ^ (numLevels N - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Monotonicity of `sbFormula` across nodes on level `l`. -/
theorem sbFormula_mono {N l s₁ s₂ : ℕ} (hl : l < numLevels N)
    (h1 : fullTreeSize l ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ fullTreeSize (l + 1)) :
    sbFormula N s₁ l ≤ sbFormula N s₂ l := by
  rw [sbFormula_eq_sbSum hl h1 (le_trans h12 h2),
    sbFormula_eq_sbSum hl (le_trans h1 h12) h2, sbSum, sbSum]
  have hsub : Finset.Ico (fullTreeSize l) s₁ ⊆ Finset.Ico (fullTreeSize l) s₂ :=
    Finset.Ico_subset_Ico_right h12
  have hsum :
      ∑ i ∈ Finset.Ico (fullTreeSize l) s₁, subtreeSize N i ≤
        ∑ i ∈ Finset.Ico (fullTreeSize l) s₂, subtreeSize N i :=
    Finset.sum_le_sum_of_subset hsub
  omega

/-- For every node `s` on level `l < numLevels N`, its segment `[sb(s, l), sb(s, l) + ss(s))`
lies inside `[F(l), N)`. -/
theorem sbFormula_bounds {N s l : ℕ} (hl : l < numLevels N) (hsl : level s = l) :
    fullTreeSize l ≤ sbFormula N s l ∧ sbFormula N s l + subtreeSize N s ≤ N := by
  have ⟨hlo, hhi⟩ := level_eq_iff.mp hsl
  refine ⟨?_, ?_⟩
  · simp only [sbFormula]
    omega
  · calc sbFormula N s l + subtreeSize N s
        = sbFormula N (s + 1) l := (sbFormula_succ hl hsl).symm
      _ ≤ sbFormula N (fullTreeSize (l + 1)) l :=
          sbFormula_mono hl (by omega) (by omega) (le_refl _)
      _ = N := sbFormula_end hl

/-- On the lowest level `l = numLevels N - 1`, `sbFormula N s l = s` for every node `s < N`
on that level (since every lowest-level sub-tree has size `1`). -/
theorem sbFormula_last_level {N s : ℕ} (hs : s < N) (hsl : level s = numLevels N - 1) :
    sbFormula N s (numLevels N - 1) = s := by
  have ⟨hlo, _⟩ := level_eq_iff.mp hsl
  have hm : numLevels N - (numLevels N - 1) - 1 = 0 := by omega
  simp only [sbFormula, hm, pow_zero, Nat.sub_self, mul_zero, add_zero, mul_one]
  omega

/-- Every level-`l` sum of sub-tree sizes equals `N - F(l)`. -/
theorem sum_subtreeSize_level {N l : ℕ} (hl : l < numLevels N) :
    ∑ i ∈ Finset.Ico (fullTreeSize l) (fullTreeSize (l + 1)), subtreeSize N i =
      N - fullTreeSize l := by
  have hend := sbFormula_end hl
  rw [sbFormula_eq_sbSum hl (fullTreeSize_strictMono.monotone (by omega)) (le_refl _),
    sbSum] at hend
  omega

end Papers.arxiv_2211_00120
