module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.TextIndexing

/-!
# Worked Examples (Examples 1–7) and Joint Non-Vacuity Witnesses

Verifies all seven worked examples from `arXiv:2508.05124` (Examples 1–7)
using purely kernel-checked proofs (`decide`, `rfl`, and theorem instantiation; zero
`native_decide`), together with non-degenerate intended-domain joint non-vacuity witnesses for all
four headline theorems (`the_dynamic`, `the_pm_del`, `the_pm_edit`, `the_PSQ`) and both
observations (`obs_del`, `obs_ins_repaired`, `obs_ins_literal_counterexample`).

## Main definitions

* `ex1Text`, `ex1Pat`, `ex1SA`: `T = "ananabannabanaana"`, `P = "banana"` over `{a=0, b=1, n=2}`.
* `ex6Text`, `ex6Pat`: `T = "bababbbababb"`, `P = "ababab"` over `{a=0, b=1}`.

## Main results

* `example1_treeP_disjoint`: Example 1 (`TREE(P)` disjoint SA-interval decomposition).
* `example2_treeC_disjoint`: Example 2 (`TREE_c(P)` for `c ∈ {a, b, n}`).
* `example3_deletion`: Example 3 (deleting `T[13] = 'a'` yields occurrence at `10`).
* `example4_insertion`: Example 4 (inserting `'a'` after `7` yields `[5]`; inserting `'b'` at
  `-1` yields `[0]`).
* `example5_substring_insertion`: Example 5 (inserting `"na"` after `11` yields `[10]`).
* `example6_block_deletion`: Example 6 (deleting `T[5..6] = "bb"` yields Type-5 occurrences
  `[1, 3]`).
* `example7_sma_insertion`: Example 7 (inserting `'a'` after `4` advances `SMA(P^R)` from state
  `1` to `2` and yields Type-5 occurrence `[1]`).
* `nonvacuity_the_dynamic`, `nonvacuity_the_pm_del`, `nonvacuity_the_pm_edit`,
  `nonvacuity_the_PSQ`, `nonvacuity_obs_del_and_ins`: joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.DataStructure

private theorem list_eq_of_pairwise_lt_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) (List.not_mem_nil)
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) (List.not_mem_nil)
  | a :: as, b :: bs, h1, h2, hiff => by
    rw [List.pairwise_cons] at h1 h2
    have ha : a ∈ b :: bs := (hiff a).mp List.mem_cons_self
    have hb : b ∈ a :: as := (hiff b).mpr List.mem_cons_self
    have hab : a = b := by
      rcases List.mem_cons.mp ha with rfl | habs
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hbas
        · rfl
        · have h1' := h1.1 b hbas
          have h2' := h2.1 a habs
          omega
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt_iff h1.2 h2.2 fun x => ?_
    have hne_a : ∀ y ∈ as, y ≠ a := fun y hy => Nat.ne_of_gt (h1.1 y hy)
    have hne_b : ∀ y ∈ bs, y ≠ a := fun y hy => Nat.ne_of_gt (h2.1 y hy)
    constructor
    · intro hx
      rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem _ hx)) with rfl | hxb
      · exact absurd rfl (hne_a x hx)
      · exact hxb
    · intro hx
      rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hxa
      · exact absurd rfl (hne_b x hx)
      · exact hxa

private theorem occList_eq_of_check {P T expected : List ℕ}
    (hpw : expected.Pairwise (· < ·))
    (hiff : ∀ x, x < T.length + 1 →
      (x + P.length ≤ T.length ∧ (T.drop x).take P.length = P ↔ x ∈ expected))
    (hbnd : ∀ x ∈ expected, x < T.length + 1) :
    occList P T = expected := by
  refine list_eq_of_pairwise_lt_iff (pairwise_lt_occList P T) hpw fun x => ?_
  rw [mem_occList_iff, isOccurrence_iff_extract]
  by_cases hx : x < T.length + 1
  · exact hiff x hx
  · constructor
    · intro ho; omega
    · intro hm; exact absurd (hbnd x hm) hx

/-! ## Concrete Strings for Examples 1–7 -/

/-- `T = "ananabannabanaana"` encoded over `{a = 0, b = 1, n = 2}` (Examples 1–5). -/
@[expose] def ex1Text : Array ℕ :=
  #[0, 2, 0, 2, 0, 1, 0, 2, 2, 0, 1, 0, 2, 0, 0, 2, 0]

/-- `P = "banana"` encoded over `{a = 0, b = 1, n = 2}` (Examples 1–5). -/
@[expose] def ex1Pat : Array ℕ :=
  #[1, 0, 2, 0, 2, 0]

/-- Suffix array `SA("ananabannabanaana")` (17 suffixes in strict lexicographic order). -/
@[expose] def ex1SA : List ℕ :=
  [16, 13, 9, 4, 14, 11, 2, 0, 6, 10, 5, 15, 12, 8, 3, 1, 7]

/-- `T = "bababbbababb"` encoded over `{a = 0, b = 1}` (Examples 6–7). -/
@[expose] def ex6Text : Array ℕ :=
  #[1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1]

/-- `P = "ababab"` encoded over `{a = 0, b = 1}` (Examples 6–7). -/
@[expose] def ex6Pat : Array ℕ :=
  #[0, 1, 0, 1, 0, 1]

/-- `ex1SA` is the exact suffix array of `ex1Text` (`"ananabannabanaana"`). -/
theorem ex1SA_isSuffixArray : IsSuffixArray ex1Text.toList ex1SA := by
  have hperm : ex1SA.Perm (List.range ex1Text.toList.length) := by
    have hnd1 : ex1SA.Nodup := by decide
    have hnd2 : (List.range ex1Text.toList.length).Nodup := List.nodup_range
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
    have hlen : ex1Text.toList.length = 17 := rfl
    rw [hlen]
    by_cases hx : x < 17
    · interval_cases x <;> decide
    · simp only [ex1SA, List.mem_cons, List.not_mem_nil, or_false, List.mem_range]
      omega
  have hsorted : ex1SA.Pairwise (fun i j => ex1Text.toList.drop i < ex1Text.toList.drop j) := by
    decide
  exact ⟨hperm, hsorted⟩

/-! ## Worked Examples 1–5 (`T = "ananabannabanaana"`, `P = "banana"`) -/

/-- **Example 1 (`main.tex` L261–272)**: Disjoint SA-interval decomposition of `TREE("banana")`
against `SA("ananabannabanaana")`:
- `"anana"` (`i=1`, length `5`): `[7, 7]`
- `"ana"` (`i=3`, length `3`): `[4, 7]` split to `[4, 6]`
- `"a"` (`i=5`, length `1`): `[0, 8]` split to `[0, 3]` and `[8, 8]`
- `"banana"` (`i=0`, length `6`): absent in `T`
- `"nana"` (`i=2`, length `4`): `[15, 15]`
- `"na"` (`i=4`, length `2`): `[11, 15]` split to `[11, 14]`. -/
theorem example1_treeP_disjoint :
    (∀ r < 17, ¬(ex1Pat.toList <+: ex1Text.toList.drop (ex1SA.getD r 0))) ∧
    (∀ r < 17, ex1Pat.toList.drop 1 <+: ex1Text.toList.drop (ex1SA.getD r 0) ↔
      7 ≤ r ∧ r ≤ 7) ∧
    (∀ r < 17, ex1Pat.toList.drop 3 <+: ex1Text.toList.drop (ex1SA.getD r 0) ↔
      4 ≤ r ∧ r ≤ 7) ∧
    (∀ r < 17, ex1Pat.toList.drop 5 <+: ex1Text.toList.drop (ex1SA.getD r 0) ↔
      0 ≤ r ∧ r ≤ 8) ∧
    (∀ r < 17, ex1Pat.toList.drop 2 <+: ex1Text.toList.drop (ex1SA.getD r 0) ↔
      15 ≤ r ∧ r ≤ 15) ∧
    (∀ r < 17, ex1Pat.toList.drop 4 <+: ex1Text.toList.drop (ex1SA.getD r 0) ↔
      11 ≤ r ∧ r ≤ 15) ∧
    let raw : Array (ℕ × ℕ × ℕ) := #[(0, 8, 1), (4, 7, 3), (7, 7, 5), (11, 15, 2), (15, 15, 4)]
    let split : List (ℕ × ℕ × ℕ) :=
      [(0, 3, 1), (4, 6, 3), (7, 7, 5), (8, 8, 1), (11, 14, 2), (15, 15, 4)]
    DisjointSorted 17 split ∧
    ∀ r < 17, firstCovering split r = lastCovering raw.toList r ∧
      firstCovering (outToIvs (disjointDecompose 17 raw).val) r = firstCovering split r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; interval_cases r <;> decide
  · intro r hr; interval_cases r <;> decide
  · intro r hr; interval_cases r <;> decide
  · intro r hr; interval_cases r <;> decide
  · intro r hr; interval_cases r <;> decide
  · intro r hr; interval_cases r <;> decide
  · refine ⟨by decide, by decide⟩
  · have hlam : LaminarSorted 17
        (#[(0, 8, 1), (4, 7, 3), (7, 7, 5), (11, 15, 2), (15, 15, 4)] : Array _).toList :=
      ⟨by decide, by decide⟩
    have hcov := (disjointDecompose_spec hlam).2.2.2.2
    intro r hr
    rw [hcov r]
    have heq : firstCovering
        [(0, 3, 1), (4, 6, 3), (7, 7, 5), (8, 8, 1), (11, 14, 2), (15, 15, 4)] r =
        lastCovering [(0, 8, 1), (4, 7, 3), (7, 7, 5), (11, 15, 2), (15, 15, 4)] r := by
      interval_cases r <;> decide
    exact ⟨heq, heq.symm⟩

/-- **Example 2 (`main.tex` L292–312)**: Disjoint SA-interval decompositions of `TREE_c("banana")`
for each letter `c ∈ {a = 0, b = 1, n = 2}`:
- `c = a`: `[11, 14]_4`, `[15, 15]_2`
- `c = b`: `[7, 7]_1`
- `c = n`: `[0, 3]_5`, `[4, 7]_3`, `[8, 8]_5`. -/
theorem example2_treeC_disjoint :
    (DisjointSorted 17 [(11, 14, 2), (15, 15, 4)] ∧
      ∀ r < 17, firstCovering [(11, 14, 2), (15, 15, 4)] r =
        firstCovering (outToIvs (disjointDecompose 17 #[(11, 15, 2), (15, 15, 4)]).val) r) ∧
    (DisjointSorted 17 [(7, 7, 5)] ∧
      ∀ r < 17, firstCovering [(7, 7, 5)] r =
        firstCovering (outToIvs (disjointDecompose 17 #[(7, 7, 5)]).val) r) ∧
    (DisjointSorted 17 [(0, 3, 1), (4, 7, 3), (8, 8, 1)] ∧
      ∀ r < 17, firstCovering [(0, 3, 1), (4, 7, 3), (8, 8, 1)] r =
        firstCovering (outToIvs (disjointDecompose 17 #[(0, 8, 1), (4, 7, 3)]).val) r) := by
  have h1 : LaminarSorted 17 (#[(11, 15, 2), (15, 15, 4)] : Array _).toList :=
    ⟨by decide, by decide⟩
  have h2 : LaminarSorted 17 (#[(7, 7, 5)] : Array _).toList := ⟨by decide, by decide⟩
  have h3 : LaminarSorted 17 (#[(0, 8, 1), (4, 7, 3)] : Array _).toList := ⟨by decide, by decide⟩
  refine ⟨⟨⟨by decide, by decide⟩, fun r hr => ?_⟩,
    ⟨⟨by decide, by decide⟩, fun r hr => ?_⟩,
    ⟨⟨by decide, by decide⟩, fun r hr => ?_⟩⟩
  · rw [(disjointDecompose_spec h1).2.2.2.2 r]; interval_cases r <;> decide
  · rw [(disjointDecompose_spec h2).2.2.2.2 r]; interval_cases r <;> decide
  · rw [(disjointDecompose_spec h3).2.2.2.2 r]; interval_cases r <;> decide

/-- **Example 3 (`main.tex` L383–385)**: Deleting `T[13] = 'a'` from `T = "ananabannabanaana"`:
- Lex-rank of `T[14..17) = "ana"` in `SA(T)` is `r = 4` (`ex1SA[4] = 14`), falling in `[4, 6]_3`;
- Longest suffix of `P` starting at `T[14..17)` is `"ana"` (length `3`);
- Longest prefix of `P` ending at `T[0..12]` is `"ban"` (length `3`);
- `P = "banana"` occurs at position `10` (and nowhere else) in `T' = "ananabannabanana"`. -/
theorem example3_deletion :
    ex1SA.getD 4 0 = 14 ∧
    longestSuffixStartingAt ex1Pat.toList (ex1Text.toList.drop 14) = 3 ∧
    longestPrefixEndingAt ex1Pat.toList (ex1Text.toList.take 13) = 3 ∧
    occList ex1Pat.toList ((EditOp.delete 13 13).apply ex1Text.toList) = [10] := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  refine occList_eq_of_check (by decide) (fun x hx => ?_) (by decide)
  change x < 17 at hx
  interval_cases x <;> decide

/-- **Example 4 (`main.tex` L402–406)**: Single-letter insertions into `T = "ananabannabanaana"`:
1. Inserting `c = 'a'` (`0`) after `p = 7`: lex-rank of `T[8..17)` is `13` (`ex1SA[13] = 8`),
   longest prefix ending at `T[0..7]` is `"ban"` (length `3`), longest suffix starting at
   `'a' :: T[8..17)` is `"ana"` (length `3`), and `P` occurs uniquely at position `5`.
2. Inserting `c = 'b'` (`1`) at `p = -1`: lex-rank of `T[0..17)` is `7` (`ex1SA[7] = 0`),
   longest suffix starting at `'b' :: T[0..17)` is `"banana"` (length `6`), and `P` occurs
   uniquely at position `0`. -/
theorem example4_insertion :
    ex1SA.getD 13 0 = 8 ∧
    longestPrefixEndingAt ex1Pat.toList (ex1Text.toList.take 8) = 3 ∧
    longestSuffixStartingAt ex1Pat.toList (0 :: ex1Text.toList.drop 8) = 3 ∧
    occList ex1Pat.toList ((EditOp.insert 7 [0]).apply ex1Text.toList) = [5] ∧
    ex1SA.getD 7 0 = 0 ∧
    longestSuffixStartingAt ex1Pat.toList (1 :: ex1Text.toList.drop 0) = 6 ∧
    occList ex1Pat.toList ((EditOp.insert (-1) [1]).apply ex1Text.toList) = [0] := by
  refine ⟨rfl, by decide, by decide, ?_, rfl, by decide, ?_⟩
  · refine occList_eq_of_check (by decide) (fun x hx => ?_) (by decide)
    change x < 19 at hx
    interval_cases x <;> decide
  · refine occList_eq_of_check (by decide) (fun x hx => ?_) (by decide)
    change x < 19 at hx
    interval_cases x <;> decide

/-- **Example 5 (`main.tex` L424–426)**: Inserting substring `S = "na"` (`[2, 0]`) after `p = 11`:
- Lex-rank of `T[12..17) = "naana"` is `12` (`ex1SA[12] = 12`), falling in `[11, 14]_4`;
- Longest prefix of `P` ending at `T[0..11]` is `"ba"` (length `2`);
- Longest suffix of `P` starting at `"na" ++ T[12..17)` is `"nana"` (length `4`);
- `P = "banana"` occurs uniquely at position `10` in `T'`. -/
theorem example5_substring_insertion :
    ex1SA.getD 12 0 = 12 ∧
    longestPrefixEndingAt ex1Pat.toList (ex1Text.toList.take 12) = 2 ∧
    longestSuffixStartingAt ex1Pat.toList ([2, 0] ++ ex1Text.toList.drop 12) = 4 ∧
    occList ex1Pat.toList ((EditOp.insert 11 [2, 0]).apply ex1Text.toList) = [10] := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  refine occList_eq_of_check (by decide) (fun x hx => ?_) (by decide)
  change x < 20 at hx
  interval_cases x <;> decide

/-! ## Worked Examples 6–7 (`T = "bababbbababb"`, `P = "ababab"`) -/

/-- **Example 6 (`main.tex` L467–472)**: Deleting `T[5..6] = "bb"` from `T = "bababbbababb"`
for `P = "ababab"`:
- Longest prefix of `P` ending at `T[0..4]` is `"abab"` (length `4`);
- Longest suffix of `P` starting at `T[7..12)` is `"abab"` (length `4`);
- `queryPrefixSuffix` on `(4, 4)` returns `[0, 2]` (shifted by `5 - 4 = 1` to `[1, 3]`);
- `P` occurs at positions `1` and `3` (both Type 5) in `T' = "bababababb"`. -/
theorem example6_block_deletion :
    longestPrefixEndingAt ex6Pat.toList (ex6Text.toList.take 5) = 4 ∧
    longestSuffixStartingAt ex6Pat.toList (ex6Text.toList.drop 7) = 4 ∧
    occList ex6Pat.toList ((EditOp.delete 5 6).apply ex6Text.toList) = [1, 3] ∧
    classifyOcc 5 0 6 1 = .type5 ∧
    classifyOcc 5 0 6 3 = .type5 ∧
    (queryPrefixSuffix (buildPrefixSuffix ex6Pat.toList).val 4 4).val.toList = [0, 2] := by
  refine ⟨by decide, by decide, ?_, rfl, rfl, ?_⟩
  · refine occList_eq_of_check (by decide) (fun x hx => ?_) (by decide)
    change x < 11 at hx
    interval_cases x <;> decide
  · have hrep := ((the_PSQ ex6Pat.toList).2.2 4 4 (by decide) (by decide)).2.2
    have hstep := ((the_PSQ ex6Pat.toList).2.2 4 4 (by decide) (by decide)).2.1
    refine list_eq_of_pairwise_lt_iff (ArithProg.pairwise_lt_toList hstep) (by decide) fun x => ?_
    rw [hrep.2, isOccurrence_iff_extract]
    by_cases hx : x < 9
    · interval_cases x <;> decide
    · constructor
      · intro ho; simp [ex6Pat] at ho; omega
      · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega

/-- **Example 7 (`main.tex` L518–523)**: Inserting `c = 'a'` (`0`) after `T[4] = 'b'` in
`T = "bababbbababb"` for `P = "ababab"`:
- Longest suffix of `P` starting at `T[5..12)` is `"b"` (length `1`, SMA state `1`);
- Following transition `'a'` (`0`) in `SMA(P^R)` moves state `1 ↦ 2` (matching `"ab"`);
- Longest suffix of `P` starting at `'a' :: T[5..12)` is `"ab"` (length `2`);
- Longest prefix of `P` ending at `T[0..4]` is `"abab"` (length `4`);
- `P` occurs uniquely at position `1` (Type 5) in `T' = "babababbababb"`. -/
theorem example7_sma_insertion :
    longestSuffixStartingAt ex6Pat.toList (ex6Text.toList.drop 5) = 1 ∧
    smaStep ex6Pat.toList.reverse 1 0 = 2 ∧
    longestSuffixStartingAt ex6Pat.toList (0 :: ex6Text.toList.drop 5) = 2 ∧
    longestPrefixEndingAt ex6Pat.toList (ex6Text.toList.take 5) = 4 ∧
    occList ex6Pat.toList ((EditOp.insert 4 [0]).apply ex6Text.toList) = [1] ∧
    classifyOcc 5 1 6 1 = .type5 := by
  refine ⟨by decide, ?_, by decide, by decide, ?_, rfl⟩
  · rw [smaStep_eq_nextMove_length]
    rw [Cslib.Algorithms.Lean.AhoCorasick.nextMove_eq_longestNodeSuffix]
    have h : Cslib.Algorithms.Lean.AhoCorasick.longestNodeSuffix [ex6Pat.toList.reverse]
        (ex6Pat.toList.reverse.take 1 ++ [0]) = [1, 0] :=
      (Cslib.Algorithms.Lean.AhoCorasick.eq_longestNodeSuffix
        (P := [ex6Pat.toList.reverse]) (w := ex6Pat.toList.reverse.take 1 ++ [0])
        (v := [1, 0]) (by decide)
        (Or.inr ⟨ex6Pat.toList.reverse, List.mem_singleton_self _, by decide⟩)
        (fun u hu _ => by simpa [ex6Pat] using hu.length_le)).symm
    rw [h]; rfl
  · refine occList_eq_of_check (by decide) (fun x hx => ?_) (by decide)
    change x < 14 at hx
    interval_cases x <;> decide

/-! ## Intended-Domain Joint Non-Vacuity Witnesses for All Headline Theorems -/

private theorem ex1Text_lt_3 : ∀ i (hi : i < ex1Text.size), ex1Text[i]'hi < 3 := by
  intro i hi; change i < 17 at hi; interval_cases i <;> simp [ex1Text]

private theorem ex1Pat_lt_3 : ∀ i (hi : i < ex1Pat.size), ex1Pat[i]'hi < 3 := by
  intro i hi; change i < 6 at hi; interval_cases i <;> simp [ex1Pat]

private theorem ex6Text_lt_2 : ∀ i (hi : i < ex6Text.size), ex6Text[i]'hi < 2 := by
  intro i hi; change i < 12 at hi; interval_cases i <;> simp [ex6Text]

private theorem ex6Pat_lt_2 : ∀ i (hi : i < ex6Pat.size), ex6Pat[i]'hi < 2 := by
  intro i hi; change i < 6 at hi; interval_cases i <;> simp [ex6Pat]

/-- Joint non-vacuity witness for **Theorem 1 (`the_dynamic`)**: instantiates `the_dynamic` on
`T = "ananabannabanaana"` (`n = 17`, `σ = 3 ≤ 17^1`, `c = 1`, `fuel = 4`), verifies a valid
`O(n)`-space initial state and online `O(m)`-space pattern index for `P = "banana"`, `ε = 2`,
and witnesses `Bound` on `textIndexingImpl` plus concrete reporting after Example 5's insertion. -/
theorem nonvacuity_the_dynamic :
    ∃ init : TextIndexingState ex1Text.toList.length 3,
      (textIndexingImpl ex1Text 3).rep ⟨none, none⟩ init ∧
      init.textIdx.wordSpace ≤ 187 * ex1Text.size + 416 ∧
      (∃ ti : TextIndex 3, ti.Valid ex1Text ∧
        ∃ pi : PatternIndex ex1Text.size 3, pi.Valid ex1Text ti ex1Pat 2 ∧
          ReportsOccurrences ex1Pat.toList ((EditOp.insert 11 [2, 0]).apply ex1Text.toList)
            (reportTextIndex ti pi (some (.insert 11 [2, 0]))).val) ∧
      Bound (textIndexingImpl ex1Text 3) id (textIndexingQueryCharge ex1Text.toList) := by
  have h := the_dynamic ex1Text 3 1 4 ex1Text_lt_3 (by decide)
  obtain ⟨_, honline, ⟨init, hrep, hws⟩, hbound⟩ := h
  obtain ⟨ti, hti⟩ := exists_valid_textIndex ex1Text 3 1 ex1Text_lt_3 (by decide)
  obtain ⟨_, ⟨pi, hpi⟩⟩ := honline ti hti ex1Pat 2 ex1Pat_lt_3
  have hev : (EditOp.insert 11 [2, 0]).Valid ex1Text.size 2 := by
    rw [EditOp.valid_insert_iff]; simp [ex1Text]
  have hq := (reportTextIndex_spec hpi (some (.insert 11 [2, 0]))
    (fun _ h => Option.some.inj h ▸ hev)).1
  exact ⟨init, hrep, hws, ⟨ti, hti, pi, hpi, hq⟩, hbound⟩

/-- Joint non-vacuity witness for **Theorem 2 (`the_pm_del`)**: instantiates `the_pm_del` on
`T = "bababbbababb"`, `P = "ababab"` (`c = 1`) and verifies that `reportAfterDeletion` on
`T[5..6]` satisfies `ReportsOccurrences`. -/
theorem nonvacuity_the_pm_del :
    let prep := buildBlockDeletionIndex ex6Text ex6Pat 1
    let init : BlockDelState := ⟨prep.val, none⟩
    (blockDelImpl ex6Text ex6Pat).rep none init ∧
    Bound (blockDelImpl ex6Text ex6Pat) id (blockDelCharge ex6Text.toList ex6Pat.toList) ∧
    ReportsOccurrences ex6Pat.toList ((EditOp.delete 5 6).apply ex6Text.toList)
      (reportAfterDeletion prep.val 5 6).val := by
  have hT : ∀ i (hi : i < ex6Text.size),
      ex6Text[i]'hi + 2 < (max (ex6Text.size + ex6Pat.size + 2) 2) ^ (1 + 1) := by
    intro i hi; have := ex6Text_lt_2 i hi; change ex6Text[i]'hi + 2 < 400; omega
  have hP : ∀ i (hi : i < ex6Pat.size),
      ex6Pat[i]'hi + 2 < (max (ex6Text.size + ex6Pat.size + 2) 2) ^ (1 + 1) := by
    intro i hi; have := ex6Pat_lt_2 i hi; change ex6Pat[i]'hi + 2 < 400; omega
  have hT0 : ∀ i (hi : i < ex6Text.size), ex6Text[i]'hi < (max ex6Text.size 2) ^ 1 := by
    intro i hi; have := ex6Text_lt_2 i hi; change ex6Text[i]'hi < 12; omega
  obtain ⟨_, _, hrep, hbound⟩ := the_pm_del ex6Text ex6Pat 1 hT hP hT0
  have hval := (buildBlockDeletionIndex_spec ex6Text ex6Pat 1 hT hP hT0).1
  have hrep56 := (reportAfterDeletion_spec hval (by decide : 5 ≤ 6)
    (by decide : 6 < ex6Text.size)).1
  exact ⟨hrep, hbound, hrep56⟩

/-- Joint non-vacuity witness for **Theorem 3 (`the_pm_edit`)**: instantiates `the_pm_edit` on
`T = "bababbbababb"`, `P = "ababab"` (`σ = 2`, `c = 1`, `ε = 2`, `fuel = 4`) and verifies that
`reportSubstringEdit` on `EditOp.insert 4 [0]` satisfies `ReportsOccurrences`. -/
theorem nonvacuity_the_pm_edit :
    ∃ init : SubstringEditState 2,
      (substringEditImpl ex6Text ex6Pat 2 2).rep none init ∧
      init.index.wordSpace ≤ 57 * ex6Text.size + 29 * ex6Pat.size + 175 ∧
      Bound (substringEditImpl ex6Text ex6Pat 2 2) id
        (substringEditCharge ex6Text.toList ex6Pat.toList 2) ∧
      ∃ idx : SubstringEditIndex 2, idx.Valid ex6Text ex6Pat ∧
        ReportsOccurrences ex6Pat.toList ((EditOp.insert 4 [0]).apply ex6Text.toList)
          (reportSubstringEdit idx (some (.insert 4 [0]))).val := by
  obtain ⟨_, _, _, _, _, ⟨init, hrep, hws⟩, hbound⟩ :=
    the_pm_edit ex6Text ex6Pat 2 1 2 4 ex6Text_lt_2 ex6Pat_lt_2 (by decide)
  obtain ⟨idx, hval, _⟩ := exists_valid_substringEditIndex ex6Text ex6Pat 2 1
    ex6Text_lt_2 ex6Pat_lt_2 (by decide)
  have hev : (EditOp.insert 4 [0]).Valid ex6Text.size 2 := by
    rw [EditOp.valid_insert_iff]; simp [ex6Text]
  have hq := (reportSubstringEdit_spec hval (some (.insert 4 [0]))
    (fun _ h => Option.some.inj h ▸ hev)).1
  exact ⟨init, hrep, hws, hbound, idx, hval, hq⟩

/-- Joint non-vacuity witness for **Theorem 4 (`the_PSQ`)**: instantiates `the_PSQ` and
`prefSufQuery_spec` on `P = "ababab"` with `i = 3, j = 2` (`"abab" ++ "abab"`). -/
theorem nonvacuity_the_PSQ :
    let prep := buildPrefixSuffix ex6Pat.toList
    let q := prefSufQuery prep.val 3 2
    prep.cost ≤ 30 * ex6Pat.toList.length + 20 ∧
    q.cost ≤ 40 ∧
    ReportsOccurrences ex6Pat.toList (ex6Pat.toList.take 4 ++ ex6Pat.toList.drop 2)
      q.val.toList := by
  have h1 := (the_PSQ ex6Pat.toList).1
  obtain ⟨hc, _, hr⟩ := prefSufQuery_spec ex6Pat.toList 3 2 (by decide) (by decide)
  exact ⟨h1, hc, hr⟩

/-- Joint non-vacuity witness for **Observations 1 & 2** (`obs_del`, `obs_ins_repaired`, and
`obs_ins_literal_counterexample`) on concrete non-degenerate strings. -/
theorem nonvacuity_obs_del_and_ins :
    IsDeepestMarkedAncestor ex1Text.toList ex1Pat.toList 14 3 ∧
    (IsCompatMarkedAncestor ex1Text.toList ex1Pat.toList 0 8 2 ∧
      ∀ k, IsCompatMarkedAncestor ex1Text.toList ex1Pat.toList 0 8 k → k ≤ 2) ∧
    longestSuffixStartingAt ex1Pat.toList (0 :: ex1Text.toList.drop 8) = 3 ∧
    (let T : List ℕ := [0, 1, 0, 1, 0]
     let P : List ℕ := [2, 0, 1, 0, 1, 0]
     let c : ℕ := 1
     let dMax := longestSuffixStartingAt P (T.drop 0)
     IsDeepestMarkedAncestor T P 0 dMax ∧ dMax = 5 ∧ P.getD (P.length - 1 - dMax) 99 ≠ c ∧
       longestSuffixStartingAt P (c :: T) = 4 ∧ IsMarkedAncestor T P 0 3 ∧
       P.getD (P.length - 1 - 3) 99 = c) := by
  have hdel := (obs_del ex1Text.toList ex1Pat.toList 13).1
  have h3 : longestSuffixStartingAt ex1Pat.toList (ex1Text.toList.drop (13 + 1)) = 3 := by decide
  rw [h3] at hdel
  have hins := (obs_ins_repaired ex1Text.toList ex1Pat.toList 0 8).1
  have hcompat : IsCompatMarkedAncestor ex1Text.toList ex1Pat.toList 0 8 2 := by
    rw [hins 2]; decide
  have hmax : ∀ k, IsCompatMarkedAncestor ex1Text.toList ex1Pat.toList 0 8 k → k ≤ 2 := by
    intro k hk
    have h1 := (hins k).mp hk
    have hle := le_longestSuffixStartingAt h1.1 h1.2
    have hval : longestSuffixStartingAt ex1Pat.toList (0 :: ex1Text.toList.drop 8) = 3 := by decide
    omega
  exact ⟨hdel, ⟨hcompat, hmax⟩, by decide, obs_ins_literal_counterexample⟩

end Papers.arxiv_2508_05124
