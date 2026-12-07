module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Simplified Tight Bounds
   for Monotone Minimal Perfect Hashing", arXiv:2403.07760, https://arxiv.org/abs/2403.07760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07760.UpperBounds

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 2a): Binary Prefixes, Compacted Blind Trie, and Interval Binary Search

This module formalizes the compacted binary (Patricia) blind trie and interval-partition binary
search infrastructure used in `Papers.arxiv_2403_07760.BBPV` to prove the
Belazzougui–Boldi–Pagh–Vigna (BBPV) $O(n \log\log\log u + \log\log u)$ MMPHF upper bound cited in
Section 2 (`\label{sec:prelim}`, line 106) of Dmitry Kosolobov's *Simplified Tight Bounds for
Monotone Minimal Perfect Hashing* (`arXiv:2403.07760`):

* `bitAt`, `prefixOf`, `lcp`: MSB-first binary prefixes and longest common prefix length on
  `w`-bit integers, with order characterization and betweenness invariants.
* `BlindTrie`, `buildTrie`, `canonicalTrieEncode`: compacted binary trie on `k` strictly
  increasing keys with injective encoding into `(Fin (2 * k) → Bool) × (Fin k → Fin (w + 1))`.
* `triePrefixes`, `blindPath`, `blindLeaf`, `findPathNode`, `findPathNodeByEnd`,
  `intervalBinSearchAux`, `idealBinSearchNegQueries`, and `blindPath_buildTrie_spec`.
-/

public section

namespace Papers.arxiv_2403_07760

/-! ### Binary Prefixes and Longest Common Prefix Length -/

/-- The `d`-th most significant bit (`0 ≤ d < w`) of a `w`-bit natural number `a`. -/
def bitAt (w a d : ℕ) : Bool :=
  decide ((a / 2 ^ (w - 1 - d)) % 2 = 1)

/-- The top `d`-bit prefix (`0 ≤ d ≤ w`) of a `w`-bit natural number `a`. -/
def prefixOf (w a d : ℕ) : ℕ :=
  a / 2 ^ (w - d)

private lemma prefixOf_zero (w a : ℕ) (ha : a < 2 ^ w) : prefixOf w a 0 = 0 := by
  unfold prefixOf
  simpa using Nat.div_eq_of_lt ha

private lemma prefixOf_self (w a : ℕ) : prefixOf w a w = a := by
  simp [prefixOf]

/-- The `d`-bit prefix of a `w`-bit integer is strictly less than `2 ^ d`. -/
theorem prefixOf_lt {w a d : ℕ} (hd : d ≤ w) (ha : a < 2 ^ w) :
    prefixOf w a d < 2 ^ d := by
  unfold prefixOf
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num : 0 < 2)), ← pow_add,
    Nat.add_sub_of_le hd]
  exact ha

private lemma prefixOf_succ {w a d : ℕ} (hd : d < w) :
    prefixOf w a (d + 1) = 2 * prefixOf w a d + if bitAt w a d then 1 else 0 := by
  unfold prefixOf bitAt
  have hpow : 2 ^ (w - d) = 2 ^ (w - 1 - d) * 2 := by
    rw [← pow_succ]
    congr 1; omega
  have hdiv : (a / 2 ^ (w - 1 - d)) / 2 = a / 2 ^ (w - d) := by
    rw [Nat.div_div_eq_div_mul, hpow]
  have hsub : w - (d + 1) = w - 1 - d := by omega
  rw [hsub]
  have hdm := Nat.div_add_mod (a / 2 ^ (w - 1 - d)) 2
  rw [hdiv] at hdm
  have hmod_lt := Nat.mod_lt (a / 2 ^ (w - 1 - d)) (by norm_num : 0 < 2)
  cases h : (a / 2 ^ (w - 1 - d)) % 2 with
  | zero => simp at hdm ⊢; omega
  | succ r =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hdm ⊢
    omega

/-- Two `w`-bit integers share the same `d`-bit prefix iff they agree on all bit positions `< d`. -/
theorem prefixOf_eq_iff {w a b d : ℕ} (hd : d ≤ w) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    prefixOf w a d = prefixOf w b d ↔ ∀ j < d, bitAt w a j = bitAt w b j := by
  induction d with
  | zero => simp [prefixOf_zero w a ha, prefixOf_zero w b hb]
  | succ m ih =>
    have hm : m < w := by omega
    rw [prefixOf_succ hm, prefixOf_succ hm]
    constructor
    · intro heq j hj
      have hba : bitAt w a m = bitAt w b m ∧ prefixOf w a m = prefixOf w b m := by
        cases h1 : bitAt w a m <;> cases h2 : bitAt w b m <;> simp only [h1, h2] at heq <;>
          simp_all <;> omega
      by_cases hjm : j < m
      · exact (ih (by omega)).mp hba.2 j hjm
      · have hjeq : j = m := by omega
        subst hjeq
        exact hba.1
    · intro hall
      have hpre := (ih (by omega)).mpr fun j hj => hall j (by omega)
      rw [hpre, hall m (Nat.lt_succ_self m)]

/-- Longest common prefix length `lcp w a b ∈ [0 .. w]` of two `w`-bit integers. -/
def lcp (w a b : ℕ) : ℕ :=
  if h : ∃ d < w, bitAt w a d ≠ bitAt w b d then Nat.find h else w

/-- `lcp w a b` never exceeds `w`. -/
theorem lcp_le (w a b : ℕ) : lcp w a b ≤ w := by
  unfold lcp
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

/-- Bits strictly before `lcp w a b` coincide. -/
theorem bitAt_eq_of_lt_lcp {w a b j : ℕ} (hj : j < lcp w a b) :
    bitAt w a j = bitAt w b j := by
  unfold lcp at hj
  split_ifs at hj with h
  · by_contra hne
    exact Nat.find_min h hj ⟨lt_trans hj (Nat.find_spec h).1, hne⟩
  · push Not at h
    exact h j hj

private lemma lcp_lt_of_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hne : a ≠ b) :
    lcp w a b < w := by
  unfold lcp
  have hex : ∃ d < w, bitAt w a d ≠ bitAt w b d := by
    by_contra hall
    push Not at hall
    have hpre := (prefixOf_eq_iff le_rfl ha hb).mpr hall
    rw [prefixOf_self, prefixOf_self] at hpre
    exact hne hpre
  rw [dite_eq_left hex]
  exact (Nat.find_spec hex).1

private lemma bitAt_lcp_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hne : a ≠ b) :
    bitAt w a (lcp w a b) ≠ bitAt w b (lcp w a b) := by
  unfold lcp
  have hex : ∃ d < w, bitAt w a d ≠ bitAt w b d := by
    by_contra hall
    push Not at hall
    have hpre := (prefixOf_eq_iff le_rfl ha hb).mpr hall
    rw [prefixOf_self, prefixOf_self] at hpre
    exact hne hpre
  rw [dite_eq_left hex]
  exact (Nat.find_spec hex).2

private lemma lt_of_bitAt_first_diff {w a b d : ℕ} (hd : d < w) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (heq : ∀ j < d, bitAt w a j = bitAt w b j)
    (hfa : bitAt w a d = false) (htb : bitAt w b d = true) :
    a < b := by
  have hpre_eq : prefixOf w a d = prefixOf w b d :=
    (prefixOf_eq_iff (le_of_lt hd) ha hb).mpr heq
  have hpre_lt : prefixOf w a (d + 1) < prefixOf w b (d + 1) := by
    rw [prefixOf_succ hd, prefixOf_succ hd, hpre_eq, hfa, htb]
    simp
  unfold prefixOf at hpre_lt
  have hpow : 0 < 2 ^ (w - (d + 1)) := Nat.pow_pos (by norm_num)
  have hdm_a := Nat.div_add_mod a (2 ^ (w - (d + 1)))
  have hdm_b := Nat.div_add_mod b (2 ^ (w - (d + 1)))
  rw [mul_comm] at hdm_a hdm_b
  have hmod_a := Nat.mod_lt a hpow
  have h1 : (a / 2 ^ (w - (d + 1)) + 1) * 2 ^ (w - (d + 1)) ≤
      (b / 2 ^ (w - (d + 1))) * 2 ^ (w - (d + 1)) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpre_lt)
  have h2 : (a / 2 ^ (w - (d + 1))) * 2 ^ (w - (d + 1)) + 2 ^ (w - (d + 1)) =
      (a / 2 ^ (w - (d + 1)) + 1) * 2 ^ (w - (d + 1)) := by ring
  omega

private lemma bitAt_lcp_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hab : a < b) :
    bitAt w a (lcp w a b) = false ∧ bitAt w b (lcp w a b) = true := by
  have hlt := lcp_lt_of_ne ha hb (ne_of_lt hab)
  have hne := bitAt_lcp_ne ha hb (ne_of_lt hab)
  cases h1 : bitAt w a (lcp w a b) <;> cases h2 : bitAt w b (lcp w a b)
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨rfl, rfl⟩
  · exfalso
    have hba := lt_of_bitAt_first_diff hlt hb ha
      (fun j hj => (bitAt_eq_of_lt_lcp hj).symm) h2 h1
    omega
  · exact absurd (h1.trans h2.symm) hne

/-- If `a` and `b` agree on all bits `< d` (`d ≤ w`), then `d ≤ lcp w a b`. -/
theorem le_lcp_of_forall {w a b d : ℕ} (hd : d ≤ w)
    (h : ∀ j < d, bitAt w a j = bitAt w b j) :
    d ≤ lcp w a b := by
  unfold lcp
  split_ifs with hex
  · by_contra hlt
    push Not at hlt
    exact (Nat.find_spec hex).2 (h _ hlt)
  · exact hd

private lemma lcp_le_of_ne {w a b d : ℕ} (hd : d < w) (hne : bitAt w a d ≠ bitAt w b d) :
    lcp w a b ≤ d := by
  unfold lcp
  have hex : ∃ j < w, bitAt w a j ≠ bitAt w b j := ⟨d, hd, hne⟩
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨hd, hne⟩

private lemma bitAt_eq_of_between {w a b c j : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (hc : c < 2 ^ w) (hab : a ≤ b) (hbc : b ≤ c) (hj : j < lcp w a c) :
    bitAt w b j = bitAt w a j := by
  by_contra hne
  have hex : ∃ d < lcp w a c, bitAt w b d ≠ bitAt w a d := ⟨j, hj, hne⟩
  let d := Nat.find hex
  have hd_lt : d < lcp w a c := (Nat.find_spec hex).1
  have hd_ne : bitAt w b d ≠ bitAt w a d := (Nat.find_spec hex).2
  have hd_w : d < w := lt_of_lt_of_le hd_lt (lcp_le w a c)
  have hprev : ∀ t < d, bitAt w b t = bitAt w a t := fun t ht => by
    by_contra hneq; exact Nat.find_min hex ht ⟨lt_trans ht hd_lt, hneq⟩
  have hprev_c : ∀ t < d, bitAt w b t = bitAt w c t := fun t ht =>
    (hprev t ht).trans (bitAt_eq_of_lt_lcp (lt_trans ht hd_lt))
  have hac_d : bitAt w a d = bitAt w c d := bitAt_eq_of_lt_lcp hd_lt
  cases hba : bitAt w b d <;> cases haa : bitAt w a d
  · exact hd_ne (hba.trans haa.symm)
  · have hlt := lt_of_bitAt_first_diff hd_w hb ha hprev hba haa
    omega
  · have hlt := lt_of_bitAt_first_diff hd_w hc hb (fun t ht => (hprev_c t ht).symm)
      (hac_d ▸ haa) hba
    omega
  · exact hd_ne (hba.trans haa.symm)

/-! ### Compacted Blind Trie Construction, Counting, and Blind Search -/

/-- A compacted binary (Patricia) trie whose leaves carry bucket indices `idx : ℕ` and whose
internal nodes carry branching bit-depths `depth : ℕ`. -/
inductive BlindTrie where
  /-- Leaf storing bucket index `idx`. -/
  | leaf (idx : ℕ) : BlindTrie
  /-- Internal node branching at bit-depth `depth` with left (`0`) and right (`1`) subtrees. -/
  | node (depth : ℕ) (left right : BlindTrie) : BlindTrie
deriving DecidableEq

/-- Number of leaves in a `BlindTrie`. -/
def BlindTrie.numLeaves : BlindTrie → ℕ
  | .leaf _ => 1
  | .node _ l r => l.numLeaves + r.numLeaves

/-- Leftmost leaf index in a `BlindTrie`. -/
def BlindTrie.leftmost : BlindTrie → ℕ
  | .leaf idx => idx
  | .node _ l _ => l.leftmost

/-- Rightmost leaf index in a `BlindTrie`. -/
def BlindTrie.rightmost : BlindTrie → ℕ
  | .leaf idx => idx
  | .node _ _ r => r.rightmost

/-- Preorder shape bitstring of a `BlindTrie` (`false` = leaf, `true` = internal node). -/
def BlindTrie.encodeShape : BlindTrie → List Bool
  | .leaf _ => [false]
  | .node _ l r => true :: (l.encodeShape ++ r.encodeShape)

/-- Preorder list of internal-node depths of a `BlindTrie`. -/
def BlindTrie.encodeDepths : BlindTrie → List ℕ
  | .leaf _ => []
  | .node d l r => d :: (l.encodeDepths ++ r.encodeDepths)

/-- Leaves read left-to-right. -/
def BlindTrie.leavesList : BlindTrie → List ℕ
  | .leaf idx => [idx]
  | .node _ l r => l.leavesList ++ r.leavesList

private lemma BlindTrie.numLeaves_pos (t : BlindTrie) : 0 < t.numLeaves := by
  induction t with
  | leaf _ => simp [numLeaves]
  | node _ _ _ ihl ihr => simp only [numLeaves]; omega

private lemma BlindTrie.encodeShape_length (t : BlindTrie) :
    t.encodeShape.length = 2 * t.numLeaves - 1 := by
  induction t with
  | leaf _ => simp [encodeShape, numLeaves]
  | node _ l r ihl ihr =>
    have hl := l.numLeaves_pos
    have hr := r.numLeaves_pos
    simp only [encodeShape, numLeaves, List.length_cons, List.length_append, ihl, ihr]
    omega

private lemma BlindTrie.encodeDepths_length (t : BlindTrie) :
    t.encodeDepths.length = t.numLeaves - 1 := by
  induction t with
  | leaf _ => simp [encodeDepths, numLeaves]
  | node _ l r ihl ihr =>
    have hl := l.numLeaves_pos
    have hr := r.numLeaves_pos
    simp only [encodeDepths, numLeaves, List.length_cons, List.length_append, ihl, ihr]
    omega

private lemma BlindTrie.encode_append_inj :
    ∀ (t₁ t₂ : BlindTrie) (s₁ s₂ : List Bool) (d₁ d₂ : List ℕ) (v₁ v₂ : List ℕ),
      t₁.encodeShape ++ s₁ = t₂.encodeShape ++ s₂ →
      t₁.encodeDepths ++ d₁ = t₂.encodeDepths ++ d₂ →
      t₁.leavesList ++ v₁ = t₂.leavesList ++ v₂ →
      t₁ = t₂ ∧ s₁ = s₂ ∧ d₁ = d₂ ∧ v₁ = v₂ := by
  intro t₁
  induction t₁ with
  | leaf idx₁ =>
    intro t₂ s₁ s₂ d₁ d₂ v₁ v₂ hs hd hv
    cases t₂ with
    | leaf idx₂ =>
      simp only [encodeShape, encodeDepths, leavesList, List.cons_append, List.nil_append,
        List.cons.injEq] at hs hd hv
      exact ⟨congrArg BlindTrie.leaf hv.1, hs.2, hd, hv.2⟩
    | node _ _ _ => simp [encodeShape] at hs
  | node dep₁ l₁ r₁ ihl ihr =>
    intro t₂ s₁ s₂ d₁ d₂ v₁ v₂ hs hd hv
    cases t₂ with
    | leaf _ => simp [encodeShape] at hs
    | node dep₂ l₂ r₂ =>
      simp only [encodeShape, encodeDepths, leavesList, List.cons_append, List.append_assoc,
        List.cons.injEq] at hs hd hv
      obtain ⟨rfl, hsL, hdL, hvL⟩ := ihl l₂ (r₁.encodeShape ++ s₁) (r₂.encodeShape ++ s₂)
        (r₁.encodeDepths ++ d₁) (r₂.encodeDepths ++ d₂)
        (r₁.leavesList ++ v₁) (r₂.leavesList ++ v₂) hs.2 hd.2 hv
      obtain ⟨rfl, hsR, hdR, hvR⟩ := ihr r₂ s₁ s₂ d₁ d₂ v₁ v₂ hsL hdL hvL
      exact ⟨by rw [hd.1], hsR, hdR, hvR⟩

/-- Canonical predicate for a `BlindTrie` with `k` leaves labeled `0, 1, ..., k - 1` left-to-right
and all internal depths `< w`. -/
def BlindTrie.IsCanonical (w k : ℕ) (t : BlindTrie) : Prop :=
  t.numLeaves = k ∧ t.leavesList = List.range k ∧ ∀ d ∈ t.encodeDepths, d < w

/-- A canonical `BlindTrie` with parameter `k` has exactly `k` leaves. -/
theorem BlindTrie.IsCanonical.numLeaves_eq {w k : ℕ} {t : BlindTrie} (h : t.IsCanonical w k) :
    t.numLeaves = k :=
  h.1

/-- Injective encoding of canonical `BlindTrie`s into
`(Fin (2 * k) → Bool) × (Fin k → Fin (w + 1))`. -/
def canonicalTrieEncode {w k : ℕ} (t : {t : BlindTrie // t.IsCanonical w k}) :
    (Fin (2 * k) → Bool) × (Fin k → Fin (w + 1)) :=
  (fun j => t.1.encodeShape.getD j.val false,
   fun j => ⟨t.1.encodeDepths.getD j.val 0, by
     by_cases hj : j.val < t.1.encodeDepths.length
     · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
       have hmem : t.1.encodeDepths[j.val] ∈ t.1.encodeDepths := List.getElem_mem hj
       have hlt := t.2.2.2 _ hmem
       omega
     · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hj), Option.getD_none]
       omega⟩)

/-- `canonicalTrieEncode` is injective on canonical blind tries. -/
theorem canonicalTrieEncode_injective (w k : ℕ) :
    Function.Injective (canonicalTrieEncode (w := w) (k := k)) := by
  intro t₁ t₂ heq
  have h1 : ∀ j : Fin (2 * k), t₁.1.encodeShape.getD j.val false =
      t₂.1.encodeShape.getD j.val false := fun j => congrFun (congrArg Prod.fst heq) j
  have h2 : ∀ j : Fin k, t₁.1.encodeDepths.getD j.val 0 =
      t₂.1.encodeDepths.getD j.val 0 := fun j =>
    congrArg Fin.val (congrFun (congrArg Prod.snd heq) j)
  have hlenS : t₁.1.encodeShape.length = t₂.1.encodeShape.length := by
    rw [t₁.1.encodeShape_length, t₂.1.encodeShape_length, t₁.2.1, t₂.2.1]
  have hlenD : t₁.1.encodeDepths.length = t₂.1.encodeDepths.length := by
    rw [t₁.1.encodeDepths_length, t₂.1.encodeDepths_length, t₁.2.1, t₂.2.1]
  have hS : t₁.1.encodeShape = t₂.1.encodeShape := by
    refine List.ext_getElem hlenS fun j hj1 hj2 => ?_
    have hj_lt : j < 2 * k := by
      have := t₁.1.encodeShape_length; have := t₁.2.1; omega
    have hg := h1 ⟨j, hj_lt⟩
    dsimp only at hg
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at hg
    exact hg
  have hD : t₁.1.encodeDepths = t₂.1.encodeDepths := by
    refine List.ext_getElem hlenD fun j hj1 hj2 => ?_
    have hj_lt : j < k := by
      have := t₁.1.encodeDepths_length; have := t₁.2.1; omega
    have hg := h2 ⟨j, hj_lt⟩
    dsimp only at hg
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at hg
    exact hg
  have hL : t₁.1.leavesList = t₂.1.leavesList := t₁.2.2.1.trans t₂.2.2.1.symm
  have hinj := BlindTrie.encode_append_inj t₁.1 t₂.1 [] [] [] [] [] []
    (by simpa using hS) (by simpa using hD) (by simpa using hL)
  exact Subtype.ext hinj.1

/-- Recursive construction of the compacted blind trie on a range `[lo .. lo + span]` of
`w`-bit keys `y : ℕ → ℕ`. -/
private def buildTrieAux (w : ℕ) (y : ℕ → ℕ) (lo : ℕ) : ℕ → BlindTrie
  | 0 => .leaf lo
  | span + 1 =>
    let d := lcp w (y lo) (y (lo + (span + 1)))
    if hex : ∃ t < span + 1, bitAt w (y (lo + t + 1)) d = true then
      let t0 := Nat.find hex
      .node d (buildTrieAux w y lo t0) (buildTrieAux w y (lo + t0 + 1) (span - t0))
    else
      .leaf lo
termination_by span => span
decreasing_by
  · exact (Nat.find_spec hex).1
  · have := (Nat.find_spec hex).1; omega

private lemma buildTrieAux_zero (w : ℕ) (y : ℕ → ℕ) (lo : ℕ) :
    buildTrieAux w y lo 0 = .leaf lo := by
  rw [buildTrieAux]

private lemma buildTrieAux_succ_of_ex (w : ℕ) (y : ℕ → ℕ) (lo s : ℕ)
    (hex : ∃ t < s + 1, bitAt w (y (lo + t + 1)) (lcp w (y lo) (y (lo + (s + 1)))) = true) :
    buildTrieAux w y lo (s + 1) =
      .node (lcp w (y lo) (y (lo + (s + 1))))
        (buildTrieAux w y lo (Nat.find hex))
        (buildTrieAux w y (lo + Nat.find hex + 1) (s - Nat.find hex)) := by
  rw [buildTrieAux, dite_eq_left hex]

/-- The compacted blind trie on `k ≥ 1` keys `y 0 < y 1 < ... < y (k - 1)`. -/
def buildTrie (w k : ℕ) (y : ℕ → ℕ) : BlindTrie :=
  buildTrieAux w y 0 (k - 1)

private lemma buildTrieAux_spec (w k : ℕ) (y : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → y i < y j) (hlt : ∀ i < k, y i < 2 ^ w) :
    ∀ (span lo : ℕ), lo + span < k →
      let t := buildTrieAux w y lo span
      t.numLeaves = span + 1 ∧
      t.leavesList = List.range' lo (span + 1) ∧
      t.leftmost = lo ∧
      t.rightmost = lo + span ∧
      (∀ d ∈ t.encodeDepths, d < w) := by
  intro span
  induction span using Nat.strongRecOn with
  | ind span ih =>
    intro lo hbound
    cases span with
    | zero =>
      rw [buildTrieAux_zero]
      simp [BlindTrie.numLeaves, BlindTrie.leavesList, BlindTrie.leftmost,
        BlindTrie.rightmost, BlindTrie.encodeDepths]
    | succ s =>
      let d := lcp w (y lo) (y (lo + (s + 1)))
      have hylt : y lo < y (lo + (s + 1)) := hmono lo (lo + (s + 1)) (by omega) hbound
      have hd_w : d < w := lcp_lt_of_ne (hlt lo (by omega)) (hlt _ hbound) (ne_of_lt hylt)
      have hbits := bitAt_lcp_of_lt (hlt lo (by omega)) (hlt _ hbound) hylt
      have hex : ∃ t < s + 1, bitAt w (y (lo + t + 1)) d = true :=
        ⟨s, Nat.lt_succ_self s, by simpa only [Nat.add_assoc] using hbits.2⟩
      let t0 := Nat.find hex
      have ht0_lt : t0 < s + 1 := (Nat.find_spec hex).1
      have ht_eq : buildTrieAux w y lo (s + 1) =
          BlindTrie.node d (buildTrieAux w y lo t0) (buildTrieAux w y (lo + t0 + 1) (s - t0)) :=
        buildTrieAux_succ_of_ex w y lo s hex
      rcases ih t0 ht0_lt lo (by omega) with ⟨hLn, hLl, hLlm, _, hLw⟩
      rcases ih (s - t0) (by omega) (lo + t0 + 1) (by omega) with ⟨hRn, hRl, _, hRrm, hRw⟩
      rw [ht_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [BlindTrie.numLeaves, hLn, hRn]; omega
      · simp only [BlindTrie.leavesList, hLl, hRl]
        have hstep : lo + t0 + 1 = lo + 1 * (t0 + 1) := by omega
        have hadd : (t0 + 1) + (s - t0 + 1) = s + 1 + 1 := by omega
        rw [hstep, ← hadd, List.range'_append]
      · simp only [BlindTrie.leftmost, hLlm]
      · simp only [BlindTrie.rightmost, hRrm]; omega
      · intro dep hdep
        simp only [BlindTrie.encodeDepths, List.mem_cons, List.mem_append] at hdep
        rcases hdep with rfl | h1 | h2
        · exact hd_w
        · exact hLw dep h1
        · exact hRw dep h2

/-- `buildTrie w k y` is canonical whenever `1 ≤ k`, `y` is strictly increasing on `[0..k)`, and
all keys satisfy `y i < 2 ^ w`. -/
theorem buildTrie_isCanonical (w k : ℕ) (hk : 1 ≤ k) (y : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → y i < y j) (hlt : ∀ i < k, y i < 2 ^ w) :
    (buildTrie w k y).IsCanonical w k := by
  rcases buildTrieAux_spec w k y hmono hlt (k - 1) 0 (by omega) with ⟨hn, hl, _, _, hw⟩
  refine ⟨by unfold buildTrie; omega, ?_, hw⟩
  unfold buildTrie
  rw [hl, show k - 1 + 1 = k by omega, List.range_eq_range']

/-- Positive prefix set stored in the Bloom filter `H` for `t`: one pair
`(a_v, prefixOf w (y (leftmost v)) a_v)` per node `v` of `t`. -/
def triePrefixesAux (w k : ℕ) (y : ℕ → ℕ) (parentLen : ℕ) :
    BlindTrie → Finset (Fin (w + 1) × Fin (2 ^ w))
  | .leaf idx =>
    if h1 : parentLen ≤ w then
      if h2 : idx < k then
        if h3 : prefixOf w (y idx) parentLen < 2 ^ w then
          {(⟨parentLen, by omega⟩, ⟨prefixOf w (y idx) parentLen, h3⟩)}
        else ∅
      else ∅
    else ∅
  | .node d l r =>
    let here : Finset (Fin (w + 1) × Fin (2 ^ w)) :=
      if h1 : parentLen ≤ w then
        if h2 : l.leftmost < k then
          if h3 : prefixOf w (y l.leftmost) parentLen < 2 ^ w then
            {(⟨parentLen, by omega⟩, ⟨prefixOf w (y l.leftmost) parentLen, h3⟩)}
          else ∅
        else ∅
      else ∅
    here ∪ triePrefixesAux w k y (d + 1) l ∪ triePrefixesAux w k y (d + 1) r

/-- The Bloom-filter positive prefix set has size at most `2 * t.numLeaves - 1`. -/
theorem card_triePrefixesAux_le (w k : ℕ) (y : ℕ → ℕ) (parentLen : ℕ)
    (t : BlindTrie) :
    (triePrefixesAux w k y parentLen t).card ≤ 2 * t.numLeaves - 1 := by
  induction t generalizing parentLen with
  | leaf idx =>
    unfold triePrefixesAux BlindTrie.numLeaves
    split_ifs <;> simp
  | node d l r ihl ihr =>
    unfold triePrefixesAux BlindTrie.numLeaves
    have hl := l.numLeaves_pos
    have hr := r.numLeaves_pos
    let here : Finset (Fin (w + 1) × Fin (2 ^ w)) :=
      if h1 : parentLen ≤ w then
        if h2 : l.leftmost < k then
          if h3 : prefixOf w (y l.leftmost) parentLen < 2 ^ w then
            {(⟨parentLen, by omega⟩, ⟨prefixOf w (y l.leftmost) parentLen, h3⟩)}
          else ∅
        else ∅
      else ∅
    have h1 : here.card ≤ 1 := by
      dsimp only [here]
      split_ifs <;> simp
    have hu1 := Finset.card_union_le here (triePrefixesAux w k y (d + 1) l)
    have hu2 := Finset.card_union_le (here ∪ triePrefixesAux w k y (d + 1) l)
      (triePrefixesAux w k y (d + 1) r)
    have hL := ihl (d + 1)
    have hR := ihr (d + 1)
    change (here ∪ triePrefixesAux w k y (d + 1) l ∪ triePrefixesAux w k y (d + 1) r).card ≤ _
    omega

/-- Every pair `(len, pv)` in `triePrefixesAux` is a true prefix of some key `y i` (`i < k`). -/
theorem mem_triePrefixesAux_exists_key (w k : ℕ) (y : ℕ → ℕ) :
    ∀ (t : BlindTrie) (parentLen : ℕ) (q : Fin (w + 1) × Fin (2 ^ w)),
      q ∈ triePrefixesAux w k y parentLen t →
      ∃ i < k, q.2.val = prefixOf w (y i) q.1.val := by
  intro t
  induction t with
  | leaf idx =>
    intro parentLen q hq
    unfold triePrefixesAux at hq
    split_ifs at hq with h1 h2 h3
    · simp only [Finset.mem_singleton] at hq
      subst hq
      exact ⟨idx, h2, rfl⟩
    · simp at hq
    · simp at hq
    · simp at hq
  | node d l r ihl ihr =>
    intro parentLen q hq
    unfold triePrefixesAux at hq
    simp only [Finset.mem_union] at hq
    rcases hq with (hhere | hL) | hR
    · split_ifs at hhere with h1 h2 h3
      · simp only [Finset.mem_singleton] at hhere
        subst hhere
        exact ⟨l.leftmost, h2, rfl⟩
      · simp at hhere
      · simp at hhere
      · simp at hhere
    · exact ihl (d + 1) q hL
    · exact ihr (d + 1) q hR

/-- Entry along the blind-search root-to-leaf path, owning the half-open bit-depth interval
`[prefLen .. endDepth)` where `endDepth = d + 1` at internal nodes and `w + 1` at leaves. -/
structure PathNode where
  /-- Inherited prefix length `a_r ≤ w`. -/
  prefLen : ℕ
  /-- Exclusive upper endpoint of this node's interval (`d + 1 ≤ w` at internal nodes, `w + 1` at
  leaves). -/
  endDepth : ℕ
  /-- Leftmost leaf index in this subtree. -/
  leftIdx : ℕ
  /-- Rightmost leaf index in this subtree. -/
  rightIdx : ℕ
deriving DecidableEq

/-- Blind traversal path from root to leaf for query `a` (depends ONLY on `t`, `w`, and `a`). -/
def blindPath (w a : ℕ) (parentLen : ℕ) : BlindTrie → List PathNode
  | .leaf idx => [⟨parentLen, w + 1, idx, idx⟩]
  | .node d l r =>
    ⟨parentLen, d + 1, l.leftmost, r.rightmost⟩ ::
      if bitAt w a d then blindPath w a (d + 1) r else blindPath w a (d + 1) l

/-- The leaf index reached by blind traversal of `t` on query `a`. -/
def blindLeaf (w a : ℕ) : BlindTrie → ℕ
  | .leaf idx => idx
  | .node d l r => if bitAt w a d then blindLeaf w a r else blindLeaf w a l

/-- Look up the unique `PathNode` on `path` whose interval `[prefLen .. endDepth)` contains
`mid`. -/
def findPathNode (path : List PathNode) (mid : ℕ) : Option PathNode :=
  path.find? fun p => decide (p.prefLen ≤ mid ∧ mid < p.endDepth)

/-- Look up the unique `PathNode` on `path` whose `endDepth` equals `target`. -/
def findPathNodeByEnd (path : List PathNode) (target : ℕ) : Option PathNode :=
  path.find? fun p => decide (p.endDepth = target)

/-- Semantic specification of `findPathNode path mid = some p`. -/
theorem findPathNode_some {path : List PathNode} {mid : ℕ} {p : PathNode}
    (h : findPathNode path mid = some p) :
    p ∈ path ∧ p.prefLen ≤ mid ∧ mid < p.endDepth := by
  unfold findPathNode at h
  have hsat := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hsat⟩

private lemma list_find?_eq_some_of_unique {α : Type*} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hpa : p a = true) (huniq : ∀ b ∈ l, p b = true → b = a) :
    l.find? p = some a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.find?]
    cases hx : p x with
    | true =>
      dsimp only
      congr 1
      exact huniq x (List.mem_cons_self ..) hx
    | false =>
      dsimp only
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact absurd hpa (by simp [hx])
      · exact ih hmem fun b hb hpb => huniq b (List.mem_cons_of_mem _ hb) hpb

/-- Unique-interval characterization of `findPathNode`. -/
theorem findPathNode_eq_some_of_unique {path : List PathNode} {mid : ℕ} {p : PathNode}
    (hp : p ∈ path) (h1 : p.prefLen ≤ mid) (h2 : mid < p.endDepth)
    (huniq : ∀ q ∈ path, q.prefLen ≤ mid → mid < q.endDepth → q = p) :
    findPathNode path mid = some p :=
  list_find?_eq_some_of_unique hp (decide_eq_true ⟨h1, h2⟩) fun q hq hqs => by
    obtain ⟨hq1, hq2⟩ := of_decide_eq_true hqs
    exact huniq q hq hq1 hq2

/-- Unique-endpoint characterization of `findPathNodeByEnd`. -/
theorem findPathNodeByEnd_eq_some_of_unique {path : List PathNode} {p : PathNode}
    (hp : p ∈ path) (huniq : ∀ q ∈ path, q.endDepth = p.endDepth → q = p) :
    findPathNodeByEnd path p.endDepth = some p :=
  list_find?_eq_some_of_unique hp (decide_eq_true rfl) fun q hq hqs =>
    huniq q hq (of_decide_eq_true hqs)

/-- Run `steps` steps of binary search on `[lo, hi]` querying
`oracle (p.prefLen, prefixOf w a p.prefLen)`. -/
def intervalBinSearchAux (w a : ℕ) (path : List PathNode)
    (oracle : Fin (w + 1) × Fin (2 ^ w) → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | steps + 1, lo, hi =>
    if lo < hi then
      if (match findPathNode path ((lo + hi) / 2) with
          | some p =>
            if h1 : p.prefLen ≤ w then
              if h2 : prefixOf w a p.prefLen < 2 ^ w then
                oracle (⟨p.prefLen, by omega⟩, ⟨prefixOf w a p.prefLen, h2⟩)
              else false
            else false
          | none => false) then
        intervalBinSearchAux w a path oracle steps ((lo + hi) / 2 + 1) hi
      else
        intervalBinSearchAux w a path oracle steps lo ((lo + hi) / 2)
    else
      lo

/-- Deterministic negative-query set visited by `intervalBinSearchAux` under the ideal threshold
`mid < targetDepth` (independent of any Bloom filter). -/
def idealBinSearchNegQueries (w a : ℕ) (path : List PathNode) (targetDepth : ℕ) :
    ℕ → ℕ → ℕ → Finset (Fin (w + 1) × Fin (2 ^ w))
  | 0, _, _ => ∅
  | steps + 1, lo, hi =>
    if lo < hi then
      if (lo + hi) / 2 < targetDepth then
        idealBinSearchNegQueries w a path targetDepth steps ((lo + hi) / 2 + 1) hi
      else
        (match findPathNode path ((lo + hi) / 2) with
          | some p =>
            if h1 : p.prefLen ≤ w then
              if h2 : prefixOf w a p.prefLen < 2 ^ w then
                {(⟨p.prefLen, by omega⟩, ⟨prefixOf w a p.prefLen, h2⟩)}
              else ∅
            else ∅
          | none => ∅) ∪
          idealBinSearchNegQueries w a path targetDepth steps lo ((lo + hi) / 2)
    else
      ∅

/-- At most `steps` negative queries are generated during `steps` rounds of binary search. -/
theorem card_idealBinSearchNegQueries_le (w a : ℕ) (path : List PathNode)
    (targetDepth : ℕ) :
    ∀ steps lo hi, (idealBinSearchNegQueries w a path targetDepth steps lo hi).card ≤ steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [idealBinSearchNegQueries]
  | succ s ih =>
    intro lo hi
    unfold idealBinSearchNegQueries
    split_ifs
    · exact le_trans (ih _ _) (Nat.le_succ s)
    · let here : Finset (Fin (w + 1) × Fin (2 ^ w)) :=
        match findPathNode path ((lo + hi) / 2) with
        | some p =>
          if h1 : p.prefLen ≤ w then
            if h2 : prefixOf w a p.prefLen < 2 ^ w then
              {(⟨p.prefLen, by omega⟩, ⟨prefixOf w a p.prefLen, h2⟩)}
            else ∅
          else ∅
        | none => ∅
      have h1 : here.card ≤ 1 := by
        dsimp only [here]
        cases findPathNode path ((lo + hi) / 2) with
        | none => simp
        | some p => dsimp only; split_ifs <;> simp
      have hu := Finset.card_union_le here
        (idealBinSearchNegQueries w a path targetDepth s lo ((lo + hi) / 2))
      have h2 := ih lo ((lo + hi) / 2)
      change (here ∪ idealBinSearchNegQueries w a path targetDepth s lo ((lo + hi) / 2)).card ≤ _
      omega
    · simp

/-- Every query in `idealBinSearchNegQueries` arises from a midpoint `mid ≥ targetDepth`. -/
theorem mem_idealBinSearchNegQueries_spec (w a : ℕ) (path : List PathNode)
    (targetDepth : ℕ) :
    ∀ steps lo hi q,
      q ∈ idealBinSearchNegQueries w a path targetDepth steps lo hi →
      ∃ mid p, targetDepth ≤ mid ∧ findPathNode path mid = some p ∧
        q.1.val = p.prefLen ∧ q.2.val = prefixOf w a p.prefLen := by
  intro steps
  induction steps with
  | zero => intro _ _ _ hq; simp [idealBinSearchNegQueries] at hq
  | succ s ih =>
    intro lo hi q hq
    unfold idealBinSearchNegQueries at hq
    split_ifs at hq with hlt hmt
    · exact ih _ _ q hq
    · simp only [Finset.mem_union] at hq
      rcases hq with hhere | hrec
      · cases hfp : findPathNode path ((lo + hi) / 2) with
        | none => simp [hfp] at hhere
        | some p =>
          rw [hfp] at hhere
          dsimp only at hhere
          split_ifs at hhere with h1 h2
          · simp only [Finset.mem_singleton] at hhere
            subst hhere
            exact ⟨(lo + hi) / 2, p, Nat.not_lt.mp hmt, hfp, rfl, rfl⟩
          · simp at hhere
          · simp at hhere
      · exact ih _ _ q hrec
    · simp at hq

/-- Exact convergence of `intervalBinSearchAux`: whenever `oracle` agrees with `mid < targetDepth`
on all positive queries and on `idealBinSearchNegQueries`, binary search returns `targetDepth`. -/
theorem intervalBinSearchAux_eq (w a : ℕ) (ha : a < 2 ^ w) (path : List PathNode)
    (targetDepth : ℕ) (oracle : Fin (w + 1) × Fin (2 ^ w) → Bool)
    (hcov : ∀ mid ≤ w, ∃ p, findPathNode path mid = some p ∧ p.prefLen ≤ w)
    (hpos : ∀ mid ≤ w, mid < targetDepth →
      ∀ p, findPathNode path mid = some p → (h1 : p.prefLen ≤ w) →
        oracle (⟨p.prefLen, by omega⟩,
          ⟨prefixOf w a p.prefLen, lt_of_lt_of_le (prefixOf_lt h1 ha)
            (Nat.pow_le_pow_right (by norm_num) h1)⟩) = true) :
    ∀ steps lo hi,
      lo ≤ targetDepth → targetDepth ≤ hi → hi ≤ w + 1 → hi - lo < 2 ^ steps →
      (∀ q ∈ idealBinSearchNegQueries w a path targetDepth steps lo hi, oracle q = false) →
      intervalBinSearchAux w a path oracle steps lo hi = targetDepth := by
  intro steps
  induction steps with
  | zero =>
    intro lo hi hlo hhi _ hspan _
    simp only [pow_zero] at hspan
    have heq : lo = targetDepth := by omega
    simp [intervalBinSearchAux, heq]
  | succ s ih =>
    intro lo hi hlo hhi hhi_w hspan hneg
    unfold intervalBinSearchAux
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      have hmid_le : (lo + hi) / 2 ≤ w := by omega
      obtain ⟨p, hp_find, hp_w⟩ := hcov ((lo + hi) / 2) hmid_le
      have hpv_lt : prefixOf w a p.prefLen < 2 ^ w :=
        lt_of_lt_of_le (prefixOf_lt hp_w ha) (Nat.pow_le_pow_right (by norm_num) hp_w)
      by_cases hmt : (lo + hi) / 2 < targetDepth
      · have hans : oracle (⟨p.prefLen, by omega⟩, ⟨prefixOf w a p.prefLen, hpv_lt⟩) = true :=
          hpos ((lo + hi) / 2) hmid_le hmt p hp_find hp_w
        simp only [hp_find, hp_w, ↓reduceDIte, hpv_lt, hans, ↓reduceIte]
        refine ih ((lo + hi) / 2 + 1) hi (by omega) hhi hhi_w (by rw [pow_succ'] at hspan; omega) ?_
        intro q hq
        apply hneg q
        unfold idealBinSearchNegQueries
        simp only [hlt, hmt, ↓reduceIte]
        exact hq
      · have hq_mem : (⟨p.prefLen, by omega⟩, ⟨prefixOf w a p.prefLen, hpv_lt⟩) ∈
            idealBinSearchNegQueries w a path targetDepth (s + 1) lo hi := by
          unfold idealBinSearchNegQueries
          simp only [hlt, hmt, ↓reduceIte]
          refine Finset.mem_union_left _ ?_
          simp [hp_find, hp_w, hpv_lt]
        have hans : oracle (⟨p.prefLen, by omega⟩, ⟨prefixOf w a p.prefLen, hpv_lt⟩) = false :=
          hneg _ hq_mem
        simp only [hp_find, hp_w, ↓reduceDIte, hpv_lt, hans, Bool.false_eq_true, ↓reduceIte]
        refine ih lo ((lo + hi) / 2) hlo (by omega) (by omega)
          (by rw [pow_succ'] at hspan; omega) ?_
        intro q hq
        apply hneg q
        unfold idealBinSearchNegQueries
        simp only [hlt, hmt, ↓reduceIte]
        exact Finset.mem_union_right _ hq
    · simp only [hlt, ↓reduceIte]
      omega

/-- Packaged blind-search invariant on a subtree `t` covering keys `[lo .. lo + span]`. -/
private def BlindPathInv (w a k : ℕ) (y : ℕ → ℕ) (lo span parentLen : ℕ) (t : BlindTrie) : Prop :=
  let path := blindPath w a parentLen t
  let ℓ := blindLeaf w a t
  lo ≤ ℓ ∧ ℓ ≤ lo + span ∧
  (∀ i, lo ≤ i → i ≤ lo + span → lcp w a (y i) ≤ lcp w a (y ℓ)) ∧
  (∀ mid, parentLen ≤ mid → mid ≤ w →
    ∃ p ∈ path, p.prefLen ≤ mid ∧ mid < p.endDepth ∧ p.prefLen ≤ w) ∧
  (∀ p ∈ path,
    parentLen ≤ p.prefLen ∧ p.prefLen ≤ w ∧ p.prefLen < p.endDepth ∧
    p.endDepth ≤ w + 1 ∧ lo ≤ p.leftIdx ∧ p.leftIdx ≤ ℓ ∧ ℓ ≤ p.rightIdx ∧
    p.rightIdx ≤ lo + span ∧
    (∀ j < p.prefLen, bitAt w (y p.leftIdx) j = bitAt w (y ℓ) j) ∧
    (∀ (hw' : p.prefLen ≤ w) (hpv : prefixOf w (y p.leftIdx) p.prefLen < 2 ^ w),
      (⟨p.prefLen, by omega⟩, ⟨prefixOf w (y p.leftIdx) p.prefLen, hpv⟩) ∈
        triePrefixesAux w k y parentLen t) ∧
    (p.prefLen ≤ lcp w a (y ℓ) →
      (lo < p.leftIdx → y (p.leftIdx - 1) < a) ∧
      (p.rightIdx < lo + span → a < y (p.rightIdx + 1))) ∧
    (p.prefLen ≤ lcp w a (y ℓ) → lcp w a (y ℓ) < p.endDepth →
      (a < y ℓ → a < y p.leftIdx) ∧
      (y ℓ ≤ a → y p.rightIdx ≤ a))) ∧
  (∀ p₁ ∈ path, ∀ p₂ ∈ path, p₁.endDepth = p₂.endDepth → p₁ = p₂) ∧
  (∀ p₁ ∈ path, ∀ p₂ ∈ path, p₁ ≠ p₂ →
    p₁.endDepth ≤ p₂.prefLen ∨ p₂.endDepth ≤ p₁.prefLen)

private lemma blindPath_head_cmp {w a k lo s d : ℕ} {y : ℕ → ℕ}
    (ha : a < 2 ^ w) (hlt : ∀ i < k, y i < 2 ^ w) (hbound : lo + (s + 1) < k) (hd_w : d < w)
    (hall_lt_d : ∀ i, lo ≤ i → i ≤ lo + (s + 1) → ∀ j < d, bitAt w (y i) j = bitAt w (y lo) j)
    {ℓ' : ℕ} (hℓ1 : lo ≤ ℓ') (hℓ2 : ℓ' ≤ lo + (s + 1)) (hℓbit : bitAt w (y ℓ') d = bitAt w a d)
    (hL_lt : lcp w a (y ℓ') < d + 1) :
    (a < y ℓ' → a < y lo) ∧ (y ℓ' ≤ a → y (lo + (s + 1)) ≤ a) := by
  have hL_lt_d : lcp w a (y ℓ') < d := by
    by_contra hge
    have hLeq : lcp w a (y ℓ') = d := by omega
    have hne : a ≠ y ℓ' := by
      intro heq; rw [← heq] at hLeq
      have hself : lcp w a a = w := by simp [lcp]
      omega
    have hbit_ne := bitAt_lcp_ne ha (hlt ℓ' (by omega)) hne
    rw [hLeq, hℓbit] at hbit_ne
    exact hbit_ne rfl
  constructor
  · intro halt
    have hbl := bitAt_lcp_of_lt ha (hlt ℓ' (by omega)) halt
    refine lt_of_bitAt_first_diff (lt_trans hL_lt_d hd_w) ha (hlt lo (by omega)) ?_ hbl.1 ?_
    · intro j hj
      rw [bitAt_eq_of_lt_lcp hj, hall_lt_d ℓ' hℓ1 hℓ2 j (lt_trans hj hL_lt_d)]
    · rw [← hall_lt_d ℓ' hℓ1 hℓ2 _ hL_lt_d, hbl.2]
  · intro hle
    have hlt_a : y ℓ' < a := lt_of_le_of_ne hle (by
      intro heq; rw [heq] at hL_lt_d
      have hself : lcp w a a = w := by simp [lcp]
      omega)
    have hbl := bitAt_lcp_of_lt (hlt ℓ' (by omega)) ha hlt_a
    have hL_symm : lcp w (y ℓ') a = lcp w a (y ℓ') := by simp only [lcp, ne_comm]
    rw [hL_symm] at hbl
    refine le_of_lt (lt_of_bitAt_first_diff (lt_trans hL_lt_d hd_w) (hlt _ hbound) ha ?_ ?_ hbl.2)
    · intro j hj
      rw [hall_lt_d _ (by omega) le_rfl j (lt_trans hj hL_lt_d),
        ← hall_lt_d ℓ' hℓ1 hℓ2 j (lt_trans hj hL_lt_d),
        ← bitAt_eq_of_lt_lcp hj]
    · rw [hall_lt_d _ (by omega) le_rfl _ hL_lt_d,
        ← hall_lt_d ℓ' hℓ1 hℓ2 _ hL_lt_d, hbl.1]

private lemma blindPath_step_right {w a k lo s d t0 parentLen : ℕ} {y : ℕ → ℕ}
    {tL tR : BlindTrie} (ha : a < 2 ^ w) (hlt : ∀ i < k, y i < 2 ^ w)
    (hbound : lo + (s + 1) < k) (hd_w : d < w) (hpar_le_d : parentLen ≤ d)
    (ht0_lt : t0 < s + 1) (hLlm : tL.leftmost = lo) (hRrm : tR.rightmost = lo + t0 + 1 + (s - t0))
    (hall_lt_d : ∀ i, lo ≤ i → i ≤ lo + (s + 1) → ∀ j < d, bitAt w (y i) j = bitAt w (y lo) j)
    (hL_bitd : ∀ i, lo ≤ i → i ≤ lo + t0 → bitAt w (y i) d = false)
    (hR_bitd : ∀ i, lo + t0 + 1 ≤ i → i ≤ lo + (s + 1) → bitAt w (y i) d = true)
    (hbit : bitAt w a d = true)
    (hR_inv : BlindPathInv w a k y (lo + t0 + 1) (s - t0) (d + 1) tR) :
    BlindPathInv w a k y lo (s + 1) parentLen (BlindTrie.node d tL tR) := by
  rcases hR_inv with ⟨hℓ_lo, hℓ_hi, hℓ_max, hcovC, hpC, huniqC, hdisjC⟩
  let headNode : PathNode := ⟨parentLen, d + 1, tL.leftmost, tR.rightmost⟩
  have hhead_left : headNode.leftIdx = lo := hLlm
  have hhead_right : headNode.rightIdx = lo + (s + 1) := by dsimp only [headNode]; omega
  have hpar_w : parentLen ≤ w := by omega
  have hℓ_bitd : bitAt w (y (blindLeaf w a tR)) d = true :=
    hR_bitd (blindLeaf w a tR) hℓ_lo (by omega)
  unfold BlindPathInv
  simp only [blindLeaf, blindPath, hbit, ↓reduceIte]
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    by_cases hiR : lo + t0 + 1 ≤ i
    · exact hℓ_max i hiR (by omega)
    · have hiL_bitd : bitAt w (y i) d = false := hL_bitd i h1 (by omega)
      by_cases hLd : lcp w a (y (blindLeaf w a tR)) < d
      · have hne : bitAt w a (lcp w a (y (blindLeaf w a tR))) ≠
            bitAt w (y (blindLeaf w a tR)) (lcp w a (y (blindLeaf w a tR))) :=
          bitAt_lcp_ne ha (hlt _ (by omega)) (by
            intro heq; rw [← heq] at hLd
            have hself : lcp w a a = w := by simp [lcp]
            omega)
        have hsame : bitAt w (y i) (lcp w a (y (blindLeaf w a tR))) =
            bitAt w (y (blindLeaf w a tR)) (lcp w a (y (blindLeaf w a tR))) :=
          (hall_lt_d i h1 h2 _ hLd).trans
            (hall_lt_d (blindLeaf w a tR) (by omega) (by omega) _ hLd).symm
        exact lcp_le_of_ne (lt_trans hLd hd_w) (by rw [hsame]; exact hne)
      · exact le_trans (lcp_le_of_ne hd_w (by rw [hbit, hiL_bitd]; decide)) (by omega)
  · intro mid h1 h2
    by_cases hmd : mid < d + 1
    · exact ⟨headNode, List.mem_cons_self .., h1, hmd, hpar_w⟩
    · obtain ⟨p, hp, hpm1, hpm2, hpw⟩ := hcovC mid (by omega) h2
      exact ⟨p, List.mem_cons_of_mem _ hp, hpm1, hpm2, hpw⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine ⟨le_rfl, hpar_w, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        ?_, ?_, ?_, ?_⟩
      · intro j hj
        dsimp only at hj ⊢
        rw [hLlm]
        exact (hall_lt_d _ (by omega) (by omega) j (lt_of_lt_of_le hj hpar_le_d)).symm
      · intro hw' hpv
        unfold triePrefixesAux
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        have hlo_k : tL.leftmost < k := by rw [hLlm]; omega
        dsimp only at hw' hpv ⊢
        simp [hw', hlo_k, hpv]
      · intro _
        dsimp only
        exact ⟨fun h => by omega, fun h => by omega⟩
      · intro _ hL_lt
        dsimp only at hL_lt ⊢
        rw [hLlm, show tR.rightmost = lo + (s + 1) by omega]
        exact blindPath_head_cmp ha hlt hbound hd_w hall_lt_d
          (by omega) (by omega) (hℓ_bitd.trans hbit.symm) hL_lt
    · rcases hpC p hp' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨by omega, h2, h3, h4, by omega, h6, h7, by omega, h9, ?_, ?_, h12⟩
      · intro hw' hpv
        unfold triePrefixesAux
        exact Finset.mem_union_right _ (h10 hw' hpv)
      · intro hpleL
        have hC := h11 hpleL
        refine ⟨fun hlo_lt => ?_, fun hhi_lt => hC.2 (by omega)⟩
        by_cases hgt : lo + t0 + 1 < p.leftIdx
        · exact hC.1 hgt
        · have heq : p.leftIdx - 1 = lo + t0 := by omega
          rw [heq]
          have hd_lt_L : d < lcp w a (y (blindLeaf w a tR)) := by omega
          have ht0_false : bitAt w (y (lo + t0)) d = false := hL_bitd (lo + t0) (by omega) le_rfl
          refine lt_of_bitAt_first_diff hd_w (hlt _ (by omega)) ha ?_ ht0_false hbit
          intro j hj
          rw [hall_lt_d (lo + t0) (by omega) (by omega) j hj,
            ← hall_lt_d (blindLeaf w a tR) (by omega) (by omega) j hj]
          exact (bitAt_eq_of_lt_lcp (lt_trans hj hd_lt_L)).symm
  · intro p₁ h1 p₂ h2 heq
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · have := (hpC p₂ h2').1; have := (hpC p₂ h2').2.2.1; dsimp only at heq; omega
    · have := (hpC p₁ h1').1; have := (hpC p₁ h1').2.2.1; dsimp only at heq; omega
    · exact huniqC p₁ h1' p₂ h2' heq
  · intro p₁ h1 p₂ h2 hne
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact Or.inl (hpC p₂ h2').1
    · exact Or.inr (hpC p₁ h1').1
    · exact hdisjC p₁ h1' p₂ h2' hne

private lemma blindPath_step_left {w a k lo s d t0 parentLen : ℕ} {y : ℕ → ℕ}
    {tL tR : BlindTrie} (ha : a < 2 ^ w) (hlt : ∀ i < k, y i < 2 ^ w)
    (hbound : lo + (s + 1) < k) (hd_w : d < w) (hpar_le_d : parentLen ≤ d)
    (ht0_lt : t0 < s + 1) (hLlm : tL.leftmost = lo) (hRrm : tR.rightmost = lo + t0 + 1 + (s - t0))
    (hall_lt_d : ∀ i, lo ≤ i → i ≤ lo + (s + 1) → ∀ j < d, bitAt w (y i) j = bitAt w (y lo) j)
    (hL_bitd : ∀ i, lo ≤ i → i ≤ lo + t0 → bitAt w (y i) d = false)
    (hR_bitd : ∀ i, lo + t0 + 1 ≤ i → i ≤ lo + (s + 1) → bitAt w (y i) d = true)
    (hbit : bitAt w a d = false)
    (hL_inv : BlindPathInv w a k y lo t0 (d + 1) tL) :
    BlindPathInv w a k y lo (s + 1) parentLen (BlindTrie.node d tL tR) := by
  rcases hL_inv with ⟨hℓ_lo, hℓ_hi, hℓ_max, hcovC, hpC, huniqC, hdisjC⟩
  let headNode : PathNode := ⟨parentLen, d + 1, tL.leftmost, tR.rightmost⟩
  have hpar_w : parentLen ≤ w := by omega
  have hℓ_bitd : bitAt w (y (blindLeaf w a tL)) d = false :=
    hL_bitd (blindLeaf w a tL) hℓ_lo hℓ_hi
  unfold BlindPathInv
  simp only [blindLeaf, blindPath, hbit, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    by_cases hiL : i ≤ lo + t0
    · exact hℓ_max i h1 hiL
    · have hiR_bitd : bitAt w (y i) d = true := hR_bitd i (by omega) h2
      by_cases hLd : lcp w a (y (blindLeaf w a tL)) < d
      · have hne : bitAt w a (lcp w a (y (blindLeaf w a tL))) ≠
            bitAt w (y (blindLeaf w a tL)) (lcp w a (y (blindLeaf w a tL))) :=
          bitAt_lcp_ne ha (hlt _ (by omega)) (by
            intro heq; rw [← heq] at hLd
            have hself : lcp w a a = w := by simp [lcp]
            omega)
        have hsame : bitAt w (y i) (lcp w a (y (blindLeaf w a tL))) =
            bitAt w (y (blindLeaf w a tL)) (lcp w a (y (blindLeaf w a tL))) :=
          (hall_lt_d i h1 h2 _ hLd).trans
            (hall_lt_d (blindLeaf w a tL) (by omega) (by omega) _ hLd).symm
        exact lcp_le_of_ne (lt_trans hLd hd_w) (by rw [hsame]; exact hne)
      · exact le_trans (lcp_le_of_ne hd_w (by rw [hbit, hiR_bitd]; decide)) (by omega)
  · intro mid h1 h2
    by_cases hmd : mid < d + 1
    · exact ⟨headNode, List.mem_cons_self .., h1, hmd, hpar_w⟩
    · obtain ⟨p, hp, hpm1, hpm2, hpw⟩ := hcovC mid (by omega) h2
      exact ⟨p, List.mem_cons_of_mem _ hp, hpm1, hpm2, hpw⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine ⟨le_rfl, hpar_w, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        ?_, ?_, ?_, ?_⟩
      · intro j hj
        dsimp only at hj ⊢
        rw [hLlm]
        exact (hall_lt_d _ (by omega) (by omega) j (lt_of_lt_of_le hj hpar_le_d)).symm
      · intro hw' hpv
        unfold triePrefixesAux
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        have hlo_k : tL.leftmost < k := by rw [hLlm]; omega
        dsimp only at hw' hpv ⊢
        simp [hw', hlo_k, hpv]
      · intro _
        dsimp only
        exact ⟨fun h => by omega, fun h => by omega⟩
      · intro _ hL_lt
        dsimp only at hL_lt ⊢
        rw [hLlm, show tR.rightmost = lo + (s + 1) by omega]
        exact blindPath_head_cmp ha hlt hbound hd_w hall_lt_d
          (by omega) (by omega) (hℓ_bitd.trans hbit.symm) hL_lt
    · rcases hpC p hp' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨by omega, h2, h3, h4, h5, h6, h7, by omega, h9, ?_, ?_, h12⟩
      · intro hw' hpv
        unfold triePrefixesAux
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (h10 hw' hpv))
      · intro hpleL
        have hC := h11 hpleL
        refine ⟨fun hlo_lt => hC.1 hlo_lt, fun hhi_lt => ?_⟩
        by_cases hltR : p.rightIdx < lo + t0
        · exact hC.2 hltR
        · have heq : p.rightIdx + 1 = lo + t0 + 1 := by omega
          rw [heq]
          have hd_lt_L : d < lcp w a (y (blindLeaf w a tL)) := by omega
          have ht0_true : bitAt w (y (lo + t0 + 1)) d = true :=
            hR_bitd (lo + t0 + 1) le_rfl (by omega)
          refine lt_of_bitAt_first_diff hd_w ha (hlt _ (by omega)) ?_ hbit ht0_true
          intro j hj
          rw [bitAt_eq_of_lt_lcp (lt_trans hj hd_lt_L),
            hall_lt_d (blindLeaf w a tL) (by omega) (by omega) j hj,
            ← hall_lt_d (lo + t0 + 1) (by omega) (by omega) j hj]
  · intro p₁ h1 p₂ h2 heq
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · have := (hpC p₂ h2').1; have := (hpC p₂ h2').2.2.1; dsimp only at heq; omega
    · have := (hpC p₁ h1').1; have := (hpC p₁ h1').2.2.1; dsimp only at heq; omega
    · exact huniqC p₁ h1' p₂ h2' heq
  · intro p₁ h1 p₂ h2 hne
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact Or.inl (hpC p₂ h2').1
    · exact Or.inr (hpC p₁ h1').1
    · exact hdisjC p₁ h1' p₂ h2' hne

/-- Fundamental blind-search invariant on `buildTrieAux w y lo span`. -/
private lemma blindPath_spec (w a : ℕ) (ha : a < 2 ^ w) (k : ℕ) (y : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → y i < y j) (hlt : ∀ i < k, y i < 2 ^ w) :
    ∀ (span lo parentLen : ℕ), lo + span < k →
      (lo < lo + span → parentLen ≤ lcp w (y lo) (y (lo + span))) →
      parentLen ≤ w →
      BlindPathInv w a k y lo span parentLen (buildTrieAux w y lo span) := by
  have hmono_le : ∀ i j, i ≤ j → j < k → y i ≤ y j := fun i j hij hjk => by
    rcases lt_or_eq_of_le hij with hlt' | rfl
    · exact le_of_lt (hmono i j hlt' hjk)
    · exact le_rfl
  intro span
  induction span using Nat.strongRecOn with
  | ind span ih =>
    intro lo parentLen hbound hpar hpar_w
    cases span with
    | zero =>
      unfold BlindPathInv
      rw [buildTrieAux_zero]
      simp only [blindLeaf, blindPath, List.mem_singleton]
      refine ⟨le_rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro i h1 h2
        have hi : i = lo := by omega
        rw [hi]
      · intro mid h1 h2
        exact ⟨⟨parentLen, w + 1, lo, lo⟩, rfl, h1, by dsimp only; omega, hpar_w⟩
      · intro p hp
        subst hp
        dsimp only
        refine ⟨le_rfl, hpar_w, by omega, le_rfl, le_rfl, le_rfl, le_rfl, by omega,
          fun _ _ => rfl, ?_, fun _ => ⟨fun h => by omega, fun h => by omega⟩,
          fun _ _ => ⟨fun h => h, fun h => h⟩⟩
        intro hw' hpv
        unfold triePrefixesAux
        have hlo_k : lo < k := by omega
        simp [hw', hlo_k, hpv]
      · intro p₁ h1 p₂ h2 _; rw [h1, h2]
      · intro p₁ h1 p₂ h2 hne; exact absurd (h1.trans h2.symm) hne
    | succ s =>
      let d := lcp w (y lo) (y (lo + (s + 1)))
      have hylt : y lo < y (lo + (s + 1)) := hmono lo (lo + (s + 1)) (by omega) hbound
      have hd_w : d < w := lcp_lt_of_ne (hlt lo (by omega)) (hlt _ hbound) (ne_of_lt hylt)
      have hbits := bitAt_lcp_of_lt (hlt lo (by omega)) (hlt _ hbound) hylt
      have hex : ∃ t < s + 1, bitAt w (y (lo + t + 1)) d = true :=
        ⟨s, Nat.lt_succ_self s, by simpa only [Nat.add_assoc] using hbits.2⟩
      let t0 := Nat.find hex
      have ht0_lt : t0 < s + 1 := (Nat.find_spec hex).1
      have ht0_true : bitAt w (y (lo + t0 + 1)) d = true := (Nat.find_spec hex).2
      have ht0_false : bitAt w (y (lo + t0)) d = false := by
        cases ht0_eq : t0 with
        | zero => exact hbits.1
        | succ r =>
          have hnot := Nat.find_min hex (show r < t0 by omega)
          have hfalse : bitAt w (y (lo + r + 1)) d ≠ true := fun ht => hnot ⟨by omega, ht⟩
          have hadd : lo + (r + 1) = lo + r + 1 := by omega
          rw [hadd]
          cases h : bitAt w (y (lo + r + 1)) d <;> simp_all
      have ht_eq : buildTrieAux w y lo (s + 1) =
          BlindTrie.node d (buildTrieAux w y lo t0) (buildTrieAux w y (lo + t0 + 1) (s - t0)) :=
        buildTrieAux_succ_of_ex w y lo s hex
      rcases buildTrieAux_spec w k y hmono hlt t0 lo (by omega) with ⟨_, _, hLlm, _, _⟩
      rcases buildTrieAux_spec w k y hmono hlt (s - t0) (lo + t0 + 1) (by omega) with
        ⟨_, _, _, hRrm, _⟩
      have hpar_le_d : parentLen ≤ d := hpar (by omega)
      have hall_lt_d : ∀ i, lo ≤ i → i ≤ lo + (s + 1) → ∀ j < d,
          bitAt w (y i) j = bitAt w (y lo) j := fun i h1 h2 j hj =>
        bitAt_eq_of_between (hlt lo (by omega)) (hlt i (by omega)) (hlt _ hbound)
          (hmono_le lo i h1 (by omega)) (hmono_le i _ h2 hbound) hj
      have hL_d : lo < lo + t0 → d + 1 ≤ lcp w (y lo) (y (lo + t0)) := by
        intro _
        refine le_lcp_of_forall (by omega) fun j hj => ?_
        by_cases hjd : j < d
        · exact (hall_lt_d (lo + t0) (by omega) (by omega) j hjd).symm
        · have hjeq : j = d := by omega
          subst hjeq; rw [hbits.1, ht0_false]
      have hR_d : lo + t0 + 1 < lo + t0 + 1 + (s - t0) →
          d + 1 ≤ lcp w (y (lo + t0 + 1)) (y (lo + t0 + 1 + (s - t0))) := by
        intro _
        refine le_lcp_of_forall (by omega) fun j hj => ?_
        by_cases hjd : j < d
        · exact (hall_lt_d (lo + t0 + 1) (by omega) (by omega) j hjd).trans
            (hall_lt_d (lo + t0 + 1 + (s - t0)) (by omega) (by omega) j hjd).symm
        · have hjeq : j = d := by omega
          subst hjeq
          have hadd : lo + t0 + 1 + (s - t0) = lo + (s + 1) := by omega
          rw [ht0_true, hadd, hbits.2]
      have hL_bitd : ∀ i, lo ≤ i → i ≤ lo + t0 → bitAt w (y i) d = false := fun i h1 h2 => by
        by_cases ht00 : t0 = 0
        · have hi : i = lo := by omega
          rw [hi]; exact hbits.1
        · have hld := hL_d (by omega)
          exact (bitAt_eq_of_between (hlt lo (by omega)) (hlt i (by omega)) (hlt _ (by omega))
            (hmono_le lo i h1 (by omega)) (hmono_le i _ h2 (by omega))
            (lt_of_lt_of_le (Nat.lt_succ_self d) hld)).trans hbits.1
      have hR_bitd : ∀ i, lo + t0 + 1 ≤ i → i ≤ lo + (s + 1) → bitAt w (y i) d = true := by
        intro i h1 h2
        by_cases hst0 : s - t0 = 0
        · have hi : i = lo + t0 + 1 := by omega
          rw [hi]; exact ht0_true
        · have hrd := hR_d (by omega)
          have hadd : lo + t0 + 1 + (s - t0) = lo + (s + 1) := by omega
          rw [hadd] at hrd
          exact (bitAt_eq_of_between (hlt _ (by omega)) (hlt i (by omega)) (hlt _ hbound)
            (hmono_le _ i h1 (by omega)) (hmono_le i _ h2 hbound)
            (lt_of_lt_of_le (Nat.lt_succ_self d) hrd)).trans ht0_true
      rw [ht_eq]
      cases hbit : bitAt w a d with
      | true =>
        exact blindPath_step_right ha hlt hbound hd_w hpar_le_d ht0_lt hLlm hRrm
          hall_lt_d hL_bitd hR_bitd hbit
          (ih (s - t0) (by omega) (lo + t0 + 1) (d + 1) (by omega) hR_d (by omega))
      | false =>
        exact blindPath_step_left ha hlt hbound hd_w hpar_le_d ht0_lt hLlm hRrm
          hall_lt_d hL_bitd hR_bitd hbit
          (ih t0 ht0_lt lo (d + 1) (by omega) hL_d (by omega))

/-- Top-level blind-search specification for `buildTrie w k y` (`1 ≤ k`). -/
theorem blindPath_buildTrie_spec (w a : ℕ) (ha : a < 2 ^ w) (k : ℕ) (hk : 1 ≤ k) (y : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → y i < y j) (hlt : ∀ i < k, y i < 2 ^ w) :
    let t := buildTrie w k y
    let path := blindPath w a 0 t
    let ℓ := blindLeaf w a t
    ℓ < k ∧
    (∀ j < k, lcp w a (y j) ≤ lcp w a (y ℓ)) ∧
    (∀ mid ≤ w, ∃ p ∈ path, p.prefLen ≤ mid ∧ mid < p.endDepth ∧ p.prefLen ≤ w) ∧
    (∀ p ∈ path,
      p.prefLen ≤ w ∧ p.prefLen < p.endDepth ∧ p.endDepth ≤ w + 1 ∧
      p.leftIdx ≤ ℓ ∧ ℓ ≤ p.rightIdx ∧ p.rightIdx < k ∧
      (∀ j < p.prefLen, bitAt w (y p.leftIdx) j = bitAt w (y ℓ) j) ∧
      (∀ (hw' : p.prefLen ≤ w) (hpv : prefixOf w (y p.leftIdx) p.prefLen < 2 ^ w),
        (⟨p.prefLen, by omega⟩, ⟨prefixOf w (y p.leftIdx) p.prefLen, hpv⟩) ∈
          triePrefixesAux w k y 0 t) ∧
      (p.prefLen ≤ lcp w a (y ℓ) →
        (0 < p.leftIdx → y (p.leftIdx - 1) < a) ∧
        (p.rightIdx + 1 < k → a < y (p.rightIdx + 1))) ∧
      (p.prefLen ≤ lcp w a (y ℓ) → lcp w a (y ℓ) < p.endDepth →
        (a < y ℓ → a < y p.leftIdx) ∧
        (y ℓ ≤ a → y p.rightIdx ≤ a))) ∧
    (∀ p₁ ∈ path, ∀ p₂ ∈ path, p₁.endDepth = p₂.endDepth → p₁ = p₂) ∧
    (∀ p₁ ∈ path, ∀ p₂ ∈ path, p₁ ≠ p₂ →
      p₁.endDepth ≤ p₂.prefLen ∨ p₂.endDepth ≤ p₁.prefLen) := by
  unfold buildTrie
  rcases blindPath_spec w a ha k y hmono hlt (k - 1) 0 0 (by omega)
    (fun _ => Nat.zero_le _) (Nat.zero_le _) with
    ⟨_, hℓ_hi, hmax, hcov, hp, huniq, hdisj⟩
  refine ⟨by omega, fun j hj => hmax j (Nat.zero_le _) (by omega),
    fun mid hmw => hcov mid (Nat.zero_le _) hmw, ?_, huniq, hdisj⟩
  intro p hpm
  rcases hp p hpm with ⟨_, hpw, hpe, hew, _, hpl, hpr, hrk, hbit_eq, hmem, hbd, hcmp⟩
  refine ⟨hpw, hpe, hew, hpl, hpr, by omega, hbit_eq, hmem,
    fun hle => ⟨(hbd hle).1, fun hlt' => (hbd hle).2 (by omega)⟩, hcmp⟩

end Papers.arxiv_2403_07760
