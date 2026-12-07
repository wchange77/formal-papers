module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Lecroq, "Optimal-Hash Exact String
   Matching Algorithms", arXiv:2303.05799, https://arxiv.org/abs/2303.05799. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
public import Papers.arxiv_2303_05799.Defs
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.List.FoldMax

/-!
# Suffix-Array / LCP Lower Bound and Optimal `q`-Gram Selection

This module formalizes the optimal `q`-gram length computation from Section 2 of
Thierry Lecroq, *Optimal-Hash Exact String Matching Algorithms* (`arXiv:2303.05799`,
`main.tex:108-114`, `main.tex:142-149`), reusing `Cslib.Algorithms.Lean.SuffixArray.suffixArray`,
`Cslib.Algorithms.Lean.SuffixArray.lcpArray`, `Cslib.Algorithms.Lean.SuffixArray.kasai`, and
`List.lcpLen`.

## Main definitions

- `Papers.arxiv_2303_05799.maxLcp`: the maximum entry of the LCP array of a pattern `x`.
- `Papers.arxiv_2303_05799.qLowerBound`: the suffix-array / LCP lower bound `maxLcp x + 1`.
- `Papers.arxiv_2303_05799.findOptimalQ`: starts at `qLowerBound x` and increments `q` until all
  `q`-grams of `x` have distinct hash values under `h q`.

## Main results

- `Papers.arxiv_2303_05799.maxLcp_eq_kasai_foldl`: `maxLcp` coincides with taking the maximum of
  Kasai's linear-time LCP array.
- `Papers.arxiv_2303_05799.hasDistinctQGrams_iff_maxLcp_lt`: all `q`-grams of `x` are pairwise
  distinct iff `maxLcp x < q` (equivalently `qLowerBound x ≤ q`).
- `Papers.arxiv_2303_05799.qLowerBound_le_of_hasDistinctQGramHashes`: `qLowerBound x` is a lower
  bound on every `q > 0` whose `q`-grams have distinct hash values (`main.tex:144-146`).
- `Papers.arxiv_2303_05799.findOptimalQ_spec`: for every nonempty pattern `x` and arbitrary hash
  family `h`, `findOptimalQ x h` terminates in `[qLowerBound x, x.length]`, produces distinct
  `q`-gram hashes, and is the global minimum over all `q > 0`.
- `Papers.arxiv_2303_05799.findOptimalQ_eq_qLowerBound_of_injOn`: when `h (qLowerBound x)` is
  injective on `qLowerBound x`-grams (perfect hashing), `findOptimalQ x h = qLowerBound x`.
-/

public section

namespace Papers.arxiv_2303_05799

open Cslib.Algorithms.Lean.SuffixArray

universe u v

/-! ## Maximum LCP and the SA+LCP lower bound -/

/-- The maximum entry of the LCP array of `x` (equal to `0` for words of length `≤ 1`). -/
def maxLcp {α : Type u} [LinearOrder α] (x : List α) : ℕ :=
  (lcpArray x (suffixArray x)).foldl max 0

/-- The suffix-array / LCP lower bound `maxLcp x + 1` on the minimal `q` for which all `q`-grams
of `x` are pairwise distinct (`main.tex:144-146`). -/
def qLowerBound {α : Type u} [LinearOrder α] (x : List α) : ℕ :=
  maxLcp x + 1

/-- `qLowerBound x` equals `maxLcp x + 1`. -/
theorem qLowerBound_eq {α : Type u} [LinearOrder α] (x : List α) :
    qLowerBound x = maxLcp x + 1 := by
  rfl

/-- Any valid suffix array `sa` of `x` yields the same `maxLcp`. -/
theorem maxLcp_eq_of_isSuffixArray {α : Type u} [LinearOrder α] {x : List α} {sa : List ℕ}
    (hsa : IsSuffixArray x sa) :
    maxLcp x = (lcpArray x sa).foldl max 0 := by
  rw [maxLcp, (isSuffixArray_iff_eq_suffixArray).mp hsa]

/-- `maxLcp` agrees with taking the maximum of Kasai's LCP array `kasai x (suffixArray x)`. -/
theorem maxLcp_eq_kasai_foldl {α : Type u} [LinearOrder α] (x : List α) :
    maxLcp x = (kasai x (suffixArray x)).foldl max 0 := by
  rw [maxLcp, kasai_eq_lcpArray (isSuffixArray_suffixArray x)]

@[simp] theorem maxLcp_nil {α : Type u} [LinearOrder α] :
    maxLcp ([] : List α) = 0 := by
  have hlen : (lcpArray ([] : List α) (suffixArray ([] : List α))).length = 0 := by
    rw [length_lcpArray, (isSuffixArray_suffixArray ([] : List α)).length_eq, List.length_nil]
  rw [maxLcp, List.eq_nil_of_length_eq_zero hlen]
  rfl

/-- Every entry of the LCP array is bounded above by `maxLcp x`. -/
theorem getElem_lcpArray_le_maxLcp {α : Type u} [LinearOrder α] {x : List α} {sa : List ℕ}
    (hsa : IsSuffixArray x sa) {r : ℕ} (hr : r < (lcpArray x sa).length) :
    (lcpArray x sa)[r] ≤ maxLcp x := by
  rw [maxLcp_eq_of_isSuffixArray hsa]
  exact List.mem_le_foldl_max (List.getElem_mem hr)

/-- `maxLcp x ≤ k` iff every entry of `lcpArray x sa` is at most `k`. -/
theorem maxLcp_le_iff {α : Type u} [LinearOrder α] {x : List α} {sa : List ℕ}
    (hsa : IsSuffixArray x sa) (k : ℕ) :
    maxLcp x ≤ k ↔ ∀ (r : ℕ) (hr : r < (lcpArray x sa).length), (lcpArray x sa)[r] ≤ k := by
  constructor
  · intro hle r hr
    exact le_trans (getElem_lcpArray_le_maxLcp hsa hr) hle
  · intro hall
    rw [maxLcp_eq_of_isSuffixArray hsa]
    apply List.foldl_max_le (Nat.zero_le k)
    intro v hv
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
    exact hall r hr

/-- For every nonempty word `x`, `maxLcp x < x.length`. -/
theorem maxLcp_lt_length {α : Type u} [LinearOrder α] {x : List α} (hx : 0 < x.length) :
    maxLcp x < x.length := by
  have hsa := isSuffixArray_suffixArray x
  have hle : maxLcp x ≤ x.length - 1 := by
    rw [maxLcp_le_iff hsa]
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [getElem_lcpArray_zero]
      exact Nat.zero_le _
    · rw [getElem_lcpArray_of_pos x (suffixArray x) hr hr0]
      have hrsa : r < (suffixArray x).length := by simpa only [length_lcpArray] using hr
      have hr1sa : r - 1 < (suffixArray x).length := by omega
      have hne : (suffixArray x)[r - 1]'hr1sa ≠ (suffixArray x)[r]'hrsa := by
        intro heq
        have := (hsa.getElem_eq_getElem_iff hr1sa hrsa).mp heq
        omega
      by_cases h0 : (suffixArray x)[r - 1]'hr1sa = 0
      · have hpos : 0 < (suffixArray x)[r]'hrsa := by omega
        have hlen := List.lcpLen_le_length_right
          (x.drop ((suffixArray x)[r - 1]'hr1sa)) (x.drop ((suffixArray x)[r]'hrsa))
        simp only [List.length_drop] at hlen
        omega
      · have hlen := List.lcpLen_le_length_left
          (x.drop ((suffixArray x)[r - 1]'hr1sa)) (x.drop ((suffixArray x)[r]'hrsa))
        simp only [List.length_drop] at hlen
        omega
  omega

/-- `qLowerBound x` is always positive. -/
theorem qLowerBound_pos {α : Type u} [LinearOrder α] (x : List α) :
    0 < qLowerBound x := by
  unfold qLowerBound; omega

/-- For every nonempty pattern `x`, `qLowerBound x ≤ x.length`. -/
theorem qLowerBound_le_length {α : Type u} [LinearOrder α] {x : List α} (hx : 0 < x.length) :
    qLowerBound x ≤ x.length := by
  unfold qLowerBound
  exact Nat.succ_le_of_lt (maxLcp_lt_length hx)

/-- Any two distinct suffixes of `x` have longest common prefix at most `maxLcp x`. -/
private theorem lcpLen_drop_le_maxLcp {α : Type u} [LinearOrder α] {x : List α} {i j : ℕ}
    (hi : i < x.length) (hj : j < x.length) (hij : i ≠ j) :
    List.lcpLen (x.drop i) (x.drop j) ≤ maxLcp x := by
  have hsa := isSuffixArray_suffixArray x
  obtain ⟨ri, hri, hri_eq⟩ := hsa.exists_getElem_eq hi
  obtain ⟨rj, hrj, hrj_eq⟩ := hsa.exists_getElem_eq hj
  have hne : ri ≠ rj := by
    intro heq
    subst heq
    exact hij (hri_eq.symm.trans hrj_eq)
  -- WLOG `ri < rj` using symmetry of `List.lcpLen`.
  suffices hmain : ∀ {r₁ r₂ : ℕ} (hr₁ : r₁ < (suffixArray x).length)
      (hr₂ : r₂ < (suffixArray x).length), r₁ < r₂ →
      List.lcpLen (x.drop (suffixArray x)[r₁]) (x.drop (suffixArray x)[r₂]) ≤ maxLcp x by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hri_eq, ← hrj_eq]
      exact hmain hri hrj hlt
    · rw [List.lcpLen_comm, ← hri_eq, ← hrj_eq]
      exact hmain hrj hri hgt
  intro r₁ r₂ hr₁ hr₂ hlt
  have hsucc_lt : r₁ + 1 < (suffixArray x).length := by omega
  have hle1 : x.drop (suffixArray x)[r₁] ≤ x.drop (suffixArray x)[r₁ + 1] :=
    (hsa.drop_lt_drop (Nat.lt_succ_self r₁) hsucc_lt).le
  have hle2 : x.drop (suffixArray x)[r₁ + 1] ≤ x.drop (suffixArray x)[r₂] := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
    · exact (hsa.drop_lt_drop hlt' hr₂).le
    · subst heq; exact le_refl _
  have hmono := List.lcpLen_le_lcpLen_of_le_of_le_left hle1 hle2
  have hlcp_eq :
      (lcpArray x (suffixArray x))[r₁ + 1]'(by rw [length_lcpArray]; exact hsucc_lt) =
        List.lcpLen (x.drop (suffixArray x)[r₁]) (x.drop (suffixArray x)[r₁ + 1]) := by
    simpa only [Nat.add_sub_cancel] using
      getElem_lcpArray_of_pos x (suffixArray x)
        (r := r₁ + 1) (by rw [length_lcpArray]; exact hsucc_lt) (Nat.succ_pos r₁)
  calc
    List.lcpLen (x.drop (suffixArray x)[r₁]) (x.drop (suffixArray x)[r₂])
        ≤ List.lcpLen (x.drop (suffixArray x)[r₁]) (x.drop (suffixArray x)[r₁ + 1]) := hmono
    _ = (lcpArray x (suffixArray x))[r₁ + 1]'(by rw [length_lcpArray]; exact hsucc_lt) :=
      hlcp_eq.symm
    _ ≤ maxLcp x := getElem_lcpArray_le_maxLcp hsa _

/-- **Exact SA+LCP characterization of repeat-free `q`-grams**: for any word `x` and `q > 0`,
all `q`-grams of `x` are pairwise distinct iff `maxLcp x < q`. -/
theorem hasDistinctQGrams_iff_maxLcp_lt {α : Type u} [LinearOrder α] (x : List α) {q : ℕ}
    (hq : 0 < q) :
    HasDistinctQGrams x q ↔ maxLcp x < q := by
  have hsa := isSuffixArray_suffixArray x
  constructor
  · intro hd
    have hle : maxLcp x ≤ q - 1 := by
      rw [maxLcp_le_iff hsa]
      intro r hr
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [getElem_lcpArray_zero]
        exact Nat.zero_le _
      · rw [getElem_lcpArray_of_pos x (suffixArray x) hr hr0]
        by_contra hgt
        push Not at hgt
        have hqle : q ≤ List.lcpLen
            (x.drop ((suffixArray x)[r - 1]'(by simp only [length_lcpArray] at hr; omega)))
            (x.drop ((suffixArray x)[r]'(by simpa only [length_lcpArray] using hr))) := by omega
        obtain ⟨hl1, hl2, htake⟩ := List.le_lcpLen_iff.mp hqle
        simp only [List.length_drop] at hl1 hl2
        have hpos1 : (suffixArray x)[r - 1]'(by simp only [length_lcpArray] at hr; omega) + q ≤
            x.length := by
          have := hsa.getElem_lt (r := r - 1) (by simp only [length_lcpArray] at hr; omega)
          omega
        have hpos2 : (suffixArray x)[r]'(by simpa only [length_lcpArray] using hr) + q ≤
            x.length := by
          have := hsa.getElem_lt (r := r) (by simpa only [length_lcpArray] using hr)
          omega
        have heq := (hasDistinctQGrams_iff.mp hd) hpos1 hpos2 htake
        have hr_eq := (hsa.getElem_eq_getElem_iff
          (by simp only [length_lcpArray] at hr; omega)
          (by simpa only [length_lcpArray] using hr)).mp heq
        omega
    omega
  · intro hlt
    rw [hasDistinctQGrams_iff]
    intro i j hi hj htake
    by_contra hne
    have hqle : q ≤ List.lcpLen (x.drop i) (x.drop j) := by
      rw [List.le_lcpLen_iff]
      refine ⟨?_, ?_, htake⟩ <;> simp only [List.length_drop] <;> omega
    have hle_max := lcpLen_drop_le_maxLcp (x := x) (by omega) (by omega) hne
    omega

/-- Equivalent formulation in terms of `qLowerBound x`: for `q > 0`, all `q`-grams of `x` are
pairwise distinct iff `qLowerBound x ≤ q`. -/
theorem hasDistinctQGrams_iff_qLowerBound_le {α : Type u} [LinearOrder α] (x : List α) {q : ℕ}
    (hq : 0 < q) :
    HasDistinctQGrams x q ↔ qLowerBound x ≤ q := by
  rw [hasDistinctQGrams_iff_maxLcp_lt x hq, qLowerBound]
  omega

/-- All `(qLowerBound x)`-grams of `x` are pairwise distinct. -/
theorem hasDistinctQGrams_qLowerBound {α : Type u} [LinearOrder α] (x : List α) :
    HasDistinctQGrams x (qLowerBound x) :=
  (hasDistinctQGrams_iff_qLowerBound_le x (qLowerBound_pos x)).mpr (le_refl _)

/-- **SA+LCP lower bound theorem** (`main.tex:144-146`): for any hash function `f`, if all `q`-grams
of `x` have distinct hash values (`q > 0`), then `qLowerBound x ≤ q`. -/
theorem qLowerBound_le_of_hasDistinctQGramHashes {α : Type u} {β : Type v} [LinearOrder α]
    {x : List α} {q : ℕ} {f : List α → β} (hq : 0 < q)
    (hd : HasDistinctQGramHashes x q f) :
    qLowerBound x ≤ q :=
  (hasDistinctQGrams_iff_qLowerBound_le x hq).mp hd.hasDistinctQGrams

/-! ## Optimal `q`-gram length search algorithm -/

/-- Auxiliary increment loop starting at `q` and stopping at the first `q' ∈ [q, x.length]` where
all `q'`-grams of `x` have distinct hash values (`main.tex:146-149`). -/
private def findOptimalQAux {α : Type u} {β : Type v} [DecidableEq β]
    (x : List α) (h : ℕ → List α → β) (q : ℕ) : ℕ :=
  if _hq : q < x.length then
    if hasDistinctQGramHashesBool x q (h q) then
      q
    else
      findOptimalQAux x h (q + 1)
  else
    x.length
termination_by x.length - q

private theorem findOptimalQAux_bounds {α : Type u} {β : Type v} [DecidableEq β]
    (x : List α) (h : ℕ → List α → β) (q : ℕ) (hq : q ≤ x.length) :
    q ≤ findOptimalQAux x h q ∧ findOptimalQAux x h q ≤ x.length := by
  unfold findOptimalQAux
  split_ifs with hlt hok
  · exact ⟨le_refl q, hq⟩
  · have ih := findOptimalQAux_bounds x h (q + 1) (Nat.succ_le_of_lt hlt)
    exact ⟨by omega, ih.2⟩
  · exact ⟨by omega, le_refl _⟩
termination_by x.length - q

private theorem findOptimalQAux_hasDistinct {α : Type u} {β : Type v} [DecidableEq β]
    (x : List α) (h : ℕ → List α → β) (q : ℕ) :
    HasDistinctQGramHashes x (findOptimalQAux x h q) (h (findOptimalQAux x h q)) := by
  unfold findOptimalQAux
  split_ifs with hlt hok
  · exact (hasDistinctQGramHashesBool_eq_true_iff x q (h q)).mp hok
  · exact findOptimalQAux_hasDistinct x h (q + 1)
  · exact hasDistinctQGramHashes_length x (h x.length)
termination_by x.length - q

private theorem findOptimalQAux_le_of_hasDistinct {α : Type u} {β : Type v} [DecidableEq β]
    (x : List α) (h : ℕ → List α → β) (q : ℕ) (hq : q ≤ x.length)
    {q' : ℕ} (hqq' : q ≤ q') (hd : HasDistinctQGramHashes x q' (h q')) :
    findOptimalQAux x h q ≤ q' := by
  unfold findOptimalQAux
  split_ifs with hlt hok
  · exact hqq'
  · have hne : q ≠ q' := by
      intro heq
      subst heq
      exact hok ((hasDistinctQGramHashesBool_eq_true_iff x q (h q)).mpr hd)
    exact findOptimalQAux_le_of_hasDistinct x h (q + 1) (Nat.succ_le_of_lt hlt) (by omega) hd
  · omega
termination_by x.length - q

/-- Computes the minimal `q`-gram length `q*` for pattern `x` and hash family `h` by starting at
the suffix-array / LCP lower bound `qLowerBound x` and incrementing `q` until all `q`-grams of `x`
have pairwise distinct hash values (`main.tex:144-149`). -/
def findOptimalQ {α : Type u} {β : Type v} [LinearOrder α] [DecidableEq β]
    (x : List α) (h : ℕ → List α → β) : ℕ :=
  findOptimalQAux x h (qLowerBound x)

/-- **Full specification of `findOptimalQ`** (`main.tex:108-111`, `main.tex:142-149`): for every
nonempty pattern `x` and every hash family `h`, `q* = findOptimalQ x h` satisfies:
1. `qLowerBound x ≤ q* ≤ x.length` (so in particular `1 ≤ q* ≤ x.length`),
2. all `q*`-grams of `x` have pairwise distinct hash values under `h q*`, and
3. `q*` is the global minimum over all `q > 0` with distinct `q`-gram hash values. -/
theorem findOptimalQ_spec {α : Type u} {β : Type v} [LinearOrder α] [DecidableEq β]
    {x : List α} (hx : 0 < x.length) (h : ℕ → List α → β) :
    (qLowerBound x ≤ findOptimalQ x h ∧ findOptimalQ x h ≤ x.length) ∧
      HasDistinctQGramHashes x (findOptimalQ x h) (h (findOptimalQ x h)) ∧
      ∀ q, 0 < q → HasDistinctQGramHashes x q (h q) → findOptimalQ x h ≤ q := by
  have hlb : qLowerBound x ≤ x.length := qLowerBound_le_length hx
  refine ⟨findOptimalQAux_bounds x h (qLowerBound x) hlb,
    findOptimalQAux_hasDistinct x h (qLowerBound x), ?_⟩
  intro q hq hd
  exact findOptimalQAux_le_of_hasDistinct x h (qLowerBound x) hlb
    (qLowerBound_le_of_hasDistinctQGramHashes hq hd) hd

/-- `findOptimalQ x h` is positive for every nonempty pattern `x`. -/
theorem findOptimalQ_pos {α : Type u} {β : Type v} [LinearOrder α] [DecidableEq β]
    {x : List α} (hx : 0 < x.length) (h : ℕ → List α → β) :
    0 < findOptimalQ x h :=
  lt_of_lt_of_le (qLowerBound_pos x) (findOptimalQ_spec hx h).1.1

/-- `findOptimalQ x h ≤ x.length` for every nonempty pattern `x`. -/
theorem findOptimalQ_le_length {α : Type u} {β : Type v} [LinearOrder α] [DecidableEq β]
    {x : List α} (hx : 0 < x.length) (h : ℕ → List α → β) :
    findOptimalQ x h ≤ x.length :=
  (findOptimalQ_spec hx h).1.2

/-- **Perfect-hashing optimality**: whenever `h (qLowerBound x)` is injective on
length-`qLowerBound x` lists, no increment step is needed and
`findOptimalQ x h = qLowerBound x`. -/
theorem findOptimalQ_eq_qLowerBound_of_injOn {α : Type u} {β : Type v}
    [LinearOrder α] [DecidableEq β] {x : List α} (hx : 0 < x.length) (h : ℕ → List α → β)
    (hinj : Set.InjOn (h (qLowerBound x)) {u : List α | u.length = qLowerBound x}) :
    findOptimalQ x h = qLowerBound x := by
  have hspec := findOptimalQ_spec hx h
  have hd : HasDistinctQGramHashes x (qLowerBound x) (h (qLowerBound x)) :=
    (hasDistinctQGrams_qLowerBound x).hasDistinctQGramHashes_of_injOn hinj
  exact le_antisymm (hspec.2.2 (qLowerBound x) (qLowerBound_pos x) hd) hspec.1.1

end Papers.arxiv_2303_05799
