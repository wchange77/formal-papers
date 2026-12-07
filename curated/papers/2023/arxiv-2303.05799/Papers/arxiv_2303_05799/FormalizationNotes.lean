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

public import CslibFrontier.Algorithms.Lean.KMP.Search
public import Papers.arxiv_2303_05799.Defs
public import Papers.arxiv_2303_05799.OptimalQ
public import Papers.arxiv_2303_05799.Search

/-!
# Formalization Notes Counterexamples and Intended-Domain Witnesses

This module provides compiling counterexamples (under standard Lean axioms) for the three literal
index/formula discrepancies in Section 2 of Thierry Lecroq, *Optimal-Hash Exact String Matching
Algorithms* (`arXiv:2303.05799`, `main.tex:130-133`, `main.tex:139-140`, `main.tex:160`), together
with concrete, non-degenerate intended-domain witnesses exercising all dispatch regimes of
`OHASH1`, `OHASH2`, and `OHASH3`.

## Main definitions

- `Papers.arxiv_2303_05799.literalShiftFormula`: the literal `m - 1 - i` / default `m - q`
  expression from `main.tex:130-133` restricted to valid `q`-gram start indices `0 ≤ j ≤ m - q`.
- `Papers.arxiv_2303_05799.polyHashMod`: a concrete collision-permitting polynomial rolling
  hash family into `Fin S`.

## Main results

- `Papers.arxiv_2303_05799.literalShiftFormula_rightmost_eq`: under the literal `m - 1 - i`
  formula, the rightmost `q`-gram receives shift `q - 1`, which is strictly positive whenever
  `q ≥ 2` (so the `shift[h(u)] = 0` check trigger never fires).
- `Papers.arxiv_2303_05799.counterexample_literalShiftFormula_ne_zero`: concrete counterexample
  showing `literalShiftFormula` assigns shift `1 ≠ 0` to the rightmost `2`-gram of `#[1, 2, 3, 4]`.
- `Papers.arxiv_2303_05799.counterexample_conservativeDefault_zero_at_q_eq_m`: concrete
  counterexample at `m = q = 2` showing the default shift `m - q = 0` (`main.tex:132`) assigns
  shift `0` to a non-occurring `2`-gram hash under perfect hashing.
- `Papers.arxiv_2303_05799.literalPostMatchIdx_hits_rightmost` and
  `Papers.arxiv_2303_05799.postMatchIdx_empty_of_hasDistinctQGramHashes`: verifying why the
  post-match shift `sh` (`main.tex:139-140`) must exclude `j = m - q` and provide a positive
  empty-set fallback `m - q + 1`.
- `Papers.arxiv_2303_05799.counterexample_literalPerfectHashZero`: concrete counterexample to
  the literal `h(y[j .. j + q - 1]) = 0` phrasing in `main.tex:160` (repaired to
  `shift[h(y[j .. j + q - 1])] = 0`).
- `Papers.arxiv_2303_05799.witness_ohash_q1`, `witness_ohash_q2`, `witness_ohash_mid`,
  `witness_ohash_hash8_fallback`, `witness_ohash_short_pattern`: non-degenerate intended-domain
  witnesses covering `q* = 1`, `q* = 2`, `3 ≤ q* ≤ 10`, `q* > 10` (`HASH8` fallback), and short
  patterns `m = 2`.
-/

public section

namespace Papers.arxiv_2303_05799

open Cslib.Algorithms.Lean.KMP

universe u v

/-! ## Discrepancy 1 (`main.tex:130-133`): literal `m - 1 - i` formula and default `m - q` -/

/-- The literal expression from `main.tex:130-133` evaluated over valid `q`-gram starting indices
`0 ≤ j ≤ x.size - q`: returns `x.size - 1 - i` when `c` occurs at rightmost index `i`, and
`x.size - q` otherwise. -/
def literalShiftFormula {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) : ℕ :=
  match rightmostHashIdx x q h c with
  | some i => x.size - 1 - i
  | none => x.size - q

/-- Under the literal `m - 1 - i` formula (`main.tex:131`), for any `1 ≤ q ≤ x.size`, the
rightmost `q`-gram of `x` receives shift value `q - 1` (never `0` when `q ≥ 2`). -/
theorem literalShiftFormula_rightmost_eq {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ x.size) (h : List α → β) :
    literalShiftFormula x q h (h (qGram x (x.size - q) q)) = q - 1 := by
  have hidx : rightmostHashIdx x q h (h (qGram x (x.size - q) q)) = some (x.size - q) := by
    rw [rightmostHashIdx_eq_some_iff hq]
    exact ⟨le_refl _, rfl, fun j hj1 hj2 => by omega⟩
  unfold literalShiftFormula
  rw [hidx]
  dsimp only
  omega

/-- Whenever `2 ≤ q ≤ x.size`, the literal `m - 1 - i` formula never equals `0` on any `q`-gram
hash occurring in `x`. -/
theorem literalShiftFormula_pos_of_two_le_q {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} (hq2 : 2 ≤ q) (hq : q ≤ x.size) (h : List α → β) {c : β} {i : ℕ}
    (hidx : rightmostHashIdx x q h c = some i) :
    0 < literalShiftFormula x q h c := by
  have hi : i ≤ x.size - q := ((rightmostHashIdx_eq_some_iff hq h c i).mp hidx).1
  unfold literalShiftFormula
  rw [hidx]
  dsimp only
  omega

/-- Concrete counterexample on `Fin 256` (`m = 4`, `q = 2`, `x = #[1, 2, 3, 4]`): the literal
`m - 1 - i` formula gives shift `1 ≠ 0` on the pattern's own rightmost `2`-gram, whereas the
repaired `shiftValue` (`m - q - i`) gives `0`. -/
theorem counterexample_literalShiftFormula_ne_zero :
    let x : Array (Fin 256) := #[⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
    let h := perfectHash2 (σ := 256) (by omega)
    let c := h (qGram x (x.size - 2) 2)
    literalShiftFormula x 2 h c = 1 ∧ literalShiftFormula x 2 h c ≠ 0 ∧ shiftValue x 2 h c = 0 := by
  intro x h c
  have hlit : literalShiftFormula x 2 h c = 1 :=
    literalShiftFormula_rightmost_eq (x := x) (q := 2) (by omega) (by decide) h
  have hrep : shiftValue x 2 h c = 0 :=
    (shiftValue_eq_zero_iff (x := x) (q := 2) (by decide) h c).mpr rfl
  exact ⟨hlit, by omega, hrep⟩

/-- Concrete counterexample at `m = q = 2` (`x = #[1, 1]` over `Fin 256`, `h = perfectHash2`,
non-matching `2`-gram `u = [2, 3]`): the default shift `m - q` (`main.tex:132`) evaluates to `0`
even though `u ≠ qGram x 0 2`, breaking both positive shift progress and the perfect-hashing
condition `shift[h(u)] = 0 → u = x[m - q .. m - 1]`. The repaired default `m - q + 1` gives `1`. -/
theorem counterexample_conservativeDefault_zero_at_q_eq_m :
    let x : Array (Fin 256) := #[⟨1, by omega⟩, ⟨1, by omega⟩]
    let u : List (Fin 256) := [⟨2, by omega⟩, ⟨3, by omega⟩]
    let h := perfectHash2 (σ := 256) (by omega)
    u ≠ qGram x 0 2 ∧
      conservativeShiftValue x 2 h (h u) = 0 ∧
      shiftValue x 2 h (h u) = 1 := by
  intro x u h
  have hne_u : u ≠ qGram x 0 2 := by decide
  have hnone : rightmostHashIdx x 2 h (h u) = none := by
    rw [rightmostHashIdx_eq_none_iff (by decide)]
    intro j hj heq
    have hj0 : j = 0 := by
      have : x.size = 2 := rfl
      omega
    subst hj0
    exact hne_u ((perfectHash2_injOn (σ := 256) (by omega) rfl rfl heq).symm)
  exact ⟨hne_u,
    conservativeShiftValue_of_rightmostHashIdx_none hnone,
    shiftValue_of_rightmostHashIdx_none hnone⟩

/-! ## Discrepancy 2 (`main.tex:139-140`): post-match shift `sh` range, slice, and fallback -/

/-- Including `j = x.size - q` in the maximization range `0 ≤ j ≤ x.size - q` (`main.tex:140`)
always hits `i = x.size - q`, producing a zero repaired shift `(x.size - q) - i = 0`. -/
theorem literalPostMatchIdx_hits_rightmost {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → β) :
    rightmostHashIdx x q h (h (qGram x (x.size - q) q)) = some (x.size - q) := by
  rw [rightmostHashIdx_eq_some_iff hq]
  exact ⟨le_refl _, rfl, fun j hj1 hj2 => by omega⟩

/-- The slice `x[m - q + 1 .. m - 1]` written in `main.tex:140` has length `q - 1` rather than
`q`, in contrast with the length-`q` rightmost `q`-gram `x[m - q .. m - 1]` (`main.tex:162`). -/
theorem length_rightSlice_off_by_one {α : Type u} {x : Array α} {q : ℕ}
    (hq1 : 1 ≤ q) (hq : q ≤ x.size) :
    (x.extract (x.size - q + 1) x.size).size = q - 1 ∧
      (x.extract (x.size - q) x.size).size = q := by
  simp only [Array.size_extract]
  omega

/-- Under the OHASH unique-hash invariant (`HasDistinctQGramHashes`), the strictly preceding set
`{0 ≤ j < x.size - q | h (qGram x j q) = h (qGram x (x.size - q) q)}` is always empty, making
the repaired fallback `postMatchShift = x.size - q + 1` essential. -/
theorem postMatchIdx_empty_of_hasDistinctQGramHashes {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} {h : List α → β} (hq : q ≤ x.size)
    (hd : HasDistinctQGramHashes x.toList q h) :
    (∀ j < x.size - q, h (qGram x j q) ≠ h (qGram x (x.size - q) q)) ∧
      postMatchShift x q h = x.size - q + 1 := by
  refine ⟨?_, postMatchShift_eq_max_of_hasDistinctQGramHashes hq hd⟩
  intro j hj heq
  have hjeq := (hasDistinctQGramHashes_iff.mp hd) (i := j) (j := x.size - q)
    (by rw [Array.length_toList]; omega)
    (by rw [Array.length_toList]; omega) heq
  omega

/-! ## Discrepancy 3 (`main.tex:160`): `h(y[j..j+q-1]) = 0` vs `shift[h(y[j..j+q-1])] = 0` -/

/-- Concrete counterexample to the literal `h(y[j .. j + q - 1]) = 0` condition in `main.tex:160`:
for `q = 1`, `x = #[1, 2]`, `y = #[0, 1, 2]` over `Fin 256`, and `h = perfectHash1`, the `1`-gram
at `j = 0` has hash value `0`, yet `y[0..0] = [0] ≠ [2] = x[1..1]`. Under the repaired condition
`shiftValue x 1 h (h (qGram y j 1)) = 0`, `j = 2` certifies `y[2..2] = x[1..1]`. -/
theorem counterexample_literalPerfectHashZero :
    let x : Array (Fin 256) := #[⟨1, by omega⟩, ⟨2, by omega⟩]
    let y : Array (Fin 256) := #[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
    let h := perfectHash1 (σ := 256) (by omega)
    (h (qGram y 0 1)).val = 0 ∧
      qGram y 0 1 ≠ qGram x (x.size - 1) 1 ∧
      shiftValue x 1 h (h (qGram y 2 1)) = 0 ∧
      qGram y 2 1 = qGram x (x.size - 1) 1 := by
  intro x y h
  refine ⟨?_, by decide, ?_, rfl⟩
  · change (perfectHash1 (σ := 256) (by omega) [⟨0, by omega⟩]).val = 0
    rw [perfectHash1_cons]
  · exact (shiftValue_eq_zero_iff (x := x) (q := 1) (by decide) h _).mpr rfl

/-! ## Non-degenerate intended-domain witnesses across all OHASH dispatch regimes -/

/-- Concrete collision-permitting polynomial rolling hash family mapping any `q`-gram over `Fin σ`
into `Fin S` (for any positive table size `S`). -/
def polyHashMod {σ : ℕ} (S : ℕ) (hS : 0 < S) (_q : ℕ) (u : List (Fin σ)) : Fin S :=
  ⟨u.foldl (fun acc c => (acc * 3 + c.val) % S) 0 % S, Nat.mod_lt _ hS⟩

/-- Helper to evaluate `kmpMatches x y` cleanly on small concrete arrays without piercing
`kmpMatches`. -/
private theorem kmpMatches_eq_filter_range {α : Type u} [DecidableEq α]
    (x y : Array α) :
    kmpMatches x y = (List.range (y.size + 1)).filter fun s =>
      decide (s + x.size ≤ y.size ∧ y.extract s (s + x.size) = x) := by
  have h1 := pairwise_lt_kmpMatches x y
  have h2 : ((List.range (y.size + 1)).filter fun s =>
      decide (s + x.size ≤ y.size ∧ y.extract s (s + x.size) = x)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hmem : ∀ s, s ∈ kmpMatches x y ↔
      s ∈ (List.range (y.size + 1)).filter fun s =>
        decide (s + x.size ≤ y.size ∧ y.extract s (s + x.size) = x) := by
    intro s
    rw [mem_kmpMatches_iff, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · intro hm
      exact ⟨by have := hm.1; omega, hm.1, hm.2⟩
    · rintro ⟨_, hle, heq⟩
      exact ⟨hle, heq⟩
  -- Deduce list equality from `Pairwise (· < ·)` and extensional membership.
  have hperm : (kmpMatches x y).Perm
      ((List.range (y.size + 1)).filter fun s =>
        decide (s + x.size ≤ y.size ∧ y.extract s (s + x.size) = x)) :=
    (List.perm_ext_iff_of_nodup (h1.imp Nat.ne_of_lt) (h2.imp Nat.ne_of_lt)).mpr hmem
  exact List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ hab hba => by omega) h1 h2 hperm

/-- Helper characterizing `HasDistinctQGrams` via a decidable bounded check for concrete words. -/
private theorem hasDistinctQGrams_of_nodup_range {α : Type u}
    {x : List α} {q : ℕ} (hq : q ≤ x.length)
    (hnd : ((List.range (x.length - q + 1)).map fun i => (x.drop i).take q).Nodup) :
    HasDistinctQGrams x q := by
  rw [hasDistinctQGrams_iff]
  have hinj := (List.nodup_map_iff_inj_on List.nodup_range).mp hnd
  intro i j hi hj heq
  exact hinj i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) heq

/-- Witness 1 (`q* = 1`, perfect hashing of size `σ`): on alphabet `Fin 8`, pattern `#[1, 2, 3, 4]`
has distinct characters (`maxLcp = 0`, `qLowerBound = 1`, `findOptimalQ = 1`), and `OHASH1`,
`OHASH2`, and `OHASH3` all find both occurrences `[1, 6]` in a 10-character text. -/
theorem witness_ohash_q1 :
    let hσ : 0 < 8 := by omega
    let x : Array (Fin 8) := #[1, 2, 3, 4]
    let y : Array (Fin 8) := #[0, 1, 2, 3, 4, 5, 1, 2, 3, 4]
    let hColl := polyHashMod (σ := 8) 16 (by omega)
    maxLcp x.toList = 0 ∧
      qLowerBound x.toList = 1 ∧
      findOptimalQ x.toList (ohash1HashVal hσ hColl) = 1 ∧
      ohash1 hσ x hColl y = [1, 6] ∧
      ohash2 hσ x hColl y = [1, 6] ∧
      ohash3 hσ x hColl y = [1, 6] := by
  intro hσ x y hColl
  have hd1 : HasDistinctQGrams x.toList 1 :=
    hasDistinctQGrams_of_nodup_range (by decide) (by decide)
  have hmax : maxLcp x.toList = 0 := by
    have hlt := (hasDistinctQGrams_iff_maxLcp_lt x.toList (by omega)).mp hd1
    omega
  have hlb : qLowerBound x.toList = 1 := by rw [qLowerBound_eq]; omega
  have hq1 : findOptimalQ x.toList (ohash1HashVal hσ hColl) = 1 :=
    (ohash1_optimalQ_eq_one_iff hσ (x := x) (by decide) hColl).mpr hmax
  have hkmp : kmpMatches x y = [1, 6] := by
    rw [kmpMatches_eq_filter_range]; decide
  exact ⟨hmax, hlb, hq1,
    (ohash1_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash2_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash3_eq_kmpMatches hσ (by decide) hColl).trans hkmp⟩

/-- Witness 2 (`q* = 2`, perfect hashing of size `σ * σ` in `OHASH2`/`OHASH3`): on alphabet
`Fin 8`, pattern `#[1, 2, 1, 3]` repeats character `1` (`maxLcp = 1`) but has pairwise distinct
`2`-grams (`qLowerBound = 2`), with matches `[0, 4]` found by all three algorithms. -/
theorem witness_ohash_q2 :
    let hσ : 0 < 8 := by omega
    let x : Array (Fin 8) := #[1, 2, 1, 3]
    let y : Array (Fin 8) := #[1, 2, 1, 3, 1, 2, 1, 3, 2]
    let hColl := polyHashMod (σ := 8) 16 (by omega)
    maxLcp x.toList = 1 ∧
      qLowerBound x.toList = 2 ∧
      findOptimalQ x.toList (ohash2HashVal hσ hColl) = 2 ∧
      ohash1 hσ x hColl y = [0, 4] ∧
      ohash2 hσ x hColl y = [0, 4] ∧
      ohash3 hσ x hColl y = [0, 4] := by
  intro hσ x y hColl
  have hnot1 : ¬ HasDistinctQGrams x.toList 1 := by
    intro hd
    have heq := (hasDistinctQGrams_iff.mp hd) (i := 0) (j := 2) (by decide) (by decide) (by decide)
    omega
  have hd2 : HasDistinctQGrams x.toList 2 :=
    hasDistinctQGrams_of_nodup_range (by decide) (by decide)
  have hmax : maxLcp x.toList = 1 := by
    have hlt2 := (hasDistinctQGrams_iff_maxLcp_lt x.toList (by omega)).mp hd2
    have hge1 : 1 ≤ maxLcp x.toList := by
      by_contra hlt
      push Not at hlt
      exact hnot1 ((hasDistinctQGrams_iff_maxLcp_lt x.toList (by omega)).mpr hlt)
    omega
  have hlb : qLowerBound x.toList = 2 := by rw [qLowerBound_eq]; omega
  have hq2 : findOptimalQ x.toList (ohash2HashVal hσ hColl) = 2 :=
    (ohash2_optimalQ_eq_two_iff hσ (x := x) (by decide) hColl).mpr hmax
  have hkmp : kmpMatches x y = [0, 4] := by
    rw [kmpMatches_eq_filter_range]; decide
  exact ⟨hmax, hlb, hq2,
    (ohash1_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash2_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash3_eq_kmpMatches hσ (by decide) hColl).trans hkmp⟩

/-- Witness 3 (`3 ≤ q* ≤ 10`, collision-permitting hashing in `OHASH1`/`OHASH2` and `HASH3` in
`OHASH3`): pattern `#[1, 2, 1, 2, 3]` repeats the `2`-gram `[1, 2]` (`maxLcp = 2`,
`qLowerBound = 3`), with `findOptimalQ ∈ [3, 5]` and occurrences `[1, 6]` matched. -/
theorem witness_ohash_mid :
    let hσ : 0 < 8 := by omega
    let x : Array (Fin 8) := #[1, 2, 1, 2, 3]
    let y : Array (Fin 8) := #[0, 1, 2, 1, 2, 3, 1, 2, 1, 2, 3]
    let hColl := polyHashMod (σ := 8) 16 (by omega)
    maxLcp x.toList = 2 ∧
      3 ≤ findOptimalQ x.toList (ohash2HashVal hσ hColl) ∧
      findOptimalQ x.toList (ohash2HashVal hσ hColl) ≤ 10 ∧
      ohash1 hσ x hColl y = [1, 6] ∧
      ohash2 hσ x hColl y = [1, 6] ∧
      ohash3 hσ x hColl y = [1, 6] := by
  intro hσ x y hColl
  have hnot2 : ¬ HasDistinctQGrams x.toList 2 := by
    intro hd
    have heq := (hasDistinctQGrams_iff.mp hd) (i := 0) (j := 2) (by decide) (by decide) (by decide)
    omega
  have hd3 : HasDistinctQGrams x.toList 3 :=
    hasDistinctQGrams_of_nodup_range (by decide) (by decide)
  have hmax : maxLcp x.toList = 2 := by
    have hlt3 := (hasDistinctQGrams_iff_maxLcp_lt x.toList (by omega)).mp hd3
    have hge2 : 2 ≤ maxLcp x.toList := by
      by_contra hlt
      push Not at hlt
      exact hnot2 ((hasDistinctQGrams_iff_maxLcp_lt x.toList (by omega)).mpr hlt)
    omega
  have hspec := findOptimalQ_spec (x := x.toList) (by decide) (ohash2HashVal hσ hColl)
  have hlo : 3 ≤ findOptimalQ x.toList (ohash2HashVal hσ hColl) := by
    have := hspec.1.1; rw [qLowerBound_eq] at this; omega
  have hhi : findOptimalQ x.toList (ohash2HashVal hσ hColl) ≤ 10 := by
    have := hspec.1.2
    have hlen : x.toList.length = 5 := rfl
    omega
  have hkmp : kmpMatches x y = [1, 6] := by
    rw [kmpMatches_eq_filter_range]; decide
  exact ⟨hmax, hlo, hhi,
    (ohash1_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash2_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash3_eq_kmpMatches hσ (by decide) hColl).trans hkmp⟩

/-- Witness 4 (`q* > 10`, `HASH8` fallback branch): for `x = #[1, 1, ..., 1, 2]` (11 ones followed
by `2`, length `12`), the `10`-gram `[1, ..., 1]` repeats at indices `0` and `1`, forcing
`q* ≥ 11 > 10` so `OHASH1`/`OHASH2`/`OHASH3` all dispatch to `HASH8` and return `[1]`. -/
theorem witness_ohash_hash8_fallback :
    let hσ : 0 < 8 := by omega
    let x : Array (Fin 8) := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]
    let y : Array (Fin 8) := #[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0]
    let hColl := polyHashMod (σ := 8) 16 (by omega)
    10 < findOptimalQ x.toList (ohash2HashVal hσ hColl) ∧
      ohash1 hσ x hColl y = [1] ∧
      ohash2 hσ x hColl y = [1] ∧
      ohash3 hσ x hColl y = [1] := by
  intro hσ x y hColl
  have hnot10 : ¬ HasDistinctQGrams x.toList 10 := by
    intro hd
    have heq := (hasDistinctQGrams_iff.mp hd) (i := 0) (j := 1) (by decide) (by decide) (by decide)
    omega
  have hge10 : 10 ≤ maxLcp x.toList := by
    by_contra hlt
    push Not at hlt
    exact hnot10 ((hasDistinctQGrams_iff_maxLcp_lt x.toList (by omega)).mpr hlt)
  have hspec := findOptimalQ_spec (x := x.toList) (by decide) (ohash2HashVal hσ hColl)
  have hgt10 : 10 < findOptimalQ x.toList (ohash2HashVal hσ hColl) := by
    have := hspec.1.1; rw [qLowerBound_eq] at this; omega
  have hkmp : kmpMatches x y = [1] := by
    rw [kmpMatches_eq_filter_range]; decide
  exact ⟨hgt10,
    (ohash1_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash2_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash3_eq_kmpMatches hσ (by decide) hColl).trans hkmp⟩

/-- Witness 5 (short pattern `m = 2`, below the minimum length of `HASH3`/`HASH5`/`HASH8`,
`main.tex:106-111`): for `x = #[1, 1]` (`m = 2`, `qLowerBound = 2 = m`), all three OHASH variants
handle `m = 2` cleanly and find the exact occurrences `[0, 1, 4]` in `y = #[1, 1, 1, 2, 1, 1]`. -/
theorem witness_ohash_short_pattern :
    let hσ : 0 < 8 := by omega
    let x : Array (Fin 8) := #[1, 1]
    let y : Array (Fin 8) := #[1, 1, 1, 2, 1, 1]
    let hColl := polyHashMod (σ := 8) 16 (by omega)
    x.size = 2 ∧
      findOptimalQ x.toList (ohash2HashVal hσ hColl) = 2 ∧
      ohash1 hσ x hColl y = [0, 1, 4] ∧
      ohash2 hσ x hColl y = [0, 1, 4] ∧
      ohash3 hσ x hColl y = [0, 1, 4] := by
  intro hσ x y hColl
  have hnot1 : ¬ HasDistinctQGrams x.toList 1 := by
    intro hd
    have heq := (hasDistinctQGrams_iff.mp hd) (i := 0) (j := 1) (by decide) (by decide) (by decide)
    omega
  have hd2 : HasDistinctQGrams x.toList 2 :=
    hasDistinctQGrams_of_nodup_range (by decide) (by decide)
  have hmax : maxLcp x.toList = 1 := by
    have hlt2 := (hasDistinctQGrams_iff_maxLcp_lt x.toList (by omega)).mp hd2
    have hge1 : 1 ≤ maxLcp x.toList := by
      by_contra hlt
      push Not at hlt
      exact hnot1 ((hasDistinctQGrams_iff_maxLcp_lt x.toList (by omega)).mpr hlt)
    omega
  have hq2 : findOptimalQ x.toList (ohash2HashVal hσ hColl) = 2 :=
    (ohash2_optimalQ_eq_two_iff hσ (x := x) (by decide) hColl).mpr hmax
  have hkmp : kmpMatches x y = [0, 1, 4] := by
    rw [kmpMatches_eq_filter_range]; decide
  exact ⟨rfl, hq2,
    (ohash1_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash2_eq_kmpMatches hσ (by decide) hColl).trans hkmp,
    (ohash3_eq_kmpMatches hσ (by decide) hColl).trans hkmp⟩

end Papers.arxiv_2303_05799
