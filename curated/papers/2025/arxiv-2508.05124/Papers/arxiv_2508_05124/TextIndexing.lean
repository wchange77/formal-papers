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

public import Papers.arxiv_2508_05124.PatternTrees
public import Papers.arxiv_2508_05124.SubstringEdit

/-!
# Theorem 1: Text Indexing with Ephemeral Substring Edits (`the:dynamic`)

Las Vegas `O((c + 1) * n)`-expected-time, `O(n)`-space text index for text indexing with ephemeral
substring edits (Section 3 of `arXiv:2508.05124`), supporting:

* Online preprocessing of any pattern `P` (length `m`) and constant edit bound `ε ≥ 1` in
  `O(m log log m + ε * m)` expected time (`O(m log log m)` for constant `ε`) and
  `O((ε + 1) * m)` words of space (`O(m)` for constant `ε`);
* (1) Ephemeral insertion, block deletion, or substitution (`|S| ≤ ε`) in `O(1)` worst-case time;
* (2) Reporting all `Occ` occurrences of `P` in `T'` in `O(log log n + ε^2 + Occ)`
  (`O(log log n + Occ)` for constant `ε`) worst-case time via `PatternSuffixTrees` predecessor
  queries (`y`-fast tries) and pairwise-disjoint Types 1–6 reporting;
* (3) Reverting the edit to restore `T` in `O(1)` worst-case time.

Wired directly to `ephemeralIndexingSpec` via `Cslib.DataStructure.StateTransitionImpl` and
`Cslib.DataStructure.Bound`.

## Main definitions

* `TextIndex`, `TextIndex.Valid`: `O(n)`-space text index (`ST(T)`, `ST(T^R)`, `RmQ`, `RMQ`).
* `PatternIndex`, `PatternIndex.Valid`: `O((ε + 1) * m)`-space online pattern index
  (`PrefSuf(P)`, SA interval of `P`, forward and reverse `PatternSuffixTrees`).
* `reportTextIndex`: `O(log log n + ε^2 + Occ)` worst-case reporter.
* `TextIndexingState`, `textIndexingExec`, `textIndexingQueryCharge`, `textIndexingImpl`:
  concrete `StateTransitionImpl` over `ephemeralIndexingSpec`.

## Main results

* `buildTextIndex_lasVegas_spec`: `O((c + 1) * n)` Las Vegas expected text preprocessing.
* `buildPatternIndexGeneral_lasVegas_spec`, `buildPatternIndexPoly_lasVegas_spec`:
  `O(m log log m + ε * m)` general-alphabet and `O((cP + ε) * m)` polynomial-alphabet online
  pattern preprocessing.
* `reportTextIndex_spec`: exact `ReportsOccurrences` and `O(log log n + ε^2 + Occ)` worst-case
  step bound.
* `the_dynamic`: full Theorem 1 of `arXiv:2508.05124`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.Algorithms.Lean.SuffixArray
open scoped ENNReal

attribute [local instance] fintypeSeedGeneral

/-! ## Reverse Duality Between `longestPrefixEndingAt` and `longestSuffixStartingAt` -/

private theorem reverse_mem_lt {A : Array ℕ} {σ : ℕ}
    (hA : ∀ i (hi : i < A.size), A[i]'hi < σ) {R : Array ℕ}
    (hR : R.toList = A.toList.reverse) :
    ∀ i (hi : i < R.size), R[i]'hi < σ := by
  intro i hi
  have hmem : R[i]'hi ∈ A.toList := by
    have h1 : R[i]'hi ∈ R.toList := Array.getElem_mem_toList hi
    rw [hR, List.mem_reverse] at h1
    exact h1
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
  have hlt := hA j (by simpa using hj)
  rw [Array.getElem_toList] at hjeq
  omega

/-- Exact duality between longest pattern prefix ending in `U` and longest reversed-pattern suffix
starting in `U.reverse`. -/
theorem longestPrefixEndingAt_eq_reverse_longestSuffixStartingAt {α : Type*} [DecidableEq α]
    (P U : List α) :
    longestPrefixEndingAt P U = longestSuffixStartingAt P.reverse U.reverse := by
  have hiff : ∀ k ≤ P.length,
      (P.take k <:+ U ↔ P.reverse.drop (P.reverse.length - k) <+: U.reverse) := by
    intro k hk
    rw [List.length_reverse, ← List.reverse_take, List.reverse_prefix]
  apply Nat.le_antisymm
  · refine le_longestSuffixStartingAt
      (by rw [List.length_reverse]; exact longestPrefixEndingAt_le_length P U) ?_
    exact (hiff _ (longestPrefixEndingAt_le_length P U)).mp
      (take_longestPrefixEndingAt_isSuffix P U)
  · have hle : longestSuffixStartingAt P.reverse U.reverse ≤ P.length := by
      simpa [List.length_reverse] using longestSuffixStartingAt_le_length P.reverse U.reverse
    refine le_longestPrefixEndingAt hle ?_
    exact (hiff _ hle).mpr (drop_longestSuffixStartingAt_isPrefix P.reverse U.reverse)

/-- Reversed-text prefix reduction: for `L ≤ T.length`, the longest prefix of `P` ending at `L`
in `T` equals the longest suffix of `P.reverse` starting at `T.length - L` in `T.reverse`. -/
theorem longestPrefixEndingAt_take_eq_reverse_drop {α : Type*} [DecidableEq α]
    (P T : List α) {L : ℕ} (_hL : L ≤ T.length) :
    longestPrefixEndingAt P (T.take L) =
      longestSuffixStartingAt P.reverse (T.reverse.drop (T.length - L)) := by
  rw [longestPrefixEndingAt_eq_reverse_longestSuffixStartingAt P (T.take L), List.reverse_take]

/-! ## `TextIndex`: Static `O(n)`-Space Text Preprocessing -/

/-- Static `O(n)`-space text index for Theorem 1 (`arXiv:2508.05124`), storing the forward and
reverse texts `T, T^R`, their suffix trees `ST(T)` and `ST(T^R)` (with `SA`, `iSA`, `LCP`,
suffix links, and FKS outgoing edges), and `RmQ`/`RMQ` structures over `SA(T)`. -/
structure TextIndex (σ : ℕ) where
  /-- Preprocessed text `T`. -/
  text : Array ℕ
  /-- Reversed text `T^R`. -/
  textRev : Array ℕ
  /-- Compact suffix tree `ST(T)` with `SA(T)` and `iSA(T)`. -/
  stFwd : SuffixTree
  /-- Compact suffix tree `ST(T^R)` with `SA(T^R)` and `iSA(T^R)`. -/
  stRev : SuffixTree
  /-- Constant-time Range Minimum Query structure over `SA(T)` (for Type 1). -/
  rmq : RMQIndex
  /-- Constant-time Range Maximum Query structure over `SA(T)` (for Type 2). -/
  rmaxq : RMaxQIndex

/-- Word space of `TextIndex` (`O(n)` words). -/
@[expose] def TextIndex.wordSpace {σ : ℕ} (ti : TextIndex σ) : ℕ :=
  ti.text.size + ti.textRev.size + ti.stFwd.wordSpace + ti.stRev.wordSpace +
    ti.rmq.wordSpace + ti.rmaxq.wordSpace + 6

/-- Semantic validity invariant of `TextIndex σ` for text `T`. -/
@[expose] def TextIndex.Valid {σ : ℕ} (ti : TextIndex σ) (T : Array ℕ) : Prop :=
  ti.text = T ∧
  ti.textRev.toList = T.toList.reverse ∧
  ti.stFwd.Valid T σ ∧
  ti.stRev.Valid ti.textRev σ ∧
  ti.rmq.Valid ti.stFwd.sa ∧
  ti.rmaxq.Valid ti.stFwd.sa ∧
  ti.wordSpace ≤ 187 * T.size + 416

/-- **Las Vegas `TextIndex` Construction** (`O((c + 1) * n)` expected time, `O(n)` space):
runs deterministic `reverseCost`, `buildSTDet` on `T` and `T^R`, `buildRMQ`, and `buildRMaxQ` in
`≤ (28 * c + 1742) * n + 24 * c + 22737` deterministic steps, builds two FKS edge dictionaries in
`O(n)` expected seed draws and hash evaluations each, and materializes any returned pair of FKS
descriptions in `≤ 72 * n + 100` deterministic steps into a valid `≤ 187 * n + 416`-word
`TextIndex`. -/
theorem buildTextIndex_lasVegas_spec (T : Array ℕ) (σ c fuel : ℕ)
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hσ : σ ≤ (max T.size 2) ^ c) :
    let revRes := reverseCost T.toList
    let TRev := revRes.val.toArray
    let detFwd := buildSTDet T σ c
    let detRev := buildSTDet TRev σ c
    let saFwd := detFwd.val.1
    let rmqRes := buildRMQ saFwd
    let rmaxRes := buildRMaxQ saFwd
    let F := carterWegmanFamily ((2 * T.size + 3 + 1) * (σ + 2))
    let keysFwd := detFwd.val.2.2.2.2.2.map Prod.fst
    let keysRev := detRev.val.2.2.2.2.2.map Prod.fst
    revRes.cost + detFwd.cost + detRev.cost + rmqRes.cost + rmaxRes.cost ≤
      (28 * c + 1742) * T.size + 24 * c + 22737 ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
      (PerfectHashing.build F fuel keysFwd) ≤ 2 * ((2 * T.size + 3 : ℕ) : ℝ≥0∞) ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
      (PerfectHashing.build F fuel keysFwd) ≤ 4 * ((2 * T.size + 2 : ℕ) : ℝ≥0∞) ∧
    OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel keysFwd) none ≤
      ((2 * T.size + 3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
    (∃ _hsz : TRev.size = T.size,
      let FRev := carterWegmanFamily ((2 * TRev.size + 3 + 1) * (σ + 2))
      OracleComp.expectedCost (PerfectHashing.answer FRev) PerfectHashing.drawCost
        (PerfectHashing.build FRev fuel keysRev) ≤ 2 * ((2 * T.size + 3 : ℕ) : ℝ≥0∞) ∧
      OracleComp.expectedCost (PerfectHashing.answer FRev) PerfectHashing.evalCost
        (PerfectHashing.build FRev fuel keysRev) ≤ 4 * ((2 * T.size + 2 : ℕ) : ℝ≥0∞) ∧
      OracleComp.evalWith (PerfectHashing.answer FRev)
        (PerfectHashing.build FRev fuel keysRev) none ≤
        ((2 * T.size + 3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
      ∀ Dfwd Drev,
        some Dfwd ∈ (OracleComp.evalWith (PerfectHashing.answer F)
          (PerfectHashing.build F fuel keysFwd)).support →
        some Drev ∈ (OracleComp.evalWith (PerfectHashing.answer FRev)
          (PerfectHashing.build FRev fuel keysRev)).support →
        let matFwd := materializeFKSDict Dfwd detFwd.val.2.2.2.2.2
        let matRev := materializeFKSDict Drev detRev.val.2.2.2.2.2
        let stFwd : SuffixTree :=
          ⟨T, σ, detFwd.val.1, detFwd.val.2.1, detFwd.val.2.2.1, detFwd.val.2.2.2.1,
            2 * T.size + 3, detFwd.val.2.2.2.2.1, matFwd.val⟩
        let stRev : SuffixTree :=
          ⟨TRev, σ, detRev.val.1, detRev.val.2.1, detRev.val.2.2.1, detRev.val.2.2.2.1,
            2 * TRev.size + 3, detRev.val.2.2.2.2.1, matRev.val⟩
        let ti : TextIndex σ := ⟨T, TRev, stFwd, stRev, rmqRes.val, rmaxRes.val⟩
        ti.Valid T ∧ matFwd.cost + matRev.cost ≤ 72 * T.size + 100) := by
  obtain ⟨hrev_val, hrev_cost⟩ := reverseCost_spec T.toList
  set TRev : Array ℕ := (reverseCost T.toList).val.toArray
  have hTRev_list : TRev.toList = T.toList.reverse := by simp [TRev, hrev_val]
  have hTRev_sz : TRev.size = T.size := by rw [← Array.length_toList, hTRev_list]; simp
  have hTRev_σ : ∀ i (hi : i < TRev.size), TRev[i]'hi < σ := reverse_mem_lt hTσ hTRev_list
  have hσRev : σ ≤ (max TRev.size 2) ^ c := by rw [hTRev_sz]; exact hσ
  obtain ⟨hdetF_c, hdrawF, hevalF, hfailF, hmatF⟩ :=
    buildSuffixTree_lasVegas_spec T σ c fuel hTσ hσ
  obtain ⟨hdetR_c, hdrawR, hevalR, hfailR, hmatR⟩ :=
    buildSuffixTree_lasVegas_spec TRev σ c fuel hTRev_σ hσRev
  set saFwd := (buildSTDet T σ c).val.1
  have hsa_sz : saFwd.size = T.size := by
    set fuel0 := 2 * T.size + 5
    obtain ⟨_, _, _, hfail0, hmat0⟩ := buildSuffixTree_lasVegas_spec T σ c fuel0 hTσ hσ
    set F0 := carterWegmanFamily ((2 * T.size + 3 + 1) * (σ + 2))
    set pmf := OracleComp.evalWith (PerfectHashing.answer F0)
      (PerfectHashing.build F0 fuel0 ((buildSTDet T σ c).val.2.2.2.2.2.map Prod.fst))
    have hlt1 : pmf none < 1 := by
      refine lt_of_le_of_lt hfail0 ?_
      have hnat : 2 * T.size + 3 < 2 ^ fuel0 := by
        have hpow := Nat.lt_two_pow_self (n := 2 * T.size + 4)
        have hfuel : 2 ^ fuel0 = 2 * 2 ^ (2 * T.size + 4) := by
          simp [fuel0, Nat.pow_succ, Nat.mul_comm]
        omega
      have hpow_ne : ((2 : ℝ≥0∞) ^ fuel0) ≠ 0 := by positivity
      have hpow_top : ((2 : ℝ≥0∞) ^ fuel0) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      rw [← ENNReal.inv_pow, ← div_eq_mul_inv,
        ENNReal.div_lt_iff (Or.inl hpow_ne) (Or.inl hpow_top), one_mul]
      exact_mod_cast hnat
    have hex : ∃ D, some D ∈ pmf.support := by
      by_contra hall
      push Not at hall
      have hsum : ∑' o, pmf o = pmf none := by
        rw [tsum_eq_single none]
        intro o ho
        cases o with
        | none => exact absurd rfl ho
        | some D =>
          by_contra hne
          exact hall D (Function.mem_support.mpr hne)
      rw [pmf.tsum_coe] at hsum
      rw [← hsum] at hlt1
      exact lt_irrefl 1 hlt1
    obtain ⟨D0, hD0⟩ := hex
    exact (hmat0 D0 hD0).1.2.2.2.2.1
  obtain ⟨hrmq_val, _, hrmq_sp, hrmq_cost⟩ := buildRMQ_spec saFwd
  obtain ⟨hrmax_val, _, hrmax_sp, hrmax_cost⟩ := buildRMaxQ_spec saFwd
  rw [hsa_sz] at hrmq_sp hrmq_cost hrmax_sp hrmax_cost
  have hdetR_c' : (buildSTDet TRev σ c).cost ≤ (14 * c + 668) * T.size + 12 * c + 10766 := by
    rw [← hTRev_sz]; exact hdetR_c
  refine ⟨?_, hdrawF, hevalF, hfailF, hTRev_sz, ?_, ?_, ?_, fun Dfwd Drev hDf hDr => ?_⟩
  · have hmul : (28 * c + 1742) * T.size =
        (14 * c + 668) * T.size + (14 * c + 668) * T.size + 406 * T.size := by ring
    simp only [Array.length_toList] at hrev_cost
    dsimp only [TRev, saFwd] at hdetR_c' hrmq_cost hrmax_cost ⊢
    omega
  · simpa [hTRev_sz] using hdrawR
  · simpa [hTRev_sz] using hevalR
  · simpa [hTRev_sz] using hfailR
  · obtain ⟨hstF_val, hmatF_c⟩ := hmatF Dfwd hDf
    obtain ⟨hstR_val, hmatR_c⟩ := hmatR Drev hDr
    have hmatR_c' : (materializeFKSDict Drev (buildSTDet TRev σ c).val.2.2.2.2.2).cost ≤
        36 * T.size + 50 := by rw [← hTRev_sz]; exact hmatR_c
    refine ⟨⟨rfl, hTRev_list, hstF_val, hstR_val, hrmq_val, hrmax_val, ?_⟩, ?_⟩
    · unfold TextIndex.wordSpace; dsimp only
      have hwsF := hstF_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hwsR := hstR_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [TRev, saFwd] at hwsF hwsR hrmq_sp hrmax_sp hTRev_sz ⊢
      omega
    · dsimp only [TRev] at hmatR_c' ⊢
      omega

/-- Unconditional existence of a valid `O(n)`-word `TextIndex` for any `T` over `[0, σ)` with
`σ ≤ (max |T| 2)^c`. -/
theorem exists_valid_textIndex (T : Array ℕ) (σ c : ℕ)
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hσ : σ ≤ (max T.size 2) ^ c) :
    ∃ ti : TextIndex σ, ti.Valid T := by
  set TRev : Array ℕ := T.toList.reverse.toArray
  have hTRev_list : TRev.toList = T.toList.reverse := by simp [TRev]
  have hTRev_sz : TRev.size = T.size := by rw [← Array.length_toList, hTRev_list]; simp
  have hTRev_σ : ∀ i (hi : i < TRev.size), TRev[i]'hi < σ := reverse_mem_lt hTσ hTRev_list
  obtain ⟨stFwd, hstF⟩ := exists_valid_suffixTree T σ c hTσ hσ
  obtain ⟨stRev, hstR⟩ := exists_valid_suffixTree TRev σ c hTRev_σ (by rw [hTRev_sz]; exact hσ)
  obtain ⟨hrmq_val, _, hrmq_sp, _⟩ := buildRMQ_spec stFwd.sa
  obtain ⟨hrmax_val, _, hrmax_sp, _⟩ := buildRMaxQ_spec stFwd.sa
  have hsa_sz : stFwd.sa.size = T.size := hstF.2.2.2.2.1
  rw [hsa_sz] at hrmq_sp hrmax_sp
  refine ⟨⟨T, TRev, stFwd, stRev, (buildRMQ stFwd.sa).val, (buildRMaxQ stFwd.sa).val⟩,
    rfl, hTRev_list, hstF, hstR, hrmq_val, hrmax_val, ?_⟩
  unfold TextIndex.wordSpace; dsimp only
  have hwsF := hstF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwsR := hstR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-! ## `PatternIndex`: Online `O(m log log m)` Preprocessing & `O(m)` Space -/

/-- Extracting the exact SA occurrence interval of `P` from index `0` of `matchingStats st P`. -/
theorem patInterval_of_matchingStats {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) (P : Array ℕ) :
    ValidPatInterval T P st.sa ((matchingStats st P).val.getD 0 none) := by
  intro hPpos
  obtain ⟨hsz, _, hms⟩ := matchingStats_spec hval P
  have hget : (matchingStats st P).val.getD 0 none =
      (matchingStats st P).val[0]'(by omega) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hget]
  have h0 := hms 0 hPpos
  have hsa : IsSuffixArray T.toList st.sa.toList := hval.2.2.2.1
  have hsa_sz : st.sa.size = T.size := hval.2.2.2.2.1
  have hocc_iff : ∀ r < T.size,
      IsOccurrence P.toList T.toList (st.sa.getD r 0) ↔
        P.toList.drop 0 <+: T.toList.drop (st.sa.getD r 0) := by
    intro r hr
    rw [List.drop_zero, isOccurrence_iff]
    refine ⟨fun h => h.2, fun hp => ⟨?_, hp⟩⟩
    have hlen := hp.length_le
    rw [List.length_drop, T.length_toList, P.length_toList] at hlen
    have hlt : st.sa.getD r 0 < T.size := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      have := hsa.getElem_lt (r := r) (by simp only [Array.length_toList, hsa_sz]; exact hr)
      rw [Array.getElem_toList] at this; exact this
    rw [P.length_toList, T.length_toList]; omega
  cases hres : (matchingStats st P).val[0]'(by omega) with
  | none =>
    rw [hres] at h0
    intro r hr
    rw [hocc_iff r hr]
    exact h0 r hr
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [hres] at h0
    obtain ⟨h1, h2, hiff⟩ := h0
    refine ⟨h1, h2, fun r hr => ?_⟩
    rw [hocc_iff r hr]
    exact hiff r hr

/-- Online `O((ε + 1) * m)`-space pattern index for Theorem 1 (`arXiv:2508.05124`). -/
structure PatternIndex (n σ : ℕ) where
  /-- Online pattern `P`. -/
  pat : Array ℕ
  /-- Reversed pattern `P^R`. -/
  patRev : Array ℕ
  /-- Edit length bound `ε`. -/
  maxEdit : ℕ
  /-- `O(1)` prefix-suffix query index for `P` (Theorem 4). -/
  psq : PrefixSuffixIndex ℕ
  /-- Contiguous SA interval of `P` in `SA(T)` (from `matchingStats stFwd P` at index `0`). -/
  patInterval : Option (ℕ × ℕ)
  /-- Forward pattern suffix-interval tree family `TREE(P)` + `{TREE_S(P) : 1 ≤ |S| ≤ ε}`. -/
  fwdTrees : PatternSuffixTrees n σ
  /-- Reverse pattern suffix-interval tree family `TREE(P^R)` + `{TREE_S(P^R)}`. -/
  revTrees : PatternSuffixTrees n σ

/-- Word space of `PatternIndex` (`O((ε + 1) * m)` words). -/
@[expose] def PatternIndex.wordSpace {n σ : ℕ} (pi : PatternIndex n σ) : ℕ :=
  pi.pat.size + pi.patRev.size + pi.psq.wordSpace + pi.fwdTrees.wordSpace +
    pi.revTrees.wordSpace + 8

/-- Semantic validity invariant of `PatternIndex n σ` relative to `(T, ti, P, ε)`. -/
@[expose] def PatternIndex.Valid {n σ : ℕ} (pi : PatternIndex n σ)
    (T : Array ℕ) (ti : TextIndex σ) (P : Array ℕ) (ε : ℕ) : Prop :=
  T.size = n ∧
  ti.Valid T ∧
  pi.pat = P ∧
  pi.patRev.toList = P.toList.reverse ∧
  pi.maxEdit = ε ∧
  pi.psq = (buildPrefixSuffix P.toList).val ∧
  ValidPatInterval T P ti.stFwd.sa pi.patInterval ∧
  pi.fwdTrees.Valid T ti.stFwd P ε ∧
  pi.revTrees.Valid ti.textRev ti.stRev pi.patRev ε ∧
  pi.wordSpace ≤ 212 * ε * P.size + 170 * P.size + 73

/-- **Las Vegas General-Alphabet Online Pattern Preprocessing** (`O(m log log m + ε * m)` expected
time, `O((ε + 1) * m)` space): for any valid `TextIndex`, any pattern `P` over `[0, σ)`, and any
edit length bound `ε`, preprocesses `P` and `P^R` using `b = Nat.log 2 σ + 1` bit-width words via
`SignatureSort` (`O(m log log m)` expected), `buildPrefixSuffix` (`O(m)`), `matchingStats`
(`O(m)`), `buildPatternTreesFromSALCP` (`O((ε + 1) * m)`), and FKS/`y`-fast-trie Las Vegas
hashing (`O((ε + 1) * m)` total expected draws & evaluations). -/
theorem buildPatternIndexGeneral_lasVegas_spec {σ : ℕ} {T : Array ℕ} {ti : TextIndex σ}
    (hti : ti.Valid T) (P : Array ℕ) (ε fuel : ℕ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ) :
    let b := Nat.log 2 σ + 1
    let revP := reverseCost P.toList
    let PRev := revP.val.toArray
    let psqRes := buildPrefixSuffix P.toList
    let msRes := matchingStats ti.stFwd P
    revP.cost + psqRes.cost + msRes.cost ≤ 99 * P.size + 23 ∧
    ValidPatInterval T P ti.stFwd.sa (msRes.val.getD 0 none) ∧
    (∑ seed : SeedGeneral P.size b, (buildPatternSALCPGeneral b P seed).cost) ≤
      (815 * P.size * sortLogLog P.size + 10246) * Fintype.card (SeedGeneral P.size b) ∧
    (∑ seed : SeedGeneral PRev.size b, (buildPatternSALCPGeneral b PRev seed).cost) ≤
      (815 * P.size * sortLogLog P.size + 10246) * Fintype.card (SeedGeneral PRev.size b) ∧
    (∀ seed : SeedGeneral P.size b,
      let salcp := (buildPatternSALCPGeneral b P seed).val
      let det := buildPatternTreesFromSALCP T.size σ ε ti.stFwd P salcp.1 salcp.2
      let edges := det.val.1
      let groupItems := det.val.2.1
      let Fp := carterWegmanFamily ((ε * P.size + 1 + 1) * (σ + 1))
      let Fy := carterWegmanFamily ((yFastBits T.size + 1) * (T.size + 1))
      det.cost ≤ 37 * ε * P.size + 93 * P.size + 15 ∧
      OracleComp.expectedCost (PerfectHashing.answer Fp) PerfectHashing.drawCost
        (PerfectHashing.build Fp fuel (edges.map Prod.fst)) ≤
        ((2 * ε * P.size + 4 : ℕ) : ℝ≥0∞) ∧
      OracleComp.expectedCost (PerfectHashing.answer Fp) PerfectHashing.evalCost
        (PerfectHashing.build Fp fuel (edges.map Prod.fst)) ≤
        ((4 * ε * P.size : ℕ) : ℝ≥0∞) ∧
      (∑ u : Fin groupItems.size,
        OracleComp.expectedCost (PerfectHashing.answer Fy) PerfectHashing.drawCost
          (PerfectHashing.build Fy fuel
            ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
        ((16 * ε * P.size + 12 * P.size + 4 : ℕ) : ℝ≥0∞) ∧
      (∑ u : Fin groupItems.size,
        OracleComp.expectedCost (PerfectHashing.answer Fy) PerfectHashing.evalCost
          (PerfectHashing.build Fy fuel
            ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
        ((24 * ε * P.size + 24 * P.size : ℕ) : ℝ≥0∞)) ∧
    (∀ seed : SeedGeneral PRev.size b,
      let salcp := (buildPatternSALCPGeneral b PRev seed).val
      let det := buildPatternTreesFromSALCP T.size σ ε ti.stRev PRev salcp.1 salcp.2
      let edges := det.val.1
      let groupItems := det.val.2.1
      let Fp := carterWegmanFamily ((ε * PRev.size + 1 + 1) * (σ + 1))
      let Fy := carterWegmanFamily ((yFastBits T.size + 1) * (T.size + 1))
      det.cost ≤ 37 * ε * P.size + 93 * P.size + 15 ∧
      OracleComp.expectedCost (PerfectHashing.answer Fp) PerfectHashing.drawCost
        (PerfectHashing.build Fp fuel (edges.map Prod.fst)) ≤
        ((2 * ε * P.size + 4 : ℕ) : ℝ≥0∞) ∧
      OracleComp.expectedCost (PerfectHashing.answer Fp) PerfectHashing.evalCost
        (PerfectHashing.build Fp fuel (edges.map Prod.fst)) ≤
        ((4 * ε * P.size : ℕ) : ℝ≥0∞) ∧
      (∑ u : Fin groupItems.size,
        OracleComp.expectedCost (PerfectHashing.answer Fy) PerfectHashing.drawCost
          (PerfectHashing.build Fy fuel
            ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
        ((16 * ε * P.size + 12 * P.size + 4 : ℕ) : ℝ≥0∞) ∧
      (∑ u : Fin groupItems.size,
        OracleComp.expectedCost (PerfectHashing.answer Fy) PerfectHashing.evalCost
          (PerfectHashing.build Fy fuel
            ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
        ((24 * ε * P.size + 24 * P.size : ℕ) : ℝ≥0∞)) := by
  obtain ⟨_, hTRev_list, hstF, hstR, _, _, _⟩ := hti
  have hTRev_sz : ti.textRev.size = T.size := by rw [← Array.length_toList, hTRev_list]; simp
  set b := Nat.log 2 σ + 1
  have hσ_b : σ < 2 ^ b := by
    by_cases hσ0 : σ = 0
    · subst hσ0; simp [b]
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) σ
  have hPb : ∀ i (hi : i < P.size), P[i]'hi < 2 ^ b := fun i hi => lt_trans (hPσ i hi) hσ_b
  obtain ⟨hrev_val, hrev_cost⟩ := reverseCost_spec P.toList
  set PRev : Array ℕ := (reverseCost P.toList).val.toArray
  have hPRev_list : PRev.toList = P.toList.reverse := by simp [PRev, hrev_val]
  have hPRev_sz : PRev.size = P.size := by rw [← Array.length_toList, hPRev_list]; simp
  have hPRev_σ : ∀ i (hi : i < PRev.size), PRev[i]'hi < σ := reverse_mem_lt hPσ hPRev_list
  have hPRev_b : ∀ i (hi : i < PRev.size), PRev[i]'hi < 2 ^ b :=
    fun i hi => lt_trans (hPRev_σ i hi) hσ_b
  obtain ⟨hpsq_cost, _, _⟩ := the_PSQ P.toList
  obtain ⟨_, hms_cost, _⟩ := matchingStats_spec hstF P
  have hpatInt := patInterval_of_matchingStats hstF P
  obtain ⟨hf_exp, hf_seed⟩ :=
    buildPatternTreesGeneral_lasVegas_spec (ε := ε) (b := b) P fuel rfl hstF hPσ hPb
  obtain ⟨hr_exp, hr_seed⟩ :=
    buildPatternTreesGeneral_lasVegas_spec (ε := ε) (b := b) PRev fuel hTRev_sz hstR hPRev_σ hPRev_b
  refine ⟨by simp only [Array.length_toList] at hrev_cost hpsq_cost; omega, hpatInt, hf_exp, ?_,
    fun seed => ?_, fun seed => ?_⟩
  · have hcard : (∑ seed : SeedGeneral PRev.size b, (buildPatternSALCPGeneral b PRev seed).cost) ≤
        (815 * P.size * sortLogLog P.size + 10246) * Fintype.card (SeedGeneral PRev.size b) := by
      rw [← hPRev_sz]; exact hr_exp
    exact hcard
  · obtain ⟨h1, h2, h3, _, h4, h5⟩ := hf_seed seed
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨h1, h2, h3, _, h4, h5⟩ := hr_seed seed
    exact ⟨by rw [← hPRev_sz]; exact h1, by rw [← hPRev_sz]; exact h2,
      by rw [← hPRev_sz]; exact h3, by rw [← hPRev_sz]; exact h4,
      by rw [← hPRev_sz]; exact h5⟩

/-- **Las Vegas Polynomial-Alphabet Online Pattern Preprocessing** (`O((cP + ε) * m)` expected
time, `O((ε + 1) * m)` space) when `σ ≤ (max P.size 2)^cP`. -/
theorem buildPatternIndexPoly_lasVegas_spec {σ : ℕ} {T : Array ℕ} {ti : TextIndex σ}
    (hti : ti.Valid T) (P : Array ℕ) (ε cP fuel : ℕ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hσP : σ ≤ (max P.size 2) ^ cP) :
    let revP := reverseCost P.toList
    let PRev := revP.val.toArray
    let psqRes := buildPrefixSuffix P.toList
    let msRes := matchingStats ti.stFwd P
    let salcpF := buildPatternSALCPPoly cP P
    let detF := buildPatternTreesFromSALCP T.size σ ε ti.stFwd P salcpF.val.1 salcpF.val.2
    let salcpR := buildPatternSALCPPoly cP PRev
    let detR := buildPatternTreesFromSALCP T.size σ ε ti.stRev PRev salcpR.val.1 salcpR.val.2
    revP.cost + psqRes.cost + msRes.cost + salcpF.cost + detF.cost + salcpR.cost + detR.cost ≤
      (28 * cP + 74 * ε + 1021) * P.size + 32 * cP + 20091 ∧
    ValidPatInterval T P ti.stFwd.sa (msRes.val.getD 0 none) := by
  obtain ⟨_, hTRev_list, hstF, hstR, _, _, _⟩ := hti
  have hTRev_sz : ti.textRev.size = T.size := by rw [← Array.length_toList, hTRev_list]; simp
  obtain ⟨hrev_val, hrev_cost⟩ := reverseCost_spec P.toList
  set PRev : Array ℕ := (reverseCost P.toList).val.toArray
  have hPRev_list : PRev.toList = P.toList.reverse := by simp [PRev, hrev_val]
  have hPRev_sz : PRev.size = P.size := by rw [← Array.length_toList, hPRev_list]; simp
  have hPRev_σ : ∀ i (hi : i < PRev.size), PRev[i]'hi < σ := reverse_mem_lt hPσ hPRev_list
  have hσR : σ ≤ (max PRev.size 2) ^ cP := by rw [hPRev_sz]; exact hσP
  obtain ⟨hpsq_cost, _, _⟩ := the_PSQ P.toList
  obtain ⟨_, hms_cost, _⟩ := matchingStats_spec hstF P
  have hpatInt := patInterval_of_matchingStats hstF P
  have hf := (buildPatternTreesPoly_lasVegas_spec (ε := ε) (c := cP) P fuel rfl hstF hPσ hσP).1
  have hr := (buildPatternTreesPoly_lasVegas_spec (ε := ε) (c := cP) PRev fuel
    hTRev_sz hstR hPRev_σ hσR).1
  have hr' : (buildPatternSALCPPoly cP PRev).cost +
      (buildPatternTreesFromSALCP T.size σ ε ti.stRev PRev (buildPatternSALCPPoly cP PRev).val.1
        (buildPatternSALCPPoly cP PRev).val.2).cost ≤
      (14 * cP + 37 * ε + 461) * P.size + 16 * cP + 10034 := by
    rw [← hPRev_sz]; exact hr
  refine ⟨?_, hpatInt⟩
  simp only [Array.length_toList] at hrev_cost hpsq_cost
  have heq : (28 * cP + 74 * ε + 1021) * P.size =
      (14 * cP + 37 * ε + 461) * P.size + (14 * cP + 37 * ε + 461) * P.size + 99 * P.size := by
    ring
  dsimp only [PRev] at hr' ⊢
  omega

/-- Unconditional existence of a valid `O((ε + 1) * m)`-word `PatternIndex` for any valid
`TextIndex`, any pattern `P` over `[0, σ)`, and any `ε`. -/
theorem exists_valid_patternIndex {σ : ℕ} {T : Array ℕ} {ti : TextIndex σ}
    (hti : ti.Valid T) (P : Array ℕ) (ε : ℕ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ) :
    ∃ pi : PatternIndex T.size σ, pi.Valid T ti P ε := by
  have hTRev_list := hti.2.1
  have hstF := hti.2.2.1
  have hstR := hti.2.2.2.1
  have hTRev_sz : ti.textRev.size = T.size := by rw [← Array.length_toList, hTRev_list]; simp
  set PRev : Array ℕ := P.toList.reverse.toArray
  have hPRev_list : PRev.toList = P.toList.reverse := by simp [PRev]
  have hPRev_sz : PRev.size = P.size := by rw [← Array.length_toList, hPRev_list]; simp
  have hPRev_σ : ∀ i (hi : i < PRev.size), PRev[i]'hi < σ := reverse_mem_lt hPσ hPRev_list
  obtain ⟨_, hpsq_sp, _⟩ := the_PSQ P.toList
  have hpatInt := patInterval_of_matchingStats hstF P
  obtain ⟨fwdT, hfwdT⟩ := exists_valid_patternSuffixTrees (ε := ε) P rfl hstF hPσ
  obtain ⟨revT, hrevT⟩ := exists_valid_patternSuffixTrees (ε := ε) PRev hTRev_sz hstR hPRev_σ
  refine ⟨⟨P, PRev, ε, (buildPrefixSuffix P.toList).val,
      (matchingStats ti.stFwd P).val.getD 0 none, fwdT, revT⟩,
    rfl, hti, rfl, hPRev_list, rfl, rfl, hpatInt, hfwdT, hrevT, ?_⟩
  unfold PatternIndex.wordSpace; dsimp only
  have hwsF := hfwdT.2.2.2.2.2.2.2.2.1
  have hwsR := hrevT.2.2.2.2.2.2.2.2.1
  rw [hPRev_sz] at hwsR
  simp only [Array.length_toList] at hpsq_sp
  have heq : 212 * ε * P.size = 106 * ε * P.size + 106 * ε * P.size := by ring
  omega

/-! ## Worst-Case `O(log log n + ε^2 + Occ)` Reporting (`reportTextIndex`) -/

/-- Report all occurrences of the loaded pattern `P` in `T` (`active = none`) or `e.apply T`
(`active = some e`) in `O(log log n + ε^2 + Occ)` worst-case steps. -/
def reportTextIndex {n σ : ℕ} (ti : TextIndex σ) (pi : PatternIndex n σ)
    (active : Option (EditOp ℕ)) : CostM (List ℕ) :=
  match active with
  | none =>
    reportOriginalCore ti.text.size pi.pat.size ti.stFwd.sa pi.patInterval
  | some e =>
    let L := e.leftEnd
    let R := e.rightStart
    let S := e.midStr
    (pi.revTrees.queryLongestSuffix ti.stRev.isa [] (ti.text.size - L)).bind fun a =>
      (pi.fwdTrees.queryLongestSuffix ti.stFwd.isa [] R).bind fun b =>
        (pi.fwdTrees.queryLongestSuffix ti.stFwd.isa S R).bind fun b5 =>
          (reportTypes1to6 ti.text.size pi.pat ti.stFwd.sa ti.rmq ti.rmaxq
            pi.patInterval pi.psq L R S a b b5).bind fun out =>
            CostM.charge 4 out

/-- Exactness and `O(log log n + ε^2 + Occ)` worst-case step bound for `reportTextIndex`. -/
theorem reportTextIndex_spec {n σ ε : ℕ} {ti : TextIndex σ} {pi : PatternIndex n σ}
    {T P : Array ℕ} (hval : pi.Valid T ti P ε) (active : Option (EditOp ℕ))
    (hact : ∀ e, active = some e → e.Valid T.size ε) :
    let T' := match active with | none => T.toList | some e => e.apply T.toList
    let res := reportTextIndex ti pi active
    ReportsOccurrences P.toList T' res.val ∧
    res.cost ≤ 42 * (Nat.log 2 (yFastBits n) + 1) +
      64 * occCount P.toList T' + 13 * ε * ε + 31 * ε + 274 := by
  obtain ⟨hTn, hti, hpat, hpatRev, _, hpsq, hpatInt, hfwdT, hrevT, _⟩ := hval
  obtain ⟨hT, hTRev, hstF, _, hrmq, hrmax, _⟩ := hti
  have hsa : IsSuffixArray T.toList ti.stFwd.sa.toList := hstF.2.2.2.1
  cases active with
  | none =>
    unfold reportTextIndex; dsimp only
    rw [hT, hpat]
    obtain ⟨hrep, hcost⟩ := reportOriginalCore_spec hsa hpatInt
    exact ⟨hrep, by omega⟩
  | some e =>
    have hev : e.Valid T.size ε := hact e rfl
    have hLR : e.leftEnd ≤ e.rightStart := EditOp.leftEnd_le_rightStart hev
    have hRn : e.rightStart ≤ T.size := EditOp.rightStart_le_len hev
    have hSlen : e.midStr.length ≤ ε := EditOp.midStr_length_le hev
    unfold reportTextIndex; dsimp only
    rw [hT, hpat]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    obtain ⟨ha_v, ha_c⟩ := PatternSuffixTrees.queryLongestSuffix_spec hrevT (S := [])
      (Nat.zero_le ε) (T.size - e.leftEnd)
    obtain ⟨hb_v, hb_c⟩ :=
      PatternSuffixTrees.queryLongestSuffix_spec hfwdT (S := []) (Nat.zero_le ε) e.rightStart
    obtain ⟨hb5_v, hb5_c⟩ :=
      PatternSuffixTrees.queryLongestSuffix_spec hfwdT (S := e.midStr) hSlen e.rightStart
    have ha_eq : (pi.revTrees.queryLongestSuffix ti.stRev.isa [] (T.size - e.leftEnd)).val =
        longestPrefixEndingAt P.toList (T.toList.take e.leftEnd) := by
      rw [ha_v, List.nil_append, hpatRev, hTRev, ← T.length_toList,
        ← longestPrefixEndingAt_take_eq_reverse_drop P.toList T.toList
          (by rw [T.length_toList]; omega)]
    have hb_eq : (pi.fwdTrees.queryLongestSuffix ti.stFwd.isa [] e.rightStart).val =
        longestSuffixStartingAt P.toList (T.toList.drop e.rightStart) := by
      simpa only [List.nil_append] using hb_v
    obtain ⟨hrep, hrep_c⟩ := reportTypes1to6_spec hsa hrmq hrmax hpatInt hpsq hLR hRn
      ha_eq hb_eq hb5_v
    refine ⟨hrep, ?_⟩
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at ha_c hb_c
    have hsq : e.midStr.length * e.midStr.length ≤ ε * ε := Nat.mul_le_mul hSlen hSlen
    have h13 : 4 * e.midStr.length * e.midStr.length + 9 * e.midStr.length * e.midStr.length ≤
        13 * ε * ε := by
      have e1 : 4 * e.midStr.length * e.midStr.length + 9 * e.midStr.length * e.midStr.length =
          13 * (e.midStr.length * e.midStr.length) := by ring
      have e2 : 13 * ε * ε = 13 * (ε * ε) := by ring
      rw [e1, e2]; exact Nat.mul_le_mul_left 13 hsq
    rw [EditOp.apply_eq_append]
    omega

/-! ## Theorem 1 (`the:dynamic`): `StateTransitionImpl` & Resource Bound -/

/-- Concrete state of the ephemeral-edit text index: the static `O(n)`-space `TextIndex`, the
currently loaded online `O((ε + 1) * m)`-space `PatternIndex` (if any), and the optional active
ephemeral edit. -/
structure TextIndexingState (n σ : ℕ) where
  /-- Static `O(n)`-space preprocessed text index. -/
  textIdx : TextIndex σ
  /-- Online `O((ε + 1) * m)`-space index for the currently loaded pattern `(P, ε)`. -/
  patIdx : Option (PatternIndex n σ)
  /-- Currently active ephemeral edit `e`, or `none` when at `T`. -/
  activeEdit : Option (EditOp ℕ)

/-- Step-counted concrete execution relation for `ephemeralIndexingSpec T σ`.
`steps` counts worst-case query/update RAM steps (`1` for `applyEdit`/`revert`, `O(log log n +
ε^2 + Occ)` for `report`, and `0` for `loadPattern`, whose full Las Vegas `O(m log log m + ε * m)`
expected preprocessing time is separately certified by `buildPatternIndexGeneral_lasVegas_spec`
inside `the_dynamic`). -/
@[expose] def textIndexingExec (T : List ℕ) (σ : ℕ) :
    Execution (ephemeralIndexingSpec T σ) (TextIndexingState T.length σ) ℕ :=
  fun c o a c' steps =>
    match o with
    | .loadPattern P ε =>
      ∃ pi : PatternIndex T.length σ,
        pi.Valid c.textIdx.text c.textIdx P.toArray ε ∧
        c' = ⟨c.textIdx, some pi, none⟩ ∧ a = () ∧ steps = 0
    | .applyEdit e =>
      c' = ⟨c.textIdx, c.patIdx, some e⟩ ∧ a = () ∧ steps = 1
    | .report =>
      c' = c ∧
      match c.patIdx with
      | none => a = [] ∧ steps = 1
      | some pi =>
        a = (reportTextIndex c.textIdx pi c.activeEdit).val ∧
        steps = (reportTextIndex c.textIdx pi c.activeEdit).cost
    | .revert =>
      c' = ⟨c.textIdx, c.patIdx, none⟩ ∧ a = () ∧ steps = 1

/-- Representation invariant linking abstract `TextIndexState` to `TextIndexingState T.size σ`. -/
def textIndexingRep (T : Array ℕ) (σ : ℕ) :
    TextIndexState → TextIndexingState T.size σ → Prop
  | ⟨none, none⟩, c => c.textIdx.Valid T ∧ c.patIdx = none ∧ c.activeEdit = none
  | ⟨some (P, ε), none⟩, c =>
    c.textIdx.Valid T ∧ c.activeEdit = none ∧
    ∃ pi : PatternIndex T.size σ, c.patIdx = some pi ∧ pi.Valid T c.textIdx P.toArray ε
  | ⟨some (P, ε), some e⟩, c =>
    c.textIdx.Valid T ∧ c.activeEdit = some e ∧ e.Valid T.size ε ∧
    ∃ pi : PatternIndex T.size σ, c.patIdx = some pi ∧ pi.Valid T c.textIdx P.toArray ε
  | ⟨none, some _⟩, _ => False

/-- Per-operation worst-case query/update step budget for Theorem 1: `1` step for `applyEdit` and
`revert`, `42 * (Nat.log 2 (yFastBits n) + 1) + 64 * Occ + 13 * ε^2 + 31 * ε + 274` steps for
`report` (`O(log log n + Occ)` for constant `ε`), and `0` query-step charge on `loadPattern`
(whose Las Vegas `O(m log log m + ε * m)` expected preprocessing cost is proved in
`buildPatternIndexGeneral_lasVegas_spec` and bundled in `the_dynamic`). -/
@[expose] def textIndexingQueryCharge (T : List ℕ) : TextIndexState → TextIndexOp → ℕ
  | _, .loadPattern _ _ => 0
  | _, .applyEdit _ => 1
  | ⟨none, _⟩, .report => 1
  | ⟨some (P, ε), none⟩, .report =>
    42 * (Nat.log 2 (yFastBits T.length) + 1) + 64 * occCount P T + 13 * ε * ε + 31 * ε + 274
  | ⟨some (P, ε), some e⟩, .report =>
    42 * (Nat.log 2 (yFastBits T.length) + 1) + 64 * occCount P (e.apply T) +
      13 * ε * ε + 31 * ε + 274
  | _, .revert => 1

/-- Concrete `StateTransitionImpl` certifying functional soundness of `textIndexingExec`. -/
def textIndexingImpl (T : Array ℕ) (σ : ℕ) :
    StateTransitionImpl (ephemeralIndexingSpec T.toList σ)
      (textIndexingExec T.toList σ) where
  rep := textIndexingRep T σ
  total := by
    intro s c o hrep hval
    cases o with
    | loadPattern P ε =>
      rcases hval with ⟨hact_none, _, hPσ⟩
      have hti : c.textIdx.Valid T := by
        rcases s with ⟨patOpt, actOpt⟩
        cases actOpt with
        | none =>
          cases patOpt with
          | none => exact hrep.1
          | some pe => rcases pe with ⟨P0, ε0⟩; exact hrep.1
        | some _ => cases hact_none
      have hParr : ∀ i (hi : i < P.toArray.size), P.toArray[i]'hi < σ := fun i hi =>
        hPσ _ (Array.getElem_mem_toList hi)
      obtain ⟨pi, hpi⟩ := exists_valid_patternIndex hti P.toArray ε hParr
      refine ⟨(), ⟨c.textIdx, some pi, none⟩, 0, pi, ?_, rfl, rfl, rfl⟩
      rw [hti.1]; exact hpi
    | applyEdit e =>
      exact ⟨(), ⟨c.textIdx, c.patIdx, some e⟩, 1, rfl, rfl, rfl⟩
    | report =>
      cases hpi : c.patIdx with
      | none => exact ⟨[], c, 1, rfl, by rw [hpi]; exact ⟨rfl, rfl⟩⟩
      | some pi =>
        exact ⟨(reportTextIndex c.textIdx pi c.activeEdit).val, c,
          (reportTextIndex c.textIdx pi c.activeEdit).cost, rfl, by rw [hpi]; exact ⟨rfl, rfl⟩⟩
    | revert =>
      exact ⟨(), ⟨c.textIdx, c.patIdx, none⟩, 1, rfl, rfl, rfl⟩
  correct := by
    intro s c o a c' steps hrep hval hexec
    cases o with
    | loadPattern P ε =>
      rcases hval with ⟨hact_none, _, _⟩
      have hti : c.textIdx.Valid T := by
        rcases s with ⟨patOpt, actOpt⟩
        cases actOpt with
        | none =>
          cases patOpt with
          | none => exact hrep.1
          | some pe => rcases pe with ⟨P0, ε0⟩; exact hrep.1
        | some _ => cases hact_none
      rcases hexec with ⟨pi, hpi, rfl, rfl, _⟩
      rw [hti.1] at hpi
      exact ⟨⟨some (P, ε), none⟩, ⟨rfl, rfl⟩, hti, rfl, pi, rfl, hpi⟩
    | applyEdit e =>
      rcases hval with ⟨hact_none, P, ε, hpat, hev, _⟩
      rcases s with ⟨patOpt, actOpt⟩
      dsimp only at hact_none hpat
      subst hact_none; subst hpat
      rcases hrep with ⟨hti, _, pi, hpi_eq, hpi_val⟩
      rcases hexec with ⟨rfl, rfl, _⟩
      exact ⟨⟨some (P, ε), some e⟩, ⟨rfl, rfl⟩, hti, rfl, by simpa using hev, pi, hpi_eq, hpi_val⟩
    | report =>
      rcases hexec with ⟨rfl, hres⟩
      rcases s with ⟨patOpt, actOpt⟩
      cases patOpt with
      | none => exact absurd hval (not_valid_ephemeralIndexingSpec_none_report _ _ _)
      | some pe =>
        rcases pe with ⟨P, ε⟩
        cases actOpt with
        | none =>
          rcases hrep with ⟨hti, hact, pi, hpi_eq, hpi_val⟩
          rw [hpi_eq] at hres
          rcases hres with ⟨rfl, _⟩
          have hspec := reportTextIndex_spec hpi_val none (fun _ h => by cases h)
          rw [hact]
          exact ⟨⟨some (P, ε), none⟩, ⟨rfl, by simpa using hspec.1⟩, hti, hact, pi, hpi_eq, hpi_val⟩
        | some e =>
          rcases hrep with ⟨hti, hact, hev, pi, hpi_eq, hpi_val⟩
          rw [hpi_eq] at hres
          rcases hres with ⟨rfl, _⟩
          have hspec := reportTextIndex_spec hpi_val (some e) (fun e' h => Option.some.inj h ▸ hev)
          rw [hact]
          exact ⟨⟨some (P, ε), some e⟩, ⟨rfl, by simpa using hspec.1⟩, hti, hact, hev, pi, hpi_eq,
            hpi_val⟩
    | revert =>
      rcases hexec with ⟨rfl, rfl, _⟩
      rcases s with ⟨patOpt, actOpt⟩
      cases actOpt with
      | none => exact absurd hval (not_valid_ephemeralIndexingSpec_none_revert _ _ _)
      | some e =>
        cases patOpt with
        | none => cases hrep
        | some pe =>
          rcases pe with ⟨P, ε⟩
          rcases hrep with ⟨hti, _, _, pi, hpi_eq, hpi_val⟩
          exact ⟨⟨some (P, ε), none⟩, ⟨rfl, rfl⟩, hti, rfl, pi, hpi_eq, hpi_val⟩

/-- **Theorem 1 (`the:dynamic`, `arXiv:2508.05124`)**: Given a text `T` of length `n` over an
integer alphabet `[0, σ)` with `σ ≤ (max n 2)^c`:
1. Las Vegas preprocessing builds a valid `O(n)`-space (`≤ 187 * n + 416`-word) `TextIndex` in
   `O((c + 1) * n)` expected time (`buildTextIndex_lasVegas_spec`);
2. For any pattern `P` of length `m` over `[0, σ)` and any edit bound `ε ≥ 1` given online, Las
   Vegas preprocessing builds a valid `O((ε + 1) * m)`-space (`≤ 212 * ε * m + 170 * m + 73`-word)
   `PatternIndex` in `O(m log log m + ε * m)` expected time (`O(m log log m)` time and `O(m)`
   space for constant `ε`);
3. There exists a valid initial state `init : TextIndexingState T.toList.length σ` of
   `textIndexingImpl T σ` whose `StateTransitionImpl` satisfies `Bound` against
   `textIndexingQueryCharge`: worst-case `O(1)` (`≤ 1`) `applyEdit`/`revert` and worst-case
   `O(log log n + ε^2 + Occ)` (`O(log log n + Occ)` for constant `ε`) `report`. -/
theorem the_dynamic (T : Array ℕ) (σ c fuel : ℕ)
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hσ : σ ≤ (max T.size 2) ^ c) :
    -- (1) Las Vegas `O((c + 1) * n)` expected-time, `O(n)`-space text preprocessing:
    (let revRes := reverseCost T.toList
     let TRev := revRes.val.toArray
     let detFwd := buildSTDet T σ c
     let detRev := buildSTDet TRev σ c
     let saFwd := detFwd.val.1
     let rmqRes := buildRMQ saFwd
     let rmaxRes := buildRMaxQ saFwd
     let F := carterWegmanFamily ((2 * T.size + 3 + 1) * (σ + 2))
     let keysFwd := detFwd.val.2.2.2.2.2.map Prod.fst
     let keysRev := detRev.val.2.2.2.2.2.map Prod.fst
     revRes.cost + detFwd.cost + detRev.cost + rmqRes.cost + rmaxRes.cost ≤
       (28 * c + 1742) * T.size + 24 * c + 22737 ∧
     OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
       (PerfectHashing.build F fuel keysFwd) ≤ 2 * ((2 * T.size + 3 : ℕ) : ℝ≥0∞) ∧
     OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
       (PerfectHashing.build F fuel keysFwd) ≤ 4 * ((2 * T.size + 2 : ℕ) : ℝ≥0∞) ∧
     OracleComp.evalWith (PerfectHashing.answer F)
       (PerfectHashing.build F fuel keysFwd) none ≤
       ((2 * T.size + 3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
     ∃ _hsz : TRev.size = T.size,
       let FRev := carterWegmanFamily ((2 * TRev.size + 3 + 1) * (σ + 2))
       OracleComp.expectedCost (PerfectHashing.answer FRev) PerfectHashing.drawCost
         (PerfectHashing.build FRev fuel keysRev) ≤ 2 * ((2 * T.size + 3 : ℕ) : ℝ≥0∞) ∧
       OracleComp.expectedCost (PerfectHashing.answer FRev) PerfectHashing.evalCost
         (PerfectHashing.build FRev fuel keysRev) ≤ 4 * ((2 * T.size + 2 : ℕ) : ℝ≥0∞) ∧
       OracleComp.evalWith (PerfectHashing.answer FRev)
         (PerfectHashing.build FRev fuel keysRev) none ≤
         ((2 * T.size + 3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
       ∀ Dfwd Drev,
         some Dfwd ∈ (OracleComp.evalWith (PerfectHashing.answer F)
           (PerfectHashing.build F fuel keysFwd)).support →
         some Drev ∈ (OracleComp.evalWith (PerfectHashing.answer FRev)
           (PerfectHashing.build FRev fuel keysRev)).support →
         let matFwd := materializeFKSDict Dfwd detFwd.val.2.2.2.2.2
         let matRev := materializeFKSDict Drev detRev.val.2.2.2.2.2
         let stFwd : SuffixTree :=
           ⟨T, σ, detFwd.val.1, detFwd.val.2.1, detFwd.val.2.2.1, detFwd.val.2.2.2.1,
             2 * T.size + 3, detFwd.val.2.2.2.2.1, matFwd.val⟩
         let stRev : SuffixTree :=
           ⟨TRev, σ, detRev.val.1, detRev.val.2.1, detRev.val.2.2.1, detRev.val.2.2.2.1,
             2 * TRev.size + 3, detRev.val.2.2.2.2.1, matRev.val⟩
         let ti : TextIndex σ := ⟨T, TRev, stFwd, stRev, rmqRes.val, rmaxRes.val⟩
         ti.Valid T ∧ matFwd.cost + matRev.cost ≤ 72 * T.size + 100) ∧
    -- (2) Online `O(m log log m + ε * m)` expected-time, `O((ε + 1) * m)`-space pattern index:
    (∀ (ti : TextIndex σ), ti.Valid T →
      ∀ (P : Array ℕ) (ε : ℕ), (∀ i (hi : i < P.size), P[i]'hi < σ) →
        (let b := Nat.log 2 σ + 1
         let revP := reverseCost P.toList
         let PRev := revP.val.toArray
         let psqRes := buildPrefixSuffix P.toList
         let msRes := matchingStats ti.stFwd P
         revP.cost + psqRes.cost + msRes.cost ≤ 99 * P.size + 23 ∧
         (∑ seed : SeedGeneral P.size b, (buildPatternSALCPGeneral b P seed).cost) ≤
           (815 * P.size * sortLogLog P.size + 10246) * Fintype.card (SeedGeneral P.size b) ∧
         (∑ seed : SeedGeneral PRev.size b, (buildPatternSALCPGeneral b PRev seed).cost) ≤
           (815 * P.size * sortLogLog P.size + 10246) * Fintype.card (SeedGeneral PRev.size b)) ∧
        ∃ pi : PatternIndex T.size σ, pi.Valid T ti P ε) ∧
    -- (3) Valid initial `TextIndexingState` and `O(1)` edit/revert + `O(log log n + ε^2 + Occ)`
    --     worst-case query bound via `StateTransitionImpl` + `Bound`:
    (∃ init : TextIndexingState T.toList.length σ,
      (textIndexingImpl T σ).rep ⟨none, none⟩ init ∧
      init.textIdx.wordSpace ≤ 187 * T.size + 416) ∧
    Bound (textIndexingImpl T σ) id (textIndexingQueryCharge T.toList) := by
  refine ⟨buildTextIndex_lasVegas_spec T σ c fuel hTσ hσ, fun ti hti P ε hPσ => ?_, ?_, ?_⟩
  · obtain ⟨h1, _, h2, h3, _, _⟩ := buildPatternIndexGeneral_lasVegas_spec hti P ε fuel hPσ
    exact ⟨⟨h1, h2, h3⟩, exists_valid_patternIndex hti P ε hPσ⟩
  · obtain ⟨ti, hti⟩ := exists_valid_textIndex T σ c hTσ hσ
    exact ⟨⟨ti, none, none⟩, ⟨hti, rfl, rfl⟩, hti.2.2.2.2.2.2⟩
  · intro s c_st o a c' steps hrep _ hexec
    cases o with
    | loadPattern P ε =>
      rcases hexec with ⟨_, _, _, _, rfl⟩
      simp [textIndexingQueryCharge]
    | applyEdit e =>
      rcases hexec with ⟨_, _, rfl⟩
      simp [textIndexingQueryCharge]
    | report =>
      rcases hexec with ⟨_, hres⟩
      rcases s with ⟨patOpt, actOpt⟩
      cases patOpt with
      | none =>
        cases actOpt with
        | none =>
          rcases hrep with ⟨_, hpi, _⟩
          rw [hpi] at hres
          rcases hres with ⟨_, rfl⟩
          simp [textIndexingQueryCharge]
        | some _ => cases hrep
      | some pe =>
        rcases pe with ⟨P, ε⟩
        cases actOpt with
        | none =>
          rcases hrep with ⟨_, hact, pi, hpi_eq, hpi_val⟩
          rw [hpi_eq] at hres
          rcases hres with ⟨_, rfl⟩
          have hc := (reportTextIndex_spec hpi_val none (fun _ h => by cases h)).2
          rw [hact]
          simpa only [id, textIndexingQueryCharge, Array.length_toList] using hc
        | some e =>
          rcases hrep with ⟨_, hact, hev, pi, hpi_eq, hpi_val⟩
          rw [hpi_eq] at hres
          rcases hres with ⟨_, rfl⟩
          have hc :=
            (reportTextIndex_spec hpi_val (some e) (fun e' h => Option.some.inj h ▸ hev)).2
          rw [hact]
          simpa only [id, textIndexingQueryCharge, Array.length_toList] using hc
    | revert =>
      rcases hexec with ⟨_, _, rfl⟩
      simp [textIndexingQueryCharge]

end Papers.arxiv_2508_05124
