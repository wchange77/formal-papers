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

public import Papers.arxiv_2508_05124.LaminarIntervals
public import CslibFrontier.Algorithms.Lean.AhoCorasick.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Linear-Size String Matching Automaton (`SMA`) via Crochemore–Rytter + FKS Hashing

Formalizes the Section 4.3 `O(|P|)`-space, `O(|P|)`-expected-time String Matching Automaton
`SMA(P^R)` over an integer alphabet `[0, σ)` (Crochemore & Rytter 2003, Lemma 7.3; Pissis
`arXiv:2508.05124`, Section 4.3), bridged 1:1 to `Cslib.Algorithms.Lean.AhoCorasick`:

* `buildFailArray`: deterministic KMP failure array in `≤ 7 * m + 4` steps (telescoping potential).
* `buildSMALists`: computes all non-zero transitions `(q, c) ↦ r` in deterministic `O(m)` steps
  independent of `σ` by filtering `L[fail[q]]`.
* `sma_total_transitions_le`: Crochemore–Rytter bound proving the total number of non-zero
  transitions of `SMA(X)` is `≤ 2 * m` (at most `m` forward edges and at most `m` backward edges
  injecting via `(q, c, r) ↦ q + 1 - r ∈ {1, ..., m}` with `r - 1 = lcpLen (X.drop k) X`).
* `SMAIndex`: stores the `≤ 2 * m` non-zero transitions in a single `O(m)`-word `FKSDict`, built
  in `O(m)` Las Vegas expected time, and evaluates `longestSuffixStartingAt P (S ++ T.drop R)`
  from `q_0 = longestSuffixStartingAt P (T.drop R)` in worst-case `O(|S|)` steps.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib
open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure.Dictionary
open scoped ENNReal

/-! ## Bridge to `Cslib.Algorithms.Lean.AhoCorasick` for a Single Pattern `X` -/

/-- Exact transition function `δ(q, c)` of the single-pattern string matching automaton for `X`,
defined directly via `Cslib.Algorithms.Lean.AhoCorasick.nextMove [X]`. -/
@[expose] def smaStep (X : List ℕ) (q c : ℕ) : ℕ :=
  (nextMove [X] (X.take q) c).length

theorem smaStep_eq_nextMove_length (X : List ℕ) (q c : ℕ) :
    smaStep X q c = (nextMove [X] (X.take q) c).length := rfl

private theorem isNode_singleton_iff (X u : List ℕ) : IsNode [X] u ↔ u <+: X := by
  simp only [IsNode, List.mem_singleton, exists_eq_left]
  exact ⟨fun h => h.elim (fun heq => heq ▸ List.nil_prefix) id, Or.inr⟩

private theorem isNode_singleton_eq_take {X u : List ℕ} (h : IsNode [X] u) :
    u = X.take u.length ∧ u.length ≤ X.length := by
  have hp : u <+: X := (isNode_singleton_iff X u).mp h
  refine ⟨?_, hp.length_le⟩
  obtain ⟨r, hr⟩ := hp
  rw [← hr, List.take_left]

private theorem longestNodeSuffix_singleton_eq (X w : List ℕ) :
    longestNodeSuffix [X] w = X.take (longestPrefixEndingAt X w) := by
  symm
  refine eq_longestNodeSuffix (take_longestPrefixEndingAt_isSuffix X w)
    (isNode_take (List.mem_singleton_self X) _) fun v hv hvn => ?_
  obtain ⟨hv_eq, hle⟩ := isNode_singleton_eq_take hvn
  rw [hv_eq] at hv
  rw [List.length_take, Nat.min_eq_left (longestPrefixEndingAt_le_length X w)]
  exact le_longestPrefixEndingAt hle hv

private theorem length_longestNodeSuffix_singleton (X w : List ℕ) :
    (longestNodeSuffix [X] w).length = longestPrefixEndingAt X w := by
  rw [longestNodeSuffix_singleton_eq, List.length_take]
  exact Nat.min_eq_left (longestPrefixEndingAt_le_length X w)

private theorem nextMove_singleton_eq_take (X : List ℕ) (q c : ℕ) :
    nextMove [X] (X.take q) c = X.take (smaStep X q c) := by
  have hnode : IsNode [X] (nextMove [X] (X.take q) c) := by
    rw [nextMove_eq_longestNodeSuffix]; exact isNode_longestNodeSuffix _ _
  exact (isNode_singleton_eq_take hnode).1

private theorem smaStep_le_len (X : List ℕ) (q c : ℕ) : smaStep X q c ≤ X.length := by
  have hnode : IsNode [X] (nextMove [X] (X.take q) c) := by
    rw [nextMove_eq_longestNodeSuffix]; exact isNode_longestNodeSuffix _ _
  exact (isNode_singleton_eq_take hnode).2

private theorem smaStep_le_succ (X : List ℕ) {q : ℕ} (hq : q ≤ X.length) (c : ℕ) :
    smaStep X q c ≤ q + 1 := by
  unfold smaStep
  rw [nextMove_eq_longestNodeSuffix]
  have hsuf := (longestNodeSuffix_suffix [X] (X.take q ++ [c])).length_le
  rw [List.length_append, List.length_singleton, List.length_take, Nat.min_eq_left hq] at hsuf
  exact hsuf

private theorem isNode_take_append_singleton_iff (X : List ℕ) {q : ℕ} (hq : q ≤ X.length) (c : ℕ) :
    IsNode [X] (X.take q ++ [c]) ↔ ∃ hlt : q < X.length, X[q]'hlt = c := by
  rw [isNode_singleton_iff]
  constructor
  · intro hp
    have hlen := hp.length_le
    rw [List.length_append, List.length_singleton, List.length_take, Nat.min_eq_left hq] at hlen
    have hlt : q < X.length := by omega
    refine ⟨hlt, ?_⟩
    obtain ⟨r, hr⟩ := hp
    have hget := congrArg (·[q]?) hr
    rw [List.getElem?_eq_getElem hlt,
      List.getElem?_append_left (by rw [List.length_append, List.length_take,
        List.length_singleton, Nat.min_eq_left hq]; omega),
      List.getElem?_append_right (by rw [List.length_take, Nat.min_eq_left hq])] at hget
    simp only [List.length_take, Nat.min_eq_left hq, Nat.sub_self, List.getElem?_cons_zero] at hget
    exact (Option.some.inj hget).symm
  · rintro ⟨hlt, rfl⟩
    rw [← List.take_succ_eq_append_getElem hlt]
    exact List.take_prefix (q + 1) X

private theorem smaStep_eq_succ_of_match (X : List ℕ) {q : ℕ} (hlt : q < X.length) :
    smaStep X q (X[q]'hlt) = q + 1 := by
  unfold smaStep
  rw [nextMove_of_isNode ((isNode_take_append_singleton_iff X (le_of_lt hlt) _).mpr ⟨hlt, rfl⟩),
    List.length_append, List.length_singleton, List.length_take, Nat.min_eq_left (le_of_lt hlt)]

private theorem smaStep_eq_zero_of_zero_ne (X : List ℕ) {c : ℕ}
    (hne : ∀ hlt : 0 < X.length, X[0]'hlt ≠ c) : smaStep X 0 c = 0 := by
  unfold smaStep
  have hnot : ¬IsNode [X] (X.take 0 ++ [c]) := by
    rw [isNode_take_append_singleton_iff X (Nat.zero_le _) c]
    rintro ⟨hlt, heq⟩; exact hne hlt heq
  rw [nextMove_of_not_isNode_of_eq_nil hnot (by simp)]
  rfl

private theorem smaStep_eq_failure_of_ne (X : List ℕ) {q : ℕ} (hq_pos : 0 < q) (hq : q ≤ X.length)
    {c : ℕ} (hne : ∀ hlt : q < X.length, X[q]'hlt ≠ c) :
    smaStep X q c = smaStep X (failure [X] (X.take q)).length c := by
  unfold smaStep
  have hnot : ¬IsNode [X] (X.take q ++ [c]) := by
    rw [isNode_take_append_singleton_iff X hq c]
    rintro ⟨hlt, heq⟩; exact hne hlt heq
  have hne_nil : X.take q ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_take, Nat.min_eq_left hq, List.length_nil] at this; omega
  rw [nextMove_of_not_isNode hnot hne_nil]
  have hf_eq := (isNode_singleton_eq_take (isNode_failure [X] (X.take q))).1
  conv_lhs => rw [hf_eq]

private theorem longestPrefixEndingAt_reverse (P w : List ℕ) :
    longestPrefixEndingAt P.reverse w.reverse = longestSuffixStartingAt P w := by
  have hrev_iff : ∀ k ≤ P.length, P.reverse.take k <:+ w.reverse ↔ P.drop (P.length - k) <+: w := by
    intro k _
    rw [← List.reverse_prefix, List.reverse_reverse, List.reverse_take, List.reverse_reverse,
      List.length_reverse]
  apply Nat.le_antisymm
  · have hle := longestPrefixEndingAt_le_length P.reverse w.reverse
    rw [List.length_reverse] at hle
    exact le_longestSuffixStartingAt hle
      ((hrev_iff _ hle).mp (take_longestPrefixEndingAt_isSuffix P.reverse w.reverse))
  · have hle := longestSuffixStartingAt_le_length P w
    exact le_longestPrefixEndingAt (by simpa using hle)
      ((hrev_iff _ hle).mpr (drop_longestSuffixStartingAt_isPrefix P w))

private theorem foldl_smaStep_eq_longestSuffix (P S V : List ℕ) :
    S.reverse.foldl (smaStep P.reverse) (longestSuffixStartingAt P V) =
      longestSuffixStartingAt P (S ++ V) := by
  have hfold : ∀ (W : List ℕ) (q : ℕ),
      W.foldl (nextMove [P.reverse]) (P.reverse.take q) =
        P.reverse.take (W.foldl (smaStep P.reverse) q) := by
    intro W
    induction W with
    | nil => intro q; rfl
    | cons c rest ih =>
      intro q
      rw [List.foldl_cons, List.foldl_cons, nextMove_singleton_eq_take, ih]
  have h1 := foldl_nextMove_longestNodeSuffix [P.reverse] V.reverse S.reverse
  rw [longestNodeSuffix_singleton_eq, longestPrefixEndingAt_reverse, hfold] at h1
  have hlen := congrArg List.length h1
  rw [List.length_take, Nat.min_eq_left, length_longestNodeSuffix_singleton,
    ← List.reverse_append, longestPrefixEndingAt_reverse] at hlen
  · exact hlen
  · cases S.reverse with
    | nil =>
      rw [List.foldl_nil, List.length_reverse]
      exact longestSuffixStartingAt_le_length P V
    | cons c rest =>
      have hle_last : ∀ (W : List ℕ) (q : ℕ), q ≤ P.reverse.length →
          W.foldl (smaStep P.reverse) q ≤ P.reverse.length := by
        intro W
        induction W with
        | nil => intro q hq; exact hq
        | cons a ws ihw => intro q _; exact ihw _ (smaStep_le_len P.reverse q a)
      exact hle_last (c :: rest) _
        (by rw [List.length_reverse]; exact longestSuffixStartingAt_le_length P V)

/-! ## Deterministic `O(m)` KMP Failure Array Construction -/

private def followFail (X fail : Array ℕ) (c t : ℕ) : CostM ℕ :=
  if t < X.size ∧ X.getD t 0 = c then
    CostM.charge 2 (t + 1)
  else if _h0 : 0 < t then
    if _hf : fail.getD t 0 < t then
      (followFail X fail c (fail.getD t 0)).bind fun out => CostM.charge 2 out
    else CostM.charge 1 0
  else
    CostM.charge 1 0
termination_by t
decreasing_by
  simpa [Array.getD_eq_getD_getElem?] using _hf

private theorem followFail_spec (X fail : Array ℕ) (c : ℕ) (q : ℕ)
    (hfail : ∀ s ≤ q, fail.getD s 0 = (failure [X.toList] (X.toList.take s)).length) :
    ∀ t ≤ q, t ≤ X.size →
      let res := followFail X fail c t
      res.val = smaStep X.toList t c ∧
      res.val ≤ t + 1 ∧
      res.cost ≤ 2 * (t + 1 - res.val) + 2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htq htX
    unfold followFail
    by_cases hm : t < X.size ∧ X.getD t 0 = c
    · simp only [hm.1, hm.2, and_self, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
      have hget : X.toList[t]'(by simpa using hm.1) = c := by
        rw [Array.getElem_toList]
        have h2 := hm.2
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm.1, Option.getD_some] at h2
        exact h2
      have hstep := smaStep_eq_succ_of_match X.toList (by simpa using hm.1)
      rw [hget] at hstep
      exact ⟨hstep.symm, le_rfl, by omega⟩
    · simp only [hm, ↓reduceIte]
      have hne : ∀ hlt : t < X.toList.length, X.toList[t]'hlt ≠ c := by
        intro hlt heq
        have hlt' : t < X.size := by simpa using hlt
        have hget : X.getD t 0 = c := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some,
            ← Array.getElem_toList]
          exact heq
        exact hm ⟨hlt', hget⟩
      by_cases h0 : 0 < t
      · simp only [h0, ↓reduceDIte]
        have hf_eq : fail.getD t 0 = (failure [X.toList] (X.toList.take t)).length := hfail t htq
        have ht_ne : X.toList.take t ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take, Nat.min_eq_left (by simpa using htX), List.length_nil] at this
          omega
        have hflt : fail.getD t 0 < t := by
          rw [hf_eq]
          have := length_failure_lt [X.toList] ht_ne
          rw [List.length_take, Nat.min_eq_left (by simpa using htX)] at this
          exact this
        simp only [hflt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
          CostM.cost_bind, CostM.cost_charge]
        obtain ⟨hv, hle, hc⟩ := ih (fail.getD t 0) hflt (by omega) (by omega)
        have hstep := smaStep_eq_failure_of_ne X.toList h0 (by simpa using htX) hne
        rw [← hf_eq] at hstep
        exact ⟨hv.trans hstep.symm, by omega, by omega⟩
      · have ht0 : t = 0 := by omega
        subst ht0
        simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
        exact ⟨(smaStep_eq_zero_of_zero_ne X.toList hne).symm, by omega, by omega⟩

private def buildFailLoop (X : Array ℕ) (q : ℕ) (fail : Array ℕ) : CostM (Array ℕ) :=
  if h : q < X.size then
    (followFail X fail (X[q]'h) (fail.getD q 0)).bind fun fq1 =>
      (buildFailLoop X (q + 1) (fail.push fq1)).bind fun out => CostM.charge 3 out
  else
    CostM.charge 1 fail
termination_by X.size - q

/-- Build the KMP failure array `fail : Array ℕ` of size `X.size + 1` in `≤ 7 * X.size + 4`
deterministic steps. -/
def buildFailArray (X : Array ℕ) : CostM (Array ℕ) :=
  if X.size = 0 then
    CostM.charge 1 #[0]
  else
    (buildFailLoop X 1 #[0, 0]).bind fun out => CostM.charge 2 out

private theorem buildFailLoop_spec (X : Array ℕ) :
    ∀ q fail, 1 ≤ q → q ≤ X.size → fail.size = q + 1 →
      (∀ s ≤ q, fail.getD s 0 = (failure [X.toList] (X.toList.take s)).length) →
      let res := buildFailLoop X q fail
      res.val.size = X.size + 1 ∧
      (∀ s ≤ X.size, res.val.getD s 0 = (failure [X.toList] (X.toList.take s)).length) ∧
      res.cost ≤ 2 * fail.getD q 0 + 7 * (X.size - q) + 1 := by
  intro q
  induction hrem : X.size - q generalizing q with
  | zero =>
    intro fail hq1 hqX hsz hinv
    have hqeq : q = X.size := by omega
    subst hqeq
    unfold buildFailLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, hinv, by omega⟩
  | succ rem ih =>
    intro fail hq1 hqX hsz hinv
    have hqlt : q < X.size := by omega
    have hstep : buildFailLoop X q fail =
        (followFail X fail (X[q]'hqlt) (fail.getD q 0)).bind fun fq1 =>
          (buildFailLoop X (q + 1) (fail.push fq1)).bind fun out => CostM.charge 3 out := by
      conv_lhs => unfold buildFailLoop
      simp only [hqlt, ↓reduceDIte]
    have hfq_lt : fail.getD q 0 < q := by
      rw [hinv q le_rfl]
      have hne : X.toList.take q ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left (by simpa using hqX), List.length_nil] at this
        omega
      have := length_failure_lt [X.toList] hne
      rw [List.length_take, Nat.min_eq_left (by simpa using hqX)] at this
      exact this
    obtain ⟨hf_val, hf_le, hf_cost⟩ :=
      followFail_spec X fail (X[q]'hqlt) q hinv (fail.getD q 0) (by omega) (by omega)
    set fq1 := (followFail X fail (X[q]'hqlt) (fail.getD q 0)).val
    have hfq1_eq : fq1 = (failure [X.toList] (X.toList.take (q + 1))).length := by
      rw [hf_val]
      have hne : X.toList.take q ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left (by simpa using hqX), List.length_nil] at this
        omega
      have htk : X.toList.take (q + 1) = X.toList.take q ++ [X[q]'hqlt] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hqlt), Array.getElem_toList]
      rw [htk, failure_append_singleton [X.toList] hne (X[q]'hqlt)]
      have hfail_eq := (isNode_singleton_eq_take (isNode_failure [X.toList] (X.toList.take q))).1
      rw [hinv q le_rfl, smaStep, ← hfail_eq]
    have hinv' : ∀ s ≤ q + 1,
        (fail.push fq1).getD s 0 = (failure [X.toList] (X.toList.take s)).length := by
      intro s hs
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega), Option.getD_some]
      by_cases hsq : s ≤ q
      · rw [Array.getElem_push_lt (by omega)]
        have := hinv s hsq
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at this
        exact this
      · have hseq : s = q + 1 := by omega
        subst hseq
        have hpush : (fail.push fq1)[q + 1]'(by simp; omega) = fq1 := by
          have : (fail.push fq1)[fail.size]'(by simp) = fq1 := Array.getElem_push_eq
          convert this using 2
          exact hsz.symm
        exact hpush.trans hfq1_eq
    have hget_fq1 : (fail.push fq1).getD (q + 1) 0 = fq1 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega), Option.getD_some]
      have : (fail.push fq1)[fail.size]'(by simp) = fq1 := Array.getElem_push_eq
      convert this using 2
      exact hsz.symm
    obtain ⟨rsz, rinv, rcost⟩ :=
      ih (q + 1) (by omega) (fail.push fq1) (by omega) (by omega) (by simp [hsz]) hinv'
    rw [hget_fq1] at rcost
    dsimp only; rw [hstep]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    dsimp only [fq1] at hf_val hf_le hf_cost hfq1_eq hget_fq1 rcost ⊢
    exact ⟨rsz, rinv, by omega⟩

/-- Exact specification of `buildFailArray`: computes `fail[s] = (failure [X] (X.take s)).length`
for all `0 ≤ s ≤ X.size` in deterministic `≤ 7 * X.size + 4` steps. -/
theorem buildFailArray_spec (X : Array ℕ) :
    let res := buildFailArray X
    res.val.size = X.size + 1 ∧
    (∀ s ≤ X.size, res.val.getD s 0 = (failure [X.toList] (X.toList.take s)).length) ∧
    res.cost ≤ 7 * X.size + 4 := by
  unfold buildFailArray
  by_cases h0 : X.size = 0
  · simp only [h0, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨by simp, fun s hs => ?_, by omega⟩
    have hs0 : s = 0 := by omega
    subst hs0; simp
  · simp only [h0, ↓reduceIte, CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    have hinv0 : ∀ s ≤ 1, (#[0, 0] : Array ℕ).getD s 0 =
        (failure [X.toList] (X.toList.take s)).length := by
      intro s hs
      have hlen : (X.toList.take s).length ≤ 1 := by rw [List.length_take]; omega
      rw [failure_eq_nil_of_length_le_one [X.toList] hlen, List.length_nil]
      interval_cases s <;> rfl
    obtain ⟨hsz, hinv, hcost⟩ :=
      buildFailLoop_spec X 1 #[0, 0] le_rfl (by omega) rfl hinv0
    have hget1 : (#[0, 0] : Array ℕ).getD 1 0 = 0 := rfl
    rw [hget1] at hcost
    exact ⟨hsz, hinv, by omega⟩

/-! ## Crochemore–Rytter `≤ 2 * m` Transition Bound & Deterministic `O(m)` List Builder -/

private def filterNeKey (k : ℕ) : List (ℕ × ℕ) → CostM (List (ℕ × ℕ))
  | [] => CostM.charge 1 []
  | p :: rest =>
    (filterNeKey k rest).bind fun out =>
      if p.1 ≠ k then CostM.charge 2 (p :: out) else CostM.charge 2 out

private theorem filterNeKey_spec (k : ℕ) :
    ∀ l : List (ℕ × ℕ),
      (filterNeKey k l).val = l.filter (fun p => decide (p.1 ≠ k)) ∧
      (filterNeKey k l).cost ≤ 2 * l.length + 1 := by
  intro l
  induction l with
  | nil => simp [filterNeKey]
  | cons p rest ih =>
    obtain ⟨hv, hc⟩ := ih
    unfold filterNeKey
    by_cases hne : p.1 ≠ k
    · simp only [CostM.val_bind, CostM.cost_bind, ne_eq, hne, not_false_eq_true, ↓reduceIte,
        CostM.val_charge, CostM.cost_charge, List.filter_cons, List.length_cons, hv]
      exact ⟨rfl, by omega⟩
    · have heq : p.1 = k := Classical.not_not.mp hne
      simp only [CostM.val_bind, CostM.cost_bind, ne_eq, heq, not_true_eq_false, ↓reduceIte,
        CostM.val_charge, CostM.cost_charge, List.filter_cons, decide_false, List.length_cons, hv]
      exact ⟨rfl, by omega⟩

private def buildSMAListsLoop (X fail : Array ℕ) (q : ℕ) (acc : Array (List (ℕ × ℕ))) :
    CostM (Array (List (ℕ × ℕ))) :=
  if hq : q ≤ X.size then
    let base := acc.getD (fail.getD q 0) []
    if hlt : q < X.size then
      let c := X[q]'hlt
      (filterNeKey c base).bind fun filt =>
        (buildSMAListsLoop X fail (q + 1) (acc.push ((c, q + 1) :: filt))).bind fun out =>
          CostM.charge 3 out
    else
      (buildSMAListsLoop X fail (q + 1) (acc.push base)).bind fun out => CostM.charge 3 out
  else
    CostM.charge 1 acc
termination_by X.size + 1 - q

/-- Deterministic builder of per-state non-zero SMA transition lists `L[0..m]`. -/
def buildSMALists (X fail : Array ℕ) : CostM (Array (List (ℕ × ℕ))) :=
  let l0 : List (ℕ × ℕ) := if h : 0 < X.size then [(X[0]'h, 1)] else []
  (buildSMAListsLoop X fail 1 #[l0]).bind fun out => CostM.charge 2 out

private theorem length_filter_ne_nodup {k : ℕ} {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup) :
    l.length ≤ (l.filter (fun p => decide (p.1 ≠ k))).length + 1 := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.length_cons, List.filter_cons]
    by_cases hne : p.1 ≠ k
    · simp only [decide_eq_true hne, ↓reduceIte, List.length_cons]
      have := ih hnd.2; omega
    · have hp : p.1 = k := Classical.not_not.mp hne
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      have hfilt_all : rest.filter (fun p => decide (p.1 ≠ k)) = rest := by
        rw [List.filter_eq_self]
        intro q hq
        simp only [decide_eq_true_eq]
        intro hqk
        exact hnd.1 (hp.symm ▸ hqk ▸ List.mem_map_of_mem hq)
      rw [hfilt_all]

/-- Crochemore–Rytter `≤ 2 * m` bound: across all states `q ∈ {0, ..., m}` of `SMA(X)`, the total
number of non-zero transitions `(q, c) ↦ r` (`r > 0`) is at most `2 * X.length`. -/
private theorem sma_total_transitions_le (X : List ℕ) (L : Array (List (ℕ × ℕ)))
    (hsz : L.size = X.length + 1)
    (hnd : ∀ q (hq : q ≤ X.length), ((L[q]'(by omega)).map Prod.fst).Nodup)
    (hspec : ∀ q (hq : q ≤ X.length) (c r : ℕ),
      (c, r) ∈ L[q]'(by omega) ↔ r = smaStep X q c ∧ 0 < r) :
    (L.toList.map List.length).sum ≤ 2 * X.length := by
  -- Flatten all pairs `(q, p)` into a `Finset (ℕ × ℕ × ℕ)` of size `(L.toList.map length).sum`.
  set allList : List (ℕ × ℕ × ℕ) :=
    (List.range (X.length + 1)).flatMap fun q => (L.getD q []).map fun p => (q, p.1, p.2)
  have hall_len : allList.length = (L.toList.map List.length).sum := by
    simp only [allList, List.length_flatMap, List.length_map]
    congr 1
    apply List.ext_getElem
    · simp [hsz]
    · intro q h1 h2
      have hq : q < L.size := by simpa [hsz] using h1
      simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq, Option.getD_some]
  have hall_nd : allList.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_,
      List.nodup_range.pairwise_of_forall_ne fun q₁ _ q₂ _ hne x hx₁ hx₂ => ?_⟩
    · have hq' : q ≤ X.length := by have := List.mem_range.mp hq; omega
      have hget : L.getD q [] = L[q]'(by omega) := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget]
      have hnd_q : (L[q]'(by omega)).Nodup := List.Nodup.of_map Prod.fst (hnd q hq')
      exact hnd_q.map fun a b hab => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2.1 hab.2.2
    · obtain ⟨p₁, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨p₂, _, hp₂⟩ := List.mem_map.mp hx₂
      exact hne (Prod.mk.inj hp₂).1.symm
  have hall_mem : ∀ q c r, (q, c, r) ∈ allList ↔
      q ≤ X.length ∧ r = smaStep X q c ∧ 0 < r := by
    intro q c r
    simp only [allList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨q', hq', ⟨c', r'⟩, hmem, rfl, rfl, rfl⟩
      have hq'le : q' ≤ X.length := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
        Option.getD_some] at hmem
      exact ⟨hq'le, (hspec q' hq'le c' r').mp hmem⟩
    · rintro ⟨hq, hr, hpos⟩
      refine ⟨q, by omega, (c, r), ?_, rfl, rfl, rfl⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      exact (hspec q hq c r).mpr ⟨hr, hpos⟩
  set S : Finset (ℕ × ℕ × ℕ) := allList.toFinset
  have hS_card : S.card = (L.toList.map List.length).sum := by
    rw [List.toFinset_card_of_nodup hall_nd, hall_len]
  set Sf := S.filter fun t => t.1 < X.length ∧ X.getD t.1 0 = t.2.1
  set Sb := S.filter fun t => ¬(t.1 < X.length ∧ X.getD t.1 0 = t.2.1)
  have hpart : S.card = Sf.card + Sb.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- Forward transitions inject via `Prod.fst` into `Finset.range X.length`.
  have hSf_le : Sf.card ≤ X.length := by
    have hinj : Set.InjOn Prod.fst (Sf : Set (ℕ × ℕ × ℕ)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Sf, Finset.mem_filter, S, List.mem_toFinset] at ha hb
      rcases a with ⟨q₁, c₁, r₁⟩; rcases b with ⟨q₂, c₂, r₂⟩
      dsimp only at hab ha hb
      subst hab
      have hc : c₁ = c₂ := ha.2.2.symm.trans hb.2.2
      subst hc
      have h1 := (hall_mem q₁ c₁ r₁).mp ha.1
      have h2 := (hall_mem q₁ c₁ r₂).mp hb.1
      have hr : r₁ = r₂ := h1.2.1.trans h2.2.1.symm
      subst hr; rfl
    have hmaps : Set.MapsTo Prod.fst (Sf : Set (ℕ × ℕ × ℕ)) (Finset.range X.length : Set ℕ) := by
      intro a ha
      simp only [Finset.mem_coe, Sf, Finset.mem_filter, Finset.mem_range] at ha ⊢
      exact ha.2.1
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn Prod.fst hmaps hinj
  -- Backward transitions inject via `(q, c, r) ↦ q + 1 - r` into `Finset.Icc 1 X.length`!
  have hSb_le : Sb.card ≤ X.length := by
    let keyFn : ℕ × ℕ × ℕ → ℕ := fun t => t.1 + 1 - t.2.2
    have hback_char : ∀ q c r, (q, c, r) ∈ Sb →
        1 ≤ q + 1 - r ∧ q + 1 - r ≤ X.length ∧
        r - 1 = List.lcpLen (X.drop (q + 1 - r)) X ∧
        r ≤ q ∧ (∃ hr : r - 1 < X.length, X[r - 1]'hr = c) := by
      intro q c r hmem
      simp only [Sb, Finset.mem_filter, S, List.mem_toFinset] at hmem
      obtain ⟨hq, hr_eq, hr_pos⟩ := (hall_mem q c r).mp hmem.1
      have hnot_fwd : ¬(q < X.length ∧ X.getD q 0 = c) := hmem.2
      have hne_fwd : ∀ hlt : q < X.length, X[q]'hlt ≠ c := fun hlt heq =>
        hnot_fwd ⟨hlt, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact heq⟩
      have hr_le_q : r ≤ q := by
        by_cases hq0 : q = 0
        · subst hq0
          rw [smaStep_eq_zero_of_zero_ne X hne_fwd] at hr_eq; omega
        · have hqpos : 0 < q := by omega
          rw [smaStep_eq_failure_of_ne X hqpos hq hne_fwd] at hr_eq
          have hf_ne : X.take q ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_take, Nat.min_eq_left hq, List.length_nil] at this; omega
          have hf_lt := length_failure_lt [X] hf_ne
          rw [List.length_take, Nat.min_eq_left hq] at hf_lt
          have hle := smaStep_le_succ X (le_trans (le_of_lt hf_lt) hq) c
          omega
      have hr_len : r ≤ X.length := by omega
      have hsuf : X.take r <:+ X.take q ++ [c] := by
        have h1 := longestNodeSuffix_suffix [X] (X.take q ++ [c])
        rw [← nextMove_eq_longestNodeSuffix, nextMove_singleton_eq_take, ← hr_eq] at h1
        exact h1
      set k := q + 1 - r
      have hk1 : 1 ≤ k := by omega
      have hkX : k ≤ X.length := by omega
      have hq_eq : q = k + (r - 1) := by omega
      -- Since `X.take r <:+ X.take q ++ [c]` and `|(X.take q ++ [c])| = q + 1 = k + r`:
      obtain ⟨u, hu⟩ := hsuf
      have hu_len : u.length = k := by
        have := congrArg List.length hu
        simp only [List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left hr_len, Nat.min_eq_left hq] at this
        omega
      have htake_eq : X.take r = (X.take q ++ [c]).drop k := by
        rw [← hu, ← hu_len, List.drop_left]
      have hchar_c : X[r - 1]'(by omega) = c := by
        have hget := congrArg (·[r - 1]?) htake_eq
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_drop, List.getElem?_append_right (by simp [Nat.min_eq_left hq]; omega)]
          at hget
        simp only [List.length_take, Nat.min_eq_left hq, show k + (r - 1) - q = 0 by omega,
          List.getElem?_cons_zero] at hget
        exact Option.some.inj hget
      have hpref_r1 : (X.drop k).take (r - 1) = X.take (r - 1) := by
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop]; omega
        · intro t h1 h2
          have ht : t < r - 1 := by simp only [List.length_take] at h2; omega
          rw [List.getElem_take, List.getElem_drop, List.getElem_take]
          have hget := congrArg (·[t]?) htake_eq
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega),
            List.getElem?_drop,
            List.getElem?_append_left (by simp [Nat.min_eq_left hq]; omega),
            List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hget
          exact (Option.some.inj hget).symm
      have hlcp_ge : r - 1 ≤ List.lcpLen (X.drop k) X :=
        List.le_lcpLen_iff.mpr ⟨by simp; omega, by omega, hpref_r1⟩
      have hlcp_le : List.lcpLen (X.drop k) X ≤ r - 1 := by
        by_contra hgt
        push Not at hgt
        have hge : r ≤ List.lcpLen (X.drop k) X := by omega
        obtain ⟨hd_len, _, hd_tk⟩ := List.le_lcpLen_iff.mp hge
        have hqlt : q < X.length := by rw [List.length_drop] at hd_len; omega
        have hget := congrArg (·[r - 1]?) hd_tk
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          List.getElem?_eq_getElem (by omega), List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem (by omega)] at hget
        have heq_ch : X[q]'hqlt = X[r - 1]'(by omega) := by
          have := Option.some.inj hget
          simpa [hq_eq] using this
        exact hne_fwd hqlt (heq_ch.trans hchar_c)
      exact ⟨hk1, hkX, Nat.le_antisymm hlcp_ge hlcp_le, hr_le_q, ⟨by omega, hchar_c⟩⟩
    have hinj : Set.InjOn keyFn (Sb : Set (ℕ × ℕ × ℕ)) := by
      intro a ha b hb hab
      rcases a with ⟨q₁, c₁, r₁⟩; rcases b with ⟨q₂, c₂, r₂⟩
      dsimp only [keyFn] at hab
      obtain ⟨_, _, hlcp1, hr1, hr1lt, hc1⟩ := hback_char q₁ c₁ r₁ ha
      obtain ⟨_, _, hlcp2, hr2, hr2lt, hc2⟩ := hback_char q₂ c₂ r₂ hb
      have hr1pos : 0 < r₁ :=
        ((hall_mem q₁ c₁ r₁).mp (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)).2.2
      have hr2pos : 0 < r₂ :=
        ((hall_mem q₂ c₂ r₂).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)).2.2
      have heq_r : r₁ = r₂ := by rw [hab] at hlcp1; omega
      subst heq_r
      have heq_q : q₁ = q₂ := by omega
      subst heq_q
      have heq_c : c₁ = c₂ := hc1.symm.trans hc2
      subst heq_c; rfl
    have hmaps : Set.MapsTo keyFn (Sb : Set (ℕ × ℕ × ℕ)) (Finset.Icc 1 X.length : Set ℕ) := by
      intro a ha
      rcases a with ⟨q, c, r⟩
      obtain ⟨h1, h2, _, _, _⟩ := hback_char q c r ha
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hcard := Finset.card_le_card_of_injOn keyFn hmaps hinj
    simpa [Nat.card_Icc] using hcard
  omega

private theorem buildSMAListsLoop_spec (X fail : Array ℕ)
    (hfail : ∀ s ≤ X.size, fail.getD s 0 = (failure [X.toList] (X.toList.take s)).length) :
    ∀ q acc, 1 ≤ q → q ≤ X.size + 1 → acc.size = q →
      (∀ s < q, ((acc.getD s []).map Prod.fst).Nodup ∧
        ∀ c r, (c, r) ∈ acc.getD s [] ↔ r = smaStep X.toList s c ∧ 0 < r) →
      let res := buildSMAListsLoop X fail q acc
      res.val.size = X.size + 1 ∧
      (∀ s ≤ X.size, ((res.val.getD s []).map Prod.fst).Nodup ∧
        ∀ c r, (c, r) ∈ res.val.getD s [] ↔ r = smaStep X.toList s c ∧ 0 < r) ∧
      res.cost ≤ 2 * ((res.val.toList.drop q).map List.length).sum + 4 * (X.size + 1 - q) + 1 := by
  intro q
  induction hrem : X.size + 1 - q generalizing q with
  | zero =>
    intro acc hq1 hqle hsz hinv
    have hqeq : q = X.size + 1 := by omega
    subst hqeq
    unfold buildSMAListsLoop
    simp only [show ¬(X.size + 1 ≤ X.size) by omega, ↓reduceDIte, CostM.val_charge,
      CostM.cost_charge]
    exact ⟨hsz, fun s hs => hinv s (by omega), by omega⟩
  | succ rem ih =>
    intro acc hq1 hqle hsz hinv
    have hq_leX : q ≤ X.size := by omega
    have hf_eq : fail.getD q 0 = (failure [X.toList] (X.toList.take q)).length := hfail q hq_leX
    have hq_ne : X.toList.take q ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, Nat.min_eq_left (by simpa using hq_leX), List.length_nil] at this; omega
    have hf_lt : fail.getD q 0 < q := by
      rw [hf_eq]
      have := length_failure_lt [X.toList] hq_ne
      rw [List.length_take, Nat.min_eq_left (by simpa using hq_leX)] at this
      exact this
    obtain ⟨hbase_nd, hbase_spec⟩ := hinv (fail.getD q 0) hf_lt
    by_cases hlt : q < X.size
    · set c := X[q]'hlt
      set base := acc.getD (fail.getD q 0) []
      have hstep : buildSMAListsLoop X fail q acc =
          (filterNeKey c base).bind fun filt =>
            (buildSMAListsLoop X fail (q + 1) (acc.push ((c, q + 1) :: filt))).bind fun out =>
              CostM.charge 3 out := by
        conv_lhs => unfold buildSMAListsLoop
        simp only [hq_leX, hlt, ↓reduceDIte, c, base]
      obtain ⟨hfilt_val, hfilt_cost⟩ := filterNeKey_spec c base
      set newL := (c, q + 1) :: (filterNeKey c base).val
      have hnew_nd : (newL.map Prod.fst).Nodup := by
        simp only [newL, hfilt_val, List.map_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hm
          rw [List.mem_map] at hm
          obtain ⟨⟨a, b⟩, hp, hpeq⟩ := hm
          dsimp only at hpeq
          subst hpeq
          have := (List.mem_filter.mp hp).2
          simp at this
        · exact (List.Sublist.map Prod.fst List.filter_sublist).nodup hbase_nd
      have hnew_spec : ∀ a r, (a, r) ∈ newL ↔ r = smaStep X.toList q a ∧ 0 < r := by
        intro a r
        simp only [newL, hfilt_val, List.mem_cons, List.mem_filter, decide_eq_true_eq,
          Prod.mk.injEq]
        by_cases hac : a = c
        · subst hac
          simp only [ne_eq, not_true_eq_false, and_false, or_false, true_and]
          have hst := smaStep_eq_succ_of_match X.toList (by simpa using hlt)
          have hceq : X.toList[q]'(by simpa using hlt) = c := Array.getElem_toList ..
          rw [hceq] at hst
          rw [hst]; omega
        · simp only [hac, false_and, false_or, ne_eq, not_false_eq_true, and_true]
          have hne_q : ∀ hq' : q < X.toList.length, X.toList[q]'hq' ≠ a := fun hq' heq =>
            hac (heq.symm.trans (Array.getElem_toList ..))
          have hst := smaStep_eq_failure_of_ne X.toList hq1 (by simpa using hq_leX) hne_q
          rw [← hf_eq] at hst
          rw [hbase_spec a r, hst]
      have hbase_le_new : base.length ≤ newL.length := by
        simp only [newL, hfilt_val, List.length_cons]
        exact length_filter_ne_nodup hbase_nd
      have hinv' : ∀ s < q + 1, (((acc.push newL).getD s []).map Prod.fst).Nodup ∧
          ∀ a r, (a, r) ∈ (acc.push newL).getD s [] ↔ r = smaStep X.toList s a ∧ 0 < r := by
        intro s hs
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
          Option.getD_some]
        by_cases hsq : s < q
        · rw [Array.getElem_push_lt (by omega : s < acc.size)]
          have h1 := hinv s hsq
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
            Option.getD_some] at h1
          exact h1
        · have hseq : s = q := by omega
          subst s
          have hpush : (acc.push newL)[q]'(by simp; omega) = newL := by
            have : (acc.push newL)[acc.size]'(by simp) = newL := Array.getElem_push_eq
            convert this using 2; exact hsz.symm
          rw [hpush]
          exact ⟨hnew_nd, hnew_spec⟩
      obtain ⟨rsz, rinv, rcost⟩ :=
        ih (q + 1) (by omega) (acc.push newL) (by omega) (by omega) (by simp [hsz]) hinv'
      dsimp only; rw [hstep]
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      set resA := (buildSMAListsLoop X fail (q + 1) (acc.push newL)).val
      have hget_q : (resA[q]'(by omega)).length = newL.length := by
        have h1 := rinv q hq_leX
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at h1
        have hperm : (resA[q]'(by omega)).Perm newL := by
          refine (List.perm_ext_iff_of_nodup (List.Nodup.of_map Prod.fst h1.1)
            (List.Nodup.of_map Prod.fst hnew_nd)).mpr fun p => ?_
          rcases p with ⟨a, r⟩; rw [h1.2, hnew_spec]
        exact hperm.length_eq
      have hdrop_q : ((resA.toList.drop q).map List.length).sum =
          (resA[q]'(by omega)).length + ((resA.toList.drop (q + 1)).map List.length).sum := by
        rw [List.drop_eq_getElem_cons (by simp [rsz]; omega), Array.getElem_toList,
          List.map_cons, List.sum_cons]
      refine ⟨rsz, rinv, ?_⟩
      change (filterNeKey c base).cost +
        ((buildSMAListsLoop X fail (q + 1) (acc.push newL)).cost + 3) ≤ _
      dsimp only [resA] at rcost hget_q hdrop_q
      rw [hdrop_q, hget_q]
      omega
    · have hqeq : q = X.size := by omega
      subst hqeq
      set base := acc.getD (fail.getD X.size 0) []
      have hstep : buildSMAListsLoop X fail X.size acc =
          (buildSMAListsLoop X fail (X.size + 1) (acc.push base)).bind fun out =>
            CostM.charge 3 out := by
        conv_lhs => unfold buildSMAListsLoop
        simp only [le_rfl, lt_irrefl, ↓reduceDIte, base]
      have hbase_specX : ∀ a r, (a, r) ∈ base ↔ r = smaStep X.toList X.size a ∧ 0 < r := by
        intro a r
        have hst := smaStep_eq_failure_of_ne X.toList (c := a) hq1 (by simp)
          (fun h => by simp at h)
        rw [← hf_eq] at hst
        rw [hbase_spec a r, hst]
      have hinv' : ∀ s < X.size + 1, (((acc.push base).getD s []).map Prod.fst).Nodup ∧
          ∀ a r, (a, r) ∈ (acc.push base).getD s [] ↔ r = smaStep X.toList s a ∧ 0 < r := by
        intro s hs
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
          Option.getD_some]
        by_cases hsq : s < X.size
        · rw [Array.getElem_push_lt (by omega : s < acc.size)]
          have h1 := hinv s hsq
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
            Option.getD_some] at h1
          exact h1
        · have hseq : s = X.size := by omega
          subst hseq
          have hpush : (acc.push base)[X.size]'(by simp; omega) = base := by
            have : (acc.push base)[acc.size]'(by simp) = base := Array.getElem_push_eq
            convert this using 2; exact hsz.symm
          rw [hpush]
          exact ⟨hbase_nd, hbase_specX⟩
      obtain ⟨rsz, rinv, rcost⟩ :=
        ih (X.size + 1) (by omega) (acc.push base) (by omega) le_rfl (by simp [hsz]) hinv'
      dsimp only; rw [hstep]
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      set resA := (buildSMAListsLoop X fail (X.size + 1) (acc.push base)).val
      have hdrop_X : ((resA.toList.drop X.size).map List.length).sum =
          (resA[X.size]'(by omega)).length +
            ((resA.toList.drop (X.size + 1)).map List.length).sum := by
        rw [List.drop_eq_getElem_cons (by simp [rsz]), Array.getElem_toList,
          List.map_cons, List.sum_cons]
      dsimp only [resA] at rcost hdrop_X ⊢
      exact ⟨rsz, rinv, by omega⟩

/-- Exact deterministic `O(m)` specification of `buildSMALists` (independent of alphabet size `σ`):
produces exact per-state non-zero transitions of total length `≤ 2 * X.size` in `≤ 8 * X.size + 7`
steps. -/
theorem buildSMALists_spec (X fail : Array ℕ)
    (hfail : ∀ s ≤ X.size, fail.getD s 0 = (failure [X.toList] (X.toList.take s)).length) :
    let res := buildSMALists X fail
    res.val.size = X.size + 1 ∧
    (∀ s ≤ X.size, ((res.val.getD s []).map Prod.fst).Nodup ∧
      ∀ c r, (c, r) ∈ res.val.getD s [] ↔ r = smaStep X.toList s c ∧ 0 < r) ∧
    (res.val.toList.map List.length).sum ≤ 2 * X.size ∧
    res.cost ≤ 8 * X.size + 7 := by
  unfold buildSMALists
  set l0 : List (ℕ × ℕ) := if h : 0 < X.size then [(X[0]'h, 1)] else []
  have hinv0 : ∀ s < 1, (((#[l0] : Array _).getD s []).map Prod.fst).Nodup ∧
      ∀ c r, (c, r) ∈ (#[l0] : Array _).getD s [] ↔ r = smaStep X.toList s c ∧ 0 < r := by
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    have hget0 : (#[l0] : Array _).getD 0 [] = l0 := rfl
    rw [hget0]
    dsimp only [l0]
    split_ifs with hpos
    · refine ⟨by simp, fun c r => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq]
      by_cases hc : c = X[0]'hpos
      · subst hc
        have hst := smaStep_eq_succ_of_match X.toList (by simpa using hpos)
        rw [show X.toList[0]'(by simpa using hpos) = X[0]'hpos from Array.getElem_toList ..] at hst
        rw [hst]; simp; omega
      · have hst := smaStep_eq_zero_of_zero_ne X.toList fun h => by
          rw [Array.getElem_toList]; exact Ne.symm hc
        rw [hst]; simp [hc]
    · refine ⟨by simp, fun c r => ?_⟩
      have hst := smaStep_eq_zero_of_zero_ne X.toList (c := c) fun h => by simp at h; omega
      rw [hst]; simp
  obtain ⟨hsz, hspec, hcost⟩ :=
    buildSMAListsLoop_spec X fail hfail 1 #[l0] le_rfl (by omega) rfl hinv0
  have hget_L : ∀ q (hq : q ≤ X.size),
      (buildSMAListsLoop X fail 1 #[l0]).val.getD q [] =
        (buildSMAListsLoop X fail 1 #[l0]).val[q]'(by omega) := fun q hq => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  have htot := sma_total_transitions_le X.toList (buildSMAListsLoop X fail 1 #[l0]).val
    (by simpa using hsz)
    (fun q hq => by
      rw [← hget_L q (by simpa using hq)]; exact (hspec q (by simpa using hq)).1)
    (fun q hq => by
      rw [← hget_L q (by simpa using hq)]; exact (hspec q (by simpa using hq)).2)
  have hdrop_le : (((buildSMAListsLoop X fail 1 #[l0]).val.toList.drop 1).map List.length).sum ≤
      ((buildSMAListsLoop X fail 1 #[l0]).val.toList.map List.length).sum := by
    have hsplit := List.take_append_drop 1 (buildSMAListsLoop X fail 1 #[l0]).val.toList
    conv_rhs => rw [← hsplit, List.map_append, List.sum_append]
    omega
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  exact ⟨hsz, hspec, by simpa using htot, by simp at htot; omega⟩

/-! ## Flattening Transitions to a Single `FKSDict` & `SMAIndex` -/

/-- Packed FKS key `q * (σ + 1) + c` for an SMA transition `(q, c)`. -/
@[expose] def smaEdgeKey (m σ q c : ℕ) (hq : q ≤ m) (hc : c < σ + 1) :
    Fin ((m + 1) * (σ + 1)) :=
  ⟨q * (σ + 1) + c, by
    have h1 : q * (σ + 1) ≤ m * (σ + 1) := Nat.mul_le_mul_right _ hq
    have h2 : (m + 1) * (σ + 1) = m * (σ + 1) + (σ + 1) := by ring
    omega⟩

private def flattenSMARow (m σ q : ℕ) (hq : q ≤ m) :
    List (ℕ × ℕ) → List (Fin ((m + 1) * (σ + 1)) × ℕ) →
      CostM (List (Fin ((m + 1) * (σ + 1)) × ℕ))
  | [], acc => CostM.charge 1 acc
  | (c, r) :: rest, acc =>
    let acc' := if hc : c < σ + 1 then (smaEdgeKey m σ q c hq hc, r) :: acc else acc
    (flattenSMARow m σ q hq rest acc').bind fun out => CostM.charge 2 out

private theorem smaEdgeKey_inj {m σ q₁ c₁ q₂ c₂ : ℕ}
    {hq₁ : q₁ ≤ m} {hc₁ : c₁ < σ + 1} {hq₂ : q₂ ≤ m} {hc₂ : c₂ < σ + 1}
    (h : smaEdgeKey m σ q₁ c₁ hq₁ hc₁ = smaEdgeKey m σ q₂ c₂ hq₂ hc₂) :
    q₁ = q₂ ∧ c₁ = c₂ := by
  have hv : q₁ * (σ + 1) + c₁ = q₂ * (σ + 1) + c₂ := congrArg Fin.val h
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q₁ + 1) * (σ + 1) ≤ q₂ * (σ + 1) := Nat.mul_le_mul_right _ (by omega)
      have : (q₁ + 1) * (σ + 1) = q₁ * (σ + 1) + (σ + 1) := by ring
      omega
    · have : (q₂ + 1) * (σ + 1) ≤ q₁ * (σ + 1) := Nat.mul_le_mul_right _ (by omega)
      have : (q₂ + 1) * (σ + 1) = q₂ * (σ + 1) + (σ + 1) := by ring
      omega
  subst hq
  exact ⟨rfl, by omega⟩

private theorem flattenSMARow_spec (m σ q : ℕ) (hq : q ≤ m) :
    ∀ row acc,
      (∀ c r, (c, r) ∈ row → c < σ + 1) →
      (row.map Prod.fst).Nodup →
      (acc.map Prod.fst).Nodup →
      (∀ p ∈ acc, p.1.val < (q + 1) * (σ + 1)) →
      (∀ c r (hc : c < σ + 1), (c, r) ∈ row → smaEdgeKey m σ q c hq hc ∉ acc.map Prod.fst) →
      let res := flattenSMARow m σ q hq row acc
      (res.val.map Prod.fst).Nodup ∧
      res.val.length = acc.length + row.length ∧
      (∀ p ∈ res.val, p.1.val < (q + 1) * (σ + 1)) ∧
      (∀ (k : Fin ((m + 1) * (σ + 1))) (r : ℕ),
        (k, r) ∈ res.val ↔ (k, r) ∈ acc ∨
          ∃ c, ∃ hc : c < σ + 1, k = smaEdgeKey m σ q c hq hc ∧ (c, r) ∈ row) ∧
      res.cost ≤ 2 * row.length + 1 := by
  intro row
  induction row with
  | nil =>
    intro acc _ _ hnd_a hbnd_a _
    simp only [flattenSMARow, CostM.val_charge, CostM.cost_charge, List.length_nil,
      List.not_mem_nil, and_false, exists_false, or_false]
    exact ⟨hnd_a, by simp, hbnd_a, fun _ _ => trivial, by omega⟩
  | cons cr rest ih =>
    rcases cr with ⟨c, r⟩
    intro acc hlt_row hnd_row hnd_a hbnd_a hdisj
    have hc : c < σ + 1 := hlt_row c r (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons] at hnd_row
    set key := smaEdgeKey m σ q c hq hc
    set acc' := (key, r) :: acc
    have hstep : flattenSMARow m σ q hq ((c, r) :: rest) acc =
        (flattenSMARow m σ q hq rest acc').bind fun out => CostM.charge 2 out := by
      conv_lhs => unfold flattenSMARow
      simp only [hc, ↓reduceDIte, acc', key]
    have hnd_a' : (acc'.map Prod.fst).Nodup := by
      simp only [acc', List.map_cons, List.nodup_cons]
      exact ⟨hdisj c r hc (List.mem_cons_self ..), hnd_a⟩
    have hbnd_a' : ∀ p ∈ acc', p.1.val < (q + 1) * (σ + 1) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpa
      · dsimp only [key, smaEdgeKey]
        have : (q + 1) * (σ + 1) = q * (σ + 1) + (σ + 1) := by ring
        omega
      · exact hbnd_a p hpa
    have hdisj' : ∀ c' r' (hc' : c' < σ + 1), (c', r') ∈ rest →
        smaEdgeKey m σ q c' hq hc' ∉ acc'.map Prod.fst := by
      intro c' r' hc' hmem hkin
      simp only [acc', List.map_cons, List.mem_cons] at hkin
      rcases hkin with heq | hacc
      · have hc_eq := (smaEdgeKey_inj heq).2
        subst hc_eq
        exact hnd_row.1 (List.mem_map_of_mem hmem)
      · exact hdisj c' r' hc' (List.mem_cons_of_mem _ hmem) hacc
    obtain ⟨r1, r2, r3, r4, r5⟩ := ih acc'
      (fun c' r' h => hlt_row c' r' (List.mem_cons_of_mem _ h)) hnd_row.2 hnd_a' hbnd_a' hdisj'
    dsimp only; rw [hstep]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
      List.length_cons]
    have hlen_a' : acc'.length = acc.length + 1 := rfl
    refine ⟨r1, by omega, r3, fun k r' => ?_, by omega⟩
    rw [r4 k r']
    simp only [acc', List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ha) | ⟨c', hc', rfl, hm⟩)
      · exact Or.inr ⟨c, hc, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ha
      · exact Or.inr ⟨c', hc', rfl, Or.inr hm⟩
    · rintro (ha | ⟨c', hc', rfl, (⟨rfl, rfl⟩ | hm)⟩)
      · exact Or.inl (Or.inr ha)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr ⟨c', hc', rfl, hm⟩

private def flattenSMALoop (m σ : ℕ) (L : Array (List (ℕ × ℕ))) (q : ℕ)
    (acc : List (Fin ((m + 1) * (σ + 1)) × ℕ)) :
    CostM (List (Fin ((m + 1) * (σ + 1)) × ℕ)) :=
  if hq : q ≤ m then
    (flattenSMARow m σ q hq (L.getD q []) acc).bind fun acc' =>
      (flattenSMALoop m σ L (q + 1) acc').bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by m + 1 - q

private theorem flattenSMALoop_spec (m σ : ℕ) (L : Array (List (ℕ × ℕ)))
    (hL_sz : L.size = m + 1)
    (hL_lt : ∀ q ≤ m, ∀ c r, (c, r) ∈ L.getD q [] → c < σ + 1)
    (hL_nd : ∀ q ≤ m, ((L.getD q []).map Prod.fst).Nodup) :
    ∀ q acc, (hq : q ≤ m + 1) →
      (acc.map Prod.fst).Nodup →
      (∀ p ∈ acc, p.1.val < q * (σ + 1)) →
      (∀ k r, (k, r) ∈ acc ↔
        ∃ q', ∃ _hq' : q' < q, ∃ c, ∃ hc : c < σ + 1,
          k = smaEdgeKey m σ q' c (by omega) hc ∧ (c, r) ∈ L.getD q' []) →
      let res := flattenSMALoop m σ L q acc
      (res.val.map Prod.fst).Nodup ∧
      res.val.length = acc.length + ((L.toList.drop q).map List.length).sum ∧
      (∀ k r, (k, r) ∈ res.val ↔
        ∃ q', ∃ hq' : q' ≤ m, ∃ c, ∃ hc : c < σ + 1,
          k = smaEdgeKey m σ q' c hq' hc ∧ (c, r) ∈ L.getD q' []) ∧
      res.cost ≤ 2 * ((L.toList.drop q).map List.length).sum + 3 * (m + 1 - q) + 1 := by
  intro q
  induction hrem : m + 1 - q generalizing q with
  | zero =>
    intro acc hq hnd hbnd hmem
    have hqeq : q = m + 1 := by omega
    subst hqeq
    unfold flattenSMALoop
    simp only [show ¬(m + 1 ≤ m) by omega, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_of_length_le (by simp [hL_sz] : L.toList.length ≤ m + 1), List.map_nil,
      List.sum_nil, Nat.add_zero]
    refine ⟨hnd, trivial, fun k r => ?_, by omega⟩
    rw [hmem k r]
    constructor
    · rintro ⟨q', hq', c, hc, rfl, hm⟩; exact ⟨q', by omega, c, hc, rfl, hm⟩
    · rintro ⟨q', hq', c, hc, rfl, hm⟩; exact ⟨q', by omega, c, hc, rfl, hm⟩
  | succ rem ih =>
    intro acc hq hnd hbnd hmem
    have hqle : q ≤ m := by omega
    have hstep : flattenSMALoop m σ L q acc =
        (flattenSMARow m σ q hqle (L.getD q []) acc).bind fun acc' =>
          (flattenSMALoop m σ L (q + 1) acc').bind fun out => CostM.charge 2 out := by
      conv_lhs => unfold flattenSMALoop
      simp only [hqle, ↓reduceDIte]
    have hgetL : L.getD q [] = L[q]'(by omega) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    have hdisj : ∀ c r (hc : c < σ + 1), (c, r) ∈ L.getD q [] →
        smaEdgeKey m σ q c hqle hc ∉ acc.map Prod.fst := by
      intro c r hc _ hin
      rw [List.mem_map] at hin
      obtain ⟨p, hp, hpeq⟩ := hin
      have h1 := hbnd p hp
      rw [hpeq] at h1
      dsimp only [smaEdgeKey] at h1
      omega
    obtain ⟨r1, r2, r3, r4, r5⟩ := flattenSMARow_spec m σ q hqle (L.getD q []) acc
      (hL_lt q hqle) (hL_nd q hqle) hnd
      (fun p hp => lt_of_lt_of_le (hbnd p hp) (Nat.mul_le_mul_right _ (Nat.le_succ q))) hdisj
    set acc' := (flattenSMARow m σ q hqle (L.getD q []) acc).val
    have hmem' : ∀ k r, (k, r) ∈ acc' ↔
        ∃ q', ∃ _hq' : q' < q + 1, ∃ c, ∃ hc : c < σ + 1,
          k = smaEdgeKey m σ q' c (by omega) hc ∧ (c, r) ∈ L.getD q' [] := by
      intro k r
      rw [r4 k r, hmem k r]
      constructor
      · rintro (⟨q', hq', c, hc, rfl, hm⟩ | ⟨c, hc, rfl, hm⟩)
        · exact ⟨q', by omega, c, hc, rfl, hm⟩
        · exact ⟨q, by omega, c, hc, rfl, hm⟩
      · rintro ⟨q', hq', c, hc, rfl, hm⟩
        by_cases hq'lt : q' < q
        · exact Or.inl ⟨q', hq'lt, c, hc, rfl, hm⟩
        · have hq'eq : q' = q := by omega
          subst hq'eq
          exact Or.inr ⟨c, hc, rfl, hm⟩
    obtain ⟨f1, f2, f3, f4⟩ := ih (q + 1) (by omega) acc' (by omega) r1 r3 hmem'
    dsimp only; rw [hstep]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    have hdrop : ((L.toList.drop q).map List.length).sum =
        (L[q]'(by omega)).length + ((L.toList.drop (q + 1)).map List.length).sum := by
      rw [List.drop_eq_getElem_cons (by simp [hL_sz]; omega), Array.getElem_toList,
        List.map_cons, List.sum_cons]
    have hlen_get : (L.getD q []).length = (L[q]'(by omega)).length := congrArg List.length hgetL
    dsimp only [acc'] at f2 f4
    refine ⟨f1, by rw [f2, r2, hlen_get, hdrop]; omega, f3, by omega⟩

/-- Deterministic phase building all `≤ 2 * m` non-zero SMA transition entries for `P^R` in
`O(m)` worst-case steps (independent of `σ`). -/
def buildSMADet (P : Array ℕ) (σ : ℕ) :
    CostM (List (Fin ((P.size + 1) * (σ + 1)) × ℕ)) :=
  (reverseCost P.toList).bind fun pRev =>
    let X := pRev.toArray
    (buildFailArray X).bind fun fail =>
      (buildSMALists X fail).bind fun L =>
        (flattenSMALoop P.size σ L 0 []).bind fun out => CostM.charge 3 out

/-- Exact deterministic `O(m)` specification of `buildSMADet`. -/
theorem buildSMADet_spec (P : Array ℕ) (σ : ℕ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ) :
    let res := buildSMADet P σ
    (res.val.map Prod.fst).Nodup ∧
    res.val.length ≤ 2 * P.size ∧
    res.cost ≤ 24 * P.size + 20 ∧
    ∀ q (hq : q ≤ P.size) (c : ℕ) (hc : c < σ + 1),
      res.val.lookup (smaEdgeKey P.size σ q c hq hc) =
        if smaStep P.toList.reverse q c > 0 then some (smaStep P.toList.reverse q c) else none := by
  unfold buildSMADet
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  obtain ⟨hrev_val, hrev_cost⟩ := reverseCost_spec P.toList
  set X : Array ℕ := (reverseCost P.toList).val.toArray
  have hX_list : X.toList = P.toList.reverse := by simp [X, hrev_val]
  have hX_sz : X.size = P.size := by rw [← Array.length_toList, hX_list]; simp
  obtain ⟨_, hfail_spec, hfail_cost⟩ := buildFailArray_spec X
  obtain ⟨hL_sz, hL_spec, hL_sum, hL_cost⟩ := buildSMALists_spec X (buildFailArray X).val hfail_spec
  set L := (buildSMALists X (buildFailArray X).val).val
  have hL_lt : ∀ q ≤ P.size, ∀ c r, (c, r) ∈ L.getD q [] → c < σ + 1 := by
    intro q hq c r hmem
    obtain ⟨hr_eq, hr_pos⟩ := (hL_spec q (by omega)).2 c r |>.mp hmem
    have hsuf := longestNodeSuffix_suffix [X.toList] (X.toList.take q ++ [c])
    rw [← nextMove_eq_longestNodeSuffix, nextMove_singleton_eq_take, ← hr_eq] at hsuf
    have hX_mem : c ∈ X.toList := by
      have hX_len : X.toList.length = P.size := by simp [hX_sz]
      have hr_le : r ≤ X.toList.length := by rw [hr_eq]; exact smaStep_le_len _ _ _
      have hr_le_q : r ≤ q + 1 := by rw [hr_eq]; exact smaStep_le_succ _ (by omega) c
      have hlast : (X.toList.take r)[r - 1]'(by rw [List.length_take, Nat.min_eq_left hr_le]; omega)
          = c := by
        obtain ⟨u, hu⟩ := hsuf
        have htkq : (X.toList.take q).length = q := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        have hu_len : u.length = (X.toList.take q).length + 1 - r := by
          have := congrArg List.length hu
          simp only [List.length_append, List.length_take, List.length_singleton,
            Nat.min_eq_left hr_le, Nat.min_eq_left (by omega : q ≤ X.toList.length)] at this
          omega
        have hget := congrArg (·[(X.toList.take q).length]?) hu
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp),
          Nat.sub_self, List.getElem?_cons_zero] at hget
        have hidx : (X.toList.take q).length - u.length = r - 1 := by omega
        rw [hidx, List.getElem?_eq_getElem
          (by rw [List.length_take, Nat.min_eq_left hr_le]; omega)] at hget
        exact Option.some.inj hget
      rw [← hlast]; exact (List.take_prefix r X.toList).subset (List.getElem_mem _)
    rw [hX_list, List.mem_reverse] at hX_mem
    obtain ⟨idx, hidx, hceq⟩ := List.mem_iff_getElem.mp hX_mem
    have hlt := hPσ idx (by simpa using hidx)
    rw [Array.getElem_toList] at hceq
    omega
  obtain ⟨hnd, hlen, hmem, hflat_cost⟩ := flattenSMALoop_spec P.size σ L (by omega) hL_lt
    (fun q hq => (hL_spec q (by omega)).1) 0 [] (Nat.zero_le _) List.nodup_nil
    (fun _ h => (by cases h)) (fun _ _ => by simp)
  simp only [List.length_nil, Nat.zero_add, List.drop_zero, Nat.sub_zero] at hlen hflat_cost
  refine ⟨hnd, by omega, by simp at hrev_cost; omega, fun q hq c hc => ?_⟩
  set key := smaEdgeKey P.size σ q c hq hc
  set entries := (flattenSMALoop P.size σ L 0 []).val
  -- Helper connecting `entries.lookup key` to membership when `(entries.map Prod.fst).Nodup`.
  have hlk_iff : ∀ r, entries.lookup key = some r ↔ (key, r) ∈ entries := by
    intro r
    have hgo : ∀ (l : List (Fin ((P.size + 1) * (σ + 1)) × ℕ)),
        (l.map Prod.fst).Nodup → (l.lookup key = some r ↔ (key, r) ∈ l) := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        intro hnd_l
        simp only [List.map_cons, List.nodup_cons] at hnd_l
        simp only [List.lookup, List.mem_cons]
        by_cases hk : key = p.1
        · rw [← hk] at hnd_l ⊢
          simp only [beq_self_eq_true, Option.some.injEq]
          constructor
          · rintro rfl; exact Or.inl (Prod.ext hk rfl)
          · rintro (heq | hps)
            · exact (Prod.mk.inj heq).2.symm
            · exact absurd (List.mem_map_of_mem hps) hnd_l.1
        · simp only [beq_eq_false_iff_ne.mpr hk]
          rw [ih hnd_l.2]
          exact ⟨Or.inr, fun h => h.resolve_left fun heq => hk (Prod.mk.inj heq).1⟩
    exact hgo entries hnd
  by_cases hpos : smaStep P.toList.reverse q c > 0
  · simp only [hpos, ↓reduceIte]
    rw [hlk_iff, hmem]
    refine ⟨q, hq, c, hc, rfl, ?_⟩
    rw [(hL_spec q (by omega)).2, hX_list]
    exact ⟨rfl, hpos⟩
  · simp only [hpos, ↓reduceIte]
    cases hl : entries.lookup key with
    | none => rfl
    | some r =>
      have hm := (hlk_iff r).mp hl
      obtain ⟨q', hq', c', hc', hkeq, hLmem⟩ := (hmem key r).mp hm
      obtain ⟨rfl, rfl⟩ := smaEdgeKey_inj hkeq
      obtain ⟨hr_eq, hr_pos⟩ := (hL_spec q (by omega)).2 c r |>.mp hLmem
      rw [hX_list] at hr_eq
      omega

/-- Static `O(|P|)`-word String Matching Automaton `SMA(P^R)` backed by a single `FKSDict`. -/
structure SMAIndex (σ : ℕ) where
  /-- Pattern length `m = |P|`. -/
  patLen : ℕ
  /-- Single FKS dictionary storing all `≤ 2 * m` non-zero transitions `(q, c) ↦ r`. -/
  trans : FKSDict ((patLen + 1) * (σ + 1)) ℕ

/-- Word space of `SMAIndex` (`≤ 24 * m + 12` words). -/
@[expose] def SMAIndex.wordSpace {σ : ℕ} (sma : SMAIndex σ) : ℕ :=
  sma.trans.wordSpace + 2

/-- Validity invariant of `SMAIndex σ` for pattern `P` over `[0, σ)`. -/
@[expose] def SMAIndex.Valid {σ : ℕ} (sma : SMAIndex σ) (P : Array ℕ) : Prop :=
  sma.patLen = P.size ∧
  (∀ i (hi : i < P.size), P[i]'hi < σ) ∧
  sma.wordSpace ≤ 24 * P.size + 12 ∧
  ∀ q, q ≤ P.size → ∀ (hq_pat : q ≤ sma.patLen) (c : ℕ) (hc : c < σ + 1),
    (sma.trans.lookup (smaEdgeKey sma.patLen σ q c hq_pat hc)).val =
      if smaStep P.toList.reverse q c > 0 then some (smaStep P.toList.reverse q c) else none

private theorem sma_find?_map_snd_eq_lookup {α β : Type*} [DecidableEq α] (k : α) :
    ∀ l : List (α × β),
      Option.map Prod.snd (l.find? fun kv => decide (kv.1 = k)) = l.lookup k
  | [] => rfl
  | (a, b) :: rest => by
    by_cases h : a = k
    · subst h; simp
    · have hne : (k == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [List.find?, List.lookup, h, hne, sma_find?_map_snd_eq_lookup k rest]

/-- **Las Vegas `SMA(P^R)` Construction** (`O(m)` expected time, `O(m)` space, independent of `σ`):
runs deterministic `buildSMADet` in `≤ 24 * m + 20` steps and constructs one `FKSDict` over the
`≤ 2 * m` non-zero transitions in `≤ 4 * m + 4` expected seed draws and `≤ 8 * m` expected hash
evaluations; every returned description materializes in `≤ 36 * m + 14` deterministic steps to a
valid `≤ 24 * m + 12`-word `SMAIndex`. -/
theorem buildSMA_lasVegas_spec (P : Array ℕ) (σ fuel : ℕ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ) :
    let det := buildSMADet P σ
    let F := carterWegmanFamily ((P.size + 1) * (σ + 1))
    det.cost ≤ 24 * P.size + 20 ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
      (PerfectHashing.build F fuel (det.val.map Prod.fst)) ≤
      ((4 * P.size + 4 : ℕ) : ℝ≥0∞) ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
      (PerfectHashing.build F fuel (det.val.map Prod.fst)) ≤
      ((8 * P.size : ℕ) : ℝ≥0∞) ∧
    OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel (det.val.map Prod.fst)) none ≤
      ((2 * P.size + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
    ∀ D, some D ∈ (OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel (det.val.map Prod.fst))).support →
      let mat := materializeFKSDict D det.val
      (⟨P.size, mat.val⟩ : SMAIndex σ).Valid P ∧
      mat.cost ≤ 36 * P.size + 14 := by
  obtain ⟨hnd, hlen, hdet_cost, hlk⟩ := buildSMADet_spec P σ hPσ
  obtain ⟨hdraw, heval, hfail, hmat⟩ := buildFKSDict_lasVegas_spec fuel (buildSMADet P σ).val hnd
  refine ⟨hdet_cost, ?_, ?_, ?_, fun D hD => ?_⟩
  · refine le_trans hdraw ?_
    have hle : 2 * ((buildSMADet P σ).val.length - 1 + 2) ≤ 4 * P.size + 4 := by omega
    calc 2 * (((buildSMADet P σ).val.length - 1 + 2 : ℕ) : ℝ≥0∞)
        = ((2 * ((buildSMADet P σ).val.length - 1 + 2) : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((4 * P.size + 4 : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
  · refine le_trans heval ?_
    have hle : 4 * (buildSMADet P σ).val.length ≤ 8 * P.size := by omega
    calc 4 * (((buildSMADet P σ).val.length : ℕ) : ℝ≥0∞)
        = ((4 * (buildSMADet P σ).val.length : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((8 * P.size : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
  · refine le_trans hfail ?_
    have hle : (buildSMADet P σ).val.length - 1 + 2 ≤ 2 * P.size + 2 := by omega
    exact mul_le_mul_left (by exact_mod_cast hle) (2⁻¹ ^ fuel)
  · obtain ⟨hdict_val, hmat_cost⟩ := hmat D hD
    refine ⟨⟨rfl, hPσ, ?_, fun q hq _ c hc => ?_⟩, by omega⟩
    · unfold SMAIndex.wordSpace; dsimp only; have := hdict_val.2.2; omega
    · dsimp only
      rw [hdict_val.2.1 (smaEdgeKey P.size σ q c hq hc), sma_find?_map_snd_eq_lookup,
        hlk q hq c hc]

/-- Existence of a valid `O(|P|)`-word `SMAIndex` for any pattern `P` over `[0, σ)`. -/
theorem exists_valid_smaIndex (P : Array ℕ) (σ : ℕ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ) :
    ∃ sma : SMAIndex σ, sma.Valid P := by
  obtain ⟨hnd, hlen, _, hlk⟩ := buildSMADet_spec P σ hPσ
  obtain ⟨d, hd_val⟩ := exists_valid_fksDict (buildSMADet P σ).val hnd
  refine ⟨⟨P.size, d⟩, rfl, hPσ, ?_, fun q hq _ c hc => ?_⟩
  · unfold SMAIndex.wordSpace; dsimp only; have := hd_val.2.2; omega
  · dsimp only
    rw [hd_val.2.1 (smaEdgeKey P.size σ q c hq hc), sma_find?_map_snd_eq_lookup, hlk q hq c hc]

/-- Advance one step in `SMA(P^R)` in `≤ 8` worst-case steps. -/
def SMAIndex.step {σ : ℕ} (sma : SMAIndex σ) (q c : ℕ) : CostM ℕ :=
  if hq : q ≤ sma.patLen then
    if hc : c < σ + 1 then
      (sma.trans.lookup (smaEdgeKey sma.patLen σ q c hq hc)).bind fun res =>
        CostM.charge 2 (res.getD 0)
    else CostM.charge 2 0
  else CostM.charge 2 0

private theorem SMAIndex.step_spec {σ : ℕ} {sma : SMAIndex σ} {P : Array ℕ}
    (hval : sma.Valid P) {q : ℕ} (hq : q ≤ P.size) (c : ℕ) :
    (sma.step q c).val = smaStep P.toList.reverse q c ∧ (sma.step q c).cost ≤ 8 := by
  obtain ⟨hlen, hPσ, _, hlk⟩ := hval
  unfold SMAIndex.step
  have hq' : q ≤ sma.patLen := by omega
  simp only [hq', ↓reduceDIte]
  by_cases hc : c < σ + 1
  · simp only [hc, ↓reduceDIte, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
      CostM.cost_charge]
    have hl := hlk q hq hq' c hc
    have hcost := sma.trans.lookup_cost_le (smaEdgeKey sma.patLen σ q c hq' hc)
    rw [hl]
    refine ⟨?_, by omega⟩
    by_cases hpos : smaStep P.toList.reverse q c > 0
    · simp only [hpos, ↓reduceIte, Option.getD_some]
    · simp only [hpos, ↓reduceIte, Option.getD_none]; omega
  · simp only [hc, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨?_, by omega⟩
    symm
    by_contra hne0
    have hr_pos : 0 < smaStep P.toList.reverse q c := Nat.pos_of_ne_zero hne0
    have hr_le : smaStep P.toList.reverse q c ≤ P.toList.reverse.length :=
      smaStep_le_len _ _ _
    have hr_le_q : smaStep P.toList.reverse q c ≤ q + 1 :=
      smaStep_le_succ _ (by simp; omega) c
    have hsuf := longestNodeSuffix_suffix [P.toList.reverse] (P.toList.reverse.take q ++ [c])
    rw [← nextMove_eq_longestNodeSuffix, nextMove_singleton_eq_take] at hsuf
    obtain ⟨u, hu⟩ := hsuf
    set r := smaStep P.toList.reverse q c
    have htkq : (P.toList.reverse.take q).length = q := by
      rw [List.length_take, Nat.min_eq_left (by simp; omega)]
    have hu_len : u.length = (P.toList.reverse.take q).length + 1 - r := by
      have := congrArg List.length hu
      simp only [List.length_append, List.length_take, List.length_singleton,
        Nat.min_eq_left hr_le, Nat.min_eq_left (by simp; omega : q ≤ P.toList.reverse.length)]
        at this
      omega
    have hget := congrArg (·[(P.toList.reverse.take q).length]?) hu
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp),
      Nat.sub_self, List.getElem?_cons_zero] at hget
    have hidx : (P.toList.reverse.take q).length - u.length = r - 1 := by omega
    rw [hidx, List.getElem?_eq_getElem (by rw [List.length_take, Nat.min_eq_left hr_le]; omega)]
      at hget
    have hc_mem : c ∈ P.toList := by
      have h1 : (P.toList.reverse.take r)[r - 1]'(by
          rw [List.length_take, Nat.min_eq_left hr_le]; omega) ∈ P.toList.reverse :=
        (List.take_prefix r P.toList.reverse).subset (List.getElem_mem _)
      rw [Option.some.inj hget, List.mem_reverse] at h1
      exact h1
    obtain ⟨idx, hidx_lt, hceq⟩ := List.mem_iff_getElem.mp hc_mem
    have hlt := hPσ idx (by simpa using hidx_lt)
    rw [Array.getElem_toList] at hceq
    omega

private def smaWalk {σ : ℕ} (sma : SMAIndex σ) (q : ℕ) : List ℕ → CostM ℕ
  | [] => CostM.charge 1 q
  | c :: rest =>
    (sma.step q c).bind fun q' =>
      (smaWalk sma q' rest).bind fun out => CostM.charge 2 out

private theorem smaWalk_spec {σ : ℕ} {sma : SMAIndex σ} {P : Array ℕ}
    (hval : sma.Valid P) :
    ∀ (W : List ℕ) (q : ℕ), q ≤ P.size →
      (smaWalk sma q W).val = W.foldl (smaStep P.toList.reverse) q ∧
      (smaWalk sma q W).cost ≤ 10 * W.length + 1 := by
  intro W
  induction W with
  | nil => intro q _; simp [smaWalk]
  | cons c rest ih =>
    intro q hq
    simp only [smaWalk, CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
      List.foldl_cons, List.length_cons]
    obtain ⟨hs_val, hs_cost⟩ := sma.step_spec hval hq c
    have hq'_le : (sma.step q c).val ≤ P.size := by
      rw [hs_val]; have := smaStep_le_len P.toList.reverse q c; simpa using this
    obtain ⟨hw_val, hw_cost⟩ := ih _ hq'_le
    rw [hs_val] at hw_val hw_cost ⊢
    exact ⟨hw_val, by omega⟩

/-- Compute `longestSuffixStartingAt P.toList (S ++ V)` from `q0 = longestSuffixStartingAt P V`
by walking `S.reverse` through `SMA(P^R)` in `≤ 12 * S.length + 5` worst-case steps. -/
def SMAIndex.queryLongestSuffix {σ : ℕ} (sma : SMAIndex σ) (S : List ℕ) (q0 : ℕ) : CostM ℕ :=
  (reverseCost S).bind fun sRev =>
    (smaWalk sma q0 sRev).bind fun out => CostM.charge 2 out

/-- Exact correctness and worst-case `O(|S|)` step bound of `SMAIndex.queryLongestSuffix`. -/
theorem SMAIndex.queryLongestSuffix_spec {σ : ℕ} {sma : SMAIndex σ} {P : Array ℕ}
    (hval : sma.Valid P) (S V : List ℕ) :
    let res := sma.queryLongestSuffix S (longestSuffixStartingAt P.toList V)
    res.val = longestSuffixStartingAt P.toList (S ++ V) ∧
    res.cost ≤ 12 * S.length + 5 := by
  unfold SMAIndex.queryLongestSuffix
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  obtain ⟨hrev_val, hrev_cost⟩ := reverseCost_spec S
  have hq0 : longestSuffixStartingAt P.toList V ≤ P.size := by
    simpa using longestSuffixStartingAt_le_length P.toList V
  obtain ⟨hw_val, hw_cost⟩ := smaWalk_spec hval (reverseCost S).val _ hq0
  rw [hrev_val] at hw_val hw_cost ⊢
  rw [List.length_reverse] at hw_cost
  exact ⟨hw_val.trans (foldl_smaStep_eq_longestSuffix P.toList S V), by omega⟩

end Papers.arxiv_2508_05124
