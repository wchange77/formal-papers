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

public import Papers.arxiv_2508_05124.MatchingStats
public import Papers.arxiv_2508_05124.YFastTrie

/-!
# Laminar SA-Interval Disjointification and Short-String Matchers

Linear-time monotonic-stack disjointification of laminar sorted suffix-array intervals (`TREE(P)`
and `TREE_S(P)` of Section 3.1–3.2 of `arXiv:2508.05124`), `O(log log n)` predecessor interval
queries via `YFastTrie`, the laminar suffix-array subsequence lemma, and `O(|S|^2)` exact
short-string prefix/suffix matchers.

## Main definitions

* `LaminarSorted`, `lastCovering`, `DisjointSorted`, `firstCovering`: laminar and disjoint sorted
  SA-interval specifications.
* `disjointDecompose`: `O(r)` monotonic-stack conversion into `≤ 2 * r` strictly sorted disjoint
  intervals `(Fin n × (ℕ × ℕ))`.
* `queryIntervalTrie`: `O(log log n)` worst-case interval lookup via `YFastTrie.predecessor`.
* `naiveLongestSuffix`, `naiveLongestPrefix`, `reverseCost`: `O(|S|^2)` / `O(|S|)` short-string
  helpers.

## Main results

* `disjointDecompose_spec`: size `≤ 2 * r`, cost `≤ 12 * r + 4`, strict disjointness, and exact
  `lastCovering` equivalence.
* `queryIntervalTrie_spec`: `O(log log n)` worst-case query returning exact `lastCovering`.
* `matchingStats_subseq_laminar`: any lexicographically increasing list of suffixes of `P`
  produces a `LaminarSorted` interval list whose `lastCovering` gives the longest matching suffix.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Laminar Sorted Interval Lists and `lastCovering` -/

/-- A list of closed intervals `(lo, hi, val)` in `[0, n)` is *laminar sorted* if every interval
satisfies `lo ≤ hi < n` and for any `a` preceding `b`, either `a` lies strictly left of `b`
(`a.2.1 < b.1`) or `b` is nested inside `a` (`a.1 ≤ b.1 ∧ b.2.1 ≤ a.2.1`). -/
@[expose] def LaminarSorted (n : ℕ) (ivs : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ iv ∈ ivs, iv.1 ≤ iv.2.1 ∧ iv.2.1 < n) ∧
  ivs.Pairwise fun a b => a.2.1 < b.1 ∨ (a.1 ≤ b.1 ∧ b.2.1 ≤ a.2.1)

/-- Value associated with the last (deepest) interval in `ivs` covering index `r`. -/
@[expose] def lastCovering : List (ℕ × ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (lo, hi, v) :: rest, r =>
    match lastCovering rest r with
    | some x => some x
    | none => if lo ≤ r ∧ r ≤ hi then some v else none

theorem lastCovering_append_singleton (ivs : List (ℕ × ℕ × ℕ)) (iv : ℕ × ℕ × ℕ) (r : ℕ) :
    lastCovering (ivs ++ [iv]) r =
      if iv.1 ≤ r ∧ r ≤ iv.2.1 then some iv.2.2 else lastCovering ivs r := by
  induction ivs with
  | nil => simp [lastCovering]
  | cons a rest ih =>
    simp only [List.cons_append, lastCovering, ih]
    by_cases h : iv.1 ≤ r ∧ r ≤ iv.2.1
    · simp [h]
    · simp [h]

/-- A list of disjoint intervals `(lo, hi, val)` in `[0, n)` is strictly sorted and pairwise
disjoint if each has `lo ≤ hi < n` and consecutive intervals satisfy `a.hi < b.lo`. -/
@[expose] def DisjointSorted (n : ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ iv ∈ L, iv.1 ≤ iv.2.1 ∧ iv.2.1 < n) ∧
  L.Pairwise fun a b => a.2.1 < b.1

/-- First (and by disjointness, unique) interval in `L` covering `r`. -/
@[expose] def firstCovering : List (ℕ × ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (lo, hi, v) :: rest, r =>
    if lo ≤ r ∧ r ≤ hi then some v else firstCovering rest r

theorem firstCovering_append (L₁ L₂ : List (ℕ × ℕ × ℕ)) (r : ℕ) :
    firstCovering (L₁ ++ L₂) r =
      match firstCovering L₁ r with
      | some v => some v
      | none => firstCovering L₂ r := by
  induction L₁ with
  | nil => simp [firstCovering]
  | cons a rest ih =>
    simp only [List.cons_append, firstCovering]
    split_ifs <;> simp [ih]

theorem firstCovering_eq_none_of_forall {L : List (ℕ × ℕ × ℕ)} {r : ℕ}
    (h : ∀ iv ∈ L, ¬(iv.1 ≤ r ∧ r ≤ iv.2.1)) : firstCovering L r = none := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [firstCovering]
    have hna := h a (List.mem_cons_self ..)
    simp only [hna, ↓reduceIte]
    exact ih fun iv hiv => h iv (List.mem_cons_of_mem _ hiv)

theorem firstCovering_eq_some_iff {n : ℕ} {L : List (ℕ × ℕ × ℕ)} (hd : DisjointSorted n L)
    (r v : ℕ) :
    firstCovering L r = some v ↔ ∃ iv ∈ L, iv.1 ≤ r ∧ r ≤ iv.2.1 ∧ iv.2.2 = v := by
  induction L with
  | nil => simp [firstCovering]
  | cons a rest ih =>
    rcases a with ⟨lo, hi, val⟩
    obtain ⟨hall, hpw⟩ := hd
    obtain ⟨ha_rel, hpw_rest⟩ := List.pairwise_cons.mp hpw
    have hd_rest : DisjointSorted n rest :=
      ⟨fun iv hiv => hall iv (List.mem_cons_of_mem _ hiv), hpw_rest⟩
    simp only [firstCovering, List.mem_cons]
    by_cases hc : lo ≤ r ∧ r ≤ hi
    · simp only [hc.1, hc.2, and_self, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; exact ⟨(lo, hi, val), Or.inl rfl, hc.1, hc.2, h⟩
      · rintro ⟨iv, rfl | hiv, h1, h2, hv⟩
        · exact hv
        · have := ha_rel iv hiv; dsimp only at this; omega
    · simp only [hc, ↓reduceIte, ih hd_rest]
      constructor
      · rintro ⟨iv, hiv, h1, h2, hv⟩; exact ⟨iv, Or.inr hiv, h1, h2, hv⟩
      · rintro ⟨iv, rfl | hiv, h1, h2, hv⟩
        · exact absurd ⟨h1, h2⟩ hc
        · exact ⟨iv, hiv, h1, h2, hv⟩

theorem firstCovering_eq_none_iff {n : ℕ} {L : List (ℕ × ℕ × ℕ)} (hd : DisjointSorted n L)
    (r : ℕ) :
    firstCovering L r = none ↔ ∀ iv ∈ L, ¬(iv.1 ≤ r ∧ r ≤ iv.2.1) := by
  constructor
  · intro hnone iv hiv hcov
    have hsome := (firstCovering_eq_some_iff hd r iv.2.2).mpr ⟨iv, hiv, hcov.1, hcov.2, rfl⟩
    rw [hnone] at hsome; cases hsome
  · exact firstCovering_eq_none_of_forall

/-! ## Monotonic-Stack Linear-Time Disjointification (`disjointDecompose`) -/

private def popUntil (n lo : ℕ) (out : Array (Fin n × (ℕ × ℕ))) :
    List (ℕ × ℕ × ℕ) → CostM (Array (Fin n × (ℕ × ℕ)) × List (ℕ × ℕ × ℕ))
  | [] => CostM.charge 1 (out, [])
  | (s, e, v) :: rest =>
    if e < lo then
      let out' := if h : s ≤ e ∧ e < n then out.push (⟨s, by omega⟩, (e, v)) else out
      (popUntil n lo out' rest).bind fun res => CostM.charge 3 res
    else
      CostM.charge 1 (out, (s, e, v) :: rest)

private def flushStack (n : ℕ) (out : Array (Fin n × (ℕ × ℕ))) :
    List (ℕ × ℕ × ℕ) → CostM (Array (Fin n × (ℕ × ℕ)))
  | [] => CostM.charge 1 out
  | (s, e, v) :: rest =>
    let out' := if h : s ≤ e ∧ e < n then out.push (⟨s, by omega⟩, (e, v)) else out
    (flushStack n out' rest).bind fun res => CostM.charge 3 res

private def decompLoop (n : ℕ) (ivs : Array (ℕ × ℕ × ℕ)) (i : ℕ)
    (out : Array (Fin n × (ℕ × ℕ))) (stk : List (ℕ × ℕ × ℕ)) :
    CostM (Array (Fin n × (ℕ × ℕ))) :=
  if h : i < ivs.size then
    let iv := ivs[i]'h
    let lo := iv.1; let hi := iv.2.1; let val := iv.2.2
    (popUntil n lo out stk).bind fun (out1, stk1) =>
      match stk1 with
      | [] =>
        (decompLoop n ivs (i + 1) out1 [(lo, hi, val)]).bind fun res => CostM.charge 3 res
      | (s, e, v) :: rest =>
        let out2 := if hs : s < lo ∧ lo - 1 < n then out1.push (⟨s, by omega⟩, (lo - 1, v))
          else out1
        let stk2 := (lo, hi, val) :: (hi + 1, e, v) :: rest
        (decompLoop n ivs (i + 1) out2 stk2).bind fun res => CostM.charge 4 res
  else
    flushStack n out stk
termination_by ivs.size - i

/-- Convert a `LaminarSorted n` array of `r` intervals into `≤ 2 * r` strictly sorted pairwise
disjoint intervals `(Fin n × (ℕ × ℕ))` in deterministic `O(r)` (`≤ 12 * r + 4`) steps. -/
def disjointDecompose (n : ℕ) (ivs : Array (ℕ × ℕ × ℕ)) : CostM (Array (Fin n × (ℕ × ℕ))) :=
  decompLoop n ivs 0 #[] []

/-- Convert an array of `Fin n × (ℕ × ℕ)` disjoint intervals to raw `(lo, hi, val)` triples. -/
@[expose] def outToIvs {n : ℕ} (out : Array (Fin n × (ℕ × ℕ))) : List (ℕ × ℕ × ℕ) :=
  out.toList.map fun p => (p.1.val, p.2.1, p.2.2)

private def stkToIvs (stk : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  stk.filter fun f => decide (f.1 ≤ f.2.1)

private def liveIvs {n : ℕ} (out : Array (Fin n × (ℕ × ℕ))) (stk : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ) :=
  outToIvs out ++ stkToIvs stk

private def StackOk (n : ℕ) (stk : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ f ∈ stk, f.1 ≤ f.2.1 + 1 ∧ f.2.1 < n) ∧
  stk.Pairwise fun a b => a.2.1 < b.1

private def StackAdj : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.1 = a.2.1 + 1 ∧ StackAdj (b :: rest)

private theorem stkToIvs_sub {stk : List (ℕ × ℕ × ℕ)} :
    ∀ iv ∈ stkToIvs stk, iv ∈ stk ∧ iv.1 ≤ iv.2.1 := by
  intro iv hiv
  simp only [stkToIvs, List.mem_filter, decide_eq_true_eq] at hiv
  exact hiv

private theorem popUntil_spec (n lo : ℕ) :
    ∀ (stk : List (ℕ × ℕ × ℕ)) (out : Array (Fin n × (ℕ × ℕ))),
      StackOk n stk → StackAdj stk →
      (∀ top rest, stk = top :: rest → top.1 ≤ lo) →
      let res := popUntil n lo out stk
      liveIvs res.val.1 res.val.2 = liveIvs out stk ∧
      StackOk n res.val.2 ∧
      StackAdj res.val.2 ∧
      (∀ top rest, res.val.2 = top :: rest → top.1 ≤ lo ∧ lo ≤ top.2.1) ∧
      (∀ f ∈ res.val.2, f ∈ stk) ∧
      (∀ y ∈ outToIvs res.val.1, y ∈ outToIvs out ∨ y.2.1 < lo) ∧
      res.val.1.size + res.val.2.length ≤ out.size + stk.length ∧
      res.val.2.length ≤ stk.length ∧
      res.cost ≤ 3 * (stk.length - res.val.2.length) + 1 := by
  intro stk
  induction stk with
  | nil =>
    intro out _ _ _
    simp only [popUntil, CostM.val_charge, CostM.cost_charge, StackOk, StackAdj, List.not_mem_nil,
      false_implies, implies_true, List.Pairwise.nil, and_self, reduceCtorEq, List.length_nil,
      Nat.add_zero, le_rfl, Nat.sub_self, Nat.mul_zero, Nat.zero_add, true_and]
    exact ⟨fun _ h => Or.inl h, trivial⟩
  | cons f rest ih =>
    rcases f with ⟨s, e, v⟩
    intro out hok hadj htop_le
    obtain ⟨hall, hpw⟩ := hok
    obtain ⟨_, hpw_rest⟩ := List.pairwise_cons.mp hpw
    have hf_ok := hall (s, e, v) (List.mem_cons_self ..)
    have hrest_ok : StackOk n rest :=
      ⟨fun g hg => hall g (List.mem_cons_of_mem _ hg), hpw_rest⟩
    have hrest_adj : StackAdj rest := by
      cases rest with
      | nil => trivial
      | cons b bs => exact hadj.2
    by_cases hlt : e < lo
    · have hrest_top : ∀ top rs, rest = top :: rs → top.1 ≤ lo := by
        intro top rs hreq
        subst hreq
        have h1 : top.1 = e + 1 := hadj.1
        omega
      set out' := if h : s ≤ e ∧ e < n then out.push (⟨s, by omega⟩, (e, v)) else out
      have hstep : popUntil n lo out ((s, e, v) :: rest) =
          (popUntil n lo out' rest).bind fun res => CostM.charge 3 res := by
        conv_lhs => unfold popUntil
        simp only [hlt, ↓reduceIte]
        rfl
      obtain ⟨hlive, hok', hadj', htop', hsub', hout', hsz', hlen', hcost'⟩ :=
        ih out' hrest_ok hrest_adj hrest_top
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      have hlive_eq : liveIvs out' rest = liveIvs out ((s, e, v) :: rest) := by
        unfold liveIvs outToIvs stkToIvs
        by_cases hse : s ≤ e
        · have hen : e < n := hf_ok.2
          simp only [out', hse, hen, and_self, ↓reduceDIte, Array.toList_push, List.map_append,
            List.map_singleton, List.filter_cons, decide_true, ↓reduceIte,
            List.append_assoc, List.singleton_append]
        · have hcond : ¬(s ≤ e ∧ e < n) := fun h => hse h.1
          simp only [out', hcond, ↓reduceDIte, List.filter_cons, decide_eq_false hse,
            Bool.false_eq_true, ↓reduceIte]
      have hout'_sub : ∀ y ∈ outToIvs out', y ∈ outToIvs out ∨ y.2.1 < lo := by
        intro y hy
        dsimp only [out', outToIvs] at hy
        split_ifs at hy with hcond
        · simp only [Array.toList_push, List.map_append, List.map_singleton, List.mem_append,
            List.mem_singleton] at hy
          rcases hy with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr hlt
        · exact Or.inl hy
      have hout'_sz : out'.size ≤ out.size + 1 := by dsimp only [out']; split_ifs <;> simp
      refine ⟨hlive.trans hlive_eq, hok', hadj', htop',
        fun g hg => List.mem_cons_of_mem _ (hsub' g hg),
        fun y hy => (hout' y hy).elim (hout'_sub y) Or.inr,
        by simp; omega, by simp; omega, by simp; omega⟩
    · have hstep : popUntil n lo out ((s, e, v) :: rest) =
          CostM.charge 1 (out, (s, e, v) :: rest) := by
        conv_lhs => unfold popUntil
        simp only [hlt, ↓reduceIte]
      dsimp only
      rw [hstep]
      simp only [CostM.val_charge, CostM.cost_charge]
      refine ⟨trivial, ⟨hall, hpw⟩, hadj, fun top rs heq => ?_, fun g hg => hg,
        fun y hy => Or.inl hy, le_rfl, le_rfl, by omega⟩
      have h1 : top = (s, e, v) := (List.cons.inj heq).1.symm
      subst h1
      exact ⟨htop_le (s, e, v) rest rfl, by dsimp only; omega⟩

private theorem flushStack_spec (n : ℕ) :
    ∀ (stk : List (ℕ × ℕ × ℕ)) (out : Array (Fin n × (ℕ × ℕ))),
      StackOk n stk →
      let res := flushStack n out stk
      outToIvs res.val = liveIvs out stk ∧
      res.val.size ≤ out.size + stk.length ∧
      res.cost ≤ 3 * stk.length + 1 := by
  intro stk
  induction stk with
  | nil => intro out _; simp [flushStack, liveIvs, stkToIvs]
  | cons f rest ih =>
    rcases f with ⟨s, e, v⟩
    intro out hok
    obtain ⟨hall, hpw⟩ := hok
    obtain ⟨_, hpw_rest⟩ := List.pairwise_cons.mp hpw
    have hf_ok := hall (s, e, v) (List.mem_cons_self ..)
    have hrest_ok : StackOk n rest :=
      ⟨fun g hg => hall g (List.mem_cons_of_mem _ hg), hpw_rest⟩
    set out' := if h : s ≤ e ∧ e < n then out.push (⟨s, by omega⟩, (e, v)) else out
    have hstep : flushStack n out ((s, e, v) :: rest) =
        (flushStack n out' rest).bind fun res => CostM.charge 3 res := by
      conv_lhs => unfold flushStack
    obtain ⟨hlive, hsz, hcost⟩ := ih out' hrest_ok
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    have hlive_eq : liveIvs out' rest = liveIvs out ((s, e, v) :: rest) := by
      unfold liveIvs outToIvs stkToIvs
      by_cases hse : s ≤ e
      · have hen : e < n := hf_ok.2
        simp only [out', hse, hen, and_self, ↓reduceDIte, Array.toList_push, List.map_append,
          List.map_singleton, List.filter_cons, decide_true, ↓reduceIte,
          List.append_assoc, List.singleton_append]
      · have hcond : ¬(s ≤ e ∧ e < n) := fun h => hse h.1
        simp only [out', hcond, ↓reduceDIte, List.filter_cons, decide_eq_false hse,
          Bool.false_eq_true, ↓reduceIte]
    have hout'_sz : out'.size ≤ out.size + 1 := by dsimp only [out']; split_ifs <;> simp
    exact ⟨hlive.trans hlive_eq, by simp; omega, by simp; omega⟩

private def DecompInv (n : ℕ) (ivs : Array (ℕ × ℕ × ℕ)) (i : ℕ)
    (out : Array (Fin n × (ℕ × ℕ))) (stk : List (ℕ × ℕ × ℕ)) : Prop :=
  DisjointSorted n (liveIvs out stk) ∧
  StackOk n stk ∧
  StackAdj stk ∧
  (∀ top rest, stk = top :: rest → ∀ j (hj : j < ivs.size), i ≤ j → top.1 ≤ (ivs[j]'hj).1) ∧
  (∀ iv ∈ outToIvs out, ∀ j (hj : j < ivs.size), i ≤ j → iv.2.1 < (ivs[j]'hj).1) ∧
  (∀ f ∈ stk, ∀ j (hj : j < ivs.size), i ≤ j → f.2.1 < (ivs[j]'hj).1 ∨ (ivs[j]'hj).2.1 ≤ f.2.1) ∧
  (∀ r, firstCovering (liveIvs out stk) r = lastCovering (ivs.toList.take i) r)

private theorem decompLoop_spec (n : ℕ) (ivs : Array (ℕ × ℕ × ℕ))
    (hlam : LaminarSorted n ivs.toList) :
    ∀ i out stk, i ≤ ivs.size → DecompInv n ivs i out stk →
      let res := decompLoop n ivs i out stk
      DisjointSorted n (outToIvs res.val) ∧
      (∀ r, firstCovering (outToIvs res.val) r = lastCovering ivs.toList r) ∧
      res.val.size ≤ out.size + stk.length + 2 * (ivs.size - i) ∧
      res.cost ≤ 3 * stk.length + 12 * (ivs.size - i) + 4 := by
  obtain ⟨hlam_bounds, hlam_pw⟩ := hlam
  intro i
  induction hrem : ivs.size - i generalizing i with
  | zero =>
    intro out stk hi hinv
    have hieq : i = ivs.size := by omega
    subst hieq
    have h0 : decompLoop n ivs ivs.size out stk = flushStack n out stk := by
      conv_lhs => unfold decompLoop
      simp only [lt_irrefl, ↓reduceDIte]
    dsimp only
    rw [h0]
    obtain ⟨hd, hok, _, _, _, _, hcov⟩ := hinv
    obtain ⟨hlive, hsz, hcost⟩ := flushStack_spec n stk out hok
    rw [hlive]
    refine ⟨hd, fun r => ?_, by omega, by omega⟩
    rw [hcov r, List.take_of_length_le (by simp)]
  | succ rem ih =>
    intro out stk hi hinv
    have hilt : i < ivs.size := by omega
    set iv := ivs[i]'hilt
    set lo := iv.1; set hi' := iv.2.1; set val := iv.2.2
    have hiv_mem : iv ∈ ivs.toList := by
      dsimp only [iv]; rw [← Array.getElem_toList]; exact List.getElem_mem _
    obtain ⟨hlo_hi, hhi_n⟩ := hlam_bounds iv hiv_mem
    have hlo_hi' : lo ≤ hi' := hlo_hi
    have hhi_n' : hi' < n := hhi_n
    obtain ⟨hd, hok, hadj, htop_le, hout_lt, hstk_lam, hcov⟩ := hinv
    obtain ⟨hpop_live, hpop_ok, hpop_adj, hpop_top, hstk1_sub, hout1_sub,
        hpop_sz, hpop_len, hpop_cost⟩ :=
      popUntil_spec n lo stk out hok hadj (fun top rest h => htop_le top rest h i hilt le_rfl)
    set popRes := (popUntil n lo out stk).val
    set out1 := popRes.1; set stk1 := popRes.2
    have hd1 : DisjointSorted n (liveIvs out1 stk1) := hpop_live.symm ▸ hd
    have hcov1 : ∀ r, firstCovering (liveIvs out1 stk1) r = lastCovering (ivs.toList.take i) r :=
      fun r => by rw [hpop_live]; exact hcov r
    have hout1_lt : ∀ x ∈ outToIvs out1, x.2.1 < lo := fun x hx =>
      (hout1_sub x hx).elim (fun h => hout_lt x h i hilt le_rfl) id
    have hfuture : ∀ j (hj : j < ivs.size), i + 1 ≤ j →
        hi' < (ivs[j]'hj).1 ∨ (lo ≤ (ivs[j]'hj).1 ∧ (ivs[j]'hj).2.1 ≤ hi') := by
      intro j hj hge
      have h := List.pairwise_iff_getElem.mp hlam_pw i j (by simpa using hilt) (by simpa using hj)
        (by omega)
      simpa [iv, lo, hi', Array.getElem_toList] using h
    have htake_succ : ivs.toList.take (i + 1) = ivs.toList.take i ++ [iv] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hilt), Array.getElem_toList]
    have hout1_future : ∀ x ∈ outToIvs out1, ∀ j (hj : j < ivs.size), i + 1 ≤ j →
        x.2.1 < (ivs[j]'hj).1 := by
      intro x hx j hj hge
      have hx_lo := hout1_lt x hx
      rcases hfuture j hj hge with h1 | h2 <;> omega
    cases hstk1_eq : stk1 with
    | nil =>
      have hstep : decompLoop n ivs i out stk =
          (popUntil n lo out stk).bind fun p =>
            (decompLoop n ivs (i + 1) p.1 [(lo, hi', val)]).bind fun res =>
              CostM.charge 3 res := by
        conv_lhs => unfold decompLoop
        simp only [hilt, ↓reduceDIte]
        apply CostM.ext
        · simp only [CostM.val_bind]
          change (match popRes.2 with
            | [] => (decompLoop n ivs (i + 1) popRes.1 [(lo, hi', val)]).bind fun res =>
                CostM.charge 3 res
            | (s, e, v) :: rest =>
              let out2 :=
                if hs : s < lo ∧ lo - 1 < n then popRes.1.push (⟨s, by omega⟩, (lo - 1, v))
                else popRes.1
              (decompLoop n ivs (i + 1) out2 ((lo, hi', val) :: (hi' + 1, e, v) :: rest)).bind
                fun res => CostM.charge 4 res).val = _
          rw [show popRes.2 = [] from hstk1_eq]
          simp only [CostM.val_bind, CostM.val_charge]; rfl
        · simp only [CostM.cost_bind]
          congr 1
          change (match popRes.2 with
            | [] => (decompLoop n ivs (i + 1) popRes.1 [(lo, hi', val)]).bind fun res =>
                CostM.charge 3 res
            | (s, e, v) :: rest =>
              let out2 :=
                if hs : s < lo ∧ lo - 1 < n then popRes.1.push (⟨s, by omega⟩, (lo - 1, v))
                else popRes.1
              (decompLoop n ivs (i + 1) out2 ((lo, hi', val) :: (hi' + 1, e, v) :: rest)).bind
                fun res => CostM.charge 4 res).cost = _
          rw [show popRes.2 = [] from hstk1_eq]
          simp only [CostM.cost_bind, CostM.cost_charge]; rfl
      have hlive_eq1 : liveIvs out1 [] = outToIvs out1 := by simp [liveIvs, stkToIvs]
      have hinv' : DecompInv n ivs (i + 1) out1 [(lo, hi', val)] := by
        refine ⟨?_, ?_, trivial, ?_, hout1_future, ?_, ?_⟩
        · unfold liveIvs stkToIvs
          simp only [List.filter_cons, hlo_hi', decide_true, ↓reduceIte, List.filter_nil]
          rw [hstk1_eq] at hd1; rw [hlive_eq1] at hd1
          refine ⟨fun x hx => ?_, List.pairwise_append.mpr ⟨hd1.2, List.pairwise_singleton _ _, ?_⟩⟩
          · rcases List.mem_append.mp hx with h1 | h2
            · exact hd1.1 x h1
            · rw [List.mem_singleton.mp h2]; exact ⟨hlo_hi', hhi_n'⟩
          · intro x hx y hy; rw [List.mem_singleton.mp hy]; exact hout1_lt x hx
        · exact ⟨fun f hf => by
            rw [List.mem_singleton.mp hf]; dsimp only; exact ⟨by omega, hhi_n'⟩,
            List.pairwise_singleton _ _⟩
        · intro top rs heq j hj hge
          have h1 : top = (lo, hi', val) := (List.cons.inj heq).1.symm
          subst h1
          rcases hfuture j hj hge with h1 | h2 <;> (dsimp only; omega)
        · intro f hf j hj hge
          rw [List.mem_singleton.mp hf]
          rcases hfuture j hj hge with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2.2
        · intro r
          rw [htake_succ, lastCovering_append_singleton, ← hcov1 r, hstk1_eq, hlive_eq1]
          unfold liveIvs stkToIvs
          simp only [List.filter_cons, hlo_hi', decide_true, ↓reduceIte, List.filter_nil,
            firstCovering_append, firstCovering]
          by_cases hr : lo ≤ r ∧ r ≤ hi'
          · have hr1 : iv.1 ≤ r := hr.1
            have hr2 : r ≤ iv.2.1 := hr.2
            simp only [hr.1, hr.2, hr1, hr2, and_self, ↓reduceIte]
            have hnone : firstCovering (outToIvs out1) r = none :=
              firstCovering_eq_none_of_forall fun x hx => by have := hout1_lt x hx; omega
            rw [hnone]
          · have hnr : ¬(iv.1 ≤ r ∧ r ≤ iv.2.1) := hr
            simp only [hr, hnr, ↓reduceIte]
            cases firstCovering (outToIvs out1) r <;> rfl
      obtain ⟨hd', hcov', hsz', hcost'⟩ :=
        ih (i + 1) (by omega) out1 [(lo, hi', val)] (by omega) hinv'
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      change DisjointSorted n (outToIvs (decompLoop n ivs (i + 1) out1 [(lo, hi', val)]).val) ∧ _
      have hlen0 : stk1.length = 0 := by rw [hstk1_eq]; rfl
      simp only [List.length_singleton] at hsz' hcost'
      dsimp only [out1, stk1, popRes] at hpop_sz hpop_len hpop_cost hlen0 hsz' hcost' ⊢
      refine ⟨hd', hcov', by omega, by omega⟩
    | cons top rest =>
      rcases top with ⟨s, e, v⟩
      have htop_mem : (s, e, v) ∈ stk :=
        hstk1_sub (s, e, v) (by rw [hstk1_eq]; exact List.mem_cons_self ..)
      obtain ⟨hs_lo, hlo_e⟩ := hpop_top (s, e, v) rest hstk1_eq
      dsimp only at hs_lo hlo_e
      have hhi_e : hi' ≤ e := by
        rcases hstk_lam (s, e, v) htop_mem i hilt le_rfl with h1 | h2
        · dsimp only [lo, iv] at hlo_e; dsimp only at h1; omega
        · exact h2
      obtain ⟨hpop_all, hpop_pw⟩ := hpop_ok
      rw [hstk1_eq] at hpop_all hpop_pw hpop_adj
      have htop_n : e < n := (hpop_all (s, e, v) (List.mem_cons_self ..)).2
      obtain ⟨htop_rel, hrest_pw⟩ := List.pairwise_cons.mp hpop_pw
      set out2 :=
        if hs : s < lo ∧ lo - 1 < n then out1.push (⟨s, by omega⟩, (lo - 1, v)) else out1
      set stk2 := (lo, hi', val) :: (hi' + 1, e, v) :: rest
      have hstep : decompLoop n ivs i out stk =
          (popUntil n lo out stk).bind fun p =>
            let out2' := if hs : s < lo ∧ lo - 1 < n then p.1.push (⟨s, by omega⟩, (lo - 1, v))
              else p.1
            (decompLoop n ivs (i + 1) out2' stk2).bind fun res => CostM.charge 4 res := by
        conv_lhs => unfold decompLoop
        simp only [hilt, ↓reduceDIte]
        apply CostM.ext
        · simp only [CostM.val_bind]
          change (match popRes.2 with
            | [] => (decompLoop n ivs (i + 1) popRes.1 [(lo, hi', val)]).bind fun res =>
                CostM.charge 3 res
            | (s', e', v') :: rest' =>
              let out2' := if hs : s' < lo ∧ lo - 1 < n then
                  popRes.1.push (⟨s', by omega⟩, (lo - 1, v'))
                else popRes.1
              (decompLoop n ivs (i + 1) out2'
                ((lo, hi', val) :: (hi' + 1, e', v') :: rest')).bind fun res =>
                CostM.charge 4 res).val = _
          rw [show popRes.2 = (s, e, v) :: rest from hstk1_eq]
          simp only [CostM.val_bind, CostM.val_charge]; rfl
        · simp only [CostM.cost_bind]
          congr 1
          change (match popRes.2 with
            | [] => (decompLoop n ivs (i + 1) popRes.1 [(lo, hi', val)]).bind fun res =>
                CostM.charge 3 res
            | (s', e', v') :: rest' =>
              let out2' := if hs : s' < lo ∧ lo - 1 < n then
                  popRes.1.push (⟨s', by omega⟩, (lo - 1, v'))
                else popRes.1
              (decompLoop n ivs (i + 1) out2'
                ((lo, hi', val) :: (hi' + 1, e', v') :: rest')).bind fun res =>
                CostM.charge 4 res).cost = _
          rw [show popRes.2 = (s, e, v) :: rest from hstk1_eq]
          simp only [CostM.cost_bind, CostM.cost_charge]; rfl
      have hout2_eq : outToIvs out2 = outToIvs out1 ++
          if s < lo then [(s, lo - 1, v)] else [] := by
        dsimp only [out2]
        by_cases hs : s < lo
        · have hln : lo - 1 < n := by omega
          simp [hs, hln, outToIvs]
        · simp [hs]
      have hstk2_eq : stkToIvs stk2 =
          (lo, hi', val) :: (if hi' + 1 ≤ e then [(hi' + 1, e, v)] else []) ++ stkToIvs rest := by
        simp only [stk2, stkToIvs, List.filter_cons, hlo_hi', decide_true, ↓reduceIte]
        by_cases hhe : hi' + 1 ≤ e
        · simp only [hhe, decide_true, ↓reduceIte, List.cons_append, List.nil_append]
        · simp only [hhe, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append,
            List.nil_append]
      have hlive1_eq : liveIvs out1 stk1 = outToIvs out1 ++ (s, e, v) :: stkToIvs rest := by
        rw [hstk1_eq]
        have hse : s ≤ e := by omega
        simp only [liveIvs, stkToIvs, List.filter_cons, hse, decide_true, ↓reduceIte]
      have hlive2_eq : liveIvs out2 stk2 =
          outToIvs out1 ++ (if s < lo then [(s, lo - 1, v)] else []) ++
            (lo, hi', val) :: (if hi' + 1 ≤ e then [(hi' + 1, e, v)] else []) ++ stkToIvs rest := by
        simp only [liveIvs, hout2_eq, hstk2_eq, List.append_assoc]
      have hrest_gt_e : ∀ y ∈ stkToIvs rest, e < y.1 := fun y hy =>
        htop_rel y (stkToIvs_sub y hy).1
      have hinv' : DecompInv n ivs (i + 1) out2 stk2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- `DisjointSorted n (liveIvs out2 stk2)`
          rw [hlive1_eq] at hd1; rw [hlive2_eq]
          have hd_out1 : DisjointSorted n (outToIvs out1) :=
            ⟨fun x hx => hd1.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp hd1.2).1⟩
          have hd_rest : DisjointSorted n (stkToIvs rest) :=
            ⟨fun x hx => hd1.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)),
              (List.pairwise_cons.mp (List.pairwise_append.mp hd1.2).2.1).2⟩
          set mid := (if s < lo then [(s, lo - 1, v)] else []) ++
            (lo, hi', val) :: (if hi' + 1 ≤ e then [(hi' + 1, e, v)] else [])
          have hmid_ok : DisjointSorted n mid := by
            dsimp only [mid]
            split_ifs with h1 h2
            · refine ⟨fun x hx => ?_, ?_⟩
              · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl <;> (dsimp only; omega)
              · simp only [List.cons_append, List.nil_append]
                refine List.pairwise_cons.mpr ⟨fun y hy => ?_,
                  List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                  rcases hy with rfl | rfl <;> (dsimp only; omega)
                · rw [List.mem_singleton.mp hy]; dsimp only; omega
            · refine ⟨fun x hx => ?_, ?_⟩
              · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> (dsimp only; omega)
              · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩
                rw [List.mem_singleton.mp hy]; dsimp only; omega
            · refine ⟨fun x hx => ?_, ?_⟩
              · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> (dsimp only; omega)
              · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩
                rw [List.mem_singleton.mp hy]; dsimp only; omega
            · refine ⟨fun x hx => ?_, by simp⟩
              · simp only [List.nil_append, List.mem_singleton] at hx
                rw [hx]; dsimp only; omega
          have hmid_lo : ∀ y ∈ mid, s ≤ y.1 ∧ y.2.1 ≤ e := by
            intro y hy; dsimp only [mid] at hy
            split_ifs at hy
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl <;> (dsimp only; omega)
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl <;> (dsimp only; omega)
            · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl <;> (dsimp only; omega)
            · simp only [List.nil_append, List.mem_singleton] at hy
              rw [hy]; dsimp only; omega
          have hout1_lt_s : ∀ x ∈ outToIvs out1, x.2.1 < s := fun x hx =>
            (List.pairwise_append.mp hd1.2).2.2 x hx (s, e, v) (List.mem_cons_self ..)
          have hrew : outToIvs out1 ++ (if s < lo then [(s, lo - 1, v)] else []) ++
              (lo, hi', val) :: (if hi' + 1 ≤ e then [(hi' + 1, e, v)] else []) ++ stkToIvs rest =
              (outToIvs out1 ++ mid) ++ stkToIvs rest := by
            simp only [mid, List.append_assoc]
          rw [hrew]
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases List.mem_append.mp hx with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact hd_out1.1 x h1
              · exact hmid_ok.1 x h2
            · exact hd_rest.1 x h3
          · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hd_out1.2, hmid_ok.2,
              fun x hx y hy => by have := hout1_lt_s x hx; have := (hmid_lo y hy).1; omega⟩,
              hd_rest.2, fun x hx y hy => ?_⟩
            rcases List.mem_append.mp hx with h1 | h2
            · have := hout1_lt_s x h1; have := hrest_gt_e y hy; omega
            · have := (hmid_lo x h2).2; have := hrest_gt_e y hy; omega
        · -- `StackOk n stk2`
          refine ⟨fun f hf => ?_, ?_⟩
          · simp only [stk2, List.mem_cons] at hf
            rcases hf with rfl | rfl | hrest
            · dsimp only; exact ⟨by omega, hhi_n'⟩
            · dsimp only; exact ⟨by omega, htop_n⟩
            · exact hpop_all f (List.mem_cons_of_mem _ hrest)
          · simp only [stk2, List.pairwise_cons, List.mem_cons]
            refine ⟨fun y hy => ?_, fun y hy => htop_rel y hy, hrest_pw⟩
            rcases hy with rfl | hrest
            · dsimp only; omega
            · have := htop_rel y hrest; dsimp only at this ⊢; omega
        · -- `StackAdj stk2`
          refine ⟨rfl, ?_⟩
          cases rest with
          | nil => trivial
          | cons b bs => exact ⟨hpop_adj.1, hpop_adj.2⟩
        · -- top of `stk2` has `top.1 ≤ ivs[j].1`
          intro top' rs heq j hj hge
          have h1 : top' = (lo, hi', val) := (List.cons.inj heq).1.symm
          subst h1
          rcases hfuture j hj hge with h1 | h2 <;> (dsimp only; omega)
        · -- `out2` elements strictly before future intervals
          intro x hx j hj hge
          rw [hout2_eq, List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hout1_future x h1 j hj hge
          · split_ifs at h2 with hs
            · rw [List.mem_singleton.mp h2]; dsimp only
              rcases hfuture j hj hge with h1 | h2 <;> omega
            · cases h2
        · -- `stk2` frames satisfy `f.2.1 < ivs[j].1 ∨ ivs[j].2.1 ≤ f.2.1`
          intro f hf j hj hge
          simp only [stk2, List.mem_cons] at hf
          rcases hf with rfl | rfl | hrest
          · rcases hfuture j hj hge with h1 | h2
            · exact Or.inl h1
            · exact Or.inr h2.2
          · exact hstk_lam (s, e, v) htop_mem j hj (by omega)
          · exact hstk_lam f (hstk1_sub f (by rw [hstk1_eq]; exact List.mem_cons_of_mem _ hrest))
              j hj (by omega)
        · -- `firstCovering (liveIvs out2 stk2) r = lastCovering (ivs.toList.take (i + 1)) r`
          intro r
          rw [htake_succ, lastCovering_append_singleton, ← hcov1 r, hlive1_eq, hlive2_eq]
          simp only [firstCovering_append]
          by_cases hr : lo ≤ r ∧ r ≤ hi'
          · have hr1 : iv.1 ≤ r := hr.1
            have hr2 : r ≤ iv.2.1 := hr.2
            simp only [hr1, hr2, and_self, ↓reduceIte]
            have h1 : firstCovering (outToIvs out1) r = none :=
              firstCovering_eq_none_of_forall fun x hx => by have := hout1_lt x hx; omega
            have h2 : firstCovering (if s < lo then [(s, lo - 1, v)] else []) r = none := by
              split_ifs <;> simp [firstCovering]; omega
            rw [h1, h2]
            simp only [firstCovering, hr.1, hr.2, and_self, ↓reduceIte]
            rfl
          · have hnr : ¬(iv.1 ≤ r ∧ r ≤ iv.2.1) := hr
            simp only [hnr, ↓reduceIte]
            cases ho1 : firstCovering (outToIvs out1) r with
            | some x => simp
            | none =>
              by_cases hse : s ≤ r ∧ r ≤ e
              · have hcase : (s < lo ∧ s ≤ r ∧ r ≤ lo - 1) ∨
                    (hi' + 1 ≤ e ∧ hi' + 1 ≤ r ∧ r ≤ e) := by omega
                rcases hcase with ⟨hsl, h1, h2⟩ | ⟨hhe, h1, h2⟩
                · simp [hsl, h1, h2, hse.2, firstCovering]
                · have hleft : firstCovering (if s < lo then [(s, lo - 1, v)] else []) r = none :=
                    by split_ifs <;> simp [firstCovering]; omega
                  rw [hleft]
                  simp [hr, hhe, h1, h2, hse.1, firstCovering]
              · have hleft : firstCovering (if s < lo then [(s, lo - 1, v)] else []) r = none := by
                  split_ifs <;> simp [firstCovering]; omega
                have hright : firstCovering (if hi' + 1 ≤ e then [(hi' + 1, e, v)] else []) r =
                    none := by
                  split_ifs <;> simp [firstCovering]; omega
                rw [hleft]
                simp only [firstCovering, hr, hse, ↓reduceIte]
                rw [hright]
      obtain ⟨hd', hcov', hsz', hcost'⟩ := ih (i + 1) (by omega) out2 stk2 (by omega) hinv'
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      have hout2_sz : out2.size ≤ out1.size + 1 := by dsimp only [out2]; split_ifs <;> simp
      have hstk2_len : stk2.length = stk1.length + 1 := by simp [stk2, hstk1_eq]
      change DisjointSorted n (outToIvs (decompLoop n ivs (i + 1) out2 stk2).val) ∧ _
      dsimp only [out2, out1, stk1, popRes]
        at hpop_sz hpop_len hpop_cost hout2_sz hstk2_len hsz' hcost' ⊢
      refine ⟨hd', hcov', by omega, by omega⟩

/-- Exact specification of `disjointDecompose`: given `LaminarSorted n ivs.toList`, outputs
`≤ 2 * ivs.size` strictly sorted pairwise-disjoint intervals in `≤ 12 * ivs.size + 4` steps whose
unique covering interval at any `r` matches `lastCovering ivs.toList r`. -/
theorem disjointDecompose_spec {n : ℕ} {ivs : Array (ℕ × ℕ × ℕ)}
    (hlam : LaminarSorted n ivs.toList) :
    let res := disjointDecompose n ivs
    res.val.size ≤ 2 * ivs.size ∧
    res.cost ≤ 12 * ivs.size + 4 ∧
    DisjointSorted n (outToIvs res.val) ∧
    (∀ i j (hi : i < res.val.size) (hj : j < res.val.size),
      i < j → (res.val[i]'hi).1 < (res.val[j]'hj).1) ∧
    (∀ r, firstCovering (outToIvs res.val) r = lastCovering ivs.toList r) := by
  have hinv0 : DecompInv n ivs 0 #[] [] := by
    refine ⟨⟨fun _ h => by simp [liveIvs, outToIvs, stkToIvs] at h,
        by simp [liveIvs, outToIvs, stkToIvs]⟩,
      ⟨fun _ h => (by cases h), List.Pairwise.nil⟩, trivial,
      fun _ _ h => (by cases h), fun _ h => by simp [outToIvs] at h,
      fun _ h => (by cases h),
      fun r => by simp [liveIvs, outToIvs, stkToIvs, firstCovering, lastCovering]⟩
  unfold disjointDecompose
  obtain ⟨hd, hcov, hsz, hcost⟩ := decompLoop_spec n ivs hlam 0 #[] [] (Nat.zero_le _) hinv0
  simp only [Array.size_empty, List.length_nil, Nat.zero_add, Nat.sub_zero,
    Nat.mul_zero] at hsz hcost
  refine ⟨hsz, hcost, hd, fun i j hi hj hij => ?_, hcov⟩
  have hpw := List.pairwise_iff_getElem.mp hd.2 i j (by simpa [outToIvs] using hi)
    (by simpa [outToIvs] using hj) hij
  have hbi := hd.1
    ((outToIvs (decompLoop n ivs 0 #[] []).val)[i]'(by simpa [outToIvs] using hi))
    (List.getElem_mem _)
  simp only [outToIvs, List.getElem_map, Array.getElem_toList] at hpw hbi
  exact Fin.lt_def.mpr (by omega)

/-! ## `O(log log n)` Predecessor Interval Query via `YFastTrie` -/

/-- Query a `YFastTrie n (ℕ × ℕ)` of strictly sorted disjoint intervals `(lo, (hi, val))` at
rank `r : Fin n` in worst-case `O(log log n)` steps. -/
def queryIntervalTrie {n : ℕ} (t : YFastTrie n (ℕ × ℕ)) (r : Fin n) : CostM (Option ℕ) :=
  (t.predecessor r).bind fun pred =>
    match pred with
    | none => CostM.charge 1 none
    | some (_, hi, v) => if r.val ≤ hi then CostM.charge 2 (some v) else CostM.charge 2 none

/-- Exact correctness and `O(log log n)` worst-case step bound of `queryIntervalTrie`. -/
theorem queryIntervalTrie_spec {n : ℕ} {t : YFastTrie n (ℕ × ℕ)}
    {items : Array (Fin n × (ℕ × ℕ))} (hval : t.Valid items)
    (hd : DisjointSorted n (outToIvs items)) (r : Fin n) :
    let res := queryIntervalTrie t r
    res.val = firstCovering (outToIvs items) r.val ∧
    res.cost ≤ 14 * (Nat.log 2 (yFastBits n) + 1) + 14 := by
  obtain ⟨hcost, hpred, _⟩ := YFastTrie.predecessor_spec hval r
  unfold queryIntervalTrie
  simp only [CostM.val_bind, CostM.cost_bind]
  cases hp : (t.predecessor r).val with
  | none =>
    rw [hp] at hpred
    simp only [CostM.val_charge, CostM.cost_charge]
    refine ⟨?_, by omega⟩
    symm
    rw [firstCovering_eq_none_iff hd]
    intro iv hiv hcov
    simp only [outToIvs, List.mem_map] at hiv
    obtain ⟨p, hp_mem, rfl⟩ := hiv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_mem
    have hi' : i < items.size := by simpa using hi
    have hlt := hpred i hi'
    rw [Array.getElem_toList] at hcov
    exact absurd hcov.1 (not_le_of_gt hlt)
  | some kv =>
    rw [hp] at hpred
    rcases kv with ⟨lo, hi, v⟩
    obtain ⟨i, hi_lt, hget_i, hlo_le, hmax⟩ := hpred
    by_cases hrhi : r.val ≤ hi
    · simp only [hrhi, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨?_, by omega⟩
      symm
      rw [firstCovering_eq_some_iff hd]
      refine ⟨(lo.val, hi, v), ?_, hlo_le, hrhi, rfl⟩
      simp only [outToIvs, List.mem_map]
      exact ⟨(lo, hi, v), hget_i ▸ (by rw [← Array.getElem_toList]; exact List.getElem_mem _), rfl⟩
    · simp only [hrhi, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨?_, by omega⟩
      symm
      rw [firstCovering_eq_none_iff hd]
      intro iv hiv hcov
      simp only [outToIvs, List.mem_map] at hiv
      obtain ⟨p, hp_mem, rfl⟩ := hiv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp_mem
      have hj' : j < items.size := by simpa using hj
      rw [Array.getElem_toList] at hcov
      have hj_le : j ≤ i := hmax j hj' (Fin.le_def.mpr hcov.1)
      rcases eq_or_lt_of_le hj_le with rfl | hji
      · rw [hget_i] at hcov; exact hrhi hcov.2
      · have hpw := List.pairwise_iff_getElem.mp hd.2 j i (by simpa [outToIvs] using hj')
          (by simpa [outToIvs] using hi_lt) hji
        simp only [outToIvs, List.getElem_map, Array.getElem_toList, hget_i] at hpw
        dsimp only at hcov hpw
        have hlo_lt : (items[j]'hj').2.1 < lo.val := hpw
        have hr_ge : lo.val ≤ r.val := hlo_le
        omega

/-! ## Laminar Suffix-Array Subsequence Lemma -/

private theorem list_lt_of_prefix_not_prefix {u v x y : List ℕ}
    (huv : u < v) (hnp : ¬(u <+: v)) (hux : u <+: x) (hvy : v <+: y) : x < y := by
  induction u generalizing v x y with
  | nil => exact absurd List.nil_prefix hnp
  | cons a us ih =>
    cases v with
    | nil => cases huv
    | cons b vs =>
      cases x with
      | nil => rcases hux with ⟨r, hr⟩; cases hr
      | cons c xs =>
        cases y with
        | nil => rcases hvy with ⟨r, hr⟩; cases hr
        | cons d ys =>
          have hac : a = c := by rcases hux with ⟨r, hr⟩; exact (List.cons.inj hr).1
          have hbd : b = d := by rcases hvy with ⟨r, hr⟩; exact (List.cons.inj hr).1
          subst hac; subst hbd
          cases huv with
          | rel hlt => exact List.Lex.rel hlt
          | cons htail =>
            have hux' : us <+: xs := by
              rcases hux with ⟨r, hr⟩; exact ⟨r, (List.cons.inj hr).2⟩
            have hvy' : vs <+: ys := by
              rcases hvy with ⟨r, hr⟩; exact ⟨r, (List.cons.inj hr).2⟩
            have hnp' : ¬(us <+: vs) := fun ⟨r, hr⟩ => hnp ⟨r, congrArg (a :: ·) hr⟩
            exact List.Lex.cons (ih htail hnp' hux' hvy')

/-- Core laminar lemma for `TREE(P)` and `TREE_S(P)`: given any list `L` of valid starting
positions in `P` ordered by strictly increasing suffix `P[i..m)`, collecting their `matchingStats`
intervals with payload `m - i` produces a `LaminarSorted T.size` list whose `lastCovering` at any
rank `r < T.size` equals the maximum length of a suffix `P[i..m)` (`i ∈ L`) that occurs as a prefix
of `T.drop (SA(T)[r])`. -/
theorem matchingStats_subseq_laminar {stT : SuffixTree} {T P : Array ℕ} {σ : ℕ}
    (hval : stT.Valid T σ) {L : List ℕ}
    (hL_lt : ∀ i ∈ L, i < P.size)
    (hL_pw : L.Pairwise fun i₁ i₂ => P.toList.drop i₁ < P.toList.drop i₂) :
    let ms := (matchingStats stT P).val
    let ivs := L.filterMap fun i => (ms.getD i none).map fun p => (p.1, p.2, P.size - i)
    LaminarSorted T.size ivs ∧
    ∀ r < T.size,
      (∀ ℓ, lastCovering ivs r = some ℓ ↔
        ∃ i ∈ L, P.size - i = ℓ ∧ P.toList.drop i <+: T.toList.drop (stT.sa.getD r 0) ∧
          ∀ j ∈ L, P.toList.drop j <+: T.toList.drop (stT.sa.getD r 0) → P.size - j ≤ ℓ) ∧
      (lastCovering ivs r = none ↔
        ∀ i ∈ L, ¬(P.toList.drop i <+: T.toList.drop (stT.sa.getD r 0))) := by
  obtain ⟨hms_sz, _, hms_spec⟩ := matchingStats_spec hval P
  have hsa : IsSuffixArray T.toList stT.sa.toList := hval.2.2.2.1
  have hsa_sz : stT.sa.size = T.size := hval.2.2.2.2.1
  set ms := (matchingStats stT P).val
  have hms_get : ∀ i (hi : i < P.size), ms.getD i none = ms[i]'(hms_sz.symm ▸ hi) := fun i hi => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hms_sz.symm ▸ hi), Option.getD_some]
  have hsa_get : ∀ r (hr : r < T.size),
      stT.sa.getD r 0 = stT.sa.toList[r]'(by simp [hsa_sz]; omega) :=
    fun r hr => by
      rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
  have hpair_lam : ∀ i₁ i₂ (h1 : i₁ < P.size) (h2 : i₂ < P.size) (lo₁ hi₁ lo₂ hi₂ : ℕ),
      P.toList.drop i₁ < P.toList.drop i₂ →
      ms.getD i₁ none = some (lo₁, hi₁) →
      ms.getD i₂ none = some (lo₂, hi₂) →
      hi₁ < lo₂ ∨ (lo₁ ≤ lo₂ ∧ hi₂ ≤ hi₁) := by
    intro i₁ i₂ h1 h2 lo₁ hi₁ lo₂ hi₂ hlt hm1 hm2
    have hs1 := hms_spec i₁ h1; rw [← hms_get i₁ h1, hm1] at hs1
    have hs2 := hms_spec i₂ h2; rw [← hms_get i₂ h2, hm2] at hs2
    obtain ⟨hlo1, hhi1, hiff1⟩ := hs1
    obtain ⟨hlo2, hhi2, hiff2⟩ := hs2
    by_cases hpref : P.toList.drop i₁ <+: P.toList.drop i₂
    · right
      have hlo_ok := (hiff1 lo₂ (by omega)).mp
        (hpref.trans ((hiff2 lo₂ (by omega)).mpr ⟨le_rfl, hlo2⟩))
      have hhi_ok := (hiff1 hi₂ hhi2).mp
        (hpref.trans ((hiff2 hi₂ hhi2).mpr ⟨hlo2, le_rfl⟩))
      exact ⟨hlo_ok.1, hhi_ok.2⟩
    · left
      have hp1 := (hiff1 hi₁ hhi1).mpr ⟨hlo1, le_rfl⟩
      have hp2 := (hiff2 lo₂ (by omega)).mpr ⟨le_rfl, hlo2⟩
      have hsuf_lt : T.toList.drop (stT.sa.getD hi₁ 0) < T.toList.drop (stT.sa.getD lo₂ 0) :=
        list_lt_of_prefix_not_prefix hlt hpref hp1 hp2
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt_r
      · rw [heq] at hsuf_lt; exact lt_irrefl _ hsuf_lt
      · have hgt := hsa.drop_lt_drop (r := lo₂) (r' := hi₁) hlt_r (by simpa [hsa_sz] using hhi1)
        rw [hsa_get lo₂ (by omega), hsa_get hi₁ hhi1] at hsuf_lt
        exact lt_asymm hsuf_lt hgt
  -- Prove both `LaminarSorted` and `lastCovering` characterization by induction on `L`.
  have hmain : ∀ L' : List ℕ,
      (∀ i ∈ L', i < P.size) →
      L'.Pairwise (fun i₁ i₂ => P.toList.drop i₁ < P.toList.drop i₂) →
      let ivs := L'.filterMap fun i => (ms.getD i none).map fun p => (p.1, p.2, P.size - i)
      LaminarSorted T.size ivs ∧
      ∀ r < T.size,
        (∀ ℓ, lastCovering ivs r = some ℓ ↔
          ∃ i ∈ L', P.size - i = ℓ ∧ P.toList.drop i <+: T.toList.drop (stT.sa.getD r 0) ∧
            ∀ j ∈ L', P.toList.drop j <+: T.toList.drop (stT.sa.getD r 0) → P.size - j ≤ ℓ) ∧
        (lastCovering ivs r = none ↔
          ∀ i ∈ L', ¬(P.toList.drop i <+: T.toList.drop (stT.sa.getD r 0))) := by
    intro L'
    induction L' with
    | nil =>
      intro _ _
      refine ⟨⟨fun _ h => (by cases h), List.Pairwise.nil⟩, fun r _ => ?_⟩
      simp [lastCovering]
    | cons i rest ih =>
      intro hlt_c hpw_c
      have hi_lt : i < P.size := hlt_c i (List.mem_cons_self ..)
      obtain ⟨hi_rel, hpw_r⟩ := List.pairwise_cons.mp hpw_c
      have hlt_r : ∀ j ∈ rest, j < P.size := fun j hj => hlt_c j (List.mem_cons_of_mem _ hj)
      obtain ⟨hlam_r, hcov_r⟩ := ih hlt_r hpw_r
      set ivsR := rest.filterMap fun j => (ms.getD j none).map fun p => (p.1, p.2, P.size - j)
      have hms_i := hms_spec i hi_lt
      rw [← hms_get i hi_lt] at hms_i
      cases hmi : ms.getD i none with
      | none =>
        rw [hmi] at hms_i
        simp only [List.filterMap_cons, hmi, Option.map_none]
        refine ⟨hlam_r, fun r hr => ?_⟩
        obtain ⟨hsome_r, hnone_r⟩ := hcov_r r hr
        refine ⟨fun ℓ => ?_, ?_⟩
        · rw [hsome_r ℓ]
          constructor
          · rintro ⟨j, hj, rfl, hpj, hmax⟩
            refine ⟨j, List.mem_cons_of_mem _ hj, rfl, hpj, fun k hk hpk => ?_⟩
            rcases List.mem_cons.mp hk with rfl | hkr
            · exact absurd hpk (hms_i r hr)
            · exact hmax k hkr hpk
          · rintro ⟨j, hj, rfl, hpj, hmax⟩
            rcases List.mem_cons.mp hj with rfl | hjr
            · exact absurd hpj (hms_i r hr)
            · exact ⟨j, hjr, rfl, hpj, fun k hk hpk => hmax k (List.mem_cons_of_mem _ hk) hpk⟩
        · rw [hnone_r]
          constructor
          · intro h k hk
            rcases List.mem_cons.mp hk with rfl | hkr
            · exact hms_i r hr
            · exact h k hkr
          · intro h k hk; exact h k (List.mem_cons_of_mem _ hk)
      | some p =>
        rcases p with ⟨lo, hi⟩
        rw [hmi] at hms_i
        obtain ⟨hlo_hi, hhi_T, hiff_i⟩ := hms_i
        simp only [List.filterMap_cons, hmi, Option.map_some]
        refine ⟨⟨?_, ?_⟩, fun r hr => ?_⟩
        · intro iv hiv
          rcases List.mem_cons.mp hiv with rfl | hivr
          · exact ⟨hlo_hi, hhi_T⟩
          · exact hlam_r.1 iv hivr
        · refine List.pairwise_cons.mpr ⟨fun iv hiv => ?_, hlam_r.2⟩
          obtain ⟨j, hj, hjeq⟩ := List.mem_filterMap.mp hiv
          cases hmj : ms.getD j none with
          | none => rw [hmj] at hjeq; cases hjeq
          | some q =>
            rcases q with ⟨lo2, hi2⟩
            rw [hmj] at hjeq
            have hiv_eq : iv = (lo2, hi2, P.size - j) := (Option.some.inj hjeq).symm
            subst hiv_eq
            exact hpair_lam i j hi_lt (hlt_r j hj) lo hi lo2 hi2 (hi_rel j hj) hmi hmj
        · obtain ⟨hsome_r, hnone_r⟩ := hcov_r r hr
          -- If BOTH `P.drop i` and `P.drop j` (`j ∈ rest`) are prefixes of the same string,
          -- since `P.drop i < P.drop j`, `P.drop i` is a strict prefix, so `m - i < m - j`.
          have hlen_lt : ∀ j ∈ rest,
              P.toList.drop i <+: T.toList.drop (stT.sa.getD r 0) →
              P.toList.drop j <+: T.toList.drop (stT.sa.getD r 0) →
              P.size - i < P.size - j := by
            intro j hj hpi hpj
            have hlt_ij := hi_rel j hj
            rcases List.prefix_or_prefix_of_prefix hpi hpj with hij | hji
            · have hle := hij.length_le
              simp only [List.length_drop, Array.length_toList] at hle
              have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hlt_ij
              omega
            · exfalso
              have hpref_le : ∀ (u v : List ℕ), u ≤ u ++ v := by
                intro u v
                induction u with
                | nil =>
                  cases v with
                  | nil => exact le_rfl
                  | cons _ _ => exact le_of_lt List.Lex.nil
                | cons a us ihu =>
                  rcases eq_or_lt_of_le ihu with heq | hlt
                  · rw [List.cons_append, ← heq]
                  · exact le_of_lt (List.Lex.cons hlt)
              have hle : P.toList.drop j ≤ P.toList.drop i := by
                rcases hji with ⟨t, ht⟩
                rw [← ht]
                exact hpref_le _ _
              exact not_le_of_gt hlt_ij hle
          simp only [lastCovering]
          cases hlr : lastCovering ivsR r with
          | some x =>
            obtain ⟨j, hj, rfl, hpj, hmax⟩ := (hsome_r x).mp hlr
            refine ⟨fun ℓ => ?_, ?_⟩
            · simp only [Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨j, List.mem_cons_of_mem _ hj, rfl, hpj, fun k hk hpk => ?_⟩
                rcases List.mem_cons.mp hk with rfl | hkr
                · exact le_of_lt (hlen_lt j hj hpk hpj)
                · exact hmax k hkr hpk
              · rintro ⟨k, hk, rfl, hpk, hmaxk⟩
                have h1 := hmaxk j (List.mem_cons_of_mem _ hj) hpj
                rcases List.mem_cons.mp hk with rfl | hkr
                · have := hlen_lt j hj hpk hpj; omega
                · have h2 := hmax k hkr hpk; omega
            · simp only [reduceCtorEq, false_iff]
              intro hall; exact hall j (List.mem_cons_of_mem _ hj) hpj
          | none =>
            have hno_r := hnone_r.mp hlr
            by_cases hcov_i : lo ≤ r ∧ r ≤ hi
            · have hpi : P.toList.drop i <+: T.toList.drop (stT.sa.getD r 0) :=
                (hiff_i r hr).mpr hcov_i
              simp only [hcov_i, and_self, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff]
              refine ⟨fun ℓ => ?_, fun hall => hall i (List.mem_cons_self ..) hpi⟩
              constructor
              · rintro rfl
                refine ⟨i, List.mem_cons_self .., rfl, hpi, fun k hk hpk => ?_⟩
                rcases List.mem_cons.mp hk with rfl | hkr
                · exact le_rfl
                · exact absurd hpk (hno_r k hkr)
              · rintro ⟨k, hk, rfl, hpk, _⟩
                rcases List.mem_cons.mp hk with rfl | hkr
                · rfl
                · exact absurd hpk (hno_r k hkr)
            · have hnpi : ¬(P.toList.drop i <+: T.toList.drop (stT.sa.getD r 0)) := fun hp =>
                hcov_i ((hiff_i r hr).mp hp)
              simp only [hcov_i, ↓reduceIte, reduceCtorEq, false_iff, true_iff]
              refine ⟨fun ℓ => ?_, fun k hk => ?_⟩
              · rintro ⟨k, hk, _, hpk, _⟩
                rcases List.mem_cons.mp hk with rfl | hkr
                · exact hnpi hpk
                · exact absurd hpk (hno_r k hkr)
              · rcases List.mem_cons.mp hk with rfl | hkr
                · exact hnpi
                · exact hno_r k hkr
  exact hmain L hL_lt hL_pw

/-! ## Short-String Helpers (`reverseCost`, `naiveLongestSuffix`, `naiveLongestPrefix`) -/

/-- Step-counted list reversal in `≤ 2 * l.length + 1` steps. -/
def reverseCost {α : Type*} (l : List α) : CostM (List α) :=
  go l []
where
  go : List α → List α → CostM (List α)
    | [], acc => CostM.charge 1 acc
    | a :: rest, acc => (go rest (a :: acc)).bind fun out => CostM.charge 2 out

private theorem reverseCost_go_spec {α : Type*} :
    ∀ (l acc : List α),
      (reverseCost.go l acc).val = l.reverseAux acc ∧
      (reverseCost.go l acc).cost ≤ 2 * l.length + 1 := by
  intro l
  induction l with
  | nil => intro acc; simp [reverseCost.go]
  | cons a rest ih =>
    intro acc
    simp only [reverseCost.go, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
      CostM.cost_charge, List.reverseAux, List.length_cons]
    obtain ⟨hv, hc⟩ := ih (a :: acc)
    exact ⟨hv, by omega⟩

/-- Exact specification of `reverseCost`: reverses `l` in `≤ 2 * l.length + 1` steps. -/
theorem reverseCost_spec {α : Type*} (l : List α) :
    (reverseCost l).val = l.reverse ∧ (reverseCost l).cost ≤ 2 * l.length + 1 := by
  exact reverseCost_go_spec l []

private def checkPrefixArr (P : Array ℕ) (start : ℕ) : List ℕ → CostM Bool
  | [] => CostM.charge 1 true
  | c :: rest =>
    if start < P.size ∧ P.getD start 0 = c then
      (checkPrefixArr P (start + 1) rest).bind fun b => CostM.charge 2 b
    else
      CostM.charge 2 false

private theorem checkPrefixArr_spec (P : Array ℕ) :
    ∀ (w : List ℕ) (start : ℕ),
      ((checkPrefixArr P start w).val = true ↔ w <+: P.toList.drop start) ∧
      (checkPrefixArr P start w).cost ≤ 2 * w.length + 1 := by
  intro w
  induction w with
  | nil => intro start; simp [checkPrefixArr]
  | cons c rest ih =>
    intro start
    unfold checkPrefixArr
    by_cases hc : start < P.size ∧ P.getD start 0 = c
    · simp only [hc.1, hc.2, and_self, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge, List.length_cons]
      obtain ⟨hiff, hcost⟩ := ih (start + 1)
      have hst : start < P.size := hc.1
      have hdrop : P.toList.drop start = c :: P.toList.drop (start + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hst), Array.getElem_toList]
        have hg : P.getD start 0 = P[start]'hst := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hst, Option.getD_some]
        rw [← hg, hc.2]
      rw [hdrop, List.cons_prefix_cons, eq_self, true_and]
      exact ⟨hiff, by omega⟩
    · simp only [hc, ↓reduceIte, CostM.val_charge, CostM.cost_charge, Bool.false_eq_true,
        false_iff, List.length_cons]
      refine ⟨fun hp => hc ?_, by omega⟩
      have hlen := hp.length_le
      simp only [List.length_drop, List.length_cons, Array.length_toList] at hlen
      have hlt : start < P.size := by omega
      have hdrop : P.toList.drop start = P[start]'hlt :: P.toList.drop (start + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hlt), Array.getElem_toList]
      rw [hdrop, List.cons_prefix_cons] at hp
      refine ⟨hlt, ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
      exact hp.1.symm

private def takeListCost {α : Type*} : ℕ → List α → CostM (List α)
  | 0, _ => CostM.charge 1 []
  | _ + 1, [] => CostM.charge 1 []
  | k + 1, a :: rest => (takeListCost k rest).bind fun out => CostM.charge 2 (a :: out)

private theorem takeListCost_spec {α : Type*} :
    ∀ (k : ℕ) (l : List α),
      (takeListCost k l).val = l.take k ∧ (takeListCost k l).cost ≤ 2 * k + 1 := by
  intro k
  induction k with
  | zero => intro l; simp [takeListCost]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [takeListCost]
    | cons a rest =>
      simp only [takeListCost, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
        CostM.cost_charge, List.take_succ_cons]
      obtain ⟨hv, hc⟩ := ih rest
      exact ⟨by rw [hv], by omega⟩

private def dropListCost {α : Type*} : ℕ → List α → CostM (List α)
  | 0, l => CostM.charge 1 l
  | _ + 1, [] => CostM.charge 1 []
  | k + 1, _ :: rest => (dropListCost k rest).bind fun out => CostM.charge 2 out

private theorem dropListCost_spec {α : Type*} :
    ∀ (k : ℕ) (l : List α),
      (dropListCost k l).val = l.drop k ∧ (dropListCost k l).cost ≤ 2 * k + 1 := by
  intro k
  induction k with
  | zero => intro l; simp [dropListCost]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [dropListCost]
    | cons a rest =>
      simp only [dropListCost, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
        CostM.cost_charge, List.drop_succ_cons]
      obtain ⟨hv, hc⟩ := ih rest
      exact ⟨hv, by omega⟩

private def naiveLSufLoop (P : Array ℕ) (S : List ℕ) : ℕ → CostM ℕ
  | 0 => CostM.charge 1 0
  | k + 1 =>
    (takeListCost (k + 1) S).bind fun pref =>
      (checkPrefixArr P (P.size - (k + 1)) pref).bind fun ok =>
        if ok then CostM.charge 2 (k + 1)
        else (naiveLSufLoop P S k).bind fun out => CostM.charge 2 out

/-- Compute exact `longestSuffixStartingAt P.toList S` in `O(|S|^2)` worst-case steps,
independent of `P.size`. -/
def naiveLongestSuffix (P : Array ℕ) (S : List ℕ) : CostM ℕ :=
  naiveLSufLoop P S (min P.size S.length)

private theorem naiveLSufLoop_spec (P : Array ℕ) (S : List ℕ) :
    ∀ k, k ≤ min P.size S.length →
      let res := naiveLSufLoop P S k
      res.val ≤ k ∧
      P.toList.drop (P.size - res.val) <+: S ∧
      (∀ t ≤ k, P.toList.drop (P.size - t) <+: S → t ≤ res.val) ∧
      res.cost ≤ 4 * k * k + 6 * k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [naiveLSufLoop, CostM.val_charge, CostM.cost_charge]
    refine ⟨le_rfl, ?_, fun t ht _ => by omega, by omega⟩
    rw [Nat.sub_zero, List.drop_of_length_le (by simp)]
    exact List.nil_prefix
  | succ k ih =>
    intro hk
    unfold naiveLSufLoop
    simp only [CostM.val_bind, CostM.cost_bind]
    obtain ⟨htk_val, htk_cost⟩ := takeListCost_spec (k + 1) S
    obtain ⟨hck_iff, hck_cost⟩ :=
      checkPrefixArr_spec P (takeListCost (k + 1) S).val (P.size - (k + 1))
    rw [htk_val] at hck_iff hck_cost ⊢
    have hpref_iff : S.take (k + 1) <+: P.toList.drop (P.size - (k + 1)) ↔
        P.toList.drop (P.size - (k + 1)) <+: S := by
      have hlen1 : (S.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      have hlen2 : (P.toList.drop (P.size - (k + 1))).length = k + 1 := by
        rw [List.length_drop, Array.length_toList]; omega
      constructor
      · intro hp
        have heq : S.take (k + 1) = P.toList.drop (P.size - (k + 1)) :=
          List.IsPrefix.eq_of_length hp (by omega)
        rw [← heq]; exact List.take_prefix _ S
      · intro hp
        obtain ⟨r, hr⟩ := hp
        have heq : S.take (k + 1) = P.toList.drop (P.size - (k + 1)) := by
          rw [← hr]
          conv_lhs => arg 1; rw [← hlen2]
          exact List.take_left
        rw [heq]
    have hlen_tk : (S.take (k + 1)).length ≤ k + 1 := List.length_take_le _ _
    cases hok : (checkPrefixArr P (P.size - (k + 1)) (S.take (k + 1))).val with
    | true =>
      simp only [↓reduceIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨le_rfl, hpref_iff.mp (hck_iff.mp hok), fun t ht _ => ht, ?_⟩
      have hsq : 4 * (k + 1) * (k + 1) + 6 * (k + 1) + 1 = 4 * k * k + 14 * k + 11 := by ring
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.cost_bind,
        CostM.val_charge, CostM.cost_charge]
      have hnot : ¬(P.toList.drop (P.size - (k + 1)) <+: S) := fun hp => by
        have := hck_iff.mpr (hpref_iff.mpr hp); rw [hok] at this; cases this
      obtain ⟨r1, r2, r3, r4⟩ := ih (by omega)
      refine ⟨by omega, r2, fun t ht hpt => ?_, ?_⟩
      · by_cases hteq : t = k + 1
        · subst hteq; exact absurd hpt hnot
        · exact r3 t (by omega) hpt
      · have hsq : 4 * (k + 1) * (k + 1) + 6 * (k + 1) + 1 =
            (4 * k * k + 6 * k + 1) + (8 * k + 10) := by ring
        omega

/-- Exact specification of `naiveLongestSuffix`: computes `longestSuffixStartingAt P.toList S`
in `≤ 4 * S.length * S.length + 6 * S.length + 1` steps. -/
theorem naiveLongestSuffix_spec (P : Array ℕ) (S : List ℕ) :
    let res := naiveLongestSuffix P S
    res.val = longestSuffixStartingAt P.toList S ∧
    res.cost ≤ 4 * S.length * S.length + 6 * S.length + 1 := by
  unfold naiveLongestSuffix
  obtain ⟨h1, h2, h3, h4⟩ := naiveLSufLoop_spec P S (min P.size S.length) le_rfl
  refine ⟨?_, ?_⟩
  · rw [eq_longestSuffixStartingAt_iff]
    refine ⟨by simp; omega, by simpa [Array.length_toList] using h2, fun t ht hpt => ?_⟩
    have htp : t ≤ P.size := by simpa [Array.length_toList] using ht
    have hts : t ≤ S.length := by
      have := hpt.length_le; rw [List.length_drop, Array.length_toList] at this; omega
    exact h3 t (by omega) (by simpa [Array.length_toList] using hpt)
  · have hmin : min P.size S.length ≤ S.length := Nat.min_le_right _ _
    have hmul : min P.size S.length * min P.size S.length ≤ S.length * S.length :=
      Nat.mul_le_mul hmin hmin
    have h4' : 4 * min P.size S.length * min P.size S.length ≤ 4 * S.length * S.length := by
      have e1 : 4 * min P.size S.length * min P.size S.length =
          4 * (min P.size S.length * min P.size S.length) := by ring
      have e2 : 4 * S.length * S.length = 4 * (S.length * S.length) := by ring
      rw [e1, e2]; exact Nat.mul_le_mul_left 4 hmul
    omega

private def naiveLPrefLoop (P : Array ℕ) (S : List ℕ) : ℕ → CostM ℕ
  | 0 => CostM.charge 1 0
  | k + 1 =>
    (dropListCost (S.length - (k + 1)) S).bind fun suf =>
      (checkPrefixArr P 0 suf).bind fun ok =>
        if ok then CostM.charge 2 (k + 1)
        else (naiveLPrefLoop P S k).bind fun out => CostM.charge 2 out

/-- Compute exact `longestPrefixEndingAt P.toList S` in `O(|S|^2)` worst-case steps,
independent of `P.size`. -/
def naiveLongestPrefix (P : Array ℕ) (S : List ℕ) : CostM ℕ :=
  naiveLPrefLoop P S (min P.size S.length)

private theorem naiveLPrefLoop_spec (P : Array ℕ) (S : List ℕ) :
    ∀ k, k ≤ min P.size S.length →
      let res := naiveLPrefLoop P S k
      res.val ≤ k ∧
      P.toList.take res.val <:+ S ∧
      (∀ t ≤ k, P.toList.take t <:+ S → t ≤ res.val) ∧
      res.cost ≤ 4 * S.length * k + 6 * k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [naiveLPrefLoop]
  | succ k ih =>
    intro hk
    unfold naiveLPrefLoop
    simp only [CostM.val_bind, CostM.cost_bind]
    obtain ⟨hd_val, hd_cost⟩ := dropListCost_spec (S.length - (k + 1)) S
    obtain ⟨hck_iff, hck_cost⟩ := checkPrefixArr_spec P (dropListCost (S.length - (k + 1)) S).val 0
    rw [hd_val] at hck_iff hck_cost ⊢
    rw [List.drop_zero] at hck_iff
    have hsuf_iff : S.drop (S.length - (k + 1)) <+: P.toList ↔ P.toList.take (k + 1) <:+ S := by
      have hlen1 : (S.drop (S.length - (k + 1))).length = k + 1 := by rw [List.length_drop]; omega
      have hlen2 : (P.toList.take (k + 1)).length = k + 1 := by
        rw [List.length_take, Array.length_toList]; omega
      constructor
      · intro hp
        obtain ⟨r, hr⟩ := hp
        have heq : P.toList.take (k + 1) = S.drop (S.length - (k + 1)) := by
          rw [← hr]
          conv_lhs => arg 1; rw [← hlen1]
          exact List.take_left
        rw [heq]; exact List.drop_suffix _ S
      · intro hp
        obtain ⟨u, hu⟩ := hp
        have hulen : u.length = S.length - (k + 1) := by
          have := congrArg List.length hu; rw [List.length_append, hlen2] at this; omega
        have heq : S.drop (S.length - (k + 1)) = P.toList.take (k + 1) := by
          rw [← hulen, ← hu]
          exact List.drop_left
        rw [heq]; exact List.take_prefix _ _
    have hlen_dr : (S.drop (S.length - (k + 1))).length = k + 1 := by rw [List.length_drop]; omega
    cases hok : (checkPrefixArr P 0 (S.drop (S.length - (k + 1)))).val with
    | true =>
      simp only [↓reduceIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨le_rfl, hsuf_iff.mp (hck_iff.mp hok), fun t ht _ => ht, ?_⟩
      have hmul : 4 * S.length * (k + 1) = 4 * S.length * k + 4 * S.length := by ring
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.cost_bind,
        CostM.val_charge, CostM.cost_charge]
      have hnot : ¬(P.toList.take (k + 1) <:+ S) := fun hp => by
        have := hck_iff.mpr (hsuf_iff.mpr hp); rw [hok] at this; cases this
      obtain ⟨r1, r2, r3, r4⟩ := ih (by omega)
      refine ⟨by omega, r2, fun t ht hpt => ?_, ?_⟩
      · by_cases hteq : t = k + 1
        · subst hteq; exact absurd hpt hnot
        · exact r3 t (by omega) hpt
      · have hmul : 4 * S.length * (k + 1) = 4 * S.length * k + 4 * S.length := by ring
        omega

/-- Exact specification of `naiveLongestPrefix`: computes `longestPrefixEndingAt P.toList S`
in `≤ 4 * S.length * S.length + 6 * S.length + 1` steps. -/
theorem naiveLongestPrefix_spec (P : Array ℕ) (S : List ℕ) :
    let res := naiveLongestPrefix P S
    res.val = longestPrefixEndingAt P.toList S ∧
    res.cost ≤ 4 * S.length * S.length + 6 * S.length + 1 := by
  unfold naiveLongestPrefix
  obtain ⟨h1, h2, h3, h4⟩ := naiveLPrefLoop_spec P S (min P.size S.length) le_rfl
  refine ⟨?_, ?_⟩
  · apply Nat.le_antisymm
    · exact le_longestPrefixEndingAt (by simp; omega) h2
    · have hleP := longestPrefixEndingAt_le_length P.toList S
      have hleS := longestPrefixEndingAt_le_right P.toList S
      exact h3 _ (by simp at hleP; omega) (take_longestPrefixEndingAt_isSuffix P.toList S)
  · have hmin : min P.size S.length ≤ S.length := Nat.min_le_right _ _
    have hmul : 4 * S.length * min P.size S.length ≤ 4 * S.length * S.length :=
      Nat.mul_le_mul_left (4 * S.length) hmin
    omega

end Papers.arxiv_2508_05124
