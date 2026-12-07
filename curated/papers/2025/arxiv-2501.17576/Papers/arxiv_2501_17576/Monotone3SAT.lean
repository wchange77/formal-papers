module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Monotone 3-SAT and NP-Hardness

This module defines `MonotoneThreeSAT` (satisfiable 3-CNF formulas where every clause contains
either three positive literals or three negative literals) and proves its `NP`-hardness via a
polynomial-time reduction from `Cslib.Complexity.ExactThreeSAT` (`main.tex:1677-1679`).

## Main definitions

* `IsPositiveClause`, `IsNegativeClause`, `IsMonotoneClause`: clause polarity predicates.
* `MonotoneThreeSAT`: the language of satisfiable monotone 3-CNF formulas over `ℕ`.
* `toMonotoneThreeSAT`: polynomial-time reduction from `ExactThreeSAT` to `MonotoneThreeSAT`.

## Main results

* `computableInPolyTime_toMonotoneThreeSAT`: polynomial-time computability of `toMonotoneThreeSAT`.
* `mem_MonotoneThreeSAT_toMonotoneThreeSAT_iff`: exact equisatisfiability and syntax preservation.
* `polyTimeReducible_ExactThreeSAT_MonotoneThreeSAT`: polynomial-time reduction from
  `ExactThreeSAT` to `MonotoneThreeSAT`.
* `monotoneThreeSAT_npHard`: `NP`-hardness of `MonotoneThreeSAT` under `Cslib.Complexity.encCNF`.
-/

public section

namespace Papers.arxiv_2501_17576

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-- A clause is positive if every literal has polarity `true`. -/
@[expose] def IsPositiveClause (c : Clause ℕ) : Prop :=
  ∀ l ∈ c, l.2 = true

/-- A clause is negative if every literal has polarity `false`. -/
@[expose] def IsNegativeClause (c : Clause ℕ) : Prop :=
  ∀ l ∈ c, l.2 = false

/-- A clause is monotone if all its literals share the same polarity. -/
@[expose] def IsMonotoneClause (c : Clause ℕ) : Prop :=
  IsPositiveClause c ∨ IsNegativeClause c

/-- **Monotone 3-SAT**: satisfiable 3-CNF formulas in which every clause has length `3` and is
either purely positive or purely negative (`main.tex:1677-1679`). -/
@[expose] def MonotoneThreeSAT : Set (CNF ℕ) :=
  {φ | (∀ c ∈ φ, c.length = 3 ∧ IsMonotoneClause c) ∧ φ.Satisfiable}

/-- Membership characterization for `MonotoneThreeSAT`. -/
theorem mem_MonotoneThreeSAT_iff (φ : CNF ℕ) :
    φ ∈ MonotoneThreeSAT ↔ (∀ c ∈ φ, c.length = 3 ∧ IsMonotoneClause c) ∧ φ.Satisfiable :=
  Iff.rfl

/-- Boolean test for whether a clause has length `3` and is monotone. -/
@[expose] def isMonotoneThreeClauseBool (c : Clause ℕ) : Bool :=
  (c.length == 3) && (c.all (fun l ↦ l.2) || c.all (fun l ↦ !l.2))

theorem isMonotoneThreeClauseBool_eq_true_iff (c : Clause ℕ) :
    isMonotoneThreeClauseBool c = true ↔ c.length = 3 ∧ IsMonotoneClause c := by
  simp only [isMonotoneThreeClauseBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.all_eq_true, Bool.not_eq_true', IsMonotoneClause, IsPositiveClause, IsNegativeClause]

open ComputableInPolyTime in
/-- `isMonotoneThreeClauseBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isMonotoneThreeClauseBool :
    ComputableInPolyTime isMonotoneThreeClauseBool
      (encList (encPair encNat encBool)) encBool := by
  unfold isMonotoneThreeClauseBool
  fun_prop

/-- Shift every variable in a clause to an even index `v ↦ 2 * v`. -/
def shiftClauseEven (c : Clause ℕ) : Clause ℕ :=
  c.map (fun l ↦ (2 * l.1, l.2))

/-- Split an indexed 3-literal clause `(c, idx)` into one or two monotone 3-literal clauses using
the fresh odd variable `z = 2 * idx + 1`. -/
def splitToMonotone (p : Clause ℕ × ℕ) : CNF ℕ :=
  let c' := shiftClauseEven p.1
  let z := 2 * p.2 + 1
  let pos := c'.filter (fun l ↦ l.2)
  let neg := c'.filter (fun l ↦ !l.2)
  if (pos.length == 3) || (neg.length == 3) then [c']
  else if pos.length == 2 then
    [pos ++ [(z, true)], [(z, false), neg.headD (0, false), neg.headD (0, false)]]
  else
    [[pos.headD (0, true), (z, true), (z, true)], (z, false) :: neg]

/-- Polynomial-time reduction from `ExactThreeSAT` to `MonotoneThreeSAT`. Formulas containing a
clause of length `≠ 3` are mapped to the unsatisfiable formula `[[]]`. -/
def toMonotoneThreeSAT (φ : CNF ℕ) : CNF ℕ :=
  if φ.all (fun c ↦ c.length == 3) then φ.zipIdx.flatMap splitToMonotone else [[]]

/-! ### Syntactic and Semantic Correctness of `splitToMonotone` -/

private theorem length_pos_add_neg (c : Clause ℕ) :
    (c.filter (fun l ↦ l.2)).length + (c.filter (fun l ↦ !l.2)).length = c.length := by
  induction c with
  | nil => simp
  | cons l t ih =>
    cases hb : l.2 <;> simp [hb] <;> omega

private theorem splitToMonotone_cases {c : Clause ℕ} (hc : c.length = 3) (idx : ℕ) :
    let c' := shiftClauseEven c
    let z := 2 * idx + 1
    let pos := c'.filter (fun l ↦ l.2)
    let neg := c'.filter (fun l ↦ !l.2)
    (IsMonotoneClause c' ∧ splitToMonotone (c, idx) = [c']) ∨
    (∃ n₀, pos.length = 2 ∧ neg = [n₀] ∧
      splitToMonotone (c, idx) = [pos ++ [(z, true)], [(z, false), n₀, n₀]]) ∨
    (∃ p₀, pos = [p₀] ∧ neg.length = 2 ∧
      splitToMonotone (c, idx) = [[p₀, (z, true), (z, true)], (z, false) :: neg]) := by
  dsimp only [splitToMonotone]
  set c' := shiftClauseEven c
  set z := 2 * idx + 1
  set pos := c'.filter (fun l ↦ l.2)
  set neg := c'.filter (fun l ↦ !l.2)
  have hc'len : c'.length = 3 := by simp [c', shiftClauseEven, hc]
  have hsum : pos.length + neg.length = 3 := by
    simpa [pos, neg, hc'len] using length_pos_add_neg c'
  split_ifs with h3 h2
  · left
    refine ⟨?_, rfl⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h3
    rcases h3 with hp3 | hn3
    · left
      intro l hl
      by_contra hfl
      have hfl' : l.2 = false := by cases hb : l.2 <;> simp_all
      have hpos_neg : 0 < neg.length :=
        List.length_pos_of_mem (List.mem_filter.2 ⟨hl, by simp [hfl']⟩)
      omega
    · right
      intro l hl
      by_contra htr
      have htr' : l.2 = true := by cases hb : l.2 <;> simp_all
      have hpos_pos : 0 < pos.length := List.length_pos_of_mem (List.mem_filter.2 ⟨hl, htr'⟩)
      omega
  · right; left
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3
    have hp2 : pos.length = 2 := by simpa using h2
    have hn1 : neg.length = 1 := by omega
    cases hneg : neg with
    | nil => simp [hneg] at hn1
    | cons n₀ nt =>
      have hnt : nt = [] := by
        simp only [hneg, List.length_cons] at hn1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnt
      exact ⟨n₀, hp2, rfl, by simp⟩
  · right; right
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3
    have hpne2 : pos.length ≠ 2 := by simpa using h2
    have hp1 : pos.length = 1 := by omega
    have hn2 : neg.length = 2 := by omega
    cases hpos : pos with
    | nil => simp [hpos] at hp1
    | cons p₀ pt =>
      have hpt : pt = [] := by
        simp only [hpos, List.length_cons] at hp1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hpt
      exact ⟨p₀, rfl, hn2, by simp⟩

private theorem splitToMonotone_wf {c : Clause ℕ} (hc : c.length = 3) (idx : ℕ) :
    ∀ d ∈ splitToMonotone (c, idx), d.length = 3 ∧ IsMonotoneClause d := by
  intro d hd
  have hc'len : (shiftClauseEven c).length = 3 := by simp [shiftClauseEven, hc]
  have hpos_all : ∀ l ∈ (shiftClauseEven c).filter (fun l ↦ l.2), l.2 = true :=
    fun l hl ↦ (List.mem_filter.1 hl).2
  have hneg_all : ∀ l ∈ (shiftClauseEven c).filter (fun l ↦ !l.2), l.2 = false :=
    fun l hl ↦ by simpa using (List.mem_filter.1 hl).2
  rcases splitToMonotone_cases hc idx with
    ⟨hmono, hEq⟩ | ⟨n₀, hp2, hneg, hEq⟩ | ⟨p₀, hpos, hn2, hEq⟩
  · rw [hEq, List.mem_singleton] at hd
    exact hd ▸ ⟨hc'len, hmono⟩
  · have hn₀_f : n₀.2 = false := hneg_all n₀ (by simp [hneg])
    rw [hEq] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine ⟨by simp [hp2], Or.inl fun l hl ↦ ?_⟩
      rcases List.mem_append.1 hl with hlp | hls
      · exact hpos_all l hlp
      · rw [List.mem_singleton.1 hls]
    · refine ⟨by simp, Or.inr fun l hl ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [hn₀_f]
  · have hp₀_t : p₀.2 = true := hpos_all p₀ (by simp [hpos])
    rw [hEq] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine ⟨by simp, Or.inl fun l hl ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [hp₀_t]
    · refine ⟨by simp [hn2], Or.inr fun l hl ↦ ?_⟩
      rcases List.mem_cons.1 hl with rfl | hln
      · rfl
      · exact hneg_all l hln

private theorem eval_splitToMonotone_imp {c : Clause ℕ} (hc : c.length = 3) (idx : ℕ)
    (τ : ℕ → Bool) (hτ : CNF.eval τ (splitToMonotone (c, idx)) = true) :
    Clause.eval (fun v ↦ τ (2 * v)) c = true := by
  have hlift : Clause.eval τ (shiftClauseEven c) = true →
      Clause.eval (fun v ↦ τ (2 * v)) c = true := by
    intro h
    rw [Clause.eval_eq_true_iff] at h ⊢
    rcases h with ⟨l', hl', heq⟩
    rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
    exact ⟨l, hl, heq⟩
  apply hlift
  rcases splitToMonotone_cases hc idx with
    ⟨_, hEq⟩ | ⟨n₀, _, hneg, hEq⟩ | ⟨p₀, hpos, _, hEq⟩
  · rw [hEq] at hτ; simpa using hτ
  · rw [hEq] at hτ
    simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at hτ
    rcases hτ with ⟨h1, h2'⟩
    cases hz : τ (2 * idx + 1)
    · rw [Clause.eval_eq_true_iff] at h1 ⊢
      rcases h1 with ⟨l, hl, heq⟩
      rcases List.mem_append.1 hl with hlp | hls
      · exact ⟨l, (List.mem_filter.1 hlp).1, heq⟩
      · rw [List.mem_singleton.1 hls] at heq; simp [hz] at heq
    · rw [Clause.eval_eq_true_iff] at h2' ⊢
      rcases h2' with ⟨l, hl, heq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp [hz] at heq
      · exact ⟨l, (List.mem_filter.1 (hneg.symm ▸ List.mem_singleton_self l)).1, heq⟩
      · exact ⟨l, (List.mem_filter.1 (hneg.symm ▸ List.mem_singleton_self l)).1, heq⟩
  · rw [hEq] at hτ
    simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at hτ
    rcases hτ with ⟨h1, h2'⟩
    cases hz : τ (2 * idx + 1)
    · rw [Clause.eval_eq_true_iff] at h1 ⊢
      rcases h1 with ⟨l, hl, heq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨l, (List.mem_filter.1 (hpos.symm ▸ List.mem_singleton_self l)).1, heq⟩
      · simp [hz] at heq
      · simp [hz] at heq
    · rw [Clause.eval_eq_true_iff] at h2' ⊢
      rcases h2' with ⟨l, hl, heq⟩
      rcases List.mem_cons.1 hl with rfl | hln
      · simp [hz] at heq
      · exact ⟨l, (List.mem_filter.1 hln).1, heq⟩

/-- Choice of auxiliary truth value for clause `c` under assignment `σ`: `false` if some positive
literal in `c` is already satisfied by `σ`, and `true` otherwise. -/
private def auxVal (σ : ℕ → Bool) (c : Clause ℕ) : Bool :=
  !((c.filter (fun l ↦ l.2)).any (Literal.eval σ))

private theorem eval_splitToMonotone_of {c : Clause ℕ} (hc : c.length = 3) (idx : ℕ)
    (σ τ : ℕ → Bool)
    (heven : ∀ v, τ (2 * v) = σ v)
    (hodd : τ (2 * idx + 1) = auxVal σ c)
    (hsat : Clause.eval σ c = true) :
    CNF.eval τ (splitToMonotone (c, idx)) = true := by
  have hc'sat : Clause.eval τ (shiftClauseEven c) = true := by
    rw [Clause.eval_eq_true_iff] at hsat ⊢
    rcases hsat with ⟨l, hl, heq⟩
    exact ⟨(2 * l.1, l.2), List.mem_map.2 ⟨l, hl, rfl⟩, by simpa [heven] using heq⟩
  have hpos_eval : ((shiftClauseEven c).filter (fun l ↦ l.2)).any (Literal.eval τ) =
      (c.filter (fun l ↦ l.2)).any (Literal.eval σ) := by
    rw [Bool.eq_iff_iff]
    simp only [shiftClauseEven, List.any_eq_true, List.mem_filter, List.mem_map,
      Literal.eval_eq_true_iff]
    constructor
    · rintro ⟨_, ⟨⟨l, hl, rfl⟩, htr⟩, heq⟩
      exact ⟨l, ⟨hl, htr⟩, by simpa [heven] using heq⟩
    · rintro ⟨l, ⟨hl, htr⟩, heq⟩
      exact ⟨(2 * l.1, l.2), ⟨⟨l, hl, rfl⟩, htr⟩, by simpa [heven] using heq⟩
  have hexNegOf : ((shiftClauseEven c).filter (fun l ↦ l.2)).any (Literal.eval τ) = false →
      ∃ l ∈ (shiftClauseEven c).filter (fun l ↦ !l.2), τ l.1 = l.2 := by
    intro hposF
    rcases (Clause.eval_eq_true_iff τ (shiftClauseEven c)).1 hc'sat with ⟨l, hl, heq⟩
    cases hb : l.2
    · exact ⟨l, List.mem_filter.2 ⟨hl, by simp [hb]⟩, heq⟩
    · exfalso
      have htrue : ((shiftClauseEven c).filter (fun l ↦ l.2)).any (Literal.eval τ) = true :=
        List.any_eq_true.2 ⟨l, List.mem_filter.2 ⟨hl, hb⟩, (Literal.eval_eq_true_iff _ _).2 heq⟩
      simp [htrue] at hposF
  rcases splitToMonotone_cases hc idx with
    ⟨_, hEq⟩ | ⟨n₀, _, hneg, hEq⟩ | ⟨p₀, hpos, _, hEq⟩
  · rw [hEq]; simp [hc'sat]
  · rw [hEq]
    by_cases hposSat : ((shiftClauseEven c).filter (fun l ↦ l.2)).any (Literal.eval τ) = true
    · have hz : τ (2 * idx + 1) = false := by rw [hodd, auxVal, ← hpos_eval, hposSat]; rfl
      rcases (by simpa [Literal.eval_eq_true_iff] using List.any_eq_true.1 hposSat :
        ∃ l ∈ (shiftClauseEven c).filter (fun l ↦ l.2), τ l.1 = l.2) with ⟨lp, hlp, hlpeq⟩
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_eq_true_iff]
      exact ⟨⟨lp, List.mem_append_left _ hlp, hlpeq⟩, ⟨(2 * idx + 1, false), by simp, hz⟩⟩
    · have hposF : ((shiftClauseEven c).filter (fun l ↦ l.2)).any (Literal.eval τ) = false :=
        Bool.eq_false_iff.2 hposSat
      have hz : τ (2 * idx + 1) = true := by rw [hodd, auxVal, ← hpos_eval, hposF]; rfl
      rcases hexNegOf hposF with ⟨ln, hln, hlneq⟩
      have hln0 : ln = n₀ := by simpa [hneg] using hln
      subst hln0
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_eq_true_iff]
      exact ⟨⟨(2 * idx + 1, true), by simp, hz⟩, ⟨ln, by simp, hlneq⟩⟩
  · rw [hEq]
    by_cases hposSat : ((shiftClauseEven c).filter (fun l ↦ l.2)).any (Literal.eval τ) = true
    · have hz : τ (2 * idx + 1) = false := by rw [hodd, auxVal, ← hpos_eval, hposSat]; rfl
      rcases (by simpa [Literal.eval_eq_true_iff] using List.any_eq_true.1 hposSat :
        ∃ l ∈ (shiftClauseEven c).filter (fun l ↦ l.2), τ l.1 = l.2) with ⟨lp, hlp, hlpeq⟩
      have hlp0 : lp = p₀ := by simpa [hpos] using hlp
      subst hlp0
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_eq_true_iff]
      exact ⟨⟨lp, by simp, hlpeq⟩, ⟨(2 * idx + 1, false), by simp, hz⟩⟩
    · have hposF : ((shiftClauseEven c).filter (fun l ↦ l.2)).any (Literal.eval τ) = false :=
        Bool.eq_false_iff.2 hposSat
      have hz : τ (2 * idx + 1) = true := by rw [hodd, auxVal, ← hpos_eval, hposF]; rfl
      rcases hexNegOf hposF with ⟨ln, hln, hlneq⟩
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_eq_true_iff]
      exact ⟨⟨(2 * idx + 1, true), by simp, hz⟩, ⟨ln, List.mem_cons_of_mem _ hln, hlneq⟩⟩

/-- **Correctness of `toMonotoneThreeSAT`**: a CNF formula belongs to `ExactThreeSAT` if and only
if its image belongs to `MonotoneThreeSAT`. -/
theorem mem_MonotoneThreeSAT_toMonotoneThreeSAT_iff (φ : CNF ℕ) :
    toMonotoneThreeSAT φ ∈ MonotoneThreeSAT ↔ φ ∈ ExactThreeSAT := by
  unfold toMonotoneThreeSAT MonotoneThreeSAT ExactThreeSAT
  simp only [Set.mem_ofPred_eq]
  split_ifs with hall
  · have hlen3 : ∀ c ∈ φ, c.length = 3 := by
      intro c hc
      simpa using List.all_eq_true.1 hall c hc
    constructor
    · rintro ⟨_, τ, hτ⟩
      refine ⟨hlen3, fun v ↦ τ (2 * v), (CNF.eval_eq_true_iff _ _).2 fun c hc ↦ ?_⟩
      obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.1 hc
      have hmemZip : (φ[idx], idx) ∈ φ.zipIdx := by
        rw [List.mem_iff_getElem]
        refine ⟨idx, by simp [hlt], by simp⟩
      have hsub : CNF.eval τ (splitToMonotone (φ[idx], idx)) = true :=
        (CNF.eval_flatMap_eq_true_iff τ φ.zipIdx splitToMonotone).1 hτ _ hmemZip
      exact eval_splitToMonotone_imp (hlen3 _ (List.getElem_mem hlt)) idx τ hsub
    · rintro ⟨_, σ, hσ⟩
      refine ⟨?_, ?_⟩
      · intro d hd
        rcases List.mem_flatMap.1 hd with ⟨⟨c, idx⟩, hmem, hdm⟩
        have hc : c ∈ φ := by
          rcases List.mem_iff_getElem.1 hmem with ⟨k, hk, hEq⟩
          simp only [List.length_zipIdx] at hk
          simp only [List.getElem_zipIdx, Prod.mk.injEq] at hEq
          rw [← hEq.1]
          exact List.getElem_mem hk
        exact splitToMonotone_wf (hlen3 c hc) idx d hdm
      · let τ : ℕ → Bool := fun n ↦
          if n % 2 = 0 then σ (n / 2) else auxVal σ (φ.getD (n / 2) [])
        refine ⟨τ, (CNF.eval_flatMap_eq_true_iff τ φ.zipIdx splitToMonotone).2 ?_⟩
        rintro ⟨c, idx⟩ hmem
        rcases List.mem_iff_getElem.1 hmem with ⟨k, hk, hEq⟩
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hc : φ[k] ∈ φ := List.getElem_mem hk
        have hsatc : Clause.eval σ φ[k] = true := (CNF.eval_eq_true_iff σ φ).1 hσ _ hc
        refine eval_splitToMonotone_of (hlen3 _ hc) k σ τ ?_ ?_ hsatc
        · intro v; simp [τ]
        · have hdiv : (2 * k + 1) / 2 = k := by omega
          simp [τ, hdiv, List.getD_eq_getElem?_getD, hk]
  · constructor
    · rintro ⟨h3, _⟩
      have h0 := (h3 [] (by simp)).1
      simp at h0
    · rintro ⟨h3, _⟩
      exfalso
      apply hall
      rw [List.all_eq_true]
      intro c hc
      simp [h3 c hc]

/-! ### Polynomial-Time Computability and NP-Hardness -/

open ComputableInPolyTime in
@[fun_prop]
private theorem computableInPolyTime_shiftClauseEven :
    ComputableInPolyTime shiftClauseEven
      (encList (encPair encNat encBool)) (encList (encPair encNat encBool)) := by
  unfold shiftClauseEven
  fun_prop

open ComputableInPolyTime in
attribute [local irreducible] ComputableInPolyTime encList encPair encNat encUnary encBool in
private theorem computableInPolyTime_splitToMonotone :
    ComputableInPolyTime splitToMonotone
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encList (encPair encNat encBool))) := by
  have h1 : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ shiftClauseEven p.1)
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encPair encNat encBool)) :=
    computableInPolyTime_shiftClauseEven.comp (fst _ _)
  have hz : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ 2 * p.2 + 1)
      (encPair (encList (encPair encNat encBool)) encUnary) encNat :=
    unary_to_binary.comp (unary_add' (unary_mul' (const 2) (snd _ _)) (const 1))
  have hzt : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ (2 * p.2 + 1, true))
      (encPair (encList (encPair encNat encBool)) encUnary) (encPair encNat encBool) :=
    hz.prod (const true)
  have hzf : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ (2 * p.2 + 1, false))
      (encPair (encList (encPair encNat encBool)) encUnary) (encPair encNat encBool) :=
    hz.prod (const false)
  have hpos : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦ (shiftClauseEven p.1).filter (fun l ↦ l.2))
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encPair encNat encBool)) :=
    (filter (snd encNat encBool)).comp h1
  have hneg : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦ (shiftClauseEven p.1).filter (fun l ↦ !l.2))
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encPair encNat encBool)) :=
    (filter (bool_not.comp (snd encNat encBool))).comp h1
  have hposLen : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦ ((shiftClauseEven p.1).filter (fun l ↦ l.2)).length)
      (encPair (encList (encPair encNat encBool)) encUnary) encUnary :=
    (length_list (encPair encNat encBool)).comp hpos
  have hnegLen : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦ ((shiftClauseEven p.1).filter (fun l ↦ !l.2)).length)
      (encPair (encList (encPair encNat encBool)) encUnary) encUnary :=
    (length_list (encPair encNat encBool)).comp hneg
  have hc3 : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦
        (((shiftClauseEven p.1).filter (fun l ↦ l.2)).length == 3) ||
        (((shiftClauseEven p.1).filter (fun l ↦ !l.2)).length == 3))
      (encPair (encList (encPair encNat encBool)) encUnary) encBool :=
    bool_or' (unary_beq hposLen (const 3)) (unary_beq hnegLen (const 3))
  have hc2 : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦
        ((shiftClauseEven p.1).filter (fun l ↦ l.2)).length == 2)
      (encPair (encList (encPair encNat encBool)) encUnary) encBool :=
    unary_beq hposLen (const 2)
  have hconsL : ∀ {f : Clause ℕ × ℕ → Literal ℕ} {g : Clause ℕ × ℕ → Clause ℕ},
      ComputableInPolyTime f (encPair (encList (encPair encNat encBool)) encUnary)
        (encPair encNat encBool) →
      ComputableInPolyTime g (encPair (encList (encPair encNat encBool)) encUnary)
        (encList (encPair encNat encBool)) →
      ComputableInPolyTime (fun p ↦ f p :: g p)
        (encPair (encList (encPair encNat encBool)) encUnary)
        (encList (encPair encNat encBool)) :=
    fun hf hg ↦ (cons (encPair encNat encBool)).comp (hf.prod hg)
  have hconsC : ∀ {f : Clause ℕ × ℕ → Clause ℕ} {g : Clause ℕ × ℕ → CNF ℕ},
      ComputableInPolyTime f (encPair (encList (encPair encNat encBool)) encUnary)
        (encList (encPair encNat encBool)) →
      ComputableInPolyTime g (encPair (encList (encPair encNat encBool)) encUnary)
        (encList (encList (encPair encNat encBool))) →
      ComputableInPolyTime (fun p ↦ f p :: g p)
        (encPair (encList (encPair encNat encBool)) encUnary)
        (encList (encList (encPair encNat encBool))) :=
    fun hf hg ↦ (cons (encList (encPair encNat encBool))).comp (hf.prod hg)
  have hb1 : ComputableInPolyTime (fun p : Clause ℕ × ℕ ↦ [shiftClauseEven p.1])
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encList (encPair encNat encBool))) :=
    hconsC h1 (const [])
  have hneg0 : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦ ((shiftClauseEven p.1).filter (fun l ↦ !l.2)).headD (0, false))
      (encPair (encList (encPair encNat encBool)) encUnary) (encPair encNat encBool) :=
    (headD (0, false)).comp hneg
  have hpos0 : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦ ((shiftClauseEven p.1).filter (fun l ↦ l.2)).headD (0, true))
      (encPair (encList (encPair encNat encBool)) encUnary) (encPair encNat encBool) :=
    (headD (0, true)).comp hpos
  have hb2a : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦
        (shiftClauseEven p.1).filter (fun l ↦ l.2) ++ [(2 * p.2 + 1, true)])
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encPair encNat encBool)) :=
    (listAppend (encPair encNat encBool)).comp (hpos.prod (hconsL hzt (const [])))
  have hb2b : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦
        [(2 * p.2 + 1, false),
         ((shiftClauseEven p.1).filter (fun l ↦ !l.2)).headD (0, false),
         ((shiftClauseEven p.1).filter (fun l ↦ !l.2)).headD (0, false)])
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encPair encNat encBool)) :=
    hconsL hzf (hconsL hneg0 (hconsL hneg0 (const [])))
  have hb2 := hconsC hb2a (hconsC hb2b (const []))
  have hb3a : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦
        [((shiftClauseEven p.1).filter (fun l ↦ l.2)).headD (0, true),
         (2 * p.2 + 1, true), (2 * p.2 + 1, true)])
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encPair encNat encBool)) :=
    hconsL hpos0 (hconsL hzt (hconsL hzt (const [])))
  have hb3b : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ ↦
        (2 * p.2 + 1, false) :: (shiftClauseEven p.1).filter (fun l ↦ !l.2))
      (encPair (encList (encPair encNat encBool)) encUnary)
      (encList (encPair encNat encBool)) :=
    hconsL hzf hneg
  have hb3 := hconsC hb3a (hconsC hb3b (const []))
  exact (hc3.ite' hb1 (hc2.ite' hb2 hb3)).of_enc_eq fun p ↦ rfl

open ComputableInPolyTime in
/-- The reduction `toMonotoneThreeSAT` is computable in polynomial time under `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_toMonotoneThreeSAT :
    ComputableInPolyTime toMonotoneThreeSAT encCNF encCNF := by
  unfold toMonotoneThreeSAT
  have hcond : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.all (fun c ↦ c.length == 3)) encCNF encBool := by
    unfold encCNF; fun_prop
  have hthen : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.zipIdx.flatMap splitToMonotone) encCNF encCNF := by
    have hzip : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ φ.zipIdx) encCNF
        (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
      zipIdx (encList (encPair encNat encBool))
    have hmap : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ (φ.zipIdx).map splitToMonotone) encCNF
        (encList encCNF) :=
      (map computableInPolyTime_splitToMonotone).comp hzip
    have hflat : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ ((φ.zipIdx).map splitToMonotone).flatten) encCNF encCNF :=
      (flatten (encList (encPair encNat encBool))).comp hmap
    exact hflat.of_enc_eq fun φ ↦ by simp [List.flatMap]
  exact hcond.ite' hthen (const [[]])

/-- `ExactThreeSAT` reduces to `MonotoneThreeSAT` in polynomial time. -/
theorem polyTimeReducible_ExactThreeSAT_MonotoneThreeSAT :
    PolyTimeReducible encCNF encCNF ExactThreeSAT MonotoneThreeSAT :=
  ⟨toMonotoneThreeSAT, computableInPolyTime_toMonotoneThreeSAT,
    fun φ ↦ (mem_MonotoneThreeSAT_toMonotoneThreeSAT_iff φ).symm⟩

/-- **Monotone 3-SAT is `NP`-hard** under `Cslib.Complexity.encCNF`. -/
theorem monotoneThreeSAT_npHard : NPHard encCNF MonotoneThreeSAT :=
  ExactThreeSAT_npHard.trans polyTimeReducible_ExactThreeSAT_MonotoneThreeSAT

end Papers.arxiv_2501_17576
