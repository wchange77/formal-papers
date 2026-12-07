module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2203_11826.PCPBranches

import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.List.Nodup

/-!
# Head, Last, and Adjacency Mismatch Branches

Constructs and verifies the 7-register automaton sequence-matching branches (`HLRA`) for marker
`m ∈ {3, 4}`:

* `headMismatchBranch`, `lastMismatchBranch`, and `adjMismatchBranch`.
-/

public section

namespace Papers.arxiv_2203_11826

private lemma adjacent_cons_iff {α : Type*} (x y a : α) (l : List α) :
    Adjacent x y (a :: l) ↔ (a = x ∧ l.head? = some y) ∨ Adjacent x y l := by
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    cases i with
    | zero =>
      left
      refine ⟨h1, ?_⟩
      cases l with
      | nil => simp at hi
      | cons b bs => simpa using h2
    | succ j =>
      right
      exact ⟨j, by simpa using hi, h1, h2⟩
  · rintro (⟨rfl, hh⟩ | ⟨j, hj, h1, h2⟩)
    · cases l with
      | nil => simp at hh
      | cons b bs =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨0, by simp, rfl, rfl⟩
    · exact ⟨j + 1, by simpa using hj, h1, h2⟩

private lemma mem_of_adjacent_left {α : Type*} {x y : α} {l : List α} (h : Adjacent x y l) :
    x ∈ l := by
  rcases h with ⟨i, hi, rfl, _⟩
  exact List.getElem_mem (by omega)

/-! ### Branch 5: Head mismatch branch -/

/-- Branch accepting `u ++ [2] ++ v` iff the first `m`-marked elements of `u` and `v` both exist
and are distinct. -/
def headMismatchBranch (m : Fin 5) : HLRA where
  numStates := 6
  startState := 0
  acceptStates := [5]
  edges :=
    otherEdges [2, m.1] 0 .keep 0 ++
    [(0, .eqReg ⟨m.1, by omega⟩, .keep, 1),
     (1, .nonMarker, .loadR1, 2)] ++
    otherEdges [2] 2 .keep 2 ++
    [(2, .eqReg 2, .keep, 3)] ++
    otherEdges [m.1] 3 .keep 3 ++
    [(3, .eqReg ⟨m.1, by omega⟩, .keep, 4),
     (4, .neReg 5, .keep, 5),
     (5, .any, .keep, 5)]

/-- Well-formedness of `headMismatchBranch`. -/
lemma headMismatchBranch_wf (m : Fin 5) : (headMismatchBranch m).WellFormed := by
  refine ⟨by simp [headMismatchBranch], fun p g act q he => ?_⟩
  simp only [headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ | h |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [headMismatchBranch]
  · simp [headMismatchBranch]
  · simp [headMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [headMismatchBranch]
  · simp [headMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [headMismatchBranch]
  · simp [headMismatchBranch]
  · simp [headMismatchBranch]
  · simp [headMismatchBranch]

/-- Exact specification of `headMismatchBranch`. -/
lemma headMismatchBranch_spec (m : Fin 5) (hm2 : m.1 ≠ 2) {u v : List ℕ}
    (hu : CleanMarker m.1 u) (hv : CleanMarker m.1 v) :
    (headMismatchBranch m).Accepts 0 0 0 (u ++ 2 :: v) ↔
      ∃ a b, (extractAfter m.1 u).head? = some a ∧ (extractAfter m.1 v).head? = some b ∧ a ≠ b := by
  set B := headMismatchBranch m
  have h2m : ∀ f ∈ [2, m.1], f < 5 := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> omega
  have hst5 : ∀ w a b, B.Accepts 5 a b w :=
    hlra_accepts_sink B 5 (by simp [B, headMismatchBranch]) (by simp [B, headMismatchBranch])
      (by simp [B, headMismatchBranch])
  have hst3 : ∀ (w : List ℕ) (r₁ b : ℕ), CleanMarker m.1 w →
      (B.Accepts 3 r₁ b w ↔ ∃ y, (extractAfter m.1 w).head? = some y ∧ y ≠ r₁) := by
    intro w r₁ b hw
    induction hw generalizing b with
    | nil => simp [B, headMismatchBranch, HLRA.accepts_nil_iff]
    | @cons_other x w _ hxm hcw ih =>
      rw [extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [m.1]
          (by simp [m.2]) 3 3 r₁ b x .keep).mpr (by simpa using hxm)
        exact ⟨by simp [B, headMismatchBranch], g, .keep, 3,
          by simp [B, headMismatchBranch, hmem], hholds, (ih b).mpr hgoal⟩
    | @cons_mark y w hy hcw _ =>
      simp only [extractAfter_cons_cons, ↓reduceIte, List.head?_cons, Option.some.injEq,
        exists_eq_left']
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · exact False.elim (otherEdges_not_mem (by simp [m.2]) h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, _⟩
          simp only [B, headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · simpa using hholds2
      · intro hne
        exact ⟨by simp [B, headMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 4,
          by simp [B, headMismatchBranch],
          by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
          ⟨by simp [B, headMismatchBranch], .neReg 5, .keep, 5,
            by simp [B, headMismatchBranch],
            by simpa using hne,
            hst5 w r₁ b⟩⟩
  have hst2 : ∀ (w : List ℕ) (r₁ b : ℕ), 2 ∉ w →
      (B.Accepts 2 r₁ b (w ++ 2 :: v) ↔ B.Accepts 3 r₁ b v) := by
    intro w r₁ b hw2
    refine hlra_accepts_skip_sep B 2 3 (by simp [B, headMismatchBranch])
      (fun e he => by simp [B, headMismatchBranch, he])
      (by simp [B, headMismatchBranch]) ?_ hw2 _ _
    intro g act t hedge
    simp only [B, headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc, Prod.mk.injEq] at hedge
    rcases hedge with h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h <;> try omega
    · have := (otherEdges_elim h).1; omega
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · have := (otherEdges_elim h).1; omega
  have hst0 : ∀ a b, B.Accepts 0 a b (u ++ 2 :: v) ↔
      ∃ x y, (extractAfter m.1 u).head? = some x ∧ (extractAfter m.1 v).head? = some y ∧ x ≠ y := by
    intro a b
    induction hu generalizing a b with
    | nil =>
      simp only [List.nil_append, extractAfter_nil, List.head?_nil, reduceCtorEq, false_and,
        exists_false, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
      · exact otherEdges_not_mem h2m h hholds (by simp)
      · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
        exact hm2 hholds.symm
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
    | @cons_other x u hx2 hxm hcu ih =>
      rw [List.cons_append, extractAfter_cons_other hxm hcu]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2, m.1]
          h2m 0 0 a b x .keep).mpr (by simp [hx2, hxm])
        exact ⟨by simp [B, headMismatchBranch], g, .keep, 0,
          by simp [B, headMismatchBranch, hmem], hholds, (ih a b).mpr hgoal⟩
    | @cons_mark x u hx hcu _ =>
      rw [List.cons_append, List.cons_append]
      simp only [extractAfter_cons_cons, ↓reduceIte, List.head?_cons, Option.some.injEq]
      have hu2 : 2 ∉ u := hcu.not_mem_two hm2
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
        · exact False.elim (otherEdges_not_mem h2m h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, _, htail2⟩
          simp only [B, headMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · obtain ⟨y, hyh, hne⟩ := (hst3 v x b hv).mp ((hst2 u x b hu2).mp htail2)
            exact ⟨x, y, rfl, hyh, hne.symm⟩
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · rintro ⟨x', y, rfl, hyh, hne⟩
        exact ⟨by simp [B, headMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 1,
          by simp [B, headMismatchBranch],
          by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
          ⟨by simp [B, headMismatchBranch], .nonMarker, .loadR1, 2,
            by simp [B, headMismatchBranch], hx,
            (hst2 u x b hu2).mpr ((hst3 v x b hv).mpr ⟨y, hyh, hne.symm⟩)⟩⟩
  exact hst0 0 0

/-! ### Branch 6: Last-element mismatch branch -/

/-- Branch accepting `u ++ [2] ++ v` iff the last `m`-marked elements of `u` and `v` both exist
and are distinct. -/
def lastMismatchBranch (m : Fin 5) : HLRA where
  numStates := 6
  startState := 0
  acceptStates := [5]
  edges :=
    otherEdges [2] 0 .keep 0 ++
    [(0, .eqReg ⟨m.1, by omega⟩, .keep, 1),
     (1, .nonMarker, .loadR1, 2)] ++
    otherEdges [2, m.1] 2 .keep 2 ++
    [(2, .eqReg 2, .keep, 3),
     (3, .any, .keep, 3),
     (3, .eqReg ⟨m.1, by omega⟩, .keep, 4),
     (4, .neReg 5, .keep, 5)] ++
    otherEdges [m.1] 5 .keep 5

/-- Well-formedness of `lastMismatchBranch`. -/
lemma lastMismatchBranch_wf (m : Fin 5) : (lastMismatchBranch m).WellFormed := by
  refine ⟨by simp [lastMismatchBranch], fun p g act q he => ?_⟩
  simp only [lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [lastMismatchBranch]
  · simp [lastMismatchBranch]
  · simp [lastMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [lastMismatchBranch]
  · simp [lastMismatchBranch]
  · simp [lastMismatchBranch]
  · simp [lastMismatchBranch]
  · simp [lastMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [lastMismatchBranch]

private lemma getLast?_cons_eq {α : Type*} (a : α) (l : List α) (b : α) :
    (a :: l).getLast? = some b ↔ (l = [] ∧ a = b) ∨ l.getLast? = some b := by
  cases l with
  | nil => simp
  | cons c cs => simp

/-- Exact specification of `lastMismatchBranch`. -/
lemma lastMismatchBranch_spec (m : Fin 5) (hm2 : m.1 ≠ 2) {u v : List ℕ}
    (hu : CleanMarker m.1 u) (hv : CleanMarker m.1 v) :
    (lastMismatchBranch m).Accepts 0 0 0 (u ++ 2 :: v) ↔
      ∃ a b, (extractAfter m.1 u).getLast? = some a ∧
        (extractAfter m.1 v).getLast? = some b ∧ a ≠ b := by
  set B := lastMismatchBranch m
  have h2m : ∀ f ∈ [2, m.1], f < 5 := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> omega
  have hst5 : ∀ (w : List ℕ) (r₁ b : ℕ), CleanMarker m.1 w →
      (B.Accepts 5 r₁ b w ↔ extractAfter m.1 w = []) := by
    intro w r₁ b hw
    induction hw generalizing b with
    | nil => simp [B, lastMismatchBranch, HLRA.accepts_nil_iff]
    | @cons_other x w _ hxm hcw ih =>
      rw [extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, _, htail⟩
        simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | h | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih b).mp htail
      · intro hempty
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [m.1]
          (by simp [m.2]) 5 5 r₁ b x .keep).mpr (by simpa using hxm)
        exact ⟨by simp [B, lastMismatchBranch], g, .keep, 5,
          by simp [B, lastMismatchBranch, hmem], hholds, (ih b).mpr hempty⟩
    | @cons_mark y w hy hcw _ =>
      simp only [extractAfter_cons_cons, ↓reduceIte, reduceCtorEq, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | h | h | h | h | h | h | h | h <;> try omega
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
      · exact otherEdges_not_mem (by simp [m.2]) h hholds (by simp)
  have hst3 : ∀ (w : List ℕ) (r₁ b : ℕ), CleanMarker m.1 w →
      (B.Accepts 3 r₁ b w ↔ ∃ y, (extractAfter m.1 w).getLast? = some y ∧ y ≠ r₁) := by
    intro w r₁ b hw
    induction hw generalizing b with
    | nil => simp [B, lastMismatchBranch, HLRA.accepts_nil_iff]
    | @cons_other x w _ hxm hcw ih =>
      rw [extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h <;>
          try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · exact (ih b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        exact ⟨by simp [B, lastMismatchBranch], .any, .keep, 3,
          by simp [B, lastMismatchBranch], trivial, (ih b).mpr hgoal⟩
    | @cons_mark y w hy hcw ih =>
      simp only [extractAfter_cons_cons, ↓reduceIte]
      have hne_ym : y ≠ m.1 := by omega
      constructor
      · rintro ⟨_, g, act, q', hedge, _, htail⟩
        simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h <;>
          try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
          simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h <;>
            try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · obtain ⟨z, hz, hzne⟩ := (ih b).mp htail2
            exact ⟨z, (getLast?_cons_eq y _ z).mpr (Or.inr hz), hzne⟩
          · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds2
            exact False.elim (hne_ym hholds2)
          · have := (otherEdges_elim h).1; omega
        · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
          simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have hne : y ≠ r₁ := by simpa using hholds2
            have hempty := (hst5 w r₁ b hcw).mp htail2
            exact ⟨y, (getLast?_cons_eq y _ y).mpr (Or.inl ⟨hempty, rfl⟩), hne⟩
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · rintro ⟨z, hz, hzne⟩
        rcases (getLast?_cons_eq y _ z).mp hz with ⟨hempty, rfl⟩ | hz'
        · exact ⟨by simp [B, lastMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 4,
            by simp [B, lastMismatchBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, lastMismatchBranch], .neReg 5, .keep, 5,
              by simp [B, lastMismatchBranch],
              by simpa using hzne,
              (hst5 w r₁ b hcw).mpr hempty⟩⟩
        · exact ⟨by simp [B, lastMismatchBranch], .any, .keep, 3,
            by simp [B, lastMismatchBranch], trivial,
            ⟨by simp [B, lastMismatchBranch], .any, .keep, 3,
              by simp [B, lastMismatchBranch], trivial, (ih b).mpr ⟨z, hz', hzne⟩⟩⟩
  have hst2 : ∀ (w : List ℕ) (r₁ b : ℕ), CleanMarker m.1 w →
      (B.Accepts 2 r₁ b (w ++ 2 :: v) ↔ extractAfter m.1 w = [] ∧ B.Accepts 3 r₁ b v) := by
    intro w r₁ b hw
    induction hw generalizing b with
    | nil =>
      simp only [List.nil_append, extractAfter_nil, true_and]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · exact False.elim (otherEdges_not_mem h2m h hholds (by simp))
        · exact htail
        · have := (otherEdges_elim h).1; omega
      · intro h3
        exact ⟨by simp [B, lastMismatchBranch], .eqReg 2, .keep, 3,
          by simp [B, lastMismatchBranch], rfl, h3⟩
    | @cons_other x w hx2 hxm hcw ih =>
      rw [List.cons_append, extractAfter_cons_other hxm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih b).mp htail
        · exact False.elim (hx2 hholds)
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2, m.1]
          h2m 2 2 r₁ b x .keep).mpr (by simp [hx2, hxm])
        exact ⟨by simp [B, lastMismatchBranch], g, .keep, 2,
          by simp [B, lastMismatchBranch, hmem], hholds, (ih b).mpr hgoal⟩
    | @cons_mark y w hy hcw _ =>
      rw [List.cons_append, List.cons_append]
      simp only [extractAfter_cons_cons, ↓reduceIte, reduceCtorEq, false_and, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h <;> try omega
      · have := (otherEdges_elim h).1; omega
      · exact otherEdges_not_mem h2m h hholds (by simp)
      · exact hm2 hholds
      · have := (otherEdges_elim h).1; omega
  have hst0 : ∀ a b, B.Accepts 0 a b (u ++ 2 :: v) ↔
      ∃ x y, (extractAfter m.1 u).getLast? = some x ∧
        (extractAfter m.1 v).getLast? = some y ∧ x ≠ y := by
    intro a b
    induction hu generalizing a b with
    | nil =>
      simp only [List.nil_append, extractAfter_nil, List.getLast?_nil, reduceCtorEq, false_and,
        exists_false, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
      · exact otherEdges_not_mem (by simp) h hholds (by simp)
      · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
        exact hm2 hholds.symm
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
    | @cons_other x u hx2 hxm hcu ih =>
      rw [List.cons_append, extractAfter_cons_other hxm hcu]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hxm hholds)
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2]
          (by simp) 0 0 a b x .keep).mpr (by simpa using hx2)
        exact ⟨by simp [B, lastMismatchBranch], g, .keep, 0,
          by simp [B, lastMismatchBranch, hmem], hholds, (ih a b).mpr hgoal⟩
    | @cons_mark x u hx hcu ih =>
      rw [List.cons_append, List.cons_append]
      simp only [extractAfter_cons_cons, ↓reduceIte]
      have hne_xm : x ≠ m.1 := by omega
      constructor
      · rintro ⟨_, g, act, q', hedge, _, htail⟩
        simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h
          rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
          simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
          · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h
            obtain ⟨z, y, hz, hy, hne⟩ := (ih a b).mp htail2
            exact ⟨z, y, (getLast?_cons_eq x _ z).mpr (Or.inr hz), hy, hne⟩
          · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds2
            exact False.elim (hne_xm hholds2)
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
        · rcases htail with ⟨_, g2, act2, q2, hedge2, _, htail2⟩
          simp only [B, lastMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · obtain ⟨hempty, h3⟩ := (hst2 u x b hcu).mp htail2
            obtain ⟨y, hy, hne⟩ := (hst3 v x b hv).mp h3
            exact ⟨x, y, (getLast?_cons_eq x _ x).mpr (Or.inl ⟨hempty, rfl⟩), hy, hne.symm⟩
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · rintro ⟨z, y, hz, hy, hne⟩
        rcases (getLast?_cons_eq x _ z).mp hz with ⟨hempty, rfl⟩ | hz'
        · exact ⟨by simp [B, lastMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 1,
            by simp [B, lastMismatchBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, lastMismatchBranch], .nonMarker, .loadR1, 2,
              by simp [B, lastMismatchBranch], hx,
              (hst2 u x b hcu).mpr ⟨hempty, (hst3 v x b hv).mpr ⟨y, hy, hne.symm⟩⟩⟩⟩
        · obtain ⟨g1, hm1, hh1⟩ := (exists_otherEdges_holds_iff [2]
            (by simp) 0 0 a b m.1 .keep).mpr (by simpa using hm2)
          obtain ⟨g2, hm2', hh2⟩ := (exists_otherEdges_holds_iff [2]
            (by simp) 0 0 a b x .keep).mpr (by simp; omega)
          exact ⟨by simp [B, lastMismatchBranch], g1, .keep, 0,
            by simp [B, lastMismatchBranch, hm1], hh1,
            ⟨by simp [B, lastMismatchBranch], g2, .keep, 0,
              by simp [B, lastMismatchBranch, hm2'], hh2, (ih a b).mpr ⟨z, y, hz', hy, hne⟩⟩⟩
  exact hst0 0 0

/-! ### Branch 7: Adjacent-pair mismatch branch -/

/-- Branch accepting `u ++ [2] ++ v` (when `extractAfter m v` is duplicate-free) iff there exists
an adjacent pair `(x, y)` in `extractAfter m u` that is not adjacent in `extractAfter m v`. -/
def adjMismatchBranch (m : Fin 5) : HLRA where
  numStates := 10
  startState := 0
  acceptStates := [5, 7, 9]
  edges :=
    otherEdges [2] 0 .keep 0 ++
    [(0, .eqReg ⟨m.1, by omega⟩, .keep, 1),
     (1, .nonMarker, .loadR1, 2)] ++
    otherEdges [2, m.1] 2 .keep 2 ++
    [(2, .eqReg ⟨m.1, by omega⟩, .keep, 3),
     (3, .nonMarker, .loadR2, 4)] ++
    otherEdges [2] 4 .keep 4 ++
    [(4, .eqReg 2, .keep, 5)] ++
    otherEdges [m.1] 5 .keep 5 ++
    [(5, .eqReg ⟨m.1, by omega⟩, .keep, 6),
     (6, .neReg 5, .keep, 5),
     (6, .eqReg 5, .keep, 7)] ++
    otherEdges [m.1] 7 .keep 7 ++
    [(7, .eqReg ⟨m.1, by omega⟩, .keep, 8),
     (8, .neReg 6, .keep, 9),
     (9, .any, .keep, 9)]

/-- Well-formedness of `adjMismatchBranch`. -/
lemma adjMismatchBranch_wf (m : Fin 5) : (adjMismatchBranch m).WellFormed := by
  refine ⟨by simp [adjMismatchBranch], fun p g act q he => ?_⟩
  simp only [adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · simp [adjMismatchBranch]
  · simp [adjMismatchBranch]

/-- Exact specification of `adjMismatchBranch` when `extractAfter m v` is duplicate-free. -/
lemma adjMismatchBranch_spec (m : Fin 5) (hm2 : m.1 ≠ 2) {u v : List ℕ}
    (hu : CleanMarker m.1 u) (hv : CleanMarker m.1 v) (hnodup : (extractAfter m.1 v).Nodup) :
    (adjMismatchBranch m).Accepts 0 0 0 (u ++ 2 :: v) ↔
      ∃ x y, Adjacent x y (extractAfter m.1 u) ∧ ¬ Adjacent x y (extractAfter m.1 v) := by
  set B := adjMismatchBranch m
  have h2m : ∀ f ∈ [2, m.1], f < 5 := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> omega
  have hst9 : ∀ w a b, B.Accepts 9 a b w :=
    hlra_accepts_sink B 9 (by simp [B, adjMismatchBranch]) (by simp [B, adjMismatchBranch])
      (by simp [B, adjMismatchBranch])
  have hst7 : ∀ (w : List ℕ) (x y : ℕ), CleanMarker m.1 w →
      (B.Accepts 7 x y w ↔ (extractAfter m.1 w).head? ≠ some y) := by
    intro w x y hw
    induction hw with
    | nil => simp [B, adjMismatchBranch, HLRA.accepts_nil_iff]
    | @cons_other c w _ hcm hcw ih =>
      rw [extractAfter_cons_other hcm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | h | h | h | h | h | h | h |
          ⟨_, rfl, rfl, rfl⟩ | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact ih.mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hcm hholds)
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [m.1]
          (by simp [m.2]) 7 7 x y c .keep).mpr (by simpa using hcm)
        exact ⟨by simp [B, adjMismatchBranch], g, .keep, 7,
          by simp [B, adjMismatchBranch, hmem], hholds, ih.mpr hgoal⟩
    | @cons_mark z w hz hcw _ =>
      simp only [extractAfter_cons_cons, ↓reduceIte, List.head?_cons, ne_eq, Option.some.injEq]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | h | h | h | h | h | h | h |
          ⟨_, rfl, rfl, rfl⟩ | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · exact False.elim (otherEdges_not_mem (by simp [m.2]) h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, _⟩
          simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h |
            ⟨_, rfl, rfl, rfl⟩ | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · simpa using hholds2
      · intro hne
        exact ⟨by simp [B, adjMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 8,
          by simp [B, adjMismatchBranch],
          by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
          ⟨by simp [B, adjMismatchBranch], .neReg 6, .keep, 9,
            by simp [B, adjMismatchBranch],
            by simpa using hne,
            hst9 w x y⟩⟩
  have hst5 : ∀ (w : List ℕ) (x y : ℕ), CleanMarker m.1 w → (extractAfter m.1 w).Nodup →
      (B.Accepts 5 x y w ↔ ¬ Adjacent x y (extractAfter m.1 w)) := by
    intro w x y hw
    induction hw with
    | nil =>
      intro _
      simp only [B, adjMismatchBranch, HLRA.accepts_nil_iff, extractAfter_nil, adjacent_iff,
        List.length_nil, Nat.not_lt_zero, IsEmpty.exists_iff, exists_const, not_false_eq_true,
        iff_true]
      simp
    | @cons_other c w _ hcm hcw ih =>
      rw [extractAfter_cons_other hcm hcw]
      intro hnd
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h |
          h | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih hnd).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hcm hholds)
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [m.1]
          (by simp [m.2]) 5 5 x y c .keep).mpr (by simpa using hcm)
        exact ⟨by simp [B, adjMismatchBranch], g, .keep, 5,
          by simp [B, adjMismatchBranch, hmem], hholds, (ih hnd).mpr hgoal⟩
    | @cons_mark z w hz hcw ih =>
      simp only [extractAfter_cons_cons, ↓reduceIte, List.nodup_cons]
      rintro ⟨hz_not, hnd_w⟩
      rw [adjacent_cons_iff]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h |
          h | h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · exact False.elim (otherEdges_not_mem (by simp [m.2]) h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
          simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ |
            ⟨_, rfl, rfl, rfl⟩ | h | h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have hne : z ≠ x := by simpa using hholds2
            have hnot := (ih hnd_w).mp htail2
            rintro (⟨h1, _⟩ | h2)
            · exact hne h1
            · exact hnot h2
          · have heq : z = x := by simpa using hholds2
            subst heq
            have hhh := (hst7 w z y hcw).mp htail2
            rintro (⟨_, h1⟩ | h2)
            · exact hhh h1
            · exact hz_not (mem_of_adjacent_left h2)
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · intro hnot
        by_cases hzx : z = x
        · subst hzx
          have hhh : (extractAfter m.1 w).head? ≠ some y := fun h => hnot (Or.inl ⟨rfl, h⟩)
          exact ⟨by simp [B, adjMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 6,
            by simp [B, adjMismatchBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, adjMismatchBranch], .eqReg 5, .keep, 7,
              by simp [B, adjMismatchBranch],
              by simp,
              (hst7 w z y hcw).mpr hhh⟩⟩
        · have hnot' : ¬ Adjacent x y (extractAfter m.1 w) := fun h => hnot (Or.inr h)
          exact ⟨by simp [B, adjMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 6,
            by simp [B, adjMismatchBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, adjMismatchBranch], .neReg 5, .keep, 5,
              by simp [B, adjMismatchBranch],
              by simpa using hzx,
              (ih hnd_w).mpr hnot'⟩⟩
  have hst4 : ∀ (w : List ℕ) (x y : ℕ), 2 ∉ w →
      (B.Accepts 4 x y (w ++ 2 :: v) ↔ B.Accepts 5 x y v) := by
    intro w x y hw2
    refine hlra_accepts_skip_sep B 4 5 (by simp [B, adjMismatchBranch])
      (fun e he => by simp [B, adjMismatchBranch, he])
      (by simp [B, adjMismatchBranch]) ?_ hw2 _ _
    intro g act t hedge
    simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc, Prod.mk.injEq] at hedge
    rcases hedge with h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h |
      h | h <;> try omega
    · have := (otherEdges_elim h).1; omega
    · have := (otherEdges_elim h).1; omega
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · have := (otherEdges_elim h).1; omega
    · have := (otherEdges_elim h).1; omega
  have hst2 : ∀ (w : List ℕ) (x b : ℕ), CleanMarker m.1 w →
      (B.Accepts 2 x b (w ++ 2 :: v) ↔
        ∃ y, (extractAfter m.1 w).head? = some y ∧ ¬ Adjacent x y (extractAfter m.1 v)) := by
    intro w x b hw
    induction hw generalizing b with
    | nil =>
      simp only [List.nil_append, extractAfter_nil, List.head?_nil, reduceCtorEq, false_and,
        exists_false, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h |
        h | h <;> try omega
      · have := (otherEdges_elim h).1; omega
      · exact otherEdges_not_mem h2m h hholds (by simp)
      · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
        exact hm2 hholds.symm
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
    | @cons_other c w hc2 hcm hcw ih =>
      rw [List.cons_append, extractAfter_cons_other hcm hcw]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h |
          h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hcm hholds)
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2, m.1]
          h2m 2 2 x b c .keep).mpr (by simp [hc2, hcm])
        exact ⟨by simp [B, adjMismatchBranch], g, .keep, 2,
          by simp [B, adjMismatchBranch, hmem], hholds, (ih b).mpr hgoal⟩
    | @cons_mark y w hy hcw _ =>
      rw [List.cons_append, List.cons_append]
      simp only [extractAfter_cons_cons, ↓reduceIte, List.head?_cons, Option.some.injEq,
        exists_eq_left']
      have hw2 : 2 ∉ w := hcw.not_mem_two hm2
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h |
          h | h <;> try omega
        · have := (otherEdges_elim h).1; omega
        · exact False.elim (otherEdges_not_mem h2m h hholds (by simp))
        · rcases htail with ⟨_, g2, act2, q2, hedge2, _, htail2⟩
          simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h |
            h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · exact (hst5 v x y hv hnodup).mp ((hst4 w x y hw2).mp htail2)
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · intro hnot
        exact ⟨by simp [B, adjMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 3,
          by simp [B, adjMismatchBranch],
          by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
          ⟨by simp [B, adjMismatchBranch], .nonMarker, .loadR2, 4,
            by simp [B, adjMismatchBranch], hy,
            (hst4 w x y hw2).mpr ((hst5 v x y hv hnodup).mpr hnot)⟩⟩
  have hst0 : ∀ a b, B.Accepts 0 a b (u ++ 2 :: v) ↔
      ∃ x y, Adjacent x y (extractAfter m.1 u) ∧ ¬ Adjacent x y (extractAfter m.1 v) := by
    intro a b
    induction hu generalizing a b with
    | nil =>
      simp only [List.nil_append, extractAfter_nil, adjacent_iff, List.length_nil, Nat.not_lt_zero,
        IsEmpty.exists_iff, false_and, exists_false, iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h <;> try omega
      · exact otherEdges_not_mem (by simp) h hholds (by simp)
      · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
        exact hm2 hholds.symm
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
    | @cons_other c u hc2 hcm hcu ih =>
      rw [List.cons_append, extractAfter_cons_other hcm hcu]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h <;> try omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds
          exact False.elim (hcm hholds)
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2]
          (by simp) 0 0 a b c .keep).mpr (by simpa using hc2)
        exact ⟨by simp [B, adjMismatchBranch], g, .keep, 0,
          by simp [B, adjMismatchBranch, hmem], hholds, (ih a b).mpr hgoal⟩
    | @cons_mark x u hx hcu ih =>
      rw [List.cons_append, List.cons_append]
      simp only [extractAfter_cons_cons, ↓reduceIte]
      have hne_xm : x ≠ m.1 := by omega
      constructor
      · rintro ⟨_, g, act, q', hedge, _, htail⟩
        simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h <;> try omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h
          rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
          simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h |
            h | h | h <;> try omega
          · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h
            obtain ⟨p, q, hadj, hnot⟩ := (ih a b).mp htail2
            exact ⟨p, q, (adjacent_cons_iff p q x _).mpr (Or.inr hadj), hnot⟩
          · simp only [SymGuard.holds_eqReg, mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2] at hholds2
            exact False.elim (hne_xm hholds2)
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
        · rcases htail with ⟨_, g2, act2, q2, hedge2, _, htail2⟩
          simp only [B, adjMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h |
            h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · obtain ⟨y, hyh, hnot⟩ := (hst2 u x b hcu).mp htail2
            exact ⟨x, y, (adjacent_cons_iff x y x _).mpr (Or.inl ⟨rfl, hyh⟩), hnot⟩
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · rintro ⟨p, q, hadj, hnot⟩
        rcases (adjacent_cons_iff p q x _).mp hadj with ⟨rfl, hyh⟩ | hadj'
        · exact ⟨by simp [B, adjMismatchBranch], .eqReg ⟨m.1, by omega⟩, .keep, 1,
            by simp [B, adjMismatchBranch],
            by simp [mkAssign7_of_lt5 _ _ ⟨m.1, by omega⟩ m.2],
            ⟨by simp [B, adjMismatchBranch], .nonMarker, .loadR1, 2,
              by simp [B, adjMismatchBranch], hx,
              (hst2 u x b hcu).mpr ⟨q, hyh, hnot⟩⟩⟩
        · obtain ⟨g1, hm1, hh1⟩ := (exists_otherEdges_holds_iff [2]
            (by simp) 0 0 a b m.1 .keep).mpr (by simpa using hm2)
          obtain ⟨g2, hm2', hh2⟩ := (exists_otherEdges_holds_iff [2]
            (by simp) 0 0 a b x .keep).mpr (by simp; omega)
          exact ⟨by simp [B, adjMismatchBranch], g1, .keep, 0,
            by simp [B, adjMismatchBranch, hm1], hh1,
            ⟨by simp [B, adjMismatchBranch], g2, .keep, 0,
              by simp [B, adjMismatchBranch, hm2'], hh2, (ih a b).mpr ⟨p, q, hadj', hnot⟩⟩⟩
  exact hst0 0 0

/-- Start state of `headMismatchBranch m`. -/
@[simp] theorem headMismatchBranch_startState (m : Fin 5) :
    (headMismatchBranch m).startState = 0 := by rfl

/-- Start state of `lastMismatchBranch m`. -/
@[simp] theorem lastMismatchBranch_startState (m : Fin 5) :
    (lastMismatchBranch m).startState = 0 := by rfl

/-- Start state of `adjMismatchBranch m`. -/
@[simp] theorem adjMismatchBranch_startState (m : Fin 5) :
    (adjMismatchBranch m).startState = 0 := by rfl

end Papers.arxiv_2203_11826
