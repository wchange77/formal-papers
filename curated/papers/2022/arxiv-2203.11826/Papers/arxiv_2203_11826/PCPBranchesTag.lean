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
# Position-Bit and Domino-Index Tag Mismatch Branches

Constructs and verifies the 7-register automaton tag-mismatch branches (`HLRA`) for the
unconditional PCP-to-RA-universality reduction:

* `posBitMismatchBranch` (`m = 4`, detecting conflicting bit tags on a shared position ID).
* `domIdxMismatchBranch N` (`m = 3`, detecting conflicting domino indices `< N` on a shared
  domino ID), together with `primrec_domIdxMismatchBranch`.
-/

public section

namespace Papers.arxiv_2203_11826

/-! ### Branch 8: Position-bit mismatch branch -/

/-- Branch accepting `u ++ [2] ++ v` iff some position ID `p` carries opposite bits in
`extractPosPairs u` and `extractPosPairs v`. -/
def posBitMismatchBranch : HLRA where
  numStates := 12
  startState := 0
  acceptStates := [11]
  edges :=
    otherEdges [2] 0 .keep 0 ++
    [(0, .eqReg 4, .keep, 1),
     (1, .nonMarker, .loadR1, 2),
     (2, .eqReg 0, .keep, 3),
     (2, .eqReg 1, .keep, 4)] ++
    otherEdges [2] 3 .keep 3 ++
    [(3, .eqReg 2, .keep, 5)] ++
    otherEdges [2] 4 .keep 4 ++
    [(4, .eqReg 2, .keep, 6),
     (5, .any, .keep, 5),
     (5, .eqReg 4, .keep, 7),
     (7, .eqReg 5, .keep, 8),
     (8, .eqReg 1, .keep, 11),
     (6, .any, .keep, 6),
     (6, .eqReg 4, .keep, 9),
     (9, .eqReg 5, .keep, 10),
     (10, .eqReg 0, .keep, 11),
     (11, .any, .keep, 11)]

/-- Well-formedness of `posBitMismatchBranch`. -/
lemma posBitMismatchBranch_wf : posBitMismatchBranch.WellFormed := by
  refine ⟨by simp [posBitMismatchBranch], fun p g act q he => ?_⟩
  simp only [posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ | h | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]
  · simp [posBitMismatchBranch]

/-- Exact specification of `posBitMismatchBranch`. -/
lemma posBitMismatchBranch_spec {u v : List ℕ} (hu : CleanPos u) (hv : CleanPos v) :
    posBitMismatchBranch.Accepts 0 0 0 (u ++ 2 :: v) ↔
      ∃ p b, (p, b) ∈ extractPosPairs u ∧ (p, !b) ∈ extractPosPairs v := by
  set B := posBitMismatchBranch
  have hst11 : ∀ w a b, B.Accepts 11 a b w :=
    hlra_accepts_sink B 11 (by simp [B, posBitMismatchBranch]) (by simp [B, posBitMismatchBranch])
      (by simp [B, posBitMismatchBranch])
  have hst56 : ∀ (target : Bool) (w : List ℕ) (r₁ b : ℕ), CleanPos w →
      (B.Accepts (if target then 5 else 6) r₁ b w ↔ (r₁, target) ∈ extractPosPairs w) := by
    intro target w r₁ b hw
    induction hw with
    | nil => cases target <;> simp [B, posBitMismatchBranch, HLRA.accepts_nil_iff]
    | @cons_other x w _ hx4 hcw ih =>
      rw [extractPosPairs_cons_other hx4]
      cases target
      · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
        constructor
        · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
          simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge
          rcases hedge with h | h | h | h | h | h | h | h | h | h | h | h | h |
            ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · exact ih.mp htail
          · exact False.elim (hx4 hholds)
        · intro hmem
          exact ⟨by simp [B, posBitMismatchBranch], .any, .keep, 6,
            by simp [B, posBitMismatchBranch], trivial, ih.mpr hmem⟩
      · simp only [↓reduceIte] at ih ⊢
        constructor
        · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
          simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge
          rcases hedge with h | h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ |
            ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · exact ih.mp htail
          · exact False.elim (hx4 hholds)
        · intro hmem
          exact ⟨by simp [B, posBitMismatchBranch], .any, .keep, 5,
            by simp [B, posBitMismatchBranch], trivial, ih.mpr hmem⟩
    | @cons_pos p d w hp hd hcw ih =>
      simp only [extractPosPairs_cons_four, List.mem_cons, Prod.mk.injEq]
      cases target
      · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
        constructor
        · rintro ⟨_, g, act, q', hedge, _, htail⟩
          simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge
          rcases hedge with h | h | h | h | h | h | h | h | h | h | h | h | h |
            ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
            simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc, Prod.mk.injEq] at hedge2
            rcases hedge2 with h | h | h | h | h | h | h | h | h | h | h | h | h |
              ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;> try omega
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
            · rcases htail2 with ⟨_, g3, act3, q3, hedge3, hholds3, htail3⟩
              simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, or_assoc, Prod.mk.injEq] at hedge3
              rcases hedge3 with h | h | h | h | h | h | h | h | h | h | h | h | h |
                ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h | h <;> try omega
              · have := (otherEdges_elim h).1; omega
              · have := (otherEdges_elim h).1; omega
              · have := (otherEdges_elim h).1; omega
              · exact Or.inr (ih.mp htail3)
              · rcases hd with rfl | rfl <;>
                  simp at hholds3
            · simp at hholds2; omega
          · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
            simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc, Prod.mk.injEq] at hedge2
            rcases hedge2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
              ⟨_, rfl, rfl, rfl⟩ | h | h <;> try omega
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
            · rcases htail2 with ⟨_, g3, act3, q3, hedge3, hholds3, _⟩
              simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, or_assoc, Prod.mk.injEq] at hedge3
              rcases hedge3 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
                ⟨_, rfl, rfl, rfl⟩ | h <;> try omega
              · have := (otherEdges_elim h).1; omega
              · have := (otherEdges_elim h).1; omega
              · have := (otherEdges_elim h).1; omega
              · have hp_eq : p = r₁ := by
                  simpa using hholds2
                have hd_eq : d = 0 := by
                  simpa using hholds3
                exact Or.inl ⟨hp_eq.symm, by simp [hd_eq]⟩
        · rintro (⟨rfl, hdb⟩ | hmem)
          · have hd0 : d = 0 := by
              rcases hd with rfl | rfl
              · rfl
              · simp at hdb
            exact ⟨by simp [B, posBitMismatchBranch], .eqReg 4, .keep, 9,
              by simp [B, posBitMismatchBranch], rfl,
              ⟨by simp [B, posBitMismatchBranch], .eqReg 5, .keep, 10,
                by simp [B, posBitMismatchBranch],
                by simp,
                ⟨by simp [B, posBitMismatchBranch], .eqReg 0, .keep, 11,
                  by simp [B, posBitMismatchBranch],
                  by simp [hd0],
                  hst11 w r₁ b⟩⟩⟩
          · exact ⟨by simp [B, posBitMismatchBranch], .any, .keep, 6,
              by simp [B, posBitMismatchBranch], trivial,
              ⟨by simp [B, posBitMismatchBranch], .any, .keep, 6,
                by simp [B, posBitMismatchBranch], trivial,
                ⟨by simp [B, posBitMismatchBranch], .any, .keep, 6,
                  by simp [B, posBitMismatchBranch], trivial, ih.mpr hmem⟩⟩⟩
      · simp only [↓reduceIte] at ih ⊢
        constructor
        · rintro ⟨_, g, act, q', hedge, _, htail⟩
          simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge
          rcases hedge with h | h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ |
            ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
            simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc, Prod.mk.injEq] at hedge2
            rcases hedge2 with h | h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ |
              ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
            · rcases htail2 with ⟨_, g3, act3, q3, hedge3, hholds3, htail3⟩
              simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, or_assoc, Prod.mk.injEq] at hedge3
              rcases hedge3 with h | h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ |
                ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h <;> try omega
              · have := (otherEdges_elim h).1; omega
              · have := (otherEdges_elim h).1; omega
              · have := (otherEdges_elim h).1; omega
              · exact Or.inr (ih.mp htail3)
              · rcases hd with rfl | rfl <;>
                  simp at hholds3
            · simp at hholds2; omega
          · rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
            simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc, Prod.mk.injEq] at hedge2
            rcases hedge2 with h | h | h | h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ |
              h | h | h | h | h | h <;> try omega
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
            · rcases htail2 with ⟨_, g3, act3, q3, hedge3, hholds3, _⟩
              simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, or_assoc, Prod.mk.injEq] at hedge3
              rcases hedge3 with h | h | h | h | h | h | h | h | h | h | h | h |
                ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h <;> try omega
              · have := (otherEdges_elim h).1; omega
              · have := (otherEdges_elim h).1; omega
              · have := (otherEdges_elim h).1; omega
              · have hp_eq : p = r₁ := by
                  simpa using hholds2
                have hd_eq : d = 1 := by
                  simpa using hholds3
                exact Or.inl ⟨hp_eq.symm, by simp [hd_eq]⟩
        · rintro (⟨rfl, hdb⟩ | hmem)
          · have hd1 : d = 1 := by
              rcases hd with rfl | rfl
              · simp at hdb
              · rfl
            exact ⟨by simp [B, posBitMismatchBranch], .eqReg 4, .keep, 7,
              by simp [B, posBitMismatchBranch], rfl,
              ⟨by simp [B, posBitMismatchBranch], .eqReg 5, .keep, 8,
                by simp [B, posBitMismatchBranch],
                by simp,
                ⟨by simp [B, posBitMismatchBranch], .eqReg 1, .keep, 11,
                  by simp [B, posBitMismatchBranch],
                  by simp [hd1],
                  hst11 w r₁ b⟩⟩⟩
          · exact ⟨by simp [B, posBitMismatchBranch], .any, .keep, 5,
              by simp [B, posBitMismatchBranch], trivial,
              ⟨by simp [B, posBitMismatchBranch], .any, .keep, 5,
                by simp [B, posBitMismatchBranch], trivial,
                ⟨by simp [B, posBitMismatchBranch], .any, .keep, 5,
                  by simp [B, posBitMismatchBranch], trivial, ih.mpr hmem⟩⟩⟩
  have hst3 : ∀ (w : List ℕ) (r₁ b : ℕ), 2 ∉ w →
      (B.Accepts 3 r₁ b (w ++ 2 :: v) ↔ B.Accepts 5 r₁ b v) := by
    intro w r₁ b hw2
    refine hlra_accepts_skip_sep B 3 5 (by simp [B, posBitMismatchBranch])
      (fun e he => by simp [B, posBitMismatchBranch, he])
      (by simp [B, posBitMismatchBranch]) ?_ hw2 _ _
    intro g act t hedge
    simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc, Prod.mk.injEq] at hedge
    rcases hedge with h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h |
      h | h | h | h <;> try omega
    · have := (otherEdges_elim h).1; omega
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · have := (otherEdges_elim h).1; omega
  have hst4 : ∀ (w : List ℕ) (r₁ b : ℕ), 2 ∉ w →
      (B.Accepts 4 r₁ b (w ++ 2 :: v) ↔ B.Accepts 6 r₁ b v) := by
    intro w r₁ b hw2
    refine hlra_accepts_skip_sep B 4 6 (by simp [B, posBitMismatchBranch])
      (fun e he => by simp [B, posBitMismatchBranch, he])
      (by simp [B, posBitMismatchBranch]) ?_ hw2 _ _
    intro g act t hedge
    simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc, Prod.mk.injEq] at hedge
    rcases hedge with h | h | h | h | h | h | h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h |
      h | h | h | h <;> try omega
    · have := (otherEdges_elim h).1; omega
    · have := (otherEdges_elim h).1; omega
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  have hst0 : ∀ a b, B.Accepts 0 a b (u ++ 2 :: v) ↔
      ∃ p bit, (p, bit) ∈ extractPosPairs u ∧ (p, !bit) ∈ extractPosPairs v := by
    intro a b
    induction hu generalizing a b with
    | nil =>
      simp only [List.nil_append, extractPosPairs_nil, List.not_mem_nil, false_and, exists_false,
        iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc, Prod.mk.injEq] at hedge
      rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h <;> try omega
      · exact otherEdges_not_mem (by simp) h hholds (by simp)
      · simp at hholds
      · have := (otherEdges_elim h).1; omega
      · have := (otherEdges_elim h).1; omega
    | @cons_other x u hx2 hx4 hcu ih =>
      rw [List.cons_append, extractPosPairs_cons_other hx4]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h <;> try omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h; exact (ih a b).mp htail
        · exact False.elim (hx4 hholds)
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2]
          (by simp) 0 0 a b x .keep).mpr (by simpa using hx2)
        exact ⟨by simp [B, posBitMismatchBranch], g, .keep, 0,
          by simp [B, posBitMismatchBranch, hmem], hholds, (ih a b).mpr hgoal⟩
    | @cons_pos p d u hp hd hcu ih =>
      rw [List.cons_append, List.cons_append, List.cons_append]
      simp only [extractPosPairs_cons_four, List.mem_cons, Prod.mk.injEq]
      have hu2 : 2 ∉ u := hcu.not_mem_two
      constructor
      · rintro ⟨_, g, act, q', hedge, _, htail⟩
        simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, Prod.mk.injEq] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h <;> try omega
        · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h
          rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
          simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h |
            h | h | h | h | h <;> try omega
          · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h
            rcases htail2 with ⟨_, g3, act3, q3, hedge3, hholds3, htail3⟩
            simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc, Prod.mk.injEq] at hedge3
            rcases hedge3 with h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h |
              h | h | h | h | h | h <;> try omega
            · obtain ⟨_, rfl, rfl⟩ := otherEdges_elim h
              obtain ⟨q, bit, hq1, hq2⟩ := (ih a b).mp htail3
              exact ⟨q, bit, Or.inr hq1, hq2⟩
            · rcases hd with rfl | rfl <;>
                simp at hholds3
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
          · simp at hholds2; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
        · rcases htail with ⟨_, g2, act2, q2, hedge2, _, htail2⟩
          simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc, Prod.mk.injEq] at hedge2
          rcases hedge2 with h | h | ⟨_, rfl, rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h |
            h | h | h | h | h <;> try omega
          · have := (otherEdges_elim h).1; omega
          · rcases htail2 with ⟨_, g3, act3, q3, hedge3, hholds3, htail3⟩
            simp only [B, posBitMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc, Prod.mk.injEq] at hedge3
            rcases hedge3 with h | h | h | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | h | h | h |
              h | h | h | h | h | h | h | h | h | h <;> try omega
            · have := (otherEdges_elim h).1; omega
            · have hd0 : d = 0 := by
                simpa using hholds3
              have hmem := (hst56 true v p b hv).mp ((hst3 u p b hu2).mp htail3)
              exact ⟨p, false, Or.inl ⟨rfl, by simp [hd0]⟩, hmem⟩
            · have hd1 : d = 1 := by
                simpa using hholds3
              have hmem := (hst56 false v p b hv).mp ((hst4 u p b hu2).mp htail3)
              exact ⟨p, true, Or.inl ⟨rfl, by simp [hd1]⟩, hmem⟩
            · have := (otherEdges_elim h).1; omega
            · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
          · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
        · have := (otherEdges_elim h).1; omega
      · rintro ⟨q, bit, (⟨rfl, rfl⟩ | hmem1), hmem2⟩
        · rcases hd with rfl | rfl
          · exact ⟨by simp [B, posBitMismatchBranch], .eqReg 4, .keep, 1,
              by simp [B, posBitMismatchBranch], rfl,
              ⟨by simp [B, posBitMismatchBranch], .nonMarker, .loadR1, 2,
                by simp [B, posBitMismatchBranch], hp,
                ⟨by simp [B, posBitMismatchBranch], .eqReg 0, .keep, 3,
                  by simp [B, posBitMismatchBranch], rfl,
                  (hst3 u q b hu2).mpr ((hst56 true v q b hv).mpr (by simpa using hmem2))⟩⟩⟩
          · exact ⟨by simp [B, posBitMismatchBranch], .eqReg 4, .keep, 1,
              by simp [B, posBitMismatchBranch], rfl,
              ⟨by simp [B, posBitMismatchBranch], .nonMarker, .loadR1, 2,
                by simp [B, posBitMismatchBranch], hp,
                ⟨by simp [B, posBitMismatchBranch], .eqReg 1, .keep, 4,
                  by simp [B, posBitMismatchBranch], rfl,
                  (hst4 u q b hu2).mpr ((hst56 false v q b hv).mpr (by simpa using hmem2))⟩⟩⟩
        · obtain ⟨g1, hm1, hh1⟩ := (exists_otherEdges_holds_iff [2]
            (by simp) 0 0 a b 4 .keep).mpr (by simp)
          obtain ⟨g2, hm2', hh2⟩ := (exists_otherEdges_holds_iff [2]
            (by simp) 0 0 a b p .keep).mpr (by simp; omega)
          obtain ⟨g3, hm3, hh3⟩ := (exists_otherEdges_holds_iff [2]
            (by simp) 0 0 a b d .keep).mpr (by rcases hd with rfl | rfl <;> simp)
          exact ⟨by simp [B, posBitMismatchBranch], g1, .keep, 0,
            by simp [B, posBitMismatchBranch, hm1], hh1,
            ⟨by simp [B, posBitMismatchBranch], g2, .keep, 0,
              by simp [B, posBitMismatchBranch, hm2'], hh2,
              ⟨by simp [B, posBitMismatchBranch], g3, .keep, 0,
                by simp [B, posBitMismatchBranch, hm3], hh3, (ih a b).mpr ⟨q, bit, hmem1, hmem2⟩⟩⟩⟩
  exact hst0 0 0

/-! ### Branch 9: Domino-index mismatch branch (`N` dominoes) -/

/-- Branch accepting `u ++ [2] ++ v` iff some domino ID `a` carries distinct unary indices
`r₁ ≠ r₂` (`< N`) in `extractDomPairs u` and `extractDomPairs v`. -/
def domIdxMismatchBranch (N : ℕ) : HLRA where
  numStates := 5 * N + 4
  startState := 0
  acceptStates := [5 * N + 3]
  edges :=
    otherEdges [2] 0 .keep 0 ++
    [(0, .eqReg 3, .keep, 1),
     (1, .nonMarker, .loadR1, 2),
     (5 * N + 3, .any, .keep, 5 * N + 3)] ++
    (List.range N).flatMap fun r =>
      (if r + 1 < N then [(2 + r, .eqReg 1, .keep, 2 + r + 1)] else []) ++
      [(2 + r, .eqReg 0, .keep, N + 2 + r)] ++
      otherEdges [2] (N + 2 + r) .keep (N + 2 + r) ++
      [(N + 2 + r, .eqReg 2, .keep, 2 * N + 2 + r),
       (2 * N + 2 + r, .any, .keep, 2 * N + 2 + r),
       (2 * N + 2 + r, .eqReg 3, .keep, 3 * N + 2 + r),
       (3 * N + 2 + r, .eqReg 5, .keep, 4 * N + 2 + r)] ++
      (if r = 0 then [(4 * N + 2, .eqReg 1, .keep, 5 * N + 3)]
       else [(4 * N + 2 + r, .eqReg 0, .keep, 5 * N + 3),
             (4 * N + 2 + r, .eqReg 1, .keep, 4 * N + 2 + (r - 1))])

/-- Well-formedness of `domIdxMismatchBranch N`. -/
lemma domIdxMismatchBranch_wf (N : ℕ) : (domIdxMismatchBranch N).WellFormed := by
  refine ⟨by simp [domIdxMismatchBranch], fun p g act q he => ?_⟩
  simp only [domIdxMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc, List.mem_flatMap, List.mem_range, Prod.mk.injEq] at he
  rcases he with h | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨r, hr, hblk⟩
  · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h; simp [domIdxMismatchBranch]
  · simp [domIdxMismatchBranch]
  · simp [domIdxMismatchBranch]
  · simp [domIdxMismatchBranch]
  · rcases hblk with h1 | ⟨rfl, rfl, rfl, rfl⟩ | h3 | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h2
    · split_ifs at h1 with hlt
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; simp [domIdxMismatchBranch]; omega
      · simp at h1
    · simp [domIdxMismatchBranch]; omega
    · obtain ⟨rfl, _, rfl⟩ := otherEdges_elim h3; simp [domIdxMismatchBranch]; omega
    · simp [domIdxMismatchBranch]; omega
    · simp [domIdxMismatchBranch]; omega
    · simp [domIdxMismatchBranch]; omega
    · simp [domIdxMismatchBranch]; omega
    · split_ifs at h2 with hr0
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl, rfl, rfl⟩; simp [domIdxMismatchBranch]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          (simp [domIdxMismatchBranch]; omega)

private lemma mem_domIdx_edges_iff (N p q : ℕ) (g : SymGuard) (act : RegAction) :
    (p, g, act, q) ∈ (domIdxMismatchBranch N).edges ↔
      (p, g, act, q) ∈ otherEdges [2] 0 .keep 0 ∨
      (p = 0 ∧ g = .eqReg 3 ∧ act = .keep ∧ q = 1) ∨
      (p = 1 ∧ g = .nonMarker ∧ act = .loadR1 ∧ q = 2) ∨
      (p = 5 * N + 3 ∧ g = .any ∧ act = .keep ∧ q = 5 * N + 3) ∨
      ∃ r < N,
        (r + 1 < N ∧ p = 2 + r ∧ g = .eqReg 1 ∧ act = .keep ∧ q = 2 + r + 1) ∨
        (p = 2 + r ∧ g = .eqReg 0 ∧ act = .keep ∧ q = N + 2 + r) ∨
        (p, g, act, q) ∈ otherEdges [2] (N + 2 + r) .keep (N + 2 + r) ∨
        (p = N + 2 + r ∧ g = .eqReg 2 ∧ act = .keep ∧ q = 2 * N + 2 + r) ∨
        (p = 2 * N + 2 + r ∧ g = .any ∧ act = .keep ∧ q = 2 * N + 2 + r) ∨
        (p = 2 * N + 2 + r ∧ g = .eqReg 3 ∧ act = .keep ∧ q = 3 * N + 2 + r) ∨
        (p = 3 * N + 2 + r ∧ g = .eqReg 5 ∧ act = .keep ∧ q = 4 * N + 2 + r) ∨
        (r = 0 ∧ p = 4 * N + 2 ∧ g = .eqReg 1 ∧ act = .keep ∧ q = 5 * N + 3) ∨
        (r ≠ 0 ∧ p = 4 * N + 2 + r ∧ g = .eqReg 0 ∧ act = .keep ∧ q = 5 * N + 3) ∨
        (r ≠ 0 ∧ p = 4 * N + 2 + r ∧ g = .eqReg 1 ∧ act = .keep ∧ q = 4 * N + 2 + (r - 1)) := by
  simp only [domIdxMismatchBranch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ((h | (h | h | h)) | ⟨r, hr, hblk⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, ?_⟩)))
      rcases hblk with ((((h1 | h2) | h3) | (h4 | h5 | h6 | h7)) | h8)
      · split_ifs at h1 with hlt
        · simp only [List.mem_singleton, Prod.mk.injEq] at h1
          exact Or.inl ⟨hlt, h1⟩
        · simp at h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
      · split_ifs at h8 with hr0
        · simp only [List.mem_singleton, Prod.mk.injEq] at h8
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr0, h8⟩)))))))
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h8
          rcases h8 with ha | hb
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl ⟨hr0, ha⟩))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr ⟨hr0, hb⟩))))))))
  · rintro (h | h | h | h | ⟨r, hr, hblk⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · refine Or.inr ⟨r, hr, ?_⟩
      rcases hblk with ⟨hlt, h1⟩ | h2 | h3 | h4 | h5 | h6 | h7 | ⟨hr0, h8⟩ | ⟨hr0, h9⟩ | ⟨hr0, h10⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (by simp [hlt, h1]))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inr (Or.inl h4))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h5)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h6))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h7))))
      · exact Or.inr (by simp [hr0, h8])
      · exact Or.inr (by simp [hr0, h9])
      · exact Or.inr (by simp [hr0, h10])

/-- Exact specification of `domIdxMismatchBranch N`. -/
lemma domIdxMismatchBranch_spec (N : ℕ) {u v : List ℕ} (hu : CleanDom N u) (hv : CleanDom N v) :
    (domIdxMismatchBranch N).Accepts 0 0 0 (u ++ 2 :: v) ↔
      ∃ a r₁ r₂, (a, r₁) ∈ extractDomPairs u ∧ (a, r₂) ∈ extractDomPairs v ∧ r₁ ≠ r₂ := by
  set B := domIdxMismatchBranch N
  have hsink : ∀ w a b, B.Accepts (5 * N + 3) a b w :=
    hlra_accepts_sink B (5 * N + 3) (by simp [B, domIdxMismatchBranch])
      (by simp [B, domIdxMismatchBranch])
      ((mem_domIdx_edges_iff N _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
  -- Phase 4: countdown at `4*N + 2 + j` on `replicate k 1 ++ 0 :: rest`
  have hcountDown : ∀ (j : ℕ), j < N → ∀ (k : ℕ) (w : List ℕ) (a b : ℕ),
      (B.Accepts (4 * N + 2 + j) a b (List.replicate k 1 ++ 0 :: w) ↔ k ≠ j) := by
    intro j
    induction j with
    | zero =>
      intro hj k w a b
      cases k with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, ne_eq, not_true_eq_false, iff_false]
        rintro ⟨_, g, act, q', hedge, hholds, _⟩
        rw [mem_domIdx_edges_iff] at hedge
        rcases hedge with h | h | h | h | ⟨r, hr, hblk⟩
        · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
        · omega
        · omega
        · omega
        · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | ⟨_, _, rfl, _, _⟩ | ⟨hr0, h1⟩ |
            ⟨hr0, h1⟩
          · omega
          · omega
          · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
          · omega
          · omega
          · omega
          · omega
          · simp at hholds
          · omega
          · omega
      | succ k' =>
        simp only [List.replicate_succ, List.cons_append, ne_eq, Nat.succ_ne_zero,
          not_false_eq_true, iff_true]
        refine ⟨by simp [B, domIdxMismatchBranch]; omega, .eqReg 1, .keep, 5 * N + 3, ?_, rfl,
          hsink _ a b⟩
        rw [mem_domIdx_edges_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl, rfl, rfl⟩)))))))⟩)))
    | succ j' ih =>
      intro hj k w a b
      cases k with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, ne_eq, Nat.zero_ne_add_one,
          not_false_eq_true, iff_true]
        refine ⟨by simp [B, domIdxMismatchBranch]; omega, .eqReg 0, .keep, 5 * N + 3, ?_, rfl,
          hsink _ a b⟩
        rw [mem_domIdx_edges_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j' + 1, hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.succ_ne_zero j', rfl, rfl, rfl, rfl⟩))))))))⟩)))
      | succ k' =>
        rw [List.replicate_succ, List.cons_append]
        constructor
        · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
          rw [mem_domIdx_edges_iff] at hedge
          rcases hedge with h | h | h | h | ⟨r, hr, hblk⟩
          · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
          · omega
          · omega
          · omega
          · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | ⟨_, h1⟩ |
              ⟨_, h1, rfl, _, _⟩ | ⟨_, h1, rfl, rfl, rfl⟩
            · omega
            · omega
            · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · simp at hholds
            · have hrj : r = j' + 1 := by omega
              subst hrj
              have hne := (ih (by omega) k' w a b).mp (by simpa using htail)
              omega
        · intro hne
          refine ⟨by simp [B, domIdxMismatchBranch]; omega, .eqReg 1, .keep, 4 * N + 2 + j', ?_,
            rfl, (ih (by omega) k' w a b).mpr (by omega)⟩
          rw [mem_domIdx_edges_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j' + 1, hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.succ_ne_zero j', rfl, rfl, rfl, rfl⟩))))))))⟩)))
  -- Phase 3: scan `v` at `2*N + 2 + r` looking for `(r₁, r₂)` with `r₂ ≠ r`
  have hscanBot : ∀ (r : ℕ), r < N → ∀ (w : List ℕ) (a b : ℕ), CleanDom N w →
      (B.Accepts (2 * N + 2 + r) a b w ↔ ∃ r₂, (a, r₂) ∈ extractDomPairs w ∧ r₂ ≠ r) := by
    intro r hr w a b hw
    induction hw with
    | nil =>
      simp only [B, domIdxMismatchBranch, HLRA.accepts_nil_iff, extractDomPairs_nil,
        List.not_mem_nil, false_and, exists_false, iff_false, List.mem_singleton, not_and]
      intro _; omega
    | @cons_other x w _ hx3 hcw ih =>
      rw [extractDomPairs_cons_other hx3]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        rw [mem_domIdx_edges_iff] at hedge
        rcases hedge with h | h | h | h | ⟨r', hr', hblk⟩
        · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
        · omega
        · omega
        · omega
        · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | ⟨h1, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩ |
            h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · omega
          · omega
          · have := (mem_otherEdges_iff [2] (N + 2 + r') (N + 2 + r') .keep _).mp h1; omega
          · omega
          · have : r' = r := by omega
            subst this; exact ih.mp htail
          · exact False.elim (hx3 hholds)
          · omega
          · omega
          · omega
          · omega
      · intro hgoal
        refine ⟨by simp [B, domIdxMismatchBranch]; omega, .any, .keep, 2 * N + 2 + r, ?_,
          trivial, ih.mpr hgoal⟩
        rw [mem_domIdx_edges_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩)))
    | @cons_dom d k w hd hk hcw ih =>
      rw [extractDomPairs_cons_dom]
      have hskip_any : ∀ (xs : List ℕ), (∀ z ∈ xs, z ≠ 3) →
          (B.Accepts (2 * N + 2 + r) a b (xs ++ w) ↔ B.Accepts (2 * N + 2 + r) a b w) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons z zs ihz =>
          have hz3 : z ≠ 3 := hxs z List.mem_cons_self
          have hzs3 : ∀ y ∈ zs, y ≠ 3 := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
          rw [List.cons_append]
          constructor
          · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
            rw [mem_domIdx_edges_iff] at hedge
            rcases hedge with h | h | h | h | ⟨r', hr', hblk⟩
            · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
            · omega
            · omega
            · omega
            · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | ⟨h1, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩ |
                h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
              · omega
              · omega
              · have := (mem_otherEdges_iff [2] (N + 2 + r') (N + 2 + r') .keep _).mp h1; omega
              · omega
              · have : r' = r := by omega
                subst this; exact (ihz hzs3).mp htail
              · exact False.elim (hz3 hholds)
              · omega
              · omega
              · omega
              · omega
          · intro hacc
            refine ⟨by simp [B, domIdxMismatchBranch]; omega, .any, .keep, 2 * N + 2 + r, ?_,
              trivial, (ihz hzs3).mpr hacc⟩
            rw [mem_domIdx_edges_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩)))
      have hxs3 : ∀ z ∈ d :: (List.replicate k 1 ++ [0]), z ≠ 3 := by
        intro z hz
        simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | ⟨_, rfl⟩ | rfl <;> omega
      change B.Accepts (2 * N + 2 + r) a b (3 :: (d :: (List.replicate k 1 ++ [0])) ++ w) ↔ _
      rw [List.cons_append]
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨_, g, act, q', hedge, _, htail⟩
        rw [mem_domIdx_edges_iff] at hedge
        rcases hedge with h | h | h | h | ⟨r', hr', hblk⟩
        · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
        · omega
        · omega
        · omega
        · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | ⟨h1, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩ |
            h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · omega
          · omega
          · have := (mem_otherEdges_iff [2] (N + 2 + r') (N + 2 + r') .keep _).mp h1; omega
          · omega
          · have : r' = r := by omega
            subst this
            obtain ⟨r₂, hm, hne⟩ := ih.mp ((hskip_any _ hxs3).mp htail)
            exact ⟨r₂, Or.inr hm, hne⟩
          · have : r' = r := by omega
            subst r'
            rcases htail with ⟨_, g2, act2, q2, hedge2, hholds2, htail2⟩
            rw [mem_domIdx_edges_iff] at hedge2
            rcases hedge2 with h | h | h | h | ⟨r'', hr'', hblk2⟩
            · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
            · omega
            · omega
            · omega
            · rcases hblk2 with ⟨_, h1⟩ | h1 | h1 | h1 | h1 | h1 | ⟨h1, rfl, rfl, rfl⟩ |
                ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
              · omega
              · omega
              · have := (mem_otherEdges_iff [2] (N + 2 + r'') (N + 2 + r'') .keep _).mp h1; omega
              · omega
              · omega
              · omega
              · have hr_eq : r'' = r := by omega
                subst r''
                have hda : d = a := by
                  simpa using hholds2
                have htail2' : B.Accepts (4 * N + 2 + r) a b (List.replicate k 1 ++ 0 :: w) := by
                  simpa [List.append_assoc] using htail2
                have hne := (hcountDown r hr k w a b).mp htail2'
                exact ⟨k, Or.inl ⟨hda.symm, rfl⟩, hne⟩
              · omega
              · omega
              · omega
          · omega
          · omega
          · omega
          · omega
      · rintro ⟨r₂, (⟨rfl, rfl⟩ | hm), hne⟩
        · refine ⟨by simp [B, domIdxMismatchBranch]; omega, .eqReg 3, .keep, 3 * N + 2 + r, ?_, rfl,
            ⟨by simp [B, domIdxMismatchBranch]; omega, .eqReg 5, .keep, 4 * N + 2 + r, ?_,
              by simp, ?_⟩⟩
          · rw [mem_domIdx_edges_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))⟩)))
          · rw [mem_domIdx_edges_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))⟩)))
          · simpa [List.append_assoc] using (hcountDown r hr r₂ w a b).mpr hne
        · refine ⟨by simp [B, domIdxMismatchBranch]; omega, .any, .keep, 2 * N + 2 + r, ?_,
            trivial, (hskip_any _ hxs3).mpr (ih.mpr ⟨r₂, hm, hne⟩)⟩
          rw [mem_domIdx_edges_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩)))
  -- Phase 2: skip rest of `u` at `N + 2 + r`
  have hskipTop : ∀ (r : ℕ), r < N → ∀ (w : List ℕ) (a b : ℕ), 2 ∉ w →
      (B.Accepts (N + 2 + r) a b (w ++ 2 :: v) ↔ B.Accepts (2 * N + 2 + r) a b v) := by
    intro r hr w a b hw2
    refine hlra_accepts_skip_sep B (N + 2 + r) (2 * N + 2 + r)
      (by simp [B, domIdxMismatchBranch]; omega)
      (fun e he => by
        rcases e with ⟨p, g, act, q⟩
        rw [mem_domIdx_edges_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inl he))⟩))))
      ((mem_domIdx_edges_iff N _ _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩))))) ?_ hw2 a b
    intro g act t hedge
    rw [mem_domIdx_edges_iff] at hedge
    rcases hedge with h | h | h | h | ⟨r', hr', hblk⟩
    · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
    · omega
    · omega
    · omega
    · rcases hblk with ⟨_, h1⟩ | h1 | h1 | ⟨h1, rfl, rfl, rfl⟩ | h1 | h1 | h1 | ⟨_, h1⟩ |
        ⟨_, h1⟩ | ⟨_, h1⟩
      · omega
      · omega
      · have hp := (mem_otherEdges_iff [2] (N + 2 + r') (N + 2 + r') .keep _).mp h1
        have : r' = r := by omega
        subst this; exact Or.inl h1
      · have : r' = r := by omega
        subst this; exact Or.inr ⟨rfl, rfl, rfl⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  -- Phase 1: count up `k` ones starting from state `2 + c` (`c + k < N`)
  have hcountUp : ∀ (k c : ℕ), c + k < N → ∀ (w : List ℕ) (a b : ℕ), 2 ∉ w →
      (B.Accepts (2 + c) a b ((List.replicate k 1 ++ [0]) ++ (w ++ 2 :: v)) ↔
        B.Accepts (2 * N + 2 + (c + k)) a b v) := by
    intro k
    induction k with
    | zero =>
      intro c hc w a b hw2
      simp only [List.replicate_zero, List.nil_append, List.singleton_append, Nat.add_zero]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        rw [mem_domIdx_edges_iff] at hedge
        rcases hedge with h | h | h | h | ⟨r, hr, hblk⟩
        · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
        · omega
        · omega
        · omega
        · rcases hblk with ⟨_, _, rfl, _, _⟩ | ⟨h1, rfl, rfl, rfl⟩ | h1 | h1 | h1 | h1 | h1 |
            ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · simp at hholds
          · have hrc : r = c := by omega
            subst r; exact (hskipTop c hc w a b hw2).mp htail
          · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · intro hacc
        refine ⟨by simp [B, domIdxMismatchBranch]; omega, .eqReg 0, .keep, N + 2 + c, ?_, rfl,
          (hskipTop c hc w a b hw2).mpr hacc⟩
        rw [mem_domIdx_edges_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩)))
    | succ k' ih =>
      intro c hc w a b hw2
      rw [List.replicate_succ, List.cons_append, List.cons_append]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        rw [mem_domIdx_edges_iff] at hedge
        rcases hedge with h | h | h | h | ⟨r, hr, hblk⟩
        · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
        · omega
        · omega
        · omega
        · rcases hblk with ⟨_, h1, rfl, rfl, rfl⟩ | ⟨_, rfl, _, _⟩ | h1 | h1 | h1 | h1 | h1 |
            ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · have hrc : r = c := by omega
            subst r
            have hres := (ih (c + 1) (by omega) w a b hw2).mp
              (by simpa [Nat.add_assoc] using htail)
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hres
          · simp at hholds
          · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · intro hacc
        refine ⟨by simp [B, domIdxMismatchBranch]; omega, .eqReg 1, .keep, 2 + c + 1, ?_, rfl, ?_⟩
        · rw [mem_domIdx_edges_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, by omega,
            Or.inl ⟨by omega, rfl, rfl, rfl, rfl⟩⟩)))
        · have hres := (ih (c + 1) (by omega) w a b hw2).mpr
            (by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hacc)
          simpa [Nat.add_assoc] using hres
  -- Phase 0: scan `u` from state 0
  have hst0 : ∀ a b, B.Accepts 0 a b (u ++ 2 :: v) ↔
      ∃ d r₁ r₂, (d, r₁) ∈ extractDomPairs u ∧ (d, r₂) ∈ extractDomPairs v ∧ r₁ ≠ r₂ := by
    intro a b
    induction hu generalizing a b with
    | nil =>
      simp only [List.nil_append, extractDomPairs_nil, List.not_mem_nil, false_and, exists_false,
        iff_false]
      rintro ⟨_, g, act, q', hedge, hholds, _⟩
      rw [mem_domIdx_edges_iff] at hedge
      rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | ⟨r, hr, hblk⟩
      · have hoth := (mem_otherEdges_iff [2] 0 0 .keep _).mp h
        rcases hoth with ⟨_, rfl, rfl, hg⟩
        have := (exists_otherEdges_holds_iff [2] (by simp) 0 0 a b 2 .keep).mp
          ⟨g, (mem_otherEdges_iff [2] 0 0 .keep _).mpr ⟨rfl, rfl, rfl, hg⟩, hholds⟩
        exact this (by simp)
      · simp at hholds
      · omega
      · omega
      · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
        · omega
        · omega
        · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    | @cons_other x u hx2 hx3 hcu ih =>
      rw [List.cons_append, extractDomPairs_cons_other hx3]
      constructor
      · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
        rw [mem_domIdx_edges_iff] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | ⟨r, hr, hblk⟩
        · have hoth := (mem_otherEdges_iff [2] 0 0 .keep _).mp h
          rcases hoth with ⟨_, rfl, rfl, _⟩
          exact (ih a b).mp htail
        · exact False.elim (hx3 hholds)
        · omega
        · omega
        · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · omega
          · omega
          · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · intro hgoal
        obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2]
          (by simp) 0 0 a b x .keep).mpr (by simpa using hx2)
        exact ⟨by simp [B, domIdxMismatchBranch], g, .keep, 0,
          (mem_domIdx_edges_iff N _ _ _ _).mpr (Or.inl hmem), hholds, (ih a b).mpr hgoal⟩
    | @cons_dom d r₁ u hd hr₁ hcu ih =>
      rw [extractDomPairs_cons_dom]
      have hskip0 : ∀ (xs : List ℕ), (∀ z ∈ xs, z ≠ 2 ∧ z ≠ 3) →
          (B.Accepts 0 a b (xs ++ (u ++ 2 :: v)) ↔ B.Accepts 0 a b (u ++ 2 :: v)) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons z zs ihz =>
          have hz := hxs z List.mem_cons_self
          have hzs : ∀ y ∈ zs, y ≠ 2 ∧ y ≠ 3 := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
          rw [List.cons_append]
          constructor
          · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
            rw [mem_domIdx_edges_iff] at hedge
            rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | ⟨r, hr, hblk⟩
            · have hoth := (mem_otherEdges_iff [2] 0 0 .keep _).mp h
              rcases hoth with ⟨_, rfl, rfl, _⟩
              exact (ihz hzs).mp htail
            · exact False.elim (hz.2 hholds)
            · omega
            · omega
            · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
              · omega
              · omega
              · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
              · omega
              · omega
              · omega
              · omega
              · omega
              · omega
              · omega
          · intro hacc
            obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2]
              (by simp) 0 0 a b z .keep).mpr (by simpa using hz.1)
            exact ⟨by simp [B, domIdxMismatchBranch], g, .keep, 0,
              (mem_domIdx_edges_iff N _ _ _ _).mpr (Or.inl hmem), hholds, (ihz hzs).mpr hacc⟩
      have hxs23 : ∀ z ∈ d :: (List.replicate r₁ 1 ++ [0]), z ≠ 2 ∧ z ≠ 3 := by
        intro z hz
        simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | ⟨_, rfl⟩ | rfl <;> omega
      have hu2 : 2 ∉ u := hcu.not_mem_two
      have hrw : (([3, d] ++ List.replicate r₁ 1 ++ [0]) ++ u) ++ 2 :: v =
          3 :: ((d :: (List.replicate r₁ 1 ++ [0])) ++ (u ++ 2 :: v)) := by
        simp [List.append_assoc]
      rw [hrw]
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨_, g, act, q', hedge, _, htail⟩
        rw [mem_domIdx_edges_iff] at hedge
        rcases hedge with h | ⟨_, rfl, rfl, rfl⟩ | h | h | ⟨r, hr, hblk⟩
        · have hoth := (mem_otherEdges_iff [2] 0 0 .keep _).mp h
          rcases hoth with ⟨_, rfl, rfl, _⟩
          obtain ⟨d', k1, k2, hm1, hm2, hne⟩ := (ih a b).mp ((hskip0 _ hxs23).mp htail)
          exact ⟨d', k1, k2, Or.inr hm1, hm2, hne⟩
        · rcases htail with ⟨_, g2, act2, q2, hedge2, _, htail2⟩
          rw [mem_domIdx_edges_iff] at hedge2
          rcases hedge2 with h | h | ⟨_, rfl, rfl, rfl⟩ | h | ⟨r, hr, hblk2⟩
          · have := (mem_otherEdges_iff [2] 0 0 .keep _).mp h; omega
          · omega
          · have h2acc := (hcountUp r₁ 0 (by omega) u d b hu2).mp
              (by simpa [List.append_assoc] using htail2)
            obtain ⟨r₂, hm2, hne⟩ := (hscanBot r₁ hr₁ v d b hv).mp (by simpa using h2acc)
            exact ⟨d, r₁, r₂, Or.inl ⟨rfl, rfl⟩, hm2, hne.symm⟩
          · omega
          · rcases hblk2 with ⟨_, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
            · omega
            · omega
            · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · omega
        · omega
        · rcases hblk with ⟨_, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · omega
          · omega
          · have := (mem_otherEdges_iff [2] (N + 2 + r) (N + 2 + r) .keep _).mp h1; omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · rintro ⟨d', k1, k2, (⟨rfl, rfl⟩ | hm1), hm2, hne⟩
        · refine ⟨by simp [B, domIdxMismatchBranch], .eqReg 3, .keep, 1,
            (mem_domIdx_edges_iff N _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)), rfl,
            ⟨by simp [B, domIdxMismatchBranch], .nonMarker, .loadR1, 2,
              (mem_domIdx_edges_iff N _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))),
              hd, ?_⟩⟩
          have h2acc := (hcountUp k1 0 (by omega) u d' b hu2).mpr
            (by simpa using (hscanBot k1 hr₁ v d' b hv).mpr ⟨k2, hm2, hne.symm⟩)
          simpa [List.append_assoc] using h2acc
        · obtain ⟨g, hmem, hholds⟩ := (exists_otherEdges_holds_iff [2]
            (by simp) 0 0 a b 3 .keep).mpr (by simp)
          exact ⟨by simp [B, domIdxMismatchBranch], g, .keep, 0,
            (mem_domIdx_edges_iff N _ _ _ _).mpr (Or.inl hmem), hholds,
            (hskip0 _ hxs23).mpr ((ih a b).mpr ⟨d', k1, k2, hm1, hm2, hne⟩)⟩
  exact hst0 0 0

/-! ### Primitive recursiveness of `domIdxMismatchBranch` -/

/-- Constructing `domIdxMismatchBranch N` from `N : ℕ` is primitive recursive. -/
theorem primrec_domIdxMismatchBranch : Primrec domIdxMismatchBranch := by
  have h5N : Primrec (fun N : ℕ => 5 * N) := Primrec.nat_mul.comp (Primrec.const 5) Primrec.id
  have hnum : Primrec (fun N : ℕ => 5 * N + 4) :=
    Primrec.nat_add.comp h5N (Primrec.const 4)
  have hsink : Primrec (fun N : ℕ => 5 * N + 3) :=
    Primrec.nat_add.comp h5N (Primrec.const 3)
  have hoth2 : Primrec (fun q : ℕ => otherEdges [2] q .keep q) := by
    have hcons : ∀ (g : SymGuard),
        Primrec₂ (fun (q : ℕ) (tl : List (ℕ × SymGuard × RegAction × ℕ)) =>
          (q, g, .keep, q) :: tl) := fun g =>
      Primrec.list_cons.comp
        (Primrec₂.pair.comp Primrec.fst
          (Primrec₂.pair.comp (Primrec.const g)
            (Primrec₂.pair.comp (Primrec.const RegAction.keep) Primrec.fst)))
        Primrec.snd
    have heq : (fun q : ℕ => otherEdges [2] q .keep q) =
        fun q =>
          (q, .eqReg 0, .keep, q) :: (q, .eqReg 1, .keep, q) ::
          (q, .eqReg 3, .keep, q) :: (q, .eqReg 4, .keep, q) ::
          [(q, .nonMarker, .keep, q)] := by
      funext q; rfl
    rw [heq]
    exact (hcons (.eqReg 0)).comp Primrec.id <|
      (hcons (.eqReg 1)).comp Primrec.id <|
        (hcons (.eqReg 3)).comp Primrec.id <|
          (hcons (.eqReg 4)).comp Primrec.id <|
            (hcons .nonMarker).comp Primrec.id (Primrec.const [])
  have hmkEdge : ∀ (g : SymGuard) (act : RegAction)
      {α : Type} [Primcodable α] {fp fq : α → ℕ},
      Primrec fp → Primrec fq →
      Primrec (fun x : α => (fp x, g, act, fq x)) := by
    intro g act α _ fp fq hfp hfq
    exact Primrec₂.pair.comp hfp
      (Primrec₂.pair.comp (Primrec.const g)
        (Primrec₂.pair.comp (Primrec.const act) hfq))
  have hpre : Primrec (fun N : ℕ =>
      otherEdges [2] 0 .keep 0 ++
      [(0, .eqReg 3, .keep, 1),
       (1, .nonMarker, .loadR1, 2),
       (5 * N + 3, .any, .keep, 5 * N + 3)]) :=
    Primrec.list_append.comp (Primrec.const (otherEdges [2] 0 .keep 0)) <|
      Primrec.list_cons.comp (Primrec.const (0, SymGuard.eqReg 3, RegAction.keep, 1)) <|
        Primrec.list_cons.comp (Primrec.const (1, SymGuard.nonMarker, RegAction.loadR1, 2)) <|
          Primrec.list_cons.comp (hmkEdge .any .keep hsink hsink) (Primrec.const [])
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hr : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have h2r : Primrec (fun p : ℕ × ℕ => 2 + p.2) := Primrec.nat_add.comp (Primrec.const 2) hr
  have h2r1 : Primrec (fun p : ℕ × ℕ => 2 + p.2 + 1) := Primrec.nat_add.comp h2r (Primrec.const 1)
  have hN2r : Primrec (fun p : ℕ × ℕ => p.1 + 2 + p.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hN (Primrec.const 2)) hr
  have h2N2r : Primrec (fun p : ℕ × ℕ => 2 * p.1 + 2 + p.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 2)) hr
  have h3N2r : Primrec (fun p : ℕ × ℕ => 3 * p.1 + 2 + p.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hN) (Primrec.const 2)) hr
  have h4N2r : Primrec (fun p : ℕ × ℕ => 4 * p.1 + 2 + p.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hN) (Primrec.const 2)) hr
  have h4N2 : Primrec (fun p : ℕ × ℕ => 4 * p.1 + 2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hN) (Primrec.const 2)
  have h4N2rm1 : Primrec (fun p : ℕ × ℕ => 4 * p.1 + 2 + (p.2 - 1)) :=
    Primrec.nat_add.comp h4N2 (Primrec.nat_sub.comp hr (Primrec.const 1))
  have h5N3p : Primrec (fun p : ℕ × ℕ => 5 * p.1 + 3) := hsink.comp hN
  have hpart1 : Primrec (fun p : ℕ × ℕ =>
      if p.2 + 1 < p.1 then [(2 + p.2, SymGuard.eqReg 1, RegAction.keep, 2 + p.2 + 1)] else []) :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_add.comp hr (Primrec.const 1)) hN)
      (Primrec.list_cons.comp (hmkEdge (.eqReg 1) .keep h2r h2r1) (Primrec.const []))
      (Primrec.const [])
  have hpart2 : Primrec (fun p : ℕ × ℕ =>
      [(2 + p.2, SymGuard.eqReg 0, RegAction.keep, p.1 + 2 + p.2)]) :=
    Primrec.list_cons.comp (hmkEdge (.eqReg 0) .keep h2r hN2r) (Primrec.const [])
  have hpart3 : Primrec (fun p : ℕ × ℕ => otherEdges [2] (p.1 + 2 + p.2) .keep (p.1 + 2 + p.2)) :=
    hoth2.comp hN2r
  have hpart4 : Primrec (fun p : ℕ × ℕ =>
      [(p.1 + 2 + p.2, SymGuard.eqReg 2, RegAction.keep, 2 * p.1 + 2 + p.2),
       (2 * p.1 + 2 + p.2, .any, .keep, 2 * p.1 + 2 + p.2),
       (2 * p.1 + 2 + p.2, .eqReg 3, .keep, 3 * p.1 + 2 + p.2),
       (3 * p.1 + 2 + p.2, .eqReg 5, .keep, 4 * p.1 + 2 + p.2)]) :=
    Primrec.list_cons.comp (hmkEdge (.eqReg 2) .keep hN2r h2N2r) <|
      Primrec.list_cons.comp (hmkEdge .any .keep h2N2r h2N2r) <|
        Primrec.list_cons.comp (hmkEdge (.eqReg 3) .keep h2N2r h3N2r) <|
          Primrec.list_cons.comp (hmkEdge (.eqReg 5) .keep h3N2r h4N2r) (Primrec.const [])
  have hpart5 : Primrec (fun p : ℕ × ℕ =>
      if p.2 = 0 then [(4 * p.1 + 2, SymGuard.eqReg 1, RegAction.keep, 5 * p.1 + 3)]
      else [(4 * p.1 + 2 + p.2, .eqReg 0, .keep, 5 * p.1 + 3),
            (4 * p.1 + 2 + p.2, .eqReg 1, .keep, 4 * p.1 + 2 + (p.2 - 1))]) :=
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
      (Primrec.list_cons.comp (hmkEdge (.eqReg 1) .keep h4N2 h5N3p) (Primrec.const []))
      (Primrec.list_cons.comp (hmkEdge (.eqReg 0) .keep h4N2r h5N3p) <|
        Primrec.list_cons.comp (hmkEdge (.eqReg 1) .keep h4N2r h4N2rm1) (Primrec.const []))
  have hbody : Primrec₂ (fun (N r : ℕ) =>
      (if r + 1 < N then [(2 + r, SymGuard.eqReg 1, RegAction.keep, 2 + r + 1)] else []) ++
      [(2 + r, .eqReg 0, .keep, N + 2 + r)] ++
      otherEdges [2] (N + 2 + r) .keep (N + 2 + r) ++
      [(N + 2 + r, .eqReg 2, .keep, 2 * N + 2 + r),
       (2 * N + 2 + r, .any, .keep, 2 * N + 2 + r),
       (2 * N + 2 + r, .eqReg 3, .keep, 3 * N + 2 + r),
       (3 * N + 2 + r, .eqReg 5, .keep, 4 * N + 2 + r)] ++
      (if r = 0 then [(4 * N + 2, .eqReg 1, .keep, 5 * N + 3)]
       else [(4 * N + 2 + r, .eqReg 0, .keep, 5 * N + 3),
             (4 * N + 2 + r, .eqReg 1, .keep, 4 * N + 2 + (r - 1))])) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp hpart1 hpart2) hpart3) hpart4) hpart5
  have hedges : Primrec (fun N : ℕ => (domIdxMismatchBranch N).edges) :=
    Primrec.list_append.comp hpre
      (Primrec.list_flatMap (Primrec.list_range.comp Primrec.id) hbody)
  have htuple : Primrec (fun N : ℕ => HLRA.equivTuple (domIdxMismatchBranch N)) :=
    Primrec₂.pair.comp hnum <|
      Primrec₂.pair.comp (Primrec.const 0) <|
        Primrec₂.pair.comp (Primrec.list_cons.comp hsink (Primrec.const [])) hedges
  exact (Primrec.of_equiv_symm (e := HLRA.equivTuple)).comp htuple

/-- Start state of `posBitMismatchBranch`. -/
@[simp] theorem posBitMismatchBranch_startState : posBitMismatchBranch.startState = 0 := by rfl

/-- Start state of `domIdxMismatchBranch N`. -/
@[simp] theorem domIdxMismatchBranch_startState (N : ℕ) :
    (domIdxMismatchBranch N).startState = 0 := by rfl

end Papers.arxiv_2203_11826
