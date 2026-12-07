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

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Set.Basic

/-!
# Linear Temporal Logic (LTL)

Formalization of Section 2.1 (*Linear Temporal Logic (LTL)*) of Takata, Senda, and Seki,
*Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in LTL Model
Checking* (`arXiv:2203.11826v1`, `main.tex:394-427`).

## Main definitions

* `Papers.arxiv_2203_11826.LTLFormula`: syntax of LTL formulas over a set of atomic
  propositions `At`.
* `Papers.arxiv_2203_11826.LTLFormula.satisfies`: satisfaction relation `w ⊨ φ` over infinite
  words `Cslib.ωSequence (Set At)`.
* `Papers.arxiv_2203_11826.LTLFormula.eventually`, `LTLFormula.always`: derived temporal
  operators `◇ φ` and `□ φ`.
* `Papers.arxiv_2203_11826.LTLFormula.size`: syntactic size `|φ|`.

## Main results

* `Papers.arxiv_2203_11826.LTLFormula.satisfies_eventually_iff`: semantic characterization of
  `◇ φ`.
* `Papers.arxiv_2203_11826.LTLFormula.satisfies_always_iff`: semantic characterization of `□ φ`.
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib

/-- Syntax of Linear Temporal Logic (LTL) formulas over a type `At` of atomic propositions
(`main.tex:403-408`). -/
inductive LTLFormula (At : Type*) : Type _ where
  /-- The constant truth formula `tt`. -/
  | tt : LTLFormula At
  /-- An atomic proposition `A ∈ At`. -/
  | atom (a : At) : LTLFormula At
  /-- Boolean negation `¬φ`. -/
  | neg (φ : LTLFormula At) : LTLFormula At
  /-- Boolean conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : LTLFormula At) : LTLFormula At
  /-- The next-time operator `X φ`. -/
  | next (φ : LTLFormula At) : LTLFormula At
  /-- The until operator `φ₁ U φ₂`. -/
  | until (φ₁ φ₂ : LTLFormula At) : LTLFormula At
  deriving DecidableEq

namespace LTLFormula

variable {At : Type*}

/-- Satisfaction relation `w ⊨ φ` for an infinite word `w : ωSequence (Set At)` over `Σ = 2^At`
and an LTL formula `φ` (`main.tex:409-423`). -/
@[expose] def satisfies (w : ωSequence (Set At)) : LTLFormula At → Prop
  | .tt => True
  | .atom a => a ∈ w 0
  | .neg φ => ¬ satisfies w φ
  | .and φ₁ φ₂ => satisfies w φ₁ ∧ satisfies w φ₂
  | .next φ => satisfies (w.drop 1) φ
  | .until φ₁ φ₂ => ∃ j : ℕ, satisfies (w.drop j) φ₂ ∧ ∀ i < j, satisfies (w.drop i) φ₁

/-- The eventually operator `◇ φ = tt U φ` (`main.tex:425`). -/
@[expose] def eventually (φ : LTLFormula At) : LTLFormula At :=
  .until .tt φ

/-- The always (globally) operator `□ φ = ¬◇(¬φ)` (`main.tex:426`). -/
@[expose] def always (φ : LTLFormula At) : LTLFormula At :=
  .neg (eventually (.neg φ))

/-- Syntactic size `|φ|` of an LTL formula (number of syntax-tree nodes). -/
@[expose] def size : LTLFormula At → ℕ
  | .tt => 1
  | .atom _ => 1
  | .neg φ => φ.size + 1
  | .and φ₁ φ₂ => φ₁.size + φ₂.size + 1
  | .next φ => φ.size + 1
  | .until φ₁ φ₂ => φ₁.size + φ₂.size + 1

@[simp] theorem satisfies_tt (w : ωSequence (Set At)) : satisfies w .tt ↔ True :=
  Iff.rfl

@[simp] theorem satisfies_atom (w : ωSequence (Set At)) (a : At) :
    satisfies w (.atom a) ↔ a ∈ w 0 :=
  Iff.rfl

@[simp] theorem satisfies_neg (w : ωSequence (Set At)) (φ : LTLFormula At) :
    satisfies w (.neg φ) ↔ ¬ satisfies w φ :=
  Iff.rfl

theorem satisfies_and_iff (w : ωSequence (Set At)) (φ₁ φ₂ : LTLFormula At) :
    satisfies w (.and φ₁ φ₂) ↔ satisfies w φ₁ ∧ satisfies w φ₂ :=
  Iff.rfl

@[simp] theorem satisfies_next (w : ωSequence (Set At)) (φ : LTLFormula At) :
    satisfies w (.next φ) ↔ satisfies (w.drop 1) φ :=
  Iff.rfl

theorem satisfies_until_iff (w : ωSequence (Set At)) (φ₁ φ₂ : LTLFormula At) :
    satisfies w (.until φ₁ φ₂) ↔
      ∃ j : ℕ, satisfies (w.drop j) φ₂ ∧ ∀ i < j, satisfies (w.drop i) φ₁ :=
  Iff.rfl

/-- Semantic characterization of `◇ φ`: `w ⊨ ◇ φ` iff `w(j:) ⊨ φ` for some `j : ℕ`. -/
theorem satisfies_eventually_iff (w : ωSequence (Set At)) (φ : LTLFormula At) :
    satisfies w (eventually φ) ↔ ∃ j : ℕ, satisfies (w.drop j) φ := by
  simp only [eventually, satisfies, implies_true, and_true]

/-- Semantic characterization of `□ φ`: `w ⊨ □ φ` iff `w(j:) ⊨ φ` for every `j : ℕ`. -/
theorem satisfies_always_iff (w : ωSequence (Set At)) (φ : LTLFormula At) :
    satisfies w (always φ) ↔ ∀ j : ℕ, satisfies (w.drop j) φ := by
  simp only [always, satisfies, satisfies_eventually_iff, not_exists, Classical.not_not]

/-- Semantic characterization of `□ A` for an atomic proposition `A`: `w ⊨ □ A` iff `A ∈ w j` for
every `j : ℕ`. -/
theorem satisfies_always_atom_iff (w : ωSequence (Set At)) (a : At) :
    satisfies w (always (.atom a)) ↔ ∀ j : ℕ, a ∈ w j := by
  rw [satisfies_always_iff]
  constructor
  · intro h j
    have hj : a ∈ w (0 + j) := h j
    simpa only [Nat.zero_add] using hj
  · intro h j
    change a ∈ w (0 + j)
    simpa only [Nat.zero_add] using h j

theorem size_pos (φ : LTLFormula At) : 0 < φ.size := by
  cases φ <;> simp [size]

end LTLFormula

end Papers.arxiv_2203_11826
