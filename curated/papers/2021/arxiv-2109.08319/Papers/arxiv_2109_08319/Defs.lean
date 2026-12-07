module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Cimatti, Luca Geatti, Nicola
   Gigante, Angelo Montanari, Stefano Tonetta, "Expressiveness of Extended Bounded Response
   LTL", arXiv:2109.08319, https://arxiv.org/abs/2109.08319, DOI:
   https://doi.org/10.4204/EPTCS.346.10. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Cslib.Computability.Languages.SafetyLiveness
public import CslibFrontier.Computability.Languages.StarFree

import Mathlib.Tactic.Push

/-!
# Core Definitions for Extended Bounded Response LTL (`arXiv:2109.08319`)

This module defines the syntax and semantics of Linear Temporal Logic with Past (`LTLP`),
its pure-future (`LTL`) and pure-past (`LTLFP`) fragments, safety and star-free language
classes (`SafetyClass`, `CoSafetyClass`, `OmegaSF`), `SafetyLTL`, Extended Bounded Response
LTL with Past (`LTLEBRP`), its pure-future fragment (`LTLEBR`), Bounded Past LTL (`LTLBP`),
and the canonical forms (`CanLTLEBRP`, `CanLTLEBR`, `FlatLTLEBR`, `NestedCanLTLEBR`), following
Sections 2–4 of Cimatti, Geatti, Gigante, Montanari, and Tonetta (`arXiv:2109.08319`).

## Main definitions

* `LTLP`, `LTLP.sat`, `LTLP.models`, `LTLP.lang`, `LTLP.finPastSat`, `LTLP.finLang`
* `IsSafetyLang`, `IsCoSafetyLang`, `SafetyClass`, `CoSafetyClass`, `IsOmegaStarFree`, `OmegaSF`
* `SafetyLTL`, `LTLEBRP`, `LTLEBR`, `LTLBP`, `CanLTLEBRP`, `CanLTLEBR`
* `FlatLTLEBR`, `NestedCanLTLEBR` (for the repaired canonical form of `LTLEBR`)
* Semantic expressiveness classes `semLTL`, `semLTLP`, `semLTLFP`, `semGAlpha`, `semFAlpha`,
  `semSafetyLTL`, `semLTLEBRP`, `semLTLEBR`, `semCanLTLEBRP`, `semCanLTLEBR`
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Language

universe u

variable {AP : Type u}

/-! ### Section 2.1: Linear Temporal Logic with Past (`LTLP`) -/

/-- Formulas of Linear Temporal Logic with Past (`LTLP`) over proposition letters `AP`
(`main.tex:282-297`). -/
inductive LTLP (AP : Type u) : Type u where
  /-- Atomic proposition `p ∈ AP`. -/
  | atom (p : AP)
  /-- Logical negation `¬ φ`. -/
  | not (φ : LTLP AP)
  /-- Logical disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : LTLP AP)
  /-- Logical conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : LTLP AP)
  /-- Future next operator `X φ`. -/
  | next (φ : LTLP AP)
  /-- Future until operator `φ₁ U φ₂`. -/
  | untilOp (φ₁ φ₂ : LTLP AP)
  /-- Future release operator `φ₁ R φ₂`. -/
  | release (φ₁ φ₂ : LTLP AP)
  /-- Future eventually operator `F φ`. -/
  | eventually (φ : LTLP AP)
  /-- Future globally operator `G φ`. -/
  | globally (φ : LTLP AP)
  /-- Past yesterday operator `Y φ`. -/
  | yesterday (φ : LTLP AP)
  /-- Past since operator `φ₁ S φ₂`. -/
  | since (φ₁ φ₂ : LTLP AP)
  /-- Past triggered operator `φ₁ T φ₂`. -/
  | triggered (φ₁ φ₂ : LTLP AP)
  /-- Past once operator `O φ`. -/
  | once (φ : LTLP AP)
  /-- Past historically operator `H φ`. -/
  | historically (φ : LTLP AP)
  /-- Past weak yesterday operator `Z φ`. -/
  | weakYesterday (φ : LTLP AP)
  deriving DecidableEq

namespace LTLP

/-- Extract an arbitrary atomic proposition occurring in a formula. -/
def anyAtom : LTLP AP → AP
  | atom p => p
  | not φ => φ.anyAtom
  | or φ₁ _ => φ₁.anyAtom
  | and φ₁ _ => φ₁.anyAtom
  | next φ => φ.anyAtom
  | untilOp φ₁ _ => φ₁.anyAtom
  | release φ₁ _ => φ₁.anyAtom
  | eventually φ => φ.anyAtom
  | globally φ => φ.anyAtom
  | yesterday φ => φ.anyAtom
  | since φ₁ _ => φ₁.anyAtom
  | triggered φ₁ _ => φ₁.anyAtom
  | once φ => φ.anyAtom
  | historically φ => φ.anyAtom
  | weakYesterday φ => φ.anyAtom

/-- Iterated `next` operator `X^n φ`. -/
def nextIter : ℕ → LTLP AP → LTLP AP
  | 0, φ => φ
  | n + 1, φ => next (nextIter n φ)

/-- Iterated `yesterday` operator `Y^n φ`. -/
def yesterdayIter : ℕ → LTLP AP → LTLP AP
  | 0, φ => φ
  | n + 1, φ => yesterday (yesterdayIter n φ)

/-- Propositional truth `⊤` derived from an arbitrary proposition `p`. -/
def topOf (p : AP) : LTLP AP := or (atom p) (not (atom p))

/-- Propositional falsity `⊥` derived from an arbitrary proposition `p`. -/
def botOf (p : AP) : LTLP AP := and (atom p) (not (atom p))

/-- Implication `φ₁ → φ₂` as `¬ φ₁ ∨ φ₂`. -/
def imp (φ₁ φ₂ : LTLP AP) : LTLP AP := or (not φ₁) φ₂

/-- Finite conjunction over a list of formulas, defaulting to `topOf p` on `[]`. -/
def bigAnd (p : AP) : List (LTLP AP) → LTLP AP
  | [] => topOf p
  | [φ] => φ
  | φ :: fs => and φ (bigAnd p fs)

/-- Finite disjunction over a list of formulas, defaulting to `botOf p` on `[]`. -/
def bigOr (p : AP) : List (LTLP AP) → LTLP AP
  | [] => botOf p
  | [φ] => φ
  | φ :: fs => or φ (bigOr p fs)

/-- Satisfaction `σ, i ⊨ φ` of an `LTLP` formula on a state sequence `σ : ωSequence (Set AP)`
at position `i : ℕ` (`main.tex:342-356`). -/
def sat (σ : ωSequence (Set AP)) : ℕ → LTLP AP → Prop
  | i, atom p => p ∈ σ i
  | i, not φ => ¬ sat σ i φ
  | i, or φ₁ φ₂ => sat σ i φ₁ ∨ sat σ i φ₂
  | i, and φ₁ φ₂ => sat σ i φ₁ ∧ sat σ i φ₂
  | i, next φ => sat σ (i + 1) φ
  | i, untilOp φ₁ φ₂ => ∃ j ≥ i, sat σ j φ₂ ∧ ∀ k, i ≤ k → k < j → sat σ k φ₁
  | i, release φ₁ φ₂ =>
      (∀ j ≥ i, sat σ j φ₂) ∨ (∃ j ≥ i, sat σ j φ₁ ∧ ∀ k, i ≤ k → k ≤ j → sat σ k φ₂)
  | i, eventually φ => ∃ j ≥ i, sat σ j φ
  | i, globally φ => ∀ j ≥ i, sat σ j φ
  | i, yesterday φ => 0 < i ∧ sat σ (i - 1) φ
  | i, since φ₁ φ₂ => ∃ j ≤ i, sat σ j φ₂ ∧ ∀ k, j < k → k ≤ i → sat σ k φ₁
  | i, triggered φ₁ φ₂ =>
      (∀ j ≤ i, sat σ j φ₂) ∨ (∃ j ≤ i, sat σ j φ₁ ∧ ∀ k, j ≤ k → k ≤ i → sat σ k φ₂)
  | i, once φ => ∃ j ≤ i, sat σ j φ
  | i, historically φ => ∀ j ≤ i, sat σ j φ
  | i, weakYesterday φ => i = 0 ∨ sat σ (i - 1) φ

/-- Satisfaction at the initial position `0`: `σ ⊨ φ` (`main.tex:358-360`). -/
def models (σ : ωSequence (Set AP)) (φ : LTLP AP) : Prop := sat σ 0 φ

/-- The `ω`-language `L(φ)` of an `LTLP` formula (`main.tex:367-369`). -/
def lang (φ : LTLP AP) : ωLanguage (Set AP) := ωLanguage.ofSet {σ | models σ φ}

/-- Semantic equivalence `φ ≡ ψ` of two `LTLP` formulas (`main.tex:362-364`). -/
def Equiv (φ ψ : LTLP AP) : Prop := ∀ σ, models σ φ ↔ models σ ψ

/-- Pure-future `LTL` fragment predicate: contains no past temporal operators. -/
def IsFuture : LTLP AP → Prop
  | atom _ => True
  | not φ => φ.IsFuture
  | or φ₁ φ₂ => φ₁.IsFuture ∧ φ₂.IsFuture
  | and φ₁ φ₂ => φ₁.IsFuture ∧ φ₂.IsFuture
  | next φ => φ.IsFuture
  | untilOp φ₁ φ₂ => φ₁.IsFuture ∧ φ₂.IsFuture
  | release φ₁ φ₂ => φ₁.IsFuture ∧ φ₂.IsFuture
  | eventually φ => φ.IsFuture
  | globally φ => φ.IsFuture
  | yesterday _ => False
  | since _ _ => False
  | triggered _ _ => False
  | once _ => False
  | historically _ => False
  | weakYesterday _ => False

/-- Pure-past `LTLFP` fragment predicate: contains no future temporal operators
(`main.tex:316-319`). -/
def IsPurePast : LTLP AP → Prop
  | atom _ => True
  | not φ => φ.IsPurePast
  | or φ₁ φ₂ => φ₁.IsPurePast ∧ φ₂.IsPurePast
  | and φ₁ φ₂ => φ₁.IsPurePast ∧ φ₂.IsPurePast
  | next _ => False
  | untilOp _ _ => False
  | release _ _ => False
  | eventually _ => False
  | globally _ => False
  | yesterday φ => φ.IsPurePast
  | since φ₁ φ₂ => φ₁.IsPurePast ∧ φ₂.IsPurePast
  | triggered φ₁ φ₂ => φ₁.IsPurePast ∧ φ₂.IsPurePast
  | once φ => φ.IsPurePast
  | historically φ => φ.IsPurePast
  | weakYesterday φ => φ.IsPurePast

/-- Satisfaction of a pure-past formula on a finite word `w : List (Set AP)` at position `i`
(`main.tex:374-378`). -/
def finPastSat (w : List (Set AP)) : ℕ → LTLP AP → Prop
  | i, atom p => ∃ s, w[i]? = some s ∧ p ∈ s
  | i, not φ => ¬ finPastSat w i φ
  | i, or φ₁ φ₂ => finPastSat w i φ₁ ∨ finPastSat w i φ₂
  | i, and φ₁ φ₂ => finPastSat w i φ₁ ∧ finPastSat w i φ₂
  | i, yesterday φ => 0 < i ∧ finPastSat w (i - 1) φ
  | i, since φ₁ φ₂ => ∃ j ≤ i, finPastSat w j φ₂ ∧ ∀ k, j < k → k ≤ i → finPastSat w k φ₁
  | i, triggered φ₁ φ₂ =>
      (∀ j ≤ i, finPastSat w j φ₂) ∨
        (∃ j ≤ i, finPastSat w j φ₁ ∧ ∀ k, j ≤ k → k ≤ i → finPastSat w k φ₂)
  | i, once φ => ∃ j ≤ i, finPastSat w j φ
  | i, historically φ => ∀ j ≤ i, finPastSat w j φ
  | i, weakYesterday φ => i = 0 ∨ finPastSat w (i - 1) φ
  | _, next _ => False
  | _, untilOp _ _ => False
  | _, release _ _ => False
  | _, eventually _ => False
  | _, globally _ => False

/-- Finite-word language `L_f(φ)` of a pure-past formula (`main.tex:375-378`):
nonempty finite words `w = ⟨σ_0, …, σ_n⟩` satisfying `φ` at the last position `n`. -/
def finLang (φ : LTLP AP) : _root_.Language (Set AP) :=
  {w : List (Set AP) | 0 < w.length ∧ finPastSat w (w.length - 1) φ}

@[simp] theorem sat_atom (σ : ωSequence (Set AP)) (i : ℕ) (p : AP) :
    sat σ i (atom p) ↔ p ∈ σ i := Iff.rfl

@[simp] theorem sat_not (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    sat σ i (not φ) ↔ ¬ sat σ i φ := Iff.rfl

theorem sat_or (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (or φ₁ φ₂) ↔ sat σ i φ₁ ∨ sat σ i φ₂ := Iff.rfl

theorem sat_and (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (and φ₁ φ₂) ↔ sat σ i φ₁ ∧ sat σ i φ₂ := Iff.rfl

@[simp] theorem sat_next (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    sat σ i (next φ) ↔ sat σ (i + 1) φ := Iff.rfl

theorem sat_untilOp (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (untilOp φ₁ φ₂) ↔ ∃ j ≥ i, sat σ j φ₂ ∧ ∀ k, i ≤ k → k < j → sat σ k φ₁ :=
  Iff.rfl

theorem sat_release (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (release φ₁ φ₂) ↔
      (∀ j ≥ i, sat σ j φ₂) ∨ (∃ j ≥ i, sat σ j φ₁ ∧ ∀ k, i ≤ k → k ≤ j → sat σ k φ₂) :=
  Iff.rfl

theorem sat_eventually (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    sat σ i (eventually φ) ↔ ∃ j ≥ i, sat σ j φ := Iff.rfl

theorem sat_globally (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    sat σ i (globally φ) ↔ ∀ j ≥ i, sat σ j φ := Iff.rfl

theorem sat_yesterday (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    sat σ i (yesterday φ) ↔ 0 < i ∧ sat σ (i - 1) φ := Iff.rfl

theorem sat_since (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (since φ₁ φ₂) ↔ ∃ j ≤ i, sat σ j φ₂ ∧ ∀ k, j < k → k ≤ i → sat σ k φ₁ :=
  Iff.rfl

theorem sat_triggered (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (triggered φ₁ φ₂) ↔
      (∀ j ≤ i, sat σ j φ₂) ∨ (∃ j ≤ i, sat σ j φ₁ ∧ ∀ k, j ≤ k → k ≤ i → sat σ k φ₂) :=
  Iff.rfl

theorem sat_once (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    sat σ i (once φ) ↔ ∃ j ≤ i, sat σ j φ := Iff.rfl

theorem sat_historically (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    sat σ i (historically φ) ↔ ∀ j ≤ i, sat σ j φ := Iff.rfl

theorem sat_weakYesterday (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    sat σ i (weakYesterday φ) ↔ i = 0 ∨ sat σ (i - 1) φ := Iff.rfl

@[simp] theorem sat_topOf (σ : ωSequence (Set AP)) (i : ℕ) (p : AP) :
    sat σ i (topOf p) ↔ True := by
  simp [topOf, sat, em]

@[simp] theorem sat_botOf (σ : ωSequence (Set AP)) (i : ℕ) (p : AP) :
    sat σ i (botOf p) ↔ False := by
  simp [botOf, sat]

theorem sat_imp (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (imp φ₁ φ₂) ↔ (sat σ i φ₁ → sat σ i φ₂) := by
  simp [imp, sat, imp_iff_not_or]

@[simp] theorem sat_nextIter (σ : ωSequence (Set AP)) (i n : ℕ) (φ : LTLP AP) :
    sat σ i (nextIter n φ) ↔ sat σ (i + n) φ := by
  induction n generalizing i with
  | zero => simp [nextIter]
  | succ n ih =>
    simp only [nextIter, sat_next, ih]
    rw [show i + 1 + n = i + (n + 1) by omega]

theorem sat_yesterdayIter (σ : ωSequence (Set AP)) (i n : ℕ) (φ : LTLP AP) :
    sat σ i (yesterdayIter n φ) ↔ n ≤ i ∧ sat σ (i - n) φ := by
  induction n generalizing i with
  | zero => simp [yesterdayIter]
  | succ n ih =>
    simp only [yesterdayIter, sat_yesterday, ih]
    constructor
    · rintro ⟨hi, hni, hsat⟩
      refine ⟨by omega, ?_⟩
      rwa [show i - (n + 1) = i - 1 - n by omega]
    · rintro ⟨hni, hsat⟩
      refine ⟨by omega, by omega, ?_⟩
      rwa [show i - 1 - n = i - (n + 1) by omega]

theorem sat_bigAnd (σ : ωSequence (Set AP)) (i : ℕ) (p : AP) (fs : List (LTLP AP)) :
    sat σ i (bigAnd p fs) ↔ ∀ φ ∈ fs, sat σ i φ := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ fs ih =>
    cases fs with
    | nil => simp [bigAnd]
    | cons ψ rest =>
      simp only [bigAnd, sat_and, ih, List.mem_cons, forall_eq_or_imp]

theorem sat_bigOr (σ : ωSequence (Set AP)) (i : ℕ) (p : AP) (fs : List (LTLP AP)) :
    sat σ i (bigOr p fs) ↔ ∃ φ ∈ fs, sat σ i φ := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ fs ih =>
    cases fs with
    | nil => simp [bigOr]
    | cons ψ rest =>
      simp only [bigOr, sat_or, ih, List.mem_cons, exists_eq_or_imp]

@[simp] theorem mem_lang_iff (φ : LTLP AP) (σ : ωSequence (Set AP)) :
    σ ∈ lang φ ↔ models σ φ := Iff.rfl

theorem models_iff (σ : ωSequence (Set AP)) (φ : LTLP AP) :
    models σ φ ↔ sat σ 0 φ := Iff.rfl

theorem lang_eq_iff (φ ψ : LTLP AP) : lang φ = lang ψ ↔ Equiv φ ψ := by
  constructor
  · intro h σ
    have := congrArg (fun L => σ ∈ L) h
    simpa [mem_lang_iff] using this
  · intro h
    exact ωLanguage.mem_ext h

theorem isFuture_atom (p : AP) : (atom p).IsFuture := trivial
theorem isFuture_not {φ : LTLP AP} (h : φ.IsFuture) : φ.not.IsFuture := h
theorem isFuture_or {φ₁ φ₂ : LTLP AP} (h₁ : φ₁.IsFuture) (h₂ : φ₂.IsFuture) :
    (or φ₁ φ₂).IsFuture := ⟨h₁, h₂⟩
theorem isFuture_and {φ₁ φ₂ : LTLP AP} (h₁ : φ₁.IsFuture) (h₂ : φ₂.IsFuture) :
    (and φ₁ φ₂).IsFuture := ⟨h₁, h₂⟩
theorem isFuture_next {φ : LTLP AP} (h : φ.IsFuture) : φ.next.IsFuture := h
theorem isFuture_untilOp {φ₁ φ₂ : LTLP AP} (h₁ : φ₁.IsFuture) (h₂ : φ₂.IsFuture) :
    (untilOp φ₁ φ₂).IsFuture := ⟨h₁, h₂⟩
theorem isFuture_release {φ₁ φ₂ : LTLP AP} (h₁ : φ₁.IsFuture) (h₂ : φ₂.IsFuture) :
    (release φ₁ φ₂).IsFuture := ⟨h₁, h₂⟩
theorem isFuture_eventually {φ : LTLP AP} (h : φ.IsFuture) : φ.eventually.IsFuture := h
theorem isFuture_globally {φ : LTLP AP} (h : φ.IsFuture) : φ.globally.IsFuture := h

theorem isPurePast_atom (p : AP) : (atom p).IsPurePast := trivial
theorem isPurePast_not {φ : LTLP AP} (h : φ.IsPurePast) : φ.not.IsPurePast := h
theorem isPurePast_or {φ₁ φ₂ : LTLP AP} (h₁ : φ₁.IsPurePast) (h₂ : φ₂.IsPurePast) :
    (or φ₁ φ₂).IsPurePast := ⟨h₁, h₂⟩
theorem isPurePast_and {φ₁ φ₂ : LTLP AP} (h₁ : φ₁.IsPurePast) (h₂ : φ₂.IsPurePast) :
    (and φ₁ φ₂).IsPurePast := ⟨h₁, h₂⟩
theorem isPurePast_yesterday {φ : LTLP AP} (h : φ.IsPurePast) : φ.yesterday.IsPurePast := h
theorem isPurePast_since {φ₁ φ₂ : LTLP AP} (h₁ : φ₁.IsPurePast) (h₂ : φ₂.IsPurePast) :
    (since φ₁ φ₂).IsPurePast := ⟨h₁, h₂⟩
theorem isPurePast_triggered {φ₁ φ₂ : LTLP AP} (h₁ : φ₁.IsPurePast) (h₂ : φ₂.IsPurePast) :
    (triggered φ₁ φ₂).IsPurePast := ⟨h₁, h₂⟩
theorem isPurePast_once {φ : LTLP AP} (h : φ.IsPurePast) : φ.once.IsPurePast := h
theorem isPurePast_historically {φ : LTLP AP} (h : φ.IsPurePast) : φ.historically.IsPurePast := h
theorem isPurePast_weakYesterday {φ : LTLP AP} (h : φ.IsPurePast) :
    φ.weakYesterday.IsPurePast := h

theorem isFuture_not_iff {φ : LTLP AP} : φ.not.IsFuture ↔ φ.IsFuture := Iff.rfl
theorem isFuture_or_iff {φ₁ φ₂ : LTLP AP} :
    (or φ₁ φ₂).IsFuture ↔ φ₁.IsFuture ∧ φ₂.IsFuture := Iff.rfl
theorem isFuture_and_iff {φ₁ φ₂ : LTLP AP} :
    (and φ₁ φ₂).IsFuture ↔ φ₁.IsFuture ∧ φ₂.IsFuture := Iff.rfl
theorem isFuture_next_iff {φ : LTLP AP} : φ.next.IsFuture ↔ φ.IsFuture := Iff.rfl
theorem isFuture_untilOp_iff {φ₁ φ₂ : LTLP AP} :
    (untilOp φ₁ φ₂).IsFuture ↔ φ₁.IsFuture ∧ φ₂.IsFuture := Iff.rfl
theorem isFuture_release_iff {φ₁ φ₂ : LTLP AP} :
    (release φ₁ φ₂).IsFuture ↔ φ₁.IsFuture ∧ φ₂.IsFuture := Iff.rfl
theorem isFuture_eventually_iff {φ : LTLP AP} : φ.eventually.IsFuture ↔ φ.IsFuture := Iff.rfl
theorem isFuture_globally_iff {φ : LTLP AP} : φ.globally.IsFuture ↔ φ.IsFuture := Iff.rfl
theorem not_isFuture_yesterday (φ : LTLP AP) : ¬ φ.yesterday.IsFuture := id
theorem not_isFuture_since (φ₁ φ₂ : LTLP AP) : ¬ (since φ₁ φ₂).IsFuture := id
theorem not_isFuture_triggered (φ₁ φ₂ : LTLP AP) : ¬ (triggered φ₁ φ₂).IsFuture := id
theorem not_isFuture_once (φ : LTLP AP) : ¬ φ.once.IsFuture := id
theorem not_isFuture_historically (φ : LTLP AP) : ¬ φ.historically.IsFuture := id
theorem not_isFuture_weakYesterday (φ : LTLP AP) : ¬ φ.weakYesterday.IsFuture := id

theorem isPurePast_not_iff {φ : LTLP AP} : φ.not.IsPurePast ↔ φ.IsPurePast := Iff.rfl
theorem isPurePast_or_iff {φ₁ φ₂ : LTLP AP} :
    (or φ₁ φ₂).IsPurePast ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl
theorem isPurePast_and_iff {φ₁ φ₂ : LTLP AP} :
    (and φ₁ φ₂).IsPurePast ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl
theorem isPurePast_yesterday_iff {φ : LTLP AP} : φ.yesterday.IsPurePast ↔ φ.IsPurePast := Iff.rfl
theorem isPurePast_since_iff {φ₁ φ₂ : LTLP AP} :
    (since φ₁ φ₂).IsPurePast ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl
theorem isPurePast_triggered_iff {φ₁ φ₂ : LTLP AP} :
    (triggered φ₁ φ₂).IsPurePast ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl
theorem isPurePast_once_iff {φ : LTLP AP} : φ.once.IsPurePast ↔ φ.IsPurePast := Iff.rfl
theorem isPurePast_historically_iff {φ : LTLP AP} :
    φ.historically.IsPurePast ↔ φ.IsPurePast := Iff.rfl
theorem isPurePast_weakYesterday_iff {φ : LTLP AP} :
    φ.weakYesterday.IsPurePast ↔ φ.IsPurePast := Iff.rfl
theorem not_isPurePast_next (φ : LTLP AP) : ¬ φ.next.IsPurePast := id
theorem not_isPurePast_untilOp (φ₁ φ₂ : LTLP AP) : ¬ (untilOp φ₁ φ₂).IsPurePast := id
theorem not_isPurePast_release (φ₁ φ₂ : LTLP AP) : ¬ (release φ₁ φ₂).IsPurePast := id
theorem not_isPurePast_eventually (φ : LTLP AP) : ¬ φ.eventually.IsPurePast := id
theorem not_isPurePast_globally (φ : LTLP AP) : ¬ φ.globally.IsPurePast := id

theorem mem_finLang_iff (φ : LTLP AP) (w : List (Set AP)) :
    w ∈ finLang φ ↔ 0 < w.length ∧ finPastSat w (w.length - 1) φ := Iff.rfl

theorem finPastSat_atom (w : List (Set AP)) (i : ℕ) (p : AP) :
    finPastSat w i (atom p) ↔ ∃ s, w[i]? = some s ∧ p ∈ s := Iff.rfl
theorem finPastSat_not (w : List (Set AP)) (i : ℕ) (φ : LTLP AP) :
    finPastSat w i (not φ) ↔ ¬ finPastSat w i φ := Iff.rfl
theorem finPastSat_or (w : List (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    finPastSat w i (or φ₁ φ₂) ↔ finPastSat w i φ₁ ∨ finPastSat w i φ₂ := Iff.rfl
theorem finPastSat_and (w : List (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    finPastSat w i (and φ₁ φ₂) ↔ finPastSat w i φ₁ ∧ finPastSat w i φ₂ := Iff.rfl
theorem finPastSat_yesterday (w : List (Set AP)) (i : ℕ) (φ : LTLP AP) :
    finPastSat w i (yesterday φ) ↔ 0 < i ∧ finPastSat w (i - 1) φ := Iff.rfl
theorem finPastSat_since (w : List (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    finPastSat w i (since φ₁ φ₂) ↔
      ∃ j ≤ i, finPastSat w j φ₂ ∧ ∀ k, j < k → k ≤ i → finPastSat w k φ₁ := Iff.rfl
theorem finPastSat_triggered (w : List (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    finPastSat w i (triggered φ₁ φ₂) ↔
      (∀ j ≤ i, finPastSat w j φ₂) ∨
        (∃ j ≤ i, finPastSat w j φ₁ ∧ ∀ k, j ≤ k → k ≤ i → finPastSat w k φ₂) := Iff.rfl
theorem finPastSat_once (w : List (Set AP)) (i : ℕ) (φ : LTLP AP) :
    finPastSat w i (once φ) ↔ ∃ j ≤ i, finPastSat w j φ := Iff.rfl
theorem finPastSat_historically (w : List (Set AP)) (i : ℕ) (φ : LTLP AP) :
    finPastSat w i (historically φ) ↔ ∀ j ≤ i, finPastSat w j φ := Iff.rfl
theorem finPastSat_weakYesterday (w : List (Set AP)) (i : ℕ) (φ : LTLP AP) :
    finPastSat w i (weakYesterday φ) ↔ i = 0 ∨ finPastSat w (i - 1) φ := Iff.rfl

theorem nextIter_zero (φ : LTLP AP) : nextIter 0 φ = φ := by rfl
theorem nextIter_succ (n : ℕ) (φ : LTLP AP) : nextIter (n + 1) φ = next (nextIter n φ) := by rfl
theorem yesterdayIter_zero (φ : LTLP AP) : yesterdayIter 0 φ = φ := by rfl
theorem yesterdayIter_succ (n : ℕ) (φ : LTLP AP) :
    yesterdayIter (n + 1) φ = yesterday (yesterdayIter n φ) := by rfl

theorem isFuture_topOf (p : AP) : (topOf p).IsFuture := by
  exact isFuture_or (isFuture_atom p) (isFuture_not (isFuture_atom p))

theorem isFuture_botOf (p : AP) : (botOf p).IsFuture := by
  exact isFuture_and (isFuture_atom p) (isFuture_not (isFuture_atom p))

theorem isPurePast_topOf (p : AP) : (topOf p).IsPurePast := by
  exact isPurePast_or (isPurePast_atom p) (isPurePast_not (isPurePast_atom p))

theorem isPurePast_botOf (p : AP) : (botOf p).IsPurePast := by
  exact isPurePast_and (isPurePast_atom p) (isPurePast_not (isPurePast_atom p))

theorem isFuture_nextIter (n : ℕ) {φ : LTLP AP} (h : φ.IsFuture) : (nextIter n φ).IsFuture := by
  induction n with
  | zero => exact h
  | succ n ih => exact isFuture_next ih

theorem isPurePast_yesterdayIter (n : ℕ) {φ : LTLP AP} (h : φ.IsPurePast) :
    (yesterdayIter n φ).IsPurePast := by
  induction n with
  | zero => exact h
  | succ n ih => exact isPurePast_yesterday ih

theorem isFuture_bigAnd (p : AP) (fs : List (LTLP AP)) (hfs : ∀ φ ∈ fs, φ.IsFuture) :
    (bigAnd p fs).IsFuture := by
  induction fs with
  | nil => exact isFuture_topOf p
  | cons φ rest ih =>
    cases rest with
    | nil => exact hfs φ (List.mem_cons_self ..)
    | cons ψ rest' =>
      exact isFuture_and (hfs φ (List.mem_cons_self ..))
        (ih fun x hx => hfs x (List.mem_cons_of_mem _ hx))

theorem isFuture_bigOr (p : AP) (fs : List (LTLP AP)) (hfs : ∀ φ ∈ fs, φ.IsFuture) :
    (bigOr p fs).IsFuture := by
  induction fs with
  | nil => exact isFuture_botOf p
  | cons φ rest ih =>
    cases rest with
    | nil => exact hfs φ (List.mem_cons_self ..)
    | cons ψ rest' =>
      exact isFuture_or (hfs φ (List.mem_cons_self ..))
        (ih fun x hx => hfs x (List.mem_cons_of_mem _ hx))

theorem isPurePast_bigAnd (p : AP) (fs : List (LTLP AP)) (hfs : ∀ φ ∈ fs, φ.IsPurePast) :
    (bigAnd p fs).IsPurePast := by
  induction fs with
  | nil => exact isPurePast_topOf p
  | cons φ rest ih =>
    cases rest with
    | nil => exact hfs φ (List.mem_cons_self ..)
    | cons ψ rest' =>
      exact isPurePast_and (hfs φ (List.mem_cons_self ..))
        (ih fun x hx => hfs x (List.mem_cons_of_mem _ hx))

theorem isPurePast_bigOr (p : AP) (fs : List (LTLP AP)) (hfs : ∀ φ ∈ fs, φ.IsPurePast) :
    (bigOr p fs).IsPurePast := by
  induction fs with
  | nil => exact isPurePast_botOf p
  | cons φ rest ih =>
    cases rest with
    | nil => exact hfs φ (List.mem_cons_self ..)
    | cons ψ rest' =>
      exact isPurePast_or (hfs φ (List.mem_cons_self ..))
        (ih fun x hx => hfs x (List.mem_cons_of_mem _ hx))

/-- Release is dual to until: `φ₁ R φ₂ ≡ ¬ ((¬ φ₁) U (¬ φ₂))`. -/
theorem sat_release_iff_not_until (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (release φ₁ φ₂) ↔ sat σ i (not (untilOp (not φ₁) (not φ₂))) := by
  classical
  simp only [sat, not_exists, not_and, not_forall, not_not]
  constructor
  · rintro (hAll | ⟨j, hij, h₁, h₂⟩) m him hm₂
    · exact absurd (hAll m him) hm₂
    · by_cases hmj : m ≤ j
      · exact absurd (h₂ m him hmj) hm₂
      · exact ⟨j, hij, by omega, h₁⟩
  · intro h
    by_cases hAll : ∀ j ≥ i, sat σ j φ₂
    · exact Or.inl hAll
    · push Not at hAll
      have hex : ∃ m, i ≤ m ∧ ¬ sat σ m φ₂ := hAll
      let m₀ := Nat.find hex
      have hm₀ : i ≤ m₀ ∧ ¬ sat σ m₀ φ₂ := Nat.find_spec hex
      obtain ⟨k, hik, hkm₀, hk₁⟩ := h m₀ hm₀.1 hm₀.2
      refine Or.inr ⟨k, hik, hk₁, fun r hir hrk => ?_⟩
      by_contra hr₂
      have hle : m₀ ≤ r := Nat.find_min' hex ⟨hir, hr₂⟩
      omega

/-- Equivalent universal-clause characterization of release. -/
theorem sat_release_iff_forall (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (release φ₁ φ₂) ↔ ∀ m ≥ i, sat σ m φ₂ ∨ ∃ k, i ≤ k ∧ k < m ∧ sat σ k φ₁ := by
  rw [sat_release_iff_not_until]
  simp only [sat]
  push Not
  constructor
  · intro h m him
    by_cases hm : sat σ m φ₂
    · exact Or.inl hm
    · exact Or.inr (h m him hm)
  · intro h m him hm
    exact (h m him).resolve_left hm

/-- Triggered is dual to since: `φ₁ T φ₂ ≡ ¬ ((¬ φ₁) S (¬ φ₂))`. -/
theorem sat_triggered_iff_not_since (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLP AP) :
    sat σ i (triggered φ₁ φ₂) ↔ sat σ i (not (since (not φ₁) (not φ₂))) := by
  classical
  simp only [sat, not_exists, not_and, not_forall, not_not]
  constructor
  · rintro (hAll | ⟨j, hji, h₁, h₂⟩) m hmi hm₂
    · exact absurd (hAll m hmi) hm₂
    · by_cases hjm : j ≤ m
      · exact absurd (h₂ m hjm hmi) hm₂
      · exact ⟨j, by omega, hji, h₁⟩
  · intro h
    by_cases hAll : ∀ j ≤ i, sat σ j φ₂
    · exact Or.inl hAll
    · push Not at hAll
      have hex : ∃ d, d ≤ i ∧ ¬ sat σ (i - d) φ₂ := by
        obtain ⟨m, hmi, hm⟩ := hAll
        exact ⟨i - m, by omega, by rwa [show i - (i - m) = m by omega]⟩
      let d₀ := Nat.find hex
      have hd₀ : d₀ ≤ i ∧ ¬ sat σ (i - d₀) φ₂ := Nat.find_spec hex
      obtain ⟨k, hkm, hki, hk₁⟩ := h (i - d₀) (by omega) hd₀.2
      refine Or.inr ⟨k, hki, hk₁, fun r hkr hri => ?_⟩
      by_contra hr₂
      have hle : d₀ ≤ i - r := Nat.find_min' hex ⟨by omega, by rwa [show i - (i - r) = r by omega]⟩
      omega

/-- Pure-future formulas are invariant under shifting the trace via `drop`. -/
theorem sat_drop_of_isFuture {φ : LTLP AP} (hφ : φ.IsFuture) (σ : ωSequence (Set AP)) (m i : ℕ) :
    sat (σ.drop m) i φ ↔ sat σ (m + i) φ := by
  induction φ generalizing i with
  | atom p => simp [sat]
  | not φ ih => exact not_congr (ih hφ i)
  | or φ₁ φ₂ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | and φ₁ φ₂ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | next φ ih =>
    simp only [sat_next]
    rw [ih hφ (i + 1), show m + (i + 1) = m + i + 1 by omega]
  | untilOp φ₁ φ₂ ih₁ ih₂ =>
    simp only [sat]
    constructor
    · rintro ⟨j, hij, hj, hk⟩
      refine ⟨m + j, by omega, (ih₂ hφ.2 j).1 hj, fun k hmk hkj => ?_⟩
      have h1 := hk (k - m) (by omega) (by omega)
      rw [ih₁ hφ.1 (k - m), show m + (k - m) = k by omega] at h1
      exact h1
    · rintro ⟨j, hmj, hj, hk⟩
      refine ⟨j - m, by omega, ?_, fun k hik hkj => ?_⟩
      · rw [ih₂ hφ.2 (j - m), show m + (j - m) = j by omega]
        exact hj
      · rw [ih₁ hφ.1 k]
        exact hk (m + k) (by omega) (by omega)
  | release φ₁ φ₂ ih₁ ih₂ =>
    simp only [sat]
    constructor
    · rintro (hAll | ⟨j, hij, hj, hk⟩)
      · left
        intro j hmj
        have h1 := hAll (j - m) (by omega)
        rw [ih₂ hφ.2 (j - m), show m + (j - m) = j by omega] at h1
        exact h1
      · right
        refine ⟨m + j, by omega, (ih₁ hφ.1 j).1 hj, fun k hmk hkj => ?_⟩
        have h1 := hk (k - m) (by omega) (by omega)
        rw [ih₂ hφ.2 (k - m), show m + (k - m) = k by omega] at h1
        exact h1
    · rintro (hAll | ⟨j, hmj, hj, hk⟩)
      · left
        intro j hij
        rw [ih₂ hφ.2 j]
        exact hAll (m + j) (by omega)
      · right
        refine ⟨j - m, by omega, ?_, fun k hik hkj => ?_⟩
        · rw [ih₁ hφ.1 (j - m), show m + (j - m) = j by omega]
          exact hj
        · rw [ih₂ hφ.2 k]
          exact hk (m + k) (by omega) (by omega)
  | eventually φ ih =>
    simp only [sat_eventually]
    constructor
    · rintro ⟨j, hij, hj⟩
      exact ⟨m + j, by omega, (ih hφ j).1 hj⟩
    · rintro ⟨j, hmj, hj⟩
      exact ⟨j - m, by omega, by rwa [ih hφ (j - m), show m + (j - m) = j by omega]⟩
  | globally φ ih =>
    simp only [sat_globally]
    constructor
    · intro h j hmj
      have h1 := h (j - m) (by omega)
      rwa [ih hφ (j - m), show m + (j - m) = j by omega] at h1
    · intro h j hij
      rw [ih hφ j]
      exact h (m + j) (by omega)
  | yesterday _ | since _ _ | triggered _ _ | once _ | historically _ | weakYesterday _ =>
    exact False.elim hφ

/-- Pure-past formulas depend only on the prefix `[0, i]` of a trace. -/
theorem sat_congr_of_isPurePast {φ : LTLP AP} (hφ : φ.IsPurePast) {σ τ : ωSequence (Set AP)}
    {i : ℕ} (h : ∀ k ≤ i, σ k = τ k) : sat σ i φ ↔ sat τ i φ := by
  induction φ generalizing i with
  | atom p => simp [sat, h i le_rfl]
  | not φ ih => exact not_congr (ih hφ h)
  | or φ₁ φ₂ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 h) (ih₂ hφ.2 h)
  | and φ₁ φ₂ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 h) (ih₂ hφ.2 h)
  | yesterday φ ih =>
    simp only [sat_yesterday]
    exact and_congr_right fun hi => ih hφ fun k hk => h k (by omega)
  | since φ₁ φ₂ ih₁ ih₂ =>
    simp only [sat]
    exact exists_congr fun j => and_congr_right fun hji =>
      and_congr (ih₂ hφ.2 fun k hk => h k (by omega))
        (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hki =>
          ih₁ hφ.1 fun m hm => h m (by omega))
  | triggered φ₁ φ₂ ih₁ ih₂ =>
    simp only [sat]
    exact or_congr
      (forall_congr' fun j => imp_congr_right fun hji => ih₂ hφ.2 fun k hk => h k (by omega))
      (exists_congr fun j => and_congr_right fun hji =>
        and_congr (ih₁ hφ.1 fun k hk => h k (by omega))
          (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hki =>
            ih₂ hφ.2 fun m hm => h m (by omega)))
  | once φ ih =>
    simp only [sat_once]
    exact exists_congr fun j => and_congr_right fun hji => ih hφ fun k hk => h k (by omega)
  | historically φ ih =>
    simp only [sat_historically]
    exact forall_congr' fun j => imp_congr_right fun hji => ih hφ fun k hk => h k (by omega)
  | weakYesterday φ ih =>
    simp only [sat_weakYesterday]
    exact or_congr_right (ih hφ fun k hk => h k (by omega))
  | next _ | untilOp _ _ | release _ _ | eventually _ | globally _ =>
    exact False.elim hφ

/-- Agreement between finite-word pure-past satisfaction and infinite-trace satisfaction
on any extension `w ++ω ys`. -/
theorem finPastSat_iff_sat_append {φ : LTLP AP} (hφ : φ.IsPurePast) (w : List (Set AP))
    (ys : ωSequence (Set AP)) {i : ℕ} (hi : i < w.length) :
    finPastSat w i φ ↔ sat (w ++ω ys) i φ := by
  induction φ generalizing i with
  | atom p =>
    simp only [finPastSat, sat_atom, List.getElem?_eq_getElem hi, Option.some.injEq,
      exists_eq_left', ωSequence.get_append_left i w ys hi]
  | not φ ih => exact not_congr (ih hφ hi)
  | or φ₁ φ₂ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 hi) (ih₂ hφ.2 hi)
  | and φ₁ φ₂ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 hi) (ih₂ hφ.2 hi)
  | yesterday φ ih =>
    simp only [finPastSat, sat_yesterday]
    exact and_congr_right fun hpos => ih hφ (by omega)
  | since φ₁ φ₂ ih₁ ih₂ =>
    simp only [finPastSat, sat]
    exact exists_congr fun j => and_congr_right fun hji =>
      and_congr (ih₂ hφ.2 (by omega))
        (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hki =>
          ih₁ hφ.1 (by omega))
  | triggered φ₁ φ₂ ih₁ ih₂ =>
    simp only [finPastSat, sat]
    exact or_congr
      (forall_congr' fun j => imp_congr_right fun hji => ih₂ hφ.2 (by omega))
      (exists_congr fun j => and_congr_right fun hji =>
        and_congr (ih₁ hφ.1 (by omega))
          (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hki =>
            ih₂ hφ.2 (by omega)))
  | once φ ih =>
    simp only [finPastSat, sat_once]
    exact exists_congr fun j => and_congr_right fun hji => ih hφ (by omega)
  | historically φ ih =>
    simp only [finPastSat, sat_historically]
    exact forall_congr' fun j => imp_congr_right fun hji => ih hφ (by omega)
  | weakYesterday φ ih =>
    simp only [finPastSat, sat_weakYesterday]
    exact or_congr_right (ih hφ (by omega))
  | next _ | untilOp _ _ | release _ _ | eventually _ | globally _ =>
    exact False.elim hφ

/-- A pure-past formula holds at position `n` of `σ` iff the prefix `σ.take (n + 1)` belongs to
its finite-word language `finLang φ`. -/
theorem take_succ_mem_finLang_iff {φ : LTLP AP} (hφ : φ.IsPurePast)
    (σ : ωSequence (Set AP)) (n : ℕ) :
    σ.take (n + 1) ∈ finLang φ ↔ sat σ n φ := by
  change 0 < (σ.take (n + 1)).length ∧ finPastSat (σ.take (n + 1)) ((σ.take (n + 1)).length - 1) φ ↔
    sat σ n φ
  simp only [ωSequence.length_take, Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
  have h := finPastSat_iff_sat_append hφ (σ.take (n + 1)) (σ.drop (n + 1)) (i := n) (by simp)
  simpa [ωSequence.append_take_drop] using h

end LTLP

/-! ### Section 2.2: Safety, Co-Safety, and Star-Free Classes -/

/-- Definition 1 (`def:safelang`, `main.tex:419-429`): an `ω`-language is a safety language
(in `SAFETY`) iff it is `ω`-regular and satisfies the safety bad-prefix condition
(`Cslib.ωLanguage.IsSafety`). -/
def IsSafetyLang {α : Type u} (L : ωLanguage α) : Prop :=
  L.IsRegular ∧ L.IsSafety

/-- The co-safety predicate: `L` is co-safety iff its complement `Lᶜ` is safety
(`main.tex:436-439`). -/
def IsCoSafetyLang {α : Type u} (L : ωLanguage α) : Prop :=
  IsSafetyLang Lᶜ

/-- The class `SAFETY` of safety `ω`-regular languages (`main.tex:427`). -/
def SafetyClass (α : Type u) : Set (ωLanguage α) := {L | IsSafetyLang L}

/-- The class `coSAFETY` of co-safety `ω`-regular languages (`main.tex:437`). -/
def CoSafetyClass (α : Type u) : Set (ωLanguage α) := {L | IsCoSafetyLang L}

/-- The class `SF⁺` of star-free languages of nonempty finite words (`main.tex:376, 466`). -/
def StarFreePlus (α : Type u) : Set (_root_.Language α) :=
  {K | Cslib.Language.IsStarFree K ∧ [] ∉ K}

/-- The class `coSAFETY_SF` (`main.tex:457-459`): `K * ⊤` for star-free `K`. -/
def CoSafetySF (α : Type u) : Set (ωLanguage α) :=
  {L | ∃ K : _root_.Language α, Cslib.Language.IsStarFree K ∧ L = K * (⊤ : ωLanguage α)}

/-- The class `SAFETY_SF` (`main.tex:452-455`): complements of `coSAFETY_SF`. -/
def SafetySF (α : Type u) : Set (ωLanguage α) := {L | Lᶜ ∈ CoSafetySF α}

/-- Inductive characterization of star-free `ω`-languages `ωSF` (Thomas 1979, 1988;
`main.tex:460, 466`): the smallest class of `ω`-languages containing `⊥` and closed under
binary union, complementation, and left-concatenation by a star-free finite-word language. -/
inductive IsOmegaStarFree {α : Type u} : ωLanguage α → Prop where
  | bot : IsOmegaStarFree ⊥
  | sup {L₁ L₂ : ωLanguage α} : IsOmegaStarFree L₁ → IsOmegaStarFree L₂ →
      IsOmegaStarFree (L₁ ⊔ L₂)
  | compl {L : ωLanguage α} : IsOmegaStarFree L → IsOmegaStarFree Lᶜ
  | hmul {K : _root_.Language α} {L : ωLanguage α} :
      Cslib.Language.IsStarFree K → IsOmegaStarFree L → IsOmegaStarFree (K * L)

/-- The class `ωSF` of star-free `ω`-regular languages (`main.tex:460`). -/
def OmegaSF (α : Type u) : Set (ωLanguage α) := {L | IsOmegaStarFree L}

/-- Safety LTL (`main.tex:441-445, 670-672`): pure-future `LTL` formulas in negation normal form
containing no existential temporal operators (`U` or `F`). -/
inductive SafetyLTL (AP : Type u) : Type u where
  | atom (p : AP)
  | negAtom (p : AP)
  | and (φ₁ φ₂ : SafetyLTL AP)
  | or (φ₁ φ₂ : SafetyLTL AP)
  | next (φ : SafetyLTL AP)
  | globally (φ : SafetyLTL AP)
  | release (φ₁ φ₂ : SafetyLTL AP)
  deriving DecidableEq

namespace SafetyLTL

/-- Iterated `next` operator inside `SafetyLTL`. -/
def nextIter : ℕ → SafetyLTL AP → SafetyLTL AP
  | 0, φ => φ
  | n + 1, φ => .next (nextIter n φ)

/-- Embed a `SafetyLTL` formula into `LTLP`. -/
def toLTLP : SafetyLTL AP → LTLP AP
  | atom p => .atom p
  | negAtom p => .not (.atom p)
  | and φ₁ φ₂ => .and φ₁.toLTLP φ₂.toLTLP
  | or φ₁ φ₂ => .or φ₁.toLTLP φ₂.toLTLP
  | next φ => .next φ.toLTLP
  | globally φ => .globally φ.toLTLP
  | release φ₁ φ₂ => .release φ₁.toLTLP φ₂.toLTLP

/-- Every `SafetyLTL` formula is pure-future. -/
theorem isFuture_toLTLP (φ : SafetyLTL AP) : φ.toLTLP.IsFuture := by
  induction φ with
  | atom _ => exact LTLP.isFuture_atom _
  | negAtom _ => exact LTLP.isFuture_not (LTLP.isFuture_atom _)
  | and _ _ ih₁ ih₂ => exact LTLP.isFuture_and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact LTLP.isFuture_or ih₁ ih₂
  | next _ ih => exact LTLP.isFuture_next ih
  | globally _ ih => exact LTLP.isFuture_globally ih
  | release _ _ ih₁ ih₂ => exact LTLP.isFuture_release ih₁ ih₂

/-- The `ω`-language of a `SafetyLTL` formula. -/
def lang (φ : SafetyLTL AP) : ωLanguage (Set AP) := φ.toLTLP.lang

@[simp] theorem toLTLP_atom (p : AP) : (atom p).toLTLP = .atom p := by rfl
@[simp] theorem toLTLP_negAtom (p : AP) : (negAtom p).toLTLP = .not (.atom p) := by rfl
@[simp] theorem toLTLP_and (φ₁ φ₂ : SafetyLTL AP) :
    (and φ₁ φ₂).toLTLP = .and φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem toLTLP_or (φ₁ φ₂ : SafetyLTL AP) :
    (or φ₁ φ₂).toLTLP = .or φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem toLTLP_next (φ : SafetyLTL AP) : (next φ).toLTLP = .next φ.toLTLP := by rfl
@[simp] theorem toLTLP_globally (φ : SafetyLTL AP) :
    (globally φ).toLTLP = .globally φ.toLTLP := by rfl
@[simp] theorem toLTLP_release (φ₁ φ₂ : SafetyLTL AP) :
    (release φ₁ φ₂).toLTLP = .release φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem mem_lang_iff (φ : SafetyLTL AP) (σ : ωSequence (Set AP)) :
    σ ∈ φ.lang ↔ LTLP.models σ φ.toLTLP := Iff.rfl

theorem sat_nextIter (σ : ωSequence (Set AP)) (t n : ℕ) (f : SafetyLTL AP) :
    LTLP.sat σ t (nextIter n f).toLTLP ↔ LTLP.sat σ (t + n) f.toLTLP := by
  induction n generalizing t with
  | zero => simp [nextIter]
  | succ n ih =>
    simp only [nextIter, toLTLP, LTLP.sat_next]
    rw [ih (t + 1), show t + 1 + n = t + (n + 1) by omega]

end SafetyLTL

theorem isSafetyLang_iff {α : Type u} (L : ωLanguage α) :
    IsSafetyLang L ↔ L.IsRegular ∧ L.IsSafety := Iff.rfl

theorem isCoSafetyLang_iff {α : Type u} (L : ωLanguage α) :
    IsCoSafetyLang L ↔ IsSafetyLang Lᶜ := Iff.rfl

theorem mem_safetyClass_iff {α : Type u} (L : ωLanguage α) :
    L ∈ SafetyClass α ↔ IsSafetyLang L := Iff.rfl

theorem mem_coSafetyClass_iff {α : Type u} (L : ωLanguage α) :
    L ∈ CoSafetyClass α ↔ IsCoSafetyLang L := Iff.rfl

theorem mem_starFreePlus_iff {α : Type u} (K : _root_.Language α) :
    K ∈ StarFreePlus α ↔ Cslib.Language.IsStarFree K ∧ [] ∉ K := Iff.rfl

theorem mem_coSafetySF_iff {α : Type u} (L : ωLanguage α) :
    L ∈ CoSafetySF α ↔ ∃ K : _root_.Language α,
      Cslib.Language.IsStarFree K ∧ L = K * (⊤ : ωLanguage α) := Iff.rfl

theorem mem_safetySF_iff {α : Type u} (L : ωLanguage α) :
    L ∈ SafetySF α ↔ Lᶜ ∈ CoSafetySF α := Iff.rfl

theorem mem_omegaSF_iff {α : Type u} (L : ωLanguage α) :
    L ∈ OmegaSF α ↔ IsOmegaStarFree L := Iff.rfl


end Papers.arxiv_2109_08319
