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

public import Papers.arxiv_2109_08319.Defs
public import Papers.arxiv_2109_08319.EBRDefs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

/-!
# Strict Temporal Logic with Past (`StrictLTLP`) and Unified Finite/Infinite Semantics

This module defines the strict temporal calculus `StrictLTLP` (`bot`, `top`, `atom`, `not`, `or`,
`and`, strict until `sUntil`, strict since `sSince`) with unified satisfaction `satOpt` over both
infinite `ω`-words (`bound = none`) and finite prefixes (`bound = some N`), together with the
fragment predicates (`IsPureFuture`, `IsPurePast`, `IsSeparated`, `IsPosFutPast`), boundary
collapses (`collapsePastAtZero`, `collapseFutureAtLast`), and semantics-preserving translations
between `LTLP`, `StrictLTLP`, and `SafetyLTL`.
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.ωSequence Cslib.ωLanguage

universe u

variable {AP : Type u}

/-- Strict temporal calculus with primitive `bot`, `top`, `and`, `or`, `not`, strict until
(`sUntil`), and strict since (`sSince`). -/
inductive StrictLTLP (AP : Type u) : Type u where
  | bot
  | top
  | atom (p : AP)
  | not (φ : StrictLTLP AP)
  | or (φ₁ φ₂ : StrictLTLP AP)
  | and (φ₁ φ₂ : StrictLTLP AP)
  | sUntil (φ₁ φ₂ : StrictLTLP AP)
  | sSince (φ₁ φ₂ : StrictLTLP AP)
  deriving DecidableEq

namespace StrictLTLP

/-- Domain predicate for unified finite (`some N`) and infinite (`none`) word semantics. -/
def Within : Option ℕ → ℕ → Prop
  | none, _ => True
  | some N, k => k < N

theorem within_none (k : ℕ) : Within none k := trivial
theorem within_some_iff (N k : ℕ) : Within (some N) k ↔ k < N := Iff.rfl

theorem within_of_lt {bound : Option ℕ} {k j : ℕ} (hkj : k < j) (hj : Within bound j) :
    Within bound k := by
  cases bound with
  | none => trivial
  | some N => exact Nat.lt_trans hkj hj

theorem within_of_le {bound : Option ℕ} {k j : ℕ} (hkj : k ≤ j) (hj : Within bound j) :
    Within bound k := by
  cases bound with
  | none => trivial
  | some N => exact Nat.lt_of_le_of_lt hkj hj

/-- Unified satisfaction of `StrictLTLP` over infinite traces (`bound = none`) or finite prefixes
of length `N` (`bound = some N`). -/
def satOpt (bound : Option ℕ) (σ : ωSequence (Set AP)) : ℕ → StrictLTLP AP → Prop
  | _, bot => False
  | _, top => True
  | i, atom p => p ∈ σ i
  | i, not φ => ¬ satOpt bound σ i φ
  | i, or φ₁ φ₂ => satOpt bound σ i φ₁ ∨ satOpt bound σ i φ₂
  | i, and φ₁ φ₂ => satOpt bound σ i φ₁ ∧ satOpt bound σ i φ₂
  | i, sUntil φ₁ φ₂ =>
      ∃ j, i < j ∧ Within bound j ∧ satOpt bound σ j φ₂ ∧
        ∀ k, i < k → k < j → satOpt bound σ k φ₁
  | i, sSince φ₁ φ₂ =>
      ∃ j, j < i ∧ satOpt bound σ j φ₂ ∧ ∀ k, j < k → k < i → satOpt bound σ k φ₁

@[simp] theorem satOpt_bot (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) :
    satOpt b σ i bot ↔ False := Iff.rfl
@[simp] theorem satOpt_top (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) :
    satOpt b σ i top ↔ True := Iff.rfl
@[simp] theorem satOpt_atom (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) (p : AP) :
    satOpt b σ i (atom p) ↔ p ∈ σ i := Iff.rfl
@[simp] theorem satOpt_not (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) (φ : StrictLTLP AP) :
    satOpt b σ i (not φ) ↔ ¬ satOpt b σ i φ := Iff.rfl
theorem satOpt_or (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : StrictLTLP AP) :
    satOpt b σ i (or φ₁ φ₂) ↔ satOpt b σ i φ₁ ∨ satOpt b σ i φ₂ := Iff.rfl
theorem satOpt_and (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : StrictLTLP AP) :
    satOpt b σ i (and φ₁ φ₂) ↔ satOpt b σ i φ₁ ∧ satOpt b σ i φ₂ := Iff.rfl
theorem satOpt_sUntil (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : StrictLTLP AP) :
    satOpt b σ i (sUntil φ₁ φ₂) ↔
      ∃ j, i < j ∧ Within b j ∧ satOpt b σ j φ₂ ∧ ∀ k, i < k → k < j → satOpt b σ k φ₁ :=
  Iff.rfl
theorem satOpt_sSince (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : StrictLTLP AP) :
    satOpt b σ i (sSince φ₁ φ₂) ↔
      ∃ j, j < i ∧ satOpt b σ j φ₂ ∧ ∀ k, j < k → k < i → satOpt b σ k φ₁ :=
  Iff.rfl

/-- Unified semantic equivalence at all in-bounds positions of all finite and infinite traces. -/
def EquivOpt (φ ψ : StrictLTLP AP) : Prop :=
  ∀ bound σ i, Within bound i → (satOpt bound σ i φ ↔ satOpt bound σ i ψ)

theorem EquivOpt.apply {φ ψ : StrictLTLP AP} (h : EquivOpt φ ψ)
    (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ) (hi : Within b i) :
    satOpt b σ i φ ↔ satOpt b σ i ψ := h b σ i hi

theorem EquivOpt.of_iff {φ ψ : StrictLTLP AP}
    (h : ∀ b σ i, Within b i → (satOpt b σ i φ ↔ satOpt b σ i ψ)) : EquivOpt φ ψ := h

theorem EquivOpt.refl (φ : StrictLTLP AP) : EquivOpt φ φ := fun _ _ _ _ => Iff.rfl
theorem EquivOpt.symm {φ ψ : StrictLTLP AP} (h : EquivOpt φ ψ) : EquivOpt ψ φ :=
  fun b σ i hi => (h b σ i hi).symm
theorem EquivOpt.trans {φ ψ θ : StrictLTLP AP} (h₁ : EquivOpt φ ψ) (h₂ : EquivOpt ψ θ) :
    EquivOpt φ θ := fun b σ i hi => (h₁ b σ i hi).trans (h₂ b σ i hi)

theorem EquivOpt.not {φ ψ : StrictLTLP AP} (h : EquivOpt φ ψ) : EquivOpt φ.not ψ.not :=
  fun b σ i hi => not_congr (h b σ i hi)
theorem EquivOpt.or {φ₁ φ₂ ψ₁ ψ₂ : StrictLTLP AP} (h₁ : EquivOpt φ₁ ψ₁) (h₂ : EquivOpt φ₂ ψ₂) :
    EquivOpt (.or φ₁ φ₂) (.or ψ₁ ψ₂) :=
  fun b σ i hi => or_congr (h₁ b σ i hi) (h₂ b σ i hi)
theorem EquivOpt.and {φ₁ φ₂ ψ₁ ψ₂ : StrictLTLP AP} (h₁ : EquivOpt φ₁ ψ₁) (h₂ : EquivOpt φ₂ ψ₂) :
    EquivOpt (.and φ₁ φ₂) (.and ψ₁ ψ₂) :=
  fun b σ i hi => and_congr (h₁ b σ i hi) (h₂ b σ i hi)

theorem EquivOpt.sUntil {φ₁ φ₂ ψ₁ ψ₂ : StrictLTLP AP}
    (h₁ : EquivOpt φ₁ ψ₁) (h₂ : EquivOpt φ₂ ψ₂) :
    EquivOpt (.sUntil φ₁ φ₂) (.sUntil ψ₁ ψ₂) := by
  intro b σ i _
  simp only [satOpt_sUntil]
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj =>
    and_congr (h₂ b σ j hj)
      (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hkj =>
        h₁ b σ k (within_of_lt hkj hj))

theorem EquivOpt.sSince {φ₁ φ₂ ψ₁ ψ₂ : StrictLTLP AP}
    (h₁ : EquivOpt φ₁ ψ₁) (h₂ : EquivOpt φ₂ ψ₂) :
    EquivOpt (.sSince φ₁ φ₂) (.sSince ψ₁ ψ₂) := by
  intro b σ i hi
  simp only [satOpt_sSince]
  exact exists_congr fun j => and_congr_right fun hji =>
    and_congr (h₂ b σ j (within_of_lt hji hi))
      (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hki =>
        h₁ b σ k (within_of_lt hki hi))

/-- Pure-future predicate on `StrictLTLP` (no `sSince`). -/
def IsPureFuture : StrictLTLP AP → Prop
  | bot | top | atom _ => True
  | not φ => φ.IsPureFuture
  | or φ₁ φ₂ | and φ₁ φ₂ | sUntil φ₁ φ₂ => φ₁.IsPureFuture ∧ φ₂.IsPureFuture
  | sSince _ _ => False

/-- Pure-past predicate on `StrictLTLP` (no `sUntil`). -/
def IsPurePast : StrictLTLP AP → Prop
  | bot | top | atom _ => True
  | not φ => φ.IsPurePast
  | or φ₁ φ₂ | and φ₁ φ₂ | sSince φ₁ φ₂ => φ₁.IsPurePast ∧ φ₂.IsPurePast
  | sUntil _ _ => False

/-- Separated predicate: Boolean combination of pure-future and pure-past formulas. -/
def IsSeparated : StrictLTLP AP → Prop
  | bot | top | atom _ => True
  | not φ => φ.IsSeparated
  | or φ₁ φ₂ | and φ₁ φ₂ => φ₁.IsSeparated ∧ φ₂.IsSeparated
  | sUntil φ₁ φ₂ => φ₁.IsPureFuture ∧ φ₂.IsPureFuture
  | sSince φ₁ φ₂ => φ₁.IsPurePast ∧ φ₂.IsPurePast

/-- Positive-future + arbitrary-past fragment: `not` is only applied to pure-past formulas, and
`sSince` is only applied to pure-past formulas. -/
def IsPosFutPast : StrictLTLP AP → Prop
  | bot | top | atom _ => True
  | not φ => φ.IsPurePast
  | or φ₁ φ₂ | and φ₁ φ₂ | sUntil φ₁ φ₂ => φ₁.IsPosFutPast ∧ φ₂.IsPosFutPast
  | sSince φ₁ φ₂ => φ₁.IsPurePast ∧ φ₂.IsPurePast

theorem isPureFuture_bot : (bot : StrictLTLP AP).IsPureFuture := trivial
theorem isPureFuture_top : (top : StrictLTLP AP).IsPureFuture := trivial
theorem isPureFuture_atom (p : AP) : (atom p).IsPureFuture := trivial
theorem isPureFuture_not_iff {φ : StrictLTLP AP} : φ.not.IsPureFuture ↔ φ.IsPureFuture := Iff.rfl
theorem isPureFuture_or_iff {φ₁ φ₂ : StrictLTLP AP} :
    (or φ₁ φ₂).IsPureFuture ↔ φ₁.IsPureFuture ∧ φ₂.IsPureFuture := Iff.rfl
theorem isPureFuture_and_iff {φ₁ φ₂ : StrictLTLP AP} :
    (and φ₁ φ₂).IsPureFuture ↔ φ₁.IsPureFuture ∧ φ₂.IsPureFuture := Iff.rfl
theorem isPureFuture_sUntil_iff {φ₁ φ₂ : StrictLTLP AP} :
    (sUntil φ₁ φ₂).IsPureFuture ↔ φ₁.IsPureFuture ∧ φ₂.IsPureFuture := Iff.rfl
theorem not_isPureFuture_sSince (φ₁ φ₂ : StrictLTLP AP) : ¬ (sSince φ₁ φ₂).IsPureFuture := id

theorem isPurePast_bot : (bot : StrictLTLP AP).IsPurePast := trivial
theorem isPurePast_top : (top : StrictLTLP AP).IsPurePast := trivial
theorem isPurePast_atom (p : AP) : (atom p).IsPurePast := trivial
theorem isPurePast_not_iff {φ : StrictLTLP AP} : φ.not.IsPurePast ↔ φ.IsPurePast := Iff.rfl
theorem isPurePast_or_iff {φ₁ φ₂ : StrictLTLP AP} :
    (or φ₁ φ₂).IsPurePast ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl
theorem isPurePast_and_iff {φ₁ φ₂ : StrictLTLP AP} :
    (and φ₁ φ₂).IsPurePast ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl
theorem isPurePast_sSince_iff {φ₁ φ₂ : StrictLTLP AP} :
    (sSince φ₁ φ₂).IsPurePast ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl
theorem not_isPurePast_sUntil (φ₁ φ₂ : StrictLTLP AP) : ¬ (sUntil φ₁ φ₂).IsPurePast := id

theorem isSeparated_bot : (bot : StrictLTLP AP).IsSeparated := trivial
theorem isSeparated_top : (top : StrictLTLP AP).IsSeparated := trivial
theorem isSeparated_atom (p : AP) : (atom p).IsSeparated := trivial
theorem isSeparated_not_iff {φ : StrictLTLP AP} : φ.not.IsSeparated ↔ φ.IsSeparated := Iff.rfl
theorem isSeparated_or_iff {φ₁ φ₂ : StrictLTLP AP} :
    (or φ₁ φ₂).IsSeparated ↔ φ₁.IsSeparated ∧ φ₂.IsSeparated := Iff.rfl
theorem isSeparated_and_iff {φ₁ φ₂ : StrictLTLP AP} :
    (and φ₁ φ₂).IsSeparated ↔ φ₁.IsSeparated ∧ φ₂.IsSeparated := Iff.rfl
theorem isSeparated_sUntil_iff {φ₁ φ₂ : StrictLTLP AP} :
    (sUntil φ₁ φ₂).IsSeparated ↔ φ₁.IsPureFuture ∧ φ₂.IsPureFuture := Iff.rfl
theorem isSeparated_sSince_iff {φ₁ φ₂ : StrictLTLP AP} :
    (sSince φ₁ φ₂).IsSeparated ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl

theorem isPosFutPast_bot : (bot : StrictLTLP AP).IsPosFutPast := trivial
theorem isPosFutPast_top : (top : StrictLTLP AP).IsPosFutPast := trivial
theorem isPosFutPast_atom (p : AP) : (atom p).IsPosFutPast := trivial
theorem isPosFutPast_not_iff {φ : StrictLTLP AP} : φ.not.IsPosFutPast ↔ φ.IsPurePast := Iff.rfl
theorem isPosFutPast_or_iff {φ₁ φ₂ : StrictLTLP AP} :
    (or φ₁ φ₂).IsPosFutPast ↔ φ₁.IsPosFutPast ∧ φ₂.IsPosFutPast := Iff.rfl
theorem isPosFutPast_and_iff {φ₁ φ₂ : StrictLTLP AP} :
    (and φ₁ φ₂).IsPosFutPast ↔ φ₁.IsPosFutPast ∧ φ₂.IsPosFutPast := Iff.rfl
theorem isPosFutPast_sUntil_iff {φ₁ φ₂ : StrictLTLP AP} :
    (sUntil φ₁ φ₂).IsPosFutPast ↔ φ₁.IsPosFutPast ∧ φ₂.IsPosFutPast := Iff.rfl
theorem isPosFutPast_sSince_iff {φ₁ φ₂ : StrictLTLP AP} :
    (sSince φ₁ φ₂).IsPosFutPast ↔ φ₁.IsPurePast ∧ φ₂.IsPurePast := Iff.rfl

theorem IsPureFuture.isSeparated {φ : StrictLTLP AP} (h : φ.IsPureFuture) : φ.IsSeparated := by
  induction φ with
  | bot | top | atom _ => trivial
  | not _ ih => exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sUntil _ _ => exact h
  | sSince _ _ => exact False.elim h

theorem IsPurePast.isSeparated {φ : StrictLTLP AP} (h : φ.IsPurePast) : φ.IsSeparated := by
  induction φ with
  | bot | top | atom _ => trivial
  | not _ ih => exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sUntil _ _ => exact False.elim h
  | sSince _ _ => exact h

theorem IsPurePast.isPosFutPast {φ : StrictLTLP AP} (h : φ.IsPurePast) : φ.IsPosFutPast := by
  induction φ with
  | bot | top | atom _ => trivial
  | not _ => exact h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sUntil _ _ => exact False.elim h
  | sSince _ _ => exact h

/-- Structural size of a `StrictLTLP` formula. -/
def size : StrictLTLP AP → ℕ
  | bot | top | atom _ => 1
  | not φ => 1 + φ.size
  | or φ₁ φ₂ | and φ₁ φ₂ | sUntil φ₁ φ₂ | sSince φ₁ φ₂ => 1 + φ₁.size + φ₂.size

@[simp] theorem size_bot : (bot : StrictLTLP AP).size = 1 := by rfl
@[simp] theorem size_top : (top : StrictLTLP AP).size = 1 := by rfl
@[simp] theorem size_atom (p : AP) : (atom p).size = 1 := by rfl
@[simp] theorem size_not (φ : StrictLTLP AP) : φ.not.size = 1 + φ.size := by rfl
@[simp] theorem size_or (φ₁ φ₂ : StrictLTLP AP) :
    (or φ₁ φ₂).size = 1 + φ₁.size + φ₂.size := by rfl
@[simp] theorem size_and (φ₁ φ₂ : StrictLTLP AP) :
    (and φ₁ φ₂).size = 1 + φ₁.size + φ₂.size := by rfl
@[simp] theorem size_sUntil (φ₁ φ₂ : StrictLTLP AP) :
    (sUntil φ₁ φ₂).size = 1 + φ₁.size + φ₂.size := by rfl
@[simp] theorem size_sSince (φ₁ φ₂ : StrictLTLP AP) :
    (sSince φ₁ φ₂).size = 1 + φ₁.size + φ₂.size := by rfl

/-- Finite set of all `sSince`-subformulas of a formula. -/
def sinceSet [DecidableEq AP] : StrictLTLP AP → Finset (StrictLTLP AP)
  | bot | top | atom _ => ∅
  | not φ => φ.sinceSet
  | or φ₁ φ₂ | and φ₁ φ₂ | sUntil φ₁ φ₂ => φ₁.sinceSet ∪ φ₂.sinceSet
  | sSince φ₁ φ₂ => insert (.sSince φ₁ φ₂) (φ₁.sinceSet ∪ φ₂.sinceSet)

/-- Finite set of all `sUntil`-subformulas of a formula. -/
def untilSet [DecidableEq AP] : StrictLTLP AP → Finset (StrictLTLP AP)
  | bot | top | atom _ => ∅
  | not φ => φ.untilSet
  | or φ₁ φ₂ | and φ₁ φ₂ | sSince φ₁ φ₂ => φ₁.untilSet ∪ φ₂.untilSet
  | sUntil φ₁ φ₂ => insert (.sUntil φ₁ φ₂) (φ₁.untilSet ∪ φ₂.untilSet)

section SetAPI

variable [DecidableEq AP]

@[simp] theorem sinceSet_bot : (bot : StrictLTLP AP).sinceSet = ∅ := by rfl
@[simp] theorem sinceSet_top : (top : StrictLTLP AP).sinceSet = ∅ := by rfl
@[simp] theorem sinceSet_atom (p : AP) : (atom p).sinceSet = ∅ := by rfl
@[simp] theorem sinceSet_not (φ : StrictLTLP AP) : φ.not.sinceSet = φ.sinceSet := by rfl
@[simp] theorem sinceSet_or (φ₁ φ₂ : StrictLTLP AP) :
    (or φ₁ φ₂).sinceSet = φ₁.sinceSet ∪ φ₂.sinceSet := by rfl
@[simp] theorem sinceSet_and (φ₁ φ₂ : StrictLTLP AP) :
    (and φ₁ φ₂).sinceSet = φ₁.sinceSet ∪ φ₂.sinceSet := by rfl
@[simp] theorem sinceSet_sUntil (φ₁ φ₂ : StrictLTLP AP) :
    (sUntil φ₁ φ₂).sinceSet = φ₁.sinceSet ∪ φ₂.sinceSet := by rfl
@[simp] theorem sinceSet_sSince (φ₁ φ₂ : StrictLTLP AP) :
    (sSince φ₁ φ₂).sinceSet = insert (.sSince φ₁ φ₂) (φ₁.sinceSet ∪ φ₂.sinceSet) := by rfl

@[simp] theorem untilSet_bot : (bot : StrictLTLP AP).untilSet = ∅ := by rfl
@[simp] theorem untilSet_top : (top : StrictLTLP AP).untilSet = ∅ := by rfl
@[simp] theorem untilSet_atom (p : AP) : (atom p).untilSet = ∅ := by rfl
@[simp] theorem untilSet_not (φ : StrictLTLP AP) : φ.not.untilSet = φ.untilSet := by rfl
@[simp] theorem untilSet_or (φ₁ φ₂ : StrictLTLP AP) :
    (or φ₁ φ₂).untilSet = φ₁.untilSet ∪ φ₂.untilSet := by rfl
@[simp] theorem untilSet_and (φ₁ φ₂ : StrictLTLP AP) :
    (and φ₁ φ₂).untilSet = φ₁.untilSet ∪ φ₂.untilSet := by rfl
@[simp] theorem untilSet_sSince (φ₁ φ₂ : StrictLTLP AP) :
    (sSince φ₁ φ₂).untilSet = φ₁.untilSet ∪ φ₂.untilSet := by rfl
@[simp] theorem untilSet_sUntil (φ₁ φ₂ : StrictLTLP AP) :
    (sUntil φ₁ φ₂).untilSet = insert (.sUntil φ₁ φ₂) (φ₁.untilSet ∪ φ₂.untilSet) := by rfl

theorem sinceSet_eq_empty_iff (φ : StrictLTLP AP) :
    φ.sinceSet = ∅ ↔ φ.IsPureFuture := by
  induction φ with
  | bot | top | atom _ => simp [IsPureFuture]
  | not φ ih => simpa [IsPureFuture] using ih
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ | sUntil φ₁ φ₂ ih₁ ih₂ =>
    simp [IsPureFuture, ih₁, ih₂]
  | sSince φ₁ φ₂ => simp [IsPureFuture]

theorem untilSet_eq_empty_iff (φ : StrictLTLP AP) :
    φ.untilSet = ∅ ↔ φ.IsPurePast := by
  induction φ with
  | bot | top | atom _ => simp [IsPurePast]
  | not φ ih => simpa [IsPurePast] using ih
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ | sSince φ₁ φ₂ ih₁ ih₂ =>
    simp [IsPurePast, ih₁, ih₂]
  | sUntil φ₁ φ₂ => simp [IsPurePast]

theorem mem_sinceSet_spec {φ γ : StrictLTLP AP} (h : γ ∈ φ.sinceSet) :
    (∃ γ₁ γ₂, γ = .sSince γ₁ γ₂) ∧ γ.size ≤ φ.size ∧
      (φ.IsSeparated → γ.IsPurePast) := by
  induction φ with
  | bot | top | atom _ => simp at h
  | not φ ih =>
    obtain ⟨h1, h2, h3⟩ := ih h
    exact ⟨h1, by simp; omega, fun hs => h3 hs⟩
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [sinceSet_or, sinceSet_and, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨h1, h2, h3⟩ := ih₁ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.1⟩
    · obtain ⟨h1, h2, h3⟩ := ih₂ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.2⟩
  | sUntil φ₁ φ₂ ih₁ ih₂ =>
    simp only [sinceSet_sUntil, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨h1, h2, h3⟩ := ih₁ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.1.isSeparated⟩
    · obtain ⟨h1, h2, h3⟩ := ih₂ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.2.isSeparated⟩
  | sSince φ₁ φ₂ ih₁ ih₂ =>
    simp only [sinceSet_sSince, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact ⟨⟨φ₁, φ₂, rfl⟩, le_rfl, fun hs => hs⟩
    · obtain ⟨h1, h2, h3⟩ := ih₁ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.1.isSeparated⟩
    · obtain ⟨h1, h2, h3⟩ := ih₂ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.2.isSeparated⟩

theorem mem_untilSet_spec {φ γ : StrictLTLP AP} (h : γ ∈ φ.untilSet) :
    (∃ γ₁ γ₂, γ = .sUntil γ₁ γ₂) ∧ γ.size ≤ φ.size ∧
      (φ.IsSeparated → γ.IsPureFuture) := by
  induction φ with
  | bot | top | atom _ => simp at h
  | not φ ih =>
    obtain ⟨h1, h2, h3⟩ := ih h
    exact ⟨h1, by simp; omega, fun hs => h3 hs⟩
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [untilSet_or, untilSet_and, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨h1, h2, h3⟩ := ih₁ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.1⟩
    · obtain ⟨h1, h2, h3⟩ := ih₂ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.2⟩
  | sSince φ₁ φ₂ ih₁ ih₂ =>
    simp only [untilSet_sSince, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨h1, h2, h3⟩ := ih₁ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.1.isSeparated⟩
    · obtain ⟨h1, h2, h3⟩ := ih₂ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.2.isSeparated⟩
  | sUntil φ₁ φ₂ ih₁ ih₂ =>
    simp only [untilSet_sUntil, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact ⟨⟨φ₁, φ₂, rfl⟩, le_rfl, fun hs => hs⟩
    · obtain ⟨h1, h2, h3⟩ := ih₁ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.1.isSeparated⟩
    · obtain ⟨h1, h2, h3⟩ := ih₂ h
      exact ⟨h1, by simp; omega, fun hs => h3 hs.2.isSeparated⟩

/-- Replace top-level Boolean occurrences of `target` by `rep` (stopping at temporal operators). -/
def substTop (target rep : StrictLTLP AP) : StrictLTLP AP → StrictLTLP AP
  | bot => bot
  | top => top
  | atom p => atom p
  | not φ => not (substTop target rep φ)
  | or φ₁ φ₂ => or (substTop target rep φ₁) (substTop target rep φ₂)
  | and φ₁ φ₂ => and (substTop target rep φ₁) (substTop target rep φ₂)
  | sUntil φ₁ φ₂ => if sUntil φ₁ φ₂ = target then rep else sUntil φ₁ φ₂
  | sSince φ₁ φ₂ => if sSince φ₁ φ₂ = target then rep else sSince φ₁ φ₂

theorem satOpt_substTop_top {bound : Option ℕ} {σ : ωSequence (Set AP)} {k : ℕ}
    {target : StrictLTLP AP} (ht : satOpt bound σ k target) (φ : StrictLTLP AP) :
    satOpt bound σ k (substTop target top φ) ↔ satOpt bound σ k φ := by
  induction φ with
  | bot | top | atom _ => rfl
  | not _ ih => exact not_congr ih
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | sUntil φ₁ φ₂ =>
    unfold substTop
    split_ifs with h
    · subst h; simp [ht]
    · rfl
  | sSince φ₁ φ₂ =>
    unfold substTop
    split_ifs with h
    · subst h; simp [ht]
    · rfl

theorem satOpt_substTop_bot {bound : Option ℕ} {σ : ωSequence (Set AP)} {k : ℕ}
    {target : StrictLTLP AP} (ht : ¬ satOpt bound σ k target) (φ : StrictLTLP AP) :
    satOpt bound σ k (substTop target bot φ) ↔ satOpt bound σ k φ := by
  induction φ with
  | bot | top | atom _ => rfl
  | not _ ih => exact not_congr ih
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | sUntil φ₁ φ₂ =>
    unfold substTop
    split_ifs with h
    · subst h; simp [ht]
    · rfl
  | sSince φ₁ φ₂ =>
    unfold substTop
    split_ifs with h
    · subst h; simp [ht]
    · rfl

theorem isPurePast_substTop_const {target rep φ : StrictLTLP AP}
    (hrep : rep = top ∨ rep = bot) (hφ : φ.IsPurePast) : (substTop target rep φ).IsPurePast := by
  induction φ with
  | bot | top | atom _ => trivial
  | not _ ih => exact ih hφ
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | sUntil _ _ => exact False.elim hφ
  | sSince φ₁ φ₂ =>
    unfold substTop
    split_ifs
    · rcases hrep with rfl | rfl <;> trivial
    · exact hφ

theorem isSeparated_substTop_const {target rep φ : StrictLTLP AP}
    (hrep : rep = top ∨ rep = bot) (hφ : φ.IsSeparated) :
    (substTop target rep φ).IsSeparated := by
  induction φ with
  | bot | top | atom _ => trivial
  | not _ ih => exact ih hφ
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | sUntil _ _ | sSince _ _ =>
    unfold substTop
    split_ifs
    · rcases hrep with rfl | rfl <;> trivial
    · exact hφ

theorem isPosFutPast_substTop_const {target rep φ : StrictLTLP AP}
    (hrep : rep = top ∨ rep = bot) (hφ : φ.IsPosFutPast) :
    (substTop target rep φ).IsPosFutPast := by
  induction φ with
  | bot | top | atom _ => trivial
  | not ψ => exact isPurePast_substTop_const hrep hφ
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | sUntil _ _ | sSince _ _ =>
    unfold substTop
    split_ifs
    · rcases hrep with rfl | rfl <;> trivial
    · exact hφ

theorem sinceSet_substTop_subset {target rep φ : StrictLTLP AP}
    (hrep : rep = top ∨ rep = bot) (hsep : φ.IsSeparated)
    (hmax : ∀ x ∈ φ.sinceSet, x.size ≤ target.size) :
    (substTop target rep φ).sinceSet ⊆ φ.sinceSet.erase target := by
  induction φ with
  | bot | top | atom _ => simp [substTop]
  | not ψ ih => exact ih hsep hmax
  | or ψ₁ ψ₂ ih₁ ih₂ | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro x hx
    simp only [substTop, sinceSet_or, sinceSet_and, Finset.mem_union] at hx
    simp only [sinceSet_or, sinceSet_and, Finset.mem_erase, Finset.mem_union]
    rcases hx with hx | hx
    · have h1 := ih₁ hsep.1 (fun y hy => hmax y (Finset.mem_union_left _ hy)) hx
      rw [Finset.mem_erase] at h1
      exact ⟨h1.1, Or.inl h1.2⟩
    · have h2 := ih₂ hsep.2 (fun y hy => hmax y (Finset.mem_union_right _ hy)) hx
      rw [Finset.mem_erase] at h2
      exact ⟨h2.1, Or.inr h2.2⟩
  | sUntil ψ₁ ψ₂ =>
    have hempty : (StrictLTLP.sUntil ψ₁ ψ₂).sinceSet = ∅ :=
      (sinceSet_eq_empty_iff _).2 hsep
    unfold substTop
    split_ifs
    · rcases hrep with rfl | rfl <;> simp
    · simp [hempty]
  | sSince ψ₁ ψ₂ =>
    unfold substTop
    split_ifs with heq
    · rcases hrep with rfl | rfl <;> simp
    · intro x hx
      refine Finset.mem_erase.2 ⟨?_, hx⟩
      rintro rfl
      simp only [sinceSet_sSince, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with h | h | h
      · exact heq h.symm
      · have hs := (mem_sinceSet_spec h).2.1
        have hm := hmax (.sSince ψ₁ ψ₂) (by simp)
        simp only [size_sSince] at hm
        omega
      · have hs := (mem_sinceSet_spec h).2.1
        have hm := hmax (.sSince ψ₁ ψ₂) (by simp)
        simp only [size_sSince] at hm
        omega

theorem untilSet_substTop_subset {target rep φ : StrictLTLP AP}
    (hrep : rep = top ∨ rep = bot) (hsep : φ.IsSeparated)
    (hmax : ∀ x ∈ φ.untilSet, x.size ≤ target.size) :
    (substTop target rep φ).untilSet ⊆ φ.untilSet.erase target := by
  induction φ with
  | bot | top | atom _ => simp [substTop]
  | not ψ ih => exact ih hsep hmax
  | or ψ₁ ψ₂ ih₁ ih₂ | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro x hx
    simp only [substTop, untilSet_or, untilSet_and, Finset.mem_union] at hx
    simp only [untilSet_or, untilSet_and, Finset.mem_erase, Finset.mem_union]
    rcases hx with hx | hx
    · have h1 := ih₁ hsep.1 (fun y hy => hmax y (Finset.mem_union_left _ hy)) hx
      rw [Finset.mem_erase] at h1
      exact ⟨h1.1, Or.inl h1.2⟩
    · have h2 := ih₂ hsep.2 (fun y hy => hmax y (Finset.mem_union_right _ hy)) hx
      rw [Finset.mem_erase] at h2
      exact ⟨h2.1, Or.inr h2.2⟩
  | sSince ψ₁ ψ₂ =>
    have hempty : (StrictLTLP.sSince ψ₁ ψ₂).untilSet = ∅ :=
      (untilSet_eq_empty_iff _).2 hsep
    unfold substTop
    split_ifs
    · rcases hrep with rfl | rfl <;> simp
    · simp [hempty]
  | sUntil ψ₁ ψ₂ =>
    unfold substTop
    split_ifs with heq
    · rcases hrep with rfl | rfl <;> simp
    · intro x hx
      refine Finset.mem_erase.2 ⟨?_, hx⟩
      rintro rfl
      simp only [untilSet_sUntil, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with h | h | h
      · exact heq h.symm
      · have hs := (mem_untilSet_spec h).2.1
        have hm := hmax (.sUntil ψ₁ ψ₂) (by simp)
        simp only [size_sUntil] at hm
        omega
      · have hs := (mem_untilSet_spec h).2.1
        have hm := hmax (.sUntil ψ₁ ψ₂) (by simp)
        simp only [size_sUntil] at hm
        omega

end SetAPI

/-! ### Boundary Collapses at `0` and at `N - 1` -/

/-- Collapse every `sSince` subformula to `bot` (exact at position `0`). -/
def collapsePastAtZero : StrictLTLP AP → StrictLTLP AP
  | bot => bot
  | top => top
  | atom p => atom p
  | not φ => not (collapsePastAtZero φ)
  | or φ₁ φ₂ => or (collapsePastAtZero φ₁) (collapsePastAtZero φ₂)
  | and φ₁ φ₂ => and (collapsePastAtZero φ₁) (collapsePastAtZero φ₂)
  | sUntil φ₁ φ₂ => sUntil φ₁ φ₂
  | sSince _ _ => bot

theorem isPureFuture_collapsePastAtZero {φ : StrictLTLP AP} (h : φ.IsSeparated) :
    (collapsePastAtZero φ).IsPureFuture := by
  induction φ with
  | bot | top | atom _ | sSince _ _ => trivial
  | not _ ih => exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sUntil _ _ => exact h

theorem isPosFutPast_collapsePastAtZero {φ : StrictLTLP AP} (h : φ.IsPosFutPast) :
    (collapsePastAtZero φ).IsPosFutPast := by
  have hpp : ∀ ψ : StrictLTLP AP, ψ.IsPurePast → (collapsePastAtZero ψ).IsPurePast := by
    intro ψ hψ
    induction ψ with
    | bot | top | atom _ | sSince _ _ => trivial
    | not _ ih => exact ih hψ
    | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hψ.1, ih₂ hψ.2⟩
    | sUntil _ _ => exact False.elim hψ
  induction φ with
  | bot | top | atom _ | sSince _ _ => trivial
  | not ψ => exact hpp ψ h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sUntil _ _ => exact h

theorem satOpt_collapsePastAtZero (b : Option ℕ) (σ : ωSequence (Set AP)) (φ : StrictLTLP AP) :
    satOpt b σ 0 (collapsePastAtZero φ) ↔ satOpt b σ 0 φ := by
  induction φ with
  | bot | top | atom _ | sUntil _ _ => rfl
  | not _ ih => exact not_congr ih
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | sSince _ _ => simp [collapsePastAtZero, satOpt_sSince]

/-- Collapse every `sUntil` subformula to `bot` (exact at the last position `N - 1` of a finite
word of length `N > 0`). -/
def collapseFutureAtLast : StrictLTLP AP → StrictLTLP AP
  | bot => bot
  | top => top
  | atom p => atom p
  | not φ => not (collapseFutureAtLast φ)
  | or φ₁ φ₂ => or (collapseFutureAtLast φ₁) (collapseFutureAtLast φ₂)
  | and φ₁ φ₂ => and (collapseFutureAtLast φ₁) (collapseFutureAtLast φ₂)
  | sUntil _ _ => bot
  | sSince φ₁ φ₂ => sSince φ₁ φ₂

theorem isPurePast_collapseFutureAtLast {φ : StrictLTLP AP} (h : φ.IsSeparated) :
    (collapseFutureAtLast φ).IsPurePast := by
  induction φ with
  | bot | top | atom _ | sUntil _ _ => trivial
  | not _ ih => exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sSince _ _ => exact h

theorem satOpt_collapseFutureAtLast {N : ℕ} (hN : 0 < N) (σ : ωSequence (Set AP))
    (φ : StrictLTLP AP) :
    satOpt (some N) σ (N - 1) (collapseFutureAtLast φ) ↔ satOpt (some N) σ (N - 1) φ := by
  induction φ with
  | bot | top | atom _ | sSince _ _ => rfl
  | not _ ih => exact not_congr ih
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | sUntil _ _ =>
    simp only [collapseFutureAtLast, satOpt_bot, satOpt_sUntil, within_some_iff, false_iff,
      not_exists, not_and]
    intro j hj1 hj2; omega

/-! ### Translations between `LTLP`, `StrictLTLP`, and `SafetyLTL` -/

/-- Translate `LTLP` into `StrictLTLP` preserving semantics on infinite traces (`bound = none`)
and finite-word pure-past semantics (`bound = some N`). -/
def ofLTLP : LTLP AP → StrictLTLP AP
  | .atom p => .atom p
  | .not φ => .not (ofLTLP φ)
  | .or φ₁ φ₂ => .or (ofLTLP φ₁) (ofLTLP φ₂)
  | .and φ₁ φ₂ => .and (ofLTLP φ₁) (ofLTLP φ₂)
  | .next φ => .sUntil .bot (ofLTLP φ)
  | .untilOp φ₁ φ₂ =>
      let a := ofLTLP φ₁
      let b := ofLTLP φ₂
      .or b (.and a (.sUntil a b))
  | .release φ₁ φ₂ =>
      let a := ofLTLP φ₁
      let b := ofLTLP φ₂
      .not (.or (.not b) (.and (.not a) (.sUntil (.not a) (.not b))))
  | .eventually φ =>
      let a := ofLTLP φ
      .or a (.sUntil .top a)
  | .globally φ =>
      let a := ofLTLP φ
      .not (.or (.not a) (.sUntil .top (.not a)))
  | .yesterday φ => .sSince .bot (ofLTLP φ)
  | .since φ₁ φ₂ =>
      let a := ofLTLP φ₁
      let b := ofLTLP φ₂
      .or b (.and a (.sSince a b))
  | .triggered φ₁ φ₂ =>
      let a := ofLTLP φ₁
      let b := ofLTLP φ₂
      .not (.or (.not b) (.and (.not a) (.sSince (.not a) (.not b))))
  | .once φ =>
      let a := ofLTLP φ
      .or a (.sSince .top a)
  | .historically φ =>
      let a := ofLTLP φ
      .not (.or (.not a) (.sSince .top (.not a)))
  | .weakYesterday φ => .not (.sSince .bot (.not (ofLTLP φ)))

theorem isPurePast_ofLTLP {φ : LTLP AP} (h : φ.IsPurePast) : (ofLTLP φ).IsPurePast := by
  induction φ with
  | atom _ => trivial
  | not _ ih => exact ih (LTLP.isPurePast_not_iff.1 h)
  | or _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (LTLP.isPurePast_or_iff.1 h).1, ih₂ (LTLP.isPurePast_or_iff.1 h).2⟩
  | and _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (LTLP.isPurePast_and_iff.1 h).1, ih₂ (LTLP.isPurePast_and_iff.1 h).2⟩
  | yesterday _ ih => exact ⟨trivial, ih (LTLP.isPurePast_yesterday_iff.1 h)⟩
  | since _ _ ih₁ ih₂ =>
    have h1 := ih₁ (LTLP.isPurePast_since_iff.1 h).1
    have h2 := ih₂ (LTLP.isPurePast_since_iff.1 h).2
    exact ⟨h2, ⟨h1, ⟨h1, h2⟩⟩⟩
  | triggered _ _ ih₁ ih₂ =>
    have h1 := ih₁ (LTLP.isPurePast_triggered_iff.1 h).1
    have h2 := ih₂ (LTLP.isPurePast_triggered_iff.1 h).2
    exact ⟨h2, ⟨h1, ⟨h1, h2⟩⟩⟩
  | once _ ih =>
    have h1 := ih (LTLP.isPurePast_once_iff.1 h)
    exact ⟨h1, ⟨trivial, h1⟩⟩
  | historically _ ih =>
    have h1 := ih (LTLP.isPurePast_historically_iff.1 h)
    exact ⟨h1, ⟨trivial, h1⟩⟩
  | weakYesterday _ ih => exact ⟨trivial, ih (LTLP.isPurePast_weakYesterday_iff.1 h)⟩
  | next _ => exact False.elim (LTLP.not_isPurePast_next _ h)
  | untilOp _ _ => exact False.elim (LTLP.not_isPurePast_untilOp _ _ h)
  | release _ _ => exact False.elim (LTLP.not_isPurePast_release _ _ h)
  | eventually _ => exact False.elim (LTLP.not_isPurePast_eventually _ h)
  | globally _ => exact False.elim (LTLP.not_isPurePast_globally _ h)

theorem isPureFuture_ofLTLP {φ : LTLP AP} (h : φ.IsFuture) : (ofLTLP φ).IsPureFuture := by
  induction φ with
  | atom _ => trivial
  | not _ ih => exact ih (LTLP.isFuture_not_iff.1 h)
  | or _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (LTLP.isFuture_or_iff.1 h).1, ih₂ (LTLP.isFuture_or_iff.1 h).2⟩
  | and _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (LTLP.isFuture_and_iff.1 h).1, ih₂ (LTLP.isFuture_and_iff.1 h).2⟩
  | next _ ih => exact ⟨trivial, ih (LTLP.isFuture_next_iff.1 h)⟩
  | untilOp _ _ ih₁ ih₂ =>
    have h1 := ih₁ (LTLP.isFuture_untilOp_iff.1 h).1
    have h2 := ih₂ (LTLP.isFuture_untilOp_iff.1 h).2
    exact ⟨h2, ⟨h1, ⟨h1, h2⟩⟩⟩
  | release _ _ ih₁ ih₂ =>
    have h1 := ih₁ (LTLP.isFuture_release_iff.1 h).1
    have h2 := ih₂ (LTLP.isFuture_release_iff.1 h).2
    exact ⟨h2, ⟨h1, ⟨h1, h2⟩⟩⟩
  | eventually _ ih =>
    have h1 := ih (LTLP.isFuture_eventually_iff.1 h)
    exact ⟨h1, ⟨trivial, h1⟩⟩
  | globally _ ih =>
    have h1 := ih (LTLP.isFuture_globally_iff.1 h)
    exact ⟨h1, ⟨trivial, h1⟩⟩
  | yesterday _ => exact False.elim (LTLP.not_isFuture_yesterday _ h)
  | since _ _ => exact False.elim (LTLP.not_isFuture_since _ _ h)
  | triggered _ _ => exact False.elim (LTLP.not_isFuture_triggered _ _ h)
  | once _ => exact False.elim (LTLP.not_isFuture_once _ h)
  | historically _ => exact False.elim (LTLP.not_isFuture_historically _ h)
  | weakYesterday _ => exact False.elim (LTLP.not_isFuture_weakYesterday _ h)

/-- `ofLTLP` preserves infinite-trace satisfaction (`bound = none`) at every position. -/
theorem satOpt_none_ofLTLP (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLP AP) :
    satOpt none σ i (ofLTLP φ) ↔ LTLP.sat σ i φ := by
  induction φ generalizing i with
  | atom p => simp [ofLTLP]
  | not _ ih =>
    simp only [ofLTLP, satOpt_not, LTLP.sat_not]
    exact not_congr (ih i)
  | or _ _ ih₁ ih₂ =>
    rw [ofLTLP, satOpt_or, LTLP.sat_or]; exact or_congr (ih₁ i) (ih₂ i)
  | and _ _ ih₁ ih₂ =>
    rw [ofLTLP, satOpt_and, LTLP.sat_and]; exact and_congr (ih₁ i) (ih₂ i)
  | next φ ih =>
    simp only [ofLTLP, satOpt_sUntil, within_none, true_and, satOpt_bot, LTLP.sat_next]
    constructor
    · rintro ⟨j, hij, hj, hmid⟩
      have heq : j = i + 1 := by
        by_contra hne; exact hmid (i + 1) (by omega) (by omega)
      subst heq; exact (ih _).1 hj
    · intro h
      exact ⟨i + 1, by omega, (ih _).2 h, fun k hk1 hk2 => by omega⟩
  | untilOp φ₁ φ₂ ih₁ ih₂ =>
    simp only [ofLTLP, satOpt_or, satOpt_and, satOpt_sUntil, within_none, true_and,
      LTLP.sat_untilOp]
    constructor
    · rintro (h₂ | ⟨h₁, j, hij, hj₂, hmid⟩)
      · exact ⟨i, le_rfl, (ih₂ i).1 h₂, fun k hk1 hk2 => by omega⟩
      · refine ⟨j, le_of_lt hij, (ih₂ j).1 hj₂, fun k hk1 hk2 => ?_⟩
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · rw [← heq]; exact (ih₁ i).1 h₁
        · exact (ih₁ k).1 (hmid k hlt hk2)
    · rintro ⟨j, hij, hj₂, hmid⟩
      rcases eq_or_lt_of_le hij with heq | hlt
      · rw [heq]; exact Or.inl ((ih₂ j).2 hj₂)
      · exact Or.inr ⟨(ih₁ i).2 (hmid i le_rfl hlt), j, hlt, (ih₂ j).2 hj₂,
          fun k hk1 hk2 => (ih₁ k).2 (hmid k (le_of_lt hk1) hk2)⟩
  | release φ₁ φ₂ ih₁ ih₂ =>
    rw [LTLP.sat_release_iff_not_until, LTLP.sat_not]
    simp only [ofLTLP, satOpt_not, satOpt_or, satOpt_and, satOpt_sUntil, within_none, true_and,
      LTLP.sat_untilOp, LTLP.sat_not]
    apply not_congr
    constructor
    · rintro (h₂ | ⟨h₁, j, hij, hj₂, hmid⟩)
      · exact ⟨i, le_rfl, fun h => h₂ ((ih₂ i).2 h), fun k hk1 hk2 => by omega⟩
      · refine ⟨j, le_of_lt hij, fun h => hj₂ ((ih₂ j).2 h), fun k hk1 hk2 => ?_⟩
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · rw [← heq]; exact fun h => h₁ ((ih₁ i).2 h)
        · exact fun h => hmid k hlt hk2 ((ih₁ k).2 h)
    · rintro ⟨j, hij, hj₂, hmid⟩
      rcases eq_or_lt_of_le hij with heq | hlt
      · rw [heq]; exact Or.inl fun h => hj₂ ((ih₂ j).1 h)
      · exact Or.inr ⟨fun h => hmid i le_rfl hlt ((ih₁ i).1 h), j, hlt,
          fun h => hj₂ ((ih₂ j).1 h),
          fun k hk1 hk2 h => hmid k (le_of_lt hk1) hk2 ((ih₁ k).1 h)⟩
  | eventually φ ih =>
    simp only [ofLTLP, satOpt_or, satOpt_sUntil, within_none, satOpt_top, true_and, imp_true_iff,
      and_true, LTLP.sat_eventually]
    constructor
    · rintro (h | ⟨j, hij, hj⟩)
      · exact ⟨i, le_rfl, (ih i).1 h⟩
      · exact ⟨j, le_of_lt hij, (ih j).1 hj⟩
    · rintro ⟨j, hij, hj⟩
      rcases eq_or_lt_of_le hij with heq | hlt
      · rw [heq]; exact Or.inl ((ih j).2 hj)
      · exact Or.inr ⟨j, hlt, (ih j).2 hj⟩
  | globally φ ih =>
    simp only [ofLTLP, satOpt_not, satOpt_or, satOpt_sUntil, within_none, satOpt_top, true_and,
      imp_true_iff, and_true, LTLP.sat_globally]
    push Not
    constructor
    · rintro ⟨hi, hgt⟩ j hij
      rcases eq_or_lt_of_le hij with heq | hlt
      · rw [← heq]; exact (ih i).1 hi
      · exact (ih j).1 (hgt j hlt)
    · intro h
      exact ⟨(ih i).2 (h i le_rfl), fun j hlt => (ih j).2 (h j (le_of_lt hlt))⟩
  | yesterday φ ih =>
    simp only [ofLTLP, satOpt_sSince, satOpt_bot, LTLP.sat_yesterday]
    constructor
    · rintro ⟨j, hji, hj, hmid⟩
      have heq : j = i - 1 := by
        by_contra hne; exact hmid (i - 1) (by omega) (by omega)
      subst heq; exact ⟨by omega, (ih _).1 hj⟩
    · rintro ⟨hpos, h⟩
      exact ⟨i - 1, by omega, (ih _).2 h, fun k hk1 hk2 => by omega⟩
  | since φ₁ φ₂ ih₁ ih₂ =>
    simp only [ofLTLP, satOpt_or, satOpt_and, satOpt_sSince, LTLP.sat_since]
    constructor
    · rintro (h₂ | ⟨h₁, j, hji, hj₂, hmid⟩)
      · exact ⟨i, le_rfl, (ih₂ i).1 h₂, fun k hk1 hk2 => by omega⟩
      · refine ⟨j, le_of_lt hji, (ih₂ j).1 hj₂, fun k hk1 hk2 => ?_⟩
        rcases lt_or_eq_of_le hk2 with hlt | heq
        · exact (ih₁ k).1 (hmid k hk1 hlt)
        · rw [heq]; exact (ih₁ i).1 h₁
    · rintro ⟨j, hji, hj₂, hmid⟩
      rcases lt_or_eq_of_le hji with hlt | heq
      · exact Or.inr ⟨(ih₁ i).2 (hmid i hlt le_rfl), j, hlt, (ih₂ j).2 hj₂,
          fun k hk1 hk2 => (ih₁ k).2 (hmid k hk1 (le_of_lt hk2))⟩
      · rw [← heq]; exact Or.inl ((ih₂ j).2 hj₂)
  | triggered φ₁ φ₂ ih₁ ih₂ =>
    rw [LTLP.sat_triggered_iff_not_since, LTLP.sat_not]
    simp only [ofLTLP, satOpt_not, satOpt_or, satOpt_and, satOpt_sSince, LTLP.sat_since,
      LTLP.sat_not]
    apply not_congr
    constructor
    · rintro (h₂ | ⟨h₁, j, hji, hj₂, hmid⟩)
      · exact ⟨i, le_rfl, fun h => h₂ ((ih₂ i).2 h), fun k hk1 hk2 => by omega⟩
      · refine ⟨j, le_of_lt hji, fun h => hj₂ ((ih₂ j).2 h), fun k hk1 hk2 => ?_⟩
        rcases lt_or_eq_of_le hk2 with hlt | heq
        · exact fun h => hmid k hk1 hlt ((ih₁ k).2 h)
        · rw [heq]; exact fun h => h₁ ((ih₁ i).2 h)
    · rintro ⟨j, hji, hj₂, hmid⟩
      rcases lt_or_eq_of_le hji with hlt | heq
      · exact Or.inr ⟨fun h => hmid i hlt le_rfl ((ih₁ i).1 h), j, hlt,
          fun h => hj₂ ((ih₂ j).1 h),
          fun k hk1 hk2 h => hmid k hk1 (le_of_lt hk2) ((ih₁ k).1 h)⟩
      · rw [← heq]; exact Or.inl fun h => hj₂ ((ih₂ j).1 h)
  | once φ ih =>
    simp only [ofLTLP, satOpt_or, satOpt_sSince, satOpt_top, imp_true_iff, and_true, LTLP.sat_once]
    constructor
    · rintro (h | ⟨j, hji, hj⟩)
      · exact ⟨i, le_rfl, (ih i).1 h⟩
      · exact ⟨j, le_of_lt hji, (ih j).1 hj⟩
    · rintro ⟨j, hji, hj⟩
      rcases lt_or_eq_of_le hji with hlt | heq
      · exact Or.inr ⟨j, hlt, (ih j).2 hj⟩
      · rw [← heq]; exact Or.inl ((ih j).2 hj)
  | historically φ ih =>
    simp only [ofLTLP, satOpt_not, satOpt_or, satOpt_sSince, satOpt_top, imp_true_iff, and_true,
      LTLP.sat_historically]
    push Not
    constructor
    · rintro ⟨hi, hlt⟩ j hji
      rcases lt_or_eq_of_le hji with hlt' | heq
      · exact (ih j).1 (hlt j hlt')
      · rw [heq]; exact (ih i).1 hi
    · intro h
      exact ⟨(ih i).2 (h i le_rfl), fun j hlt => (ih j).2 (h j (le_of_lt hlt))⟩
  | weakYesterday φ ih =>
    simp only [ofLTLP, satOpt_not, satOpt_sSince, satOpt_bot, LTLP.sat_weakYesterday]
    push Not
    constructor
    · intro h
      by_cases hi : i = 0
      · exact Or.inl hi
      · right
        apply (ih (i - 1)).1
        by_contra hnot
        obtain ⟨k, hk1, hk2, hbot⟩ := h (i - 1) (by omega) hnot
        omega
    · rintro (rfl | h) j hji hj
      · omega
      · by_contra hno
        push Not at hno
        have heq : j = i - 1 := by
          by_contra hne; exact hno (i - 1) (by omega) (by omega)
        subst heq; exact hj ((ih _).2 h)

/-- Pure-past `StrictLTLP` formulas have the same truth value under `bound = some N` and
`bound = none`. -/
theorem satOpt_some_iff_none_of_isPurePast {φ : StrictLTLP AP} (hφ : φ.IsPurePast)
    (N : ℕ) (σ : ωSequence (Set AP)) (i : ℕ) :
    satOpt (some N) σ i φ ↔ satOpt none σ i φ := by
  induction φ generalizing i with
  | bot | top | atom _ => rfl
  | not _ ih => exact not_congr (ih hφ i)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | sSince _ _ ih₁ ih₂ =>
    simp only [satOpt_sSince]
    exact exists_congr fun j => and_congr_right fun _ =>
      and_congr (ih₂ hφ.2 j)
        (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ih₁ hφ.1 k)
  | sUntil _ _ => exact False.elim hφ

/-- Pure-future `StrictLTLP` formulas are invariant under dropping a prefix `m` under
`bound = none` or `bound = some (m + N)`. -/
theorem satOpt_drop_of_isPureFuture {φ : StrictLTLP AP} (hφ : φ.IsPureFuture)
    (N m : ℕ) (σ : ωSequence (Set AP)) (i : ℕ) :
    satOpt (some N) (σ.drop m) i φ ↔ satOpt (some (m + N)) σ (m + i) φ := by
  induction φ generalizing i with
  | bot | top => rfl
  | atom p => simp [satOpt]
  | not _ ih => exact not_congr (ih hφ i)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | sUntil _ _ ih₁ ih₂ =>
    simp only [satOpt_sUntil, within_some_iff]
    constructor
    · rintro ⟨j, hij, hjN, hj₂, hmid⟩
      refine ⟨m + j, by omega, by omega, (ih₂ hφ.2 j).1 hj₂, fun k hmk hkj => ?_⟩
      have h1 := hmid (k - m) (by omega) (by omega)
      rw [ih₁ hφ.1 (k - m), show m + (k - m) = k by omega] at h1
      exact h1
    · rintro ⟨j, hmj, hjN, hj₂, hmid⟩
      refine ⟨j - m, by omega, by omega, ?_, fun k hik hkj => ?_⟩
      · rw [ih₂ hφ.2 (j - m), show m + (j - m) = j by omega]; exact hj₂
      · rw [ih₁ hφ.1 k]; exact hmid (m + k) (by omega) (by omega)
  | sSince _ _ => exact False.elim hφ

/-- Pure-future `StrictLTLP` formulas are invariant under dropping a prefix `m` under
`bound = none`. -/
theorem satOpt_none_drop_of_isPureFuture {φ : StrictLTLP AP} (hφ : φ.IsPureFuture)
    (m : ℕ) (σ : ωSequence (Set AP)) (i : ℕ) :
    satOpt none (σ.drop m) i φ ↔ satOpt none σ (m + i) φ := by
  induction φ generalizing i with
  | bot | top => rfl
  | atom p => simp [satOpt]
  | not _ ih => exact not_congr (ih hφ i)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | sUntil _ _ ih₁ ih₂ =>
    simp only [satOpt_sUntil, within_none, true_and]
    constructor
    · rintro ⟨j, hij, hj₂, hmid⟩
      refine ⟨m + j, by omega, (ih₂ hφ.2 j).1 hj₂, fun k hmk hkj => ?_⟩
      have h1 := hmid (k - m) (by omega) (by omega)
      rw [ih₁ hφ.1 (k - m), show m + (k - m) = k by omega] at h1
      exact h1
    · rintro ⟨j, hmj, hj₂, hmid⟩
      refine ⟨j - m, by omega, ?_, fun k hik hkj => ?_⟩
      · rw [ih₂ hφ.2 (j - m), show m + (j - m) = j by omega]; exact hj₂
      · rw [ih₁ hφ.1 k]; exact hmid (m + k) (by omega) (by omega)
  | sSince _ _ => exact False.elim hφ

/-- Pure-future finite-word `StrictLTLP` formulas depend only on the prefix `[0, N)`. -/
theorem satOpt_some_congr {φ : StrictLTLP AP} {N : ℕ} {σ τ : ωSequence (Set AP)}
    (h : ∀ k < N, σ k = τ k) {i : ℕ} (hi : i < N) :
    satOpt (some N) σ i φ ↔ satOpt (some N) τ i φ := by
  induction φ generalizing i with
  | bot | top => rfl
  | atom p => simp [satOpt, h i hi]
  | not _ ih => exact not_congr (ih hi)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hi) (ih₂ hi)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hi) (ih₂ hi)
  | sUntil _ _ ih₁ ih₂ =>
    simp only [satOpt_sUntil, within_some_iff]
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hjN =>
      and_congr (ih₂ hjN)
        (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hkj =>
          ih₁ (Nat.lt_trans hkj hjN))
  | sSince _ _ ih₁ ih₂ =>
    simp only [satOpt_sSince]
    exact exists_congr fun j => and_congr_right fun hji =>
      and_congr (ih₂ (Nat.lt_trans hji hi))
        (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hki =>
          ih₁ (Nat.lt_trans hki hi))

/-- Translate `StrictLTLP` back to `LTLP` using a default atom `p₀ : AP` for `bot`/`top`. -/
def toLTLP (p₀ : AP) : StrictLTLP AP → LTLP AP
  | bot => LTLP.botOf p₀
  | top => LTLP.topOf p₀
  | atom p => .atom p
  | not φ => .not (toLTLP p₀ φ)
  | or φ₁ φ₂ => .or (toLTLP p₀ φ₁) (toLTLP p₀ φ₂)
  | and φ₁ φ₂ => .and (toLTLP p₀ φ₁) (toLTLP p₀ φ₂)
  | sUntil φ₁ φ₂ => .next (.untilOp (toLTLP p₀ φ₁) (toLTLP p₀ φ₂))
  | sSince φ₁ φ₂ => .yesterday (.since (toLTLP p₀ φ₁) (toLTLP p₀ φ₂))

theorem isFuture_toLTLP (p₀ : AP) {φ : StrictLTLP AP} (h : φ.IsPureFuture) :
    (toLTLP p₀ φ).IsFuture := by
  induction φ with
  | bot => exact LTLP.isFuture_botOf p₀
  | top => exact LTLP.isFuture_topOf p₀
  | atom _ => exact LTLP.isFuture_atom _
  | not _ ih => exact LTLP.isFuture_not (ih h)
  | or _ _ ih₁ ih₂ => exact LTLP.isFuture_or (ih₁ h.1) (ih₂ h.2)
  | and _ _ ih₁ ih₂ => exact LTLP.isFuture_and (ih₁ h.1) (ih₂ h.2)
  | sUntil _ _ ih₁ ih₂ => exact LTLP.isFuture_next (LTLP.isFuture_untilOp (ih₁ h.1) (ih₂ h.2))
  | sSince _ _ => exact False.elim h

theorem isPurePast_toLTLP (p₀ : AP) {φ : StrictLTLP AP} (h : φ.IsPurePast) :
    (toLTLP p₀ φ).IsPurePast := by
  induction φ with
  | bot => exact LTLP.isPurePast_botOf p₀
  | top => exact LTLP.isPurePast_topOf p₀
  | atom _ => exact LTLP.isPurePast_atom _
  | not _ ih => exact LTLP.isPurePast_not (ih h)
  | or _ _ ih₁ ih₂ => exact LTLP.isPurePast_or (ih₁ h.1) (ih₂ h.2)
  | and _ _ ih₁ ih₂ => exact LTLP.isPurePast_and (ih₁ h.1) (ih₂ h.2)
  | sSince _ _ ih₁ ih₂ =>
    exact LTLP.isPurePast_yesterday (LTLP.isPurePast_since (ih₁ h.1) (ih₂ h.2))
  | sUntil _ _ => exact False.elim h

theorem sat_toLTLP (p₀ : AP) (σ : ωSequence (Set AP)) (i : ℕ) (φ : StrictLTLP AP) :
    LTLP.sat σ i (toLTLP p₀ φ) ↔ satOpt none σ i φ := by
  induction φ generalizing i with
  | bot => simp [toLTLP]
  | top => simp [toLTLP]
  | atom _ => simp [toLTLP]
  | not _ ih =>
    simp only [toLTLP, LTLP.sat_not, satOpt_not]
    exact not_congr (ih i)
  | or _ _ ih₁ ih₂ =>
    rw [toLTLP, LTLP.sat_or, satOpt_or]; exact or_congr (ih₁ i) (ih₂ i)
  | and _ _ ih₁ ih₂ =>
    rw [toLTLP, LTLP.sat_and, satOpt_and]; exact and_congr (ih₁ i) (ih₂ i)
  | sUntil _ _ ih₁ ih₂ =>
    simp only [toLTLP, LTLP.sat_next, LTLP.sat_untilOp, satOpt_sUntil, within_none, true_and]
    exact exists_congr fun j =>
      ⟨fun ⟨hij, hj₂, hmid⟩ => ⟨by omega, (ih₂ j).1 hj₂,
          fun k hk1 hk2 => (ih₁ k).1 (hmid k (by omega) hk2)⟩,
       fun ⟨hij, hj₂, hmid⟩ => ⟨by omega, (ih₂ j).2 hj₂,
          fun k hk1 hk2 => (ih₁ k).2 (hmid k (by omega) hk2)⟩⟩
  | sSince _ _ ih₁ ih₂ =>
    simp only [toLTLP, LTLP.sat_yesterday, LTLP.sat_since, satOpt_sSince]
    constructor
    · rintro ⟨hi, j, hji, hj₂, hmid⟩
      exact ⟨j, by omega, (ih₂ j).1 hj₂, fun k hk1 hk2 => (ih₁ k).1 (hmid k hk1 (by omega))⟩
    · rintro ⟨j, hji, hj₂, hmid⟩
      exact ⟨by omega, j, by omega, (ih₂ j).2 hj₂,
        fun k hk1 hk2 => (ih₁ k).2 (hmid k hk1 (by omega))⟩

/-- Translate a propositional `StrictLTLP` formula (`IsPureFuture ∧ IsPurePast`) to `SafetyLTL`
in either positive (`true`) or negative (`false`) polarity. -/
def propToSafetyLTL (p₀ : AP) : Bool → StrictLTLP AP → SafetyLTL AP
  | true, bot => .and (.atom p₀) (.negAtom p₀)
  | false, bot => .or (.atom p₀) (.negAtom p₀)
  | true, top => .or (.atom p₀) (.negAtom p₀)
  | false, top => .and (.atom p₀) (.negAtom p₀)
  | true, atom p => .atom p
  | false, atom p => .negAtom p
  | pol, not φ => propToSafetyLTL p₀ (!pol) φ
  | true, or φ₁ φ₂ => .or (propToSafetyLTL p₀ true φ₁) (propToSafetyLTL p₀ true φ₂)
  | false, or φ₁ φ₂ => .and (propToSafetyLTL p₀ false φ₁) (propToSafetyLTL p₀ false φ₂)
  | true, and φ₁ φ₂ => .and (propToSafetyLTL p₀ true φ₁) (propToSafetyLTL p₀ true φ₂)
  | false, and φ₁ φ₂ => .or (propToSafetyLTL p₀ false φ₁) (propToSafetyLTL p₀ false φ₂)
  | _, sUntil _ _ => .atom p₀
  | _, sSince _ _ => .atom p₀

theorem sat_propToSafetyLTL (p₀ : AP) (σ : ωSequence (Set AP)) (i : ℕ) (pol : Bool)
    {φ : StrictLTLP AP} (hf : φ.IsPureFuture) (hp : φ.IsPurePast) :
    LTLP.sat σ i (propToSafetyLTL p₀ pol φ).toLTLP ↔
      if pol then satOpt none σ i φ else ¬ satOpt none σ i φ := by
  induction φ generalizing pol with
  | bot => cases pol <;> simp [propToSafetyLTL, LTLP.sat_and, LTLP.sat_or, em]
  | top => cases pol <;> simp [propToSafetyLTL, LTLP.sat_and, LTLP.sat_or, em]
  | atom p => cases pol <;> simp [propToSafetyLTL]
  | not ψ ih =>
    cases pol <;> simp [propToSafetyLTL, ih true hf hp, ih false hf hp]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · simp only [propToSafetyLTL, SafetyLTL.toLTLP_and, LTLP.sat_and, satOpt_or,
        Bool.false_eq_true, ↓reduceIte, not_or]
      exact and_congr (by simpa using ih₁ false hf.1 hp.1) (by simpa using ih₂ false hf.2 hp.2)
    · simp only [propToSafetyLTL, SafetyLTL.toLTLP_or, LTLP.sat_or, satOpt_or, ↓reduceIte]
      exact or_congr (by simpa using ih₁ true hf.1 hp.1) (by simpa using ih₂ true hf.2 hp.2)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · simp only [propToSafetyLTL, SafetyLTL.toLTLP_or, LTLP.sat_or, satOpt_and,
        Bool.false_eq_true, ↓reduceIte]
      have h1 : LTLP.sat σ i (propToSafetyLTL p₀ false ψ₁).toLTLP ↔ ¬ satOpt none σ i ψ₁ := by
        simpa using ih₁ false hf.1 hp.1
      have h2 : LTLP.sat σ i (propToSafetyLTL p₀ false ψ₂).toLTLP ↔ ¬ satOpt none σ i ψ₂ := by
        simpa using ih₂ false hf.2 hp.2
      rw [h1, h2]; tauto
    · simp only [propToSafetyLTL, SafetyLTL.toLTLP_and, LTLP.sat_and, satOpt_and, ↓reduceIte]
      exact and_congr (by simpa using ih₁ true hf.1 hp.1) (by simpa using ih₂ true hf.2 hp.2)
  | sUntil _ _ => exact False.elim hp
  | sSince _ _ => exact False.elim hf

/-- Negate a positive-future pure-future `StrictLTLP` formula directly into `SafetyLTL`:
`¬ (φ₁ U_s φ₂) ≡ X ((¬ φ₁) R (¬ φ₂))`. -/
def negPosFutureToSafetyLTL (p₀ : AP) : StrictLTLP AP → SafetyLTL AP
  | bot => .or (.atom p₀) (.negAtom p₀)
  | top => .and (.atom p₀) (.negAtom p₀)
  | atom p => .negAtom p
  | not φ => propToSafetyLTL p₀ true φ
  | or φ₁ φ₂ => .and (negPosFutureToSafetyLTL p₀ φ₁) (negPosFutureToSafetyLTL p₀ φ₂)
  | and φ₁ φ₂ => .or (negPosFutureToSafetyLTL p₀ φ₁) (negPosFutureToSafetyLTL p₀ φ₂)
  | sUntil φ₁ φ₂ =>
      .next (.release (negPosFutureToSafetyLTL p₀ φ₁) (negPosFutureToSafetyLTL p₀ φ₂))
  | sSince _ _ => .atom p₀

theorem sat_negPosFutureToSafetyLTL (p₀ : AP) (σ : ωSequence (Set AP)) (i : ℕ)
    {φ : StrictLTLP AP} (hf : φ.IsPureFuture) (hpos : φ.IsPosFutPast) :
    LTLP.sat σ i (negPosFutureToSafetyLTL p₀ φ).toLTLP ↔ ¬ satOpt none σ i φ := by
  induction φ generalizing i with
  | bot => simp [negPosFutureToSafetyLTL, LTLP.sat_or, em]
  | top => simp [negPosFutureToSafetyLTL, LTLP.sat_and]
  | atom p => simp [negPosFutureToSafetyLTL]
  | not ψ =>
    simp only [negPosFutureToSafetyLTL, satOpt_not, not_not]
    have h := sat_propToSafetyLTL p₀ σ i true (φ := ψ) hf hpos
    simpa using h
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp [negPosFutureToSafetyLTL, LTLP.sat_and, satOpt_or, ih₁ i hf.1 hpos.1, ih₂ i hf.2 hpos.2,
      not_or]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [negPosFutureToSafetyLTL, SafetyLTL.toLTLP_or, LTLP.sat_or, satOpt_and,
      ih₁ i hf.1 hpos.1, ih₂ i hf.2 hpos.2]
    tauto
  | sUntil ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [negPosFutureToSafetyLTL, SafetyLTL.toLTLP_next, SafetyLTL.toLTLP_release,
      LTLP.sat_next, LTLP.sat_release_iff_not_until, LTLP.sat_not, LTLP.sat_untilOp,
      satOpt_sUntil, within_none, true_and]
    apply not_congr
    constructor
    · rintro ⟨j, hij, hj₂, hmid⟩
      refine ⟨j, by omega, ?_, fun k hk1 hk2 => ?_⟩
      · have := (ih₂ j hf.2 hpos.2).not; tauto
      · have := (ih₁ k hf.1 hpos.1).not; have h := hmid k (by omega) hk2; tauto
    · rintro ⟨j, hij, hj₂, hmid⟩
      refine ⟨j, by omega, ?_, fun k hk1 hk2 => ?_⟩
      · have := (ih₂ j hf.2 hpos.2).not; tauto
      · have := (ih₁ k hf.1 hpos.1).not; have h := hmid k (by omega) hk2; tauto
  | sSince _ _ => exact False.elim hf

end StrictLTLP

end Papers.arxiv_2109_08319
