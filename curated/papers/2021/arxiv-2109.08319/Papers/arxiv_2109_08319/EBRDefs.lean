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

import Mathlib.Tactic.Push

/-!
# Extended Bounded Response LTL (`LTLEBRP`, `LTLEBR`, `LTLBP`) and Canonical Forms

This module defines the four-layer logic `LTLEBRP` (Definition 2, `def:ltlebr`), its
pure-future fragment `LTLEBR`, Bounded Past LTL (`LTLBP`), canonical forms `CanLTLEBRP`
(Definition 3, `def:ltlebrcanonform`) and `CanLTLEBR`, the repaired canonical-form fragments
`FlatLTLEBR` and `NestedCanLTLEBR`, the semantic expressiveness classes, and the syntactic
embedding `LTLEBR → SafetyLTL` (`main.tex:489-567, 700-704, 868-929`).
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Language

universe u

variable {AP : Type u}

/-! ### Section 2.3: Extended Bounded Response LTL (`LTLEBRP` and `LTLEBR`) -/

/-- Pure past layer of `LTLEBRP` (Definition 2, `def:ltlebr`, `main.tex:505-510`). -/
inductive PurePastLayer (AP : Type u) : Type u where
  | atom (p : AP)
  | not (η : PurePastLayer AP)
  | or (η₁ η₂ : PurePastLayer AP)
  | yesterday (η : PurePastLayer AP)
  | since (η₁ η₂ : PurePastLayer AP)
  deriving DecidableEq

namespace PurePastLayer

/-- Embed a Pure Past Layer formula into `LTLP`. -/
def toLTLP : PurePastLayer AP → LTLP AP
  | atom p => .atom p
  | not η => .not η.toLTLP
  | or η₁ η₂ => .or η₁.toLTLP η₂.toLTLP
  | yesterday η => .yesterday η.toLTLP
  | since η₁ η₂ => .since η₁.toLTLP η₂.toLTLP

/-- Every `PurePastLayer` formula is pure-past. -/
theorem isPurePast_toLTLP (η : PurePastLayer AP) : η.toLTLP.IsPurePast := by
  induction η with
  | atom _ => exact LTLP.isPurePast_atom _
  | not _ ih => exact LTLP.isPurePast_not ih
  | or _ _ ih₁ ih₂ => exact LTLP.isPurePast_or ih₁ ih₂
  | yesterday _ ih => exact LTLP.isPurePast_yesterday ih
  | since _ _ ih₁ ih₂ => exact LTLP.isPurePast_since ih₁ ih₂

/-- Extract an atomic proposition from a `PurePastLayer` formula. -/
def anyAtom : PurePastLayer AP → AP
  | atom p => p
  | not η => η.anyAtom
  | yesterday η => η.anyAtom
  | or η₁ _ => η₁.anyAtom
  | since η₁ _ => η₁.anyAtom

end PurePastLayer

/-- Expand bounded until `φ₁ U^[a,b] φ₂` into `LTLP` (`main.tex:531-534`). -/
def boundedUntilToLTLP (a b : ℕ) (φ₁ φ₂ : LTLP AP) : LTLP AP :=
  let p := φ₁.anyAtom
  if a ≤ b then
    LTLP.bigOr p <| (List.range (b + 1 - a)).map fun d =>
      let i := a + d
      LTLP.and (LTLP.nextIter i φ₂)
        (LTLP.bigAnd p ((List.range i).map fun j => LTLP.nextIter j φ₁))
  else
    LTLP.botOf p

theorem sat_boundedUntilToLTLP (σ : ωSequence (Set AP)) (t a b : ℕ) (φ₁ φ₂ : LTLP AP) :
    LTLP.sat σ t (boundedUntilToLTLP a b φ₁ φ₂) ↔
      ∃ i, a ≤ i ∧ i ≤ b ∧ LTLP.sat σ (t + i) φ₂ ∧ ∀ j < i, LTLP.sat σ (t + j) φ₁ := by
  unfold boundedUntilToLTLP
  split_ifs with hab
  · rw [LTLP.sat_bigOr]
    constructor
    · rintro ⟨ψ, hψ, hsat⟩
      rw [List.mem_map] at hψ
      obtain ⟨d, hd, rfl⟩ := hψ
      rw [List.mem_range] at hd
      simp only [LTLP.sat_and, LTLP.sat_nextIter, LTLP.sat_bigAnd, List.mem_map, List.mem_range,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hsat
      exact ⟨a + d, by omega, by omega, hsat.1, fun j hj => hsat.2 j hj⟩
    · rintro ⟨i, hai, hib, h₂, h₁⟩
      refine ⟨_, List.mem_map.2 ⟨i - a, List.mem_range.2 (by omega), rfl⟩, ?_⟩
      simp only [LTLP.sat_and, LTLP.sat_nextIter, LTLP.sat_bigAnd, List.mem_map, List.mem_range,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨by rwa [show a + (i - a) = i by omega], fun j hj => ?_⟩
      exact h₁ j (by omega)
  · simp only [LTLP.sat_botOf, false_iff, not_exists, not_and]
    intro i hai hib
    omega

theorem isFuture_boundedUntilToLTLP {a b : ℕ} {φ₁ φ₂ : LTLP AP}
    (h₁ : φ₁.IsFuture) (h₂ : φ₂.IsFuture) : (boundedUntilToLTLP a b φ₁ φ₂).IsFuture := by
  unfold boundedUntilToLTLP
  split_ifs
  · refine LTLP.isFuture_bigOr _ _ fun ψ hψ => ?_
    rw [List.mem_map] at hψ
    obtain ⟨d, _, rfl⟩ := hψ
    refine LTLP.isFuture_and (LTLP.isFuture_nextIter _ h₂) (LTLP.isFuture_bigAnd _ _ fun θ hθ => ?_)
    rw [List.mem_map] at hθ
    obtain ⟨j, _, rfl⟩ := hθ
    exact LTLP.isFuture_nextIter _ h₁
  · exact LTLP.isFuture_botOf _

/-- Bounded future layer of `LTLEBRP` (`def:ltlebr`, `main.tex:511-516`). -/
inductive BoundedFutureLayer (AP : Type u) : Type u where
  | past (η : PurePastLayer AP)
  | not (ψ : BoundedFutureLayer AP)
  | or (ψ₁ ψ₂ : BoundedFutureLayer AP)
  | next (ψ : BoundedFutureLayer AP)
  | boundedUntil (a b : ℕ) (ψ₁ ψ₂ : BoundedFutureLayer AP)
  deriving DecidableEq

/-- Future layer of `LTLEBRP` (`def:ltlebr`, `main.tex:517-522`). -/
inductive FutureLayer (AP : Type u) : Type u where
  | bounded (ψ : BoundedFutureLayer AP)
  | and (φ₁ φ₂ : FutureLayer AP)
  | next (φ : FutureLayer AP)
  | globally (φ : FutureLayer AP)
  | release (ψ : BoundedFutureLayer AP) (φ : FutureLayer AP)
  deriving DecidableEq

/-- Top Boolean layer of `LTLEBRP` (Definition 2, `def:ltlebr`, `main.tex:523-527`). -/
inductive LTLEBRP (AP : Type u) : Type u where
  | future (φ : FutureLayer AP)
  | or (χ₁ χ₂ : LTLEBRP AP)
  | and (χ₁ χ₂ : LTLEBRP AP)
  deriving DecidableEq

/-- Embed the bounded future layer (`BoundedFutureLayer`) into `LTLP`. -/
def BoundedFutureLayer.toLTLP : BoundedFutureLayer AP → LTLP AP
  | past η => η.toLTLP
  | not ψ => .not ψ.toLTLP
  | or ψ₁ ψ₂ => .or ψ₁.toLTLP ψ₂.toLTLP
  | next ψ => .next ψ.toLTLP
  | boundedUntil a b ψ₁ ψ₂ => boundedUntilToLTLP a b ψ₁.toLTLP ψ₂.toLTLP

/-- Embed the future layer (`FutureLayer`) into `LTLP`. -/
def FutureLayer.toLTLP : FutureLayer AP → LTLP AP
  | bounded ψ => ψ.toLTLP
  | and φ₁ φ₂ => .and φ₁.toLTLP φ₂.toLTLP
  | next φ => .next φ.toLTLP
  | globally φ => .globally φ.toLTLP
  | release ψ φ => .release ψ.toLTLP φ.toLTLP

/-- Embed `LTLEBRP` into `LTLP`. -/
def LTLEBRP.toLTLP : LTLEBRP AP → LTLP AP
  | future φ => φ.toLTLP
  | or χ₁ χ₂ => .or χ₁.toLTLP χ₂.toLTLP
  | and χ₁ χ₂ => .and χ₁.toLTLP χ₂.toLTLP

/-- The `ω`-language of an `LTLEBRP` formula. -/
def LTLEBRP.lang (χ : LTLEBRP AP) : ωLanguage (Set AP) := χ.toLTLP.lang

/-! #### Pure-Future Fragment `LTLEBR` (`main.tex:541, 700, 733`) -/

/-- Past-free Bounded Future Layer (`LTL_B`) of `LTLEBR`. -/
inductive BoundedFutureOnly (AP : Type u) : Type u where
  | atom (p : AP)
  | not (ψ : BoundedFutureOnly AP)
  | or (ψ₁ ψ₂ : BoundedFutureOnly AP)
  | next (ψ : BoundedFutureOnly AP)
  | boundedUntil (a b : ℕ) (ψ₁ ψ₂ : BoundedFutureOnly AP)
  deriving DecidableEq

/-- Past-free Future Layer of `LTLEBR`. -/
inductive FutureOnly (AP : Type u) : Type u where
  | bounded (ψ : BoundedFutureOnly AP)
  | and (φ₁ φ₂ : FutureOnly AP)
  | next (φ : FutureOnly AP)
  | globally (φ : FutureOnly AP)
  | release (ψ : BoundedFutureOnly AP) (φ : FutureOnly AP)
  deriving DecidableEq

/-- The pure-future fragment `LTLEBR` (`LTLEBRP` devoid of the pure-past layer). -/
inductive LTLEBR (AP : Type u) : Type u where
  | future (φ : FutureOnly AP)
  | or (χ₁ χ₂ : LTLEBR AP)
  | and (χ₁ χ₂ : LTLEBR AP)
  deriving DecidableEq

/-- Embed `BoundedFutureOnly` into `BoundedFutureLayer`. -/
def BoundedFutureOnly.toBoundedFutureLayer : BoundedFutureOnly AP → BoundedFutureLayer AP
  | atom p => .past (.atom p)
  | not ψ => .not ψ.toBoundedFutureLayer
  | or ψ₁ ψ₂ => .or ψ₁.toBoundedFutureLayer ψ₂.toBoundedFutureLayer
  | next ψ => .next ψ.toBoundedFutureLayer
  | boundedUntil a b ψ₁ ψ₂ =>
      .boundedUntil a b ψ₁.toBoundedFutureLayer ψ₂.toBoundedFutureLayer

/-- Embed `FutureOnly` into `FutureLayer`. -/
def FutureOnly.toFutureLayer : FutureOnly AP → FutureLayer AP
  | bounded ψ => .bounded ψ.toBoundedFutureLayer
  | and φ₁ φ₂ => .and φ₁.toFutureLayer φ₂.toFutureLayer
  | next φ => .next φ.toFutureLayer
  | globally φ => .globally φ.toFutureLayer
  | release ψ φ => .release ψ.toBoundedFutureLayer φ.toFutureLayer

/-- Embed `LTLEBR` into `LTLEBRP`. -/
def LTLEBR.toLTLEBRP : LTLEBR AP → LTLEBRP AP
  | future φ => .future φ.toFutureLayer
  | or χ₁ χ₂ => .or χ₁.toLTLEBRP χ₂.toLTLEBRP
  | and χ₁ χ₂ => .and χ₁.toLTLEBRP χ₂.toLTLEBRP

/-- Embed `BoundedFutureOnly` into `LTLP`. -/
def BoundedFutureOnly.toLTLP (ψ : BoundedFutureOnly AP) : LTLP AP :=
  ψ.toBoundedFutureLayer.toLTLP

/-- Embed `FutureOnly` into `LTLP`. -/
def FutureOnly.toLTLP (φ : FutureOnly AP) : LTLP AP :=
  φ.toFutureLayer.toLTLP

/-- Embed `LTLEBR` into `LTLP`. -/
def LTLEBR.toLTLP (χ : LTLEBR AP) : LTLP AP := χ.toLTLEBRP.toLTLP

/-- The `ω`-language of an `LTLEBR` formula. -/
def LTLEBR.lang (χ : LTLEBR AP) : ωLanguage (Set AP) := χ.toLTLP.lang

/-- Conjunction helper inside `BoundedFutureOnly` via De Morgan. -/
def BoundedFutureOnly.and (ψ₁ ψ₂ : BoundedFutureOnly AP) : BoundedFutureOnly AP :=
  .not (.or (.not ψ₁) (.not ψ₂))

/-- Iterated `next` inside `BoundedFutureOnly`. -/
def BoundedFutureOnly.nextIter : ℕ → BoundedFutureOnly AP → BoundedFutureOnly AP
  | 0, ψ => ψ
  | n + 1, ψ => .next (nextIter n ψ)

/-- Iterated `next` inside `FutureOnly`. -/
def FutureOnly.nextIter : ℕ → FutureOnly AP → FutureOnly AP
  | 0, φ => φ
  | n + 1, φ => .next (nextIter n φ)

/-- Future temporal depth (maximum nesting of `X` / bounded until) of a `BoundedFutureOnly`
formula. -/
def BoundedFutureOnly.futureDepth : BoundedFutureOnly AP → ℕ
  | atom _ => 0
  | not ψ => ψ.futureDepth
  | or ψ₁ ψ₂ => max ψ₁.futureDepth ψ₂.futureDepth
  | next ψ => 1 + ψ.futureDepth
  | boundedUntil _ b ψ₁ ψ₂ => b + max ψ₁.futureDepth ψ₂.futureDepth

theorem BoundedFutureOnly.isFuture_toLTLP (ψ : BoundedFutureOnly AP) : ψ.toLTLP.IsFuture := by
  induction ψ with
  | atom _ => exact LTLP.isFuture_atom _
  | not _ ih => exact LTLP.isFuture_not ih
  | or _ _ ih₁ ih₂ => exact LTLP.isFuture_or ih₁ ih₂
  | next _ ih => exact LTLP.isFuture_next ih
  | boundedUntil _ _ _ _ ih₁ ih₂ => exact isFuture_boundedUntilToLTLP ih₁ ih₂

theorem FutureOnly.isFuture_toLTLP (φ : FutureOnly AP) : φ.toLTLP.IsFuture := by
  induction φ with
  | bounded ψ => exact ψ.isFuture_toLTLP
  | and _ _ ih₁ ih₂ => exact LTLP.isFuture_and ih₁ ih₂
  | next _ ih => exact LTLP.isFuture_next ih
  | globally _ ih => exact LTLP.isFuture_globally ih
  | release ψ _ ih => exact LTLP.isFuture_release ψ.isFuture_toLTLP ih

theorem LTLEBR.isFuture_toLTLP (χ : LTLEBR AP) : χ.toLTLP.IsFuture := by
  induction χ with
  | future φ => exact φ.isFuture_toLTLP
  | or _ _ ih₁ ih₂ => exact LTLP.isFuture_or ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact LTLP.isFuture_and ih₁ ih₂

/-- Every `BoundedFutureOnly` formula can be placed into `SafetyLTL` in either positive or
negative polarity. -/
def BoundedFutureOnly.toSafetyLTL : Bool → BoundedFutureOnly AP → SafetyLTL AP
  | true, atom p => .atom p
  | false, atom p => .negAtom p
  | b, not ψ => ψ.toSafetyLTL (!b)
  | true, or ψ₁ ψ₂ => .or (ψ₁.toSafetyLTL true) (ψ₂.toSafetyLTL true)
  | false, or ψ₁ ψ₂ => .and (ψ₁.toSafetyLTL false) (ψ₂.toSafetyLTL false)
  | b, next ψ => .next (ψ.toSafetyLTL b)
  | pol, boundedUntil a b ψ₁ ψ₂ =>
      let p := ψ₁.toLTLP.anyAtom
      let sTop : SafetyLTL AP := .or (.atom p) (.negAtom p)
      let sBot : SafetyLTL AP := .and (.atom p) (.negAtom p)
      let bigAndS : List (SafetyLTL AP) → SafetyLTL AP := fun fs => fs.foldr .and sTop
      let bigOrS : List (SafetyLTL AP) → SafetyLTL AP := fun fs => fs.foldr .or sBot
      if a ≤ b then
        if pol then
          bigOrS <| (List.range (b + 1 - a)).map fun d =>
            let i := a + d
            .and (SafetyLTL.nextIter i (ψ₂.toSafetyLTL true))
              (bigAndS ((List.range i).map fun j => SafetyLTL.nextIter j (ψ₁.toSafetyLTL true)))
        else
          bigAndS <| (List.range (b + 1 - a)).map fun d =>
            let i := a + d
            .or (SafetyLTL.nextIter i (ψ₂.toSafetyLTL false))
              (bigOrS ((List.range i).map fun j => SafetyLTL.nextIter j (ψ₁.toSafetyLTL false)))
      else
        if pol then sBot else sTop

/-- Embed `FutureOnly` into `SafetyLTL`. -/
def FutureOnly.toSafetyLTL : FutureOnly AP → SafetyLTL AP
  | bounded ψ => ψ.toSafetyLTL true
  | and φ₁ φ₂ => .and φ₁.toSafetyLTL φ₂.toSafetyLTL
  | next φ => .next φ.toSafetyLTL
  | globally φ => .globally φ.toSafetyLTL
  | release ψ φ => .release (ψ.toSafetyLTL true) φ.toSafetyLTL

/-- Embed `LTLEBR` into `SafetyLTL` (`main.tex:703-704`). -/
def LTLEBR.toSafetyLTL : LTLEBR AP → SafetyLTL AP
  | future φ => φ.toSafetyLTL
  | or χ₁ χ₂ => .or χ₁.toSafetyLTL χ₂.toSafetyLTL
  | and χ₁ χ₂ => .and χ₁.toSafetyLTL χ₂.toSafetyLTL

/-! ### Bounded Past LTL (`LTLBP`) and Canonical Forms (`def:ltlebrcanonform`, §4.2) -/

/-- Expand bounded since `φ₁ S^[a,b] φ₂` into `LTLP` (`main.tex:872-874`). -/
def boundedSinceToLTLP (a b : ℕ) (φ₁ φ₂ : LTLP AP) : LTLP AP :=
  let p := φ₁.anyAtom
  if a ≤ b then
    LTLP.bigOr p <| (List.range (b + 1 - a)).map fun d =>
      let i := a + d
      LTLP.and (LTLP.yesterdayIter i φ₂)
        (LTLP.bigAnd p ((List.range i).map fun j => LTLP.yesterdayIter j φ₁))
  else
    LTLP.botOf p

theorem sat_boundedSinceToLTLP (σ : ωSequence (Set AP)) (t a b : ℕ) (φ₁ φ₂ : LTLP AP) :
    LTLP.sat σ t (boundedSinceToLTLP a b φ₁ φ₂) ↔
      ∃ i, a ≤ i ∧ i ≤ b ∧ i ≤ t ∧ LTLP.sat σ (t - i) φ₂ ∧
        ∀ j < i, LTLP.sat σ (t - j) φ₁ := by
  unfold boundedSinceToLTLP
  split_ifs with hab
  · rw [LTLP.sat_bigOr]
    constructor
    · rintro ⟨ψ, hψ, hsat⟩
      rw [List.mem_map] at hψ
      obtain ⟨d, hd, rfl⟩ := hψ
      rw [List.mem_range] at hd
      simp only [LTLP.sat_and, LTLP.sat_yesterdayIter, LTLP.sat_bigAnd, List.mem_map,
        List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hsat
      exact ⟨a + d, by omega, by omega, hsat.1.1, hsat.1.2, fun j hj => (hsat.2 j hj).2⟩
    · rintro ⟨i, hai, hib, hit, h₂, h₁⟩
      refine ⟨_, List.mem_map.2 ⟨i - a, List.mem_range.2 (by omega), rfl⟩, ?_⟩
      simp only [LTLP.sat_and, LTLP.sat_yesterdayIter, LTLP.sat_bigAnd, List.mem_map,
        List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨⟨by omega, by rwa [show a + (i - a) = i by omega]⟩, fun j hj => ?_⟩
      exact ⟨by omega, h₁ j (by omega)⟩
  · simp only [LTLP.sat_botOf, false_iff, not_exists, not_and]
    intro i hai hib
    omega

theorem isPurePast_boundedSinceToLTLP {a b : ℕ} {φ₁ φ₂ : LTLP AP}
    (h₁ : φ₁.IsPurePast) (h₂ : φ₂.IsPurePast) : (boundedSinceToLTLP a b φ₁ φ₂).IsPurePast := by
  unfold boundedSinceToLTLP
  split_ifs
  · refine LTLP.isPurePast_bigOr _ _ fun ψ hψ => ?_
    rw [List.mem_map] at hψ
    obtain ⟨d, _, rfl⟩ := hψ
    refine LTLP.isPurePast_and (LTLP.isPurePast_yesterdayIter _ h₂)
      (LTLP.isPurePast_bigAnd _ _ fun θ hθ => ?_)
    rw [List.mem_map] at hθ
    obtain ⟨j, _, rfl⟩ := hθ
    exact LTLP.isPurePast_yesterdayIter _ h₁
  · exact LTLP.isPurePast_botOf _

/-- Bounded Past LTL (`LTLBP`, `main.tex:868-888`): Boolean combinations of atomic propositions,
`yesterday` (`Y`), and bounded since (`S^[a,b]`). -/
inductive LTLBP (AP : Type u) : Type u where
  | atom (p : AP)
  | not (α : LTLBP AP)
  | or (α₁ α₂ : LTLBP AP)
  | and (α₁ α₂ : LTLBP AP)
  | yesterday (α : LTLBP AP)
  | boundedSince (a b : ℕ) (α₁ α₂ : LTLBP AP)
  deriving DecidableEq

namespace LTLBP

/-- Embed `LTLBP` into `LTLP`. -/
def toLTLP : LTLBP AP → LTLP AP
  | atom p => .atom p
  | not α => .not α.toLTLP
  | or α₁ α₂ => .or α₁.toLTLP α₂.toLTLP
  | and α₁ α₂ => .and α₁.toLTLP α₂.toLTLP
  | yesterday α => .yesterday α.toLTLP
  | boundedSince a b α₁ α₂ => boundedSinceToLTLP a b α₁.toLTLP α₂.toLTLP

/-- Every `LTLBP` formula is pure-past. -/
theorem isPurePast_toLTLP (α : LTLBP AP) : α.toLTLP.IsPurePast := by
  induction α with
  | atom _ => exact LTLP.isPurePast_atom _
  | not _ ih => exact LTLP.isPurePast_not ih
  | or _ _ ih₁ ih₂ => exact LTLP.isPurePast_or ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact LTLP.isPurePast_and ih₁ ih₂
  | yesterday _ ih => exact LTLP.isPurePast_yesterday ih
  | boundedSince _ _ _ _ ih₁ ih₂ => exact isPurePast_boundedSinceToLTLP ih₁ ih₂

/-- Temporal depth `D(α)` of an `LTLBP` formula (`main.tex:876-888`). -/
def depth : LTLBP AP → ℕ
  | atom _ => 0
  | not α => α.depth
  | or α₁ α₂ => max α₁.depth α₂.depth
  | and α₁ α₂ => max α₁.depth α₂.depth
  | yesterday α => 1 + α.depth
  | boundedSince _ b α₁ α₂ => b + max α₁.depth α₂.depth

/-- Iterated `yesterday` inside `LTLBP`. -/
def yesterdayIter : ℕ → LTLBP AP → LTLBP AP
  | 0, α => α
  | n + 1, α => .yesterday (yesterdayIter n α)

theorem toLTLP_yesterdayIter (n : ℕ) (α : LTLBP AP) :
    (yesterdayIter n α).toLTLP = LTLP.yesterdayIter n α.toLTLP := by
  induction n with
  | zero => rw [yesterdayIter, LTLP.yesterdayIter_zero]
  | succ n ih => simp [yesterdayIter, toLTLP, LTLP.yesterdayIter_succ, ih]

end LTLBP

/-- Canonical Form of `LTLEBRP` (Definition 3, `def:ltlebrcanonform`, `main.tex:554-567`):
positive Boolean combinations of `X^i α`, `X^i G α`, and `X^i (α R β)` with `α, β ∈ LTLFP`. -/
inductive CanLTLEBRP (AP : Type u) : Type u where
  | past (k : ℕ) (α : PurePastLayer AP)
  | globally (k : ℕ) (α : PurePastLayer AP)
  | release (k : ℕ) (α β : PurePastLayer AP)
  | and (φ₁ φ₂ : CanLTLEBRP AP)
  | or (φ₁ φ₂ : CanLTLEBRP AP)
  deriving DecidableEq

/-- Embed `CanLTLEBRP` into `LTLP`. -/
def CanLTLEBRP.toLTLP : CanLTLEBRP AP → LTLP AP
  | past k α => LTLP.nextIter k α.toLTLP
  | globally k α => LTLP.nextIter k (.globally α.toLTLP)
  | release k α β => LTLP.nextIter k (.release α.toLTLP β.toLTLP)
  | and φ₁ φ₂ => .and φ₁.toLTLP φ₂.toLTLP
  | or φ₁ φ₂ => .or φ₁.toLTLP φ₂.toLTLP

/-- The `ω`-language of a `CanLTLEBRP` formula. -/
def CanLTLEBRP.lang (φ : CanLTLEBRP AP) : ωLanguage (Set AP) := φ.toLTLP.lang

/-- Canonical Form `canLTLEBR` (`main.tex:909-929`): positive Boolean combinations of `X^k α`,
`X^k G α`, and `X^k (α R β)` where `α, β ∈ LTLBP`. -/
inductive CanLTLEBR (AP : Type u) : Type u where
  | past (k : ℕ) (α : LTLBP AP)
  | globally (k : ℕ) (α : LTLBP AP)
  | release (k : ℕ) (α β : LTLBP AP)
  | and (φ₁ φ₂ : CanLTLEBR AP)
  | or (φ₁ φ₂ : CanLTLEBR AP)
  deriving DecidableEq

namespace CanLTLEBR

/-- Embed `CanLTLEBR` into `LTLP`. -/
def toLTLP : CanLTLEBR AP → LTLP AP
  | past k α => LTLP.nextIter k α.toLTLP
  | globally k α => LTLP.nextIter k (.globally α.toLTLP)
  | release k α β => LTLP.nextIter k (.release α.toLTLP β.toLTLP)
  | and φ₁ φ₂ => .and φ₁.toLTLP φ₂.toLTLP
  | or φ₁ φ₂ => .or φ₁.toLTLP φ₂.toLTLP

/-- The `ω`-language of a `CanLTLEBR` formula. -/
def lang (φ : CanLTLEBR AP) : ωLanguage (Set AP) := φ.toLTLP.lang

/-- Maximum number `m_ψ` of nested `next` operators in `ψ ∈ CanLTLEBR` (`main.tex:1303`). -/
def nextDepth : CanLTLEBR AP → ℕ
  | past k _ => k
  | globally k _ => k
  | release k _ _ => k
  | and φ₁ φ₂ => max φ₁.nextDepth φ₂.nextDepth
  | or φ₁ φ₂ => max φ₁.nextDepth φ₂.nextDepth

/-- Maximum temporal depth `d_ψ` of all `LTLBP`-subformulas in `ψ ∈ CanLTLEBR`
(`main.tex:1304`). -/
def pastDepth : CanLTLEBR AP → ℕ
  | past _ α => α.depth
  | globally _ α => α.depth
  | release _ α β => max α.depth β.depth
  | and φ₁ φ₂ => max φ₁.pastDepth φ₂.pastDepth
  | or φ₁ φ₂ => max φ₁.pastDepth φ₂.pastDepth

end CanLTLEBR

/-! #### Repaired Canonical-Form Fragments for `LTLEBR` (Case 1 Repair of Lemma 1) -/

/-- Flat-release Future Layer of `LTLEBR`: `release` is restricted to `BoundedFutureOnly` on
both sides (no nested `release`). -/
inductive FlatFutureOnly (AP : Type u) : Type u where
  | bounded (ψ : BoundedFutureOnly AP)
  | and (φ₁ φ₂ : FlatFutureOnly AP)
  | next (φ : FlatFutureOnly AP)
  | globally (φ : FlatFutureOnly AP)
  | release (ψ₁ ψ₂ : BoundedFutureOnly AP)
  deriving DecidableEq

/-- Flat-release fragment `FlatLTLEBR` of `LTLEBR` (the exact fragment characterized by
`CanLTLEBR`). -/
inductive FlatLTLEBR (AP : Type u) : Type u where
  | future (φ : FlatFutureOnly AP)
  | or (χ₁ χ₂ : FlatLTLEBR AP)
  | and (χ₁ χ₂ : FlatLTLEBR AP)
  deriving DecidableEq

/-- Embed `FlatFutureOnly` into `FutureOnly`. -/
def FlatFutureOnly.toFutureOnly : FlatFutureOnly AP → FutureOnly AP
  | bounded ψ => .bounded ψ
  | and φ₁ φ₂ => .and φ₁.toFutureOnly φ₂.toFutureOnly
  | next φ => .next φ.toFutureOnly
  | globally φ => .globally φ.toFutureOnly
  | release ψ₁ ψ₂ => .release ψ₁ (.bounded ψ₂)

/-- Embed `FlatLTLEBR` into `LTLEBR`. -/
def FlatLTLEBR.toLTLEBR : FlatLTLEBR AP → LTLEBR AP
  | future φ => .future φ.toFutureOnly
  | or χ₁ χ₂ => .or χ₁.toLTLEBR χ₂.toLTLEBR
  | and χ₁ χ₂ => .and χ₁.toLTLEBR χ₂.toLTLEBR

/-- The `ω`-language of a `FlatLTLEBR` formula. -/
def FlatLTLEBR.lang (χ : FlatLTLEBR AP) : ωLanguage (Set AP) := χ.toLTLEBR.lang

/-- Nested release chain `ψ₁ R (X^{r₁} (ψ₂ R … (X^{r_s} β)))` with bounded-future arguments. -/
inductive ReleaseChain (AP : Type u) : Type u where
  | base (β : BoundedFutureOnly AP)
  | cons (ψ : BoundedFutureOnly AP) (shift : ℕ) (tail : ReleaseChain AP)
  deriving DecidableEq

/-- Embed a `ReleaseChain` into `FutureOnly`. -/
def ReleaseChain.toFutureOnly : ReleaseChain AP → FutureOnly AP
  | base β => .bounded β
  | cons ψ shift tail => .release ψ (FutureOnly.nextIter shift tail.toFutureOnly)

/-- Embed a `ReleaseChain` into `LTLP`. -/
def ReleaseChain.toLTLP (c : ReleaseChain AP) : LTLP AP := c.toFutureOnly.toLTLP

/-- Exact canonical form `NestedCanLTLEBR` of full `LTLEBR` (allowing nested release chains). -/
inductive NestedCanLTLEBR (AP : Type u) : Type u where
  | bounded (k : ℕ) (ψ : BoundedFutureOnly AP)
  | globally (k : ℕ) (ψ : BoundedFutureOnly AP)
  | chain (k : ℕ) (c : ReleaseChain AP)
  | and (φ₁ φ₂ : NestedCanLTLEBR AP)
  | or (φ₁ φ₂ : NestedCanLTLEBR AP)
  deriving DecidableEq

/-- Embed `NestedCanLTLEBR` into `LTLEBR`. -/
def NestedCanLTLEBR.toLTLEBR : NestedCanLTLEBR AP → LTLEBR AP
  | bounded k ψ => .future (FutureOnly.nextIter k (.bounded ψ))
  | globally k ψ => .future (FutureOnly.nextIter k (.globally (.bounded ψ)))
  | chain k c => .future (FutureOnly.nextIter k c.toFutureOnly)
  | and φ₁ φ₂ => .and φ₁.toLTLEBR φ₂.toLTLEBR
  | or φ₁ φ₂ => .or φ₁.toLTLEBR φ₂.toLTLEBR

/-- The `ω`-language of a `NestedCanLTLEBR` formula. -/
def NestedCanLTLEBR.lang (φ : NestedCanLTLEBR AP) : ωLanguage (Set AP) := φ.toLTLEBR.lang

/-! ### Semantic Expressiveness Classes (`main.tex:386-393`) -/

/-- `⟦LTLP⟧`: `ω`-languages definable in `LTLP`. -/
def semLTLP (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ φ : LTLP AP, L = φ.lang}

/-- `⟦LTL⟧`: `ω`-languages definable in pure-future `LTL`. -/
def semLTL (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ φ : LTLP AP, φ.IsFuture ∧ L = φ.lang}

/-- `⟦LTL_f^P⟧`: finite-word languages definable in pure-past `LTLFP`. -/
def semLTLFP (AP : Type u) : Set (_root_.Language (Set AP)) :=
  {K | ∃ α : LTLP AP, α.IsPurePast ∧ K = α.finLang}

/-- `⟦G α⟧`: `ω`-languages definable by `G α` with pure-past `α ∈ LTLFP`. -/
def semGAlpha (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ α : LTLP AP, α.IsPurePast ∧ L = (LTLP.globally α).lang}

/-- `⟦F α⟧`: `ω`-languages definable by `F α` with pure-past `α ∈ LTLFP`. -/
def semFAlpha (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ α : LTLP AP, α.IsPurePast ∧ L = (LTLP.eventually α).lang}

/-- `⟦Safety-LTL⟧`: `ω`-languages definable in `SafetyLTL`. -/
def semSafetyLTL (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ φ : SafetyLTL AP, L = φ.lang}

/-- `⟦LTL_EBR+P⟧`: `ω`-languages definable in `LTLEBRP`. -/
def semLTLEBRP (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ χ : LTLEBRP AP, L = χ.lang}

/-- `⟦LTL_EBR⟧`: `ω`-languages definable in `LTLEBR`. -/
def semLTLEBR (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ χ : LTLEBR AP, L = χ.lang}

/-- `⟦Can(LTL_EBR+P)⟧`: `ω`-languages definable in `CanLTLEBRP`. -/
def semCanLTLEBRP (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ φ : CanLTLEBRP AP, L = φ.lang}

/-- `⟦Can(LTL_EBR)⟧`: `ω`-languages definable in `CanLTLEBR`. -/
def semCanLTLEBR (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ φ : CanLTLEBR AP, L = φ.lang}

/-- `⟦Flat(LTL_EBR)⟧`: `ω`-languages definable in flat-release `FlatLTLEBR`. -/
def semFlatLTLEBR (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ χ : FlatLTLEBR AP, L = χ.lang}

/-- `⟦NestedCan(LTL_EBR)⟧`: `ω`-languages definable in `NestedCanLTLEBR`. -/
def semNestedCanLTLEBR (AP : Type u) : Set (ωLanguage (Set AP)) :=
  {L | ∃ φ : NestedCanLTLEBR AP, L = φ.lang}

/-! ### Correctness of `LTLEBR.toSafetyLTL` and `semLTLEBR ⊆ semSafetyLTL` -/

private theorem sat_foldr_andS (σ : ωSequence (Set AP)) (t : ℕ) (p : AP)
    (fs : List (SafetyLTL AP)) :
    LTLP.sat σ t (fs.foldr SafetyLTL.and (.or (.atom p) (.negAtom p))).toLTLP ↔
      ∀ f ∈ fs, LTLP.sat σ t f.toLTLP := by
  induction fs with
  | nil => simp [LTLP.sat_or, em]
  | cons f fs ih =>
    simp only [List.foldr_cons, SafetyLTL.toLTLP_and, LTLP.sat_and, ih, List.mem_cons,
      forall_eq_or_imp]

private theorem sat_foldr_orS (σ : ωSequence (Set AP)) (t : ℕ) (p : AP)
    (fs : List (SafetyLTL AP)) :
    LTLP.sat σ t (fs.foldr SafetyLTL.or (.and (.atom p) (.negAtom p))).toLTLP ↔
      ∃ f ∈ fs, LTLP.sat σ t f.toLTLP := by
  induction fs with
  | nil => simp [LTLP.sat_and]
  | cons f fs ih =>
    simp only [List.foldr_cons, SafetyLTL.toLTLP_or, LTLP.sat_or, ih, List.mem_cons,
      exists_eq_or_imp]

/-- `BoundedFutureOnly.toSafetyLTL` preserves semantics under both polarities. -/
theorem BoundedFutureOnly.sat_toSafetyLTL (σ : ωSequence (Set AP)) (t : ℕ) (pol : Bool)
    (ψ : BoundedFutureOnly AP) :
    LTLP.sat σ t (ψ.toSafetyLTL pol).toLTLP ↔
      if pol then LTLP.sat σ t ψ.toLTLP else ¬ LTLP.sat σ t ψ.toLTLP := by
  induction ψ generalizing t pol with
  | atom p =>
    cases pol <;> simp [toSafetyLTL, toLTLP, toBoundedFutureLayer,
      BoundedFutureLayer.toLTLP, PurePastLayer.toLTLP]
  | not ψ ih =>
    cases pol <;> simp [toSafetyLTL, ih, toLTLP, toBoundedFutureLayer, BoundedFutureLayer.toLTLP]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol <;>
      simp [toSafetyLTL, ih₁, ih₂, toLTLP, toBoundedFutureLayer,
        BoundedFutureLayer.toLTLP, LTLP.sat_or, LTLP.sat_and, not_or]
  | next ψ ih =>
    cases pol <;>
      simp [toSafetyLTL, ih, toLTLP, toBoundedFutureLayer, BoundedFutureLayer.toLTLP]
  | boundedUntil a b ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [toLTLP, toBoundedFutureLayer, BoundedFutureLayer.toLTLP, sat_boundedUntilToLTLP]
    cases pol with
    | true =>
      simp only [toSafetyLTL, ↓reduceIte]
      split_ifs with hab
      · simp only [sat_foldr_orS, List.mem_map, List.mem_range, exists_exists_and_eq_and,
          SafetyLTL.toLTLP_and, LTLP.sat_and, SafetyLTL.sat_nextIter, sat_foldr_andS,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ih₁, ih₂, ↓reduceIte]
        constructor
        · rintro ⟨d, hd, h₂, h₁⟩
          exact ⟨a + d, by omega, by omega, h₂, h₁⟩
        · rintro ⟨i, hai, hib, h₂, h₁⟩
          refine ⟨i - a, by omega, ?_, ?_⟩
          · rwa [show a + (i - a) = i by omega]
          · intro j hj
            exact h₁ j (by omega)
      · simp only [SafetyLTL.toLTLP_and, SafetyLTL.toLTLP_atom, SafetyLTL.toLTLP_negAtom,
          LTLP.sat_and, LTLP.sat_not, LTLP.sat_atom, and_not_self, false_iff, not_exists, not_and]
        intro i hai hib; omega
    | false =>
      simp only [toSafetyLTL, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hab
      · simp only [sat_foldr_andS, List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, SafetyLTL.toLTLP_or, LTLP.sat_or, SafetyLTL.sat_nextIter,
          sat_foldr_orS, exists_exists_and_eq_and, ih₁, ih₂, Bool.false_eq_true, ↓reduceIte,
          not_exists, not_and]
        constructor
        · intro h i hai hib h₂ h₁
          rcases h (i - a) (by omega) with hneg₂ | ⟨j, hj, hneg₁⟩
          · exact hneg₂ (by rwa [show a + (i - a) = i by omega])
          · exact hneg₁ (h₁ j (by omega))
        · intro h d hd
          by_cases h₂ : LTLP.sat σ (t + (a + d)) ψ₂.toLTLP
          · right
            by_contra hAll
            push Not at hAll
            exact h (a + d) (by omega) (by omega) h₂ hAll
          · exact Or.inl h₂
      · simp only [SafetyLTL.toLTLP_or, SafetyLTL.toLTLP_atom, SafetyLTL.toLTLP_negAtom,
          LTLP.sat_or, LTLP.sat_not, LTLP.sat_atom, em, true_iff, not_exists, not_and]
        intro i hai hib; omega

/-- `FutureOnly.toSafetyLTL` preserves satisfaction at every position. -/
theorem FutureOnly.sat_toSafetyLTL (σ : ωSequence (Set AP)) (t : ℕ) (φ : FutureOnly AP) :
    LTLP.sat σ t φ.toSafetyLTL.toLTLP ↔ LTLP.sat σ t φ.toLTLP := by
  induction φ generalizing t with
  | bounded ψ =>
    simpa [FutureOnly.toSafetyLTL, FutureOnly.toLTLP, FutureOnly.toFutureLayer,
      FutureLayer.toLTLP, BoundedFutureOnly.toLTLP] using
      BoundedFutureOnly.sat_toSafetyLTL σ t true ψ
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp [FutureOnly.toSafetyLTL, FutureOnly.toLTLP, FutureOnly.toFutureLayer,
      FutureLayer.toLTLP, LTLP.sat_and, ih₁, ih₂]
  | next φ ih =>
    simp [FutureOnly.toSafetyLTL, FutureOnly.toLTLP, FutureOnly.toFutureLayer,
      FutureLayer.toLTLP, ih]
  | globally φ ih =>
    simp [FutureOnly.toSafetyLTL, FutureOnly.toLTLP, FutureOnly.toFutureLayer,
      FutureLayer.toLTLP, LTLP.sat_globally, ih]
  | release ψ φ ih =>
    simp only [FutureOnly.toSafetyLTL, SafetyLTL.toLTLP_release, FutureOnly.toLTLP,
      FutureOnly.toFutureLayer, FutureLayer.toLTLP, LTLP.sat_release]
    have hψ : ∀ j, LTLP.sat σ j (ψ.toSafetyLTL true).toLTLP ↔ LTLP.sat σ j ψ.toLTLP := fun j => by
      simpa using BoundedFutureOnly.sat_toSafetyLTL σ j true ψ
    simp only [BoundedFutureOnly.toLTLP] at hψ
    simp only [FutureOnly.toLTLP] at ih
    simp only [hψ, ih]

/-- `LTLEBR.toSafetyLTL` preserves languages (`main.tex:703-704`). -/
theorem LTLEBR.lang_toSafetyLTL (χ : LTLEBR AP) : χ.toSafetyLTL.lang = χ.lang := by
  apply ωLanguage.mem_ext
  intro σ
  induction χ with
  | future φ =>
    simp only [LTLEBR.toSafetyLTL, SafetyLTL.mem_lang_iff, LTLEBR.lang, LTLP.mem_lang_iff,
      LTLEBR.toLTLP, LTLEBR.toLTLEBRP, LTLEBRP.toLTLP, LTLP.models_iff]
    exact FutureOnly.sat_toSafetyLTL σ 0 φ
  | or χ₁ χ₂ ih₁ ih₂ =>
    simp only [LTLEBR.toSafetyLTL, SafetyLTL.mem_lang_iff, SafetyLTL.toLTLP_or, LTLEBR.lang,
      LTLP.mem_lang_iff, LTLEBR.toLTLP, LTLEBR.toLTLEBRP, LTLEBRP.toLTLP, LTLP.models_iff,
      LTLP.sat_or] at ih₁ ih₂ ⊢
    exact or_congr ih₁ ih₂
  | and χ₁ χ₂ ih₁ ih₂ =>
    simp only [LTLEBR.toSafetyLTL, SafetyLTL.mem_lang_iff, SafetyLTL.toLTLP_and, LTLEBR.lang,
      LTLP.mem_lang_iff, LTLEBR.toLTLP, LTLEBR.toLTLEBRP, LTLEBRP.toLTLP, LTLP.models_iff,
      LTLP.sat_and] at ih₁ ih₂ ⊢
    exact and_congr ih₁ ih₂

/-- Every `LTLEBR` language is definable in `SafetyLTL` (`main.tex:704`). -/
theorem semLTLEBR_subset_semSafetyLTL : semLTLEBR AP ⊆ semSafetyLTL AP := by
  rintro L ⟨χ, rfl⟩
  exact ⟨χ.toSafetyLTL, χ.lang_toSafetyLTL.symm⟩

/-- Every `LTLEBR` language is definable in `LTLEBRP`. -/
theorem semLTLEBR_subset_semLTLEBRP : semLTLEBR AP ⊆ semLTLEBRP AP := by
  rintro L ⟨χ, rfl⟩
  exact ⟨χ.toLTLEBRP, rfl⟩

/-! ### Public API Lemmas for EBR Fragments and Semantic Classes -/

@[simp] theorem PurePastLayer.toLTLP_atom (p : AP) : (atom p).toLTLP = .atom p := by rfl
@[simp] theorem PurePastLayer.toLTLP_not (η : PurePastLayer AP) : η.not.toLTLP = .not η.toLTLP := by
  rfl
@[simp] theorem PurePastLayer.toLTLP_or (η₁ η₂ : PurePastLayer AP) :
    (or η₁ η₂).toLTLP = .or η₁.toLTLP η₂.toLTLP := by rfl
@[simp] theorem PurePastLayer.toLTLP_yesterday (η : PurePastLayer AP) :
    η.yesterday.toLTLP = .yesterday η.toLTLP := by rfl
@[simp] theorem PurePastLayer.toLTLP_since (η₁ η₂ : PurePastLayer AP) :
    (since η₁ η₂).toLTLP = .since η₁.toLTLP η₂.toLTLP := by rfl

@[simp] theorem BoundedFutureLayer.toLTLP_past (η : PurePastLayer AP) :
    (past η).toLTLP = η.toLTLP := by rfl
@[simp] theorem BoundedFutureLayer.toLTLP_not (ψ : BoundedFutureLayer AP) :
    ψ.not.toLTLP = .not ψ.toLTLP := by rfl
@[simp] theorem BoundedFutureLayer.toLTLP_or (ψ₁ ψ₂ : BoundedFutureLayer AP) :
    (or ψ₁ ψ₂).toLTLP = .or ψ₁.toLTLP ψ₂.toLTLP := by rfl
@[simp] theorem BoundedFutureLayer.toLTLP_next (ψ : BoundedFutureLayer AP) :
    ψ.next.toLTLP = .next ψ.toLTLP := by rfl
@[simp] theorem BoundedFutureLayer.toLTLP_boundedUntil (a b : ℕ) (ψ₁ ψ₂ : BoundedFutureLayer AP) :
    (boundedUntil a b ψ₁ ψ₂).toLTLP = boundedUntilToLTLP a b ψ₁.toLTLP ψ₂.toLTLP := by rfl

@[simp] theorem FutureLayer.toLTLP_bounded (ψ : BoundedFutureLayer AP) :
    (bounded ψ).toLTLP = ψ.toLTLP := by rfl
@[simp] theorem FutureLayer.toLTLP_and (φ₁ φ₂ : FutureLayer AP) :
    (and φ₁ φ₂).toLTLP = .and φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem FutureLayer.toLTLP_next (φ : FutureLayer AP) :
    φ.next.toLTLP = .next φ.toLTLP := by rfl
@[simp] theorem FutureLayer.toLTLP_globally (φ : FutureLayer AP) :
    φ.globally.toLTLP = .globally φ.toLTLP := by rfl
@[simp] theorem FutureLayer.toLTLP_release (ψ : BoundedFutureLayer AP) (φ : FutureLayer AP) :
    (release ψ φ).toLTLP = .release ψ.toLTLP φ.toLTLP := by rfl

@[simp] theorem LTLEBRP.toLTLP_future (φ : FutureLayer AP) : (future φ).toLTLP = φ.toLTLP := by rfl
@[simp] theorem LTLEBRP.toLTLP_or (χ₁ χ₂ : LTLEBRP AP) :
    (or χ₁ χ₂).toLTLP = .or χ₁.toLTLP χ₂.toLTLP := by rfl
@[simp] theorem LTLEBRP.toLTLP_and (χ₁ χ₂ : LTLEBRP AP) :
    (and χ₁ χ₂).toLTLP = .and χ₁.toLTLP χ₂.toLTLP := by rfl
@[simp] theorem LTLEBRP.mem_lang_iff (χ : LTLEBRP AP) (σ : ωSequence (Set AP)) :
    σ ∈ χ.lang ↔ LTLP.models σ χ.toLTLP := LTLP.mem_lang_iff _ σ

@[simp] theorem BoundedFutureOnly.toLTLP_atom (p : AP) : (atom p).toLTLP = .atom p := by rfl
@[simp] theorem BoundedFutureOnly.toLTLP_not (ψ : BoundedFutureOnly AP) :
    ψ.not.toLTLP = .not ψ.toLTLP := by rfl
@[simp] theorem BoundedFutureOnly.toLTLP_or (ψ₁ ψ₂ : BoundedFutureOnly AP) :
    (or ψ₁ ψ₂).toLTLP = .or ψ₁.toLTLP ψ₂.toLTLP := by rfl
@[simp] theorem BoundedFutureOnly.toLTLP_next (ψ : BoundedFutureOnly AP) :
    ψ.next.toLTLP = .next ψ.toLTLP := by rfl
@[simp] theorem BoundedFutureOnly.toLTLP_boundedUntil (a b : ℕ) (ψ₁ ψ₂ : BoundedFutureOnly AP) :
    (boundedUntil a b ψ₁ ψ₂).toLTLP = boundedUntilToLTLP a b ψ₁.toLTLP ψ₂.toLTLP := by rfl
@[simp] theorem BoundedFutureOnly.sat_and (σ : ωSequence (Set AP)) (t : ℕ)
    (ψ₁ ψ₂ : BoundedFutureOnly AP) :
    LTLP.sat σ t (ψ₁.and ψ₂).toLTLP ↔ LTLP.sat σ t ψ₁.toLTLP ∧ LTLP.sat σ t ψ₂.toLTLP := by
  simp [BoundedFutureOnly.and, LTLP.sat_or, not_or]
@[simp] theorem BoundedFutureOnly.sat_nextIter (σ : ωSequence (Set AP)) (t n : ℕ)
    (ψ : BoundedFutureOnly AP) :
    LTLP.sat σ t (BoundedFutureOnly.nextIter n ψ).toLTLP ↔ LTLP.sat σ (t + n) ψ.toLTLP := by
  induction n generalizing t with
  | zero => simp [BoundedFutureOnly.nextIter]
  | succ n ih =>
    simp only [BoundedFutureOnly.nextIter, BoundedFutureOnly.toLTLP_next, LTLP.sat_next, ih]
    rw [show t + 1 + n = t + (n + 1) by omega]

@[simp] theorem FutureOnly.toLTLP_bounded (ψ : BoundedFutureOnly AP) :
    (bounded ψ).toLTLP = ψ.toLTLP := by rfl
@[simp] theorem FutureOnly.toLTLP_and (φ₁ φ₂ : FutureOnly AP) :
    (and φ₁ φ₂).toLTLP = .and φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem FutureOnly.toLTLP_next (φ : FutureOnly AP) :
    φ.next.toLTLP = .next φ.toLTLP := by rfl
@[simp] theorem FutureOnly.toLTLP_globally (φ : FutureOnly AP) :
    φ.globally.toLTLP = .globally φ.toLTLP := by rfl
@[simp] theorem FutureOnly.toLTLP_release (ψ : BoundedFutureOnly AP) (φ : FutureOnly AP) :
    (release ψ φ).toLTLP = .release ψ.toLTLP φ.toLTLP := by rfl
@[simp] theorem FutureOnly.toLTLP_nextIter (n : ℕ) (φ : FutureOnly AP) :
    (FutureOnly.nextIter n φ).toLTLP = LTLP.nextIter n φ.toLTLP := by
  induction n with
  | zero => rw [FutureOnly.nextIter, LTLP.nextIter_zero]
  | succ n ih => simp [FutureOnly.nextIter, LTLP.nextIter_succ, ih]
theorem FutureOnly.sat_nextIter (σ : ωSequence (Set AP)) (t n : ℕ) (φ : FutureOnly AP) :
    LTLP.sat σ t (FutureOnly.nextIter n φ).toLTLP ↔ LTLP.sat σ (t + n) φ.toLTLP := by
  rw [FutureOnly.toLTLP_nextIter, LTLP.sat_nextIter]

@[simp] theorem LTLEBR.toLTLP_future (φ : FutureOnly AP) : (future φ).toLTLP = φ.toLTLP := by rfl
@[simp] theorem LTLEBR.toLTLP_or (χ₁ χ₂ : LTLEBR AP) :
    (or χ₁ χ₂).toLTLP = .or χ₁.toLTLP χ₂.toLTLP := by rfl
@[simp] theorem LTLEBR.toLTLP_and (χ₁ χ₂ : LTLEBR AP) :
    (and χ₁ χ₂).toLTLP = .and χ₁.toLTLP χ₂.toLTLP := by rfl
@[simp] theorem LTLEBR.mem_lang_iff (χ : LTLEBR AP) (σ : ωSequence (Set AP)) :
    σ ∈ χ.lang ↔ LTLP.models σ χ.toLTLP := LTLP.mem_lang_iff _ σ

@[simp] theorem LTLBP.toLTLP_atom (p : AP) : (atom p).toLTLP = .atom p := by rfl
@[simp] theorem LTLBP.toLTLP_not (α : LTLBP AP) : α.not.toLTLP = .not α.toLTLP := by rfl
@[simp] theorem LTLBP.toLTLP_or (α₁ α₂ : LTLBP AP) :
    (or α₁ α₂).toLTLP = .or α₁.toLTLP α₂.toLTLP := by rfl
@[simp] theorem LTLBP.toLTLP_and (α₁ α₂ : LTLBP AP) :
    (and α₁ α₂).toLTLP = .and α₁.toLTLP α₂.toLTLP := by rfl
@[simp] theorem LTLBP.toLTLP_yesterday (α : LTLBP AP) :
    α.yesterday.toLTLP = .yesterday α.toLTLP := by rfl
@[simp] theorem LTLBP.toLTLP_boundedSince (a b : ℕ) (α₁ α₂ : LTLBP AP) :
    (boundedSince a b α₁ α₂).toLTLP = boundedSinceToLTLP a b α₁.toLTLP α₂.toLTLP := by rfl
@[simp] theorem LTLBP.depth_atom (p : AP) : (atom p).depth = 0 := by rfl
@[simp] theorem LTLBP.depth_not (α : LTLBP AP) : α.not.depth = α.depth := by rfl
@[simp] theorem LTLBP.depth_or (α₁ α₂ : LTLBP AP) :
    (or α₁ α₂).depth = max α₁.depth α₂.depth := by rfl
@[simp] theorem LTLBP.depth_and (α₁ α₂ : LTLBP AP) :
    (and α₁ α₂).depth = max α₁.depth α₂.depth := by rfl
@[simp] theorem LTLBP.depth_yesterday (α : LTLBP AP) : α.yesterday.depth = 1 + α.depth := by rfl
@[simp] theorem LTLBP.depth_boundedSince (a b : ℕ) (α₁ α₂ : LTLBP AP) :
    (boundedSince a b α₁ α₂).depth = b + max α₁.depth α₂.depth := by rfl

@[simp] theorem CanLTLEBRP.toLTLP_past (k : ℕ) (α : PurePastLayer AP) :
    (past k α).toLTLP = LTLP.nextIter k α.toLTLP := by rfl
@[simp] theorem CanLTLEBRP.toLTLP_globally (k : ℕ) (α : PurePastLayer AP) :
    (globally k α).toLTLP = LTLP.nextIter k (.globally α.toLTLP) := by rfl
@[simp] theorem CanLTLEBRP.toLTLP_release (k : ℕ) (α β : PurePastLayer AP) :
    (release k α β).toLTLP = LTLP.nextIter k (.release α.toLTLP β.toLTLP) := by rfl
@[simp] theorem CanLTLEBRP.toLTLP_and (φ₁ φ₂ : CanLTLEBRP AP) :
    (and φ₁ φ₂).toLTLP = .and φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem CanLTLEBRP.toLTLP_or (φ₁ φ₂ : CanLTLEBRP AP) :
    (or φ₁ φ₂).toLTLP = .or φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem CanLTLEBRP.mem_lang_iff (φ : CanLTLEBRP AP) (σ : ωSequence (Set AP)) :
    σ ∈ φ.lang ↔ LTLP.models σ φ.toLTLP := LTLP.mem_lang_iff _ σ

@[simp] theorem CanLTLEBR.toLTLP_past (k : ℕ) (α : LTLBP AP) :
    (past k α).toLTLP = LTLP.nextIter k α.toLTLP := by rfl
@[simp] theorem CanLTLEBR.toLTLP_globally (k : ℕ) (α : LTLBP AP) :
    (globally k α).toLTLP = LTLP.nextIter k (.globally α.toLTLP) := by rfl
@[simp] theorem CanLTLEBR.toLTLP_release (k : ℕ) (α β : LTLBP AP) :
    (release k α β).toLTLP = LTLP.nextIter k (.release α.toLTLP β.toLTLP) := by rfl
@[simp] theorem CanLTLEBR.toLTLP_and (φ₁ φ₂ : CanLTLEBR AP) :
    (and φ₁ φ₂).toLTLP = .and φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem CanLTLEBR.toLTLP_or (φ₁ φ₂ : CanLTLEBR AP) :
    (or φ₁ φ₂).toLTLP = .or φ₁.toLTLP φ₂.toLTLP := by rfl
@[simp] theorem CanLTLEBR.mem_lang_iff (φ : CanLTLEBR AP) (σ : ωSequence (Set AP)) :
    σ ∈ φ.lang ↔ LTLP.models σ φ.toLTLP := LTLP.mem_lang_iff _ σ
@[simp] theorem CanLTLEBR.nextDepth_past (k : ℕ) (α : LTLBP AP) :
    (past k α).nextDepth = k := by rfl
@[simp] theorem CanLTLEBR.nextDepth_globally (k : ℕ) (α : LTLBP AP) :
    (globally k α).nextDepth = k := by rfl
@[simp] theorem CanLTLEBR.nextDepth_release (k : ℕ) (α β : LTLBP AP) :
    (release k α β).nextDepth = k := by rfl
@[simp] theorem CanLTLEBR.nextDepth_and (φ₁ φ₂ : CanLTLEBR AP) :
    (and φ₁ φ₂).nextDepth = max φ₁.nextDepth φ₂.nextDepth := by rfl
@[simp] theorem CanLTLEBR.nextDepth_or (φ₁ φ₂ : CanLTLEBR AP) :
    (or φ₁ φ₂).nextDepth = max φ₁.nextDepth φ₂.nextDepth := by rfl
@[simp] theorem CanLTLEBR.pastDepth_past (k : ℕ) (α : LTLBP AP) :
    (past k α).pastDepth = α.depth := by rfl
@[simp] theorem CanLTLEBR.pastDepth_globally (k : ℕ) (α : LTLBP AP) :
    (globally k α).pastDepth = α.depth := by rfl
@[simp] theorem CanLTLEBR.pastDepth_release (k : ℕ) (α β : LTLBP AP) :
    (release k α β).pastDepth = max α.depth β.depth := by rfl
@[simp] theorem CanLTLEBR.pastDepth_and (φ₁ φ₂ : CanLTLEBR AP) :
    (and φ₁ φ₂).pastDepth = max φ₁.pastDepth φ₂.pastDepth := by rfl
@[simp] theorem CanLTLEBR.pastDepth_or (φ₁ φ₂ : CanLTLEBR AP) :
    (or φ₁ φ₂).pastDepth = max φ₁.pastDepth φ₂.pastDepth := by rfl

@[simp] theorem FlatFutureOnly.toFutureOnly_bounded (ψ : BoundedFutureOnly AP) :
    (bounded ψ).toFutureOnly = .bounded ψ := by rfl
@[simp] theorem FlatFutureOnly.toFutureOnly_and (φ₁ φ₂ : FlatFutureOnly AP) :
    (and φ₁ φ₂).toFutureOnly = .and φ₁.toFutureOnly φ₂.toFutureOnly := by rfl
@[simp] theorem FlatFutureOnly.toFutureOnly_next (φ : FlatFutureOnly AP) :
    φ.next.toFutureOnly = .next φ.toFutureOnly := by rfl
@[simp] theorem FlatFutureOnly.toFutureOnly_globally (φ : FlatFutureOnly AP) :
    φ.globally.toFutureOnly = .globally φ.toFutureOnly := by rfl
@[simp] theorem FlatFutureOnly.toFutureOnly_release (ψ₁ ψ₂ : BoundedFutureOnly AP) :
    (release ψ₁ ψ₂).toFutureOnly = .release ψ₁ (.bounded ψ₂) := by rfl

@[simp] theorem FlatLTLEBR.toLTLEBR_future (φ : FlatFutureOnly AP) :
    (future φ).toLTLEBR = .future φ.toFutureOnly := by rfl
@[simp] theorem FlatLTLEBR.toLTLEBR_or (χ₁ χ₂ : FlatLTLEBR AP) :
    (or χ₁ χ₂).toLTLEBR = .or χ₁.toLTLEBR χ₂.toLTLEBR := by rfl
@[simp] theorem FlatLTLEBR.toLTLEBR_and (χ₁ χ₂ : FlatLTLEBR AP) :
    (and χ₁ χ₂).toLTLEBR = .and χ₁.toLTLEBR χ₂.toLTLEBR := by rfl
@[simp] theorem FlatLTLEBR.mem_lang_iff (χ : FlatLTLEBR AP) (σ : ωSequence (Set AP)) :
    σ ∈ χ.lang ↔ σ ∈ χ.toLTLEBR.lang := Iff.rfl

@[simp] theorem ReleaseChain.toFutureOnly_base (β : BoundedFutureOnly AP) :
    (base β).toFutureOnly = .bounded β := by rfl
@[simp] theorem ReleaseChain.toFutureOnly_cons (ψ : BoundedFutureOnly AP) (shift : ℕ)
    (tail : ReleaseChain AP) :
    (cons ψ shift tail).toFutureOnly =
      .release ψ (FutureOnly.nextIter shift tail.toFutureOnly) := by rfl
theorem ReleaseChain.toLTLP_eq (c : ReleaseChain AP) :
    c.toFutureOnly.toLTLP = c.toLTLP := by rfl
@[simp] theorem ReleaseChain.toLTLP_base (β : BoundedFutureOnly AP) :
    (base β).toLTLP = β.toLTLP := by rfl
@[simp] theorem ReleaseChain.toLTLP_cons (ψ : BoundedFutureOnly AP) (shift : ℕ)
    (tail : ReleaseChain AP) :
    (cons ψ shift tail).toLTLP = .release ψ.toLTLP (LTLP.nextIter shift tail.toLTLP) := by
  simp [ReleaseChain.toLTLP, ReleaseChain.toFutureOnly]

@[simp] theorem NestedCanLTLEBR.toLTLEBR_bounded (k : ℕ) (ψ : BoundedFutureOnly AP) :
    (bounded k ψ).toLTLEBR = .future (FutureOnly.nextIter k (.bounded ψ)) := by rfl
@[simp] theorem NestedCanLTLEBR.toLTLEBR_globally (k : ℕ) (ψ : BoundedFutureOnly AP) :
    (globally k ψ).toLTLEBR = .future (FutureOnly.nextIter k (.globally (.bounded ψ))) := by rfl
@[simp] theorem NestedCanLTLEBR.toLTLEBR_chain (k : ℕ) (c : ReleaseChain AP) :
    (chain k c).toLTLEBR = .future (FutureOnly.nextIter k c.toFutureOnly) := by rfl
@[simp] theorem NestedCanLTLEBR.toLTLEBR_and (φ₁ φ₂ : NestedCanLTLEBR AP) :
    (and φ₁ φ₂).toLTLEBR = .and φ₁.toLTLEBR φ₂.toLTLEBR := by rfl
@[simp] theorem NestedCanLTLEBR.toLTLEBR_or (φ₁ φ₂ : NestedCanLTLEBR AP) :
    (or φ₁ φ₂).toLTLEBR = .or φ₁.toLTLEBR φ₂.toLTLEBR := by rfl
@[simp] theorem NestedCanLTLEBR.mem_lang_iff (φ : NestedCanLTLEBR AP) (σ : ωSequence (Set AP)) :
    σ ∈ φ.lang ↔ σ ∈ φ.toLTLEBR.lang := Iff.rfl

theorem mem_semLTLP_iff (L : ωLanguage (Set AP)) : L ∈ semLTLP AP ↔ ∃ φ : LTLP AP, L = φ.lang :=
  Iff.rfl
theorem mem_semLTL_iff (L : ωLanguage (Set AP)) :
    L ∈ semLTL AP ↔ ∃ φ : LTLP AP, φ.IsFuture ∧ L = φ.lang := Iff.rfl
theorem mem_semLTLFP_iff (K : _root_.Language (Set AP)) :
    K ∈ semLTLFP AP ↔ ∃ α : LTLP AP, α.IsPurePast ∧ K = α.finLang := Iff.rfl
theorem mem_semGAlpha_iff (L : ωLanguage (Set AP)) :
    L ∈ semGAlpha AP ↔ ∃ α : LTLP AP, α.IsPurePast ∧ L = (LTLP.globally α).lang := Iff.rfl
theorem mem_semFAlpha_iff (L : ωLanguage (Set AP)) :
    L ∈ semFAlpha AP ↔ ∃ α : LTLP AP, α.IsPurePast ∧ L = (LTLP.eventually α).lang := Iff.rfl
theorem mem_semSafetyLTL_iff (L : ωLanguage (Set AP)) :
    L ∈ semSafetyLTL AP ↔ ∃ φ : SafetyLTL AP, L = φ.lang := Iff.rfl
theorem mem_semLTLEBRP_iff (L : ωLanguage (Set AP)) :
    L ∈ semLTLEBRP AP ↔ ∃ χ : LTLEBRP AP, L = χ.lang := Iff.rfl
theorem mem_semLTLEBR_iff (L : ωLanguage (Set AP)) :
    L ∈ semLTLEBR AP ↔ ∃ χ : LTLEBR AP, L = χ.lang := Iff.rfl
theorem mem_semCanLTLEBRP_iff (L : ωLanguage (Set AP)) :
    L ∈ semCanLTLEBRP AP ↔ ∃ φ : CanLTLEBRP AP, L = φ.lang := Iff.rfl
theorem mem_semCanLTLEBR_iff (L : ωLanguage (Set AP)) :
    L ∈ semCanLTLEBR AP ↔ ∃ φ : CanLTLEBR AP, L = φ.lang := Iff.rfl
theorem mem_semFlatLTLEBR_iff (L : ωLanguage (Set AP)) :
    L ∈ semFlatLTLEBR AP ↔ ∃ χ : FlatLTLEBR AP, L = χ.lang := Iff.rfl
theorem mem_semNestedCanLTLEBR_iff (L : ωLanguage (Set AP)) :
    L ∈ semNestedCanLTLEBR AP ↔ ∃ φ : NestedCanLTLEBR AP, L = φ.lang := Iff.rfl

end Papers.arxiv_2109_08319
