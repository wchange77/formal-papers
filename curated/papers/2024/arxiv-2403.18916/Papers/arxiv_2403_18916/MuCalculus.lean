module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Bora, Pham Duc Minh, Tim A. C.
   Willemse, "Modelling the Raft Distributed Consensus Protocol in mCRL2", arXiv:2403.18916,
   https://arxiv.org/abs/2403.18916, DOI: https://doi.org/10.4204/EPTCS.399.4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Order.FixedPoints

/-!
# Modal μ-Calculus with Data and Regular Modalities over Labelled Transition Systems

This module defines the semantic operators of the first-order modal μ-calculus with data and
PDL-style regular modalities (`[true*]`, `⟨true*⟩`, `[a]`, `⟨a⟩`, `[true]`, `⟨true⟩`, and
parameterized least/greatest fixed points via `OrderHom.lfp` / `OrderHom.gfp`) over
`Cslib.LTS State Label`. These operators directly interpret the mCRL2 modal μ-calculus
formulas of Section 3 (`sec:properties`, `main.tex:463-588`) of `arXiv:2403.18916`.

## Main definitions

- `boxAction`, `diamondAction`: action-predicate modalities `[α] φ` and `⟨α⟩ φ`.
- `boxLabel`, `diamondLabel`: single-action modalities `[a] φ` and `⟨a⟩ φ`.
- `boxAny`, `diamondAny`: universal single-step modalities `[true] φ` and `⟨true⟩ φ`.
- `boxStar`, `diamondStar`: regular reachability modalities `[true*] φ` and `⟨true*⟩ φ`.
- `muParam`, `nuParam`: parameterized least and greatest fixed points on `ι → Set State`.

## Main results

- `boxStar_eq_gfp`, `diamondStar_eq_lfp`: equivalence of `[true*]` and `⟨true*⟩` with
  greatest and least fixed points `ν X. φ ∧ [true] X` and `μ X. φ ∨ ⟨true⟩ X`.
- `boxStar_bisim_iff`, `diamondStar_bisim_iff`: invariance of regular reachability modalities
  under strong bisimilarity (`Cslib.LTS.Bisimilarity`).
-/

public section

namespace Papers.arxiv_2403_18916

open Cslib

section ModalOperators

variable {State : Type*} {Label : Type*}

/-- Action-predicate box modality `[p] φ`: every transition whose label satisfies `p` leads
into `φ`. -/
def boxAction (lts : LTS State Label) (p : Label → Prop) (φ : Set State) : Set State :=
  {s | ∀ a s', p a → lts.Tr s a s' → s' ∈ φ}

/-- Action-predicate diamond modality `⟨p⟩ φ`: some transition whose label satisfies `p` leads
into `φ`. -/
def diamondAction (lts : LTS State Label) (p : Label → Prop) (φ : Set State) : Set State :=
  {s | ∃ a s', p a ∧ lts.Tr s a s' ∧ s' ∈ φ}

/-- Single-label box modality `[a] φ`. -/
def boxLabel (lts : LTS State Label) (a : Label) (φ : Set State) : Set State :=
  {s | ∀ s', lts.Tr s a s' → s' ∈ φ}

/-- Single-label diamond modality `⟨a⟩ φ`. -/
def diamondLabel (lts : LTS State Label) (a : Label) (φ : Set State) : Set State :=
  {s | ∃ s', lts.Tr s a s' ∧ s' ∈ φ}

/-- Universal one-step box modality `[true] φ`. -/
def boxAny (lts : LTS State Label) (φ : Set State) : Set State :=
  {s | ∀ a s', lts.Tr s a s' → s' ∈ φ}

/-- Existential one-step diamond modality `⟨true⟩ φ`. -/
def diamondAny (lts : LTS State Label) (φ : Set State) : Set State :=
  {s | ∃ a s', lts.Tr s a s' ∧ s' ∈ φ}

/-- Regular invariance modality `[true*] φ`: every state reachable in zero or more steps
satisfies `φ`. -/
def boxStar (lts : LTS State Label) (φ : Set State) : Set State :=
  {s | ∀ μs s', lts.MTr s μs s' → s' ∈ φ}

/-- Regular reachability modality `⟨true*⟩ φ`: some state reachable in zero or more steps
satisfies `φ`. -/
def diamondStar (lts : LTS State Label) (φ : Set State) : Set State :=
  {s | ∃ μs s', lts.MTr s μs s' ∧ s' ∈ φ}

/-- Parameterized least fixed point `μ X(p). F(X)(p)` on the complete lattice `ι → Set State`. -/
def muParam {ι : Type*} (F : (ι → Set State) →o (ι → Set State)) : ι → Set State :=
  OrderHom.lfp F

/-- Parameterized greatest fixed point `ν X(p). F(X)(p)` on the complete lattice `ι → Set State`. -/
def nuParam {ι : Type*} (F : (ι → Set State) →o (ι → Set State)) : ι → Set State :=
  OrderHom.gfp F

/-- Membership characterization for `boxAction`. -/
theorem mem_boxAction_iff {lts : LTS State Label} {p : Label → Prop} {φ : Set State} {s : State} :
    s ∈ boxAction lts p φ ↔ ∀ a s', p a → lts.Tr s a s' → s' ∈ φ := Iff.rfl

/-- Membership characterization for `diamondAction`. -/
theorem mem_diamondAction_iff {lts : LTS State Label} {p : Label → Prop} {φ : Set State}
    {s : State} :
    s ∈ diamondAction lts p φ ↔ ∃ a s', p a ∧ lts.Tr s a s' ∧ s' ∈ φ := Iff.rfl

/-- Membership characterization for `boxLabel`. -/
theorem mem_boxLabel_iff {lts : LTS State Label} {a : Label} {φ : Set State} {s : State} :
    s ∈ boxLabel lts a φ ↔ ∀ s', lts.Tr s a s' → s' ∈ φ := Iff.rfl

/-- Membership characterization for `diamondLabel`. -/
theorem mem_diamondLabel_iff {lts : LTS State Label} {a : Label} {φ : Set State} {s : State} :
    s ∈ diamondLabel lts a φ ↔ ∃ s', lts.Tr s a s' ∧ s' ∈ φ := Iff.rfl

/-- Membership characterization for `boxAny`. -/
theorem mem_boxAny_iff {lts : LTS State Label} {φ : Set State} {s : State} :
    s ∈ boxAny lts φ ↔ ∀ a s', lts.Tr s a s' → s' ∈ φ := Iff.rfl

/-- Membership characterization for `diamondAny`. -/
theorem mem_diamondAny_iff {lts : LTS State Label} {φ : Set State} {s : State} :
    s ∈ diamondAny lts φ ↔ ∃ a s', lts.Tr s a s' ∧ s' ∈ φ := Iff.rfl

/-- Membership characterization for `boxStar`. -/
theorem mem_boxStar_iff {lts : LTS State Label} {φ : Set State} {s : State} :
    s ∈ boxStar lts φ ↔ ∀ μs s', lts.MTr s μs s' → s' ∈ φ := Iff.rfl

/-- Membership characterization for `diamondStar`. -/
theorem mem_diamondStar_iff {lts : LTS State Label} {φ : Set State} {s : State} :
    s ∈ diamondStar lts φ ↔ ∃ μs s', lts.MTr s μs s' ∧ s' ∈ φ := Iff.rfl

/-- Monotonicity of `boxAny`. -/
theorem boxAny_mono (lts : LTS State Label) : Monotone (boxAny lts) :=
  fun _ _ h _ hs a s' htr => h (hs a s' htr)

/-- Monotonicity of `diamondAny`. -/
theorem diamondAny_mono (lts : LTS State Label) : Monotone (diamondAny lts) :=
  fun _ _ h _ ⟨a, s', htr, hs'⟩ => ⟨a, s', htr, h hs'⟩

/-- Monotonicity of `boxLabel`. -/
theorem boxLabel_mono (lts : LTS State Label) (a : Label) : Monotone (boxLabel lts a) :=
  fun _ _ h _ hs s' htr => h (hs s' htr)

/-- Monotonicity of `diamondLabel`. -/
theorem diamondLabel_mono (lts : LTS State Label) (a : Label) : Monotone (diamondLabel lts a) :=
  fun _ _ h _ ⟨s', htr, hs'⟩ => ⟨s', htr, h hs'⟩

/-- Monotonicity of `boxStar`. -/
theorem boxStar_mono (lts : LTS State Label) : Monotone (boxStar lts) :=
  fun _ _ h _ hs μs s' hmtr => h (hs μs s' hmtr)

/-- Monotonicity of `diamondStar`. -/
theorem diamondStar_mono (lts : LTS State Label) : Monotone (diamondStar lts) :=
  fun _ _ h _ ⟨μs, s', hmtr, hs'⟩ => ⟨μs, s', hmtr, h hs'⟩

/-- The monotone operator `X ↦ φ ∩ [true] X` whose greatest fixed point is `[true*] φ`. -/
def boxStarOp (lts : LTS State Label) (φ : Set State) : Set State →o Set State where
  toFun X := φ ∩ boxAny lts X
  monotone' _ _ h := Set.inter_subset_inter_right φ (boxAny_mono lts h)

/-- The monotone operator `X ↦ φ ∪ ⟨true⟩ X` whose least fixed point is `⟨true*⟩ φ`. -/
def diamondStarOp (lts : LTS State Label) (φ : Set State) : Set State →o Set State where
  toFun X := φ ∪ diamondAny lts X
  monotone' _ _ h := Set.union_subset_union_right φ (diamondAny_mono lts h)

/-- The regular invariance modality `[true*] φ` equals the greatest fixed point
`ν X. φ ∧ [true] X`. -/
theorem boxStar_eq_gfp (lts : LTS State Label) (φ : Set State) :
    boxStar lts φ = OrderHom.gfp (boxStarOp lts φ) := by
  apply le_antisymm
  · apply OrderHom.le_gfp
    intro s hs
    refine ⟨hs [] s LTS.MTr.refl, fun a s' htr μs s'' hmtr => ?_⟩
    exact hs (a :: μs) s'' (LTS.MTr.stepL htr hmtr)
  · intro s hs μs s' hmtr
    induction hmtr with
    | refl =>
      have hfix : OrderHom.gfp (boxStarOp lts φ) =
          boxStarOp lts φ (OrderHom.gfp (boxStarOp lts φ)) :=
        (OrderHom.map_gfp (boxStarOp lts φ)).symm
      rw [hfix] at hs
      exact hs.1
    | stepL htr _ ih =>
      have hfix : OrderHom.gfp (boxStarOp lts φ) =
          boxStarOp lts φ (OrderHom.gfp (boxStarOp lts φ)) :=
        (OrderHom.map_gfp (boxStarOp lts φ)).symm
      rw [hfix] at hs
      exact ih (hs.2 _ _ htr)

/-- The regular reachability modality `⟨true*⟩ φ` equals the least fixed point
`μ X. φ ∨ ⟨true⟩ X`. -/
theorem diamondStar_eq_lfp (lts : LTS State Label) (φ : Set State) :
    diamondStar lts φ = OrderHom.lfp (diamondStarOp lts φ) := by
  apply le_antisymm
  · intro s ⟨μs, s', hmtr, hs'⟩
    induction hmtr with
    | refl =>
      have hfix : diamondStarOp lts φ (OrderHom.lfp (diamondStarOp lts φ)) =
          OrderHom.lfp (diamondStarOp lts φ) := OrderHom.map_lfp _
      rw [← hfix]
      exact Or.inl hs'
    | stepL htr _ ih =>
      have hfix : diamondStarOp lts φ (OrderHom.lfp (diamondStarOp lts φ)) =
          OrderHom.lfp (diamondStarOp lts φ) := OrderHom.map_lfp _
      rw [← hfix]
      exact Or.inr ⟨_, _, htr, ih hs'⟩
  · apply OrderHom.lfp_le
    intro s hs
    rcases hs with hφ | ⟨a, s', htr, μs, s'', hmtr, hs''⟩
    · exact ⟨[], s, LTS.MTr.refl, hφ⟩
    · exact ⟨a :: μs, s'', LTS.MTr.stepL htr hmtr, hs''⟩

/-- Fixed-point unfolding law for `muParam`. -/
theorem muParam_unfold {ι : Type*} (F : (ι → Set State) →o (ι → Set State)) :
    F (muParam F) = muParam F :=
  OrderHom.map_lfp F

/-- Least-fixed-point induction principle for `muParam`. -/
theorem muParam_le {ι : Type*} (F : (ι → Set State) →o (ι → Set State))
    {X : ι → Set State} (h : F X ≤ X) : muParam F ≤ X :=
  OrderHom.lfp_le F h

/-- Unfolding introduction for `muParam`: any element of `F (muParam F) i` belongs to
`muParam F i`. -/
theorem mem_muParam_of_map {ι : Type*} (F : (ι → Set State) →o (ι → Set State))
    {i : ι} {s : State} (h : s ∈ F (muParam F) i) : s ∈ muParam F i := by
  rwa [muParam_unfold] at h

/-- Lifting a multistep transition across a strong bisimulation (left to right). -/
theorem bisim_follow_mTr_fst {State₁ State₂ : Type*}
    {lts₁ : LTS State₁ Label} {lts₂ : LTS State₂ Label}
    {r : State₁ → State₂ → Prop} (hb : LTS.IsBisimulation lts₁ lts₂ r)
    {s₁ s₁' : State₁} {s₂ : State₂} {μs : List Label}
    (hr : r s₁ s₂) (hmtr : lts₁.MTr s₁ μs s₁') :
    ∃ s₂', lts₂.MTr s₂ μs s₂' ∧ r s₁' s₂' := by
  induction hmtr generalizing s₂ with
  | refl => exact ⟨s₂, LTS.MTr.refl, hr⟩
  | stepL htr _ ih =>
    obtain ⟨s₂Mid, htr₂, hrMid⟩ := hb.follow_fst hr htr
    obtain ⟨s₂', hmtr₂, hr'⟩ := ih hrMid
    exact ⟨s₂', LTS.MTr.stepL htr₂ hmtr₂, hr'⟩

/-- Lifting a multistep transition across a strong bisimulation (right to left). -/
theorem bisim_follow_mTr_snd {State₁ State₂ : Type*}
    {lts₁ : LTS State₁ Label} {lts₂ : LTS State₂ Label}
    {r : State₁ → State₂ → Prop} (hb : LTS.IsBisimulation lts₁ lts₂ r)
    {s₁ : State₁} {s₂ s₂' : State₂} {μs : List Label}
    (hr : r s₁ s₂) (hmtr : lts₂.MTr s₂ μs s₂') :
    ∃ s₁', lts₁.MTr s₁ μs s₁' ∧ r s₁' s₂' := by
  induction hmtr generalizing s₁ with
  | refl => exact ⟨s₁, LTS.MTr.refl, hr⟩
  | stepL htr _ ih =>
    obtain ⟨s₁Mid, htr₁, hrMid⟩ := hb.follow_snd hr htr
    obtain ⟨s₁', hmtr₁, hr'⟩ := ih hrMid
    exact ⟨s₁', LTS.MTr.stepL htr₁ hmtr₁, hr'⟩

/-- Strong bisimulation invariance of `[true*]` for bisimulation-respecting state predicates. -/
theorem boxStar_bisim_iff {State₁ State₂ : Type*}
    {lts₁ : LTS State₁ Label} {lts₂ : LTS State₂ Label}
    {r : State₁ → State₂ → Prop} (hb : LTS.IsBisimulation lts₁ lts₂ r)
    {φ₁ : Set State₁} {φ₂ : Set State₂}
    (hφ : ∀ s₁ s₂, r s₁ s₂ → (s₁ ∈ φ₁ ↔ s₂ ∈ φ₂))
    {s₁ : State₁} {s₂ : State₂} (hr : r s₁ s₂) :
    s₁ ∈ boxStar lts₁ φ₁ ↔ s₂ ∈ boxStar lts₂ φ₂ := by
  constructor
  · intro h μs s₂' hmtr₂
    obtain ⟨s₁', hmtr₁, hr'⟩ := bisim_follow_mTr_snd hb hr hmtr₂
    exact (hφ s₁' s₂' hr').mp (h μs s₁' hmtr₁)
  · intro h μs s₁' hmtr₁
    obtain ⟨s₂', hmtr₂, hr'⟩ := bisim_follow_mTr_fst hb hr hmtr₁
    exact (hφ s₁' s₂' hr').mpr (h μs s₂' hmtr₂)

/-- Strong bisimulation invariance of `⟨true*⟩` for bisimulation-respecting state predicates. -/
theorem diamondStar_bisim_iff {State₁ State₂ : Type*}
    {lts₁ : LTS State₁ Label} {lts₂ : LTS State₂ Label}
    {r : State₁ → State₂ → Prop} (hb : LTS.IsBisimulation lts₁ lts₂ r)
    {φ₁ : Set State₁} {φ₂ : Set State₂}
    (hφ : ∀ s₁ s₂, r s₁ s₂ → (s₁ ∈ φ₁ ↔ s₂ ∈ φ₂))
    {s₁ : State₁} {s₂ : State₂} (hr : r s₁ s₂) :
    s₁ ∈ diamondStar lts₁ φ₁ ↔ s₂ ∈ diamondStar lts₂ φ₂ := by
  constructor
  · rintro ⟨μs, s₁', hmtr₁, hs₁'⟩
    obtain ⟨s₂', hmtr₂, hr'⟩ := bisim_follow_mTr_fst hb hr hmtr₁
    exact ⟨μs, s₂', hmtr₂, (hφ s₁' s₂' hr').mp hs₁'⟩
  · rintro ⟨μs, s₂', hmtr₂, hs₂'⟩
    obtain ⟨s₁', hmtr₁, hr'⟩ := bisim_follow_mTr_snd hb hr hmtr₂
    exact ⟨μs, s₁', hmtr₁, (hφ s₁' s₂' hr').mpr hs₂'⟩

end ModalOperators

end Papers.arxiv_2403_18916
