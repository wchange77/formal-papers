module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Derrick, Simon Doherty, Brijesh
   Dongol, Gerhard Schellhorn, Heike Wehrheim, "On Strong Observational Refinement and Forward
   Simulation", arXiv:2107.14509, https://arxiv.org/abs/2107.14509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# Finite and Infinite Traces

Finite and infinite action traces (`Trace α`), built from `List α` and `Cslib.ωSequence α`,
together with indexing, finite prefixes, the prefix order `⊑` (`Trace.IsPrefix`), and
alphabet projection (`Trace.filterMap`) for `arXiv:2107.14509`, Section 3.

## Main definitions

- `Trace α`: finite (`Trace.fin`) or infinite (`Trace.inf`) sequences of actions.
- `Trace.get?`, `Trace.take`: action lookup and finite prefixes.
- `Trace.IsPrefix`, `Trace.ProperPrefix`: prefix and proper-prefix relations `σ ⊑ τ`, `σ ⊏ τ`.
- `Trace.filterMap`: maximal subsequence projection `τ | Γ` for both finite and infinite traces.

## Main results

- `Trace.ext_get?`, `Trace.ext_fin_prefix`: extensionality by positions and by finite prefixes.
- `Trace.isPrefix_fin_filterMap_iff`: finite prefixes of `t.filterMap f` are prefixes of
  filtered finite prefixes of `t`.
- `Trace.filterMap_filterMap`: composition law for projections on finite and infinite traces.
-/

public section

namespace Papers.arxiv_2107_14509

open Cslib

universe u v w

/-- A finite or infinite trace over an alphabet `α`, combining `List α` and
`Cslib.ωSequence α`. -/
inductive Trace (α : Type u) where
  /-- A finite trace `σ ∈ α*`. -/
  | fin (σ : List α)
  /-- An infinite trace `τ ∈ α^ω`. -/
  | inf (τ : ωSequence α)

namespace Trace

variable {α : Type u} {β : Type v} {γ : Type w}

/-- The `n`-th action of a trace (0-indexed), returning `none` past the end of a finite trace. -/
def get? : Trace α → ℕ → Option α
  | .fin σ, n => σ[n]?
  | .inf τ, n => some (τ n)

/-- Lookup on a finite trace agrees with `List` indexing. -/
@[simp]
theorem get?_fin (σ : List α) (n : ℕ) : (Trace.fin σ).get? n = σ[n]? := by rfl

/-- Lookup on an infinite trace returns `some (τ n)`. -/
@[simp]
theorem get?_inf (τ : ωSequence α) (n : ℕ) : (Trace.inf τ).get? n = some (τ n) := by rfl

/-- The finite prefix of length at most `n` of a trace (`τ | n`). -/
def take (n : ℕ) : Trace α → List α
  | .fin σ => σ.take n
  | .inf τ => τ.take n

/-- Prefix of a finite trace is `List.take`. -/
@[simp]
theorem take_fin (n : ℕ) (σ : List α) : (Trace.fin σ).take n = σ.take n := by rfl

/-- Prefix of an infinite trace is `ωSequence.take`. -/
@[simp]
theorem take_inf (n : ℕ) (τ : ωSequence α) : (Trace.inf τ).take n = τ.take n := by rfl

/-- Two traces with the same action at every position are equal. -/
theorem ext_get? {t₁ t₂ : Trace α} (h : ∀ n, t₁.get? n = t₂.get? n) : t₁ = t₂ := by
  cases t₁ with
  | fin σ₁ =>
    cases t₂ with
    | fin σ₂ =>
      congr 1
      exact List.ext_getElem? h
    | inf τ₂ =>
      have hlen := h σ₁.length
      simp at hlen
  | inf τ₁ =>
    cases t₂ with
    | fin σ₂ =>
      have hlen := h σ₂.length
      simp at hlen
    | inf τ₂ =>
      congr 1
      ext n
      have hn := h n
      simpa using hn

/-- The prefix relation `t₁ ⊑ t₂` on finite and infinite traces. -/
def IsPrefix : Trace α → Trace α → Prop
  | .fin σ₁, .fin σ₂ => σ₁ <+: σ₂
  | .fin σ, .inf τ => τ.take σ.length = σ
  | .inf _, .fin _ => False
  | .inf τ₁, .inf τ₂ => τ₁ = τ₂

/-- Prefix between two finite traces is `List.IsPrefix`. -/
@[simp]
theorem isPrefix_fin_fin (σ₁ σ₂ : List α) :
    (Trace.fin σ₁).IsPrefix (.fin σ₂) ↔ σ₁ <+: σ₂ := by rfl

/-- A finite trace `σ` is a prefix of an infinite trace `τ` iff `τ.take σ.length = σ`. -/
@[simp]
theorem isPrefix_fin_inf (σ : List α) (τ : ωSequence α) :
    (Trace.fin σ).IsPrefix (.inf τ) ↔ τ.take σ.length = σ := by rfl

/-- An infinite trace is never a prefix of a finite trace. -/
@[simp]
theorem isPrefix_inf_fin (τ : ωSequence α) (σ : List α) :
    (Trace.inf τ).IsPrefix (.fin σ) ↔ False := by rfl

/-- An infinite trace is a prefix of an infinite trace iff they are equal. -/
@[simp]
theorem isPrefix_inf_inf (τ₁ τ₂ : ωSequence α) :
    (Trace.inf τ₁).IsPrefix (.inf τ₂) ↔ τ₁ = τ₂ := by rfl

/-- Proper prefix relation `t₁ ⊏ t₂`. -/
def ProperPrefix (t₁ t₂ : Trace α) : Prop :=
  t₁.IsPrefix t₂ ∧ t₁ ≠ t₂

/-- Characterization of `ProperPrefix`. -/
theorem properPrefix_iff {t₁ t₂ : Trace α} :
    t₁.ProperPrefix t₂ ↔ t₁.IsPrefix t₂ ∧ t₁ ≠ t₂ := by rfl

/-- Position-wise characterization of `Trace.IsPrefix`. -/
theorem isPrefix_iff_get? {t₁ t₂ : Trace α} :
    t₁.IsPrefix t₂ ↔ ∀ n a, t₁.get? n = some a → t₂.get? n = some a := by
  cases t₁ with
  | fin σ₁ =>
    cases t₂ with
    | fin σ₂ =>
      simp only [isPrefix_fin_fin, get?_fin]
      constructor
      · rintro ⟨r, rfl⟩ n a hn
        have hlt : n < σ₁.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hn
          cases hn
        have hlt' : n < (σ₁ ++ r).length := by
          rw [List.length_append]
          exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
        rw [List.getElem?_eq_getElem hlt] at hn
        rw [List.getElem?_eq_getElem hlt', List.getElem_append_left hlt]
        exact hn
      · intro h
        have hlen : σ₁.length ≤ σ₂.length := by
          by_contra hgt
          have hlt : σ₂.length < σ₁.length := Nat.lt_of_not_ge hgt
          have h1 := h σ₂.length σ₁[σ₂.length] (List.getElem?_eq_getElem hlt)
          rw [List.getElem?_eq_none (Nat.le_refl _)] at h1
          cases h1
        refine ⟨σ₂.drop σ₁.length, ?_⟩
        apply List.ext_getElem?
        intro n
        by_cases hn : n < σ₁.length
        · rw [List.getElem?_append_left hn]
          have h1 := h n σ₁[n] (List.getElem?_eq_getElem hn)
          rw [List.getElem?_eq_getElem hn]
          exact h1.symm
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hn), List.getElem?_drop,
            Nat.add_sub_of_le (Nat.le_of_not_lt hn)]
    | inf τ₂ =>
      simp only [isPrefix_fin_inf, get?_fin, get?_inf]
      constructor
      · intro h n a hn
        have hlt : n < σ₁.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hn
          cases hn
        rw [← h] at hn
        rw [ωSequence.getElem?_take hlt] at hn
        exact hn
      · intro h
        apply List.ext_getElem (by simp)
        intro n hn₁ hn₂
        rw [ωSequence.take_get n σ₁.length τ₂ hn₁]
        have h1 := h n σ₁[n] (List.getElem?_eq_getElem hn₂)
        exact Option.some.inj h1
  | inf τ₁ =>
    cases t₂ with
    | fin σ₂ =>
      simp only [isPrefix_inf_fin, get?_inf, get?_fin, false_iff]
      intro h
      have h1 := h σ₂.length (τ₁ σ₂.length) rfl
      rw [List.getElem?_eq_none (Nat.le_refl _)] at h1
      cases h1
    | inf τ₂ =>
      simp only [isPrefix_inf_inf, get?_inf]
      constructor
      · rintro rfl n a h; exact h
      · intro h
        ext n
        exact Option.some.inj (h n (τ₁ n) rfl).symm

/-- `Trace.IsPrefix` is reflexive. -/
theorem IsPrefix.refl (t : Trace α) : t.IsPrefix t :=
  isPrefix_iff_get?.mpr fun _ _ h ↦ h

/-- `Trace.IsPrefix` is transitive. -/
theorem IsPrefix.trans {t₁ t₂ t₃ : Trace α}
    (h₁₂ : t₁.IsPrefix t₂) (h₂₃ : t₂.IsPrefix t₃) : t₁.IsPrefix t₃ :=
  isPrefix_iff_get?.mpr fun n a h ↦
    isPrefix_iff_get?.mp h₂₃ n a (isPrefix_iff_get?.mp h₁₂ n a h)

/-- `Trace.IsPrefix` is antisymmetric. -/
theorem IsPrefix.antisymm {t₁ t₂ : Trace α}
    (h₁₂ : t₁.IsPrefix t₂) (h₂₁ : t₂.IsPrefix t₁) : t₁ = t₂ := by
  apply ext_get?
  intro n
  cases h1 : t₁.get? n with
  | none =>
    cases h2 : t₂.get? n with
    | none => rfl
    | some a =>
      have := isPrefix_iff_get?.mp h₂₁ n a h2
      rw [h1] at this
      cases this
  | some a =>
    exact (isPrefix_iff_get?.mp h₁₂ n a h1).symm

/-- `t.take n` is always a finite prefix of `t`. -/
theorem isPrefix_take (t : Trace α) (n : ℕ) : (Trace.fin (t.take n)).IsPrefix t := by
  cases t with
  | fin σ => exact List.take_prefix n σ
  | inf τ => simp [take_inf]

/-- Two traces with the same finite prefixes are equal. -/
theorem ext_fin_prefix {t₁ t₂ : Trace α}
    (h : ∀ σ : List α, (Trace.fin σ).IsPrefix t₁ ↔ (Trace.fin σ).IsPrefix t₂) : t₁ = t₂ := by
  apply ext_get?
  intro n
  cases h1 : t₁.get? n with
  | some a =>
    have hp : (Trace.fin (t₁.take (n + 1))).IsPrefix t₂ := (h _).mp (isPrefix_take t₁ (n + 1))
    have hg : (Trace.fin (t₁.take (n + 1))).get? n = some a := by
      cases t₁ with
      | fin σ =>
        simp only [get?_fin] at h1
        simp only [take_fin, get?_fin, List.getElem?_take_of_lt (Nat.lt_succ_self n)]
        exact h1
      | inf τ =>
        simp only [get?_inf] at h1
        simp only [take_inf, get?_fin, ωSequence.getElem?_take (Nat.lt_succ_self n)]
        exact h1
    exact (isPrefix_iff_get?.mp hp n a hg).symm
  | none =>
    cases h2 : t₂.get? n with
    | none => rfl
    | some a =>
      have hp : (Trace.fin (t₂.take (n + 1))).IsPrefix t₁ := (h _).mpr (isPrefix_take t₂ (n + 1))
      have hg : (Trace.fin (t₂.take (n + 1))).get? n = some a := by
        cases t₂ with
        | fin σ =>
          simp only [get?_fin] at h2
          simp only [take_fin, get?_fin, List.getElem?_take_of_lt (Nat.lt_succ_self n)]
          exact h2
        | inf τ =>
          simp only [get?_inf] at h2
          simp only [take_inf, get?_fin, ωSequence.getElem?_take (Nat.lt_succ_self n)]
          exact h2
      have hcontra := isPrefix_iff_get?.mp hp n a hg
      rw [h1] at hcontra
      cases hcontra

/-- Position-wise characterization of a finite prefix of an infinite trace. -/
theorem isPrefix_fin_inf_iff_forall {σ : List α} {τ : ωSequence α} :
    (Trace.fin σ).IsPrefix (.inf τ) ↔ ∀ i (hi : i < σ.length), τ i = σ[i] := by
  rw [isPrefix_iff_get?]
  constructor
  · intro h i hi
    exact Option.some.inj (h i σ[i] (List.getElem?_eq_getElem hi))
  · intro h n a hn
    rw [get?_fin] at hn
    have hlt : n < σ.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hn
      cases hn
    rw [List.getElem?_eq_getElem hlt] at hn
    injection hn with ha
    simpa [ha] using h n hlt

/-- Extending a finite prefix of an infinite trace by one element. -/
theorem isPrefix_fin_inf_append_iff {σ : List α} {a : α} {τ : ωSequence α} :
    (Trace.fin (σ ++ [a])).IsPrefix (.inf τ) ↔
      (Trace.fin σ).IsPrefix (.inf τ) ∧ τ σ.length = a := by
  simp only [isPrefix_fin_inf, List.length_append, List.length_singleton, ωSequence.take_succ']
  constructor
  · intro h
    have hlen : (τ.take σ.length).length = σ.length := ωSequence.length_take _ _
    have h1 : τ.take σ.length = σ := by
      have htake := congrArg (List.take σ.length) h
      simpa [List.take_append_of_le_length, hlen] using htake
    have h2 : [τ σ.length] = [a] := by
      rw [h1] at h
      exact List.append_cancel_left h
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- Two finite prefixes of the same infinite trace are comparable by length. -/
theorem isPrefix_of_length_le_of_inf {σ₁ σ₂ : List α} {τ : ωSequence α}
    (h₁ : (Trace.fin σ₁).IsPrefix (.inf τ))
    (h₂ : (Trace.fin σ₂).IsPrefix (.inf τ))
    (hlen : σ₁.length ≤ σ₂.length) : σ₁ <+: σ₂ := by
  rw [isPrefix_fin_inf] at h₁ h₂
  rw [← h₁, ← h₂]
  exact ωSequence.take_prefix_take_left _ _ τ hlen

/-- `List.filterMap` preserves `List.IsPrefix`. -/
theorem filterMap_prefix_of_prefix {f : α → Option β} {σ₁ σ₂ : List α}
    (h : σ₁ <+: σ₂) : σ₁.filterMap f <+: σ₂.filterMap f := by
  rcases h with ⟨r, rfl⟩
  rw [List.filterMap_append]
  exact List.prefix_append _ _

/-- `List.filterMap` preserves `List.take` prefix ordering on an `ωSequence`. -/
private theorem filterMap_take_prefix (f : α → Option β) (τ : ωSequence α)
    {m n : ℕ} (hmn : m ≤ n) :
    (τ.take m).filterMap f <+: (τ.take n).filterMap f :=
  filterMap_prefix_of_prefix (ωSequence.take_prefix_take_left m n τ hmn)

/-- If the filtered lengths of prefixes of `τ` are bounded, they attain a maximum. -/
private theorem exists_max_filterMap_len (f : α → Option β) (τ : ωSequence α)
    (hbdd : ¬ ∀ i, ∃ n, i < ((τ.take n).filterMap f).length) :
    ∃ N, ∀ n, ((τ.take n).filterMap f).length ≤ ((τ.take N).filterMap f).length := by
  classical
  have hnot : ∃ i, ∀ n, ((τ.take n).filterMap f).length ≤ i := by
    push Not at hbdd
    exact hbdd
  obtain ⟨B, hB⟩ := hnot
  have hex : ∃ m, ∀ n, ((τ.take n).filterMap f).length ≤ m := ⟨B, hB⟩
  have hM : ∀ n, ((τ.take n).filterMap f).length ≤ Nat.find hex := Nat.find_spec hex
  cases hM0 : Nat.find hex with
  | zero =>
    refine ⟨0, fun n ↦ ?_⟩
    have h1 := hM n
    omega
  | succ k =>
    have hlt : ¬ ∀ n, ((τ.take n).filterMap f).length ≤ k :=
      Nat.find_min hex (by omega)
    push Not at hlt
    obtain ⟨N, hN⟩ := hlt
    refine ⟨N, fun n ↦ ?_⟩
    have h1 := hM n
    omega

/-- Helper: `i`-th element of the infinite filtered trace when filtered lengths are unbounded. -/
private noncomputable def infFilterElem (f : α → Option β) (τ : ωSequence α)
    (hunb : ∀ i, ∃ n, i < ((τ.take n).filterMap f).length) (i : ℕ) : β := by
  classical
  exact ((τ.take (Nat.find (hunb i))).filterMap f)[i]'(Nat.find_spec (hunb i))

/-- Value of `infFilterElem` agrees with any sufficiently long finite prefix. -/
private theorem infFilterElem_eq_getElem (f : α → Option β) (τ : ωSequence α)
    (hunb : ∀ i, ∃ n, i < ((τ.take n).filterMap f).length)
    {i n : ℕ} (hn : i < ((τ.take n).filterMap f).length) :
    infFilterElem f τ hunb i = ((τ.take n).filterMap f)[i]'hn := by
  classical
  dsimp only [infFilterElem]
  set k := Nat.find (hunb i)
  have hk : i < ((τ.take k).filterMap f).length := Nat.find_spec (hunb i)
  rcases Nat.le_total k n with hkn | hnk
  · rcases filterMap_take_prefix f τ hkn with ⟨r, hr⟩
    have hlen' : i < ((τ.take k).filterMap f ++ r).length := by
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
    have hget : ((τ.take k).filterMap f)[i]'hk = ((τ.take k).filterMap f ++ r)[i]'hlen' :=
      (List.getElem_append_left hk).symm
    simpa [hr] using hget
  · rcases filterMap_take_prefix f τ hnk with ⟨r, hr⟩
    have hlen' : i < ((τ.take n).filterMap f ++ r).length := by
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _)
    have hget : ((τ.take n).filterMap f)[i]'hn = ((τ.take n).filterMap f ++ r)[i]'hlen' :=
      (List.getElem_append_left hn).symm
    exact (by simpa [hr] using hget : ((τ.take n).filterMap f)[i]'hn = _).symm

/-- Projection (partial map / filtering) on finite and infinite traces (`τ | Γ`).
If an infinite trace has infinitely many kept actions, the projection is infinite; if only
finitely many actions are kept, the projection is finite. -/
noncomputable def filterMap (f : α → Option β) : Trace α → Trace β
  | .fin σ => .fin (σ.filterMap f)
  | .inf τ => by
    classical
    exact if h : ∀ i, ∃ n, i < ((τ.take n).filterMap f).length then
      .inf ⟨infFilterElem f τ h⟩
    else
      .fin ((τ.take (Nat.find (exists_max_filterMap_len f τ h))).filterMap f)

/-- Projection on a finite trace is `List.filterMap`. -/
@[simp]
theorem filterMap_fin (f : α → Option β) (σ : List α) :
    (Trace.fin σ).filterMap f = Trace.fin (σ.filterMap f) := by rfl

/-- A finite list `ρ` is a prefix of `t.filterMap f` iff `ρ` is a prefix of `σ.filterMap f`
for some finite prefix `σ` of `t`. -/
theorem isPrefix_fin_filterMap_iff (f : α → Option β) (t : Trace α) (ρ : List β) :
    (Trace.fin ρ).IsPrefix (t.filterMap f) ↔
      ∃ σ : List α, (Trace.fin σ).IsPrefix t ∧ ρ <+: σ.filterMap f := by
  cases t with
  | fin σ₀ =>
    simp only [filterMap_fin, isPrefix_fin_fin]
    constructor
    · intro h
      exact ⟨σ₀, List.prefix_refl σ₀, h⟩
    · rintro ⟨σ, hσ, hρ⟩
      exact hρ.trans (filterMap_prefix_of_prefix hσ)
  | inf τ =>
    classical
    by_cases hunb : ∀ i, ∃ n, i < ((τ.take n).filterMap f).length
    · have hfm : (Trace.inf τ).filterMap f = .inf ⟨infFilterElem f τ hunb⟩ := by
        simp [filterMap, hunb]
      rw [hfm]
      constructor
      · intro hρ
        obtain ⟨n, hn⟩ := hunb ρ.length
        refine ⟨τ.take n, by simp, ?_⟩
        rw [isPrefix_fin_inf_iff_forall] at hρ
        have hle : ρ.length ≤ ((τ.take n).filterMap f).length := Nat.le_of_lt hn
        have htake : ((τ.take n).filterMap f).take ρ.length = ρ := by
          apply List.ext_getElem (by simp [hle])
          intro i hi₁ hi₂
          rw [List.getElem_take]
          have hi' : i < ((τ.take n).filterMap f).length := Nat.lt_of_lt_of_le hi₂ hle
          rw [← infFilterElem_eq_getElem f τ hunb hi']
          exact hρ i hi₂
        rw [← htake]
        exact List.take_prefix _ _
      · rintro ⟨σ, hσ, hρ⟩
        rw [isPrefix_fin_inf] at hσ
        rw [← hσ] at hρ
        rw [isPrefix_fin_inf_iff_forall]
        intro i hi
        have hi' : i < ((τ.take σ.length).filterMap f).length :=
          Nat.lt_of_lt_of_le hi hρ.length_le
        change infFilterElem f τ hunb i = ρ[i]
        rw [infFilterElem_eq_getElem f τ hunb hi']
        rcases hρ with ⟨r, hr⟩
        have hlen' : i < (ρ ++ r).length := by
          rw [List.length_append]
          exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
        have hget : ρ[i]'hi = (ρ ++ r)[i]'hlen' := (List.getElem_append_left hi).symm
        simpa [hr] using hget.symm
    · set N := Nat.find (exists_max_filterMap_len f τ hunb)
      have hN : ∀ n, ((τ.take n).filterMap f).length ≤ ((τ.take N).filterMap f).length :=
        Nat.find_spec (exists_max_filterMap_len f τ hunb)
      have hfm : (Trace.inf τ).filterMap f = .fin ((τ.take N).filterMap f) := by
        simp [filterMap, hunb, N]
      rw [hfm, isPrefix_fin_fin]
      constructor
      · intro hρ
        exact ⟨τ.take N, by simp, hρ⟩
      · rintro ⟨σ, hσ, hρ⟩
        rw [isPrefix_fin_inf] at hσ
        rw [← hσ] at hρ
        rcases Nat.le_total σ.length N with hle | hge
        · exact hρ.trans (filterMap_take_prefix f τ hle)
        · have hpref := filterMap_take_prefix f τ hge
          have heq : (τ.take N).filterMap f = (τ.take σ.length).filterMap f := by
            rcases hpref with ⟨r, hr⟩
            have hlen := hN σ.length
            rw [← hr, List.length_append] at hlen
            have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            simpa [hr0] using hr
          rwa [heq]

/-- `Trace.filterMap` is monotone with respect to `Trace.IsPrefix`. -/
theorem filterMap_mono (f : α → Option β) {t₁ t₂ : Trace α} (h : t₁.IsPrefix t₂) :
    (t₁.filterMap f).IsPrefix (t₂.filterMap f) := by
  have hpref : ∀ ρ : List β,
      (Trace.fin ρ).IsPrefix (t₁.filterMap f) → (Trace.fin ρ).IsPrefix (t₂.filterMap f) := by
    intro ρ hρ
    rw [isPrefix_fin_filterMap_iff] at hρ ⊢
    obtain ⟨σ, hσ, hρσ⟩ := hρ
    exact ⟨σ, hσ.trans h, hρσ⟩
  rw [isPrefix_iff_get?]
  intro n b hb
  have h1 : (Trace.fin ((t₁.filterMap f).take (n + 1))).IsPrefix (t₂.filterMap f) :=
    hpref _ (isPrefix_take _ _)
  have hg : (Trace.fin ((t₁.filterMap f).take (n + 1))).get? n = some b := by
    cases hfm : t₁.filterMap f with
    | fin σ =>
      rw [hfm] at hb
      simp only [take_fin, get?_fin, List.getElem?_take_of_lt (Nat.lt_succ_self n)]
      exact hb
    | inf τ =>
      rw [hfm] at hb
      simp only [take_inf, get?_fin, ωSequence.getElem?_take (Nat.lt_succ_self n)]
      exact hb
  exact isPrefix_iff_get?.mp h1 n b hg

/-- Composition law for `Trace.filterMap` on finite and infinite traces. -/
theorem filterMap_filterMap (f : α → Option β) (g : β → Option γ) (t : Trace α) :
    (t.filterMap f).filterMap g = t.filterMap (fun a ↦ (f a).bind g) := by
  apply ext_fin_prefix
  intro ρ
  simp only [isPrefix_fin_filterMap_iff]
  constructor
  · rintro ⟨σ₂, ⟨σ₁, hσ₁, hσ₂⟩, hρ⟩
    refine ⟨σ₁, hσ₁, ?_⟩
    rw [← List.filterMap_filterMap]
    exact hρ.trans (filterMap_prefix_of_prefix hσ₂)
  · rintro ⟨σ₁, hσ₁, hρ⟩
    refine ⟨σ₁.filterMap f, ⟨σ₁, hσ₁, List.prefix_refl _⟩, ?_⟩
    rwa [List.filterMap_filterMap]

/-- If `g n` is a prefix chain converging to `τ₂` whose projections agree with the projections of
`τ₁.take n`, then the infinite projections of `τ₂` and `τ₁` are equal. -/
theorem filterMap_inf_eq_of_prefix_chain {g : ℕ → List β} {τ₁ : ωSequence α} {τ₂ : ωSequence β}
    {p₁ : α → Option γ} {p₂ : β → Option γ}
    (hpref : ∀ n, (Trace.fin (g n)).IsPrefix (.inf τ₂))
    (hunb : ∀ k, ∃ n, k ≤ (g n).length)
    (heq : ∀ n, (g n).filterMap p₂ = (τ₁.take n).filterMap p₁) :
    (Trace.inf τ₂).filterMap p₂ = (Trace.inf τ₁).filterMap p₁ := by
  apply ext_fin_prefix
  intro ρ
  simp only [isPrefix_fin_filterMap_iff]
  constructor
  · rintro ⟨σ₂, hσ₂, hρ⟩
    obtain ⟨n, hn⟩ := hunb σ₂.length
    have hle : σ₂ <+: g n := isPrefix_of_length_le_of_inf hσ₂ (hpref n) hn
    refine ⟨τ₁.take n, by simp, ?_⟩
    rw [← heq n]
    exact hρ.trans (filterMap_prefix_of_prefix hle)
  · rintro ⟨σ₁, hσ₁, hρ⟩
    rw [isPrefix_fin_inf] at hσ₁
    refine ⟨g σ₁.length, hpref σ₁.length, ?_⟩
    rw [heq σ₁.length, hσ₁]
    exact hρ

end Trace

end Papers.arxiv_2107_14509
