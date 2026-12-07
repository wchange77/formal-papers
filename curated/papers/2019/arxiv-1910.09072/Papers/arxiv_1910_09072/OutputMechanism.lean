module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.BuchiMuller
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Output Mechanism Equivalence and Continuity of Deterministic ω-SSTs

Formalizes Remark 1 (`remark:output`) of Dave, Dohmen, Krishna, and Trivedi,
*"Regular Model Checking with Regular Relations"* (`arXiv:1910.09072`).

## Main results

* `isNMTDefinable_iff_isAFT12NMTDefinable` (Remark 1, `remark:output`): single append-only
  output variable `OmegaNMT`s have the same expressiveness as Alur–Filiot–Trivedi
  `Ω`-output `AFT12NMT`s.
* `OmegaNMT.continuous_of_isDeterministic`: every deterministic Definition-3 `OmegaNMT`
  (single append-only output variable `f`) computes a prefix-continuous function.
* `exists_omegaDMSOT_not_def3_dmt`: `infManyTrueRel` is definable by a 1-copy `ω-DMSOT`
  and by a functional Definition-3 `OmegaNMT`, but not by any Definition-3 deterministic
  `OmegaNMT`.
-/

public section

namespace Papers.arxiv_1910_09072

open Cslib Cslib.ωSequence Filter

section RemarkOutputMechanism

universe u

private def liftOptionUpdate {X B : Type u} (u : VarUpdate X B) : VarUpdate (Option X) B
  | none => [Sum.inl none]
  | some x => (u x).map (Sum.map some id)

private theorem liftOptionUpdate_copyless {X B : Type u} {u : VarUpdate X B}
    (hu : u.IsCopyless) :
    (liftOptionUpdate u).IsCopyless := by
  intro y₁ y₂ i₁ i₂ x hx₁ hx₂
  simp only [Fin.getElem_fin] at hx₁ hx₂
  cases y₁ with
  | none =>
    have hi₁ : i₁.val = 0 := by
      have := i₁.isLt; simp [liftOptionUpdate] at this; omega
    have hxnone : x = none := by
      have h0 : ([Sum.inl none] : List (Option X ⊕ B))[0] = Sum.inl x := by
        simpa [liftOptionUpdate, hi₁] using hx₁
      exact (Sum.inl.inj h0).symm
    subst hxnone
    cases y₂ with
    | none =>
      have hi₂ : i₂.val = 0 := by
        have := i₂.isLt; simp [liftOptionUpdate] at this; omega
      exact ⟨rfl, hi₁.trans hi₂.symm⟩
    | some z₂ =>
      simp only [liftOptionUpdate, List.getElem_map] at hx₂
      cases h : (u z₂)[i₂.val]'(by simpa [liftOptionUpdate] using i₂.isLt) <;> simp [h] at hx₂
  | some z₁ =>
    simp only [liftOptionUpdate, List.getElem_map] at hx₁
    cases h₁ : (u z₁)[i₁.val]'(by simpa [liftOptionUpdate] using i₁.isLt) with
    | inr b => simp [h₁] at hx₁
    | inl v₁ =>
      simp only [h₁, Sum.map_inl, Sum.inl.injEq] at hx₁
      subst hx₁
      cases y₂ with
      | none =>
        have hi₂ : i₂.val = 0 := by
          have := i₂.isLt; simp [liftOptionUpdate] at this; omega
        simp [liftOptionUpdate, hi₂] at hx₂
      | some z₂ =>
        simp only [liftOptionUpdate, List.getElem_map] at hx₂
        cases h₂ : (u z₂)[i₂.val]'(by simpa [liftOptionUpdate] using i₂.isLt) with
        | inr b => simp [h₂] at hx₂
        | inl v₂ =>
          simp only [h₂, Sum.map_inl, Sum.inl.injEq, Option.some.injEq] at hx₂
          subst v₂
          have hl₁ : i₁.val < (u z₁).length := by simpa [liftOptionUpdate] using i₁.isLt
          have hl₂ : i₂.val < (u z₂).length := by simpa [liftOptionUpdate] using i₂.isLt
          obtain ⟨hz, hi⟩ := hu z₁ z₂ ⟨i₁.val, hl₁⟩ ⟨i₂.val, hl₂⟩ v₁ h₁ h₂
          exact ⟨congrArg some hz, hi⟩

private theorem liftOptionUpdate_appendOnly {X B : Type u} (u : VarUpdate X B) :
    (liftOptionUpdate u).IsAppendOnly none :=
  ⟨[], rfl⟩

private def commitAFTUpdate {X B : Type u} [DecidableEq X]
    (xs : List X) (u : VarUpdate X B) : VarUpdate (Option X) B
  | none => Sum.inl none :: (xs.flatMap fun x => (u x).map (Sum.map some id))
  | some x => if x ∈ xs then [] else (u x).map (Sum.map some id)

private theorem getElem_flatMap_spec {α β : Type*} (f : α → List β) :
    ∀ (l : List α) (i : ℕ) (hi : i < (l.flatMap f).length),
      ∃ (j : Fin l.length) (k : Fin (f l[j]).length),
        (l.flatMap f)[i] = (f l[j])[k] ∧
        i = ((l.take j.val).flatMap f).length + k.val
  | [], i, hi => by simp at hi
  | a :: rest, i, hi => by
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    by_cases hlt : i < (f a).length
    · refine ⟨⟨0, by simp⟩, ⟨i, hlt⟩, ?_, by simp⟩
      simp [List.getElem_append_left hlt]
    · have hi' : i - (f a).length < (rest.flatMap f).length := by omega
      obtain ⟨j, k, hget, hidx⟩ := getElem_flatMap_spec f rest (i - (f a).length) hi'
      refine ⟨j.succ, k, ?_, ?_⟩
      · simpa [List.getElem_append_right (Nat.not_lt.mp hlt)] using hget
      · simp only [Fin.val_succ, List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega

private theorem commitAFTUpdate_copyless {X B : Type u} [DecidableEq X]
    {xs : List X} (hnodup : xs.Nodup) {u : VarUpdate X B} (hu : u.IsCopyless) :
    (commitAFTUpdate xs u).IsCopyless := by
  intro y₁ y₂ i₁ i₂ x hx₁ hx₂
  simp only [Fin.getElem_fin] at hx₁ hx₂
  let g : X → List (Option X ⊕ B) := fun z => (u z).map (Sum.map some id)
  have hmem_g : ∀ (z : X) (k : ℕ) (hk : k < (g z).length) (v : Option X),
      (g z)[k] = Sum.inl v → ∃ w : X, v = some w ∧
        (u z)[k]'(by simpa [g] using hk) = Sum.inl w := by
    intro z k hk v hgk
    simp only [g, List.getElem_map] at hgk
    cases h : (u z)[k]'(by simpa [g] using hk) with
    | inr b => simp [h] at hgk
    | inl w =>
      simp only [h, Sum.map_inl, Sum.inl.injEq] at hgk
      exact ⟨w, hgk.symm, rfl⟩
  cases y₁ with
  | none =>
    cases hi₁ : i₁.val with
    | zero =>
      have hxnone : x = none := by
        have h0 : (commitAFTUpdate xs u none)[0]'(by rw [← hi₁]; exact i₁.isLt) = Sum.inl x := by
          simpa [hi₁] using hx₁
        simpa [commitAFTUpdate] using h0.symm
      subst hxnone
      cases y₂ with
      | none =>
        cases hi₂ : i₂.val with
        | zero => exact ⟨rfl, rfl⟩
        | succ m₂ =>
          have hm₂ : m₂ < (xs.flatMap g).length := by
            have := i₂.isLt
            simp only [commitAFTUpdate, List.length_cons, hi₂, g] at this ⊢; omega
          have h2' : (xs.flatMap g)[m₂] = Sum.inl none := by
            simpa [commitAFTUpdate, hi₂, g] using hx₂
          obtain ⟨j₂, k₂, hget₂, _⟩ := getElem_flatMap_spec g xs m₂ hm₂
          obtain ⟨w, hw, _⟩ := hmem_g xs[j₂] k₂.val k₂.isLt none (hget₂.symm.trans h2')
          simp at hw
      | some z₂ =>
        by_cases hz₂ : z₂ ∈ xs
        · have := i₂.isLt; simp [commitAFTUpdate, hz₂] at this
        · have h2' : (g z₂)[i₂.val]'(by simpa [commitAFTUpdate, hz₂, g] using i₂.isLt) =
              Sum.inl none := by
            simpa [commitAFTUpdate, hz₂, g] using hx₂
          obtain ⟨w, hw, _⟩ := hmem_g z₂ i₂.val _ none h2'
          simp at hw
    | succ m₁ =>
      have hm₁ : m₁ < (xs.flatMap g).length := by
        have := i₁.isLt
        simp only [commitAFTUpdate, List.length_cons, hi₁, g] at this ⊢; omega
      have h1' : (xs.flatMap g)[m₁] = Sum.inl x := by
        simpa [commitAFTUpdate, hi₁, g] using hx₁
      obtain ⟨j₁, k₁, hget₁, hidx₁⟩ := getElem_flatMap_spec g xs m₁ hm₁
      obtain ⟨w₁, hw₁, hu₁⟩ := hmem_g xs[j₁] k₁.val k₁.isLt x (hget₁.symm.trans h1')
      subst hw₁
      cases y₂ with
      | none =>
        cases hi₂ : i₂.val with
        | zero =>
          have h0 : (commitAFTUpdate xs u none)[0]'(by rw [← hi₂]; exact i₂.isLt) =
              Sum.inl (some w₁) := by
            simpa [hi₂] using hx₂
          simp [commitAFTUpdate] at h0
        | succ m₂ =>
          have hm₂ : m₂ < (xs.flatMap g).length := by
            have := i₂.isLt
            simp only [commitAFTUpdate, List.length_cons, hi₂, g] at this ⊢; omega
          have h2' : (xs.flatMap g)[m₂] = Sum.inl (some w₁) := by
            simpa [commitAFTUpdate, hi₂, g] using hx₂
          obtain ⟨j₂, k₂, hget₂, hidx₂⟩ := getElem_flatMap_spec g xs m₂ hm₂
          obtain ⟨w₂, hw₂, hu₂⟩ := hmem_g xs[j₂] k₂.val k₂.isLt (some w₁) (hget₂.symm.trans h2')
          have hw : w₁ = w₂ := Option.some.inj hw₂
          subst hw
          have hk₁lt : k₁.val < (u xs[j₁]).length := by simpa [g] using k₁.isLt
          have hk₂lt : k₂.val < (u xs[j₂]).length := by simpa [g] using k₂.isLt
          obtain ⟨hxs, hk⟩ := hu xs[j₁] xs[j₂] ⟨k₁.val, hk₁lt⟩ ⟨k₂.val, hk₂lt⟩ w₁ hu₁ hu₂
          have hj : j₁.val = j₂.val := (List.Nodup.getElem_inj_iff hnodup).mp hxs
          have hj' : j₁ = j₂ := Fin.ext hj
          subst hj'
          dsimp at hk
          exact ⟨rfl, by omega⟩
      | some z₂ =>
        by_cases hz₂ : z₂ ∈ xs
        · have := i₂.isLt; simp [commitAFTUpdate, hz₂] at this
        · have h2' : (g z₂)[i₂.val]'(by simpa [commitAFTUpdate, hz₂, g] using i₂.isLt) =
              Sum.inl (some w₁) := by
            simpa [commitAFTUpdate, hz₂, g] using hx₂
          obtain ⟨w₂, hw₂, hu₂⟩ := hmem_g z₂ i₂.val _ (some w₁) h2'
          have hw : w₁ = w₂ := Option.some.inj hw₂
          subst hw
          have hk₁lt : k₁.val < (u xs[j₁]).length := by simpa [g] using k₁.isLt
          have hi₂lt : i₂.val < (u z₂).length := by simpa [commitAFTUpdate, hz₂] using i₂.isLt
          obtain ⟨hxs, _⟩ := hu xs[j₁] z₂ ⟨k₁.val, hk₁lt⟩ ⟨i₂.val, hi₂lt⟩ w₁ hu₁ hu₂
          exact absurd (hxs ▸ List.getElem_mem j₁.isLt) hz₂
  | some z₁ =>
    by_cases hz₁ : z₁ ∈ xs
    · have := i₁.isLt; simp [commitAFTUpdate, hz₁] at this
    · have h1' : (g z₁)[i₁.val]'(by simpa [commitAFTUpdate, hz₁, g] using i₁.isLt) =
          Sum.inl x := by
        simpa [commitAFTUpdate, hz₁, g] using hx₁
      obtain ⟨w₁, hw₁, hu₁⟩ := hmem_g z₁ i₁.val _ x h1'
      subst hw₁
      cases y₂ with
      | none =>
        cases hi₂ : i₂.val with
        | zero =>
          have h0 : (commitAFTUpdate xs u none)[0]'(by rw [← hi₂]; exact i₂.isLt) =
              Sum.inl (some w₁) := by
            simpa [hi₂] using hx₂
          simp [commitAFTUpdate] at h0
        | succ m₂ =>
          have hm₂ : m₂ < (xs.flatMap g).length := by
            have := i₂.isLt
            simp only [commitAFTUpdate, List.length_cons, hi₂, g] at this ⊢; omega
          have h2' : (xs.flatMap g)[m₂] = Sum.inl (some w₁) := by
            simpa [commitAFTUpdate, hi₂, g] using hx₂
          obtain ⟨j₂, k₂, hget₂, _⟩ := getElem_flatMap_spec g xs m₂ hm₂
          obtain ⟨w₂, hw₂, hu₂⟩ := hmem_g xs[j₂] k₂.val k₂.isLt (some w₁) (hget₂.symm.trans h2')
          have hw : w₁ = w₂ := Option.some.inj hw₂
          subst hw
          have hi₁lt : i₁.val < (u z₁).length := by simpa [commitAFTUpdate, hz₁] using i₁.isLt
          have hk₂lt : k₂.val < (u xs[j₂]).length := by simpa [g] using k₂.isLt
          obtain ⟨hxs, _⟩ := hu z₁ xs[j₂] ⟨i₁.val, hi₁lt⟩ ⟨k₂.val, hk₂lt⟩ w₁ hu₁ hu₂
          exact absurd (hxs.symm ▸ List.getElem_mem j₂.isLt) hz₁
      | some z₂ =>
        by_cases hz₂ : z₂ ∈ xs
        · have := i₂.isLt; simp [commitAFTUpdate, hz₂] at this
        · have h2' : (g z₂)[i₂.val]'(by simpa [commitAFTUpdate, hz₂, g] using i₂.isLt) =
              Sum.inl (some w₁) := by
            simpa [commitAFTUpdate, hz₂, g] using hx₂
          obtain ⟨w₂, hw₂, hu₂⟩ := hmem_g z₂ i₂.val _ (some w₁) h2'
          have hw : w₁ = w₂ := Option.some.inj hw₂
          subst hw
          have hi₁lt : i₁.val < (u z₁).length := by simpa [commitAFTUpdate, hz₁] using i₁.isLt
          have hi₂lt : i₂.val < (u z₂).length := by simpa [commitAFTUpdate, hz₂] using i₂.isLt
          obtain ⟨hz, hi⟩ := hu z₁ z₂ ⟨i₁.val, hi₁lt⟩ ⟨i₂.val, hi₂lt⟩ w₁ hu₁ hu₂
          exact ⟨congrArg some hz, hi⟩

private def stayAFTUpdate {X B : Type u} [DecidableEq X]
    (xs : List X) (hxs : xs ≠ []) (u : VarUpdate X B) : VarUpdate (Option X) B
  | none => Sum.inl none :: ((u (xs.getLast hxs)).tail.map (Sum.map some id))
  | some x => if x ∈ xs then [] else (u x).map (Sum.map some id)

private theorem stayAFTUpdate_copyless {X B : Type u} [DecidableEq X]
    {xs : List X} (hxs : xs ≠ []) {u : VarUpdate X B} (hu : u.IsCopyless)
    (happend : u.IsAppendOnly (xs.getLast hxs)) :
    (stayAFTUpdate xs hxs u).IsCopyless := by
  rcases happend with ⟨w, hw⟩
  let xl := xs.getLast hxs
  have htail : (u (xs.getLast hxs)).tail = w := by simp [hw]
  have hxl_mem : xl ∈ xs := List.getLast_mem hxs
  have hw_get : ∀ (k : ℕ) (hk : k < w.length),
      w[k] = (u xl)[k + 1]'(by simp [xl, hw, hk]) := by
    intro k hk; simp [xl, hw]
  intro y₁ y₂ i₁ i₂ x hx₁ hx₂
  simp only [Fin.getElem_fin] at hx₁ hx₂
  cases y₁ with
  | none =>
    cases hi₁ : i₁.val with
    | zero =>
      have hxnone : x = none := by
        have h0 : (stayAFTUpdate xs hxs u none)[0]'(by rw [← hi₁]; exact i₁.isLt) = Sum.inl x := by
          simpa [hi₁] using hx₁
        simpa [stayAFTUpdate] using h0.symm
      subst hxnone
      cases y₂ with
      | none =>
        cases hi₂ : i₂.val with
        | zero => exact ⟨rfl, rfl⟩
        | succ m₂ =>
          have hm₂ : m₂ < w.length := by
            have := i₂.isLt
            simp only [stayAFTUpdate, htail, List.length_cons, List.length_map, hi₂] at this
            omega
          have h2' : (w.map (Sum.map some id))[m₂]'(by simpa using hm₂) = Sum.inl none := by
            simpa [stayAFTUpdate, htail, hi₂] using hx₂
          rw [List.getElem_map] at h2'
          cases h : w[m₂] <;> simp [h] at h2'
      | some z₂ =>
        by_cases hz₂ : z₂ ∈ xs
        · have := i₂.isLt; simp [stayAFTUpdate, hz₂] at this
        · have h2' : ((u z₂).map (Sum.map some id))[i₂.val]'(by
              simpa [stayAFTUpdate, hz₂] using i₂.isLt) = Sum.inl none := by
            simpa [stayAFTUpdate, hz₂] using hx₂
          rw [List.getElem_map] at h2'
          cases h : (u z₂)[i₂.val]'(by simpa [stayAFTUpdate, hz₂] using i₂.isLt) <;> simp [h] at h2'
    | succ m₁ =>
      have hm₁ : m₁ < w.length := by
        have := i₁.isLt
        simp only [stayAFTUpdate, htail, List.length_cons, List.length_map, hi₁] at this
        omega
      have h1' : (w.map (Sum.map some id))[m₁]'(by simpa using hm₁) = Sum.inl x := by
        simpa [stayAFTUpdate, htail, hi₁] using hx₁
      rw [List.getElem_map] at h1'
      cases hw₁ : w[m₁] with
      | inr b => simp [hw₁] at h1'
      | inl v₁ =>
        simp only [hw₁, Sum.map_inl, Sum.inl.injEq] at h1'
        subst h1'
        have hu₁ : (u xl)[m₁ + 1]'(by simp [xl, hw, hm₁]) = Sum.inl v₁ :=
          (hw_get m₁ hm₁).symm.trans hw₁
        cases y₂ with
        | none =>
          cases hi₂ : i₂.val with
          | zero =>
            have h0 : (stayAFTUpdate xs hxs u none)[0]'(by rw [← hi₂]; exact i₂.isLt) =
                Sum.inl (some v₁) := by simpa [hi₂] using hx₂
            simp [stayAFTUpdate] at h0
          | succ m₂ =>
            have hm₂ : m₂ < w.length := by
              have := i₂.isLt
              simp only [stayAFTUpdate, htail, List.length_cons, List.length_map, hi₂] at this
              omega
            have h2' : (w.map (Sum.map some id))[m₂]'(by simpa using hm₂) = Sum.inl (some v₁) := by
              simpa [stayAFTUpdate, htail, hi₂] using hx₂
            rw [List.getElem_map] at h2'
            cases hw₂ : w[m₂] with
            | inr b => simp [hw₂] at h2'
            | inl v₂ =>
              simp only [hw₂, Sum.map_inl, Sum.inl.injEq, Option.some.injEq] at h2'
              subst v₂
              have hu₂ : (u xl)[m₂ + 1]'(by simp [xl, hw, hm₂]) = Sum.inl v₁ :=
                (hw_get m₂ hm₂).symm.trans hw₂
              obtain ⟨_, hidx⟩ := hu xl xl ⟨m₁ + 1, by simp [xl, hw, hm₁]⟩
                ⟨m₂ + 1, by simp [xl, hw, hm₂]⟩ v₁ hu₁ hu₂
              dsimp at hidx
              exact ⟨rfl, by omega⟩
        | some z₂ =>
          by_cases hz₂ : z₂ ∈ xs
          · have := i₂.isLt; simp [stayAFTUpdate, hz₂] at this
          · have hi₂lt : i₂.val < (u z₂).length := by simpa [stayAFTUpdate, hz₂] using i₂.isLt
            have h2' : ((u z₂).map (Sum.map some id))[i₂.val]'(by simpa using hi₂lt) =
                Sum.inl (some v₁) := by
              simpa [stayAFTUpdate, hz₂] using hx₂
            rw [List.getElem_map] at h2'
            cases hu₂ : (u z₂)[i₂.val]'hi₂lt with
            | inr b => simp [hu₂] at h2'
            | inl v₂ =>
              simp only [hu₂, Sum.map_inl, Sum.inl.injEq, Option.some.injEq] at h2'
              subst v₂
              obtain ⟨heq, _⟩ := hu xl z₂ ⟨m₁ + 1, by simp [xl, hw, hm₁]⟩
                ⟨i₂.val, hi₂lt⟩ v₁ hu₁ hu₂
              exact absurd (heq ▸ hxl_mem) hz₂
  | some z₁ =>
    by_cases hz₁ : z₁ ∈ xs
    · have := i₁.isLt; simp [stayAFTUpdate, hz₁] at this
    · have hi₁lt : i₁.val < (u z₁).length := by simpa [stayAFTUpdate, hz₁] using i₁.isLt
      have h1' : ((u z₁).map (Sum.map some id))[i₁.val]'(by simpa using hi₁lt) = Sum.inl x := by
        simpa [stayAFTUpdate, hz₁] using hx₁
      rw [List.getElem_map] at h1'
      cases hu₁ : (u z₁)[i₁.val]'hi₁lt with
      | inr b => simp [hu₁] at h1'
      | inl v₁ =>
        simp only [hu₁, Sum.map_inl, Sum.inl.injEq] at h1'
        subst h1'
        cases y₂ with
        | none =>
          cases hi₂ : i₂.val with
          | zero =>
            have h0 : (stayAFTUpdate xs hxs u none)[0]'(by rw [← hi₂]; exact i₂.isLt) =
                Sum.inl (some v₁) := by simpa [hi₂] using hx₂
            simp [stayAFTUpdate] at h0
          | succ m₂ =>
            have hm₂ : m₂ < w.length := by
              have := i₂.isLt
              simp only [stayAFTUpdate, htail, List.length_cons, List.length_map, hi₂] at this
              omega
            have h2' : (w.map (Sum.map some id))[m₂]'(by simpa using hm₂) = Sum.inl (some v₁) := by
              simpa [stayAFTUpdate, htail, hi₂] using hx₂
            rw [List.getElem_map] at h2'
            cases hw₂ : w[m₂] with
            | inr b => simp [hw₂] at h2'
            | inl v₂ =>
              simp only [hw₂, Sum.map_inl, Sum.inl.injEq, Option.some.injEq] at h2'
              subst v₂
              have hu₂ : (u xl)[m₂ + 1]'(by simp [xl, hw, hm₂]) = Sum.inl v₁ :=
                (hw_get m₂ hm₂).symm.trans hw₂
              obtain ⟨heq, _⟩ := hu z₁ xl ⟨i₁.val, hi₁lt⟩
                ⟨m₂ + 1, by simp [xl, hw, hm₂]⟩ v₁ hu₁ hu₂
              exact absurd (heq.symm ▸ hxl_mem) hz₁
        | some z₂ =>
          by_cases hz₂ : z₂ ∈ xs
          · have := i₂.isLt; simp [stayAFTUpdate, hz₂] at this
          · have hi₂lt : i₂.val < (u z₂).length := by simpa [stayAFTUpdate, hz₂] using i₂.isLt
            have h2' : ((u z₂).map (Sum.map some id))[i₂.val]'(by simpa using hi₂lt) =
                Sum.inl (some v₁) := by
              simpa [stayAFTUpdate, hz₂] using hx₂
            rw [List.getElem_map] at h2'
            cases hu₂ : (u z₂)[i₂.val]'hi₂lt with
            | inr b => simp [hu₂] at h2'
            | inl v₂ =>
              simp only [hu₂, Sum.map_inl, Sum.inl.injEq, Option.some.injEq] at h2'
              subst v₂
              obtain ⟨hz, hi⟩ := hu z₁ z₂ ⟨i₁.val, hi₁lt⟩ ⟨i₂.val, hi₂lt⟩ v₁ hu₁ hu₂
              exact ⟨congrArg some hz, hi⟩

private theorem evalWord_map_some {X B : Type u} (α : Valuation (Option X) B)
    (β : Valuation X B) (w : List (X ⊕ B))
    (hagree : ∀ x, Sum.inl x ∈ w → α (some x) = β x) :
    α.evalWord (w.map (Sum.map some id)) = β.evalWord w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl x =>
      simp only [List.map_cons, Sum.map_inl, Valuation.evalWord_cons_inl]
      rw [hagree x (List.mem_cons_self ..),
        ih (fun y hy => hagree y (List.mem_cons_of_mem _ hy))]
    | inr b =>
      simp only [List.map_cons, Sum.map_inr, id_eq, Valuation.evalWord_cons_inr]
      rw [ih (fun y hy => hagree y (List.mem_cons_of_mem _ hy))]

private theorem flatMap_val_step_aft {X B : Type u}
    {xs : List X} (hxs : xs ≠ []) {u : VarUpdate X B}
    (hpre : ∀ (i : Fin xs.length), i.val + 1 < xs.length → u xs[i] = [Sum.inl xs[i]])
    (hlast : u.IsAppendOnly (xs.getLast hxs)) (β : Valuation X B) :
    xs.flatMap (β.apply u) =
      xs.flatMap β ++ β.evalWord (u (xs.getLast hxs)).tail := by
  rcases hlast with ⟨w, hw⟩
  have hsplit : xs = xs.dropLast ++ [xs.getLast hxs] := (List.dropLast_append_getLast hxs).symm
  have hpre_eq : ∀ y ∈ xs.dropLast, u y = [Sum.inl y] := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hlt : i < xs.length := by rw [List.length_dropLast] at hi; omega
    have hlt' : i + 1 < xs.length := by rw [List.length_dropLast] at hi; omega
    rw [List.getElem_dropLast hi]
    exact hpre ⟨i, hlt⟩ hlt'
  have hdrop : xs.dropLast.flatMap (β.apply u) = xs.dropLast.flatMap β := by
    refine List.flatMap_congr fun y hy => ?_
    simp [Valuation.apply_var, hpre_eq y hy]
  conv_lhs => rw [hsplit]
  conv_rhs => arg 1; rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_singleton, hdrop, List.append_assoc]
  congr 1
  simp [Valuation.apply_var, hw]

private theorem aft_var_not_in_xs {X B : Type u}
    {xs : List X} (hxs : xs ≠ []) {u : VarUpdate X B} (hcop : u.IsCopyless)
    (hpre : ∀ (i : Fin xs.length), i.val + 1 < xs.length → u xs[i] = [Sum.inl xs[i]])
    (hlast : u.IsAppendOnly (xs.getLast hxs))
    {y z : X}
    (hcase : (y = xs.getLast hxs ∧ Sum.inl z ∈ (u y).tail) ∨ (y ∉ xs ∧ Sum.inl z ∈ u y)) :
    z ∉ xs := by
  intro hzxs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzxs
  by_cases hlast_i : i + 1 < xs.length
  · have hux : u xs[i] = [Sum.inl xs[i]] := hpre ⟨i, hi⟩ hlast_i
    rcases hcase with ⟨rfl, hmem⟩ | ⟨hynot, hmem⟩
    · rcases hlast with ⟨wt, hwt⟩
      rw [hwt, List.tail_cons] at hmem
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have hget' : (u (xs.getLast hxs))[j + 1]'(by simp [hwt, hj]) = Sum.inl xs[i] := by
        simpa [hwt] using hget
      obtain ⟨_, hidx⟩ := hcop (xs.getLast hxs) xs[i]
        ⟨j + 1, by simp [hwt, hj]⟩ ⟨0, by simp [hux]⟩ xs[i] hget' (by simp [hux])
      dsimp at hidx; omega
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      obtain ⟨heq_y, _⟩ := hcop y xs[i] ⟨j, hj⟩ ⟨0, by simp [hux]⟩ xs[i] hget (by simp [hux])
      exact hynot (heq_y ▸ List.getElem_mem hi)
  · have hi_last : xs[i] = xs.getLast hxs := by
      have heq_idx : i = xs.length - 1 := by omega
      simp [List.getLast_eq_getElem, heq_idx]
    rcases hlast with ⟨wt, hwt⟩
    have h0 : (u (xs.getLast hxs))[0]'(by simp [hwt]) = Sum.inl (xs.getLast hxs) := by simp [hwt]
    rcases hcase with ⟨rfl, hmem⟩ | ⟨hynot, hmem⟩
    · rw [hwt, List.tail_cons] at hmem
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have hget' : (u (xs.getLast hxs))[j + 1]'(by simp [hwt, hj]) =
          Sum.inl (xs.getLast hxs) := by simpa [hwt, hi_last] using hget
      obtain ⟨_, hidx⟩ := hcop (xs.getLast hxs) (xs.getLast hxs)
        ⟨j + 1, by simp [hwt, hj]⟩ ⟨0, by simp [hwt]⟩ (xs.getLast hxs) hget' h0
      dsimp at hidx; omega
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      rw [hi_last] at hget
      obtain ⟨heq_y, _⟩ := hcop y (xs.getLast hxs) ⟨j, hj⟩ ⟨0, by simp [hwt]⟩
        (xs.getLast hxs) hget h0
      exact hynot (heq_y ▸ List.getLast_mem hxs)

private theorem aft_val_invariant {X B : Type u} [DecidableEq X]
    {xs : List X} (hxs : xs ≠ []) {N : ℕ} (hN_pos : 0 < N)
    {us : ωSequence (VarUpdate X B)} {us' : ωSequence (VarUpdate (Option X) B)}
    (hbefore : ∀ k < N - 1, us' k = liftOptionUpdate (us k))
    (hcommit : us' (N - 1) = commitAFTUpdate xs (us (N - 1)))
    (hafter : ∀ d : ℕ, us' (N + d) = stayAFTUpdate xs hxs (us (N + d)) ∧
      (us (N + d)).IsCopyless ∧
      (∀ (i : Fin xs.length), i.val + 1 < xs.length → us (N + d) xs[i] = [Sum.inl xs[i]]) ∧
      (us (N + d)).IsAppendOnly (xs.getLast hxs)) :
    (∀ k < N, runVal us' k none = [] ∧ ∀ x, runVal us' k (some x) = runVal us k x) ∧
    (∀ d : ℕ, runVal us' (N + d) none = xs.flatMap (runVal us (N + d)) ∧
      ∀ x ∉ xs, runVal us' (N + d) (some x) = runVal us (N + d) x) := by
  have hval_before : ∀ k < N,
      runVal us' k none = [] ∧ ∀ x, runVal us' k (some x) = runVal us k x := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨hnone, hsome⟩ := ih (by omega)
      have hu' := hbefore k (by omega)
      constructor
      · simp [Valuation.apply_var, hu', liftOptionUpdate, hnone]
      · intro x
        simp only [runVal_succ, Valuation.apply_var, hu', liftOptionUpdate]
        exact evalWord_map_some (runVal us' k) (runVal us k) (us k x) fun y _ => hsome y
  refine ⟨hval_before, fun d => ?_⟩
  induction d with
  | zero =>
    obtain ⟨hnone, hsome⟩ := hval_before (N - 1) (by omega)
    have hN0 : N + 0 = N - 1 + 1 := by omega
    rw [hN0]
    constructor
    · simp only [runVal_succ, Valuation.apply_var, hcommit, commitAFTUpdate,
        Valuation.evalWord_cons_inl, hnone, List.nil_append]
      rw [Valuation.evalWord_flatMap]
      refine List.flatMap_congr fun x _ => ?_
      exact evalWord_map_some (runVal us' (N - 1)) (runVal us (N - 1)) (us (N - 1) x)
        fun y _ => hsome y
    · intro x hx
      simp only [runVal_succ, Valuation.apply_var, hcommit, commitAFTUpdate, hx, ↓reduceIte]
      exact evalWord_map_some (runVal us' (N - 1)) (runVal us (N - 1)) (us (N - 1) x)
        fun y _ => hsome y
  | succ d ih =>
    obtain ⟨hnone, hsome⟩ := ih
    obtain ⟨hu', hcop, hpre, hlast⟩ := hafter d
    rw [← Nat.add_assoc]
    constructor
    · simp only [runVal_succ, Valuation.apply_var, hu', stayAFTUpdate,
        Valuation.evalWord_cons_inl, hnone]
      rw [evalWord_map_some (runVal us' (N + d)) (runVal us (N + d))
          (us (N + d) (xs.getLast hxs)).tail
          (fun z hz => hsome z (aft_var_not_in_xs hxs hcop hpre hlast (Or.inl ⟨rfl, hz⟩)))]
      exact (flatMap_val_step_aft hxs hpre hlast (runVal us (N + d))).symm
    · intro x hx
      simp only [runVal_succ, Valuation.apply_var, hu', stayAFTUpdate, hx, ↓reduceIte]
      exact evalWord_map_some (runVal us' (N + d)) (runVal us (N + d)) (us (N + d) x)
        fun z hz => hsome z (aft_var_not_in_xs hxs hcop hpre hlast (Or.inr ⟨hx, hz⟩))

private theorem outputSeq_prefix_le {A B S X : Type u} (T : OmegaNSSTBase A B S X)
    {w : ωSequence A} {ss : ωSequence S} {us : ωSequence (VarUpdate X B)}
    (hr : T.Run w ss us) {a b : ℕ} (hab : a ≤ b) :
    T.outputSeq us a <+: T.outputSeq us b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih => exact ih.trans (T.outputSeq_prefix_succ hr (a + d))

/-- **Remark 1 (`remark:output`)**: Nondeterministic Muller streaming ω-string transducers
with a single append-only output variable (`OmegaNMT`) define the exact same class of
relations as Alur–Filiot–Trivedi's `Ω`-output ω-NMTs (`AFT12NMT`). -/
theorem isNMTDefinable_iff_isAFT12NMTDefinable {A B : Type u}
    (R : Set (ωSequence A × ωSequence B)) :
    IsNMTDefinable R ↔ IsAFT12NMTDefinable R := by
  classical
  constructor
  · rintro ⟨S, X, hS, hX, T, hU, hrel⟩
    have : Finite S := hS
    let T' : AFT12NMT A B S X :=
      { init := T.init
        updates := T.updates
        trans := T.trans
        trans_mem_updates := T.trans_mem_updates
        copyless := T.copyless
        outMap := fun S' => if S' ∈ T.accept then some [T.outVar] else none
        outMap_nodup := fun S' xs hxs => by
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hxs
          rcases hxs with ⟨_, rfl⟩
          exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
        outMap_stable := fun S' xs hxs s _ s' _ a u ht => by
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hxs
          rcases hxs with ⟨_, rfl⟩
          refine ⟨fun i hi => by simp at hi, ?_⟩
          exact T.appendOnly u (T.trans_mem_updates s a u s' ht) }
    refine ⟨S, X, hS, hX, T', hU, ?_⟩
    rw [← hrel]
    ext ⟨w, w'⟩
    constructor
    · rintro ⟨ss, us, xs, hr, hmap, N, _, hconv⟩
      simp only [T', Option.ite_none_right_eq_some, Option.some.injEq] at hmap
      rcases hmap with ⟨hacc, rfl⟩
      have hr0 : T.Run w ss us := ⟨hr.start, hr.step⟩
      refine ⟨ss, us, ⟨hr0, hacc⟩, ?_⟩
      constructor
      · intro n
        have h1 : T.outputSeq us n <+: T.outputSeq us (n + N) :=
          outputSeq_prefix_le T.toOmegaNSSTBase hr0 (by omega)
        have h2 : T.outputSeq us (n + N) = w'.take (T.outputSeq us (n + N)).length := by
          simpa [OmegaNSSTBase.outputSeq_at] using hconv.1 n
        rcases h1 with ⟨suf, hsuf⟩
        have hlen : (T.outputSeq us n).length ≤ (T.outputSeq us (n + N)).length := by
          rw [← hsuf, List.length_append]; omega
        have h3 := congrArg (List.take (T.outputSeq us n).length) (hsuf.trans h2)
        rw [List.take_left, ωSequence.take_take, Nat.min_eq_right hlen] at h3
        exact h3
      · intro k
        obtain ⟨n, hn⟩ := hconv.2 k
        exact ⟨n + N, by simpa [OmegaNSSTBase.outputSeq_at] using hn⟩
    · rintro ⟨ss, us, ⟨hr, hacc⟩, hconv⟩
      obtain ⟨N, hN⟩ := eventually_mem_infOcc_of_finite ss
      refine ⟨ss, us, [T.outVar], ⟨hr.start, hr.step⟩, by simp [T', hacc], N, hN, ?_⟩
      constructor
      · intro n; simpa [OmegaNSSTBase.outputSeq_at] using hconv.1 (n + N)
      · intro k
        obtain ⟨n, hn⟩ := hconv.2 k
        have hle := (outputSeq_prefix_le T.toOmegaNSSTBase hr (by omega : n ≤ n + N)).length_le
        exact ⟨n, by simpa [OmegaNSSTBase.outputSeq_at] using le_trans hn hle⟩
  · rintro ⟨S, X, hS, hX, T, hU, hrel⟩
    have : Finite S := hS
    have : Finite X := hX
    have : Fintype S := Fintype.ofFinite S
    let S' := S ⊕ (Finset S × S)
    let U' : Set (VarUpdate (Option X) B) :=
      (liftOptionUpdate '' T.updates) ∪
      (⋃ (F : Finset S), ⋃ (xs : List X) (_ : T.outMap (F : Set S) = some xs),
        (commitAFTUpdate xs '' T.updates) ∪
        (if hxs : xs ≠ [] then stayAFTUpdate xs hxs '' T.updates else ∅))
    have hU'_fin : U'.Finite := by
      refine Set.Finite.union (hU.image _) (Set.finite_iUnion fun F => ?_)
      by_cases hopt : ∃ xs, T.outMap (F : Set S) = some xs
      · rcases hopt with ⟨xs₀, hxs₀⟩
        have hsub : (⋃ (xs : List X) (_ : T.outMap (F : Set S) = some xs),
            (commitAFTUpdate xs '' T.updates) ∪
            (if hxs : xs ≠ [] then stayAFTUpdate xs hxs '' T.updates else ∅)) ⊆
            (commitAFTUpdate xs₀ '' T.updates) ∪
            (if hxs : xs₀ ≠ [] then stayAFTUpdate xs₀ hxs '' T.updates else ∅) := by
          intro u hu
          simp only [Set.mem_iUnion] at hu
          rcases hu with ⟨xs, hxs, hu⟩
          have : xs = xs₀ := Option.some.inj (hxs.symm.trans hxs₀)
          subst this; exact hu
        refine Set.Finite.subset (Set.Finite.union (hU.image _) ?_) hsub
        split_ifs
        · exact hU.image _
        · exact Set.finite_empty
      · have hemp : (⋃ (xs : List X) (_ : T.outMap (F : Set S) = some xs),
            (commitAFTUpdate xs '' T.updates) ∪
            (if hxs : xs ≠ [] then stayAFTUpdate xs hxs '' T.updates else ∅)) = ∅ := by
          ext u
          simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
          intro xs hxs; exact absurd ⟨xs, hxs⟩ hopt
        rw [hemp]; exact Set.finite_empty
    let trans' : S' → A → Set (VarUpdate (Option X) B × S') := fun q a =>
      match q with
      | Sum.inl s =>
        { p | (∃ u s', (u, s') ∈ T.trans s a ∧
            p = (liftOptionUpdate u, Sum.inl s')) ∨
          (∃ (F : Finset S) (xs : List X) (u : VarUpdate X B) (s' : S),
            T.outMap (F : Set S) = some xs ∧ s' ∈ F ∧ (u, s') ∈ T.trans s a ∧
            p = (commitAFTUpdate xs u, Sum.inr (F, s'))) }
      | Sum.inr (F, s) =>
        { p | ∃ (xs : List X) (hmap : T.outMap (F : Set S) = some xs)
            (u : VarUpdate X B) (s' : S),
            s ∈ F ∧ s' ∈ F ∧ (u, s') ∈ T.trans s a ∧
            p = (stayAFTUpdate xs (T.outMap_nodup _ _ hmap).1 u, Sum.inr (F, s')) }
    let updates' : Set (VarUpdate (Option X) B) := { u' | ∃ q a q', (u', q') ∈ trans' q a }
    have hupdates'_sub : updates' ⊆ U' := by
      rintro u' ⟨q, a, q', hq⟩
      cases q with
      | inl s =>
        rcases hq with ⟨u, s', ht, hp⟩ | ⟨F, xs, u, s', hmap, _, ht, hp⟩
        · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          exact Or.inl ⟨u, T.trans_mem_updates _ _ _ _ ht, rfl⟩
        · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          refine Or.inr (Set.mem_iUnion.mpr ⟨F, Set.mem_iUnion.mpr ⟨xs,
            Set.mem_iUnion.mpr ⟨hmap, Or.inl ⟨u, T.trans_mem_updates _ _ _ _ ht, rfl⟩⟩⟩⟩)
      | inr st =>
        rcases st with ⟨F, s⟩
        rcases hq with ⟨xs, hmap, u, s', _, _, ht, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        refine Or.inr (Set.mem_iUnion.mpr ⟨F, Set.mem_iUnion.mpr ⟨xs,
          Set.mem_iUnion.mpr ⟨hmap, Or.inr ?_⟩⟩⟩)
        split_ifs with hne
        · exact ⟨u, T.trans_mem_updates _ _ _ _ ht, rfl⟩
        · exact absurd (T.outMap_nodup _ _ hmap).1 hne
    let T' : OmegaNMT A B S' (Option X) :=
      { init := Sum.inl '' T.init
        updates := updates'
        trans := trans'
        outVar := none
        trans_mem_updates := fun q a u' q' h => ⟨q, a, q', h⟩
        copyless := fun u' ⟨q, a, q', hq⟩ => by
          cases q with
          | inl s =>
            rcases hq with ⟨u, s', ht, hp⟩ | ⟨F, xs, u, s', hmap, _, ht, hp⟩
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              exact liftOptionUpdate_copyless (T.copyless _ (T.trans_mem_updates _ _ _ _ ht))
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              exact commitAFTUpdate_copyless (T.outMap_nodup _ _ hmap).2
                (T.copyless _ (T.trans_mem_updates _ _ _ _ ht))
          | inr st =>
            rcases st with ⟨F, s⟩
            rcases hq with ⟨xs, hmap, u, s', hsF, hs'F, ht, hp⟩
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            exact stayAFTUpdate_copyless (T.outMap_nodup _ _ hmap).1
              (T.copyless _ (T.trans_mem_updates _ _ _ _ ht))
              (T.outMap_stable (F : Set S) xs hmap s hsF s' hs'F a u ht).2
        appendOnly := fun u' ⟨q, a, q', hq⟩ => by
          cases q with
          | inl s =>
            rcases hq with ⟨u, s', _, hp⟩ | ⟨F, xs, u, s', _, _, _, hp⟩
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact liftOptionUpdate_appendOnly u
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact ⟨_, rfl⟩
          | inr st =>
            rcases st with ⟨F, s⟩
            rcases hq with ⟨xs, hmap, u, s', _, _, _, hp⟩
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact ⟨_, rfl⟩
        accept := { P : Set S' | ∃ (F : Finset S) (xs : List X),
          T.outMap (F : Set S) = some xs ∧ P = (fun s => Sum.inr (F, s)) '' (F : Set S) } }
    refine ⟨S', Option X, inferInstance, inferInstance, T', hU'_fin.subset hupdates'_sub, ?_⟩
    rw [← hrel]
    ext ⟨w, w'⟩
    constructor
    · rintro ⟨ss', us', ⟨hr', ⟨F, xs, hmap, hinf⟩⟩, hconv'⟩
      let proj : S' → S := Sum.elim id Prod.snd
      let ss : ωSequence S := ss'.map proj
      have hex_step : ∀ k : ℕ, ∃ u : VarUpdate X B, (u, ss (k + 1)) ∈ T.trans (ss k) (w k) ∧
          (match ss' k, ss' (k + 1) with
          | Sum.inl _, Sum.inl _ => us' k = liftOptionUpdate u
          | Sum.inl _, Sum.inr (F', _) =>
              ∃ xs', T.outMap (F' : Set S) = some xs' ∧ us' k = commitAFTUpdate xs' u
          | Sum.inr (F', _), Sum.inr _ =>
              ∃ (xs' : List X) (h : T.outMap (F' : Set S) = some xs'),
                ss k ∈ F' ∧ ss (k + 1) ∈ F' ∧
                us' k = stayAFTUpdate xs' (T.outMap_nodup _ _ h).1 u
          | Sum.inr _, Sum.inl _ => False) := by
        intro k
        have hk := hr'.step k
        cases hsk : ss' k with
        | inl s =>
          rw [hsk] at hk
          rcases hk with ⟨u, s', ht, hp⟩ | ⟨F', xs', u, s', hmap', hs'F', ht, hp⟩
          · have h1 : us' k = liftOptionUpdate u := congrArg Prod.fst hp
            have h2 : ss' (k + 1) = Sum.inl s' := congrArg Prod.snd hp
            exact ⟨u, by simpa [ss, proj, hsk, h2] using ht, by simp [h2, h1]⟩
          · have h1 : us' k = commitAFTUpdate xs' u := congrArg Prod.fst hp
            have h2 : ss' (k + 1) = Sum.inr (F', s') := congrArg Prod.snd hp
            exact ⟨u, by simpa [ss, proj, hsk, h2] using ht,
              by rw [h2]; exact ⟨xs', hmap', h1⟩⟩
        | inr st =>
          rcases st with ⟨F', s⟩
          rw [hsk] at hk
          rcases hk with ⟨xs', hmap', u, s', hsF', hs'F', ht, hp⟩
          have h1 : us' k = stayAFTUpdate xs' (T.outMap_nodup _ _ hmap').1 u :=
            congrArg Prod.fst hp
          have h2 : ss' (k + 1) = Sum.inr (F', s') := congrArg Prod.snd hp
          refine ⟨u, by simpa [ss, proj, hsk, h2] using ht, ?_⟩
          rw [h2]
          exact ⟨xs', hmap', by simpa [ss, proj, hsk] using hsF',
            by simpa [ss, proj, h2] using hs'F', h1⟩
      choose ufun hufun using hex_step
      let us : ωSequence (VarUpdate X B) := ⟨ufun⟩
      have hstart : ss 0 ∈ T.init := by
        rcases hr'.start with ⟨s₀, hs₀, h0⟩
        change proj (ss' 0) ∈ T.init; rw [← h0]; exact hs₀
      have hrun : T.Run w ss us := ⟨hstart, fun k => (hufun k).1⟩
      have hss_inf : ss.infOcc = (F : Set S) := by
        ext s
        constructor
        · intro hs
          have hfreq : ∃ᶠ n in atTop, ss' n ∈ (proj ⁻¹' {s} : Set S') := hs
          obtain ⟨q, hqmem, hqinf⟩ := ωSequence.frequently_in_finite_type.mp hfreq
          have hqF : q ∈ (fun s => Sum.inr (F, s)) '' (F : Set S) := hinf ▸ hqinf
          rcases hqF with ⟨s₁, hs₁F, rfl⟩
          have hs₁eq : s₁ = s := hqmem
          exact hs₁eq ▸ hs₁F
        · intro hsF
          have hqinf : Sum.inr (F, s) ∈ ss'.infOcc := by rw [hinf]; exact ⟨s, hsF, rfl⟩
          exact hqinf.mono fun n hn => by change proj (ss' n) = s; rw [hn]; rfl
      have hex_inr : ∃ n : ℕ, ∃ s, ss' n = Sum.inr (F, s) := by
        obtain ⟨q, hq⟩ := infOcc_nonempty_of_finite ss'
        have hq' := hq; rw [hinf] at hq'
        rcases hq' with ⟨s, _, rfl⟩
        obtain ⟨n, _, hn⟩ := exists_ge_of_mem_infOcc hq 0
        exact ⟨n, s, hn⟩
      obtain ⟨N, hN_spec, hN_min⟩ :
          ∃ N : ℕ, (∃ s, ss' N = Sum.inr (F, s)) ∧ ∀ k < N, ¬ ∃ s, ss' k = Sum.inr (F, s) :=
        ⟨Nat.find hex_inr, Nat.find_spec hex_inr, fun k hk => Nat.find_min hex_inr hk⟩
      have hN_pos : 0 < N := by
        by_contra h0
        rcases hr'.start with ⟨s₀, _, h0'⟩
        rcases hN_spec with ⟨s, hs⟩
        rw [show N = 0 by omega, ← h0'] at hs
        cases hs
      have hbefore : ∀ k < N, ∃ s, ss' k = Sum.inl s := by
        intro k hk
        cases hsk : ss' k with
        | inl s => exact ⟨s, rfl⟩
        | inr st =>
          rcases st with ⟨F', s⟩
          have hstay' : ∀ d : ℕ, ∃ s', ss' (k + d) = Sum.inr (F', s') := by
            intro d
            induction d with
            | zero => exact ⟨s, by simpa using hsk⟩
            | succ d ih =>
              obtain ⟨s₁, hs₁⟩ := ih
              have hk' := hr'.step (k + d); rw [hs₁] at hk'
              rcases hk' with ⟨_, _, _, s₂, _, _, _, hp⟩
              exact ⟨s₂, by simpa [Nat.add_assoc] using congrArg Prod.snd hp⟩
          obtain ⟨q, hqinf⟩ := infOcc_nonempty_of_finite ss'
          have hq' := hqinf; rw [hinf] at hq'
          rcases hq' with ⟨s₀, _, rfl⟩
          obtain ⟨n, hn, hns⟩ := exists_ge_of_mem_infOcc hqinf k
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          obtain ⟨s', hs'⟩ := hstay' d
          have hF'eq : F' = F := (Prod.mk.inj (Sum.inr.inj (hs'.symm.trans hns))).1
          subst hF'eq
          exact absurd ⟨s, hsk⟩ (hN_min k hk)
      have hafter : ∀ d : ℕ, ∃ s ∈ F, ss' (N + d) = Sum.inr (F, s) := by
        intro d
        induction d with
        | zero =>
          obtain ⟨s_prev, hsp⟩ := hbefore (N - 1) (by omega)
          have hst := hr'.step (N - 1); rw [hsp] at hst
          rcases hN_spec with ⟨sN, hsN⟩
          rw [show N - 1 + 1 = N by omega, hsN] at hst
          rcases hst with ⟨_, _, _, hp⟩ | ⟨F', _, _, s', _, hs'F', _, hp⟩
          · cases congrArg Prod.snd hp
          · have heq := Sum.inr.inj (congrArg Prod.snd hp)
            exact ⟨sN, by rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]; exact hs'F',
              by simpa using hsN⟩
        | succ d ih =>
          obtain ⟨s₁, _, hs₁⟩ := ih
          have hst := hr'.step (N + d); rw [hs₁] at hst
          rcases hst with ⟨_, _, _, s₂, _, hs₂F, _, hp⟩
          exact ⟨s₂, hs₂F, by simpa [Nat.add_assoc] using congrArg Prod.snd hp⟩
      have hxs_ne := (T.outMap_nodup _ _ hmap).1
      have hinv := aft_val_invariant hxs_ne hN_pos (us := us) (us' := us')
        (fun k hk => by
          obtain ⟨s₁, hs₁⟩ := hbefore k (by omega)
          obtain ⟨s₂, hs₂⟩ := hbefore (k + 1) (by omega)
          have hu' := (hufun k).2; rw [hs₁, hs₂] at hu'; exact hu')
        (by
          obtain ⟨s₁, hs₁⟩ := hbefore (N - 1) (by omega)
          obtain ⟨s₂, _, hs₂⟩ := hafter 0
          have hu' := (hufun (N - 1)).2
          have hs₂' : ss' (N - 1 + 1) = Sum.inr (F, s₂) := by
            rw [show N - 1 + 1 = N by omega]; simpa using hs₂
          rw [hs₁, hs₂'] at hu'
          rcases hu' with ⟨xs', hmap', hu'eq⟩
          have : xs' = xs := Option.some.inj (hmap'.symm.trans hmap)
          subst this; exact hu'eq)
        (fun d => by
          obtain ⟨s₁, _, hs₁⟩ := hafter d
          obtain ⟨s₂, _, hs₂⟩ := hafter (d + 1)
          have hu' := (hufun (N + d)).2
          have hs₂' : ss' (N + d + 1) = Sum.inr (F, s₂) := by simpa [Nat.add_assoc] using hs₂
          rw [hs₁, hs₂'] at hu'
          rcases hu' with ⟨xs', hmap', hss1F, hss2F, hu'eq⟩
          have hxeq : xs' = xs := Option.some.inj (hmap'.symm.trans hmap)
          subst xs'
          have hst := T.outMap_stable (F : Set S) xs hmap (ss (N + d)) hss1F
            (ss (N + d + 1)) hss2F (w (N + d)) (us (N + d)) (hufun (N + d)).1
          exact ⟨hu'eq, T.copyless _ (T.trans_mem_updates _ _ _ _ (hufun (N + d)).1), hst.1, hst.2⟩)
      refine ⟨ss, us, xs, hrun, by rw [hss_inf]; exact hmap, N, ?_, ?_⟩
      · intro n hn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        obtain ⟨s, hsF, hsn⟩ := hafter d
        rw [hss_inf]; change proj (ss' (N + d)) ∈ (F : Set S); simpa [hsn, proj] using hsF
      · constructor
        · intro d
          have h1 : runVal us' (N + d) none = w'.take (runVal us' (N + d) none).length :=
            hconv'.1 (N + d)
          rw [(hinv.2 d).1, Nat.add_comm] at h1
          exact h1
        · intro k
          obtain ⟨m, hm⟩ := hconv'.2 k
          have hle := (outputSeq_prefix_le T'.toOmegaNSSTBase hr' (by omega : m ≤ N + m)).length_le
          have h2 : k ≤ (runVal us' (N + m) none).length := le_trans hm hle
          rw [(hinv.2 m).1, Nat.add_comm] at h2
          exact ⟨m, h2⟩
    · rintro ⟨ss, us, xs, hr, hmap, N₀, hN₀, hconv⟩
      let F : Finset S := Set.toFinset ss.infOcc
      have hFcoe : (F : Set S) = ss.infOcc := Set.coe_toFinset _
      have hFmap : T.outMap (F : Set S) = some xs := by rw [hFcoe]; exact hmap
      have hxs_ne := (T.outMap_nodup _ _ hFmap).1
      let N : ℕ := N₀ + 1
      have hN : ∀ n ≥ N, ss n ∈ F := by
        intro n hn; rw [← Finset.mem_coe, hFcoe]; exact hN₀ n (by omega)
      let ss' : ωSequence S' :=
        ⟨fun n => if n < N then Sum.inl (ss n) else Sum.inr (F, ss n)⟩
      let us' : ωSequence (VarUpdate (Option X) B) :=
        ⟨fun n =>
          if n + 1 < N then liftOptionUpdate (us n)
          else if n < N then commitAFTUpdate xs (us n)
          else stayAFTUpdate xs hxs_ne (us n)⟩
      have hstart' : ss' 0 ∈ T'.init := ⟨ss 0, hr.start, by simp [ss', N]⟩
      have hstep' : ∀ k : ℕ, (us' k, ss' (k + 1)) ∈ T'.trans (ss' k) (w k) := by
        intro k
        by_cases hk : k + 1 < N
        · have hk0 : k < N := by omega
          have hsk : ss' k = Sum.inl (ss k) := by simp [ss', hk0]
          have hsk1 : ss' (k + 1) = Sum.inl (ss (k + 1)) := by simp [ss', hk]
          have huk : us' k = liftOptionUpdate (us k) := by simp [us', hk]
          rw [hsk, hsk1, huk]
          exact Or.inl ⟨us k, ss (k + 1), hr.step k, rfl⟩
        · by_cases hk0 : k < N
          · have hsk : ss' k = Sum.inl (ss k) := by simp [ss', hk0]
            have hsk1 : ss' (k + 1) = Sum.inr (F, ss (k + 1)) := by simp [ss', hk]
            have huk : us' k = commitAFTUpdate xs (us k) := by simp [us', hk, hk0]
            rw [hsk, hsk1, huk]
            exact Or.inr ⟨F, xs, us k, ss (k + 1), hFmap, hN (k + 1) (by omega), hr.step k, rfl⟩
          · have hsk : ss' k = Sum.inr (F, ss k) := by simp [ss', hk0]
            have hsk1 : ss' (k + 1) = Sum.inr (F, ss (k + 1)) := by simp [ss', hk]
            have huk : us' k = stayAFTUpdate xs hxs_ne (us k) := by simp [us', hk, hk0]
            rw [hsk, hsk1, huk]
            exact ⟨xs, hFmap, us k, ss (k + 1), hN k (by omega), hN (k + 1) (by omega),
              hr.step k, rfl⟩
      have hinf' : ss'.infOcc = (fun s => Sum.inr (F, s)) '' (F : Set S) := by
        ext q
        constructor
        · intro hq
          obtain ⟨n, hn, hqn⟩ := exists_ge_of_mem_infOcc hq N
          have hqeq : q = Sum.inr (F, ss n) := by
            rw [← hqn]; simp [ss', show ¬ n < N by omega]
          subst hqeq
          refine ⟨ss n, ?_, rfl⟩
          rw [hFcoe, mem_infOcc_iff_forall_exists_ge]
          intro M
          obtain ⟨m, hm, hmq⟩ := exists_ge_of_mem_infOcc hq (max M N)
          have hms : ss m = ss n := by
            have h' : (Sum.inr (F, ss m) : S') = Sum.inr (F, ss n) := by
              rw [← hmq]; simp [ss', show ¬ m < N by omega]
            exact (Prod.mk.inj (Sum.inr.inj h')).2
          exact ⟨m, by omega, hms⟩
        · rintro ⟨s, hsF, rfl⟩
          rw [mem_infOcc_iff_forall_exists_ge]
          intro M
          have hsinf : s ∈ ss.infOcc := by rw [← hFcoe]; exact hsF
          obtain ⟨m, hm, hms⟩ := exists_ge_of_mem_infOcc hsinf (max M N)
          exact ⟨m, by omega, by simp [ss', show ¬ m < N by omega, hms]⟩
      have hinv := aft_val_invariant hxs_ne (by omega : 0 < N) (us := us) (us' := us')
        (fun k hk => by simp [us', show k + 1 < N by omega])
        (by simp [us', show ¬ N - 1 + 1 < N by omega, show N - 1 < N by omega])
        (fun d => by
          have hst := T.outMap_stable (F : Set S) xs hFmap (ss (N + d)) (hN _ (by omega))
            (ss (N + d + 1)) (hN _ (by omega)) (w (N + d)) (us (N + d)) (hr.step (N + d))
          exact ⟨by simp [us', show ¬ N + d + 1 < N by omega, show ¬ N + d < N by omega],
            T.copyless _ (T.trans_mem_updates _ _ _ _ (hr.step (N + d))), hst.1, hst.2⟩)
      refine ⟨ss', us', ⟨⟨hstart', hstep'⟩, ⟨F, xs, hFmap, hinf'⟩⟩, ?_⟩
      constructor
      · intro n
        by_cases hn : n < N
        · change runVal us' n none = w'.take (runVal us' n none).length
          simp [(hinv.1 n hn).1]
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hn)
          have h1 : xs.flatMap (runVal us (d + 1 + N₀)) =
              w'.take (xs.flatMap (runVal us (d + 1 + N₀))).length := hconv.1 (d + 1)
          rw [show d + 1 + N₀ = N + d by omega] at h1
          change runVal us' (N + d) none = w'.take (runVal us' (N + d) none).length
          rw [(hinv.2 d).1]
          exact h1
      · intro k
        obtain ⟨n, hn⟩ := hconv.2 k
        have hst := T.outMap_stable (F : Set S) xs hFmap (ss (n + N₀))
          (by rw [hFcoe]; exact hN₀ _ (by omega))
          (ss (n + N₀ + 1)) (by rw [hFcoe]; exact hN₀ _ (by omega))
          (w (n + N₀)) (us (n + N₀)) (hr.step (n + N₀))
        have hpref : xs.flatMap (runVal us (n + N₀)) <+: xs.flatMap (runVal us (n + N₀ + 1)) := by
          rw [runVal_succ, flatMap_val_step_aft hxs_ne hst.1 hst.2]
          exact List.prefix_append _ _
        refine ⟨N + n, ?_⟩
        change k ≤ (runVal us' (N + n) none).length
        rw [(hinv.2 n).1, show N + n = n + N₀ + 1 by omega]
        exact le_trans hn hpref.length_le

/-- Every deterministic Definition-3 `OmegaNMT` (with a single append-only output variable `f`)
computes a prefix-continuous function on its domain. -/
theorem OmegaNMT.continuous_of_isDeterministic {A B S X : Type u}
    (T : OmegaNMT A B S X) (hd : T.IsDeterministic) :
    ∀ w w', (w, w') ∈ T.rel → ∀ k : ℕ, ∃ N : ℕ,
      ∀ v v', (v, v') ∈ T.rel → (∀ i < N, v i = w i) → ∀ j < k, v' j = w' j := by
  intro w w' ⟨ss, us, ⟨hr, _⟩, hconv⟩ k
  obtain ⟨N, hN⟩ := hconv.2 k
  refine ⟨N, fun v v' ⟨ss', us', ⟨hr', _⟩, hconv'⟩ hagree j hj => ?_⟩
  have hpref_run : ∀ n ≤ N, ss' n = ss n ∧ ∀ i < n, us' i = us i := by
    intro n hn
    induction n with
    | zero =>
      rcases hd.1 with ⟨s₀, _, hs₀⟩
      exact ⟨(hs₀ _ hr'.start).trans (hs₀ _ hr.start).symm, fun _ h => by omega⟩
    | succ n ih =>
      obtain ⟨hss, hus⟩ := ih (by omega)
      rcases hd.2 (ss n) (w n) with ⟨p, _, hp⟩
      have h1 := hp _ (hr.step n)
      have h2 := hp _ (by rw [← hss, ← hagree n (by omega)]; exact hr'.step n)
      have heq := h2.trans h1.symm
      refine ⟨congrArg Prod.snd heq, fun i hi => ?_⟩
      by_cases hin : i < n
      · exact hus i hin
      · have : i = n := by omega
        subst this; exact congrArg Prod.fst heq
  have hval_eq : ∀ n ≤ N, runVal us' n = runVal us n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [runVal_succ, runVal_succ, ih (by omega), (hpref_run N le_rfl).2 n (by omega)]
  have hout : T.outputSeq us' N = T.outputSeq us N :=
    congrFun (hval_eq N le_rfl) T.outVar
  have h1 := hconv.1 N
  have h2 := hconv'.1 N
  rw [hout] at h2
  have htake : v'.take (T.outputSeq us N).length = w'.take (T.outputSeq us N).length :=
    h2.symm.trans h1
  have hjlt : j < (T.outputSeq us N).length := lt_of_lt_of_le hj hN
  have hget := congrArg (fun l : List B => l[j]?) htake
  simpa [ωSequence.take, hjlt] using hget

/-- The discontinuous regular function on `Bool` ω-strings mapping `w` to `true^ω` if `true`
occurs infinitely often in `w`, and `false^ω` otherwise. -/
noncomputable def infManyTrueRel : Set (ωSequence Bool × ωSequence Bool) := by
  classical
  exact { p | p.2 = if ∃ᶠ n in atTop, p.1 n = true then ωSequence.const true
      else ωSequence.const false }

/-- `infManyTrueRel` is definable by a 1-copy `ω-DMSOT`, is definable by a functional
Definition-3 `OmegaNMT`, and is NOT definable by any Definition-3 deterministic `OmegaNMT`. -/
theorem exists_omegaDMSOT_not_def3_dmt :
    IsRegularFunction infManyTrueRel ∧
    IsFunctionalNMTDefinable infManyTrueRel ∧
    ¬ IsDMTDefinable infManyTrueRel := by
  classical
  let φInf : OmegaMSOFormula Bool 1 0 :=
    .all (.ex (.and (.lt (Fin.last 1).castSucc (Fin.last 2)) (.letter true (Fin.last 2))))
  have hinf_formula : ∀ (w : ωSequence Bool) (i : ℕ),
      φInf.Realize w ![i] Fin.elim0 ↔ ∃ᶠ n in atTop, w n = true := by
    intro w i
    simp only [φInf, OmegaMSOFormula.realize_all, OmegaMSOFormula.realize_ex,
      OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_lt, OmegaMSOFormula.realize_letter,
      Fin.snoc_castSucc, Fin.snoc_last, Filter.frequently_atTop]
    constructor
    · intro h N
      obtain ⟨n, hlt, hwn⟩ := h N
      exact ⟨n, by omega, hwn⟩
    · intro h N
      obtain ⟨n, hge, hwn⟩ := h (N + 1)
      exact ⟨n, by omega, hwn⟩
  refine ⟨?_, ?_, ?_⟩
  · let T : OmegaDMSOT Bool Bool :=
      { copyCount := 1
        dom := .top
        node := fun _ b => if b then φInf else φInf.not
        edge := fun _ _ => OmegaMSOFormula.prec 0 1 }
    refine ⟨T, ?_⟩
    ext ⟨w, w'⟩
    simp only [OmegaDMSOT.mem_rel, Set.mem_ofPred_eq, infManyTrueRel]
    constructor
    · rintro ⟨V, _, _, e, hlab, _⟩
      have hV : V = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hV
      ext j
      have hlabj := hlab j
      by_cases hinf : ∃ᶠ n in atTop, w n = true
      · simp only [hinf, ↓reduceIte]
        cases hwj : w' j
        · rw [hwj] at hlabj
          change ¬ φInf.Realize w ![(e j).1.2] Fin.elim0 at hlabj
          exact absurd ((hinf_formula w (e j).1.2).mpr hinf) hlabj
        · rfl
      · simp only [hinf, ↓reduceIte]
        cases hwj : w' j
        · rfl
        · rw [hwj] at hlabj
          change φInf.Realize w ![(e j).1.2] Fin.elim0 at hlabj
          exact absurd ((hinf_formula w (e j).1.2).mp hlabj) hinf
    · intro hw'
      refine ⟨Fin.elim0, OmegaMSOFormula.realize_top, ?_, ?_⟩
      · intro n i b₁ b₂ h1 h2
        cases b₁ <;> cases b₂ <;> simp only [OmegaDMSOT.toNMSOT_node, T] at h1 h2
        · rfl
        · exact absurd h2 h1
        · exact absurd h1 h2
        · rfl
      · have hact : ∀ p : Fin 1 × ℕ, p ∈ T.toNMSOT.ActiveNodes w Fin.elim0 := by
          intro p
          by_cases hinf : ∃ᶠ n in atTop, w n = true
          · refine ⟨true, ?_⟩
            change φInf.Realize w ![p.2] Fin.elim0
            exact (hinf_formula w p.2).mpr hinf
          · refine ⟨false, ?_⟩
            change ¬ φInf.Realize w ![p.2] Fin.elim0
            exact fun h => hinf ((hinf_formula w p.2).mp h)
        let z0 : Fin T.toNMSOT.copyCount := ⟨0, by simp [T, OmegaDMSOT.toNMSOT_copyCount]⟩
        let e : ℕ ≃ T.toNMSOT.ActiveNodes w Fin.elim0 :=
          { toFun := fun j => ⟨(z0, j), hact (z0, j)⟩
            invFun := fun p => p.1.2
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨n, j⟩, _⟩ => Subtype.ext (Prod.ext (Fin.eq_zero n).symm rfl) }
        refine ⟨e, ?_, ?_⟩
        · intro j
          rw [hw']
          by_cases hinf : ∃ᶠ n in atTop, w n = true
          · simp only [hinf, ↓reduceIte]
            change φInf.Realize w ![j] Fin.elim0
            exact (hinf_formula w j).mpr hinf
          · simp only [hinf, ↓reduceIte]
            change ¬ φInf.Realize w ![j] Fin.elim0
            exact fun h => hinf ((hinf_formula w j).mp h)
        · intro j₁ j₂
          change (OmegaMSOFormula.prec 0 1).Realize w ![(e j₁).1.2, (e j₂).1.2] Fin.elim0 ↔
            j₂ = j₁ + 1
          simp [e]
  · let uT : VarUpdate Unit Bool := fun _ => [Sum.inl (), Sum.inr true]
    let uF : VarUpdate Unit Bool := fun _ => [Sum.inl (), Sum.inr false]
    have hcop_const : ∀ c : Bool,
        VarUpdate.IsCopyless (fun _ : Unit => [Sum.inl (), Sum.inr c]) := by
      intro c y₁ y₂ i₁ i₂ x h1 h2
      have h0 : ∀ (i : Fin ([Sum.inl (), Sum.inr c] : List (Unit ⊕ Bool)).length),
          ([Sum.inl (), Sum.inr c] : List (Unit ⊕ Bool))[i] = Sum.inl x → i.val = 0 := by
        rintro ⟨k, hk⟩ h
        match k, hk, h with
        | 0, _, _ => rfl
        | 1, _, h => simp at h
      exact ⟨Subsingleton.elim _ _, (h0 i₁ h1).trans (h0 i₂ h2).symm⟩
    have hcop : ∀ b : Bool, (if b then uT else uF).IsCopyless := by
      intro b; cases b
      · exact hcop_const false
      · exact hcop_const true
    let T : OmegaNMT Bool Bool (Bool × Bool) Unit :=
      { init := { (true, false), (false, false) }
        updates := { uT, uF }
        outVar := ()
        trans := fun ⟨mode, _⟩ a => { (if mode then uT else uF, (mode, a)) }
        trans_mem_updates := fun ⟨mode, _⟩ _ u _ hp => by
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hp
          rw [hp.1]; cases mode <;> simp
        copyless := fun u hu => by
          rcases hu with rfl | rfl
          · exact hcop true
          · exact hcop false
        appendOnly := fun u hu => by
          rcases hu with rfl | rfl
          · exact ⟨[Sum.inr true], rfl⟩
          · exact ⟨[Sum.inr false], rfl⟩
        accept := { { (true, true) }, { (true, true), (true, false) }, { (false, false) } } }
    have hT_rel : T.rel = infManyTrueRel := by
      ext ⟨w, w'⟩
      simp only [OmegaNMT.mem_rel, Set.mem_ofPred_eq, infManyTrueRel]
      constructor
      · rintro ⟨ss, us, ⟨hr, hacc⟩, hconv⟩
        have hmode : ∀ n : ℕ, (ss n).1 = (ss 0).1 ∧
            us n = (if (ss 0).1 then uT else uF) ∧ (ss (n + 1)).2 = w n := by
          intro n
          induction n with
          | zero =>
            have h0 := hr.step 0
            simp only [T, Set.mem_singleton_iff, Prod.mk.injEq] at h0
            exact ⟨rfl, h0.1, congrArg Prod.snd h0.2⟩
          | succ n ih =>
            have hn := hr.step (n + 1); have hprev := hr.step n
            simp only [T, Set.mem_singleton_iff, Prod.mk.injEq] at hprev hn
            have hm1 : (ss (n + 1)).1 = (ss 0).1 := by rw [hprev.2]; exact ih.1
            exact ⟨hm1, by rw [hn.1, hm1], congrArg Prod.snd hn.2⟩
        have hout : ∀ n : ℕ, T.outputSeq us n = List.replicate n (ss 0).1 := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            change runVal us n () = List.replicate n (ss 0).1 at ih
            simp only [OmegaNSSTBase.outputSeq_at, runVal_succ, Valuation.apply_var, (hmode n).2.1]
            cases hb : (ss 0).1 <;> simp [uT, uF, ih, hb, List.replicate_succ']
        have hw'_const : w' = ωSequence.const (ss 0).1 := by
          apply hconv.unique
          refine ⟨fun n => ?_, fun k => ⟨k, by simp [hout]⟩⟩
          rw [hout n]; apply List.ext_getElem (by simp); intro i hi _; simp
        rw [hw'_const]
        have htrue_inf : (∃ᶠ n in atTop, w n = true) ↔ ((ss 0).1, true) ∈ ss.infOcc := by
          simp only [mem_infOcc_iff_forall_exists_ge, Filter.frequently_atTop]
          constructor
          · intro h N
            obtain ⟨n, hn, hwn⟩ := h N
            exact ⟨n + 1, by omega, Prod.ext (hmode (n + 1)).1 ((hmode n).2.2.trans hwn)⟩
          · intro h N
            obtain ⟨n, hn, hsn⟩ := h (N + 1)
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            exact ⟨m, by omega, (hmode m).2.2.symm.trans (congrArg Prod.snd hsn)⟩
        cases h0 : (ss 0).1
        · rw [h0] at htrue_inf
          have hnot_true : ¬ ∃ᶠ n in atTop, w n = true := by
            rw [htrue_inf]; intro hmem
            rcases hacc with h | h | h <;> rw [h] at hmem <;> simp at hmem
          simp [hnot_true]
        · rw [h0] at htrue_inf
          have htrue : ∃ᶠ n in atTop, w n = true := by
            rw [htrue_inf]
            rcases hacc with h1 | h2 | h3
            · rw [h1]; simp
            · rw [h2]; simp
            · obtain ⟨q, hq⟩ := infOcc_nonempty_of_finite ss
              have hq1 : q.1 = true := by
                obtain ⟨n, _, rfl⟩ := exists_ge_of_mem_infOcc hq 0
                exact (hmode n).1.trans h0
              rw [h3, Set.mem_singleton_iff] at hq
              rw [hq] at hq1; simp at hq1
          simp [htrue]
      · intro hw'
        by_cases hinf : ∃ᶠ n in atTop, w n = true
        · simp only [hinf, ↓reduceIte] at hw'
          let ss : ωSequence (Bool × Bool) :=
            ⟨fun n => match n with | 0 => (true, false) | k + 1 => (true, w k)⟩
          let us : ωSequence (VarUpdate Unit Bool) := ωSequence.const uT
          refine ⟨ss, us, ⟨⟨by simp [T, ss], fun k => by cases k <;> simp [T, ss, us]⟩, ?_⟩, ?_⟩
          · have hsub : ss.infOcc ⊆ { (true, true), (true, false) } := by
              intro q hq; obtain ⟨n, _, rfl⟩ := exists_ge_of_mem_infOcc hq 0
              cases n with
              | zero => simp [ss]
              | succ k => cases w k <;> simp [ss]
            have hmemT : (true, true) ∈ ss.infOcc := by
              rw [mem_infOcc_iff_forall_exists_ge]; intro N
              obtain ⟨n, hn, hwn⟩ := Filter.frequently_atTop.mp hinf N
              exact ⟨n + 1, by omega, by simp [ss, hwn]⟩
            by_cases hmemF : (true, false) ∈ ss.infOcc
            · right; left; ext q; constructor
              · exact fun h => hsub h
              · rintro (rfl | rfl) <;> assumption
            · left; ext q; constructor
              · intro hq
                rcases hsub hq with rfl | rfl
                · rfl
                · exact absurd hq hmemF
              · rintro rfl; exact hmemT
          · have hout : ∀ n : ℕ, T.outputSeq us n = List.replicate n true := by
              intro n; induction n with
              | zero => rfl
              | succ n ih =>
                change runVal us n () = List.replicate n true at ih
                simp [OmegaNSSTBase.outputSeq_at, runVal_succ, Valuation.apply_var, us, uT, ih,
                  List.replicate_succ']
            rw [hw']
            refine ⟨fun n => ?_, fun k => ⟨k, by simp [hout]⟩⟩
            rw [hout n]; apply List.ext_getElem (by simp); intro i hi _; simp
        · simp only [hinf, ↓reduceIte] at hw'
          let ss : ωSequence (Bool × Bool) :=
            ⟨fun n => match n with | 0 => (false, false) | k + 1 => (false, w k)⟩
          let us : ωSequence (VarUpdate Unit Bool) := ωSequence.const uF
          refine ⟨ss, us, ⟨⟨by simp [T, ss], fun k => by cases k <;> simp [T, ss, us]⟩, ?_⟩, ?_⟩
          · right; right; ext q
            rw [Filter.not_frequently, Filter.eventually_atTop] at hinf
            obtain ⟨N, hN⟩ := hinf
            constructor
            · intro hq
              obtain ⟨n, hn, rfl⟩ := exists_ge_of_mem_infOcc hq (N + 1)
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
              have hwm : w m = false := by
                cases h : w m
                · rfl
                · exact absurd h (hN m (by omega))
              simp [ss, hwm]
            · rintro rfl; rw [mem_infOcc_iff_forall_exists_ge]; intro M
              let m := max M N
              have hwm : w m = false := by
                cases h : w m
                · rfl
                · exact absurd h (hN m (le_max_right _ _))
              exact ⟨m + 1, by omega, by simp [ss, hwm]⟩
          · have hout : ∀ n : ℕ, T.outputSeq us n = List.replicate n false := by
              intro n; induction n with
              | zero => rfl
              | succ n ih =>
                change runVal us n () = List.replicate n false at ih
                simp [OmegaNSSTBase.outputSeq_at, runVal_succ, Valuation.apply_var, us, uF, ih,
                  List.replicate_succ']
            rw [hw']
            refine ⟨fun n => ?_, fun k => ⟨k, by simp [hout]⟩⟩
            rw [hout n]; apply List.ext_getElem (by simp); intro i hi _; simp
    exact ⟨⟨Bool × Bool, Unit, inferInstance, inferInstance, T,
      Set.Finite.insert _ (Set.finite_singleton _), hT_rel⟩, fun w w₁ w₂ h1 h2 => h1.trans h2.symm⟩
  · rintro ⟨S, X, _, _, T, _, hdet, hrel⟩
    have hw₀ : (ωSequence.const false, ωSequence.const false) ∈ T.rel := by
      rw [hrel]; simp [infManyTrueRel]
    obtain ⟨N, hN⟩ := T.continuous_of_isDeterministic hdet _ _ hw₀ 1
    let v : ωSequence Bool := ⟨fun i => if i < N then false else true⟩
    have hv_inf : ∃ᶠ n in atTop, v n = true := by
      rw [Filter.frequently_atTop]; intro M
      exact ⟨max M N, le_max_left _ _, by simp [v, show ¬ max M N < N by omega]⟩
    have hv_rel : (v, ωSequence.const true) ∈ T.rel := by
      rw [hrel]; simp [infManyTrueRel, hv_inf]
    have hagree : ∀ i < N, v i = (ωSequence.const false) i := fun i hi => by simp [v, hi]
    have hcontra := hN v (ωSequence.const true) hv_rel hagree 0 (by omega)
    simp at hcontra

end RemarkOutputMechanism

end Papers.arxiv_1910_09072
