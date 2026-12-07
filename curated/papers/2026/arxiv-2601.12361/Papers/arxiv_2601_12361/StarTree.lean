module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12361.Semantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Strict-Prenex Nonempty Guards and Uniform Star Trees (Sections 5 & 6)

This module provides two shared building blocks used in the hardness proofs for the polynomial
hierarchy on trees (Section 5) and the exponential hierarchy on acyclic structures (Section 6):

1. **Strict-prenex nonemptiness guards** (`wrapSOFrom`, `wrapNonemptyFrom`, `AltNonempty`):
   prefixing a trace-closed first-order formula with alternating second-order quantifiers
   `∃ X₁. ∀ X₂. … Q_k X_{k+1}` and matching first-order guards `∃ π₀ ∈ X₁. ∀ π₀ ∈ X₂. …`
   is semantically identical to alternating quantification over **nonempty** trace subsets while
   introducing zero extra second-order alternations (`satisfies_wrapSO_wrapNonempty_iff`).
2. **Uniform star trees** (`starTree`): given a branch length `L ≥ 1` and a nonempty list of
   length-`L` finite traces, `starTree L branches` constructs a tree-shaped Kripke structure
   whose trace set is `{ ([] :: b).toTrace | b ∈ branches }` in polynomial time.

## Main definitions

* `wrapSOFrom`, `wrapNonemptyFrom`, `AltSets`, `AltNonempty`: alternating second-order prefixes
  and nonempty-subset semantics.
* `starTree`: uniform-branch-length star tree over a list of finite traces.

## Main results

* `isSigmaK_wrapSO_wrapNonempty`, `closed_wrapSO_wrapNonempty`: alternation count and closure.
* `satisfies_wrapSO_wrapNonempty_iff`: strict-prenex nonempty-guard equivalence.
* `starTree_isTreeShaped`, `mem_traces_starTree_iff`, `computableInPolyTime_starTree`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Turing.MultiTapeTM

/-! ### Duality Preservation of Free Variables -/

/-- Dualizing a Hyper²LTL formula preserves its free trace variables. -/
theorem freeTraceVars_dual (φ : Formula) : φ.dual.freeTraceVars = φ.freeTraceVars :=
  Formula.freeTraceVars_dual φ

/-- Dualizing a Hyper²LTL formula preserves its free set variables. -/
theorem freeSetVars_dual (φ : Formula) : φ.dual.freeSetVars = φ.freeSetVars :=
  Formula.freeSetVars_dual φ

/-! ### Reusable Strict-Prenex Nonempty-Guard Machinery -/

/-- Alternating second-order quantifier prefix starting at block index `b` for `m` blocks,
binding set variables `b + 1, ..., b + m` (disjoint from `globalSetVar = 0`). Block `b` is
existential (`∃`) when `b % 2 = 0` and universal (`∀`) when `b % 2 = 1`. -/
@[expose]
def wrapSOFrom (b : ℕ) : ℕ → Formula → Formula
  | 0, body => body
  | m + 1, body =>
      if b % 2 = 0 then
        .existsSet (b + 1) (wrapSOFrom (b + 1) m body)
      else
        .forallSet (b + 1) (wrapSOFrom (b + 1) m body)

/-- First-order nonemptiness guard prefix matching `wrapSOFrom b m`: quantifies trace variable `0`
over `b + 1, ..., b + m` with matching polarities. When `body` does not use trace variable `0`,
this enforces `(Δ (b + 1)).Nonempty` at each block with zero additional second-order quantifiers.
-/
@[expose]
def wrapNonemptyFrom (b : ℕ) : ℕ → Formula → Formula
  | 0, body => body
  | m + 1, body =>
      if b % 2 = 0 then
        .existsTrace 0 (b + 1) (wrapNonemptyFrom (b + 1) m body)
      else
        .forallTrace 0 (b + 1) (wrapNonemptyFrom (b + 1) m body)

/-- Unconstrained alternating set quantification over `X_{b+1}, ..., X_{b+m} ⊆ T`. -/
@[expose]
def AltSets (T : Set Trace) (b : ℕ) : ℕ → ((ℕ → Set Trace) → Prop) → (ℕ → Set Trace) → Prop
  | 0, P, Δ => P Δ
  | m + 1, P, Δ =>
      if b % 2 = 0 then
        ∃ A ⊆ T, AltSets T (b + 1) m P (Function.update Δ (b + 1) A)
      else
        ∀ A ⊆ T, AltSets T (b + 1) m P (Function.update Δ (b + 1) A)

/-- Nonempty-subset alternating set quantification over `X_{b+1}, ..., X_{b+m} ⊆ T`. -/
@[expose]
def AltNonempty (T : Set Trace) (b : ℕ) : ℕ → ((ℕ → Set Trace) → Prop) → (ℕ → Set Trace) → Prop
  | 0, P, Δ => P Δ
  | m + 1, P, Δ =>
      if b % 2 = 0 then
        ∃ A ⊆ T, A.Nonempty ∧ AltNonempty T (b + 1) m P (Function.update Δ (b + 1) A)
      else
        ∀ A ⊆ T, A.Nonempty → AltNonempty T (b + 1) m P (Function.update Δ (b + 1) A)

/-- Zero-block base case of `AltNonempty`. -/
theorem AltNonempty_zero (T : Set Trace) (b : ℕ) (P : (ℕ → Set Trace) → Prop)
    (Δ : ℕ → Set Trace) : AltNonempty T b 0 P Δ = P Δ := rfl

/-- Step equation of `AltNonempty`. -/
theorem AltNonempty_succ (T : Set Trace) (b m : ℕ) (P : (ℕ → Set Trace) → Prop)
    (Δ : ℕ → Set Trace) :
    AltNonempty T b (m + 1) P Δ =
      if b % 2 = 0 then
        ∃ A ⊆ T, A.Nonempty ∧ AltNonempty T (b + 1) m P (Function.update Δ (b + 1) A)
      else
        ∀ A ⊆ T, A.Nonempty → AltNonempty T (b + 1) m P (Function.update Δ (b + 1) A) := rfl

theorem soQuantifiers_wrapNonemptyFrom (b m : ℕ) (body : Formula) :
    (wrapNonemptyFrom b m body).soQuantifiers = body.soQuantifiers := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    simp only [wrapNonemptyFrom]
    split_ifs <;>
      simp [Formula.soQuantifiers_existsTrace, Formula.soQuantifiers_forallTrace, ih]

theorem soQuantifiers_wrapSOFrom (b m : ℕ) (body : Formula) (hbody : body.soQuantifiers = []) :
    (wrapSOFrom b m body).soQuantifiers =
      (List.range m).map fun i ↦ decide ((b + i) % 2 = 0) := by
  induction m generalizing b with
  | zero => simp [wrapSOFrom, hbody]
  | succ m ih =>
    simp only [wrapSOFrom, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    split_ifs with h
    · simp only [Formula.soQuantifiers_existsSet, h, decide_true, ih (b + 1), List.cons.injEq,
        true_and]
      exact List.map_congr_left fun i _ ↦ by dsimp only [Function.comp_def]; congr 2; omega
    · simp only [Formula.soQuantifiers_forallSet, h, decide_false, ih (b + 1), List.cons.injEq,
        true_and]
      exact List.map_congr_left fun i _ ↦ by dsimp only [Function.comp_def]; congr 2; omega

private theorem countAlternations_altList (b m : ℕ) :
    Formula.countAlternations ((List.range (m + 1)).map fun i ↦ decide ((b + i) % 2 = 0)) = m := by
  induction m generalizing b with
  | zero => simp [Formula.countAlternations_singleton]
  | succ m ih =>
    have hstep :
        ((List.range (m + 2)).map fun i ↦ decide ((b + i) % 2 = 0)) =
          decide (b % 2 = 0) :: decide ((b + 1) % 2 = 0) ::
            ((List.range m).map fun i ↦ decide ((b + 2 + i) % 2 = 0)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and]
      exact List.map_congr_left fun i _ ↦ by congr 2; omega
    have htail :
        decide ((b + 1) % 2 = 0) :: ((List.range m).map fun i ↦ decide ((b + 2 + i) % 2 = 0)) =
          ((List.range (m + 1)).map fun i ↦ decide (((b + 1) + i) % 2 = 0)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and]
      exact List.map_congr_left fun i _ ↦ by congr 2; omega
    have hne : decide (b % 2 = 0) ≠ decide ((b + 1) % 2 = 0) := by
      intro h
      have hiff := decide_eq_decide.mp h
      omega
    rw [hstep, Formula.countAlternations_cons_cons, htail, ih (b + 1)]
    simp [hne]
    omega

/-- `wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1) body)` is in `Σ_k`-Hyper²LTL whenever
`body` has no second-order quantifiers. -/
theorem isSigmaK_wrapSO_wrapNonempty (k : ℕ) (body : Formula) (hbody : body.soQuantifiers = []) :
    (wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1) body)).IsSigmaK k := by
  have hsq := soQuantifiers_wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1) body)
    (by rw [soQuantifiers_wrapNonemptyFrom, hbody])
  constructor
  · simp [Formula.outermostSO_eq, hsq, List.range_succ_eq_map]
  · simp only [Formula.soAlternations_eq, hsq, countAlternations_altList]

theorem freeTraceVars_wrapNonemptyFrom (b m : ℕ) (body : Formula) (h : body.freeTraceVars = []) :
    (wrapNonemptyFrom b m body).freeTraceVars = [] := by
  induction m generalizing b with
  | zero => exact h
  | succ m ih =>
    simp only [wrapNonemptyFrom]
    split_ifs <;>
      simp [Formula.freeTraceVars_existsTrace, Formula.freeTraceVars_forallTrace, ih]

theorem freeTraceVars_wrapSOFrom (b m : ℕ) (body : Formula) :
    (wrapSOFrom b m body).freeTraceVars = body.freeTraceVars := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    simp only [wrapSOFrom]
    split_ifs <;>
      simp [Formula.freeTraceVars_existsSet, Formula.freeTraceVars_forallSet, ih]

theorem mem_freeSetVars_wrapNonemptyFrom (b m : ℕ) (body : Formula) (X : ℕ) :
    X ∈ (wrapNonemptyFrom b m body).freeSetVars ↔
      (b + 1 ≤ X ∧ X ≤ b + m) ∨ X ∈ body.freeSetVars := by
  induction m generalizing b with
  | zero =>
    simp only [wrapNonemptyFrom, Nat.add_zero]
    constructor
    · exact Or.inr
    · rintro (⟨h1, h2⟩ | h)
      · omega
      · exact h
  | succ m ih =>
    simp only [wrapNonemptyFrom]
    split_ifs <;>
      simp only [Formula.freeSetVars_existsTrace, Formula.freeSetVars_forallTrace,
        List.mem_cons, ih (b + 1)] <;>
      exact ⟨fun h ↦ by rcases h with rfl | ⟨h1, h2⟩ | h <;> [left; left; right] <;> omega,
        fun h ↦ by
          rcases h with ⟨h1, h2⟩ | h
          · by_cases hX : X = b + 1
            · exact Or.inl hX
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr h)⟩

theorem mem_freeSetVars_wrapSOFrom (b m : ℕ) (body : Formula) (X : ℕ) :
    X ∈ (wrapSOFrom b m body).freeSetVars ↔
      X ∈ body.freeSetVars ∧ ¬ (b + 1 ≤ X ∧ X ≤ b + m) := by
  induction m generalizing b with
  | zero =>
    simp only [wrapSOFrom, Nat.add_zero]
    exact ⟨fun h ↦ ⟨h, fun ⟨h1, h2⟩ ↦ by omega⟩, fun h ↦ h.1⟩
  | succ m ih =>
    simp only [wrapSOFrom]
    split_ifs <;>
      simp only [Formula.freeSetVars_existsSet, Formula.freeSetVars_forallSet, List.mem_filter,
        bne_iff_ne, ne_eq, ih (b + 1)] <;>
      exact ⟨fun ⟨⟨h, hn⟩, hne⟩ ↦ ⟨h, fun ⟨h1, h2⟩ ↦ hn ⟨by omega, by omega⟩⟩,
        fun ⟨h, hn⟩ ↦ ⟨⟨h, fun ⟨h1, h2⟩ ↦ hn ⟨by omega, by omega⟩⟩,
          fun hX ↦ hn ⟨by omega, by omega⟩⟩⟩

theorem closed_wrapSO_wrapNonempty (k : ℕ) (body : Formula)
    (ht : body.freeTraceVars = [])
    (hs : ∀ X ∈ body.freeSetVars, X ≤ k + 1) :
    (wrapSOFrom 0 (k + 1) (wrapNonemptyFrom 0 (k + 1) body)).Closed := by
  constructor
  · rw [freeTraceVars_wrapSOFrom, freeTraceVars_wrapNonemptyFrom _ _ _ ht]
  · intro X hX
    rw [mem_freeSetVars_wrapSOFrom, mem_freeSetVars_wrapNonemptyFrom] at hX
    rcases hX with ⟨h1 | h2, hnot⟩
    · exact absurd h1 hnot
    · have hle := hs X h2
      by_cases h0 : X = 0
      · exact h0
      · omega

theorem satisfies_wrapSOFrom (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace) (b m : ℕ)
    (φ : Formula) :
    Formula.satisfies T ρ Δ (wrapSOFrom b m φ) ↔
      AltSets T b m (fun Δ' ↦ Formula.satisfies T ρ Δ' φ) Δ := by
  induction m generalizing b Δ with
  | zero => rfl
  | succ m ih =>
    simp only [wrapSOFrom, AltSets]
    split_ifs
    · exact exists_congr fun A ↦ and_congr_right fun _ ↦ ih (Function.update Δ (b + 1) A) (b + 1)
    · exact forall₂_congr fun A _ ↦ ih (Function.update Δ (b + 1) A) (b + 1)

private theorem altSets_congr_of_lt {T : Set Trace} {b m : ℕ} {P Q : (ℕ → Set Trace) → Prop}
    {Δ : ℕ → Set Trace} (h : ∀ Δ', (∀ v ≤ b, Δ' v = Δ v) → (P Δ' ↔ Q Δ')) :
    AltSets T b m P Δ ↔ AltSets T b m Q Δ := by
  induction m generalizing b Δ with
  | zero => exact h Δ fun _ _ ↦ rfl
  | succ m ih =>
    simp only [AltSets]
    split_ifs
    · refine exists_congr fun A ↦ and_congr_right fun _ ↦ ih fun Δ' hΔ' ↦ h Δ' fun v hv ↦ ?_
      rw [hΔ' v (by omega), Function.update_of_ne (by omega)]
    · refine forall₂_congr fun A _ ↦ ih fun Δ' hΔ' ↦ h Δ' fun v hv ↦ ?_
      rw [hΔ' v (by omega), Function.update_of_ne (by omega)]

private theorem altSets_and {T : Set Trace} {b m : ℕ} {P : Prop} {Q : (ℕ → Set Trace) → Prop}
    {Δ : ℕ → Set Trace} :
    AltSets T b m (fun Δ' ↦ P ∧ Q Δ') Δ ↔ P ∧ AltSets T b m Q Δ := by
  induction m generalizing b Δ with
  | zero => rfl
  | succ m ih =>
    simp only [AltSets]
    split_ifs
    · simp only [ih]
      exact ⟨fun ⟨A, hA, hP, hQ⟩ ↦ ⟨hP, A, hA, hQ⟩, fun ⟨hP, A, hA, hQ⟩ ↦ ⟨A, hA, hP, hQ⟩⟩
    · simp only [ih]
      exact ⟨fun h ↦ ⟨(h ∅ (Set.empty_subset T)).1, fun A hA ↦ (h A hA).2⟩,
        fun ⟨hP, hQ⟩ A hA ↦ ⟨hP, hQ A hA⟩⟩

private theorem altSets_imp {T : Set Trace} {b m : ℕ} {P : Prop} {Q : (ℕ → Set Trace) → Prop}
    {Δ : ℕ → Set Trace} :
    AltSets T b m (fun Δ' ↦ P → Q Δ') Δ ↔ (P → AltSets T b m Q Δ) := by
  induction m generalizing b Δ with
  | zero => rfl
  | succ m ih =>
    simp only [AltSets]
    split_ifs
    · simp only [ih]
      constructor
      · rintro ⟨A, hA, hQ⟩ hP; exact ⟨A, hA, hQ hP⟩
      · intro h
        by_cases hP : P
        · obtain ⟨A, hA, hQ⟩ := h hP
          exact ⟨A, hA, fun _ ↦ hQ⟩
        · exact ⟨∅, Set.empty_subset T, fun hp ↦ absurd hp hP⟩
    · simp only [ih]
      exact ⟨fun h hP A hA ↦ h A hA hP, fun h A hA hP ↦ h hP A hA⟩

theorem satisfies_wrapNonemptyFrom_indep (T : Set Trace) (b m : ℕ) (body : Formula)
    (ht : body.freeTraceVars = []) (ρ₁ ρ₂ : ℕ → Trace) (Δ : ℕ → Set Trace) :
    Formula.satisfies T ρ₁ Δ (wrapNonemptyFrom b m body) ↔
      Formula.satisfies T ρ₂ Δ (wrapNonemptyFrom b m body) :=
  Formula.satisfies_congr
    (fun v hv ↦ by rw [freeTraceVars_wrapNonemptyFrom b m body ht] at hv; simp at hv)
    (fun _ _ ↦ rfl)

/-- **Strict-prenex nonempty-guard equivalence**: wrapping a trace-closed body `body` inside
`wrapSOFrom b m (wrapNonemptyFrom b m body)` is semantically identical to alternating nonempty
subset quantification `AltNonempty T b m` over `X_{b+1}, ..., X_{b+m} ⊆ T`. -/
theorem satisfies_wrapSO_wrapNonempty_iff (T : Set Trace) (ρ : ℕ → Trace) (Δ : ℕ → Set Trace)
    (b m : ℕ) (body : Formula) (ht : body.freeTraceVars = []) :
    Formula.satisfies T ρ Δ (wrapSOFrom b m (wrapNonemptyFrom b m body)) ↔
      AltNonempty T b m (fun Δ' ↦ Formula.satisfies T ρ Δ' body) Δ := by
  rw [satisfies_wrapSOFrom]
  induction m generalizing b Δ with
  | zero => rfl
  | succ m ih =>
    simp only [AltSets, AltNonempty, wrapNonemptyFrom]
    split_ifs with hb
    · refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
      have hcongr : AltSets T (b + 1) m
            (fun Δ' ↦ Formula.satisfies T ρ Δ' (.existsTrace 0 (b + 1)
              (wrapNonemptyFrom (b + 1) m body))) (Function.update Δ (b + 1) A) ↔
          AltSets T (b + 1) m
            (fun Δ' ↦ A.Nonempty ∧ Formula.satisfies T ρ Δ' (wrapNonemptyFrom (b + 1) m body))
            (Function.update Δ (b + 1) A) := by
        refine altSets_congr_of_lt fun Δ' hΔ' ↦ ?_
        have hEq : Δ' (b + 1) = A := by rw [hΔ' (b + 1) le_rfl, Function.update_self]
        simp only [Formula.satisfies_existsTrace, hEq]
        constructor
        · rintro ⟨t, htA, hsat⟩
          exact ⟨⟨t, htA⟩, (satisfies_wrapNonemptyFrom_indep T (b + 1) m body ht _ _ _).mp hsat⟩
        · rintro ⟨⟨t, htA⟩, hsat⟩
          exact ⟨t, htA, (satisfies_wrapNonemptyFrom_indep T (b + 1) m body ht _ _ _).mpr hsat⟩
      rw [hcongr, altSets_and, ih]
    · refine forall₂_congr fun A _ ↦ ?_
      have hcongr : AltSets T (b + 1) m
            (fun Δ' ↦ Formula.satisfies T ρ Δ' (.forallTrace 0 (b + 1)
              (wrapNonemptyFrom (b + 1) m body))) (Function.update Δ (b + 1) A) ↔
          AltSets T (b + 1) m
            (fun Δ' ↦ A.Nonempty → Formula.satisfies T ρ Δ' (wrapNonemptyFrom (b + 1) m body))
            (Function.update Δ (b + 1) A) := by
        refine altSets_congr_of_lt fun Δ' hΔ' ↦ ?_
        have hEq : Δ' (b + 1) = A := by rw [hΔ' (b + 1) le_rfl, Function.update_self]
        simp only [Formula.satisfies_forallTrace, hEq]
        constructor
        · rintro hall ⟨t, htA⟩
          exact (satisfies_wrapNonemptyFrom_indep T (b + 1) m body ht _ _ _).mp (hall t htA)
        · intro himp t htA
          exact (satisfies_wrapNonemptyFrom_indep T (b + 1) m body ht _ _ _).mpr (himp ⟨t, htA⟩)
      rw [hcongr, altSets_imp, ih]

theorem altNonempty_congr {T : Set Trace} {b m : ℕ} {P Q : (ℕ → Set Trace) → Prop}
    {Δ : ℕ → Set Trace}
    (h : ∀ Δ', (∀ i < m, (Δ' (b + 1 + i)).Nonempty ∧ Δ' (b + 1 + i) ⊆ T) →
      (∀ v ≤ b, Δ' v = Δ v) → (P Δ' ↔ Q Δ')) :
    AltNonempty T b m P Δ ↔ AltNonempty T b m Q Δ := by
  induction m generalizing b Δ with
  | zero => exact h Δ (fun _ hi ↦ by omega) (fun _ _ ↦ rfl)
  | succ m ih =>
    simp only [AltNonempty]
    split_ifs
    · refine exists_congr fun A ↦ and_congr_right fun hAT ↦ and_congr_right fun hAne ↦
        ih fun Δ' hne hle ↦ h Δ' (fun i hi ↦ ?_) (fun v hv ↦ ?_)
      · cases i with
        | zero =>
          have hEq : Δ' (b + 1) = A := by rw [hle (b + 1) le_rfl, Function.update_self]
          simpa [hEq] using ⟨hAne, hAT⟩
        | succ j =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hne j (by omega)
      · rw [hle v (by omega), Function.update_of_ne (by omega)]
    · refine forall₂_congr fun A hAT ↦ imp_congr_right fun hAne ↦
        ih fun Δ' hne hle ↦ h Δ' (fun i hi ↦ ?_) (fun v hv ↦ ?_)
      · cases i with
        | zero =>
          have hEq : Δ' (b + 1) = A := by rw [hle (b + 1) le_rfl, Function.update_self]
          simpa [hEq] using ⟨hAne, hAT⟩
        | succ j =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hne j (by omega)
      · rw [hle v (by omega), Function.update_of_ne (by omega)]

/-! ### Uniform Star Trees -/

/-- Length of a flattened uniform-length list of lists. -/
theorem length_flatten_eq_mul {α : Type*} {L : ℕ} {ls : List (List α)}
    (hlen : ∀ b ∈ ls, b.length = L) :
    ls.flatten.length = ls.length * L := by
  induction ls with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      hlen b List.mem_cons_self, ih (fun c hc ↦ hlen c (.tail _ hc))]
    ring

/-- Indexing into a flattened uniform-length list of lists. -/
theorem getElem_flatten_uniform {α : Type*} {L : ℕ} {ls : List (List α)}
    (hlen : ∀ b ∈ ls, b.length = L) {i j : ℕ} (hi : i < ls.length) (hj : j < L) :
    ls.flatten[i * L + j]'(by
      rw [length_flatten_eq_mul hlen]
      calc i * L + j < i * L + L := by omega
        _ = (i + 1) * L := by ring
        _ ≤ ls.length * L := Nat.mul_le_mul_right L hi) =
      (ls[i]'hi)[j]'(by rw [hlen _ (List.getElem_mem hi)]; exact hj) := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    have hb : b.length = L := hlen b List.mem_cons_self
    cases i with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ i =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hb]; nlinarith)]
      have hidx : (i + 1) * L + j - b.length = i * L + j := by
        rw [hb, Nat.add_mul, Nat.one_mul]; omega
      simp only [hidx]
      exact ih (fun c hc ↦ hlen c (.tail _ hc)) (by simpa using hi)

/-- Uniform star tree of branch length `L` (`1 ≤ L`) over a list `branches` of finite traces:
state `0` is the unlabeled root, and branch `i` occupies states `1 + i * L + j` (`0 ≤ j < L`)
with a self-loop on its leaf `1 + i * L + (L - 1)`. -/
@[expose]
def starTree (L : ℕ) (branches : List FinTrace) : KripkeStructure where
  init := 0
  edges :=
    (List.range branches.length).flatMap fun i ↦
      (0, 1 + i * L) ::
        (((List.range (L - 1)).map fun j ↦ (1 + i * L + j, 1 + i * L + j + 1)) ++
          [(1 + i * L + (L - 1), 1 + i * L + (L - 1))])
  labels := [] :: branches.flatten

private theorem mem_edges_starTree_iff (L : ℕ) (branches : List FinTrace) (u v : ℕ) :
    (u, v) ∈ (starTree L branches).edges ↔
      ∃ i < branches.length,
        (u = 0 ∧ v = 1 + i * L) ∨
        (∃ j < L - 1, u = 1 + i * L + j ∧ v = 1 + i * L + j + 1) ∨
        (u = 1 + i * L + (L - 1) ∧ v = 1 + i * L + (L - 1)) := by
  simp only [starTree, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_append,
    List.mem_map, List.not_mem_nil, or_false, Prod.mk.injEq]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro (h | ⟨j, hj, h1, h2⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, hj, h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨j, hj, h1, h2⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, hj, h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr h)

private theorem strictEdge_lt_starTree {L : ℕ} {branches : List FinTrace} {u v : ℕ}
    (h : (starTree L branches).StrictEdge u v) : u < v := by
  rcases h with ⟨he, hne⟩
  rw [mem_edges_starTree_iff] at he
  rcases he with ⟨i, _, ⟨rfl, rfl⟩ | ⟨j, _, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · omega
  · omega
  · exact absurd rfl hne

private theorem transGen_strictEdge_lt_starTree {L : ℕ} {branches : List FinTrace} {u v : ℕ}
    (h : Relation.TransGen (starTree L branches).StrictEdge u v) : u < v := by
  induction h with
  | single h1 => exact strictEdge_lt_starTree h1
  | tail _ h2 ih => exact Nat.lt_trans ih (strictEdge_lt_starTree h2)

/-- Every uniform star tree with `1 ≤ L` and `branches ≠ []` is tree-shaped. -/
theorem starTree_isTreeShaped {L : ℕ} {branches : List FinTrace} (hL : 1 ≤ L)
    (hne : branches ≠ []) (hlen : ∀ b ∈ branches, b.length = L) :
    (starTree L branches).IsTreeShaped := by
  have hm : 1 ≤ branches.length := List.length_pos_iff.mpr hne
  have hN : (starTree L branches).numStates = 1 + branches.length * L := by
    simp only [KripkeStructure.numStates_eq, starTree, List.length_cons,
    length_flatten_eq_mul hlen]
    omega
  have hwf : (starTree L branches).WellFormed := by
    refine ⟨by rw [hN]; simp [starTree], ?_, ?_⟩
    · intro ⟨u, v⟩ he
      rw [mem_edges_starTree_iff] at he
      rw [hN]
      rcases he with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hmul : i * L + L ≤ branches.length * L := by
          have := Nat.mul_le_mul_right L hi; rwa [Nat.succ_mul] at this
        constructor <;> (dsimp only; omega)
      · have hmul : i * L + L ≤ branches.length * L := by
          have := Nat.mul_le_mul_right L hi; rwa [Nat.succ_mul] at this
        constructor <;> (dsimp only; omega)
      · have hmul : i * L + L ≤ branches.length * L := by
          have := Nat.mul_le_mul_right L hi; rwa [Nat.succ_mul] at this
        constructor <;> (dsimp only; omega)
    · intro s hs
      rw [hN] at hs
      by_cases hs0 : s = 0
      · subst hs0
        exact ⟨1, (mem_edges_starTree_iff _ _ _ _).mpr ⟨0, by omega, Or.inl ⟨rfl, by simp⟩⟩⟩
      · let i := (s - 1) / L
        let j := (s - 1) % L
        have hdiv : i * L + j = s - 1 := by
          simpa [i, j, Nat.mul_comm] using Nat.div_add_mod (s - 1) L
        have hj : j < L := Nat.mod_lt _ (by omega)
        have hi : i < branches.length := by
          have : i * L < branches.length * L := by omega
          exact (Nat.mul_lt_mul_right (by omega : 0 < L)).mp this
        by_cases hjlt : j < L - 1
        · refine ⟨s + 1, (mem_edges_starTree_iff _ _ _ _).mpr
            ⟨i, hi, Or.inr (Or.inl ⟨j, hjlt, by omega, by omega⟩)⟩⟩
        · refine ⟨s, (mem_edges_starTree_iff _ _ _ _).mpr
            ⟨i, hi, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩⟩
  have hself : ∀ s, (s, s) ∈ (starTree L branches).edges →
      ∀ s', (s, s') ∈ (starTree L branches).edges → s' = s := by
    intro s hss s' hss'
    rw [mem_edges_starTree_iff] at hss hss'
    rcases hss with ⟨i, hi, ⟨h0, h1⟩ | ⟨j, _, h1, h2⟩ | ⟨hs, _⟩⟩
    · omega
    · omega
    · rcases hss' with ⟨i', hi', ⟨h0, _⟩ | ⟨j', hj', h1, _⟩ | ⟨_, h2⟩⟩
      · omega
      · have hmod : (1 + i * L + (L - 1) - 1) % L = (1 + i' * L + j' - 1) % L := by
          rw [← hs, h1]
        have hL1 : (i * L + (L - 1)) % L = L - 1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hL2 : (i' * L + j') % L = j' := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have : L - 1 = j' := by
          have h1' : 1 + i * L + (L - 1) - 1 = i * L + (L - 1) := by omega
          have h2' : 1 + i' * L + j' - 1 = i' * L + j' := by omega
          rw [h1', h2', hL1, hL2] at hmod
          exact hmod
        omega
      · omega
  refine ⟨⟨hwf, fun s hcyc ↦ Nat.lt_irrefl s (transGen_strictEdge_lt_starTree hcyc), hself⟩,
    ?_, ?_, ?_⟩
  · intro s' hs' hne0
    rw [hN] at hs'
    simp only [starTree] at hne0
    let i := (s' - 1) / L
    let j := (s' - 1) % L
    have hdiv : i * L + j = s' - 1 := by
      simpa [i, j, Nat.mul_comm] using Nat.div_add_mod (s' - 1) L
    have hj : j < L := Nat.mod_lt _ (by omega)
    have hi : i < branches.length := by
      have : i * L < branches.length * L := by omega
      exact (Nat.mul_lt_mul_right (by omega : 0 < L)).mp this
    by_cases hj0 : j = 0
    · refine ⟨0, ⟨by omega, (mem_edges_starTree_iff _ _ _ _).mpr
        ⟨i, hi, Or.inl ⟨rfl, by omega⟩⟩⟩, ?_⟩
      rintro u ⟨hune, hue⟩
      rw [mem_edges_starTree_iff] at hue
      rcases hue with ⟨i', _, ⟨rfl, _⟩ | ⟨j', hj', rfl, hv⟩ | ⟨rfl, rfl⟩⟩
      · rfl
      · have hmod : (s' - 1) % L = (i' * L + (j' + 1)) % L := by congr 1; omega
        have hR : (i' * L + (j' + 1)) % L = j' + 1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hR] at hmod; omega
      · exact absurd rfl hune
    · refine ⟨s' - 1, ⟨by omega, (mem_edges_starTree_iff _ _ _ _).mpr
        ⟨i, hi, Or.inr (Or.inl ⟨j - 1, by omega, by omega, by omega⟩)⟩⟩, ?_⟩
      rintro u ⟨hune, hue⟩
      rw [mem_edges_starTree_iff] at hue
      rcases hue with ⟨i', _, ⟨rfl, hv⟩ | ⟨j', _, rfl, hv⟩ | ⟨rfl, rfl⟩⟩
      · have hmod : (s' - 1) % L = (i' * L) % L := by congr 1; omega
        rw [Nat.mul_mod_left] at hmod; omega
      · omega
      · exact absurd rfl hune
  · intro s _ h0
    change (s, 0) ∈ (starTree L branches).edges at h0
    rw [mem_edges_starTree_iff] at h0
    rcases h0 with ⟨_, _, ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩⟩ <;> omega
  · intro s hs
    constructor
    · exact hself s
    · intro hall
      obtain ⟨s', hs'⟩ := hwf.2.2 s hs
      rwa [hall s' hs'] at hs'

/-- Exact trace characterization of `starTree L branches`: its traces are precisely
`FinTrace.toTrace ([] :: b)` for `b ∈ branches`. -/
theorem mem_traces_starTree_iff {L : ℕ} {branches : List FinTrace} (hL : 1 ≤ L)
    (hlen : ∀ b ∈ branches, b.length = L) (t : Trace) :
    t ∈ (starTree L branches).traces ↔ ∃ b ∈ branches, t = FinTrace.toTrace ([] :: b) := by
  constructor
  · rintro ⟨p, ⟨hp0, hpstep⟩, rfl⟩
    simp only [starTree] at hp0
    have hstep0 := hpstep 0
    rw [hp0, KripkeStructure.hasEdge_iff, mem_edges_starTree_iff] at hstep0
    rcases hstep0 with ⟨i, hi, ⟨_, hp1⟩ | ⟨_, _, h0, _⟩ | ⟨h0, _⟩⟩
    · have hp_eq : ∀ n, p n = if n = 0 then 0 else 1 + i * L + min (n - 1) (L - 1) := by
        intro n
        induction n with
        | zero => simp [hp0]
        | succ n ih =>
          have hst := hpstep n
          rw [KripkeStructure.hasEdge_iff, mem_edges_starTree_iff] at hst
          cases n with
          | zero => simp [hp1]
          | succ m =>
            rw [ih] at hst
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hst ⊢
            rcases hst with ⟨i', _, ⟨h0, _⟩ | ⟨j', hj', hu, hv⟩ | ⟨hu, hv⟩⟩
            · omega
            · have hmod : (i * L + min m (L - 1)) % L = (i' * L + j') % L := by
                congr 1; omega
              rw [Nat.add_comm (i * L), Nat.mul_comm i L, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega),
                Nat.add_comm (i' * L), Nat.mul_comm i' L, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega)] at hmod
              omega
            · have hmod : (i * L + min m (L - 1)) % L = (i' * L + (L - 1)) % L := by
                congr 1; omega
              rw [Nat.add_comm (i * L), Nat.mul_comm i L, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega),
                Nat.add_comm (i' * L), Nat.mul_comm i' L, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega)] at hmod
              omega
      refine ⟨branches[i]'hi, List.getElem_mem hi, ?_⟩
      funext n
      ext a
      simp only [KripkeStructure.mem_traceOfPath_iff, FinTrace.mem_toTrace_iff,
        hp_eq n, starTree]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          List.length_cons, hlen _ (List.getElem_mem hi)]
        have hlt : 1 + i * L + min m (L - 1) < ([] :: branches.flatten).length := by
          simp only [List.length_cons, length_flatten_eq_mul hlen]
          have hmin : min m (L - 1) ≤ L - 1 := Nat.min_le_right m (L - 1)
          have hmul : (i + 1) * L ≤ branches.length * L := Nat.mul_le_mul_right L hi
          have hmul' : i * L + L ≤ branches.length * L := by rwa [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have hidx : 1 + i * L + min m (L - 1) = (i * L + min m (L - 1)) + 1 := by omega
        have hmin : min (m + 1) L = min m (L - 1) + 1 := by omega
        have hlt2 : min m (L - 1) + 1 < ([] :: branches[i]'hi).length := by
          simp [hlen _ (List.getElem_mem hi)]; omega
        rw [hmin, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2, Option.getD_some,
          Option.getD_some]
        simp only [hidx, List.getElem_cons_succ]
        rw [getElem_flatten_uniform hlen hi (by omega)]
    · omega
    · omega
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    let p : ℕ → ℕ := fun n ↦ if n = 0 then 0 else 1 + i * L + min (n - 1) (L - 1)
    refine ⟨p, ⟨rfl, fun n ↦ ?_⟩, ?_⟩
    · rw [KripkeStructure.hasEdge_iff, mem_edges_starTree_iff]
      cases n with
      | zero => exact ⟨i, hi, Or.inl ⟨rfl, by simp [p]⟩⟩
      | succ m =>
        by_cases hm : m < L - 1
        · exact ⟨i, hi, Or.inr (Or.inl ⟨m, hm, by simp [p]; omega, by simp [p]; omega⟩)⟩
        · exact ⟨i, hi, Or.inr (Or.inr ⟨by simp [p]; omega, by simp [p]; omega⟩)⟩
    · funext n
      ext a
      simp only [KripkeStructure.mem_traceOfPath_iff, FinTrace.mem_toTrace_iff,
        p, starTree]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          List.length_cons, hlen _ (List.getElem_mem hi)]
        have hlt : 1 + i * L + min m (L - 1) < ([] :: branches.flatten).length := by
          simp only [List.length_cons, length_flatten_eq_mul hlen]
          have hmin : min m (L - 1) ≤ L - 1 := Nat.min_le_right m (L - 1)
          have hmul : (i + 1) * L ≤ branches.length * L := Nat.mul_le_mul_right L hi
          have hmul' : i * L + L ≤ branches.length * L := by rwa [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have hidx : 1 + i * L + min m (L - 1) = (i * L + min m (L - 1)) + 1 := by omega
        have hmin : min (m + 1) L = min m (L - 1) + 1 := by omega
        have hlt2 : min m (L - 1) + 1 < ([] :: branches[i]'hi).length := by
          simp [hlen _ (List.getElem_mem hi)]; omega
        rw [hmin, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2, Option.getD_some,
          Option.getD_some]
        simp only [hidx, List.getElem_cons_succ]
        rw [getElem_flatten_uniform hlen hi (by omega)]

/-- `starTree` is computable in polynomial time from unary `L` and framed branch list `branches`.
-/
theorem computableInPolyTime_starTree :
    ComputableInPolyTime (fun p : ℕ × List FinTrace ↦ starTree p.1 p.2)
      (encPair encUnary (encList encFinTrace)) encKripke := by
  let encIn := encPair encUnary (encList encFinTrace)
  have hL := ComputableInPolyTime.fst encUnary (encList encFinTrace)
  have hB := ComputableInPolyTime.snd encUnary (encList encFinTrace)
  have hLabels : ComputableInPolyTime (fun p : ℕ × List FinTrace ↦ ([] : List ℕ) :: p.2.flatten)
      encIn (encList (encList encNat)) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.const [])
      ((ComputableInPolyTime.flatten (encList encNat)).comp hB)
  have hEdges : ComputableInPolyTime (fun p : ℕ × List FinTrace ↦ (starTree p.1 p.2).edges)
      encIn (encList (encPair encNat encNat)) := by
    have hLen : ComputableInPolyTime (fun p : ℕ × List FinTrace ↦ p.2.length) encIn encUnary :=
      (ComputableInPolyTime.length_list encFinTrace).comp hB
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hLen) ?_
    let encPI := encPair encIn encUnary
    have hP := ComputableInPolyTime.fst encIn encUnary
    have hI := ComputableInPolyTime.snd encIn encUnary
    have hL' := hL.comp hP
    have hBaseU := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mul' hI hL')
    have hBaseB := ComputableInPolyTime.unary_to_binary.comp hBaseU
    have hRootEdge := (ComputableInPolyTime.const (encOut := encNat) 0).prod hBaseB
    have hL1 := ComputableInPolyTime.unary_sub' hL' (ComputableInPolyTime.const 1)
    have hChain : ComputableInPolyTime
        (fun q : (ℕ × List FinTrace) × ℕ ↦
          (List.range (q.1.1 - 1)).map fun j ↦
            (1 + q.2 * q.1.1 + j, 1 + q.2 * q.1.1 + j + 1))
        encPI (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL1) ?_
      have hQ := ComputableInPolyTime.fst encPI encUnary
      have hJ := ComputableInPolyTime.snd encPI encUnary
      have hU := ComputableInPolyTime.unary_add' (hBaseU.comp hQ) hJ
      have hV := ComputableInPolyTime.unary_add' hU (ComputableInPolyTime.const 1)
      exact (ComputableInPolyTime.unary_to_binary.comp hU).prod
        (ComputableInPolyTime.unary_to_binary.comp hV)
    have hLeafU := ComputableInPolyTime.unary_add' hBaseU hL1
    have hLeafB := ComputableInPolyTime.unary_to_binary.comp hLeafU
    have hLeafEdge := hLeafB.prod hLeafB
    have hTail := ComputableInPolyTime.listAppend' hChain
      (ComputableInPolyTime.cons' hLeafEdge (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.cons' hRootEdge hTail
  exact ((ComputableInPolyTime.const (encOut := encNat) 0).prod
    (hEdges.prod hLabels)).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2601_12361
