module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios V. Pitsiladis, Petros S.
   Stefaneas, "A logical framework to model software development by multiple agents following a
   common specification", arXiv:2211.01341, https://arxiv.org/abs/2211.01341, DOI:
   https://doi.org/10.1093/logcom/exad030. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01341.Translation
import Mathlib.Data.Bool.Basic

/-!
# Non-Vacuity Witnesses, Counterexamples, and Sharpness Results

This module provides concrete intended-domain constructions over the finite alphabet `Bool`
(so the string set `List Bool` is countably infinite, matching `main.tex:159`) strictly under
standard Lean axioms:

## Main results

* `exists_evolving_mature_pair`: concrete non-degenerate joint-hypothesis non-vacuity witness
  with two distinct worlds `w₁ ≠ w₂`, disjoint non-empty program and hypothesis subsets
  `P ∩ H = {[]}`, and time-evolving generators `γ, δ` that are immature at stage `0` and achieve
  maturity from stage `1` onward.
* `exists_mature_not_translatable_of_overlap` and
  `exists_achievesMaturity_not_eventually_translatable_of_overlap`: public counterexamples
  demonstrating that the literal Main Theorem (`main.tex:412-414`) and Final Corollary
  (`main.tex:442-447`) fail without disjointness of non-empty programs and hypotheses
  (`P ∩ H ⊆ {[]}`), even over proper subsets `P ⊂ List Bool`, `H ⊂ List Bool` and linear-order
  semantical frameworks.
* `exists_nonantisymm_only_reverse_translatable`: sharpness witness showing that when `γ` has a
  non-antisymmetric simulation preorder with a valid program bisimilar to `⊥` while `δ` has an
  antisymmetric preorder, no forward translation `γ → δ` exists (in particular, the piecewise
  formula in `main.tex:429-433` fails `f(e) = e`), whereas the reverse translation `δ → γ` exists.
* `exists_theory_not_subset_lang`: concrete witness for the remark at `main.tex:312` that without
  correctness, `T^{w,δ,K}_n` need not be a subset of `L^{w,δ}_n`.
-/

public section

namespace Papers.arxiv_2211_01341

/-! ### Helper Constructors for Concrete Frameworks and Truth Assignments -/

/-- Semantical framework over `Bool` with standard linear order (`false < true`, `⊥ = false`),
marking programs satisfying a decidable predicate `valid` as `true` and all others as `false`. -/
private def boolLinearFramework {α : Type*} {P : Set (List α)} {hP : [] ∈ P}
    (valid : List α → Bool) (hvalid_empty : valid [] = false) :
    SemanticalFramework.{_, 0} P hP where
  Carrier := Bool
  preorder := inferInstance
  orderBot := inferInstance
  interp p := valid p.1
  interp_empty := hvalid_empty

private theorem boolLinearFramework_bot_ne {α : Type*} {P : Set (List α)} {hP : [] ∈ P}
    {valid : List α → Bool} {hvalid_empty : valid [] = false} {p : P}
    (h : valid p.1 = true) :
    (⊥ : (boolLinearFramework (hP := hP) valid hvalid_empty).Carrier) ≠
      (boolLinearFramework (hP := hP) valid hvalid_empty).interp p := by
  change (false : Bool) ≠ valid p.1
  rw [h]
  decide

/-- Two-element type equipped with the indiscrete preorder (`bot ≤ valid` and `valid ≤ bot`) with
minimum element `bot`, witnessing non-antisymmetry cleanly without conflicting with `Bool`. -/
private inductive IndiscreteTwo : Type
  | bot
  | valid
  deriving DecidableEq

private local instance instPreorderIndiscreteTwo : Preorder IndiscreteTwo where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

private local instance instOrderBotIndiscreteTwo : OrderBot IndiscreteTwo where
  bot := IndiscreteTwo.bot
  bot_le _ := trivial

/-- Non-antisymmetric semantical framework over `IndiscreteTwo` with the indiscrete preorder
(`⊥ = IndiscreteTwo.bot`), in which `IndiscreteTwo.valid ≠ ⊥` yet `IndiscreteTwo.valid ≤ ⊥`. -/
private def indiscreteFramework {α : Type*} {P : Set (List α)} {hP : [] ∈ P}
    (valid : List α → Bool) (hvalid_empty : valid [] = false) :
    SemanticalFramework.{_, 0} P hP where
  Carrier := IndiscreteTwo
  preorder := inferInstance
  orderBot := inferInstance
  interp p := if valid p.1 then IndiscreteTwo.valid else IndiscreteTwo.bot
  interp_empty := by
    change (if valid [] then IndiscreteTwo.valid else IndiscreteTwo.bot) = IndiscreteTwo.bot
    rw [hvalid_empty]
    rfl

private theorem indiscreteFramework_bot_ne {α : Type*} {P : Set (List α)} {hP : [] ∈ P}
    {valid : List α → Bool} {hvalid_empty : valid [] = false} {p : P}
    (h : valid p.1 = true) :
    (⊥ : (indiscreteFramework (hP := hP) valid hvalid_empty).Carrier) ≠
      (indiscreteFramework (hP := hP) valid hvalid_empty).interp p := by
  change IndiscreteTwo.bot ≠ (if valid p.1 then IndiscreteTwo.valid else IndiscreteTwo.bot)
  rw [h]
  decide

/-- Build a truth assignment on `H` from a total map `List α → Cslib.Logic.Kleene.Value`
vanishing on `[]`. -/
private def mkTruth {α : Type*} {H : Set (List α)} {hH : [] ∈ H}
    (f : List α → Cslib.Logic.Kleene.Value) (hempty : f [] = .unknown) :
    TruthAssignment H hH where
  toFun s := f s.1
  map_empty := hempty

/-! ### 1. Intended-Domain Non-Vacuity Witness (Evolving Generators, Two Worlds) -/

section NonVacuity

private def evP : Set (List Bool) := {[], [false], [false, false]}
private def evH : Set (List Bool) := {[], [true], [true, true]}

private theorem empty_mem_evP : [] ∈ evP := Or.inl rfl
private theorem empty_mem_evH : [] ∈ evH := Or.inl rfl

private theorem evP_inter_evH : ∀ x, x ∈ evP → x ∈ evH → x = [] := by
  intro x hxP hxH
  rcases hxP with rfl | rfl | rfl
  · rfl
  · rcases hxH with h | h | h <;> cases h
  · rcases hxH with h | h | h <;> cases h

private def evProgγ : evP := ⟨[false], Or.inr (Or.inl rfl)⟩
private def evProgδ : evP := ⟨[false, false], Or.inr (Or.inr rfl)⟩
private def evHypγ : evH := ⟨[true], Or.inr (Or.inl rfl)⟩
private def evHypδ : evH := ⟨[true, true], Or.inr (Or.inr rfl)⟩
private def evEmptyP : evP := ⟨[], empty_mem_evP⟩
private def evEmptyH : evH := ⟨[], empty_mem_evH⟩

/-- Generator `γ`: outputs empty program/hypothesis at stage `0` (`[]` history), then switches to
`(evProgγ, evHypγ, false)` once any evidence is observed. -/
private def evGenγ : ProgramGenerator evP evH Bool Bool
  | [] => (evEmptyP, evEmptyH, false)
  | _ :: _ => (evProgγ, evHypγ, false)

/-- Generator `δ`: outputs empty program/hypothesis at stage `0`, then switches to
`(evProgδ, evHypδ, true)` once any evidence is observed. -/
private def evGenδ : ProgramGenerator evP evH Bool Bool
  | [] => (evEmptyP, evEmptyH, true)
  | _ :: _ => (evProgδ, evHypδ, true)

private def evFwγ : SemanticalFramework.{0, 0} evP empty_mem_evP :=
  boolLinearFramework (fun p ↦ decide (p = [false])) rfl

private def evFwδ : SemanticalFramework.{0, 0} evP empty_mem_evP :=
  boolLinearFramework (fun p ↦ decide (p = [false, false])) rfl

private def evTruthγ : TruthAssignment evH empty_mem_evH :=
  mkTruth (fun s ↦ if s = [true] then .true else if s = [true, true] then .false else .unknown) rfl

private def evTruthδ : TruthAssignment evH empty_mem_evH :=
  mkTruth (fun s ↦ if s = [true, true] then .true else if s = [true] then .false else .unknown) rfl

/-- World 1: emits evidence `false` at stage `0` and `true` thereafter. -/
private def evWorld₁ : PossibleWorld.{0, 0, 0, 0} evP evH empty_mem_evP empty_mem_evH Bool Bool
  | (_, _, false, n) => (evFwγ, evTruthγ, decide (0 < n))
  | (_, _, true, n) => (evFwδ, evTruthδ, decide (0 < n))

/-- World 2: distinct from `evWorld₁` (always emits evidence `true`), sharing the same validity
and truth semantics. -/
private def evWorld₂ : PossibleWorld.{0, 0, 0, 0} evP evH empty_mem_evP empty_mem_evH Bool Bool
  | (_, _, false, _) => (evFwγ, evTruthγ, true)
  | (_, _, true, _) => (evFwδ, evTruthδ, true)

private def evSpec : Specification.{0, 0, 0, 0} evP evH empty_mem_evP empty_mem_evH Bool Bool :=
  {evWorld₁, evWorld₂}

private theorem evWorld₁_ne_evWorld₂ : evWorld₁ ≠ evWorld₂ := by
  intro h
  have h0 := congrArg (fun w ↦ (w (evEmptyP, evEmptyH, false, 0)).2.2) h
  simp [evWorld₁, evWorld₂] at h0

private theorem evGenγ_output_succ (w : PossibleWorld.{0, 0, 0, 0}
    evP evH empty_mem_evP empty_mem_evH Bool Bool) (n : ℕ) :
    generatorOutput w evGenγ (n + 1) = (evProgγ, evHypγ, false) := by
  rw [generatorOutput_eq]
  cases h : evidenceHistory w evGenγ (n + 1) with
  | nil =>
    have hlen := evidenceHistory_length w evGenγ (n + 1)
    rw [h] at hlen
    simp at hlen
  | cons _ _ => rfl

private theorem evGenδ_output_succ (w : PossibleWorld.{0, 0, 0, 0}
    evP evH empty_mem_evP empty_mem_evH Bool Bool) (n : ℕ) :
    generatorOutput w evGenδ (n + 1) = (evProgδ, evHypδ, true) := by
  rw [generatorOutput_eq]
  cases h : evidenceHistory w evGenδ (n + 1) with
  | nil =>
    have hlen := evidenceHistory_length w evGenδ (n + 1)
    rw [h] at hlen
    simp at hlen
  | cons _ _ => rfl

private theorem evGenγ_response_succ {w} (hw : w ∈ evSpec) (n : ℕ) :
    framework w evGenγ (n + 1) = evFwγ ∧ truth w evGenγ (n + 1) = evTruthγ := by
  have hout := evGenγ_output_succ w n
  have hp : prog w evGenγ (n + 1) = evProgγ := by rw [prog_eq, hout]
  have hh : hyp w evGenγ (n + 1) = evHypγ := by rw [hyp_eq, hout]
  have ha : act w evGenγ (n + 1) = false := by rw [act_eq, hout]
  rcases hw with rfl | rfl
  · constructor
    · rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl
    · rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl
  · constructor
    · rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl
    · rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl

private theorem evGenδ_response_succ {w} (hw : w ∈ evSpec) (n : ℕ) :
    framework w evGenδ (n + 1) = evFwδ ∧ truth w evGenδ (n + 1) = evTruthδ := by
  have hout := evGenδ_output_succ w n
  have hp : prog w evGenδ (n + 1) = evProgδ := by rw [prog_eq, hout]
  have hh : hyp w evGenδ (n + 1) = evHypδ := by rw [hyp_eq, hout]
  have ha : act w evGenδ (n + 1) = true := by rw [act_eq, hout]
  rcases hw with rfl | rfl
  · constructor
    · rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl
    · rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl
  · constructor
    · rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl
    · rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl

private theorem evGenγ_mature_succ {w} (hw : w ∈ evSpec) (n : ℕ) :
    IsMature evGenγ w evSpec (n + 1) := by
  have hout := evGenγ_output_succ w n
  have hp : prog w evGenγ (n + 1) = evProgγ := by rw [prog_eq, hout]
  have hh : hyp w evGenγ (n + 1) = evHypγ := by rw [hyp_eq, hout]
  have hresp := evGenγ_response_succ hw n
  refine isMature_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [isCorrect_iff, hresp.2, hh]
    rfl
  · rw [isValid_iff, mem_validPrograms_iff]
    refine ⟨(prog w evGenγ (n + 1)).2, fun w' hw' ↦ ?_⟩
    have hresp' := evGenγ_response_succ hw' n
    have hsub : (⟨(prog w evGenγ (n + 1) : List Bool), (prog w evGenγ (n + 1)).2⟩ : evP) =
        evProgγ := Subtype.ext (by rw [hp])
    rw [hresp'.1, hsub]
    exact boolLinearFramework_bot_ne rfl
  · rw [isComplete_iff]
    intro s hsT
    rcases (mem_trueHyps_iff w evGenγ (n + 1)).mp hsT with ⟨hsH, hstrue⟩
    rw [hresp.2] at hstrue
    have hseq : s = [true] := by
      rcases hsH with rfl | rfl | rfl
      · simp [evTruthγ, mkTruth] at hstrue
      · rfl
      · simp [evTruthγ, mkTruth] at hstrue
    subst hseq
    refine (mem_theory_iff w evGenγ evSpec (n + 1)).mpr ⟨hsH, ?_⟩
    refine (globalEntails_iff evSpec evGenγ (n + 1)).mpr fun w' hw' ↦ ?_
    refine (localEntails_iff w' evGenγ (n + 1)).mpr fun _ ↦ ?_
    rw [(evGenγ_response_succ hw' n).2]
    rfl

private theorem evGenδ_mature_succ {w} (hw : w ∈ evSpec) (n : ℕ) :
    IsMature evGenδ w evSpec (n + 1) := by
  have hout := evGenδ_output_succ w n
  have hp : prog w evGenδ (n + 1) = evProgδ := by rw [prog_eq, hout]
  have hh : hyp w evGenδ (n + 1) = evHypδ := by rw [hyp_eq, hout]
  have hresp := evGenδ_response_succ hw n
  refine isMature_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [isCorrect_iff, hresp.2, hh]
    rfl
  · rw [isValid_iff, mem_validPrograms_iff]
    refine ⟨(prog w evGenδ (n + 1)).2, fun w' hw' ↦ ?_⟩
    have hresp' := evGenδ_response_succ hw' n
    have hsub : (⟨(prog w evGenδ (n + 1) : List Bool), (prog w evGenδ (n + 1)).2⟩ : evP) =
        evProgδ := Subtype.ext (by rw [hp])
    rw [hresp'.1, hsub]
    exact boolLinearFramework_bot_ne rfl
  · rw [isComplete_iff]
    intro s hsT
    rcases (mem_trueHyps_iff w evGenδ (n + 1)).mp hsT with ⟨hsH, hstrue⟩
    rw [hresp.2] at hstrue
    have hseq : s = [true, true] := by
      rcases hsH with rfl | rfl | rfl
      · simp [evTruthδ, mkTruth] at hstrue
      · simp [evTruthδ, mkTruth] at hstrue
      · rfl
    subst hseq
    refine (mem_theory_iff w evGenδ evSpec (n + 1)).mpr ⟨hsH, ?_⟩
    refine (globalEntails_iff evSpec evGenδ (n + 1)).mpr fun w' hw' ↦ ?_
    refine (localEntails_iff w' evGenδ (n + 1)).mpr fun _ ↦ ?_
    rw [(evGenδ_response_succ hw' n).2]
    rfl

/-- Intended-domain joint non-vacuity witness: over the finite alphabet `Bool` (`List Bool`
countably infinite), there exist proper disjoint subsets `P, H ⊂ List Bool` (`[] ∈ P`, `[] ∈ H`,
`P ∩ H = {[]}`), a two-world specification `K = {w₁, w₂}` (`w₁ ≠ w₂`), and two evolving program
generators `γ, δ` that are immature at stage `0`, mature at all stages `n ≥ 1` across `K`,
satisfy `AchievesMaturity` in every world of `K`, and are asymptotically translatable. -/
public theorem exists_evolving_mature_pair :
    ∃ (P H : Set (List Bool)) (hP : [] ∈ P) (hH : [] ∈ H)
      (K : Specification.{0, 0, 0, 0} P H hP hH Bool Bool)
      (w₁ w₂ : PossibleWorld.{0, 0, 0, 0} P H hP hH Bool Bool)
      (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
      (γ δ : ProgramGenerator P H Bool Bool),
      (∀ x, x ∈ P → x ∈ H → x = []) ∧
      w₁ ≠ w₂ ∧
      ¬ IsMature γ w₁ K 0 ∧
      ¬ IsMature δ w₂ K 0 ∧
      (∀ w ∈ K, AchievesMaturity γ w K) ∧
      (∀ w ∈ K, AchievesMaturity δ w K) ∧
      (Translatable K hw₁ hw₂ γ δ 1 1 ∨ Translatable K hw₂ hw₁ δ γ 1 1) ∧
      TrueInLimit (fun n ↦ Translatable K hw₁ hw₁ γ δ n n ∨ Translatable K hw₁ hw₁ δ γ n n) := by
  have hw₁ : evWorld₁ ∈ evSpec := Or.inl rfl
  have hw₂ : evWorld₂ ∈ evSpec := Or.inr rfl
  have hγ_ach : ∀ w ∈ evSpec, AchievesMaturity evGenγ w evSpec := by
    intro w hw
    rw [achievesMaturity_iff, trueInLimit_iff]
    refine ⟨1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact evGenγ_mature_succ hw k
  have hδ_ach : ∀ w ∈ evSpec, AchievesMaturity evGenδ w evSpec := by
    intro w hw
    rw [achievesMaturity_iff, trueInLimit_iff]
    refine ⟨1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact evGenδ_mature_succ hw k
  have hγ_not0 : ¬ IsMature evGenγ evWorld₁ evSpec 0 := by
    intro hmat
    have hvalid := isValid_iff.mp hmat.isValid
    have hp0 : (prog evWorld₁ evGenγ 0 : List Bool) = [] := by
      rw [prog_eq, generatorOutput_zero]
      rfl
    rw [hp0] at hvalid
    exact empty_notMem_validPrograms ⟨evWorld₁, hw₁⟩ evGenγ 0 hvalid
  have hδ_not0 : ¬ IsMature evGenδ evWorld₂ evSpec 0 := by
    intro hmat
    have hvalid := isValid_iff.mp hmat.isValid
    have hp0 : (prog evWorld₂ evGenδ 0 : List Bool) = [] := by
      rw [prog_eq, generatorOutput_zero]
      rfl
    rw [hp0] at hvalid
    exact empty_notMem_validPrograms ⟨evWorld₂, hw₂⟩ evGenδ 0 hvalid
  exact ⟨evP, evH, empty_mem_evP, empty_mem_evH, evSpec, evWorld₁, evWorld₂, hw₁, hw₂,
    evGenγ, evGenδ, evP_inter_evH, evWorld₁_ne_evWorld₂, hγ_not0, hδ_not0,
    hγ_ach, hδ_ach,
    translatable_or_translatable_of_isMature evP_inter_evH hw₁ hw₂
      (evGenγ_mature_succ hw₁ 0) (evGenδ_mature_succ hw₂ 0),
    eventually_translatable_of_achievesMaturity evP_inter_evH hγ_ach hδ_ach hw₁⟩

/-- Non-degenerate witness for mutual translations, category composition, and the round-trip
corollary (`main.tex:399-410`): between distinct worlds `w₁ ≠ w₂` and distinct generators
`evGenγ, evGenδ` at stage `1`, both forward and backward translation functions exist, and their
round-trip satisfies `roundTrip_prog_simulates` and `roundTrip_maps_theory`. -/
public theorem exists_mutual_translation_roundTrip :
    ∃ (P H : Set (List Bool)) (hP : [] ∈ P) (hH : [] ∈ H)
      (K : Specification.{0, 0, 0, 0} P H hP hH Bool Bool)
      (w₁ w₂ : PossibleWorld.{0, 0, 0, 0} P H hP hH Bool Bool)
      (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
      (γ δ : ProgramGenerator P H Bool Bool),
      w₁ ≠ w₂ ∧
      Nonempty (TranslationFunction K hw₁ hw₂ γ δ 1 1) ∧
      Nonempty (TranslationFunction K hw₂ hw₁ δ γ 1 1) ∧
      theory w₁ γ K 1 = trueHyps w₁ γ 1 := by
  have hw₁ : evWorld₁ ∈ evSpec := Or.inl rfl
  have hw₂ : evWorld₂ ∈ evSpec := Or.inr rfl
  have hγ : IsMature evGenγ evWorld₁ evSpec 1 := evGenγ_mature_succ hw₁ 0
  have hδ : IsMature evGenδ evWorld₂ evSpec 1 := evGenδ_mature_succ hw₂ 0
  have hnoγ : ∀ (p' : List Bool) (hp' : p' ∈ validPrograms evSpec evGenγ 1),
      ¬ (framework evWorld₁ evGenγ 1).Simulates
          ⟨p', validPrograms_subset evSpec evGenγ 1 hp'⟩ ⟨[], empty_mem_evP⟩ := by
    intro p' hp' hsim
    rcases (mem_validPrograms_iff evSpec evGenγ 1).mp hp' with ⟨hpP, hnebot⟩
    have hne := hnebot evWorld₁ hw₁
    rw [(evGenγ_response_succ hw₁ 0).1] at hne hsim
    rw [SemanticalFramework.simulates_iff] at hsim
    let b : Bool := evFwγ.interp ⟨p', hpP⟩
    have hle : b ≤ false := hsim
    cases hb : b
    · exact hne hb.symm
    · rw [hb] at hle
      exact absurd hle (by decide)
  have hnoδ : ∀ (p' : List Bool) (hp' : p' ∈ validPrograms evSpec evGenδ 1),
      ¬ (framework evWorld₂ evGenδ 1).Simulates
          ⟨p', validPrograms_subset evSpec evGenδ 1 hp'⟩ ⟨[], empty_mem_evP⟩ := by
    intro p' hp' hsim
    rcases (mem_validPrograms_iff evSpec evGenδ 1).mp hp' with ⟨hpP, hnebot⟩
    have hne := hnebot evWorld₂ hw₂
    rw [(evGenδ_response_succ hw₂ 0).1] at hne hsim
    rw [SemanticalFramework.simulates_iff] at hsim
    let b : Bool := evFwδ.interp ⟨p', hpP⟩
    have hle : b ≤ false := hsim
    cases hb : b
    · exact hne hb.symm
    · rw [hb] at hle
      exact absurd hle (by decide)
  have hfwd := translatable_of_isMature_of_no_valid_sim_empty hw₁ hw₂ hγ hδ
    (disjoint_localPrograms_lang_of_inter_subset_empty evP_inter_evH evWorld₁ evGenγ 1) hnoγ
  have hbwd := translatable_of_isMature_of_no_valid_sim_empty hw₂ hw₁ hδ hγ
    (disjoint_localPrograms_lang_of_inter_subset_empty evP_inter_evH evWorld₂ evGenδ 1) hnoδ
  exact ⟨evP, evH, empty_mem_evP, empty_mem_evH, evSpec, evWorld₁, evWorld₂, hw₁, hw₂,
    evGenγ, evGenδ, evWorld₁_ne_evWorld₂,
    (translatable_iff evSpec hw₁ hw₂ evGenγ evGenδ 1 1).mp hfwd,
    (translatable_iff evSpec hw₂ hw₁ evGenδ evGenγ 1 1).mp hbwd,
    theory_eq_trueHyps_of_isMature hw₁ hγ⟩

end NonVacuity

/-! ### 2. Counterexample to Literal Main Theorem & Final Corollary Without `P ∩ H ⊆ {[]}` -/

section OverlapCounterexample

private def ovX : List Bool := [false]
private def ovY : List Bool := [true]
private def ovHγ : List Bool := [false, false]
private def ovPδ : List Bool := [true, true]
private def ovOutside : List Bool := [false, true]

private def ovP : Set (List Bool) := {[], ovX, ovY, ovPδ}
private def ovH : Set (List Bool) := {[], ovX, ovY, ovHγ}

private theorem empty_mem_ovP : [] ∈ ovP := Or.inl rfl
private theorem empty_mem_ovH : [] ∈ ovH := Or.inl rfl

private theorem ovP_ssubset : ovP ⊂ Set.univ := by
  refine ⟨Set.subset_univ _, ?_⟩
  intro h
  have hmem : ovOutside ∈ ovP := h (Set.mem_univ _)
  rcases hmem with h1 | h1 | h1 | h1 <;> cases h1

private theorem ovH_ssubset : ovH ⊂ Set.univ := by
  refine ⟨Set.subset_univ _, ?_⟩
  intro h
  have hmem : ovOutside ∈ ovH := h (Set.mem_univ _)
  rcases hmem with h1 | h1 | h1 | h1 <;> cases h1

private def ovGenγ : ProgramGenerator ovP ovH Bool Unit :=
  fun _ ↦ (⟨ovX, Or.inr (Or.inl rfl)⟩, ⟨ovHγ, Or.inr (Or.inr (Or.inr rfl))⟩, false)

private def ovGenδ : ProgramGenerator ovP ovH Bool Unit :=
  fun _ ↦ (⟨ovPδ, Or.inr (Or.inr (Or.inr rfl))⟩, ⟨ovY, Or.inr (Or.inr (Or.inl rfl))⟩, true)

private def ovFwγ : SemanticalFramework.{0, 0} ovP empty_mem_ovP :=
  boolLinearFramework (fun p ↦ decide (p = ovX)) rfl

private def ovFwδ₁ : SemanticalFramework.{0, 0} ovP empty_mem_ovP :=
  boolLinearFramework (fun p ↦ decide (p = ovPδ ∨ p = ovY)) rfl

private def ovFwδ₂ : SemanticalFramework.{0, 0} ovP empty_mem_ovP :=
  boolLinearFramework (fun p ↦ decide (p = ovPδ)) rfl

private def ovTruthγ : TruthAssignment ovH empty_mem_ovH :=
  mkTruth (fun s ↦ if s = ovHγ then .true else if s = ovX then .false else .unknown) rfl

private def ovTruthδ : TruthAssignment ovH empty_mem_ovH :=
  mkTruth (fun s ↦ if s = ovY then .true else .unknown) rfl

private def ovWorld₁ : PossibleWorld.{0, 0, 0, 0} ovP ovH empty_mem_ovP empty_mem_ovH Bool Unit
  | (_, _, false, _) => (ovFwγ, ovTruthγ, ())
  | (_, _, true, _) => (ovFwδ₁, ovTruthδ, ())

private def ovWorld₂ : PossibleWorld.{0, 0, 0, 0} ovP ovH empty_mem_ovP empty_mem_ovH Bool Unit
  | (_, _, false, _) => (ovFwγ, ovTruthγ, ())
  | (_, _, true, _) => (ovFwδ₂, ovTruthδ, ())

private def ovSpec : Specification.{0, 0, 0, 0} ovP ovH empty_mem_ovP empty_mem_ovH Bool Unit :=
  {ovWorld₁, ovWorld₂}

private theorem ovWorld₁_mem_ovSpec : ovWorld₁ ∈ ovSpec := Or.inl rfl
private theorem ovWorld₂_mem_ovSpec : ovWorld₂ ∈ ovSpec := Or.inr rfl

private theorem ovGenγ_response {w} (hw : w ∈ ovSpec) (n : ℕ) :
    prog w ovGenγ n = ⟨ovX, Or.inr (Or.inl rfl)⟩ ∧
    hyp w ovGenγ n = ⟨ovHγ, Or.inr (Or.inr (Or.inr rfl))⟩ ∧
    framework w ovGenγ n = ovFwγ ∧
    truth w ovGenγ n = ovTruthγ := by
  have hp : prog w ovGenγ n = ⟨ovX, Or.inr (Or.inl rfl)⟩ := by
    rw [prog_eq, generatorOutput_eq]; rfl
  have hh : hyp w ovGenγ n = ⟨ovHγ, Or.inr (Or.inr (Or.inr rfl))⟩ := by
    rw [hyp_eq, generatorOutput_eq]; rfl
  have ha : act w ovGenγ n = false := by
    rw [act_eq, generatorOutput_eq]; rfl
  refine ⟨hp, hh, ?_, ?_⟩
  · rcases hw with rfl | rfl <;> (rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl)
  · rcases hw with rfl | rfl <;> (rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl)

private theorem ovGenδ_response₁ (n : ℕ) :
    prog ovWorld₁ ovGenδ n = ⟨ovPδ, Or.inr (Or.inr (Or.inr rfl))⟩ ∧
    hyp ovWorld₁ ovGenδ n = ⟨ovY, Or.inr (Or.inr (Or.inl rfl))⟩ ∧
    framework ovWorld₁ ovGenδ n = ovFwδ₁ ∧
    truth ovWorld₁ ovGenδ n = ovTruthδ := by
  have hp : prog ovWorld₁ ovGenδ n = ⟨ovPδ, Or.inr (Or.inr (Or.inr rfl))⟩ := by
    rw [prog_eq, generatorOutput_eq]; rfl
  have hh : hyp ovWorld₁ ovGenδ n = ⟨ovY, Or.inr (Or.inr (Or.inl rfl))⟩ := by
    rw [hyp_eq, generatorOutput_eq]; rfl
  have ha : act ovWorld₁ ovGenδ n = true := by
    rw [act_eq, generatorOutput_eq]; rfl
  refine ⟨hp, hh, ?_, ?_⟩
  · rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl
  · rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl

private theorem ovGenδ_response₂ (n : ℕ) :
    prog ovWorld₂ ovGenδ n = ⟨ovPδ, Or.inr (Or.inr (Or.inr rfl))⟩ ∧
    hyp ovWorld₂ ovGenδ n = ⟨ovY, Or.inr (Or.inr (Or.inl rfl))⟩ ∧
    framework ovWorld₂ ovGenδ n = ovFwδ₂ ∧
    truth ovWorld₂ ovGenδ n = ovTruthδ := by
  have hp : prog ovWorld₂ ovGenδ n = ⟨ovPδ, Or.inr (Or.inr (Or.inr rfl))⟩ := by
    rw [prog_eq, generatorOutput_eq]; rfl
  have hh : hyp ovWorld₂ ovGenδ n = ⟨ovY, Or.inr (Or.inr (Or.inl rfl))⟩ := by
    rw [hyp_eq, generatorOutput_eq]; rfl
  have ha : act ovWorld₂ ovGenδ n = true := by
    rw [act_eq, generatorOutput_eq]; rfl
  refine ⟨hp, hh, ?_, ?_⟩
  · rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl
  · rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl

private theorem ovGenγ_mature {w} (hw : w ∈ ovSpec) (n : ℕ) :
    IsMature ovGenγ w ovSpec n := by
  have hr := ovGenγ_response hw n
  refine isMature_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [isCorrect_iff, hr.2.2.2, hr.2.1]; rfl
  · rw [isValid_iff, mem_validPrograms_iff]
    refine ⟨(prog w ovGenγ n).2, fun w' hw' ↦ ?_⟩
    have hr' := ovGenγ_response hw' n
    have hsub : (⟨(prog w ovGenγ n : List Bool), (prog w ovGenγ n).2⟩ : ovP) =
        ⟨ovX, Or.inr (Or.inl rfl)⟩ := Subtype.ext (by rw [hr.1])
    rw [hr'.2.2.1, hsub]
    exact boolLinearFramework_bot_ne rfl
  · rw [isComplete_iff]
    intro s hsT
    rcases (mem_trueHyps_iff w ovGenγ n).mp hsT with ⟨hsH, hstrue⟩
    rw [hr.2.2.2] at hstrue
    have hseq : s = ovHγ := by
      rcases hsH with rfl | rfl | rfl | rfl
      · simp [ovTruthγ, mkTruth, ovHγ, ovX] at hstrue
      · simp [ovTruthγ, mkTruth, ovHγ, ovX] at hstrue
      · simp [ovTruthγ, mkTruth, ovHγ, ovX, ovY] at hstrue
      · rfl
    subst hseq
    refine (mem_theory_iff w ovGenγ ovSpec n).mpr ⟨hsH, ?_⟩
    refine (globalEntails_iff ovSpec ovGenγ n).mpr fun w' hw' ↦ ?_
    refine (localEntails_iff w' ovGenγ n).mpr fun _ ↦ ?_
    rw [(ovGenγ_response hw' n).2.2.2]
    rfl

private theorem ovGenδ_mature {w} (hw : w ∈ ovSpec) (n : ℕ) :
    IsMature ovGenδ w ovSpec n := by
  have htruth : ∀ w' ∈ ovSpec, truth w' ovGenδ n = ovTruthδ := by
    intro w' hw'
    rcases hw' with rfl | rfl
    · exact (ovGenδ_response₁ n).2.2.2
    · exact (ovGenδ_response₂ n).2.2.2
  have hp : prog w ovGenδ n = ⟨ovPδ, Or.inr (Or.inr (Or.inr rfl))⟩ := by
    rcases hw with rfl | rfl
    · exact (ovGenδ_response₁ n).1
    · exact (ovGenδ_response₂ n).1
  have hh : hyp w ovGenδ n = ⟨ovY, Or.inr (Or.inr (Or.inl rfl))⟩ := by
    rcases hw with rfl | rfl
    · exact (ovGenδ_response₁ n).2.1
    · exact (ovGenδ_response₂ n).2.1
  refine isMature_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [isCorrect_iff, htruth w hw, hh]; rfl
  · rw [isValid_iff, mem_validPrograms_iff]
    refine ⟨(prog w ovGenδ n).2, fun w' hw' ↦ ?_⟩
    have hsub : (⟨(prog w ovGenδ n : List Bool), (prog w ovGenδ n).2⟩ : ovP) =
        ⟨ovPδ, Or.inr (Or.inr (Or.inr rfl))⟩ := Subtype.ext (by rw [hp])
    rcases hw' with rfl | rfl
    · rw [(ovGenδ_response₁ n).2.2.1, hsub]; exact boolLinearFramework_bot_ne rfl
    · rw [(ovGenδ_response₂ n).2.2.1, hsub]; exact boolLinearFramework_bot_ne rfl
  · rw [isComplete_iff]
    intro s hsT
    rcases (mem_trueHyps_iff w ovGenδ n).mp hsT with ⟨hsH, hstrue⟩
    rw [htruth w hw] at hstrue
    have hseq : s = ovY := by
      rcases hsH with rfl | rfl | rfl | rfl
      · simp [ovTruthδ, mkTruth, ovY] at hstrue
      · simp [ovTruthδ, mkTruth, ovY, ovX] at hstrue
      · rfl
      · simp [ovTruthδ, mkTruth, ovY, ovHγ] at hstrue
    subst hseq
    refine (mem_theory_iff w ovGenδ ovSpec n).mpr ⟨hsH, ?_⟩
    refine (globalEntails_iff ovSpec ovGenδ n).mpr fun w' hw' ↦ ?_
    refine (localEntails_iff w' ovGenδ n).mpr fun _ ↦ ?_
    rw [htruth w' hw']
    rfl

private theorem ov_not_translatable_fwd (m n : ℕ) :
    ¬ Translatable ovSpec ovWorld₁_mem_ovSpec ovWorld₁_mem_ovSpec ovGenγ ovGenδ m n := by
  intro htr
  rcases (translatable_iff ovSpec ovWorld₁_mem_ovSpec ovWorld₁_mem_ovSpec
    ovGenγ ovGenδ m n).mp htr with ⟨f⟩
  have hxL : ovX ∈ lang ovWorld₁ ovGenγ m := by
    refine (mem_lang_iff ovWorld₁ ovGenγ m).mpr ⟨Or.inr (Or.inl rfl), ?_⟩
    rw [(ovGenγ_response ovWorld₁_mem_ovSpec m).2.2.2]
    decide
  have hxV : ovX ∈ validPrograms ovSpec ovGenγ m := by
    refine (mem_validPrograms_iff ovSpec ovGenγ m).mpr ⟨Or.inr (Or.inl rfl), fun w' hw' ↦ ?_⟩
    rw [(ovGenγ_response hw' m).2.2.1]
    exact boolLinearFramework_bot_ne rfl
  have hfxL : (f.toFun ⟨ovX, Or.inr hxL⟩ : List Bool) ∈ lang ovWorld₁ ovGenδ n :=
    f.maps_lang ovX hxL
  have hfxV :
      (f.toFun ⟨ovX, Or.inl (validPrograms_subset_localPrograms ovWorld₁_mem_ovSpec ovGenγ m hxV)⟩ :
        List Bool) ∈ validPrograms ovSpec ovGenδ n := f.maps_validPrograms ovX hxV
  have hfx_eq :
      (f.toFun ⟨ovX, Or.inr hxL⟩ : List Bool) =
        (f.toFun ⟨ovX,
          Or.inl (validPrograms_subset_localPrograms ovWorld₁_mem_ovSpec ovGenγ m hxV)⟩ :
          List Bool) :=
    rfl
  rw [← hfx_eq] at hfxV
  rcases (mem_lang_iff ovWorld₁ ovGenδ n).mp hfxL with ⟨hfH, hfne⟩
  rw [(ovGenδ_response₁ n).2.2.2] at hfne
  rcases (mem_validPrograms_iff ovSpec ovGenδ n).mp hfxV with ⟨hfP, hfvalid⟩
  have hfvalid₂ := hfvalid ovWorld₂ ovWorld₂_mem_ovSpec
  rw [(ovGenδ_response₂ n).2.2.1] at hfvalid₂
  generalize (f.toFun ⟨ovX, Or.inr hxL⟩ : List Bool) = z at hfH hfne hfP hfvalid₂
  have hval_y : z = ovY := by
    rcases hfH with rfl | rfl | rfl | rfl
    · exact absurd rfl hfne
    · exact absurd rfl hfne
    · rfl
    · exact absurd rfl hfne
  subst hval_y
  exact hfvalid₂ rfl

private theorem ov_not_translatable_bwd (m n : ℕ) :
    ¬ Translatable ovSpec ovWorld₁_mem_ovSpec ovWorld₁_mem_ovSpec ovGenδ ovGenγ n m := by
  intro htr
  rcases (translatable_iff ovSpec ovWorld₁_mem_ovSpec ovWorld₁_mem_ovSpec
    ovGenδ ovGenγ n m).mp htr with ⟨g⟩
  have hyP : ovY ∈ localPrograms ovWorld₁ ovGenδ n := by
    refine (mem_localPrograms_iff ovWorld₁ ovGenδ n).mpr
      (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩))
    rw [(ovGenδ_response₁ n).2.2.1]
    exact boolLinearFramework_bot_ne rfl
  have hyT : ovY ∈ theory ovWorld₁ ovGenδ ovSpec n := by
    have hh := (ovGenδ_response₁ n).2.1
    have hmem := hyp_mem_theory ovWorld₁ ovGenδ ovSpec n
    simpa [hh] using hmem
  have hgyP : (g.toFun ⟨ovY, Or.inl hyP⟩ : List Bool) ∈ localPrograms ovWorld₁ ovGenγ m :=
    g.maps_localPrograms ovY hyP
  have hgyT : (g.toFun ⟨ovY, Or.inl hyP⟩ : List Bool) ∈ theory ovWorld₁ ovGenγ ovSpec m :=
    g.maps_theory ovY (Or.inl hyP) hyT
  have hgyTrue : (g.toFun ⟨ovY, Or.inl hyP⟩ : List Bool) ∈ trueHyps ovWorld₁ ovGenγ m :=
    theory_subset_trueHyps_of_isCorrect ovWorld₁_mem_ovSpec
      (ovGenγ_mature ovWorld₁_mem_ovSpec m).isCorrect hgyT
  rcases (mem_trueHyps_iff ovWorld₁ ovGenγ m).mp hgyTrue with ⟨hgH, hgtrue⟩
  rw [(ovGenγ_response ovWorld₁_mem_ovSpec m).2.2.2] at hgtrue
  have hgyInP : (g.toFun ⟨ovY, Or.inl hyP⟩ : List Bool) ∈ ovP :=
    localPrograms_subset ovWorld₁ ovGenγ m hgyP
  generalize (g.toFun ⟨ovY, Or.inl hyP⟩ : List Bool) = z at hgH hgtrue hgyInP
  have hgval : z = ovHγ := by
    rcases hgH with rfl | rfl | rfl | rfl
    · cases hgtrue
    · cases hgtrue
    · cases hgtrue
    · rfl
  subst hgval
  rcases hgyInP with h | h | h | h <;> cases h

/-- Counterexample to the literal Main Theorem (`main.tex:412-414`) when disjointness
`P ∩ H ⊆ {[]}` is omitted: over the finite alphabet `Bool` (`List Bool` countably infinite),
there exist strict proper subsets `P ⊂ List Bool`, `H ⊂ List Bool` containing `[]`, a nonempty
specification `K` (with linear-order semantical frameworks), a world `w ∈ K`, and two program
generators `γ, δ` that are mature in every world of `K` at every stage, yet for all stages `m, n`,
neither `⟨γ⟩^w_m ⇒_repr ⟨δ⟩^w_n` nor `⟨δ⟩^w_n ⇒_repr ⟨γ⟩^w_m` holds. -/
public theorem exists_mature_not_translatable_of_overlap :
    ∃ (P H : Set (List Bool)) (hP : [] ∈ P) (hH : [] ∈ H)
      (K : Specification.{0, 0, 0, 0} P H hP hH Bool Unit)
      (w : PossibleWorld.{0, 0, 0, 0} P H hP hH Bool Unit) (hw : w ∈ K)
      (γ δ : ProgramGenerator P H Bool Unit),
      P ⊂ Set.univ ∧
      H ⊂ Set.univ ∧
      (∀ w' ∈ K, ∀ n, IsMature γ w' K n) ∧
      (∀ w' ∈ K, ∀ n, IsMature δ w' K n) ∧
      ∀ m n, ¬ Translatable K hw hw γ δ m n ∧ ¬ Translatable K hw hw δ γ n m :=
  ⟨ovP, ovH, empty_mem_ovP, empty_mem_ovH, ovSpec, ovWorld₁, ovWorld₁_mem_ovSpec, ovGenγ, ovGenδ,
    ovP_ssubset, ovH_ssubset,
    fun _ hw' n ↦ ovGenγ_mature hw' n,
    fun _ hw' n ↦ ovGenδ_mature hw' n,
    fun m n ↦ ⟨ov_not_translatable_fwd m n, ov_not_translatable_bwd m n⟩⟩

/-- Counterexample to the literal Final Corollary (`main.tex:442-447`) when `P ∩ H ⊆ {[]}` is
omitted: under the same setting as `exists_mature_not_translatable_of_overlap`, both generators
achieve maturity in every world of `K`, yet translatability fails in the limit at `w ∈ K`. -/
public theorem exists_achievesMaturity_not_eventually_translatable_of_overlap :
    ∃ (P H : Set (List Bool)) (hP : [] ∈ P) (hH : [] ∈ H)
      (K : Specification.{0, 0, 0, 0} P H hP hH Bool Unit)
      (w : PossibleWorld.{0, 0, 0, 0} P H hP hH Bool Unit) (hw : w ∈ K)
      (γ δ : ProgramGenerator P H Bool Unit),
      P ⊂ Set.univ ∧
      H ⊂ Set.univ ∧
      (∀ w' ∈ K, AchievesMaturity γ w' K) ∧
      (∀ w' ∈ K, AchievesMaturity δ w' K) ∧
      ¬ TrueInLimit (fun n ↦ Translatable K hw hw γ δ n n ∨ Translatable K hw hw δ γ n n) := by
  refine ⟨ovP, ovH, empty_mem_ovP, empty_mem_ovH, ovSpec, ovWorld₁, ovWorld₁_mem_ovSpec,
    ovGenγ, ovGenδ, ovP_ssubset, ovH_ssubset, ?_, ?_, ?_⟩
  · intro w' hw'
    rw [achievesMaturity_iff, trueInLimit_iff]
    exact ⟨0, fun n _ ↦ ovGenγ_mature hw' n⟩
  · intro w' hw'
    rw [achievesMaturity_iff, trueInLimit_iff]
    exact ⟨0, fun n _ ↦ ovGenδ_mature hw' n⟩
  · intro hlim
    rcases trueInLimit_iff.mp hlim with ⟨N, hN⟩
    rcases hN N le_rfl with hfwd | hbwd
    · exact ov_not_translatable_fwd N N hfwd
    · exact ov_not_translatable_bwd N N hbwd

end OverlapCounterexample

/-! ### 3. Non-Antisymmetric Preorder Sharpness Witness (`main.tex:428-435`) -/

section NonAntisymmSharpness

private def naGenγ : ProgramGenerator evP evH Bool Unit :=
  fun _ ↦ (evProgγ, evHypγ, false)

private def naGenδ : ProgramGenerator evP evH Bool Unit :=
  fun _ ↦ (evProgδ, evHypδ, true)

private def naFwγ : SemanticalFramework.{0, 0} evP empty_mem_evP :=
  indiscreteFramework (fun p ↦ decide (p = [false])) rfl

private def naWorld : PossibleWorld.{0, 0, 0, 0} evP evH empty_mem_evP empty_mem_evH Bool Unit
  | (_, _, false, _) => (naFwγ, evTruthγ, ())
  | (_, _, true, _) => (evFwδ, evTruthδ, ())

private def naSpec : Specification.{0, 0, 0, 0} evP evH empty_mem_evP empty_mem_evH Bool Unit :=
  {naWorld}

private theorem naGenγ_mature (n : ℕ) : IsMature naGenγ naWorld naSpec n := by
  have hp : prog naWorld naGenγ n = evProgγ := by rw [prog_eq, generatorOutput_eq]; rfl
  have hh : hyp naWorld naGenγ n = evHypγ := by rw [hyp_eq, generatorOutput_eq]; rfl
  have ha : act naWorld naGenγ n = false := by rw [act_eq, generatorOutput_eq]; rfl
  have hfw : framework naWorld naGenγ n = naFwγ := by
    rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl
  have htr : truth naWorld naGenγ n = evTruthγ := by
    rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl
  refine isMature_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [isCorrect_iff, htr, hh]; rfl
  · rw [isValid_iff, mem_validPrograms_iff]
    refine ⟨(prog naWorld naGenγ n).2, fun w' hw' ↦ ?_⟩
    rcases hw' with rfl
    have hsub : (⟨(prog naWorld naGenγ n : List Bool), (prog naWorld naGenγ n).2⟩ : evP) =
        evProgγ := Subtype.ext (by rw [hp])
    rw [hfw, hsub]
    exact indiscreteFramework_bot_ne rfl
  · rw [isComplete_iff]
    intro s hsT
    rcases (mem_trueHyps_iff naWorld naGenγ n).mp hsT with ⟨hsH, hstrue⟩
    rw [htr] at hstrue
    have hseq : s = [true] := by
      rcases hsH with rfl | rfl | rfl
      · simp [evTruthγ, mkTruth] at hstrue
      · rfl
      · simp [evTruthγ, mkTruth] at hstrue
    subst hseq
    refine (mem_theory_iff naWorld naGenγ naSpec n).mpr ⟨hsH, ?_⟩
    refine (globalEntails_iff naSpec naGenγ n).mpr fun w' hw' ↦ ?_
    rcases hw' with rfl
    refine (localEntails_iff naWorld naGenγ n).mpr fun _ ↦ ?_
    rw [htr]; rfl

private theorem naGenδ_mature (n : ℕ) : IsMature naGenδ naWorld naSpec n := by
  have hp : prog naWorld naGenδ n = evProgδ := by rw [prog_eq, generatorOutput_eq]; rfl
  have hh : hyp naWorld naGenδ n = evHypδ := by rw [hyp_eq, generatorOutput_eq]; rfl
  have ha : act naWorld naGenδ n = true := by rw [act_eq, generatorOutput_eq]; rfl
  have hfw : framework naWorld naGenδ n = evFwδ := by
    rw [framework_eq, worldResponse_eq, hp, hh, ha]; rfl
  have htr : truth naWorld naGenδ n = evTruthδ := by
    rw [truth_eq, worldResponse_eq, hp, hh, ha]; rfl
  refine isMature_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [isCorrect_iff, htr, hh]; rfl
  · rw [isValid_iff, mem_validPrograms_iff]
    refine ⟨(prog naWorld naGenδ n).2, fun w' hw' ↦ ?_⟩
    rcases hw' with rfl
    have hsub : (⟨(prog naWorld naGenδ n : List Bool), (prog naWorld naGenδ n).2⟩ : evP) =
        evProgδ := Subtype.ext (by rw [hp])
    rw [hfw, hsub]
    exact boolLinearFramework_bot_ne rfl
  · rw [isComplete_iff]
    intro s hsT
    rcases (mem_trueHyps_iff naWorld naGenδ n).mp hsT with ⟨hsH, hstrue⟩
    rw [htr] at hstrue
    have hseq : s = [true, true] := by
      rcases hsH with rfl | rfl | rfl
      · simp [evTruthδ, mkTruth] at hstrue
      · simp [evTruthδ, mkTruth] at hstrue
      · rfl
    subst hseq
    refine (mem_theory_iff naWorld naGenδ naSpec n).mpr ⟨hsH, ?_⟩
    refine (globalEntails_iff naSpec naGenδ n).mpr fun w' hw' ↦ ?_
    rcases hw' with rfl
    refine (localEntails_iff naWorld naGenδ n).mpr fun _ ↦ ?_
    rw [htr]; rfl

/-- Sharpness witness for the non-antisymmetric preorder case (`main.tex:428-435`): even with
disjoint `P ∩ H = {[]}` and mature generators `γ, δ`, if `γ` has a valid program bisimilar to `⊥`
in a non-antisymmetric simulation preorder while `δ` has an antisymmetric simulation order, then
no translation function `γ → δ` exists (hence the piecewise program formula of `main.tex:429-433`
cannot preserve `e`), while a reverse translation `δ → γ` does exist. -/
public theorem exists_nonantisymm_only_reverse_translatable :
    ∃ (P H : Set (List Bool)) (hP : [] ∈ P) (hH : [] ∈ H)
      (K : Specification.{0, 0, 0, 0} P H hP hH Bool Unit)
      (w : PossibleWorld.{0, 0, 0, 0} P H hP hH Bool Unit) (hw : w ∈ K)
      (γ δ : ProgramGenerator P H Bool Unit),
      (∀ x, x ∈ P → x ∈ H → x = []) ∧
      IsMature γ w K 0 ∧
      IsMature δ w K 0 ∧
      ¬ Translatable K hw hw γ δ 0 0 ∧
      Translatable K hw hw δ γ 0 0 := by
  have hw : naWorld ∈ naSpec := rfl
  have hγ : IsMature naGenγ naWorld naSpec 0 := naGenγ_mature 0
  have hδ : IsMature naGenδ naWorld naSpec 0 := naGenδ_mature 0
  have hnofwd : ¬ Translatable naSpec hw hw naGenγ naGenδ 0 0 := by
    intro htr
    rcases (translatable_iff naSpec hw hw naGenγ naGenδ 0 0).mp htr with ⟨f⟩
    have hpγ : prog naWorld naGenγ 0 = evProgγ := by rw [prog_eq, generatorOutput_eq]; rfl
    have hhγ : hyp naWorld naGenγ 0 = evHypγ := by rw [hyp_eq, generatorOutput_eq]; rfl
    have haγ : act naWorld naGenγ 0 = false := by rw [act_eq, generatorOutput_eq]; rfl
    have hfwγ : framework naWorld naGenγ 0 = naFwγ := by
      rw [framework_eq, worldResponse_eq, hpγ, hhγ, haγ]; rfl
    have hpδ : prog naWorld naGenδ 0 = evProgδ := by rw [prog_eq, generatorOutput_eq]; rfl
    have hhδ : hyp naWorld naGenδ 0 = evHypδ := by rw [hyp_eq, generatorOutput_eq]; rfl
    have haδ : act naWorld naGenδ 0 = true := by rw [act_eq, generatorOutput_eq]; rfl
    have hfwδ : framework naWorld naGenδ 0 = evFwδ := by
      rw [framework_eq, worldResponse_eq, hpδ, hhδ, haδ]; rfl
    have hvalidγ : ([false] : List Bool) ∈ validPrograms naSpec naGenγ 0 := by
      have hv := isValid_iff.mp hγ.isValid
      simpa [hpγ, evProgγ] using hv
    have hlocγ : ([false] : List Bool) ∈ localPrograms naWorld naGenγ 0 :=
      validPrograms_subset_localPrograms hw naGenγ 0 hvalidγ
    have hsimγ : (framework naWorld naGenγ 0).Simulates
        ⟨[false], localPrograms_subset naWorld naGenγ 0 hlocγ⟩
        ⟨[], empty_mem_evP⟩ := by
      rw [hfwγ, SemanticalFramework.simulates_iff]
      exact trivial
    have hsimδ := f.preserves_simulates [false] [] hlocγ
      (empty_mem_localPrograms naWorld naGenγ 0) hsimγ
    have hfempty :
        (f.toFun ⟨[], Or.inl (empty_mem_localPrograms naWorld naGenγ 0)⟩ : List Bool) = [] :=
      f.map_empty
    have hsub_empty :
        (⟨(f.toFun ⟨[], Or.inl (empty_mem_localPrograms naWorld naGenγ 0)⟩ : List Bool),
          localPrograms_subset naWorld naGenδ 0
            (f.maps_localPrograms [] (empty_mem_localPrograms naWorld naGenγ 0))⟩ : evP) =
          ⟨[], empty_mem_evP⟩ := Subtype.ext hfempty
    rw [hsub_empty, hfwδ, SemanticalFramework.simulates_iff] at hsimδ
    have hvalidδ : (f.toFun ⟨[false], Or.inl hlocγ⟩ : List Bool) ∈ validPrograms naSpec naGenδ 0 :=
      f.maps_validPrograms [false] hvalidγ
    rcases (mem_validPrograms_iff naSpec naGenδ 0).mp hvalidδ with ⟨hfP, hnebot⟩
    have hne := hnebot naWorld hw
    rw [hfwδ] at hne
    let b : Bool := evFwδ.interp ⟨(f.toFun ⟨[false], Or.inl hlocγ⟩ : List Bool), hfP⟩
    have hle : b ≤ false := hsimδ
    cases hb : b
    · exact hne hb.symm
    · rw [hb] at hle
      exact absurd hle (by decide)
  have hrev : Translatable naSpec hw hw naGenδ naGenγ 0 0 := by
    rcases translatable_or_translatable_of_isMature evP_inter_evH hw hw hγ hδ with hfwd | hbwd
    · exact absurd hfwd hnofwd
    · exact hbwd
  exact ⟨evP, evH, empty_mem_evP, empty_mem_evH, naSpec, naWorld, hw, naGenγ, naGenδ,
    evP_inter_evH, hγ, hδ, hnofwd, hrev⟩

end NonAntisymmSharpness

/-! ### 4. Witness for Remark at `main.tex:312` (`T^{w,δ,K}_n ⊈ L^{w,δ}_n` without correctness) -/

/-- Witness for the observation (`main.tex:312`) that without correctness, the theory
`T^{w,δ,K}_n` need not be a subset of the language `L^{w,δ}_n`. -/
public theorem exists_theory_not_subset_lang :
    ∃ (P H : Set (List Bool)) (hP : [] ∈ P) (hH : [] ∈ H)
      (K : Specification.{0, 0, 0, 0} P H hP hH Bool Bool)
      (w : PossibleWorld.{0, 0, 0, 0} P H hP hH Bool Bool)
      (δ : ProgramGenerator P H Bool Bool),
      w ∈ K ∧ ¬ (theory w δ K 0 ⊆ lang w δ 0) := by
  refine ⟨evP, evH, empty_mem_evP, empty_mem_evH, evSpec, evWorld₁, evGenγ, Or.inl rfl, ?_⟩
  intro hsub
  have hmem : [] ∈ theory evWorld₁ evGenγ evSpec 0 := by
    have hh0 : (hyp evWorld₁ evGenγ 0 : List Bool) = [] := by
      rw [hyp_eq, generatorOutput_zero]; rfl
    simpa [hh0] using hyp_mem_theory evWorld₁ evGenγ evSpec 0
  exact empty_notMem_lang evWorld₁ evGenγ 0 (hsub hmem)

end Papers.arxiv_2211_01341
