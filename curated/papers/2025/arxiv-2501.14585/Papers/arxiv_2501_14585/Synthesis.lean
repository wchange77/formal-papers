module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis,
   "Accelerating Protocol Synthesis and Detecting Unrealizability with Interpretation
   Reduction", arXiv:2501.14585v1, https://arxiv.org/abs/2501.14585. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Part
public import Papers.arxiv_2501_14585.Pruning
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Dedup
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Interpretation Reduction, Expression Enumeration (`Pick`), and Protocol Synthesis (`Synth`)

This module formalizes the reduced search space `U = ⟨G, 𝒜, V, Π⟩`, the `Prune` and `Abstract`
updates, the bottom-up `Pick` expression enumerator, the CEGIS `Synth` algorithm, Problem 1
(`problem:instance`), Lemmas 6–7 (`lem:reduction-complete`, `lem:pick-complete`), and
Theorems 3–5 (`thm:soundness`, `thm:completeness`, `thm:termination`) of `arXiv:2501.14585v1`.

## Main definitions

- `IsSynthesisSolution`: specification of Problem 1 (`problem:instance`, `main.tex:461-466`).
- `SearchSpace`, `SearchSpace.init`, `SearchSpace.prune`, `SearchSpace.abstract`: reduced
  search space `U` and its CEGIS update operators (`main.tex:880-887`, `964-969`).
- `PickStepResult`, `pickStep`, `pickRun`, and `pick`: bottom-up grammar enumeration with
  interpretation reduction (`main.tex:914-927`).
- `Verifier`: model-checker interface returning either confirmation or a valid counterexample.
- `SynthState`, `synthStep`, and `synth`: the top-level CEGIS synthesis procedure
  (`main.tex:511-522`).

## Main results

- `reduction_complete` and `reduction_complete_singleHole`: Lemma 6
  (`lem:reduction-complete`, `main.tex:1010-1016`).
- `pick_complete`: Lemma 7 (`lem:pick-complete`, `main.tex:1027-1031`).
- `synth_sound`: Theorem 3 (`thm:soundness`, `main.tex:1045-1049`).
- `synth_complete`: Theorem 4 (`thm:completeness`, `main.tex:1059-1063`).
- `synth_terminates`: Theorem 5 (`thm:termination`, `main.tex:1073-1079`).
- `synth_solves_synthesis_problem`: combined solution of Problem 1 under Theorem 5's
  finiteness hypotheses.
-/

public section

namespace Papers.arxiv_2501_14585

universe u₁ u₂ u₃ u₄ v w t

section SearchSpaceAndPick

variable {Var : Type u₁} {Act : Type u₂} {DataSrt : Type u₃}
variable {DataVal : DataSrt → Type w}
variable {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}

/-- Specification of **Problem 1** (`problem:instance`, `main.tex:461-466`): return `some e`
where `e` is a completion of `S` satisfying `Φ`, or `none` (`⊥`) when no completion of `S`
satisfies `Φ`. -/
def IsSynthesisSolution (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (Φ : ProtocolProperty S.State) : Option (Completion S) → Prop
  | some e => e.toProtocol.Satisfies Φ
  | none => ∀ e : Completion S, ¬ e.toProtocol.Satisfies Φ

/-- Constructor equation for `IsSynthesisSolution` on `some e`. -/
@[simp]
theorem isSynthesisSolution_some (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (Φ : ProtocolProperty S.State) (e : Completion S) :
    IsSynthesisSolution S Φ (some e) ↔ e.toProtocol.Satisfies Φ := by rfl

/-- Constructor equation for `IsSynthesisSolution` on `none`. -/
@[simp]
theorem isSynthesisSolution_none (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (Φ : ProtocolProperty S.State) :
    IsSynthesisSolution S Φ none ↔ ∀ e : Completion S, ¬ e.toProtocol.Satisfies Φ := by rfl

/-- The reduced search space `U = ⟨G, 𝒜, V, Π⟩` maintained across all holes of sketch `S`
(`main.tex:880-887`). -/
structure SearchSpace (S : ProtocolSketch Var Act DataSrt DataVal Op) where
  /-- Ordered list of interpretations `𝒜`. -/
  interps : List S.State
  /-- Per-hole annotated non-terminal cache `V_h`. -/
  cache : (h : S.Hole) → AnnotatedCache (S.grammar h) interps
  /-- Accumulated pruning constraint `Π`. -/
  constraint : PruningConstraint S

namespace SearchSpace

variable {S : ProtocolSketch Var Act DataSrt DataVal Op}

/-- Initial search space with `𝒜 = []`, empty caches `V`, and trivial constraint `Π = ⊤`. -/
def init (S : ProtocolSketch Var Act DataSrt DataVal Op) : SearchSpace S where
  interps := []
  cache h := AnnotatedCache.empty (S.grammar h) []
  constraint := .top

/-- Every hole cache in `U` satisfies the annotated non-terminal validity invariant
(`main.tex:908-910`). -/
def AllValid (U : SearchSpace S) : Prop :=
  ∀ h : S.Hole, (U.cache h).Valid

/-- Every hole cache in `U` is saturated under its grammar's production rules. -/
def AllSaturated (U : SearchSpace S) : Prop :=
  ∀ h : S.Hole, (U.cache h).IsSaturated

/-- A completion `e` is cached in `U` if every hole expression lies in `L(V_h)`. -/
def CachedCompletion (U : SearchSpace S) (e : Completion S) : Prop :=
  ∀ h : S.Hole, e.expr h ∈ (U.cache h).language

/-- Full loop invariant maintained by `Synth` on search space `U` with respect to `Φ`:
valid caches, duplicate-free interpretation list equal to `interp(Π)`, and sound pruning
constraints (`e ⊭ Π → e ⊭ Φ`). -/
def ValidInvariant (U : SearchSpace S) (Φ : ProtocolProperty S.State) : Prop :=
  U.AllValid ∧
  U.interps.Nodup ∧
  ({α | α ∈ U.interps} = U.constraint.interps) ∧
  (∀ e : Completion S, ¬ U.constraint.Satisfies e → ¬ e.toProtocol.Satisfies Φ)

/-- The initial search space satisfies `ValidInvariant` for any property `Φ`. -/
theorem validInvariant_init (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (Φ : ProtocolProperty S.State) :
    (init S).ValidInvariant Φ := by
  refine ⟨fun h ↦ AnnotatedCache.valid_empty (S.grammar h) [], List.nodup_nil, ?_, ?_⟩
  · ext α
    simp [init]
  · intro e hnsat
    exact absurd (PruningConstraint.satisfies_top e) hnsat

/-- `Prune(U, π)` (`main.tex:531-532`): conjoin the new pruning constraint `π` onto `U.Π`. -/
def prune (U : SearchSpace S) (π : PruningConstraint S) : SearchSpace S where
  interps := U.interps
  cache := U.cache
  constraint := .and U.constraint π

/-- New interpretations introduced by `π` that are not already in `U.interps`, deduplicated. -/
noncomputable def newInterps (U : SearchSpace S) (π : PruningConstraint S) : List S.State := by
  classical
  exact (π.interpList.filter (fun α ↦ decide (α ∉ U.interps))).dedup

/-- `Abstract(U, π)` (`main.tex:535-536`, `964-969`): append the new interpretations from `π`
to `U.interps` and extend every cached evaluation vector in `U.cache`. -/
noncomputable def abstract (U : SearchSpace S) (π : PruningConstraint S) : SearchSpace S where
  interps := U.interps ++ U.newInterps π
  cache h := (U.cache h).extend (U.newInterps π)
  constraint := U.constraint

/-- Membership in `U.newInterps π`. -/
theorem mem_newInterps_iff (U : SearchSpace S) (π : PruningConstraint S) (α : S.State) :
    α ∈ U.newInterps π ↔ α ∈ π.interps ∧ α ∉ U.interps := by
  classical
  have hdef :
      U.newInterps π = (π.interpList.filter fun α ↦ decide (α ∉ U.interps)).dedup := rfl
  rw [hdef]
  simp [List.mem_dedup, List.mem_filter, PruningConstraint.mem_interpList_iff]

/-- `U.newInterps π` has no duplicates. -/
theorem nodup_newInterps (U : SearchSpace S) (π : PruningConstraint S) :
    (U.newInterps π).Nodup := by
  classical
  exact List.nodup_dedup (π.interpList.filter fun α ↦ decide (α ∉ U.interps))

/-- `Abstract` preserves `U.interps.Nodup`. -/
theorem nodup_abstract (U : SearchSpace S) (π : PruningConstraint S) (hnodup : U.interps.Nodup) :
    (U.abstract π).interps.Nodup := by
  dsimp only [abstract]
  rw [List.nodup_append]
  refine ⟨hnodup, nodup_newInterps U π, fun α hα β hβ heq ↦ ?_⟩
  subst heq
  exact ((mem_newInterps_iff U π α).mp hβ).2 hα

/-- Set of interpretations after `U.abstract π` is `{α | α ∈ U.interps} ∪ π.interps`. -/
theorem interps_set_abstract (U : SearchSpace S) (π : PruningConstraint S) :
    {α | α ∈ (U.abstract π).interps} = {α | α ∈ U.interps} ∪ π.interps := by
  ext α
  have happ : (U.abstract π).interps = U.interps ++ U.newInterps π := rfl
  simp only [happ, Set.mem_ofPred_eq, List.mem_append, mem_newInterps_iff, Set.mem_union]
  tauto

/-- `Abstract` preserves cache validity. -/
theorem allValid_abstract {U : SearchSpace S} (hV : U.AllValid) (π : PruningConstraint S) :
    (U.abstract π).AllValid :=
  fun h ↦ AnnotatedCache.valid_extend (hV h) (U.newInterps π)

/-- Applying `Prune` followed by `Abstract` with a sound pruning constraint preserves
`ValidInvariant Φ`. -/
theorem validInvariant_abstract_prune {U : SearchSpace S} {Φ : ProtocolProperty S.State}
    (hinv : U.ValidInvariant Φ) {π : PruningConstraint S}
    (hsound : ∀ e : Completion S, ¬ π.Satisfies e → ¬ e.toProtocol.Satisfies Φ) :
    ((U.prune π).abstract π).ValidInvariant Φ := by
  obtain ⟨hV, hnodup, hinterps, hpruning⟩ := hinv
  refine ⟨allValid_abstract hV π, nodup_abstract (U.prune π) π hnodup, ?_, ?_⟩
  · rw [interps_set_abstract]
    dsimp only [abstract, prune]
    rw [PruningConstraint.interps_and, hinterps]
  · intro e hnsat
    dsimp only [abstract, prune] at hnsat
    rw [PruningConstraint.satisfies_and, not_and_or] at hnsat
    rcases hnsat with h1 | h2
    · exact hpruning e h1
    · exact hsound e h2

end SearchSpace

/-- **Lemma 6** (`lem:reduction-complete`, `main.tex:1010-1016`, general multi-hole sketch):
Suppose:
1. `e ⊭ Π → e ⊭ Φ` for all completions `e` of `S`,
2. `{α | α ∈ 𝒜} = interp(Π)`,
3. each hole cache `V h` is valid and saturated under `𝒜`, and
4. no completion `e` with `∀ h, e.expr h ∈ L(G_h) ∩ L(V_h)` satisfies `Π`.
Then no completion of `S` satisfies `Φ`. -/
theorem reduction_complete {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} {π : PruningConstraint S} {𝒜 : List S.State}
    {V : (h : S.Hole) → AnnotatedCache (S.grammar h) 𝒜}
    (hprune : ∀ e : Completion S, ¬ π.Satisfies e → ¬ e.toProtocol.Satisfies Φ)
    (h𝒜 : {α | α ∈ 𝒜} = π.interps)
    (hValid : ∀ h, (V h).Valid)
    (hSat : ∀ h, (V h).IsSaturated)
    (hNone : ∀ e : Completion S,
      (∀ h, e.expr h ∈ (S.grammar h).language ∩ (V h).language) → ¬ π.Satisfies e) :
    ∀ e : Completion S, ¬ e.toProtocol.Satisfies Φ := by
  intro e₁
  have hex : ∀ h : S.Hole, ∃ e₂ ∈ (S.grammar h).language ∩ (V h).language,
      (S.grammar h).InterpEquiv {α | α ∈ 𝒜} (e₁.expr h) e₂ := by
    intro h
    by_cases hmem : e₁.expr h ∈ (V h).language
    · exact ⟨e₁.expr h, ⟨e₁.mem_lang h, hmem⟩, (S.grammar h).interpEquiv_refl _ _⟩
    · exact AnnotatedCache.exists_interpEquiv_mem_inter_of_mem_sdiff (hValid h) (hSat h)
        ⟨e₁.mem_lang h, hmem⟩
  choose f hf_mem hf_equiv using hex
  let e₂ : Completion S := ⟨f, fun h ↦ (hf_mem h).1⟩
  have hnotSat₂ : ¬ π.Satisfies e₂ := hNone e₂ hf_mem
  have hEquiv : Completion.InterpEquiv {α | α ∈ 𝒜} e₁ e₂ := by
    rw [Completion.interpEquiv_iff]
    intro h s hs
    exact (ExprGrammar.interpEquiv_iff (S.grammar h) _ _ _).mp (hf_equiv h) s hs
  have hnotSat₁ : ¬ π.Satisfies e₁ := by
    intro hsat₁
    exact hnotSat₂ ((PruningConstraint.satisfies_iff_of_interpEquiv h𝒜 hEquiv).mp hsat₁)
  exact hprune e₁ hnotSat₁

/-- **Lemma 6** (`lem:reduction-complete`, `main.tex:1010-1016`, single-hole specialization):
For a single-hole sketch (`∀ h, h = h₀`), if `e ⊭ Π → e ⊭ Φ`, `𝒜 = interp(Π)`, the hole
cache `V` is valid and saturated, and no cached expression in `L(G) ∩ L(V)` satisfies `Π`,
then no completion of `S` satisfies `Φ`. -/
theorem reduction_complete_singleHole {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (h₀ : S.Hole) (huniq : ∀ h : S.Hole, h = h₀)
    {Φ : ProtocolProperty S.State} {π : PruningConstraint S} {𝒜 : List S.State}
    {V : AnnotatedCache (S.grammar h₀) 𝒜}
    (hprune : ∀ e : Completion S, ¬ π.Satisfies e → ¬ e.toProtocol.Satisfies Φ)
    (h𝒜 : {α | α ∈ 𝒜} = π.interps)
    (hValid : V.Valid)
    (hSat : V.IsSaturated)
    (hNone : ∀ e : Completion S,
      e.expr h₀ ∈ (S.grammar h₀).language ∩ V.language → ¬ π.Satisfies e) :
    ∀ e : Completion S, ¬ e.toProtocol.Satisfies Φ := by
  let V' : (h : S.Hole) → AnnotatedCache (S.grammar h) 𝒜 := fun h ↦
    (huniq h).symm ▸ V
  refine reduction_complete (V := V') hprune h𝒜 ?_ ?_ ?_
  · intro h
    cases huniq h
    exact hValid
  · intro h
    cases huniq h
    exact hSat
  · intro e he
    exact hNone e (by simpa [V'] using he h₀)

/-- Predicate stating that hole `h`'s cache in `U` admits a bottom-up production expansion
producing a previously uncached annotated non-terminal. -/
def CanExpandHole {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (U : SearchSpace S) (h : S.Hole) : Prop :=
  ∃ (p : Production (S.grammar h).NT (S.grammar h).sortOf Op),
    p ∈ (S.grammar h).prods ∧
    ∃ (cs : (i : Fin p.arity) →
        Fin U.interps.length → SortVal DataVal ((S.grammar h).sortOf (p.rhs i)))
      (es : (i : Fin p.arity) → Expr Op ((S.grammar h).sortOf (p.rhs i))),
      (∀ i, U.cache h (p.rhs i) (cs i) = some (es i)) ∧
      U.cache h p.lhs ((S.grammar h).evalVec U.interps (.app p.op es)) = none

/-- A hole cache is saturated iff it admits no further expansion step. -/
theorem not_canExpandHole_iff_isSaturated {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (U : SearchSpace S) (h : S.Hole) :
    ¬ CanExpandHole U h ↔ (U.cache h).IsSaturated := by
  rw [AnnotatedCache.isSaturated_iff]
  unfold CanExpandHole
  constructor
  · intro hno p hp cs es hes
    by_contra hnone
    push Not at hnone
    exact hno ⟨p, hp, cs, es, hes, Option.eq_none_iff_forall_ne_some.mpr hnone⟩
  · rintro hsat ⟨p, hp, cs, es, hes, hnone⟩
    obtain ⟨e', he'⟩ := hsat p hp cs es hes
    rw [hnone] at he'
    cases he'

/-- Outcome of a single step of the `Pick` subroutine (`main.tex:914-927`). -/
inductive PickStepResult (S : ProtocolSketch Var Act DataSrt DataVal Op) where
  /-- Populated one new annotated non-terminal in a hole cache; enumeration continues. -/
  | expand (U' : SearchSpace S)
  /-- Returned a candidate completion `e` satisfying `U.constraint`. -/
  | found (e : Completion S) (U' : SearchSpace S)
  /-- All hole caches are saturated and no cached completion satisfies `U.constraint` (`⊥`). -/
  | exhausted (U' : SearchSpace S)

/-- Update a single hole's cache in search space `U`. -/
noncomputable def SearchSpace.updateHoleCache {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (U : SearchSpace S) (h : S.Hole)
    (V' : AnnotatedCache (S.grammar h) U.interps) : SearchSpace S where
  interps := U.interps
  cache h' := by
    classical
    exact if hh : h' = h then hh ▸ V' else U.cache h'
  constraint := U.constraint

/-- One step of the bottom-up `Pick` enumerator on search space `U`:
1. if a cached completion already satisfies `U.constraint`, return `.found e U`;
2. else if some hole cache admits a bottom-up rule expansion, insert the new representative
   and return `.expand U'`;
3. else all hole caches are saturated with no valid candidate, so return `.exhausted U`. -/
noncomputable def pickStep {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (U : SearchSpace S) : PickStepResult S := by
  classical
  exact if hfound : ∃ e : Completion S, U.CachedCompletion e ∧ U.constraint.Satisfies e then
    .found (Classical.choose hfound) U
  else if hexp : ∃ h : S.Hole, CanExpandHole U h then
    let h := Classical.choose hexp
    have hcan : CanExpandHole U h := Classical.choose_spec hexp
    let p := Classical.choose hcan
    have hp_rest := Classical.choose_spec hcan
    have hcs_rest := Classical.choose_spec hp_rest.2
    let es := Classical.choose hcs_rest
    let eNew : Expr Op ((S.grammar h).sortOf p.lhs) := .app p.op es
    let cNew := (S.grammar h).evalVec U.interps eNew
    .expand (U.updateHoleCache h ((U.cache h).insert p.lhs cNew eNew))
  else
    .exhausted U

/-- Specification of `.found` from `pickStep`. -/
theorem pickStep_found_spec {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {U U' : SearchSpace S} {e : Completion S} (hstep : pickStep U = .found e U') :
    U' = U ∧ U.CachedCompletion e ∧ U.constraint.Satisfies e := by
  classical
  unfold pickStep at hstep
  split_ifs at hstep with hfound hexp
  · cases hstep
    exact ⟨rfl, Classical.choose_spec hfound⟩

/-- Specification of `.exhausted` from `pickStep`. -/
theorem pickStep_exhausted_spec {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {U U' : SearchSpace S} (hstep : pickStep U = .exhausted U') :
    U' = U ∧ U.AllSaturated ∧
      ∀ e : Completion S, U.CachedCompletion e → ¬ U.constraint.Satisfies e := by
  classical
  unfold pickStep at hstep
  split_ifs at hstep with hfound hexp
  · cases hstep
    refine ⟨rfl, fun h ↦ ?_, fun e hcached hsat ↦ hfound ⟨e, hcached, hsat⟩⟩
    rw [← not_canExpandHole_iff_isSaturated]
    exact fun hcan ↦ hexp ⟨h, hcan⟩

/-- Specification of `.expand` from `pickStep`: preserves `interps`, `constraint`, and
`AllValid` (hence `ValidInvariant Φ`), and strictly enlarges the domain of one hole cache
while leaving all other hole caches unchanged. -/
theorem pickStep_expand_spec {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {U U' : SearchSpace S} (hstep : pickStep U = .expand U') (hV : U.AllValid) :
    ∃ (hinterps : U'.interps = U.interps),
      U'.constraint = U.constraint ∧
      U'.AllValid ∧
      ∃ h₀ : S.Hole,
        (U.cache h₀).dom ⊂ (hinterps ▸ U'.cache h₀).dom ∧
        ∀ h, h ≠ h₀ → (hinterps ▸ U'.cache h) = U.cache h := by
  classical
  unfold pickStep at hstep
  split_ifs at hstep with hfound hexp
  · cases hstep
    set h₀ := Classical.choose hexp
    have hcan : CanExpandHole U h₀ := Classical.choose_spec hexp
    set p := Classical.choose hcan
    have hp_rest := Classical.choose_spec hcan
    set cs := Classical.choose hp_rest.2
    have hcs_rest := Classical.choose_spec hp_rest.2
    set es := Classical.choose hcs_rest
    have hes_rest := Classical.choose_spec hcs_rest
    let eNew : Expr Op ((S.grammar h₀).sortOf p.lhs) := .app p.op es
    let cNew := (S.grammar h₀).evalVec U.interps eNew
    have hGenNew : (S.grammar h₀).Generated p.lhs eNew :=
      ExprGrammar.Generated.rule hp_rest.1 es fun i ↦
        ((S.grammar h₀).mem_equivClass_iff U.interps (p.rhs i) (cs i) (es i)).mp
          ((AnnotatedCache.valid_iff (U.cache h₀)).mp (hV h₀) (p.rhs i) (cs i) (es i)
            (hes_rest.1 i)) |>.1
    have hValidNew : ((U.cache h₀).insert p.lhs cNew eNew).Valid :=
      AnnotatedCache.valid_insert (hV h₀)
        (((S.grammar h₀).mem_equivClass_iff U.interps p.lhs cNew eNew).mpr ⟨hGenNew, rfl⟩)
    refine ⟨rfl, rfl, ?_, h₀, ?_, ?_⟩
    · intro h
      dsimp only [SearchSpace.updateHoleCache]
      split_ifs with hh
      · subst hh
        exact hValidNew
      · exact hV h
    · have hcache : (U.updateHoleCache h₀ ((U.cache h₀).insert p.lhs cNew eNew)).cache h₀ =
          (U.cache h₀).insert p.lhs cNew eNew := by
        simp [SearchSpace.updateHoleCache]
      rw [hcache]
      exact AnnotatedCache.dom_ssubset_dom_insert hes_rest.2
    · intro h hne
      dsimp only [SearchSpace.updateHoleCache]
      exact dite_eq_right hne

/-- Iterated `pickStep` runner for `n` steps. -/
noncomputable def pickRun {S : ProtocolSketch Var Act DataSrt DataVal Op} :
    ℕ → SearchSpace S → PickStepResult S
  | 0, U => .expand U
  | n + 1, U =>
    match pickStep U with
    | .expand U' => pickRun n U'
    | res => res

/-- A terminal outcome of `pickRun` persists for all larger step counts. -/
private theorem pickRun_found_mono {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {n : ℕ} {U U' : SearchSpace S} {e : Completion S}
    (h : pickRun n U = .found e U') (m : ℕ) :
    pickRun (n + m) U = .found e U' := by
  induction n generalizing U with
  | zero => simp [pickRun] at h
  | succ k ih =>
    simp only [Nat.succ_add, pickRun] at h ⊢
    cases hstep : pickStep U with
    | expand U₁ =>
      simp only [hstep] at h ⊢
      exact ih h
    | found e₁ U₁ =>
      simp only [hstep] at h ⊢
      exact h
    | exhausted U₁ =>
      simp only [hstep] at h
      cases h

private theorem pickRun_exhausted_mono {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {n : ℕ} {U U' : SearchSpace S}
    (h : pickRun n U = .exhausted U') (m : ℕ) :
    pickRun (n + m) U = .exhausted U' := by
  induction n generalizing U with
  | zero => simp [pickRun] at h
  | succ k ih =>
    simp only [Nat.succ_add, pickRun] at h ⊢
    cases hstep : pickStep U with
    | expand U₁ =>
      simp only [hstep] at h ⊢
      exact ih h
    | found e₁ U₁ =>
      simp only [hstep] at h
      cases h
    | exhausted U₁ =>
      simp only [hstep] at h ⊢
      exact h

/-- Predicate that `Pick(U)` terminates with `some (e, U')` (a valid candidate) or `none` (`⊥`). -/
def PickOutputs {S : ProtocolSketch Var Act DataSrt DataVal Op} (U : SearchSpace S) :
    Option (Completion S × SearchSpace S) → Prop
  | some (e, U') => ∃ n, pickRun n U = .found e U'
  | none => ∃ n U', pickRun n U = .exhausted U'

/-- `PickOutputs` is deterministic. -/
theorem pickOutputs_unique {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {U : SearchSpace S} {r₁ r₂ : Option (Completion S × SearchSpace S)}
    (h₁ : PickOutputs U r₁) (h₂ : PickOutputs U r₂) : r₁ = r₂ := by
  rcases r₁ with _ | ⟨e₁, U₁⟩ <;> rcases r₂ with _ | ⟨e₂, U₂⟩
  · rfl
  · rcases h₁ with ⟨n₁, U₁', h₁⟩
    rcases h₂ with ⟨n₂, h₂⟩
    have h1' := pickRun_exhausted_mono h₁ n₂
    have h2' := pickRun_found_mono h₂ n₁
    rw [Nat.add_comm] at h2'
    rw [h1'] at h2'
    cases h2'
  · rcases h₁ with ⟨n₁, h₁⟩
    rcases h₂ with ⟨n₂, U₂', h₂⟩
    have h1' := pickRun_found_mono h₁ n₂
    have h2' := pickRun_exhausted_mono h₂ n₁
    rw [Nat.add_comm] at h2'
    rw [h1'] at h2'
    cases h2'
  · rcases h₁ with ⟨n₁, h₁⟩
    rcases h₂ with ⟨n₂, h₂⟩
    have h1' := pickRun_found_mono h₁ n₂
    have h2' := pickRun_found_mono h₂ n₁
    rw [Nat.add_comm] at h2'
    rw [h1'] at h2'
    cases h2'
    rfl

/-- The partial `Pick(U)` subroutine returning `some (e, U')` or `none` (`⊥`)
(`main.tex:523-536`, `914-927`). -/
noncomputable def pick {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (U : SearchSpace S) : Part (Option (Completion S × SearchSpace S)) where
  Dom := ∃ res, PickOutputs U res
  get h := Classical.choose h

/-- Membership characterization for `pick U`. -/
theorem mem_pick_iff {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (U : SearchSpace S) (res : Option (Completion S × SearchSpace S)) :
    res ∈ pick U ↔ PickOutputs U res := by
  constructor
  · intro ⟨hdom, heq⟩
    rw [← heq]
    exact Classical.choose_spec hdom
  · intro h
    refine ⟨⟨res, h⟩, ?_⟩
    exact pickOutputs_unique (Classical.choose_spec ⟨res, h⟩) h

/-- **Lemma 7** (`lem:pick-complete`, `main.tex:1027-1031`):
If `U` satisfies the search-space invariant for `Φ` and `Pick(U) = ⊥` (`none ∈ pick U`),
then there is no completion of the sketch `S` that satisfies `Φ`. -/
theorem pick_complete {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} {U : SearchSpace S}
    (hinv : U.ValidInvariant Φ) (hbot : none ∈ pick U) :
    ∀ e : Completion S, ¬ e.toProtocol.Satisfies Φ := by
  rw [mem_pick_iff] at hbot
  rcases hbot with ⟨n, U', hrun⟩
  induction n generalizing U with
  | zero => simp [pickRun] at hrun
  | succ k ih =>
    simp only [pickRun] at hrun
    cases hstep : pickStep U with
    | expand U₁ =>
      simp only [hstep] at hrun
      obtain ⟨hinterps, hconstr, hV₁, _⟩ := pickStep_expand_spec hstep hinv.1
      have hinv₁ : U₁.ValidInvariant Φ := by
        obtain ⟨_, hnodup, hset, hprune⟩ := hinv
        refine ⟨hV₁, ?_, ?_, ?_⟩
        · rw [hinterps]; exact hnodup
        · rw [hinterps, hconstr]; exact hset
        · rw [hconstr]; exact hprune
      exact ih hinv₁ hrun
    | found e₁ U₁ =>
      simp only [hstep] at hrun
      cases hrun
    | exhausted U₁ =>
      simp only [hstep] at hrun
      obtain ⟨rfl, hSat, hNone⟩ := pickStep_exhausted_spec hstep
      obtain ⟨hV, _, hset, hprune⟩ := hinv
      exact reduction_complete hprune hset hV hSat (fun e he ↦ hNone e fun h ↦ (he h).2)

end SearchSpaceAndPick

section SynthAlgorithm

variable {Var : Type u₁} {Act : Type u₂} {DataSrt : Type u₃}
variable {DataVal : DataSrt → Type w}
variable {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}

/-- Sound, counterexample-producing model checker (verifier) for sketch `S` and property `Φ`
(`main.tex:172-177`, `484-485`, `518-521`). -/
structure Verifier (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (Φ : ProtocolProperty S.State) where
  /-- Check whether completion `e` satisfies `Φ`; `none` denotes valid and `some cex` returns
  a counterexample. -/
  check : Completion S → Option (Counterexample S.State Act)
  /-- Soundness of positive verification (`main.tex:1052-1053`). -/
  sound : ∀ e, check e = none → e.toProtocol.Satisfies Φ
  /-- Validity of returned counterexamples. -/
  cex_valid : ∀ e cex, check e = some cex → e.toProtocol.IsCounterexample Φ cex

/-- Execution state of the CEGIS `Synth` algorithm (`main.tex:511-522`). -/
inductive SynthState (S : ProtocolSketch Var Act DataSrt DataVal Op) where
  /-- Active search in reduced search space `U`. -/
  | searching (U : SearchSpace S)
  /-- Terminated with `some e` (synthesized completion) or `none` (`⊥`, unrealizable). -/
  | done (res : Option (Completion S))

/-- One small-step transition of `Synth(S, Φ)` (`main.tex:511-522`). -/
noncomputable def synthStep {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (ver : Verifier S Φ) : SynthState S → SynthState S
  | .done res => .done res
  | .searching U =>
    match pickStep U with
    | .expand U' => .searching U'
    | .exhausted _ => .done none
    | .found e U' =>
      match ver.check e with
      | none => .done (some e)
      | some cex =>
        let π := generalize cex e
        .searching ((U'.prune π).abstract π)

/-- Once `synthStep` reaches `.done res`, it stays at `.done res`. -/
private theorem synthStep_iterate_done {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (ver : Verifier S Φ) (res : Option (Completion S)) (k : ℕ) :
    (synthStep ver)^[k] (.done res) = .done res := by
  induction k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, synthStep, ih]

/-- State invariant preserved at every step of `synthStep`:
either searching in a `ValidInvariant` space, or finished with a solution of Problem 1. -/
private def SynthStateInv {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (Φ : ProtocolProperty S.State) : SynthState S → Prop
  | .searching U => U.ValidInvariant Φ
  | .done res => IsSynthesisSolution S Φ res

private theorem synthStateInv_step {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (ver : Verifier S Φ) {st : SynthState S} (hinv : SynthStateInv Φ st) :
    SynthStateInv Φ (synthStep ver st) := by
  cases st with
  | done res => exact hinv
  | searching U =>
    dsimp only [synthStep]
    cases hstep : pickStep U with
    | expand U' =>
      obtain ⟨hinterps, hconstr, hV', _⟩ := pickStep_expand_spec hstep hinv.1
      obtain ⟨_, hnodup, hset, hprune⟩ := hinv
      refine ⟨hV', ?_, ?_, ?_⟩
      · rw [hinterps]; exact hnodup
      · rw [hinterps, hconstr]; exact hset
      · rw [hconstr]; exact hprune
    | exhausted U' =>
      have hbot : none ∈ pick U := by
        rw [mem_pick_iff]
        exact ⟨1, U', by simp [pickRun, hstep]⟩
      exact pick_complete hinv hbot
    | found e U' =>
      obtain ⟨rfl, _, _⟩ := pickStep_found_spec hstep
      cases hchk : ver.check e with
      | none =>
        simpa [hchk, SynthStateInv, IsSynthesisSolution] using ver.sound e hchk
      | some cex =>
        have hcex := ver.cex_valid e cex hchk
        simpa [hchk, SynthStateInv] using SearchSpace.validInvariant_abstract_prune hinv
          (fun e₂ hnsat ↦ (generalize_backward hcex e₂).1 hnsat)

private theorem synthStateInv_iterate {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (ver : Verifier S Φ) (n : ℕ) :
    SynthStateInv Φ ((synthStep ver)^[n] (.searching (SearchSpace.init S))) := by
  induction n with
  | zero => exact SearchSpace.validInvariant_init S Φ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact synthStateInv_step ver ih

/-- Determinism of `synthStep` termination results. -/
private theorem synthStep_done_unique {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (ver : Verifier S Φ) {st : SynthState S} {n₁ n₂ : ℕ} {r₁ r₂ : Option (Completion S)}
    (h₁ : (synthStep ver)^[n₁] st = .done r₁) (h₂ : (synthStep ver)^[n₂] st = .done r₂) :
    r₁ = r₂ := by
  have h1' : (synthStep ver)^[n₂ + n₁] st = .done r₁ := by
    rw [Function.iterate_add_apply, h₁, synthStep_iterate_done]
  have h2' : (synthStep ver)^[n₁ + n₂] st = .done r₂ := by
    rw [Function.iterate_add_apply, h₂, synthStep_iterate_done]
  rw [Nat.add_comm] at h2'
  rw [h1'] at h2'
  exact SynthState.done.inj h2'

/-- The top-level CEGIS synthesis procedure `Synth(S, Φ)` (`main.tex:511-522`), represented
as a partial function (`Part`) returning `some e` (a correct completion) or `none` (`⊥`). -/
noncomputable def synth (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (Φ : ProtocolProperty S.State) [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (ver : Verifier S Φ) : Part (Option (Completion S)) where
  Dom := ∃ n res, (synthStep ver)^[n] (.searching (SearchSpace.init S)) = .done res
  get h := Classical.choose (Classical.choose_spec h)

/-- Characterization of termination (`Dom`) of `synth S Φ ver`. -/
theorem synth_dom_iff (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (Φ : ProtocolProperty S.State) [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (ver : Verifier S Φ) :
    (synth S Φ ver).Dom ↔
      ∃ n res, (synthStep ver)^[n] (.searching (SearchSpace.init S)) = .done res := by rfl

/-- Characterization of output membership `res ∈ synth S Φ ver`. -/
theorem mem_synth_iff (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (Φ : ProtocolProperty S.State) [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (ver : Verifier S Φ) (res : Option (Completion S)) :
    res ∈ synth S Φ ver ↔
      ∃ n, (synthStep ver)^[n] (.searching (SearchSpace.init S)) = .done res := by
  constructor
  · intro ⟨hdom, heq⟩
    rw [← heq]
    exact ⟨Classical.choose hdom, Classical.choose_spec (Classical.choose_spec hdom)⟩
  · intro ⟨n, hn⟩
    have hdom : (synth S Φ ver).Dom := ⟨n, res, hn⟩
    refine ⟨hdom, ?_⟩
    exact synthStep_done_unique ver (Classical.choose_spec (Classical.choose_spec hdom)) hn

/-- **Theorem 3** (`thm:soundness`, `main.tex:1045-1049`):
If `Synth(S, Φ) = e` with `e ≠ ⊥` (`some e ∈ synth S Φ ver`), then `e` is a completion of
the sketch `S` and `e` satisfies the property `Φ`. -/
theorem synth_sound {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {ver : Verifier S Φ} {e : Completion S} (hmem : some e ∈ synth S Φ ver) :
    (∀ h : S.Hole, e.expr h ∈ (S.grammar h).language) ∧ e.toProtocol.Satisfies Φ := by
  obtain ⟨n, hn⟩ := (mem_synth_iff S Φ ver (some e)).mp hmem
  have hinv := synthStateInv_iterate ver n
  rw [hn] at hinv
  exact ⟨e.mem_lang, hinv⟩

/-- **Theorem 4** (`thm:completeness`, `main.tex:1059-1063`):
If `Synth(S, Φ) = ⊥` (`none ∈ synth S Φ ver`), then there is no completion of the sketch `S`
that satisfies the property `Φ`. -/
theorem synth_complete {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {ver : Verifier S Φ} (hmem : none ∈ synth S Φ ver) :
    ∀ e : Completion S, ¬ e.toProtocol.Satisfies Φ := by
  obtain ⟨n, hn⟩ := (mem_synth_iff S Φ ver none).mp hmem
  have hinv := synthStateInv_iterate ver n
  rw [hn] at hinv
  exact hinv

/-! ### Termination (Theorem 5) -/

/-- Evaluation profile of a completion `e` across all holes and all interpretations in `𝒜`. -/
private def evalProfile {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (𝒜 : List S.State) (e : Completion S) :
    (h : S.Hole) → Fin 𝒜.length → SortVal DataVal (S.holeSrt h) :=
  fun h ↦ (S.grammar h).evalVec 𝒜 (e.expr h)

/-- Set of evaluation profiles realized by completions of `S` satisfying `π`. -/
private def satisfyingProfiles (S : ProtocolSketch Var Act DataSrt DataVal Op)
    (𝒜 : List S.State) (π : PruningConstraint S) :
    Set ((h : S.Hole) → Fin 𝒜.length → SortVal DataVal (S.holeSrt h)) :=
  { p | ∃ e : Completion S, evalProfile 𝒜 e = p ∧ π.Satisfies e }

private theorem satisfyingProfiles_finite {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Finite S.Hole]
    (hfin : ∀ h : S.Hole, (S.grammar h).HasFiniteQuotients)
    (𝒜 : List S.State) (π : PruningConstraint S) :
    (satisfyingProfiles S 𝒜 π).Finite := by
  have hpi : { f : (h : S.Hole) → Fin 𝒜.length → SortVal DataVal (S.holeSrt h) |
      ∀ h : S.Hole, f h ∈ (S.grammar h).reachableStartVecs 𝒜 }.Finite :=
    Set.Finite.pi' fun h ↦
      (S.grammar h).reachableStartVecs_finite
        ((ExprGrammar.hasFiniteQuotients_iff (S.grammar h)).mp (hfin h) 𝒜)
  refine hpi.subset ?_
  rintro p ⟨e, rfl, _⟩ h
  exact ((S.grammar h).mem_reachableStartVecs_iff 𝒜 _).mpr ⟨e.expr h, e.mem_lang h, rfl⟩

/-- Lexicographic termination measure `(m₁, m₂, m₃)` on `SearchSpace S`:
1. `m₁`: remaining unvisited states (`|State| - |𝒜|`),
2. `m₂`: remaining `≡_𝒜`-equivalence classes of completions satisfying `Π`,
3. `m₃`: total unpopulated reachable annotated non-terminals across all holes. -/
private noncomputable def synthMeasure {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole] [Fintype S.State]
    (U : SearchSpace S) : ℕ × ℕ × ℕ :=
  (Fintype.card S.State - U.interps.length,
   (satisfyingProfiles S U.interps U.constraint).ncard,
   ∑ h : S.Hole, ((S.grammar h).reachableAnnotated U.interps \ (U.cache h).dom).ncard)

/-- Lexicographic relation on `ℕ × ℕ × ℕ`. -/
private abbrev Lex3 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

private theorem wf_lex3 : WellFounded Lex3 :=
  WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

private theorem lex3_of_lt₁ {x y : ℕ × ℕ × ℕ} (h : x.1 < y.1) : Lex3 x y := by
  rcases x with ⟨a₁, b₁, c₁⟩; rcases y with ⟨a₂, b₂, c₂⟩
  exact Prod.Lex.left _ _ h

private theorem lex3_of_lt₂ {x y : ℕ × ℕ × ℕ} (h1 : x.1 = y.1) (h2 : x.2.1 < y.2.1) :
    Lex3 x y := by
  rcases x with ⟨a₁, b₁, c₁⟩; rcases y with ⟨a₂, b₂, c₂⟩
  dsimp only at h1 h2
  subst h1
  exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)

private theorem lex3_of_lt₃ {x y : ℕ × ℕ × ℕ} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1)
    (h3 : x.2.2 < y.2.2) : Lex3 x y := by
  rcases x with ⟨a₁, b₁, c₁⟩; rcases y with ⟨a₂, b₂, c₂⟩
  dsimp only at h1 h2 h3
  subst h1; subst h2
  exact Prod.Lex.right _ (Prod.Lex.right _ h3)

private theorem synth_reaches_done_of_measure {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    [Fintype S.State]
    (hfin : ∀ h : S.Hole, (S.grammar h).HasFiniteQuotients)
    (ver : Verifier S Φ) :
    ∀ m : ℕ × ℕ × ℕ, ∀ U : SearchSpace S,
      U.ValidInvariant Φ → synthMeasure U = m →
      ∃ n res, (synthStep ver)^[n] (.searching U) = .done res := by
  intro m
  induction m using wf_lex3.induction with
  | h m ih =>
  intro U hinv hm
  cases hstep : pickStep U with
  | exhausted U' =>
    refine ⟨1, none, ?_⟩
    simp [synthStep, hstep]
  | expand U' =>
    obtain ⟨hinterps, hconstr, hV', h₀, hssub, hother⟩ := pickStep_expand_spec hstep hinv.1
    have hinv' : U'.ValidInvariant Φ := by
      have hst := synthStateInv_step ver (st := .searching U) hinv
      simpa [synthStep, hstep, SynthStateInv] using hst
    have hstepEq : synthStep ver (.searching U) = .searching U' := by
      simp [synthStep, hstep]
    have hlt3 : (synthMeasure U').2.2 < (synthMeasure U).2.2 := by
      cases U' with
      | mk interps' cache' constr' =>
        dsimp only at hinterps hconstr hV' hssub hother ⊢
        subst hinterps
        dsimp only [synthMeasure] at hssub hother ⊢
        apply Finset.sum_lt_sum
        · intro h _
          by_cases hh : h = h₀
          · subst hh
            apply Set.ncard_le_ncard
            · exact Set.sdiff_subset_sdiff_right hssub.1
            · exact ((ExprGrammar.hasFiniteQuotients_iff (S.grammar h)).mp
                (hfin h) U.interps).sdiff
          · rw [hother h hh]
        · refine ⟨h₀, Finset.mem_univ h₀, ?_⟩
          apply Set.ncard_lt_ncard
          · refine ⟨Set.sdiff_subset_sdiff_right hssub.1, ?_⟩
            intro hsub
            obtain ⟨x, hx', hxnot⟩ := Set.exists_of_ssubset hssub
            have hxreach : x ∈ (S.grammar h₀).reachableAnnotated U.interps :=
              AnnotatedCache.dom_subset_reachable (hV' h₀) hx'
            have hmem := hsub ⟨hxreach, hxnot⟩
            exact hmem.2 hx'
          · exact ((ExprGrammar.hasFiniteQuotients_iff (S.grammar h₀)).mp
              (hfin h₀) U.interps).sdiff
    have hlex : Lex3 (synthMeasure U') m := by
      rw [← hm]
      refine lex3_of_lt₃ (by simp [synthMeasure, hinterps]) ?_ hlt3
      cases U' with
      | mk interps' cache' constr' =>
        dsimp only [synthMeasure] at hinterps hconstr ⊢
        subst hinterps
        subst hconstr
        rfl
    obtain ⟨n, res, hn⟩ := ih (synthMeasure U') hlex U' hinv' rfl
    refine ⟨n + 1, res, ?_⟩
    rw [Function.iterate_succ_apply, hstepEq]
    exact hn
  | found e U' =>
    obtain ⟨hUeq, _, hsatU⟩ := pickStep_found_spec hstep
    subst hUeq
    cases hchk : ver.check e with
    | none =>
      refine ⟨1, some e, ?_⟩
      simp [synthStep, hstep, hchk]
    | some cex =>
      let π := generalize cex e
      let U'' := (U'.prune π).abstract π
      have hcex := ver.cex_valid e cex hchk
      have hinv'' : U''.ValidInvariant Φ :=
        SearchSpace.validInvariant_abstract_prune hinv
          (fun e₂ hnsat ↦ (generalize_backward hcex e₂).1 hnsat)
      have hstepEq : synthStep ver (.searching U') = .searching U'' := by
        simp [synthStep, hstep, hchk, U'', π]
      have hlex : Lex3 (synthMeasure U'') m := by
        rw [← hm]
        by_cases hnew : (U'.prune π).newInterps π = []
        · have hinterpsEq : U''.interps = U'.interps := by
            dsimp only [U'', SearchSpace.abstract]
            rw [hnew]
            simp [SearchSpace.prune]
          have hsubInterps : π.interps ⊆ {α | α ∈ U'.interps} := by
            intro α hα
            by_contra hnot
            have hmem : α ∈ (U'.prune π).newInterps π :=
              (SearchSpace.mem_newInterps_iff (U'.prune π) π α).mpr ⟨hα, hnot⟩
            rw [hnew] at hmem
            cases hmem
          have h1 : (synthMeasure U'').1 = (synthMeasure U').1 := by
            simp [synthMeasure, hinterpsEq]
          have h2 : (synthMeasure U'').2.1 < (synthMeasure U').2.1 := by
            dsimp only [synthMeasure]
            rw [hinterpsEq]
            change (satisfyingProfiles S U'.interps (.and U'.constraint π)).ncard <
              (satisfyingProfiles S U'.interps U'.constraint).ncard
            apply Set.ncard_lt_ncard
            · refine ⟨?_, ?_⟩
              · rintro p ⟨e', rfl, hsat'⟩
                rw [PruningConstraint.satisfies_and] at hsat'
                exact ⟨e', rfl, hsat'.1⟩
              · intro hsub
                have hmemU : evalProfile U'.interps e ∈
                    satisfyingProfiles S U'.interps U'.constraint := ⟨e, rfl, hsatU⟩
                obtain ⟨e', hprof, hsatAnd⟩ := hsub hmemU
                rw [PruningConstraint.satisfies_and] at hsatAnd
                have hequiv : Completion.InterpEquiv {α | α ∈ U'.interps} e' e := by
                  rw [Completion.interpEquiv_iff]
                  intro h s hs
                  have hvec := (ExprGrammar.evalVec_eq_iff_interpEquiv (S.grammar h) U'.interps
                    (e'.expr h) (e.expr h)).mp (congrFun hprof h)
                  exact (ExprGrammar.interpEquiv_iff (S.grammar h) _ _ _).mp hvec s hs
                have hsatPi : π.Satisfies e :=
                  (PruningConstraint.satisfies_iff_of_interpEquiv_superset hsubInterps hequiv).mp
                    hsatAnd.2
                exact (generalize_forward hcex).1 hsatPi
            · exact satisfyingProfiles_finite hfin U'.interps U'.constraint
          exact lex3_of_lt₂ h1 h2
        · have hpos : 0 < ((U'.prune π).newInterps π).length :=
            List.length_pos_of_ne_nil hnew
          have hlen_gt : U'.interps.length < U''.interps.length := by
            change U'.interps.length < (U'.interps ++ (U'.prune π).newInterps π).length
            rw [List.length_append]
            omega
          have hlen_le : U''.interps.length ≤ Fintype.card S.State :=
            hinv''.2.1.length_le_card
          have h1 : (synthMeasure U'').1 < (synthMeasure U').1 := by
            dsimp only [synthMeasure]
            omega
          exact lex3_of_lt₁ h1
      obtain ⟨n, res, hn⟩ := ih (synthMeasure U'') hlex U'' hinv'' rfl
      refine ⟨n + 1, res, ?_⟩
      rw [Function.iterate_succ_apply, hstepEq]
      exact hn

/-- **Theorem 5** (`thm:termination`, `main.tex:1073-1079`):
Suppose that state variables have finite domains (`Finite S.State`, `main.tex:1081`) and
for each finite set of interpretations `𝒜` each hole grammar `G` has only finitely many
distinct expressions up to interpretation equivalence (`HasFiniteQuotients`). Then
`Synth(S, Φ)` terminates (`(synth S Φ ver).Dom`). -/
theorem synth_terminates {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    [Finite S.State]
    (hfin : ∀ h : S.Hole, (S.grammar h).HasFiniteQuotients)
    (ver : Verifier S Φ) :
    (synth S Φ ver).Dom := by
  let _ : Fintype S.State := Fintype.ofFinite S.State
  exact synth_reaches_done_of_measure hfin ver (synthMeasure (SearchSpace.init S))
    (SearchSpace.init S) (SearchSpace.validInvariant_init S Φ) rfl

/-- Combined solution of **Problem 1** (`problem:instance`, `main.tex:461-466`):
under the finiteness hypotheses of Theorem 5, `Synth(S, Φ)` terminates with a sound and
complete solution to the protocol synthesis problem. -/
theorem synth_solves_synthesis_problem {S : ProtocolSketch Var Act DataSrt DataVal Op}
    {Φ : ProtocolProperty S.State} [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    [Finite S.State]
    (hfin : ∀ h : S.Hole, (S.grammar h).HasFiniteQuotients)
    (ver : Verifier S Φ) :
    ∃ res, res ∈ synth S Φ ver ∧ IsSynthesisSolution S Φ res := by
  have hdom := synth_terminates hfin ver
  refine ⟨(synth S Φ ver).get hdom, Part.get_mem hdom, ?_⟩
  cases hres : (synth S Φ ver).get hdom with
  | none =>
    exact synth_complete (hres ▸ Part.get_mem hdom)
  | some e =>
    exact (synth_sound (hres ▸ Part.get_mem hdom)).2

end SynthAlgorithm

end Papers.arxiv_2501_14585
