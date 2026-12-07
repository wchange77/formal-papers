module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Basile, "Non-reducible Modal
   Transition Systems", arXiv:2310.08412, https://arxiv.org/abs/2310.08412. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Logic.Equiv.Defs

/-!
# Non-reducible Modal Transition Systems: Core Definitions and Theory

This module formalizes the core definitions and general theory of Davide Basile,
*Non-reducible Modal Transition Systems* (`arXiv:2310.08412`), building directly on the
upstream `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.IsSimulation`, and `Cslib.LTS.Bisimilarity`
carriers.

## Main definitions

- `MTS`: Modal Transition System `(Q, A, init, Δ_∘, Δ_□)` with disjoint optional and necessary
  transition relations (Definition 1, `def:MTS`).
- `StandardMTS` and `mtsEquivStandardMTS`: equivalence with the standard `(Δ_◇, Δ_□)`
  presentation satisfying `Δ_□ ⊆ Δ_◇` (Section 2).
- `PointedLTS`: a `Cslib.LTS` equipped with an initial state, embedded into `MTS` as an
  implementation with empty optional transitions (Section 2).
- `IsModalRefinementRel`, `ModalRefines`, `IsModalImpl`, `ModalImplSubset`: modal refinement
  `⪯ₘ` and its set of implementations `Impl_m` (Definition 2, `def:modrefinement`).
- `MTS.reachTraces`: the set `P_S(s)` of action sequences reaching `s` from the initial state
  via `Cslib.LTS.MTr` (Section 3).
- `MTS.IsNMTS`, `NMTS`: Non-reducible Modal Transition Systems (Definition 3, `def:NMTS`).
- `MTS.IsCMTS`: Coherent Modal Transition Systems (Section 5).
- `IsNMTSRefinementRel`, `NMTSRefines`, `IsNMTSImpl`, `NMTSImplSubset`: NMTS refinement `⪯ₙ`
  and its set of implementations `Impl_n` (Definition 4, `def:refinement`).

## Main results

- `modalRefines_refl`, `modalRefines_trans`, `modalRefines_sound`: modal refinement is a
  preorder and is sound with respect to `Impl_m`.
- `modalRefines_lts_iff_bisimilar`, `nmtsRefines_lts_iff_bisimilar`: on pointed LTSs, both
  modal refinement and NMTS refinement coincide with strong bisimilarity (`Cslib.LTS.Bisimilarity`).
- `MTS.IsCMTS.isNMTS`, `MTS.isNMTS_of_deterministic`, `PointedLTS.toMTS_isNMTS`: every CMTS,
  deterministic MTS, and pointed LTS is an NMTS.
- `NMTSRefines.modalRefines`, `nmtsRefines_refl`: NMTS refinement is reflexive and implies
  modal refinement.
- `nonReducibleNondeterminism_of_nmtsRefines` and
  `discarded_impl_violates_nonReducibleNondeterminism`: general formalization of the
  non-reducible non-determinism property (Section 4).
-/

public section

namespace Papers.arxiv_2310_08412

open Cslib

universe u v w u₁ u₂ u₃

/-! ### Section 2: Modal Transition Systems and Pointed LTSs -/

/-- A Modal Transition System (MTS) `S = (Q, A, init, Δ_∘, Δ_□)` whose transition relation is
partitioned into disjoint optional (`optTr`) and necessary (`mustTr`) transitions
(Definition 1, `def:MTS` of `arXiv:2310.08412`). -/
@[ext]
structure MTS (State : Type u) (Action : Type v) where
  /-- The initial state `s̄ ∈ Q`. -/
  init : State
  /-- Optional transitions `Δ_∘ ⊆ Q × A × Q`. -/
  optTr : State → Action → State → Prop
  /-- Necessary transitions `Δ_□ ⊆ Q × A × Q`. -/
  mustTr : State → Action → State → Prop
  /-- Optional and necessary transitions are disjoint (`Δ_∘ ∩ Δ_□ = ∅`). -/
  disjoint_opt_must : ∀ s a s', ¬ (optTr s a s' ∧ mustTr s a s')

/-- The standard presentation of a Modal Transition System `(Q, A, init, Δ_◇, Δ_□)` with
permitted (`mayTr`) and necessary (`mustTr`) transitions satisfying `Δ_□ ⊆ Δ_◇`
(Section 2 of `arXiv:2310.08412`). -/
@[ext]
structure StandardMTS (State : Type u) (Action : Type v) where
  /-- The initial state. -/
  init : State
  /-- Permitted (may) transitions `Δ_◇`. -/
  mayTr : State → Action → State → Prop
  /-- Necessary (must) transitions `Δ_□`. -/
  mustTr : State → Action → State → Prop
  /-- Every necessary transition is permitted (`Δ_□ ⊆ Δ_◇`). -/
  must_le_may : ∀ s a s', mustTr s a s' → mayTr s a s'

/-- A Labelled Transition System (`Cslib.LTS`) equipped with an initial state, representing an
implementation of an MTS (Section 2 of `arXiv:2310.08412`). -/
@[ext]
structure PointedLTS (State : Type u) (Action : Type v) where
  /-- The underlying `Cslib.LTS`. -/
  lts : LTS State Action
  /-- The initial state. -/
  init : State

namespace MTS

variable {State : Type u} {Action : Type v}

/-- The combined transition relation `Δ = Δ_∘ ∪ Δ_□` of an MTS (`s —a→ s'`). -/
def Tr (S : MTS State Action) (s : State) (a : Action) (s' : State) : Prop :=
  S.optTr s a s' ∨ S.mustTr s a s'

/-- Characterization of the combined transition relation `S.Tr`. -/
theorem tr_iff (S : MTS State Action) (s : State) (a : Action) (s' : State) :
    S.Tr s a s' ↔ S.optTr s a s' ∨ S.mustTr s a s' := Iff.rfl

/-- Every optional transition is a combined transition. -/
theorem Tr.of_opt {S : MTS State Action} {s s' : State} {a : Action} (h : S.optTr s a s') :
    S.Tr s a s' := Or.inl h

/-- Every necessary transition is a combined transition. -/
theorem Tr.of_must {S : MTS State Action} {s s' : State} {a : Action} (h : S.mustTr s a s') :
    S.Tr s a s' := Or.inr h

/-- Optional and necessary transitions cannot coincide on the same triple. -/
theorem not_mustTr_of_optTr {S : MTS State Action} {s s' : State} {a : Action}
    (h : S.optTr s a s') : ¬ S.mustTr s a s' :=
  fun hm ↦ S.disjoint_opt_must s a s' ⟨h, hm⟩

/-- Necessary and optional transitions cannot coincide on the same triple. -/
theorem not_optTr_of_mustTr {S : MTS State Action} {s s' : State} {a : Action}
    (h : S.mustTr s a s') : ¬ S.optTr s a s' :=
  fun ho ↦ S.disjoint_opt_must s a s' ⟨ho, h⟩

/-- The underlying `Cslib.LTS` of an MTS with transition relation `Δ = Δ_∘ ∪ Δ_□`. -/
def toLTS (S : MTS State Action) : LTS State Action where
  Tr := S.Tr

/-- Transitions of `S.toLTS` are combined transitions of `S`. -/
@[simp]
theorem toLTS_tr (S : MTS State Action) (s : State) (a : Action) (s' : State) :
    S.toLTS.Tr s a s' ↔ S.Tr s a s' := by rfl

/-- The `Cslib.LTS` of necessary transitions `Δ_□` of an MTS. -/
def mustLTS (S : MTS State Action) : LTS State Action where
  Tr := S.mustTr

/-- Transitions of `S.mustLTS` are necessary transitions of `S`. -/
@[simp]
theorem mustLTS_tr (S : MTS State Action) (s : State) (a : Action) (s' : State) :
    S.mustLTS.Tr s a s' ↔ S.mustTr s a s' := by rfl

/-- The `Cslib.LTS` of optional transitions `Δ_∘` of an MTS. -/
def optLTS (S : MTS State Action) : LTS State Action where
  Tr := S.optTr

/-- Transitions of `S.optLTS` are optional transitions of `S`. -/
@[simp]
theorem optLTS_tr (S : MTS State Action) (s : State) (a : Action) (s' : State) :
    S.optLTS.Tr s a s' ↔ S.optTr s a s' := by rfl

/-- State `s` enables action `a` (`s —a→`) in `S`. -/
def Enabled (S : MTS State Action) (s : State) (a : Action) : Prop :=
  ∃ s', S.Tr s a s'

/-- Characterization of `S.Enabled`. -/
theorem enabled_iff (S : MTS State Action) (s : State) (a : Action) :
    S.Enabled s a ↔ ∃ s', S.Tr s a s' := Iff.rfl

/-- State `s` enables a necessary `a`-transition (`s —a→_□`) in `S`. -/
def MustEnabled (S : MTS State Action) (s : State) (a : Action) : Prop :=
  ∃ s', S.mustTr s a s'

/-- Characterization of `S.MustEnabled`. -/
theorem mustEnabled_iff (S : MTS State Action) (s : State) (a : Action) :
    S.MustEnabled s a ↔ ∃ s', S.mustTr s a s' := Iff.rfl

/-- State `s` enables an optional `a`-transition (`s —a→_∘`) in `S`. -/
def OptEnabled (S : MTS State Action) (s : State) (a : Action) : Prop :=
  ∃ s', S.optTr s a s'

/-- Characterization of `S.OptEnabled`. -/
theorem optEnabled_iff (S : MTS State Action) (s : State) (a : Action) :
    S.OptEnabled s a ↔ ∃ s', S.optTr s a s' := Iff.rfl

/-- A necessary transition implies action enablement. -/
theorem MustEnabled.enabled {S : MTS State Action} {s : State} {a : Action}
    (h : S.MustEnabled s a) : S.Enabled s a :=
  let ⟨s', hs'⟩ := h
  ⟨s', Tr.of_must hs'⟩

/-- An optional transition implies action enablement. -/
theorem OptEnabled.enabled {S : MTS State Action} {s : State} {a : Action}
    (h : S.OptEnabled s a) : S.Enabled s a :=
  let ⟨s', hs'⟩ := h
  ⟨s', Tr.of_opt hs'⟩

/-- An MTS is an LTS when it has no optional transitions (`Δ_∘ = ∅`). -/
def IsLTS (S : MTS State Action) : Prop :=
  ∀ s a s', ¬ S.optTr s a s'

/-- Characterization of `S.IsLTS`. -/
theorem isLTS_iff (S : MTS State Action) :
    S.IsLTS ↔ ∀ s a s', ¬ S.optTr s a s' := Iff.rfl

/-- In an MTS with no optional transitions, combined and necessary transitions coincide. -/
theorem IsLTS.tr_iff_mustTr {S : MTS State Action} (h : S.IsLTS) (s : State) (a : Action)
    (s' : State) : S.Tr s a s' ↔ S.mustTr s a s' := by
  constructor
  · rintro (ho | hm)
    · exact absurd ho (h s a s')
    · exact hm
  · exact Tr.of_must

/-- Convert a partitioned MTS into the standard `(Δ_◇, Δ_□)` presentation with `Δ_◇ = Δ_∘ ∪ Δ_□`. -/
def toStandard (S : MTS State Action) : StandardMTS State Action where
  init := S.init
  mayTr := S.Tr
  mustTr := S.mustTr
  must_le_may _ _ _ hm := Tr.of_must hm

/-- Initial state of `S.toStandard`. -/
@[simp]
theorem toStandard_init (S : MTS State Action) : S.toStandard.init = S.init := by rfl

/-- Permitted transitions of `S.toStandard` coincide with combined transitions of `S`. -/
@[simp]
theorem toStandard_mayTr (S : MTS State Action) (s : State) (a : Action) (s' : State) :
    S.toStandard.mayTr s a s' ↔ S.Tr s a s' := by rfl

/-- Necessary transitions of `S.toStandard` coincide with necessary transitions of `S`. -/
@[simp]
theorem toStandard_mustTr (S : MTS State Action) (s : State) (a : Action) (s' : State) :
    S.toStandard.mustTr s a s' ↔ S.mustTr s a s' := by rfl

/-- Convert a standard `(Δ_◇, Δ_□)` MTS into a partitioned MTS with `Δ_∘ = Δ_◇ \ Δ_□`. -/
def ofStandard (S : StandardMTS State Action) : MTS State Action where
  init := S.init
  optTr s a s' := S.mayTr s a s' ∧ ¬ S.mustTr s a s'
  mustTr := S.mustTr
  disjoint_opt_must _ _ _ h := h.1.2 h.2

/-- Initial state of `ofStandard S`. -/
@[simp]
theorem ofStandard_init (S : StandardMTS State Action) : (ofStandard S).init = S.init := by rfl

/-- Optional transitions of `ofStandard S` are permitted non-necessary transitions of `S`. -/
theorem ofStandard_optTr (S : StandardMTS State Action) (s : State) (a : Action) (s' : State) :
    (ofStandard S).optTr s a s' ↔ S.mayTr s a s' ∧ ¬ S.mustTr s a s' := by rfl

/-- Necessary transitions of `ofStandard S` coincide with those of `S`. -/
@[simp]
theorem ofStandard_mustTr (S : StandardMTS State Action) (s : State) (a : Action) (s' : State) :
    (ofStandard S).mustTr s a s' ↔ S.mustTr s a s' := by rfl

/-- Partitioned MTSs `(Q, A, init, Δ_∘, Δ_□)` are in canonical bijection with standard MTSs
`(Q, A, init, Δ_◇, Δ_□)` satisfying `Δ_□ ⊆ Δ_◇` (Section 2 of `arXiv:2310.08412`). -/
def equivStandard : MTS State Action ≃ StandardMTS State Action where
  toFun := toStandard
  invFun := ofStandard
  left_inv S := by
    ext s a s'
    · rfl
    · simp only [ofStandard_optTr, toStandard_mayTr, toStandard_mustTr, tr_iff]
      constructor
      · rintro ⟨ho | hm, hnm⟩
        · exact ho
        · exact absurd hm hnm
      · intro ho
        exact ⟨Or.inl ho, S.not_mustTr_of_optTr ho⟩
    · rfl
  right_inv S := by
    ext s a s'
    · rfl
    · simp only [toStandard_mayTr, ofStandard_mustTr, tr_iff, ofStandard_optTr]
      constructor
      · rintro (⟨hmay, _⟩ | hmust)
        · exact hmay
        · exact S.must_le_may s a s' hmust
      · intro hmay
        by_cases hmust : S.mustTr s a s'
        · exact Or.inr hmust
        · exact Or.inl ⟨hmay, hmust⟩
    · rfl

/-- Forward application of `equivStandard`. -/
@[simp]
theorem equivStandard_apply (S : MTS State Action) :
    equivStandard S = S.toStandard := by rfl

/-- Inverse application of `equivStandard`. -/
@[simp]
theorem equivStandard_symm_apply (S : StandardMTS State Action) :
    equivStandard.symm S = ofStandard S := by rfl

/-- The set `P_S(s) = { w ∈ A* | s̄ —w→ s }` of action sequences reaching state `s` from the
initial state of `S` (Section 3 of `arXiv:2310.08412`), defined via `Cslib.LTS.MTr`. -/
def reachTraces (S : MTS State Action) (s : State) : Set (List Action) :=
  { w | S.toLTS.MTr S.init w s }

/-- Membership characterization for `S.reachTraces`. -/
theorem mem_reachTraces_iff (S : MTS State Action) (s : State) (w : List Action) :
    w ∈ S.reachTraces s ↔ S.toLTS.MTr S.init w s := Iff.rfl

/-- The empty sequence reaches the initial state. -/
theorem nil_mem_reachTraces_init (S : MTS State Action) : [] ∈ S.reachTraces S.init :=
  LTS.MTr.refl

/-- Characterization of when the empty sequence belongs to `P_S(s)`. -/
@[simp]
theorem nil_mem_reachTraces_iff (S : MTS State Action) (s : State) :
    [] ∈ S.reachTraces s ↔ S.init = s :=
  LTS.MTr.nil_iff S.toLTS S.init s

/-- A single transition from the initial state yields a length-1 sequence in `P_S`. -/
theorem single_mem_reachTraces {S : MTS State Action} {a : Action} {s : State}
    (h : S.Tr S.init a s) : [a] ∈ S.reachTraces s :=
  LTS.MTr.single S.toLTS h

/-- Characterization of length-1 sequences in `P_S(s)`. -/
@[simp]
theorem single_mem_reachTraces_iff (S : MTS State Action) (a : Action) (s : State) :
    [a] ∈ S.reachTraces s ↔ S.Tr S.init a s :=
  LTS.MTr.singleton_iff S.toLTS S.init a s

/-- Extending a trace reaching `s` by a transition `s —a→ s'` reaches `s'`. -/
theorem reachTraces_step {S : MTS State Action} {s s' : State} {w : List Action} {a : Action}
    (hw : w ∈ S.reachTraces s) (htr : S.Tr s a s') : w ++ [a] ∈ S.reachTraces s' :=
  LTS.MTr.stepR S.toLTS hw htr

/-- Extending a trace reaching `s` by a multistep transition reaches the target state. -/
theorem reachTraces_comp {S : MTS State Action} {s s' : State} {w₁ w₂ : List Action}
    (hw₁ : w₁ ∈ S.reachTraces s) (hw₂ : S.toLTS.MTr s w₂ s') :
    w₁ ++ w₂ ∈ S.reachTraces s' :=
  LTS.MTr.comp S.toLTS hw₁ hw₂

/-- Non-empty traces reaching `s'` decompose into an initial transition and a remaining path. -/
theorem cons_mem_reachTraces_iff (S : MTS State Action) (a : Action) (w : List Action)
    (s : State) : a :: w ∈ S.reachTraces s ↔ ∃ s', S.Tr S.init a s' ∧ S.toLTS.MTr s' w s :=
  LTS.MTr.cons_iff

/-- A Non-reducible Modal Transition System (NMTS) is an MTS in which states reachable via a common
action sequence never disagree on the modality of an outgoing action
(Definition 3, `def:NMTS` of `arXiv:2310.08412`). -/
def IsNMTS (S : MTS State Action) : Prop :=
  ∀ s s' w, w ∈ S.reachTraces s ∩ S.reachTraces s' →
    ∀ a, ¬ (S.MustEnabled s a ∧ S.OptEnabled s' a)

/-- Characterization of `S.IsNMTS`. -/
theorem isNMTS_iff (S : MTS State Action) :
    S.IsNMTS ↔
      ∀ s s' w, w ∈ S.reachTraces s → w ∈ S.reachTraces s' →
        ∀ a, ¬ (S.MustEnabled s a ∧ S.OptEnabled s' a) := by
  constructor
  · intro h s s' w hw hw' a
    exact h s s' w ⟨hw, hw'⟩ a
  · intro h s s' w hw a
    exact h s s' w hw.1 hw.2 a

/-- Every MTS with no optional transitions (i.e., every LTS) is an NMTS. -/
theorem IsLTS.isNMTS {S : MTS State Action} (h : S.IsLTS) : S.IsNMTS := by
  intro _ s' _ _ a ⟨_, ⟨s'', hs''⟩⟩
  exact h s' a s'' hs''

/-- An MTS is a Coherent Modal Transition System (CMTS) if no action labels both a necessary
transition and an optional transition anywhere in the system (Section 5 of `arXiv:2310.08412`). -/
def IsCMTS (S : MTS State Action) : Prop :=
  ∀ a, ¬ ((∃ s, S.MustEnabled s a) ∧ (∃ s', S.OptEnabled s' a))

/-- Characterization of `S.IsCMTS`. -/
theorem isCMTS_iff (S : MTS State Action) :
    S.IsCMTS ↔ ∀ s s' a, ¬ (S.MustEnabled s a ∧ S.OptEnabled s' a) := by
  constructor
  · intro h s s' a ⟨hm, ho⟩
    exact h a ⟨⟨s, hm⟩, ⟨s', ho⟩⟩
  · intro h a ⟨⟨s, hm⟩, ⟨s', ho⟩⟩
    exact h s s' a ⟨hm, ho⟩

/-- Every Coherent MTS (CMTS) is a Non-reducible MTS (NMTS)
(Section 5 of `arXiv:2310.08412`). -/
theorem IsCMTS.isNMTS {S : MTS State Action} (h : S.IsCMTS) : S.IsNMTS := by
  intro s s' _ _ a ⟨hm, ho⟩
  exact h a ⟨⟨s, hm⟩, ⟨s', ho⟩⟩

/-- If a state invariant `f : State → α` is uniquely determined by the reaching action sequence,
and states with the same `f`-value never disagree on the modality of an outgoing action, then
`S` is an NMTS. -/
theorem isNMTS_of_traceInvariant {α : Type*} (S : MTS State Action) (f : State → α)
    (hf : ∀ s s' w, w ∈ S.reachTraces s → w ∈ S.reachTraces s' → f s = f s')
    (hdisj : ∀ s s' a, f s = f s' → ¬ (S.MustEnabled s a ∧ S.OptEnabled s' a)) :
    S.IsNMTS :=
  (isNMTS_iff S).mpr fun s s' w hw hw' a ↦ hdisj s s' a (hf s s' w hw hw')

/-- In a deterministic LTS, any two states reachable by the same action sequence from the same
origin are equal. -/
private theorem mtr_unique_of_deterministic {lts : LTS State Action} [hdet : lts.Deterministic]
    {s s₁ s₂ : State} {w : List Action} (h₁ : lts.MTr s w s₁) (h₂ : lts.MTr s w s₂) :
    s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | refl => exact h₂.nil_eq
  | stepL htr₁ _ ih =>
    rcases LTS.MTr.cons_iff.mp h₂ with ⟨s', htr₂, hmtr₂⟩
    have heq := hdet.deterministic _ _ _ _ htr₁ htr₂
    subst heq
    exact ih hmtr₂

/-- Every deterministic MTS (whose underlying `toLTS` is `Cslib.LTS.Deterministic`) is an NMTS. -/
theorem isNMTS_of_deterministic (S : MTS State Action) [hdet : S.toLTS.Deterministic] :
    S.IsNMTS := by
  intro s s' w ⟨hw, hw'⟩ a ⟨⟨t₁, hm⟩, ⟨t₂, ho⟩⟩
  have hss' : s = s' := mtr_unique_of_deterministic hw hw'
  subst hss'
  have htt : t₁ = t₂ := hdet.deterministic s a t₁ t₂ (Tr.of_must hm) (Tr.of_opt ho)
  subst htt
  exact S.disjoint_opt_must s a t₁ ⟨ho, hm⟩

end MTS

/-- A bundled Non-reducible Modal Transition System (Definition 3, `def:NMTS` of
`arXiv:2310.08412`). -/
@[ext]
structure NMTS (State : Type u) (Action : Type v) extends MTS State Action where
  /-- Coherent modality across states reachable via the same action sequence. -/
  isNMTS : toMTS.IsNMTS

namespace PointedLTS

variable {State : Type u} {State₁ : Type u₁} {State₂ : Type u₂} {Action : Type v}

/-- Embed a `PointedLTS` into `MTS` with empty optional transitions and `mustTr = lts.Tr`
(Section 2 of `arXiv:2310.08412`). -/
def toMTS (I : PointedLTS State Action) : MTS State Action where
  init := I.init
  optTr _ _ _ := False
  mustTr := I.lts.Tr
  disjoint_opt_must _ _ _ h := h.1

/-- The initial state of `I.toMTS` is `I.init`. -/
@[simp]
theorem toMTS_init (I : PointedLTS State Action) : I.toMTS.init = I.init := by rfl

/-- `I.toMTS` has no optional transitions. -/
@[simp]
theorem toMTS_optTr (I : PointedLTS State Action) (s : State) (a : Action) (s' : State) :
    I.toMTS.optTr s a s' ↔ False := by rfl

/-- Necessary transitions of `I.toMTS` coincide with transitions of `I.lts`. -/
@[simp]
theorem toMTS_mustTr (I : PointedLTS State Action) (s : State) (a : Action) (s' : State) :
    I.toMTS.mustTr s a s' ↔ I.lts.Tr s a s' := by rfl

/-- Combined transitions of `I.toMTS` coincide with transitions of `I.lts`. -/
@[simp]
theorem toMTS_tr (I : PointedLTS State Action) (s : State) (a : Action) (s' : State) :
    I.toMTS.Tr s a s' ↔ I.lts.Tr s a s' := by
  simp only [MTS.tr_iff, toMTS_optTr, toMTS_mustTr, false_or]

/-- The underlying `Cslib.LTS` of `I.toMTS` equals `I.lts`. -/
@[simp]
theorem toMTS_toLTS (I : PointedLTS State Action) : I.toMTS.toLTS = I.lts := by
  ext s a s'
  exact I.toMTS_tr s a s'

/-- The necessary-transition `Cslib.LTS` of `I.toMTS` equals `I.lts`. -/
@[simp]
theorem toMTS_mustLTS (I : PointedLTS State Action) : I.toMTS.mustLTS = I.lts := by
  ext s a s'
  exact I.toMTS_mustTr s a s'

/-- Every embedded pointed LTS satisfies `MTS.IsLTS`. -/
theorem toMTS_isLTS (I : PointedLTS State Action) : I.toMTS.IsLTS :=
  fun _ _ _ h ↦ h

/-- Every embedded pointed LTS is an NMTS. -/
theorem toMTS_isNMTS (I : PointedLTS State Action) : I.toMTS.IsNMTS :=
  I.toMTS_isLTS.isNMTS

/-- Every embedded pointed LTS as a bundled `NMTS`. -/
def toNMTS (I : PointedLTS State Action) : NMTS State Action where
  toMTS := I.toMTS
  isNMTS := I.toMTS_isNMTS

/-- The underlying MTS of `I.toNMTS` is `I.toMTS`. -/
@[simp]
theorem toNMTS_toMTS (I : PointedLTS State Action) : I.toNMTS.toMTS = I.toMTS := by rfl

/-- Reachable traces of `I.toMTS` equal multistep traces in `I.lts`. -/
@[simp]
theorem mem_toMTS_reachTraces_iff (I : PointedLTS State Action) (s : State) (w : List Action) :
    w ∈ I.toMTS.reachTraces s ↔ I.lts.MTr I.init w s := by
  simp only [MTS.mem_reachTraces_iff, toMTS_toLTS, toMTS_init]

/-- Enablement in `I.toMTS` coincides with having an outgoing transition in `I.lts`. -/
theorem toMTS_enabled_iff (I : PointedLTS State Action) (s : State) (a : Action) :
    I.toMTS.Enabled s a ↔ ∃ s', I.lts.Tr s a s' := by
  simp only [MTS.enabled_iff, toMTS_tr]

/-- Two pointed LTSs are strongly bisimilar iff their initial states are related by
`Cslib.LTS.Bisimilarity`. -/
def StronglyBisimilar (I : PointedLTS State₁ Action) (J : PointedLTS State₂ Action) : Prop :=
  LTS.Bisimilarity I.lts J.lts I.init J.init

/-- Characterization of `StronglyBisimilar` via an explicit `Cslib.LTS.IsBisimulation`. -/
theorem stronglyBisimilar_iff (I : PointedLTS State₁ Action) (J : PointedLTS State₂ Action) :
    I.StronglyBisimilar J ↔ ∃ R, R I.init J.init ∧ LTS.IsBisimulation I.lts J.lts R := Iff.rfl

/-- Strong bisimilarity of pointed LTSs is reflexive. -/
theorem stronglyBisimilar_refl (I : PointedLTS State Action) : I.StronglyBisimilar I :=
  LTS.HomBisimilarity.refl I.init

/-- Strong bisimilarity of pointed LTSs is symmetric. -/
theorem StronglyBisimilar.symm {I : PointedLTS State₁ Action} {J : PointedLTS State₂ Action}
    (h : I.StronglyBisimilar J) : J.StronglyBisimilar I :=
  LTS.Bisimilarity.symm h

/-- Strong bisimilarity of pointed LTSs is transitive. -/
theorem StronglyBisimilar.trans {State₃ : Type u₃} {I : PointedLTS State₁ Action}
    {J : PointedLTS State₂ Action} {K : PointedLTS State₃ Action}
    (h₁ : I.StronglyBisimilar J) (h₂ : J.StronglyBisimilar K) : I.StronglyBisimilar K :=
  LTS.Bisimilarity.trans h₁ h₂

end PointedLTS

/-! ### Section 2: Modal Refinement (`⪯ₘ`) and Implementations (`Impl_m`) -/

section ModalRefinement

variable {State₁ : Type u₁} {State₂ : Type u₂} {State₃ : Type u₃} {Action : Type v}

/-- `R ⊆ Q_S × Q_T` is a modal refinement relation between MTSs `S` and `T`
(Definition 2, `def:modrefinement` of `arXiv:2310.08412`). -/
def IsModalRefinementRel (S : MTS State₁ Action) (T : MTS State₂ Action)
    (R : State₁ → State₂ → Prop) : Prop :=
  R S.init T.init ∧
    (∀ s t, R s t → ∀ a t', T.mustTr t a t' → ∃ s', S.mustTr s a s' ∧ R s' t') ∧
    (∀ s t, R s t → ∀ a s', S.Tr s a s' → ∃ t', T.Tr t a t' ∧ R s' t')

/-- Direct characterization of `IsModalRefinementRel`. -/
theorem isModalRefinementRel_iff (S : MTS State₁ Action) (T : MTS State₂ Action)
    (R : State₁ → State₂ → Prop) :
    IsModalRefinementRel S T R ↔
      R S.init T.init ∧
        (∀ s t, R s t → ∀ a t', T.mustTr t a t' → ∃ s', S.mustTr s a s' ∧ R s' t') ∧
        (∀ s t, R s t → ∀ a s', S.Tr s a s' → ∃ t', T.Tr t a t' ∧ R s' t') := Iff.rfl

/-- Characterization of `IsModalRefinementRel` in terms of `Cslib.LTS.IsSimulation`. -/
theorem isModalRefinementRel_iff_isSimulation (S : MTS State₁ Action) (T : MTS State₂ Action)
    (R : State₁ → State₂ → Prop) :
    IsModalRefinementRel S T R ↔
      R S.init T.init ∧
        LTS.IsSimulation T.mustLTS S.mustLTS (flip R) ∧
        LTS.IsSimulation S.toLTS T.toLTS R := by
  constructor
  · rintro ⟨hinit, hmust, htr⟩
    refine ⟨hinit, ?_, ?_⟩
    · intro t s hst a t' ht'
      exact hmust s t hst a t' ht'
    · intro s t hst a s' hs'
      exact htr s t hst a s' hs'
  · rintro ⟨hinit, hmust, htr⟩
    refine ⟨hinit, ?_, ?_⟩
    · intro s t hst a t' ht'
      exact hmust hst a t' ht'
    · intro s t hst a s' hs'
      exact htr hst a s' hs'

/-- Forward simulation property of a modal refinement relation. -/
theorem IsModalRefinementRel.isSimulation_toLTS {S : MTS State₁ Action} {T : MTS State₂ Action}
    {R : State₁ → State₂ → Prop} (hR : IsModalRefinementRel S T R) :
    LTS.IsSimulation S.toLTS T.toLTS R :=
  (isModalRefinementRel_iff_isSimulation S T R).mp hR |>.2.2

/-- Backward simulation of necessary transitions by a modal refinement relation. -/
theorem IsModalRefinementRel.isSimulation_mustLTS {S : MTS State₁ Action} {T : MTS State₂ Action}
    {R : State₁ → State₂ → Prop} (hR : IsModalRefinementRel S T R) :
    LTS.IsSimulation T.mustLTS S.mustLTS (flip R) :=
  (isModalRefinementRel_iff_isSimulation S T R).mp hR |>.2.1

/-- Modal refinement preserves multistep traces forward from the initial states. -/
theorem IsModalRefinementRel.reachTraces_exists {S : MTS State₁ Action} {T : MTS State₂ Action}
    {R : State₁ → State₂ → Prop} (hR : IsModalRefinementRel S T R)
    {s : State₁} {w : List Action} (hw : w ∈ S.reachTraces s) :
    ∃ t, w ∈ T.reachTraces t ∧ R s t :=
  hR.isSimulation_toLTS.sim_trace hR.1 w s hw

/-- An MTS `S` modally refines an MTS `T` (`S ⪯ₘ T`) iff there exists a modal refinement relation
between `S` and `T` (Definition 2, `def:modrefinement` of `arXiv:2310.08412`). -/
def ModalRefines (S : MTS State₁ Action) (T : MTS State₂ Action) : Prop :=
  ∃ R, IsModalRefinementRel S T R

/-- Characterization of `ModalRefines`. -/
theorem modalRefines_iff (S : MTS State₁ Action) (T : MTS State₂ Action) :
    ModalRefines S T ↔ ∃ R, IsModalRefinementRel S T R := Iff.rfl

/-- Modal refinement is reflexive. -/
theorem modalRefines_refl (S : MTS State₁ Action) : ModalRefines S S := by
  refine ⟨Eq, rfl, ?_, ?_⟩
  · intro s t hst a t' ht'
    subst hst
    exact ⟨t', ht', rfl⟩
  · intro s t hst a s' hs'
    subst hst
    exact ⟨s', hs', rfl⟩

/-- Modal refinement relations compose via `Relation.Comp`. -/
theorem IsModalRefinementRel.comp {S : MTS State₁ Action} {T : MTS State₂ Action}
    {U : MTS State₃ Action} {R₁ : State₁ → State₂ → Prop} {R₂ : State₂ → State₃ → Prop}
    (h₁ : IsModalRefinementRel S T R₁) (h₂ : IsModalRefinementRel T U R₂) :
    IsModalRefinementRel S U (Relation.Comp R₁ R₂) := by
  rw [isModalRefinementRel_iff_isSimulation] at h₁ h₂ ⊢
  refine ⟨⟨T.init, h₁.1, h₂.1⟩, ?_, LTS.IsSimulation.comp R₁ R₂ h₁.2.2 h₂.2.2⟩
  have hcomp := LTS.IsSimulation.comp (flip R₂) (flip R₁) h₂.2.1 h₁.2.1
  have hflip : Relation.Comp (flip R₂) (flip R₁) = flip (Relation.Comp R₁ R₂) := by
    funext u s
    exact propext ⟨fun ⟨t, h2, h1⟩ ↦ ⟨t, h1, h2⟩, fun ⟨t, h1, h2⟩ ↦ ⟨t, h2, h1⟩⟩
  rw [hflip] at hcomp
  exact hcomp

/-- Modal refinement is transitive. -/
theorem ModalRefines.trans {S : MTS State₁ Action} {T : MTS State₂ Action}
    {U : MTS State₃ Action} (h₁ : ModalRefines S T) (h₂ : ModalRefines T U) :
    ModalRefines S U :=
  let ⟨_, hR₁⟩ := h₁
  let ⟨_, hR₂⟩ := h₂
  ⟨_, hR₁.comp hR₂⟩

/-- A pointed LTS `I` is a modal implementation of `S` (`I ∈ Impl_m(S)`) iff `I.toMTS ⪯ₘ S`
(Section 2 of `arXiv:2310.08412`). -/
def IsModalImpl {StateI : Type w} (I : PointedLTS StateI Action) (S : MTS State₁ Action) : Prop :=
  ModalRefines I.toMTS S

/-- Characterization of `IsModalImpl`. -/
theorem isModalImpl_iff {StateI : Type w} (I : PointedLTS StateI Action) (S : MTS State₁ Action) :
    IsModalImpl I S ↔ ModalRefines I.toMTS S := Iff.rfl

/-- Thorough modal refinement (`Impl_m(S) ⊆ Impl_m(T)` across all pointed LTSs in universe `w'`). -/
def ModalImplSubset.{w', u₁', u₂', v'} {State₁ : Type u₁'} {State₂ : Type u₂'} {Action : Type v'}
    (S : MTS State₁ Action) (T : MTS State₂ Action) : Prop :=
  ∀ {StateI : Type w'} (I : PointedLTS StateI Action), IsModalImpl I S → IsModalImpl I T

/-- Characterization of `ModalImplSubset`. -/
theorem modalImplSubset_iff (S : MTS State₁ Action) (T : MTS State₂ Action) :
    ModalImplSubset.{w, u₁, u₂, v} S T ↔
      ∀ {StateI : Type w} (I : PointedLTS StateI Action), IsModalImpl I S → IsModalImpl I T :=
  Iff.rfl

/-- Soundness of modal refinement: `S ⪯ₘ T` implies `Impl_m(S) ⊆ Impl_m(T)`
(Section 2 of `arXiv:2310.08412`, citing Larsen–Nyman–Wąsowski 2007). -/
theorem modalRefines_sound {S : MTS State₁ Action} {T : MTS State₂ Action}
    (h : ModalRefines S T) : ModalImplSubset.{w, u₁, u₂, v} S T :=
  fun _ hI ↦ hI.trans h

/-- On pointed LTSs, modal refinement coincides with strong bisimilarity
(Section 2 of `arXiv:2310.08412`: LTSs cannot be strictly refined further). -/
theorem modalRefines_lts_iff_bisimilar (I : PointedLTS State₁ Action)
    (J : PointedLTS State₂ Action) :
    ModalRefines I.toMTS J.toMTS ↔ I.StronglyBisimilar J := by
  constructor
  · rintro ⟨R, hR⟩
    rw [isModalRefinementRel_iff_isSimulation] at hR
    simp only [PointedLTS.toMTS_init, PointedLTS.toMTS_mustLTS, PointedLTS.toMTS_toLTS] at hR
    exact ⟨R, hR.1, LTS.IsBisimulation.isSimulation_iff.mpr ⟨hR.2.2, hR.2.1⟩⟩
  · rintro ⟨R, hinit, hbisim⟩
    refine ⟨R, ?_⟩
    rw [isModalRefinementRel_iff_isSimulation]
    simp only [PointedLTS.toMTS_init, PointedLTS.toMTS_mustLTS, PointedLTS.toMTS_toLTS]
    exact ⟨hinit, hbisim.flip_isSimulation, hbisim.isSimulation⟩

/-- Modal refinement is invariant under strong bisimilarity on the left. -/
theorem IsModalImpl.of_bisimilar {StateI : Type w} {StateJ : Type u₃}
    {I : PointedLTS StateI Action} {J : PointedLTS StateJ Action} {S : MTS State₁ Action}
    (hbis : I.StronglyBisimilar J) (hJ : IsModalImpl J S) : IsModalImpl I S :=
  ((modalRefines_lts_iff_bisimilar I J).mpr hbis).trans hJ

end ModalRefinement

/-! ### Section 3: NMTS Refinement (`⪯ₙ`) and Implementations (`Impl_n`) -/

section NMTSRefinement

variable {State₁ : Type u₁} {State₂ : Type u₂} {Action : Type v}

/-- `R ⊆ Q_S × Q_T` is an NMTS refinement relation between `S` and `T`
(Definition 4, `def:refinement` of `arXiv:2310.08412`, stated directly on `MTS` so it also
covers the applications to general MTSs in Figures 4 and 5). -/
def IsNMTSRefinementRel (S : MTS State₁ Action) (T : MTS State₂ Action)
    (R : State₁ → State₂ → Prop) : Prop :=
  R S.init T.init ∧
    (∀ s t, R s t → ∀ a t', T.mustTr t a t' → ∃ s', S.mustTr s a s' ∧ R s' t') ∧
    (∀ s t, R s t → ∀ a t', T.optTr t a t' →
      (S.reachTraces s ∩ T.reachTraces t = ∅) ∨
      ((S.reachTraces s ∩ T.reachTraces t).Nonempty ∧
        ∀ s', ¬ ∃ w, w ∈ S.reachTraces s ∩ S.reachTraces s' ∧ S.Enabled s' a) ∨
      ((S.reachTraces s ∩ T.reachTraces t).Nonempty ∧
        ∃ s', S.Tr s a s' ∧ R s' t')) ∧
    (∀ s t, R s t → ∀ a s', S.Tr s a s' → ∃ t', T.Tr t a t' ∧ R s' t')

/-- Ergonomic characterization of `IsNMTSRefinementRel` combining the modal refinement clauses
with the uniform optional-transition deactivation rule. -/
theorem isNMTSRefinementRel_iff (S : MTS State₁ Action) (T : MTS State₂ Action)
    (R : State₁ → State₂ → Prop) :
    IsNMTSRefinementRel S T R ↔
      IsModalRefinementRel S T R ∧
        (∀ s t, R s t → ∀ a t', T.optTr t a t' →
          (S.reachTraces s ∩ T.reachTraces t).Nonempty →
          (∀ s' w, w ∈ S.reachTraces s → w ∈ S.reachTraces s' → ¬ S.Enabled s' a) ∨
          (∃ s', S.Tr s a s' ∧ R s' t')) := by
  constructor
  · rintro ⟨hinit, hmust, hopt, htr⟩
    refine ⟨⟨hinit, hmust, htr⟩, ?_⟩
    intro s t hst a t' hoptT hne
    rcases hopt s t hst a t' hoptT with hemp | ⟨_, hdeact⟩ | ⟨_, hmatch⟩
    · rw [hemp] at hne
      exact False.elim (Set.not_nonempty_empty hne)
    · left
      intro s' w hws hws' hen
      exact hdeact s' ⟨w, ⟨hws, hws'⟩, hen⟩
    · exact Or.inr hmatch
  · rintro ⟨⟨hinit, hmust, htr⟩, hopt⟩
    refine ⟨hinit, hmust, ?_, htr⟩
    intro s t hst a t' hoptT
    rcases Set.eq_empty_or_nonempty (S.reachTraces s ∩ T.reachTraces t) with hemp | hne
    · exact Or.inl hemp
    · rcases hopt s t hst a t' hoptT hne with hdeact | hmatch
      · right
        left
        refine ⟨hne, ?_⟩
        rintro s' ⟨w, ⟨hws, hws'⟩, hen⟩
        exact hdeact s' w hws hws' hen
      · exact Or.inr (Or.inr ⟨hne, hmatch⟩)

/-- Every NMTS refinement relation is a modal refinement relation. -/
theorem IsNMTSRefinementRel.isModalRefinementRel {S : MTS State₁ Action} {T : MTS State₂ Action}
    {R : State₁ → State₂ → Prop} (hR : IsNMTSRefinementRel S T R) :
    IsModalRefinementRel S T R :=
  (isNMTSRefinementRel_iff S T R).mp hR |>.1

/-- An MTS/NMTS `S` is an NMTS refinement of `T` (`S ⪯ₙ T`) iff there exists an NMTS refinement
relation between `S` and `T` (Definition 4, `def:refinement` of `arXiv:2310.08412`). -/
def NMTSRefines (S : MTS State₁ Action) (T : MTS State₂ Action) : Prop :=
  ∃ R, IsNMTSRefinementRel S T R

/-- Characterization of `NMTSRefines`. -/
theorem nmtsRefines_iff (S : MTS State₁ Action) (T : MTS State₂ Action) :
    NMTSRefines S T ↔ ∃ R, IsNMTSRefinementRel S T R := Iff.rfl

/-- NMTS refinement implies modal refinement (`S ⪯ₙ T → S ⪯ₘ T`). -/
theorem NMTSRefines.modalRefines {S : MTS State₁ Action} {T : MTS State₂ Action}
    (h : NMTSRefines S T) : ModalRefines S T :=
  let ⟨R, hR⟩ := h
  ⟨R, hR.isModalRefinementRel⟩

/-- NMTS refinement is reflexive (`S ⪯ₙ S`). -/
theorem nmtsRefines_refl (S : MTS State₁ Action) : NMTSRefines S S := by
  refine ⟨Eq, (isNMTSRefinementRel_iff S S Eq).mpr ⟨?_, ?_⟩⟩
  · refine ⟨rfl, ?_, ?_⟩
    · intro s t hst a t' ht'
      subst hst
      exact ⟨t', ht', rfl⟩
    · intro s t hst a s' hs'
      subst hst
      exact ⟨s', hs', rfl⟩
  · intro s t hst a t' hopt _
    subst hst
    exact Or.inr ⟨t', MTS.Tr.of_opt hopt, rfl⟩

/-- A pointed LTS `I` is an NMTS implementation of `S` (`I ∈ Impl_n(S)`) iff `I.toMTS ⪯ₙ S`
(Section 3 of `arXiv:2310.08412`). -/
def IsNMTSImpl {StateI : Type w} (I : PointedLTS StateI Action) (S : MTS State₁ Action) : Prop :=
  NMTSRefines I.toMTS S

/-- Characterization of `IsNMTSImpl`. -/
theorem isNMTSImpl_iff {StateI : Type w} (I : PointedLTS StateI Action) (S : MTS State₁ Action) :
    IsNMTSImpl I S ↔ NMTSRefines I.toMTS S := Iff.rfl

/-- Every NMTS implementation of `S` is a modal implementation of `S` (`Impl_n(S) ⊆ Impl_m(S)`). -/
theorem IsNMTSImpl.isModalImpl {StateI : Type w} {I : PointedLTS StateI Action}
    {S : MTS State₁ Action} (h : IsNMTSImpl I S) : IsModalImpl I S :=
  h.modalRefines

/-- Inclusion of NMTS implementation sets (`Impl_n(S) ⊆ Impl_n(T)` across all pointed LTSs in
universe `w'`). -/
def NMTSImplSubset.{w', u₁', u₂', v'} {State₁ : Type u₁'} {State₂ : Type u₂'} {Action : Type v'}
    (S : MTS State₁ Action) (T : MTS State₂ Action) : Prop :=
  ∀ {StateI : Type w'} (I : PointedLTS StateI Action), IsNMTSImpl I S → IsNMTSImpl I T

/-- Characterization of `NMTSImplSubset`. -/
theorem nmtsImplSubset_iff (S : MTS State₁ Action) (T : MTS State₂ Action) :
    NMTSImplSubset.{w, u₁, u₂, v} S T ↔
      ∀ {StateI : Type w} (I : PointedLTS StateI Action), IsNMTSImpl I S → IsNMTSImpl I T :=
  Iff.rfl

/-- When the target MTS has no optional transitions (`T.IsLTS`), NMTS refinement coincides with
modal refinement. -/
theorem nmtsRefines_iff_modalRefines_of_isLTS {S : MTS State₁ Action} {T : MTS State₂ Action}
    (hT : T.IsLTS) : NMTSRefines S T ↔ ModalRefines S T := by
  constructor
  · exact NMTSRefines.modalRefines
  · rintro ⟨R, hR⟩
    refine ⟨R, (isNMTSRefinementRel_iff S T R).mpr ⟨hR, ?_⟩⟩
    intro _ t _ a t' hopt _
    exact False.elim (hT t a t' hopt)

/-- On pointed LTSs, NMTS refinement coincides with strong bisimilarity. -/
theorem nmtsRefines_lts_iff_bisimilar (I : PointedLTS State₁ Action)
    (J : PointedLTS State₂ Action) :
    NMTSRefines I.toMTS J.toMTS ↔ I.StronglyBisimilar J := by
  rw [nmtsRefines_iff_modalRefines_of_isLTS J.toMTS_isLTS, modalRefines_lts_iff_bisimilar]

/-! ### Section 4: Non-reducible Non-determinism -/

/-- The non-reducible non-determinism property for a refinement relation `R` between `S` and `T`:
whenever `(s, t) ∈ R` share a reachable trace and some state `s'` sharing a trace with `s`
enables an action `a`, every optional outgoing `a`-transition `t —a→_∘ t'` of `t` must be
preserved by an outgoing `a`-transition from `s` to a state related to `t'`
(Section 4 of `arXiv:2310.08412`). -/
def SatisfiesNonReducibleNondeterminism (S : MTS State₁ Action) (T : MTS State₂ Action)
    (R : State₁ → State₂ → Prop) : Prop :=
  ∀ s t, R s t → ∀ w₁, w₁ ∈ S.reachTraces s → w₁ ∈ T.reachTraces t →
    ∀ s' w₂, w₂ ∈ S.reachTraces s → w₂ ∈ S.reachTraces s' →
      ∀ a, S.Enabled s' a → ∀ t', T.optTr t a t' → ∃ s'', S.Tr s a s'' ∧ R s'' t'

/-- Characterization of `SatisfiesNonReducibleNondeterminism`. -/
theorem satisfiesNonReducibleNondeterminism_iff (S : MTS State₁ Action) (T : MTS State₂ Action)
    (R : State₁ → State₂ → Prop) :
    SatisfiesNonReducibleNondeterminism S T R ↔
      ∀ s t, R s t → ∀ w₁, w₁ ∈ S.reachTraces s → w₁ ∈ T.reachTraces t →
        ∀ s' w₂, w₂ ∈ S.reachTraces s → w₂ ∈ S.reachTraces s' →
          ∀ a, S.Enabled s' a → ∀ t', T.optTr t a t' → ∃ s'', S.Tr s a s'' ∧ R s'' t' := Iff.rfl

/-- NMTS refinement relations satisfy non-reducible non-determinism
(Section 4 of `arXiv:2310.08412`). -/
theorem nonReducibleNondeterminism_of_nmtsRefines {S : MTS State₁ Action} {T : MTS State₂ Action}
    {R : State₁ → State₂ → Prop} (hR : IsNMTSRefinementRel S T R) :
    SatisfiesNonReducibleNondeterminism S T R := by
  have hopt := (isNMTSRefinementRel_iff S T R).mp hR |>.2
  intro s t hst w₁ hw₁S hw₁T s' w₂ hw₂s hw₂s' a hen t' hoptT
  rcases hopt s t hst a t' hoptT ⟨w₁, hw₁S, hw₁T⟩ with hdeact | hmatch
  · exact False.elim (hdeact s' w₂ hw₂s hw₂s' hen)
  · exact hmatch

/-- An NMTS refinement relation is precisely a modal refinement relation that satisfies the
non-reducible non-determinism property. -/
theorem isNMTSRefinementRel_iff_modal_and_nonReducible (S : MTS State₁ Action)
    (T : MTS State₂ Action) (R : State₁ → State₂ → Prop) :
    IsNMTSRefinementRel S T R ↔
      IsModalRefinementRel S T R ∧ SatisfiesNonReducibleNondeterminism S T R := by
  constructor
  · intro hR
    exact ⟨hR.isModalRefinementRel, nonReducibleNondeterminism_of_nmtsRefines hR⟩
  · rintro ⟨hmod, hnr⟩
    rw [isNMTSRefinementRel_iff]
    refine ⟨hmod, ?_⟩
    intro s t hst a t' hoptT ⟨w₁, hw₁S, hw₁T⟩
    by_cases hact : ∃ s' w₂, w₂ ∈ S.reachTraces s ∧ w₂ ∈ S.reachTraces s' ∧ S.Enabled s' a
    · rcases hact with ⟨s', w₂, hw₂s, hw₂s', hen⟩
      exact Or.inr (hnr s t hst w₁ hw₁S hw₁T s' w₂ hw₂s hw₂s' a hen t' hoptT)
    · left
      intro s' w₂ hw₂s hw₂s' hen
      exact hact ⟨s', w₂, hw₂s, hw₂s', hen⟩

/-- Every implementation accepted by modal refinement (`I ∈ Impl_m(T)`) but discarded by NMTS
refinement (`I ∉ Impl_n(T)`) violates non-reducible non-determinism for every modal refinement
relation witnessing `I ⪯ₘ T` (Section 1 contribution 4 and Section 4 of `arXiv:2310.08412`). -/
theorem discarded_impl_violates_nonReducibleNondeterminism {StateI : Type w}
    {I : PointedLTS StateI Action} {T : MTS State₂ Action}
    (hnot : ¬ IsNMTSImpl I T) {R : StateI → State₂ → Prop}
    (hR : IsModalRefinementRel I.toMTS T R) :
    ¬ SatisfiesNonReducibleNondeterminism I.toMTS T R := by
  intro hnr
  exact hnot ⟨R, (isNMTSRefinementRel_iff_modal_and_nonReducible I.toMTS T R).mpr ⟨hR, hnr⟩⟩

end NMTSRefinement

end Papers.arxiv_2310_08412
