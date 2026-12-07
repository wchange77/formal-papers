module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher A. Esterhuyse, Tim Müller, L.
   Thomas van Binsbergen, "JustAct: A Framework for Auditable Multi-Agent Systems Regulated by
   Inter-Organisational Policies", arXiv:2502.00138v5, https://arxiv.org/abs/2502.00138v5, DOI:
   https://doi.org/10.46298/lmcs-22(3:9)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00138.Defs
import Mathlib.Data.Set.Insert

/-!
# Generic Data-Exchange Runtime System, Computable Operators, and Update Invariants

This module formalizes the runtime system properties, computable framework operators, asynchronous
view invariants, and control-plane transition analysis for the generic data-exchange instantiation
of JustAct in Section 5 of `arXiv:2502.00138v5`, under standard Lean axioms.

The development covers four interconnected components:

1. **Control messages, reflective policy extraction, and dynamic configurations**: basis, actor,
   and extra-message membership in action payloads (`Action.basis_mem_payload`,
   `Action.actorMessage_mem_payload`, `Action.subset_extra_payload`), rule and authorship
   preservation under `extract` (`mem_extract_of_mem_contents`,
   `actor_factRule_mem_extract_payload`), constructive decidability of agreement membership
   (`decAgreed`, `instDecidableConfigAgreed`), and automatic sourcing of enacted actions
   (`enacted_stated`, `enacted_sourced`).
2. **Computable instantiation of framework operators**: partial effect parsing (`factEffect?`,
   `factEffect?_eq_some_iff`), exhaustive computable enumeration of action effects
   (`runtimeEnumEffectsOf`), and constructive permission decision for enacted actions
   (`runtimeDecPermitted`, `runtimePermitted_iff_of_enacted`) without noncomputable classical
   decidability.
3. **Reconfigurations, asynchronous agent views, and control updates**: monotonic configuration
   growth under elementary reconfigurations (`stated_of_reconfigure`, `enacted_of_reconfigure`,
   `reconfigs_grow`), non-preservation of `Based` across growing runtime configurations
   (`runtime_not_forall_growing_based_imp_based`), inductive preservation of view accuracy from
   `initialSystem` (`accurate_initialSystem`, `Accurate.of_updateStep`,
   `reachable_implies_accurate`), and configuration growth along multi-step update chains
   (`growing_of_updateStep`, `updates_grow`).
4. **Analysis of the `(enact)` premise direction and actor-view sourcing invariants**: proof that
   view accuracy and configuration growth hold even under the reversed-inclusion counterpart
   `LiteralUpdateChain` (`literal_reachable_implies_accurate`, `literal_updates_grow`), a concrete
   counterexample from `initialSystem` showing why reversing the inclusion to `v(α) ⊆ payload(a)`
   in `LiteralUpdateStep.enact` would allow an actor to enact an unsourced action carrying an
   unstated foreign-authored message (`exists_literalUpdateStep_unstated_foreign_message`), and the
   pre-enactment sourcing and author-origination invariants established by `UpdateStep.enact` under
   `payload(a) ⊆ v(α)` (`enact_pre_sourced_of_accurate_view`, `enact_pre_sourced_of_accurate`,
   `reachable_stated_iff_mem_statedSet`).

## Main declarations

* `Papers.arxiv_2502_00138.Action.basis_mem_payload`: every action's payload contains its basis.
* `Papers.arxiv_2502_00138.decAgreed`: constructive decision procedure for `Config.Agreed`.
* `Papers.arxiv_2502_00138.enacted_stated` and `Papers.arxiv_2502_00138.enacted_sourced`:
  every enacted action has all payload messages stated and is therefore sourced.
* `Papers.arxiv_2502_00138.factEffect?` and `Papers.arxiv_2502_00138.runtimeEnumEffectsOf`:
  computable effect recognizer and exhaustive `Ontology.EnumEffectsOf` operator for the runtime.
* `Papers.arxiv_2502_00138.runtimeDecPermitted`: constructive `Ontology.DecPermitted` operator
  deciding permission of enacted runtime actions.
* `Papers.arxiv_2502_00138.reconfigs_grow`: elementary reconfigurations grow the configuration.
* `Papers.arxiv_2502_00138.reachable_implies_accurate`: every runtime system reachable from
  `initialSystem` via `UpdateChain` has accurate agent views.
* `Papers.arxiv_2502_00138.updates_grow`: configurations grow monotonically along `UpdateChain`.
* `Papers.arxiv_2502_00138.exists_literalUpdateStep_unstated_foreign_message`: counterexample on
  `initialSystem` exhibiting an unsourced foreign-message enactment under the reversed-inclusion
  counterpart `LiteralUpdateStep`.
* `Papers.arxiv_2502_00138.enact_pre_sourced_of_accurate_view`,
  `Papers.arxiv_2502_00138.enact_pre_sourced_of_accurate`, and
  `Papers.arxiv_2502_00138.reachable_stated_iff_mem_statedSet`: pre-enactment sourcing and
  author-origination invariants under `UpdateStep.enact` (`payload(a) ⊆ v(α)`).

## Source correspondence

* Runtime data-plane effects and computable operator instantiation: Sections 5.2 and 3.9
  (Parameters 3.21 and 3.23) of `arXiv:2502.00138v5`.
* Control messages, action payloads, dynamic configurations, and enacted sourcing: Sections
  5.3–5.4 (Lemma 5.6, Theorem 5.8, Lemma 5.9, Theorem 5.10) of `arXiv:2502.00138v5`.
* Reconfigurations, asynchronous views, accuracy, and monotonic updates: Section 5.5
  (Lemma 5.13, Definition 5.16, Theorems 5.20–5.21) of `arXiv:2502.00138v5`.
-/

public section

namespace Papers.arxiv_2502_00138

/-! ### Control Messages, Reflective Extraction, and Dynamic Configurations -/

/-- Every action's payload contains its designated basis message. -/
theorem Action.basis_mem_payload (a : Action) : a.basis ∈ a.payload :=
  (Action.mem_payload_iff (a := a)).mpr (.inl rfl)

/-- Every action's payload contains the synthetic actor-identifying message for its actor. -/
theorem Action.actorMessage_mem_payload (a : Action) :
    actorMessage a.actor ∈ a.payload :=
  (Action.mem_payload_iff (a := a)).mpr (.inr (.inl rfl))

/-- Every extra message carried by an action belongs to its complete payload. -/
theorem Action.subset_extra_payload (a : Action) ⦃m : Message⦄ (hm : m ∈ a.extra) :
    m ∈ a.payload :=
  (Action.mem_payload_iff (a := a)).mpr (.inr (.inr hm))

/-- If message `m` belongs to `l` and safe rule `r` belongs to `m.contents`, then both `r` and its
author-reflected counterpart `reflectAuthorSafe r m.author` belong to `extract l`. -/
theorem mem_extract_of_mem_contents {l : List Message} {m : Message} {r : SafeRule}
    (hm : m ∈ l) (hr : r ∈ m.contents) :
    r ∈ extract l ∧ reflectAuthorSafe r m.author ∈ extract l := by
  constructor
  · rw [mem_extract_iff]
    exact ⟨m, hm, mem_extractOne_iff.mpr (.inl hr)⟩
  · rw [mem_extract_iff]
    exact ⟨m, hm, mem_extractOne_iff.mpr (.inr ⟨r, hr, rfl⟩)⟩

/-- For every action `a`, the unconditional ground rule `factRule (reflectActor a.actor)` asserting
`a.actor`'s actorhood belongs to the policy extracted from `a.payload`. -/
theorem actor_factRule_mem_extract_payload (a : Action) :
    factRule (reflectActor a.actor) ∈ extract a.payload := by
  have hm : actorMessage a.actor ∈ a.payload := Action.actorMessage_mem_payload a
  have hr : factRule (reflectActor a.actor) ∈ (actorMessage a.actor).contents := by
    rw [actorMessage_contents]
    exact List.mem_singleton.mpr rfl
  exact (mem_extract_of_mem_contents hm hr).1

/-- Constructive decision procedure determining whether message `m` is agreed in configuration `c`
by checking membership in the finite list `c.agreedList`. -/
@[expose, instance_reducible]
def decAgreed (c : Config) (m : Message) : Decision (c.Agreed m) :=
  decidable_of_iff (m ∈ c.agreedList) Config.agreed_iff.symm

/-- Typeclass instance equipping `Config.Agreed` with constructive decidability via `decAgreed`. -/
instance instDecidableConfigAgreed (c : Config) (m : Message) : Decidable (c.Agreed m) :=
  decAgreed c m

/-- Every message in the payload of an action enacted in configuration `c` is stated in `c`. -/
theorem enacted_stated (c : Config) (a : Action) (ha : c.Enacted a) :
    ∀ m ∈ a.payload, c.Stated m := fun _ hm ↦
  Config.stated_iff.mpr (.inr ⟨a, ha, hm⟩)

/-- Every action enacted in configuration `c` is automatically sourced in `c` in the instantiated
runtime ontology. -/
theorem enacted_sourced (eval : Policy → List Fact) (c : Config) (a : Action)
    (ha : a ∈ (runtimeOntology eval).enacted c) :
    (runtimeOntology eval).Sourced c a := by
  refine (Ontology.sourced_iff (O := runtimeOntology eval) (c := c) (a := a)).mpr ?_
  have ha' : c.Enacted a :=
    Config.enacted_iff.mpr ((mem_runtimeOntology_enacted_iff eval c a).mp ha)
  intro (m : Message) hm
  rw [runtimeOntology_payload] at hm
  exact (mem_runtimeOntology_stated_iff eval c m).mpr (enacted_stated c a ha' m hm)

/-! ### Computable Instantiation of Framework Operators -/

/-- Recognizes whether a ground Slick fact `q` has the syntactic form of a data-plane read or write
access fact `α "reads" f` or `α "writes" f`, returning the unique induced effect `(α, q)` if so. -/
@[expose] def factEffect? : Fact → Option (Agent × Fact)
  | .node [α, .leaf verb, f] =>
    if verb = "reads" ∨ verb = "writes" then
      some (α, .node [α, .leaf verb, f])
    else
      none
  | _ => none

/-- Exact characterization of `factEffect?`: it returns `some e` on `q` if and only if `e.2 = q`
and `Affects e.1 q` holds. -/
theorem factEffect?_eq_some_iff (q : Fact) (e : Agent × Fact) :
    factEffect? q = some e ↔ e.2 = q ∧ Affects e.1 q := by
  constructor
  · intro h
    cases q with
    | leaf _ => cases h
    | node l =>
      cases l with
      | nil => cases h
      | cons α l₁ =>
        cases l₁ with
        | nil => cases h
        | cons vNode l₂ =>
          cases vNode with
          | node _ => cases h
          | leaf verb =>
            cases l₂ with
            | nil => cases h
            | cons f l₃ =>
              cases l₃ with
              | cons _ _ => cases h
              | nil =>
                dsimp only [factEffect?] at h
                split_ifs at h with hverb
                obtain ⟨rfl⟩ := Option.some.inj h
                refine ⟨rfl, ?_⟩
                rcases hverb with rfl | rfl
                · exact Affects.reads α f
                · exact Affects.writes α f
  · rintro ⟨hq, hAff⟩
    rcases e with ⟨α, q'⟩
    dsimp only at hq hAff
    subst hq
    rw [affects_iff] at hAff
    rcases hAff with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · simp [factEffect?]
    · simp [factEffect?]

/-- Computably enumerates the exact list of data-plane effects of any action `a` in
`runtimeOntology eval` by filtering the finite truth list `eval (extract a.payload)` via
`factEffect?`. -/
@[expose]
def runtimeEnumEffectsOf (eval : Policy → List Fact) : (runtimeOntology eval).EnumEffectsOf :=
  fun (a : Action) ↦
    ⟨(eval (extract a.payload)).filterMap factEffect?, fun (e : Agent × Fact) ↦ by
      have hEff :
          (runtimeOntology eval).EffectOf a e ↔
            e.2 ∈ eval (extract a.payload) ∧ Affects e.1 e.2 := by
        refine (Ontology.effectOf_iff (O := runtimeOntology eval) (a := a) (e := e)).trans ?_
        rw [runtimeOntology_extract, runtimeOntology_payload]
        exact and_congr
          ((mem_runtimeOntology_truth_iff eval (extract a.payload) e.2).trans slickTruth_iff)
          (mem_runtimeOntology_affects_iff eval e.1 e.2)
      refine List.mem_filterMap.trans (Iff.trans ?_ hEff.symm)
      constructor
      · rintro ⟨q, hq, hSome⟩
        obtain ⟨rfl, hAff⟩ := (factEffect?_eq_some_iff q e).mp hSome
        exact ⟨hq, hAff⟩
      · rintro ⟨he, hAff⟩
        exact ⟨e.2, he, (factEffect?_eq_some_iff e.2 e).mpr ⟨rfl, hAff⟩⟩⟩

/-- Underlying effect list produced by `runtimeEnumEffectsOf eval a`. -/
@[simp] theorem runtimeEnumEffectsOf_val (eval : Policy → List Fact) (a : Action) :
    (runtimeEnumEffectsOf eval a).1 = (eval (extract a.payload)).filterMap factEffect? := rfl

/-- Membership in `(runtimeEnumEffectsOf eval a).1` coincides with
`(runtimeOntology eval).EffectOf a`. -/
theorem mem_runtimeEnumEffectsOf_iff (eval : Policy → List Fact) (a : Action)
    (e : Agent × Fact) :
    e ∈ (runtimeEnumEffectsOf eval a).1 ↔ (runtimeOntology eval).EffectOf a e :=
  (runtimeEnumEffectsOf eval a).2 e

/-- For any action `a` enacted in configuration `c`, permission in `runtimeOntology eval` is
equivalent to Slick validity of `extract a.payload` together with agreement on `a.basis`. -/
theorem runtimePermitted_iff_of_enacted (eval : Policy → List Fact) {c : Config} {a : Action}
    (ha : a ∈ (runtimeOntology eval).enacted c) :
    (runtimeOntology eval).Permitted c a ↔
      slickValid eval (extract a.payload) ∧ c.Agreed a.basis := by
  have hSourced : (runtimeOntology eval).Sourced c a := enacted_sourced eval c a ha
  have hBasis : a.basis ∈ a.payload := Action.basis_mem_payload a
  have hValIff :
      (runtimeOntology eval).ValidAct a ↔ slickValid eval (extract a.payload) := by
    refine (Ontology.validAct_iff (O := runtimeOntology eval) (a := a)).trans ?_
    rw [runtimeOntology_extract, runtimeOntology_payload]
    exact mem_runtimeOntology_valid_iff eval (extract a.payload)
  have hBasedIff :
      (runtimeOntology eval).Based c a ↔ a.basis ∈ a.payload ∧ c.Agreed a.basis := by
    refine (Ontology.based_iff (O := runtimeOntology eval) (c := c) (a := a)).trans ?_
    rw [runtimeOntology_basis, runtimeOntology_payload]
    exact and_congr Iff.rfl (mem_runtimeOntology_agreed_iff eval c a.basis)
  refine (Ontology.permitted_iff (O := runtimeOntology eval) (c := c) (a := a)).trans ?_
  rw [hValIff, hBasedIff]
  exact ⟨fun ⟨hVal, _, _, hAgr⟩ ↦ ⟨hVal, hAgr⟩,
    fun ⟨hVal, hAgr⟩ ↦ ⟨hVal, hSourced, hBasis, hAgr⟩⟩

/-- Constructive decision operator determining whether an action `a` enacted in configuration `c`
is permitted in `runtimeOntology eval`, combining `decValid` on `extract a.payload` with
`decAgreed` on `a.basis` and automatic sourcing of enacted actions. -/
@[expose]
def runtimeDecPermitted (eval : Policy → List Fact) : (runtimeOntology eval).DecPermitted :=
  fun (c : Config) (a : Action) ha ↦
    match decValid eval (extract a.payload), decAgreed c a.basis with
    | .isTrue hVal, .isTrue hAgr =>
      .isTrue ((runtimePermitted_iff_of_enacted eval ha).mpr ⟨hVal, hAgr⟩)
    | .isFalse hVal, _ =>
      .isFalse fun hPerm ↦ hVal ((runtimePermitted_iff_of_enacted eval ha).mp hPerm).1
    | _, .isFalse hAgr =>
      .isFalse fun hPerm ↦ hAgr ((runtimePermitted_iff_of_enacted eval ha).mp hPerm).2

/-- Soundness and completeness of the Boolean decision induced by `runtimeDecPermitted`. -/
theorem decide_runtimeDecPermitted_eq_true_iff (eval : Policy → List Fact) (c : Config)
    (a : Action) (ha : a ∈ (runtimeOntology eval).enacted c) :
    @decide ((runtimeOntology eval).Permitted c a) (runtimeDecPermitted eval c a ha) = true ↔
      (runtimeOntology eval).Permitted c a :=
  @decide_eq_true_iff ((runtimeOntology eval).Permitted c a) (runtimeDecPermitted eval c a ha)

/-! ### Reconfigurations, Asynchronous Views, and Control Updates -/

/-- Elementary reconfigurations preserve all stated messages of a configuration. -/
theorem stated_of_reconfigure (c : Config) (r : Reconfiguration) {m : Message}
    (hm : c.Stated m) : (reconfigure c r).Stated m := by
  rw [Config.stated_iff] at hm ⊢
  cases r with
  | state m₀ =>
    rw [reconfigure_state]
    rcases hm with hmSet | ⟨a, ha, hmp⟩
    · exact .inl (Set.mem_insert_of_mem m₀ hmSet)
    · rw [Config.enacted_iff] at ha
      exact .inr ⟨a, Config.enacted_iff.mpr ha, hmp⟩
  | enact a₀ =>
    rw [reconfigure_enact]
    rcases hm with hmSet | ⟨a, ha, hmp⟩
    · exact .inl hmSet
    · rw [Config.enacted_iff] at ha
      exact .inr ⟨a, Config.enacted_iff.mpr (Set.mem_insert_of_mem a₀ ha), hmp⟩
  | agree A' =>
    rw [reconfigure_agree]
    rcases hm with hmSet | ⟨a, ha, hmp⟩
    · exact .inl hmSet
    · rw [Config.enacted_iff] at ha
      exact .inr ⟨a, Config.enacted_iff.mpr ha, hmp⟩

/-- Elementary reconfigurations preserve all enacted actions of a configuration. -/
theorem enacted_of_reconfigure (c : Config) (r : Reconfiguration) {a : Action}
    (ha : c.Enacted a) : (reconfigure c r).Enacted a := by
  rw [Config.enacted_iff (c := c)] at ha
  rw [Config.enacted_iff]
  cases r with
  | state m₀ => rw [reconfigure_state]; exact ha
  | enact a₀ => rw [reconfigure_enact]; exact Set.mem_insert_of_mem a₀ ha
  | agree A' => rw [reconfigure_agree]; exact ha

/-- Every elementary reconfiguration grows the configuration in `runtimeOntology eval`, preserving
all previously stated messages and enacted actions. -/
theorem reconfigs_grow (eval : Policy → List Fact) (c : Config) (r : Reconfiguration) :
    (runtimeOntology eval).Growing c (reconfigure c r) := by
  refine (Ontology.growing_iff (O := runtimeOntology eval) (c := c) (c' := reconfigure c r)).mpr ?_
  refine ⟨fun (m : Message) hm ↦ ?_, fun (a : Action) ha ↦ ?_⟩
  · exact (mem_runtimeOntology_stated_iff eval (reconfigure c r) m).mpr
      (stated_of_reconfigure c r ((mem_runtimeOntology_stated_iff eval c m).mp hm))
  · have ha' : c.Enacted a :=
      Config.enacted_iff.mpr ((mem_runtimeOntology_enacted_iff eval c a).mp ha)
    exact (mem_runtimeOntology_enacted_iff eval (reconfigure c r) a).mpr
      (Config.enacted_iff.mp (enacted_of_reconfigure c r ha'))

/-- Concrete runtime witness showing that configuration growth does not preserve `Based`: replacing
the agreement list via `Reconfiguration.agree []` grows the configuration while revoking the basis
agreement of an action. -/
theorem runtime_not_forall_growing_based_imp_based (eval : Policy → List Fact) :
    ¬ (∀ (c c' : Config) (a : Action),
      (runtimeOntology eval).Growing c c' ∧ (runtimeOntology eval).Based c a →
        (runtimeOntology eval).Based c' a) := by
  intro h
  let α : Agent := .leaf "alice"
  let b : Message := ⟨α, []⟩
  let a : Action := ⟨α, b, []⟩
  let c : Config := ⟨∅, ∅, [b]⟩
  let c' : Config := reconfigure c (.agree [])
  have hGrow : (runtimeOntology eval).Growing c c' := reconfigs_grow eval c (.agree [])
  have hBased : (runtimeOntology eval).Based c a := by
    refine (Ontology.based_iff (O := runtimeOntology eval) (c := c) (a := a)).mpr ?_
    rw [runtimeOntology_basis, runtimeOntology_payload]
    exact ⟨Action.basis_mem_payload a,
      (mem_runtimeOntology_agreed_iff eval c a.basis).mpr
        (Config.agreed_iff.mpr (List.mem_singleton.mpr rfl))⟩
  have hBased' :=
    (Ontology.based_iff (O := runtimeOntology eval) (c := c') (a := a)).mp
      (h c c' a ⟨hGrow, hBased⟩)
  have hAgr : (runtimeOntology eval).basis a ∈ (runtimeOntology eval).agreed c' := hBased'.2
  rw [runtimeOntology_basis] at hAgr
  have hMem : b ∈ (reconfigure c (.agree [])).agreedList :=
    Config.agreed_iff.mp ((mem_runtimeOntology_agreed_iff eval c' a.basis).mp hAgr)
  rw [reconfigure_agree] at hMem
  exact List.not_mem_nil hMem

/-- The initial runtime system `initialSystem` has vacuously accurate agent views because every
agent's view is empty. -/
theorem accurate_initialSystem : Accurate initialSystem := by
  rw [accurate_iff, initialSystem_views]
  intro _ _ hm
  exact False.elim (List.not_mem_nil hm)

/-- View accuracy is preserved across any single `UpdateStep` transition. -/
theorem Accurate.of_updateStep {s s' : System} (hAcc : Accurate s) (hStep : UpdateStep s s') :
    Accurate s' := by
  cases hStep with
  | @state c v m₀ α _ _ =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    dsimp only at hm ⊢
    by_cases hβα : β = α
    · subst hβα
      rw [updateView_self, List.mem_cons] at hm
      rcases hm with rfl | hmOld
      · rw [Config.stated_iff, reconfigure_state]
        exact .inl (Set.mem_insert m _)
      · exact stated_of_reconfigure c (.state m₀) (hAcc β m hmOld)
    · rw [updateView_of_ne v (m₀ :: v α) hβα] at hm
      exact stated_of_reconfigure c (.state m₀) (hAcc β m hm)
  | @enact c v a _ _ =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    exact stated_of_reconfigure c (.enact a) (hAcc β m hm)
  | @agree c v M =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    exact stated_of_reconfigure c (.agree M) (hAcc β m hm)
  | @gossip c v m₀ αSender α hmSender =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    dsimp only at hm ⊢
    by_cases hβα : β = α
    · subst hβα
      rw [updateView_self, List.mem_cons] at hm
      rcases hm with rfl | hmOld
      · exact hAcc αSender m hmSender
      · exact hAcc β m hmOld
    · rw [updateView_of_ne v (m₀ :: v α) hβα] at hm
      exact hAcc β m hm
  | @forget c v m₀ α _ =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    dsimp only at hm ⊢
    by_cases hβα : β = α
    · subst hβα
      rw [updateView_self, List.mem_filter] at hm
      exact hAcc β m hm.1
    · rw [updateView_of_ne v ((v α).filter (· != m₀)) hβα] at hm
      exact hAcc β m hm

/-- Every runtime system reachable from `initialSystem` via an `UpdateChain` has accurate views. -/
theorem reachable_implies_accurate (s : System) (hReach : UpdateChain initialSystem s) :
    Accurate s :=
  show Accurate s from by
    induction hReach with
    | refl => exact accurate_initialSystem
    | step _ hStep ih => exact ih.of_updateStep hStep

private theorem runtimeGrowing_refl (eval : Policy → List Fact) (c : Config) :
    (runtimeOntology eval).Growing c c :=
  (Ontology.growing_iff (O := runtimeOntology eval) (c := c) (c' := c)).mpr
    ⟨Set.Subset.rfl, Set.Subset.rfl⟩

private theorem runtimeGrowing_trans (eval : Policy → List Fact) {c₁ c₂ c₃ : Config}
    (h₁₂ : (runtimeOntology eval).Growing c₁ c₂)
    (h₂₃ : (runtimeOntology eval).Growing c₂ c₃) :
    (runtimeOntology eval).Growing c₁ c₃ := by
  have h₁₂' := (Ontology.growing_iff (O := runtimeOntology eval) (c := c₁) (c' := c₂)).mp h₁₂
  have h₂₃' := (Ontology.growing_iff (O := runtimeOntology eval) (c := c₂) (c' := c₃)).mp h₂₃
  exact (Ontology.growing_iff (O := runtimeOntology eval) (c := c₁) (c' := c₃)).mpr
    ⟨h₁₂'.1.trans h₂₃'.1, h₁₂'.2.trans h₂₃'.2⟩

/-- Every single-step runtime update grows the underlying configuration. -/
theorem growing_of_updateStep (eval : Policy → List Fact) {s s' : System}
    (hStep : UpdateStep s s') :
    (runtimeOntology eval).Growing s.config s'.config := by
  cases hStep with
  | state _ _ => exact reconfigs_grow eval _ (.state _)
  | enact _ _ => exact reconfigs_grow eval _ (.enact _)
  | agree M => exact reconfigs_grow eval _ (.agree M)
  | gossip _ => exact runtimeGrowing_refl eval _
  | forget _ => exact runtimeGrowing_refl eval _

/-- Configurations grow monotonically along any finite `UpdateChain` execution trace. -/
theorem updates_grow (eval : Policy → List Fact) (c c' : Config) (k k' : Views)
    (hChain : UpdateChain ⟨c, k⟩ ⟨c', k'⟩) :
    (runtimeOntology eval).Growing c c' := by
  suffices ∀ s s' : System, UpdateChain s s' →
      (runtimeOntology eval).Growing s.config s'.config from
    this ⟨c, k⟩ ⟨c', k'⟩ hChain
  intro s s' h
  induction h with
  | refl => exact runtimeGrowing_refl eval s.config
  | step _ hStep ih => exact runtimeGrowing_trans eval ih (growing_of_updateStep eval hStep)

/-! ### Analysis of the `(enact)` Premise Direction and Actor-View Sourcing Invariants -/

private theorem Accurate.of_literalUpdateStep {s s' : System} (hAcc : Accurate s)
    (hStep : LiteralUpdateStep s s') : Accurate s' := by
  cases hStep with
  | @state c v m₀ α _ _ =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    dsimp only at hm ⊢
    by_cases hβα : β = α
    · subst hβα
      rw [updateView_self, List.mem_cons] at hm
      rcases hm with rfl | hmOld
      · rw [Config.stated_iff, reconfigure_state]
        exact .inl (Set.mem_insert m _)
      · exact stated_of_reconfigure c (.state m₀) (hAcc β m hmOld)
    · rw [updateView_of_ne v (m₀ :: v α) hβα] at hm
      exact stated_of_reconfigure c (.state m₀) (hAcc β m hm)
  | @enact c v a _ _ =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    exact stated_of_reconfigure c (.enact a) (hAcc β m hm)
  | @agree c v M =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    exact stated_of_reconfigure c (.agree M) (hAcc β m hm)
  | @gossip c v m₀ αSender α hmSender =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    dsimp only at hm ⊢
    by_cases hβα : β = α
    · subst hβα
      rw [updateView_self, List.mem_cons] at hm
      rcases hm with rfl | hmOld
      · exact hAcc αSender m hmSender
      · exact hAcc β m hmOld
    · rw [updateView_of_ne v (m₀ :: v α) hβα] at hm
      exact hAcc β m hm
  | @forget c v m₀ α _ =>
    rw [accurate_iff] at hAcc ⊢
    intro β m hm
    dsimp only at hm ⊢
    by_cases hβα : β = α
    · subst hβα
      rw [updateView_self, List.mem_filter] at hm
      exact hAcc β m hm.1
    · rw [updateView_of_ne v ((v α).filter (· != m₀)) hβα] at hm
      exact hAcc β m hm

/-- View accuracy still holds along `LiteralUpdateChain` from `initialSystem`, because the `enact`
step leaves all agent views unchanged while growing `Stated`. -/
theorem literal_reachable_implies_accurate (s : System)
    (hReach : LiteralUpdateChain initialSystem s) : Accurate s :=
  show Accurate s from by
    induction hReach with
    | refl => exact accurate_initialSystem
    | step _ hStep ih => exact ih.of_literalUpdateStep hStep

private theorem growing_of_literalUpdateStep (eval : Policy → List Fact) {s s' : System}
    (hStep : LiteralUpdateStep s s') :
    (runtimeOntology eval).Growing s.config s'.config := by
  cases hStep with
  | state _ _ => exact reconfigs_grow eval _ (.state _)
  | enact _ _ => exact reconfigs_grow eval _ (.enact _)
  | agree M => exact reconfigs_grow eval _ (.agree M)
  | gossip _ => exact runtimeGrowing_refl eval _
  | forget _ => exact runtimeGrowing_refl eval _

/-- Configuration growth also holds along any `LiteralUpdateChain`, since every transition either
applies `reconfigure` or leaves the configuration unchanged. -/
theorem literal_updates_grow (eval : Policy → List Fact) (c c' : Config) (k k' : Views)
    (hChain : LiteralUpdateChain ⟨c, k⟩ ⟨c', k'⟩) :
    (runtimeOntology eval).Growing c c' := by
  suffices ∀ s s' : System, LiteralUpdateChain s s' →
      (runtimeOntology eval).Growing s.config s'.config from
    this ⟨c, k⟩ ⟨c', k'⟩ hChain
  intro s s' h
  induction h with
  | refl => exact runtimeGrowing_refl eval s.config
  | step _ hStep ih =>
    exact runtimeGrowing_trans eval ih (growing_of_literalUpdateStep eval hStep)

/-- Counterexample demonstrating that reversing the `(enact)` premise to `v(α) ⊆ payload(a)`
(modeled by `LiteralUpdateStep.enact`) allows an agent `α` starting from `initialSystem` to
immediately enact an action `a` whose payload carries a message `m` authored by a distinct agent
`β ≠ α`, even though `a` is not sourced in `initialSystem.config` and `m` was never stated via
`Reconfiguration.state`. -/
theorem exists_literalUpdateStep_unstated_foreign_message (eval : Policy → List Fact) :
    ∃ (α β : Agent) (m : Message) (a : Action) (s' : System),
      α ≠ β ∧ m.author = β ∧ a.actor = α ∧ m ∈ a.payload ∧
        LiteralUpdateStep initialSystem s' ∧ s'.config.Enacted a ∧
        ¬ (runtimeOntology eval).Sourced initialSystem.config a ∧
        m ∉ s'.config.statedSet := by
  let α : Agent := .leaf "alice"
  let β : Agent := .leaf "bob"
  let m : Message := ⟨β, []⟩
  let a : Action := ⟨α, m, []⟩
  refine ⟨α, β, m, a, ⟨reconfigure initialConfig (.enact a), fun _ ↦ []⟩,
    ?_, rfl, rfl, Action.basis_mem_payload a, ?_, ?_, ?_, ?_⟩
  · intro hEq
    injection hEq with hStr
    exact absurd hStr (by decide)
  · rw [initialSystem_eq]
    exact LiteralUpdateStep.enact α (fun _ hm ↦ False.elim (List.not_mem_nil hm))
  · rw [Config.enacted_iff, reconfigure_enact]
    exact Set.mem_insert a _
  · intro hSourced
    have hSourced' :=
      (Ontology.sourced_iff (O := runtimeOntology eval) (c := initialSystem.config) (a := a)).mp
        hSourced
    have hBasis : m ∈ (runtimeOntology eval).payload a := by
      rw [runtimeOntology_payload]
      exact Action.basis_mem_payload a
    have hStated : m ∈ (runtimeOntology eval).stated initialSystem.config := hSourced' m hBasis
    rw [initialSystem_config] at hStated
    have hStatedCfg : initialConfig.Stated m :=
      (mem_runtimeOntology_stated_iff eval initialConfig m).mp hStated
    exact not_initialConfig_stated m hStatedCfg
  · dsimp only
    rw [reconfigure_enact, initialConfig_statedSet]
    exact Set.notMem_empty m

/-- In any accurate runtime system `⟨c, v⟩`, if every message in `a.payload` belongs to some
agent `α`'s local view `v α` (the `UpdateStep.enact` premise of Definition 5.16), then `a` is
already sourced in `c` prior to enactment. -/
theorem enact_pre_sourced_of_accurate_view (eval : Policy → List Fact) {c : Config} {v : Views}
    {a : Action} {α : Agent} (hAcc : Accurate ⟨c, v⟩) (hView : ∀ m ∈ a.payload, m ∈ v α) :
    (runtimeOntology eval).Sourced c a := by
  rw [accurate_iff] at hAcc
  refine (Ontology.sourced_iff (O := runtimeOntology eval) (c := c) (a := a)).mpr ?_
  intro (m : Message) hm
  rw [runtimeOntology_payload] at hm
  exact (mem_runtimeOntology_stated_iff eval c m).mpr (hAcc α m (hView m hm))

/-- In any accurate runtime system `⟨c, v⟩`, if every message in `a.payload` belongs to the actor's
local view `v a.actor` (the `UpdateStep.enactActor` premise matching Section 5.5's prose), then
`a` is already sourced in `c` prior to enactment. -/
theorem enact_pre_sourced_of_accurate (eval : Policy → List Fact) {c : Config} {v : Views}
    {a : Action} (hAcc : Accurate ⟨c, v⟩) (hView : ∀ m ∈ a.payload, m ∈ v a.actor) :
    (runtimeOntology eval).Sourced c a :=
  enact_pre_sourced_of_accurate_view eval hAcc hView

private theorem payload_subset_statedSet_invariant {s : System}
    (hReach : UpdateChain initialSystem s) :
    (∀ a, s.config.Enacted a → ∀ m ∈ a.payload, m ∈ s.config.statedSet) ∧
      (∀ α, ∀ m ∈ s.views α, m ∈ s.config.statedSet) := by
  induction hReach with
  | refl =>
    rw [initialSystem_config, initialSystem_views]
    refine ⟨fun a ha ↦ False.elim (not_initialConfig_enacted a ha), fun _ _ hm ↦ ?_⟩
    exact False.elim (List.not_mem_nil hm)
  | step _ hStep ih =>
    rcases ih with ⟨ihEnacted, ihViews⟩
    cases hStep with
    | @state c v m₀ α _ _ =>
      dsimp only at ihEnacted ihViews ⊢
      refine ⟨fun a ha m hm ↦ ?_, fun β m hm ↦ ?_⟩
      · rw [Config.enacted_iff, reconfigure_state] at ha
        rw [reconfigure_state]
        exact Set.mem_insert_of_mem m₀ (ihEnacted a (Config.enacted_iff.mpr ha) m hm)
      · rw [reconfigure_state]
        by_cases hβα : β = α
        · subst hβα
          rw [updateView_self, List.mem_cons] at hm
          rcases hm with rfl | hmOld
          · exact Set.mem_insert m _
          · exact Set.mem_insert_of_mem m₀ (ihViews β m hmOld)
        · rw [updateView_of_ne v (m₀ :: v α) hβα] at hm
          exact Set.mem_insert_of_mem m₀ (ihViews β m hm)
    | @enact c v a₀ α hView =>
      dsimp only at ihEnacted ihViews ⊢
      refine ⟨fun a ha m hm ↦ ?_, fun β m hm ↦ ?_⟩
      · rw [Config.enacted_iff, reconfigure_enact] at ha
        rw [reconfigure_enact]
        rcases Set.mem_insert_iff.mp ha with rfl | haOld
        · exact ihViews α m (hView m hm)
        · exact ihEnacted a (Config.enacted_iff.mpr haOld) m hm
      · rw [reconfigure_enact]
        exact ihViews β m hm
    | @agree c v M =>
      dsimp only at ihEnacted ihViews ⊢
      refine ⟨fun a ha m hm ↦ ?_, fun β m hm ↦ ?_⟩
      · rw [Config.enacted_iff, reconfigure_agree] at ha
        rw [reconfigure_agree]
        exact ihEnacted a (Config.enacted_iff.mpr ha) m hm
      · rw [reconfigure_agree]
        exact ihViews β m hm
    | @gossip c v m₀ αSender α hmSender =>
      dsimp only at ihEnacted ihViews ⊢
      refine ⟨ihEnacted, fun β m hm ↦ ?_⟩
      by_cases hβα : β = α
      · subst hβα
        rw [updateView_self, List.mem_cons] at hm
        rcases hm with rfl | hmOld
        · exact ihViews αSender m hmSender
        · exact ihViews β m hmOld
      · rw [updateView_of_ne v (m₀ :: v α) hβα] at hm
        exact ihViews β m hm
    | @forget c v m₀ α _ =>
      dsimp only at ihEnacted ihViews ⊢
      refine ⟨ihEnacted, fun β m hm ↦ ?_⟩
      by_cases hβα : β = α
      · subst hβα
        rw [updateView_self, List.mem_filter] at hm
        exact ihViews β m hm.1
      · rw [updateView_of_ne v ((v α).filter (· != m₀)) hβα] at hm
        exact ihViews β m hm

/-- Along every `UpdateChain` from `initialSystem`, `s.config.Stated m` coincides with explicit
membership `m ∈ s.config.statedSet`: every stated message originated from a `UpdateStep.state`
step by its author and was never smuggled into `Stated` via an unsourced `enact` step. -/
theorem reachable_stated_iff_mem_statedSet {s : System}
    (hReach : UpdateChain initialSystem s) (m : Message) :
    s.config.Stated m ↔ m ∈ s.config.statedSet := by
  rw [Config.stated_iff]
  refine ⟨?_, fun hm ↦ .inl hm⟩
  rintro (hm | ⟨a, ha, hmp⟩)
  · exact hm
  · exact (payload_subset_statedSet_invariant hReach).1 a ha m hmp

end Papers.arxiv_2502_00138
