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

/-!
# Abstract JustAct Framework Properties, Permission Monotonicity, and Decision Combinators

This module develops the abstract metatheory and constructive decision combinators of the JustAct
framework over an arbitrary `Ontology`, together with concrete separation witnesses in
`runtimeOntology`, under standard Lean axioms.

The formalization establishes five groups of results matching Section 3 of `arXiv:2502.00138v5`:

1. **Dynamic configurations and preorder structure**: reflexivity and transitivity of pointwise
   predicate inclusion (`predSubset_refl`, `predSubset_trans`) and configuration growth
   (`Ontology.growing_refl`, `Ontology.growing_trans`, `Ontology.growing_of_and`).
2. **Persistence of enacted effects**: monotonicity of `Ontology.EnactedEffect` across growing
   configurations (`Ontology.enactedEffect_of_growing`, `Ontology.enactedEffect_pres_while_growing`)
   and its contrapositive for un-enacted effects.
3. **Permission criteria, monotonicity, counterexamples, and prospection**: preservation of action
   sourcing across configuration growth (`Ontology.sourced_of_growing`,
   `Ontology.grows_pres_sourced`), retroactive misbehaviour detection for unsourced actions
   (`Ontology.not_sourced_of_growing_of_not_sourced`,
   `Ontology.prohibited_of_growing_of_not_sourced`), implication from `Ontology.Based` to
   `Ontology.WeakBased` (`Ontology.weakBased_of_based`), concrete counterexamples showing that
   configuration growth preserves neither `Based`, `WeakBased`, nor `Permitted` in general
   (`not_forall_growing_based_imp_based`, `not_forall_growing_weakBased_imp_weakBased`,
   `not_forall_growing_permitted_imp_permitted`), prospection preserving permission when basedness
   holds in the grown configuration (`Ontology.permitted_of_growing_of_based`,
   `Ontology.prospection`), and prohibition characterizations including emergency agreement
   revocation (`Ontology.prohibited_of_agreed_eq_empty`).
4. **Constructive decision combinators**: choice-free `Decision` procedures composing sourcing,
   basedness, and static validity into permission and prohibition (`Ontology.decidePermittedVia`,
   `Ontology.decideVia`, `Ontology.decideProhibitedOfDecidePermitted`, `Ontology.mkDecPermitted`),
   lifting statement decidability to payload sourcing (`Ontology.decideSourcedOfDecideStated`),
   deciding basedness and weak basedness from agreement decisions, and deciding basedness from
   sourcing alone when agreements are authored statements of a fixed authority
   (`Ontology.decideBasedOfAuthorAgreed`).
5. **Justification theory**: prospection lifted to `Ontology.Justifies`
   (`Ontology.justifies_of_growing_of_based`), realization of justified effects upon enactment
   (`Ontology.enactedEffect_of_enacted_of_justifies`), and equivalence with finite effect
   enumeration (`Ontology.mem_enumEffectsOf_of_justifies`,
   `Ontology.justifies_iff_mem_enumEffectsOf_and_permitted`, `Ontology.decideJustifies`).

## Main declarations

* `Papers.arxiv_2502_00138.Ontology.growing_refl` and
  `Papers.arxiv_2502_00138.Ontology.growing_trans`: preorder laws for configuration growth.
* `Papers.arxiv_2502_00138.Ontology.enactedEffect_pres_while_growing`: enacted effects persist
  under configuration growth.
* `Papers.arxiv_2502_00138.Ontology.grows_pres_sourced`: sourcing persists under configuration
  growth.
* `Papers.arxiv_2502_00138.Ontology.weakBased_of_based`: every based action is weakly based.
* `Papers.arxiv_2502_00138.not_forall_growing_based_imp_based`: configuration growth does not in
  general preserve `Ontology.Based`.
* `Papers.arxiv_2502_00138.Ontology.prospection`: permission persists across configuration growth
  whenever the action is based in the target configuration.
* `Papers.arxiv_2502_00138.Ontology.prohibited_of_agreed_eq_empty`: clearing agreements prohibits
  all actions.
* `Papers.arxiv_2502_00138.Ontology.decidePermittedVia` and
  `Papers.arxiv_2502_00138.Ontology.decideSourcedOfDecideStated`: constructive decision
  combinators for permission and sourcing.
* `Papers.arxiv_2502_00138.Ontology.decideBasedOfAuthorAgreed`: constructive basedness decision
  for authority-authored agreements.
* `Papers.arxiv_2502_00138.Ontology.justifies_of_growing_of_based` and
  `Papers.arxiv_2502_00138.Ontology.mem_enumEffectsOf_of_justifies`: justification persistence
  and enumeration properties.

## Source correspondence

* Dynamic configurations and preorder properties: Section 3.6 of `arXiv:2502.00138v5`
  (Definition 3.4, Lemmas 3.5–3.6).
* Effects of actions and persistence: Section 3.7 of `arXiv:2502.00138v5` (Theorem 3.9).
* Action permission, sourcing monotonicity, basedness, counterexamples, prospection, and emergency
  revocation: Section 3.8 (Theorems 3.15, 3.18, 3.19, 3.20) and Section 6 of `arXiv:2502.00138v5`.
* Constructive decision combinators: Section 3.9 of `arXiv:2502.00138v5` (Lemmas 3.24–3.25).
* Justification of desired actions and effects: Section 3.10 of `arXiv:2502.00138v5`
  (Definition 3.26).
-/

public section

namespace Papers.arxiv_2502_00138

/-! ### Dynamic Configurations and Preorder Structure -/

/-- Pointwise predicate inclusion `predSubset` is reflexive. -/
@[simp] theorem predSubset_refl {α : Type*} (P : α → Prop) : predSubset P P :=
  predSubset_iff.mpr fun _ hx ↦ hx

/-- Pointwise predicate inclusion `predSubset` is transitive. -/
theorem predSubset_trans {α : Type*} {P Q R : α → Prop}
    (hPQ : predSubset P Q) (hQR : predSubset Q R) : predSubset P R :=
  predSubset_iff.mpr fun x hx ↦ predSubset_iff.mp hQR x (predSubset_iff.mp hPQ x hx)

/-- Characterization of `Ontology.Growing` in terms of pointwise predicate inclusion `predSubset`
on stated messages and enacted actions. -/
theorem Ontology.growing_iff_predSubset (O : Ontology) (c c' : O.Config) :
    O.Growing c c' ↔
      predSubset (· ∈ O.stated c) (· ∈ O.stated c') ∧
      predSubset (· ∈ O.enacted c) (· ∈ O.enacted c') := by
  rw [Ontology.growing_iff, predSubset_mem_iff, predSubset_mem_iff]

/-- Configuration growth is reflexive on every configuration. -/
@[simp] theorem Ontology.growing_refl (O : Ontology) (c : O.Config) : O.Growing c c :=
  Ontology.growing_iff.mpr ⟨Set.Subset.rfl, Set.Subset.rfl⟩

/-- Configuration growth is transitive across sequential configuration snapshots. -/
theorem Ontology.growing_trans (O : Ontology) {c₁ c₂ c₃ : O.Config}
    (h₁₂ : O.Growing c₁ c₂) (h₂₃ : O.Growing c₂ c₃) : O.Growing c₁ c₃ := by
  rw [Ontology.growing_iff] at h₁₂ h₂₃ ⊢
  exact ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Conjunctive formulation of transitivity for configuration growth. -/
theorem Ontology.growing_of_and (O : Ontology) (c₁ c₂ c₃ : O.Config)
    (h : O.Growing c₁ c₂ ∧ O.Growing c₂ c₃) : O.Growing c₁ c₃ :=
  O.growing_trans h.1 h.2

/-- Every message stated in `c` remains stated in any configuration `c'` growing `c`. -/
theorem Ontology.stated_mem_of_growing (O : Ontology) {c c' : O.Config} {m : O.Message}
    (hg : O.Growing c c') (hm : m ∈ O.stated c) : m ∈ O.stated c' :=
  hg.stated_subset hm

/-- Every action enacted in `c` remains enacted in any configuration `c'` growing `c`. -/
theorem Ontology.enacted_mem_of_growing (O : Ontology) {c c' : O.Config} {a : O.Action}
    (hg : O.Growing c c') (ha : a ∈ O.enacted c) : a ∈ O.enacted c' :=
  hg.enacted_subset ha

/-! ### Persistence of Enacted Effects -/

/-- Extracts the policy-truth condition from `Ontology.EffectOf`. -/
theorem Ontology.EffectOf.truth_mem {O : Ontology} {a : O.Action} {e : O.Effect}
    (h : O.EffectOf a e) : e.2 ∈ O.truth (O.extract (O.payload a)) :=
  (Ontology.effectOf_iff.mp h).1

/-- Extracts the agent-affector condition from `Ontology.EffectOf`. -/
theorem Ontology.EffectOf.affects_mem {O : Ontology} {a : O.Action} {e : O.Effect}
    (h : O.EffectOf a e) : e.2 ∈ O.affects e.1 :=
  (Ontology.effectOf_iff.mp h).2

/-- Any effect of an action enacted in configuration `c` is an enacted effect in `c`. -/
theorem Ontology.enactedEffect_of_enacted_of_effectOf (O : Ontology) {c : O.Config} {a : O.Action}
    {e : O.Effect} (ha : a ∈ O.enacted c) (he : O.EffectOf a e) : O.EnactedEffect c e :=
  Ontology.enactedEffect_iff.mpr ⟨a, ha, he⟩

/-- Enacted effects persist whenever a configuration grows. -/
theorem Ontology.enactedEffect_of_growing (O : Ontology) {c c' : O.Config} {e : O.Effect}
    (he : O.EnactedEffect c e) (hg : O.Growing c c') : O.EnactedEffect c' e := by
  rcases Ontology.enactedEffect_iff.mp he with ⟨a, ha, hae⟩
  exact O.enactedEffect_of_enacted_of_effectOf (hg.enacted_subset ha) hae

/-- Conjunctive formulation of persistence of enacted effects across configuration growth. -/
theorem Ontology.enactedEffect_pres_while_growing (O : Ontology) (c c' : O.Config) (e : O.Effect)
    (h : O.EnactedEffect c e ∧ O.Growing c c') : O.EnactedEffect c' e :=
  O.enactedEffect_of_growing h.1 h.2

/-- Contrapositive of effect persistence: if `c'` grows `c` and effect `e` is not enacted in `c'`,
then `e` was not enacted in `c`. -/
theorem Ontology.not_enactedEffect_of_growing_of_not_enactedEffect (O : Ontology)
    {c c' : O.Config} {e : O.Effect} (hg : O.Growing c c') (hne : ¬ O.EnactedEffect c' e) :
    ¬ O.EnactedEffect c e :=
  fun he ↦ hne (O.enactedEffect_of_growing he hg)

/-- No effect is enacted in a configuration whose set of enacted actions is empty. -/
theorem Ontology.not_enactedEffect_of_enacted_eq_empty (O : Ontology) {c : O.Config}
    (hempty : O.enacted c = ∅) (e : O.Effect) : ¬ O.EnactedEffect c e := by
  rw [Ontology.enactedEffect_iff, hempty]
  rintro ⟨_, ha, _⟩
  exact ha

/-! ### Permission Criteria, Monotonicity, Basedness, and Prospection -/

/-- Extracts static validity `Ontology.ValidAct` from `Ontology.Permitted`. -/
theorem Ontology.Permitted.validAct {O : Ontology} {c : O.Config} {a : O.Action}
    (hp : O.Permitted c a) : O.ValidAct a :=
  (Ontology.permitted_iff.mp hp).1

/-- Extracts payload sourcing `Ontology.Sourced` from `Ontology.Permitted`. -/
theorem Ontology.Permitted.sourced {O : Ontology} {c : O.Config} {a : O.Action}
    (hp : O.Permitted c a) : O.Sourced c a :=
  (Ontology.permitted_iff.mp hp).2.1

/-- Extracts agreement basedness `Ontology.Based` from `Ontology.Permitted`. -/
theorem Ontology.Permitted.based {O : Ontology} {c : O.Config} {a : O.Action}
    (hp : O.Permitted c a) : O.Based c a :=
  (Ontology.permitted_iff.mp hp).2.2

/-- Every action with an empty payload is vacuously sourced in every configuration. -/
theorem Ontology.sourced_of_payload_eq_nil (O : Ontology) (c : O.Config) {a : O.Action}
    (hnil : O.payload a = []) : O.Sourced c a := by
  rw [Ontology.sourced_iff, hnil]
  intro _ hm
  nomatch hm

/-- Action sourcing is preserved whenever a configuration grows. -/
theorem Ontology.sourced_of_growing (O : Ontology) {c c' : O.Config} {a : O.Action}
    (hg : O.Growing c c') (hs : O.Sourced c a) : O.Sourced c' a := by
  rw [Ontology.sourced_iff] at hs ⊢
  exact fun m hm ↦ hg.stated_subset (hs m hm)

/-- Conjunctive formulation of sourcing preservation under configuration growth. -/
theorem Ontology.grows_pres_sourced (O : Ontology) (c c' : O.Config) (a : O.Action)
    (h : O.Growing c c' ∧ O.Sourced c a) : O.Sourced c' a :=
  O.sourced_of_growing h.1 h.2

/-- Any action permitted in `c` remains statically valid and sourced in every grown configuration
`c'`. -/
theorem Ontology.validAct_and_sourced_of_growing_of_permitted (O : Ontology) {c c' : O.Config}
    {a : O.Action} (hg : O.Growing c c') (hp : O.Permitted c a) :
    O.ValidAct a ∧ O.Sourced c' a :=
  ⟨hp.validAct, O.sourced_of_growing hg hp.sourced⟩

/-- Action `a` is prohibited in `c` if and only if it fails static validity, payload sourcing, or
agreement basedness. -/
theorem Ontology.prohibited_iff_not_validAct_or_not_sourced_or_not_based (O : Ontology)
    (c : O.Config) (a : O.Action) :
    O.Prohibited c a ↔ ¬ O.ValidAct a ∨ ¬ O.Sourced c a ∨ ¬ O.Based c a := by
  rw [Ontology.prohibited_iff, Ontology.permitted_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hv : O.ValidAct a
    · by_cases hs : O.Sourced c a
      · exact .inr (.inr fun hb ↦ h ⟨hv, hs, hb⟩)
      · exact .inr (.inl hs)
    · exact .inl hv
  · rintro (hv | hs | hb) ⟨hv', hs', hb'⟩
    · exact hv hv'
    · exact hs hs'
    · exact hb hb'

/-- Any statically invalid action is prohibited in every configuration. -/
theorem Ontology.prohibited_of_not_validAct (O : Ontology) (c : O.Config) {a : O.Action}
    (h : ¬ O.ValidAct a) : O.Prohibited c a := by
  rw [Ontology.prohibited_iff, Ontology.permitted_iff]
  exact fun hp ↦ h hp.1

/-- Any action that is not sourced in configuration `c` is prohibited in `c`. -/
theorem Ontology.prohibited_of_not_sourced (O : Ontology) {c : O.Config} {a : O.Action}
    (h : ¬ O.Sourced c a) : O.Prohibited c a := by
  rw [Ontology.prohibited_iff, Ontology.permitted_iff]
  exact fun hp ↦ h hp.2.1

/-- Any action that is not based in configuration `c` is prohibited in `c`. -/
theorem Ontology.prohibited_of_not_based (O : Ontology) {c : O.Config} {a : O.Action}
    (h : ¬ O.Based c a) : O.Prohibited c a := by
  rw [Ontology.prohibited_iff, Ontology.permitted_iff]
  exact fun hp ↦ h hp.2.2

/-- An un-stated message occurring in `O.payload a` witnesses that `a` is not sourced in `c`. -/
theorem Ontology.not_sourced_of_mem_payload_of_not_stated (O : Ontology) {c : O.Config}
    {a : O.Action} {m : O.Message} (hm : m ∈ O.payload a) (hns : m ∉ O.stated c) :
    ¬ O.Sourced c a :=
  fun hs ↦ hns (Ontology.sourced_iff.mp hs m hm)

/-- Until message `m` is stated in `c`, every action carrying `m` in its payload is prohibited in
`c`. -/
theorem Ontology.prohibited_of_mem_payload_of_not_stated (O : Ontology) {c : O.Config}
    {a : O.Action} {m : O.Message} (hm : m ∈ O.payload a) (hns : m ∉ O.stated c) :
    O.Prohibited c a :=
  O.prohibited_of_not_sourced (O.not_sourced_of_mem_payload_of_not_stated hm hns)

/-- Retroactive unsourcing detection: if `c'` grows `c` and action `a` is not sourced in `c'`,
then `a` was not sourced in `c`. -/
theorem Ontology.not_sourced_of_growing_of_not_sourced (O : Ontology) {c c' : O.Config}
    {a : O.Action} (hg : O.Growing c c') (hns : ¬ O.Sourced c' a) : ¬ O.Sourced c a :=
  fun hs ↦ hns (O.sourced_of_growing hg hs)

/-- Retroactive misbehaviour detection: if `c'` grows `c` and action `a` is not sourced in `c'`,
then `a` was prohibited in the earlier configuration `c`. -/
theorem Ontology.prohibited_of_growing_of_not_sourced (O : Ontology) {c c' : O.Config}
    {a : O.Action} (hg : O.Growing c c') (hns : ¬ O.Sourced c' a) : O.Prohibited c a :=
  O.prohibited_of_not_sourced (O.not_sourced_of_growing_of_not_sourced hg hns)

/-- Every action that is based in configuration `c` is also weakly based in `c`. -/
theorem Ontology.weakBased_of_based (O : Ontology) (c : O.Config) (a : O.Action)
    (hb : O.Based c a) : O.WeakBased c a := by
  rcases Ontology.based_iff.mp hb with ⟨hp, ha⟩
  exact Ontology.weakBased_iff.mpr ⟨O.basis a, hp, ha⟩

/-- Every permitted action in configuration `c` is weakly based in `c`. -/
theorem Ontology.Permitted.weakBased {O : Ontology} {c : O.Config} {a : O.Action}
    (hp : O.Permitted c a) : O.WeakBased c a :=
  O.weakBased_of_based c a hp.based

/-- Contrapositive of `Ontology.weakBased_of_based`: an action failing weak basedness fails
basedness. -/
theorem Ontology.not_based_of_not_weakBased (O : Ontology) {c : O.Config} {a : O.Action}
    (h : ¬ O.WeakBased c a) : ¬ O.Based c a :=
  fun hb ↦ h (O.weakBased_of_based c a hb)

/-- Any action that is not weakly based in configuration `c` is prohibited in `c`. -/
theorem Ontology.prohibited_of_not_weakBased (O : Ontology) {c : O.Config} {a : O.Action}
    (h : ¬ O.WeakBased c a) : O.Prohibited c a :=
  O.prohibited_of_not_based (O.not_based_of_not_weakBased h)

/-- When `m₀` is the unique agreed message in configuration `c`, any action with `O.basis a ≠ m₀`
is prohibited in `c`. -/
theorem Ontology.prohibited_of_agreed_eq_singleton_of_basis_ne (O : Ontology) {c : O.Config}
    {m₀ : O.Message} {a : O.Action} (huniq : O.agreed c = {m₀}) (hne : O.basis a ≠ m₀) :
    O.Prohibited c a := by
  apply O.prohibited_of_not_based
  rw [Ontology.based_iff, huniq]
  rintro ⟨_, rfl⟩
  exact hne rfl

/-- When the set of agreed messages in configuration `c` is empty, no action is weakly based in
`c`. -/
theorem Ontology.not_weakBased_of_agreed_eq_empty (O : Ontology) {c : O.Config}
    (hempty : O.agreed c = ∅) (a : O.Action) : ¬ O.WeakBased c a := by
  rw [Ontology.weakBased_iff, hempty]
  rintro ⟨_, _, hm⟩
  exact hm

/-- When the set of agreed messages in configuration `c` is empty, no action is based in `c`. -/
theorem Ontology.not_based_of_agreed_eq_empty (O : Ontology) {c : O.Config}
    (hempty : O.agreed c = ∅) (a : O.Action) : ¬ O.Based c a :=
  O.not_based_of_not_weakBased (O.not_weakBased_of_agreed_eq_empty hempty a)

/-- Emergency agreement revocation: when `O.agreed c = ∅`, every action is prohibited in `c`. -/
theorem Ontology.prohibited_of_agreed_eq_empty (O : Ontology) {c : O.Config}
    (hempty : O.agreed c = ∅) (a : O.Action) : O.Prohibited c a :=
  O.prohibited_of_not_based (O.not_based_of_agreed_eq_empty hempty a)

private theorem runtime_reconfigure_agree_growing (eval : Policy → List Fact) (c : Config)
    (M : List Message) : (runtimeOntology eval).Growing c (reconfigure c (.agree M)) := by
  refine (@Ontology.growing_iff (runtimeOntology eval) c (reconfigure c (.agree M))).mpr ⟨?_, ?_⟩
  · intro (m : Message) hm
    apply (mem_runtimeOntology_stated_iff eval (reconfigure c (.agree M)) m).mpr
    apply Config.stated_iff.mpr
    rcases Config.stated_iff.mp ((mem_runtimeOntology_stated_iff eval c m).mp hm) with
      hmSet | ⟨a, ha, hma⟩
    · rw [reconfigure_agree]
      exact .inl hmSet
    · rw [reconfigure_agree]
      exact .inr ⟨a, Config.enacted_iff.mpr (Config.enacted_iff.mp ha), hma⟩
  · intro (a : Action) ha
    have ha' : a ∈ c.enactedSet := (mem_runtimeOntology_enacted_iff eval c a).mp ha
    apply (mem_runtimeOntology_enacted_iff eval (reconfigure c (.agree M)) a).mpr
    rw [reconfigure_agree]
    exact ha'

private theorem runtime_reconfigure_agree_nil_agreed_eq_empty (eval : Policy → List Fact)
    (c : Config) : (runtimeOntology eval).agreed (reconfigure c (.agree [])) = ∅ := by
  ext (m : Message)
  refine ⟨fun hm ↦ ?_, fun hm ↦ False.elim hm⟩
  have hm' : m ∈ (reconfigure c (.agree [])).agreedList :=
    Config.agreed_iff.mp ((mem_runtimeOntology_agreed_iff eval (reconfigure c (.agree [])) m).mp hm)
  rw [reconfigure_agree] at hm'
  nomatch hm'

private theorem runtime_sample_based (eval : Policy → List Fact) (s : Set Message) (b : Message) :
    (runtimeOntology eval).Based ⟨∅, s, [b]⟩ ⟨.leaf "bob", b, []⟩ :=
  (@Ontology.based_iff (runtimeOntology eval) ⟨∅, s, [b]⟩ ⟨.leaf "bob", b, []⟩).mpr
    ⟨Action.mem_payload_iff.mpr (.inl rfl),
      (mem_runtimeOntology_agreed_iff eval ⟨∅, s, [b]⟩ b).mpr
        (Config.agreed_iff.mpr (List.mem_cons.mpr (.inl rfl)))⟩

/-- Configuration growth does not in general preserve `Ontology.Based`, because growing a
configuration can remove existing agreements. -/
theorem not_forall_growing_based_imp_based :
    ¬ (∀ (O : Ontology.{0, 0, 0, 0, 0, 0}) (c c' : O.Config) (a : O.Action),
        O.Growing c c' ∧ O.Based c a → O.Based c' a) := by
  intro h
  let eval : Policy → List Fact := fun _ ↦ []
  let b : Message := ⟨.leaf "amy", []⟩
  let c : Config := ⟨∅, ∅, [b]⟩
  let c' : Config := reconfigure c (.agree [])
  let a : Action := ⟨.leaf "bob", b, []⟩
  have hg : (runtimeOntology eval).Growing c c' := runtime_reconfigure_agree_growing eval c []
  have hb : (runtimeOntology eval).Based c a := runtime_sample_based eval ∅ b
  have hnb : ¬ (runtimeOntology eval).Based c' a :=
    (runtimeOntology eval).not_based_of_agreed_eq_empty
      (runtime_reconfigure_agree_nil_agreed_eq_empty eval c) a
  exact hnb (h (runtimeOntology eval) c c' a ⟨hg, hb⟩)

/-- Configuration growth does not in general preserve `Ontology.WeakBased`, because reconfiguring
agreements to empty falsifies weak basedness while preserving statements and enactments. -/
theorem not_forall_growing_weakBased_imp_weakBased :
    ¬ (∀ (O : Ontology.{0, 0, 0, 0, 0, 0}) (c c' : O.Config) (a : O.Action),
        O.Growing c c' ∧ O.WeakBased c a → O.WeakBased c' a) := by
  intro h
  let eval : Policy → List Fact := fun _ ↦ []
  let b : Message := ⟨.leaf "amy", []⟩
  let c : Config := ⟨∅, ∅, [b]⟩
  let c' : Config := reconfigure c (.agree [])
  let a : Action := ⟨.leaf "bob", b, []⟩
  have hg : (runtimeOntology eval).Growing c c' := runtime_reconfigure_agree_growing eval c []
  have hwb : (runtimeOntology eval).WeakBased c a :=
    (runtimeOntology eval).weakBased_of_based c a (runtime_sample_based eval ∅ b)
  have hnwb : ¬ (runtimeOntology eval).WeakBased c' a :=
    (runtimeOntology eval).not_weakBased_of_agreed_eq_empty
      (runtime_reconfigure_agree_nil_agreed_eq_empty eval c) a
  exact hnwb (h (runtimeOntology eval) c c' a ⟨hg, hwb⟩)

/-- Configuration growth does not in general preserve `Ontology.Permitted`, because revoking
agreements turns previously permitted actions into prohibited actions in the grown configuration. -/
theorem not_forall_growing_permitted_imp_permitted :
    ¬ (∀ (O : Ontology.{0, 0, 0, 0, 0, 0}) (c c' : O.Config) (a : O.Action),
        O.Growing c c' ∧ O.Permitted c a → O.Permitted c' a) := by
  intro h
  let eval : Policy → List Fact := fun _ ↦ []
  let b : Message := ⟨.leaf "amy", []⟩
  let c : Config := ⟨∅, Set.univ, [b]⟩
  let c' : Config := reconfigure c (.agree [])
  let a : Action := ⟨.leaf "bob", b, []⟩
  have hg : (runtimeOntology eval).Growing c c' := runtime_reconfigure_agree_growing eval c []
  have hv : (runtimeOntology eval).ValidAct a :=
    (@Ontology.validAct_iff (runtimeOntology eval) a).mpr
      ((mem_runtimeOntology_valid_iff eval (extract a.payload)).mpr
        (slickValid_iff_not_mem.mpr nofun))
  have hs : (runtimeOntology eval).Sourced c a :=
    (@Ontology.sourced_iff (runtimeOntology eval) c a).mpr fun (m : Message) _ ↦
      (mem_runtimeOntology_stated_iff eval c m).mpr (Config.stated_iff.mpr (.inl trivial))
  have hb : (runtimeOntology eval).Based c a := runtime_sample_based eval Set.univ b
  have hp : (runtimeOntology eval).Permitted c a :=
    (@Ontology.permitted_iff (runtimeOntology eval) c a).mpr ⟨hv, hs, hb⟩
  have hproh : (runtimeOntology eval).Prohibited c' a :=
    (runtimeOntology eval).prohibited_of_agreed_eq_empty
      (runtime_reconfigure_agree_nil_agreed_eq_empty eval c) a
  exact (@Ontology.prohibited_iff (runtimeOntology eval) c' a).mp hproh
    (h (runtimeOntology eval) c c' a ⟨hg, hp⟩)

/-- Prospection: if `c'` grows `c`, action `a` is permitted in `c`, and `a` remains based in `c'`,
then `a` is permitted in `c'`. -/
theorem Ontology.permitted_of_growing_of_based (O : Ontology) {c c' : O.Config} {a : O.Action}
    (hg : O.Growing c c') (hp : O.Permitted c a) (hb : O.Based c' a) : O.Permitted c' a :=
  Ontology.permitted_iff.mpr ⟨hp.validAct, O.sourced_of_growing hg hp.sourced, hb⟩

/-- Conjunctive formulation of prospection: permission of an action persists across configuration
growth whenever the action is based in the grown configuration. -/
theorem Ontology.prospection (O : Ontology) (c c' : O.Config) (a : O.Action)
    (h : O.Growing c c' ∧ O.Permitted c a ∧ O.Based c' a) : O.Permitted c' a :=
  O.permitted_of_growing_of_based h.1 h.2.1 h.2.2

/-! ### Constructive Decision Combinators -/

/-- Constructive decision combinator determining whether action `a` is permitted in configuration
`c` from decisions for sourcing, basedness, and static validity. -/
@[expose, instance_reducible]
def Ontology.decidePermittedVia (O : Ontology) (c : O.Config) (a : O.Action)
    (hs : Decision (O.Sourced c a)) (hb : Decision (O.Based c a))
    (hv : Decision (O.ValidAct a)) : Decision (O.Permitted c a) :=
  match hv, hs, hb with
  | .isTrue hv', .isTrue hs', .isTrue hb' =>
    .isTrue (Ontology.permitted_iff.mpr ⟨hv', hs', hb'⟩)
  | .isFalse hv', _, _ =>
    .isFalse fun hp ↦ hv' hp.validAct
  | _, .isFalse hs', _ =>
    .isFalse fun hp ↦ hs' hp.sourced
  | _, _, .isFalse hb' =>
    .isFalse fun hp ↦ hb' hp.based

/-- Tuple-bundled constructive decision combinator for action permission, matching the three-way
decision product of sourcing, basedness, and static validity. -/
@[expose, instance_reducible]
def Ontology.decideVia (O : Ontology) (c : O.Config) (a : O.Action)
    (h : Decision (O.Sourced c a) × Decision (O.Based c a) × Decision (O.ValidAct a)) :
    Decision (O.Permitted c a) :=
  O.decidePermittedVia c a h.1 h.2.1 h.2.2

/-- Unfolding equation relating `Ontology.decideVia` to `Ontology.decidePermittedVia`. -/
@[simp] theorem Ontology.decideVia_eq (O : Ontology) (c : O.Config) (a : O.Action)
    (hs : Decision (O.Sourced c a)) (hb : Decision (O.Based c a))
    (hv : Decision (O.ValidAct a)) :
    O.decideVia c a (hs, hb, hv) = O.decidePermittedVia c a hs hb hv := rfl

/-- Constructive decision combinator for action prohibition obtained by inverting a permission
decision. -/
@[expose, instance_reducible]
def Ontology.decideProhibitedOfDecidePermitted (O : Ontology) (c : O.Config) (a : O.Action)
    (hp : Decision (O.Permitted c a)) : Decision (O.Prohibited c a) :=
  match hp with
  | .isTrue hp' => .isFalse fun hproh ↦ Ontology.prohibited_iff.mp hproh hp'
  | .isFalse hnp => .isTrue (Ontology.prohibited_iff.mpr hnp)

/-- Boolean evaluation of `Ontology.decideProhibitedOfDecidePermitted` characterizes
`O.Prohibited c a`. -/
theorem Ontology.decide_prohibited_eq_true_iff (O : Ontology) (c : O.Config)
    (a : O.Action) (hp : Decision (O.Permitted c a)) :
    @decide (O.Prohibited c a) (O.decideProhibitedOfDecidePermitted c a hp) = true ↔
      O.Prohibited c a :=
  @decide_eq_true_iff (O.Prohibited c a) (O.decideProhibitedOfDecidePermitted c a hp)

/-- Constructs an `Ontology.DecPermitted` operator from context-sensitive decision procedures for
sourcing, basedness, and static validity on enacted actions. -/
@[expose] def Ontology.mkDecPermitted (O : Ontology)
    (hs : ∀ c a, a ∈ O.enacted c → Decision (O.Sourced c a))
    (hb : ∀ c a, a ∈ O.enacted c → Decision (O.Based c a))
    (hv : ∀ a, Decision (O.ValidAct a)) : O.DecPermitted :=
  fun c a ha ↦ O.decidePermittedVia c a (hs c a ha) (hb c a ha) (hv a)

/-- Pointwise evaluation equation for `Ontology.mkDecPermitted`. -/
@[simp] theorem Ontology.mkDecPermitted_apply (O : Ontology)
    (hs : ∀ c a, a ∈ O.enacted c → Decision (O.Sourced c a))
    (hb : ∀ c a, a ∈ O.enacted c → Decision (O.Based c a))
    (hv : ∀ a, Decision (O.ValidAct a)) (c : O.Config) (a : O.Action) (ha : a ∈ O.enacted c) :
    O.mkDecPermitted hs hb hv c a ha = O.decidePermittedVia c a (hs c a ha) (hb c a ha) (hv a) :=
  rfl

/-- Constructively decides bounded universal quantification `∀ x ∈ l, P x` over a finite list `l`
from a pointwise decision procedure `dec`. -/
@[expose, instance_reducible]
def Ontology.decideBallList {α : Type*} {P : α → Prop} (dec : ∀ x : α, Decision (P x)) :
    (l : List α) → Decision (∀ x ∈ l, P x)
  | [] => .isTrue fun _ hx ↦ nomatch hx
  | x :: xs =>
    match dec x, Ontology.decideBallList dec xs with
    | .isTrue hx, .isTrue hxs =>
      .isTrue fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact hx
        · exact hxs y hmem
    | .isFalse hx, _ =>
      .isFalse fun hall ↦ hx (hall x (List.mem_cons.mpr (.inl rfl)))
    | _, .isFalse hxs =>
      .isFalse fun hall ↦ hxs fun y hy ↦ hall y (List.mem_cons.mpr (.inr hy))

/-- Constructively decides bounded existential quantification `∃ x ∈ l, P x` over a finite list `l`
from a pointwise decision procedure `dec`. -/
@[expose, instance_reducible]
def Ontology.decideBexList {α : Type*} {P : α → Prop} (dec : ∀ x : α, Decision (P x)) :
    (l : List α) → Decision (∃ x ∈ l, P x)
  | [] => .isFalse fun ⟨_, hx, _⟩ ↦ nomatch hx
  | x :: xs =>
    match dec x with
    | .isTrue hx => .isTrue ⟨x, List.mem_cons.mpr (.inl rfl), hx⟩
    | .isFalse hnx =>
      match Ontology.decideBexList dec xs with
      | .isTrue hxs =>
        .isTrue (let ⟨y, hy, hpy⟩ := hxs; ⟨y, List.mem_cons.mpr (.inr hy), hpy⟩)
      | .isFalse hnxs =>
        .isFalse fun ⟨y, hy, hpy⟩ ↦ by
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hnx hpy
          · exact hnxs ⟨y, hmem, hpy⟩

/-- Constructive decision combinator deciding whether action `a` is sourced in configuration `c`
given a pointwise decision procedure for statement membership in `c`. -/
@[expose, instance_reducible]
def Ontology.decideSourcedOfDecideStated (O : Ontology) (c : O.Config) (a : O.Action)
    (h : ∀ m : O.Message, Decision (m ∈ O.stated c)) : Decision (O.Sourced c a) :=
  match Ontology.decideBallList h (O.payload a) with
  | .isTrue hs => .isTrue (Ontology.sourced_iff.mpr hs)
  | .isFalse hns => .isFalse fun hs ↦ hns (Ontology.sourced_iff.mp hs)

/-- Constructive decision combinator deciding `Ontology.Based c a` from decisions for payload
membership and agreement membership of `O.basis a`. -/
@[expose, instance_reducible]
def Ontology.decideBasedOfDecideAgreed (O : Ontology) (c : O.Config) (a : O.Action)
    (hBasis : Decision (O.basis a ∈ O.payload a))
    (hAgreed : Decision (O.basis a ∈ O.agreed c)) : Decision (O.Based c a) :=
  match hBasis, hAgreed with
  | .isTrue hp, .isTrue ha => .isTrue (Ontology.based_iff.mpr ⟨hp, ha⟩)
  | .isFalse hnp, _ => .isFalse fun hb ↦ hnp (Ontology.based_iff.mp hb).1
  | _, .isFalse hna => .isFalse fun hb ↦ hna (Ontology.based_iff.mp hb).2

/-- End-to-end constructive decision combinator for `O.Permitted c a` from statement decisions,
basis-payload and basis-agreement decisions, and static validity. -/
@[expose, instance_reducible]
def Ontology.decidePermittedOfDecideStatedAgreed (O : Ontology) (c : O.Config) (a : O.Action)
    (hStated : ∀ m : O.Message, Decision (m ∈ O.stated c))
    (hBasis : Decision (O.basis a ∈ O.payload a))
    (hAgreed : Decision (O.basis a ∈ O.agreed c))
    (hValid : Decision (O.ValidAct a)) : Decision (O.Permitted c a) :=
  O.decidePermittedVia c a
    (O.decideSourcedOfDecideStated c a hStated)
    (O.decideBasedOfDecideAgreed c a hBasis hAgreed)
    hValid

/-- Boolean evaluation of `Ontology.decidePermittedOfDecideStatedAgreed` characterizes
`O.Permitted c a`. -/
theorem Ontology.decidePermittedOfDecideStatedAgreed_eq_true_iff (O : Ontology)
    (c : O.Config) (a : O.Action)
    (hStated : ∀ m : O.Message, Decision (m ∈ O.stated c))
    (hBasis : Decision (O.basis a ∈ O.payload a))
    (hAgreed : Decision (O.basis a ∈ O.agreed c))
    (hValid : Decision (O.ValidAct a)) :
    @decide (O.Permitted c a)
      (O.decidePermittedOfDecideStatedAgreed c a hStated hBasis hAgreed hValid) = true ↔
      O.Permitted c a :=
  @decide_eq_true_iff (O.Permitted c a)
    (O.decidePermittedOfDecideStatedAgreed c a hStated hBasis hAgreed hValid)

/-- Constructive decision combinator deciding `Ontology.WeakBased c a` given a pointwise decision
procedure for agreement membership in `c`. -/
@[expose, instance_reducible]
def Ontology.decideWeakBasedOfDecideAgreed (O : Ontology) (c : O.Config) (a : O.Action)
    (h : ∀ m : O.Message, Decision (m ∈ O.agreed c)) : Decision (O.WeakBased c a) :=
  match Ontology.decideBexList h (O.payload a) with
  | .isTrue hwb => .isTrue (Ontology.weakBased_iff.mpr hwb)
  | .isFalse hnwb => .isFalse fun hwb ↦ hnwb (Ontology.weakBased_iff.mp hwb)

/-- Boolean evaluation of `Ontology.decideWeakBasedOfDecideAgreed` characterizes
`O.WeakBased c a`. -/
theorem Ontology.decideWeakBasedOfDecideAgreed_eq_true_iff (O : Ontology) (c : O.Config)
    (a : O.Action) (h : ∀ m : O.Message, Decision (m ∈ O.agreed c)) :
    @decide (O.WeakBased c a) (O.decideWeakBasedOfDecideAgreed c a h) = true ↔
      O.WeakBased c a :=
  @decide_eq_true_iff (O.WeakBased c a) (O.decideWeakBasedOfDecideAgreed c a h)

/-- Constructive decision combinator deciding `Ontology.Based c a` from payload sourcing `hs`
whenever agreed messages in `c` are precisely stated messages authored by a fixed authority `α`. -/
@[expose, instance_reducible]
def Ontology.decideBasedOfAuthorAgreed (O : Ontology) [DecidableEq O.Agent] (α : O.Agent)
    (c : O.Config) (a : O.Action) (hBasis : Decision (O.basis a ∈ O.payload a))
    (hAgreed : ∀ m, m ∈ O.agreed c ↔ m ∈ O.stated c ∧ O.author m = α)
    (hs : O.Sourced c a) : Decision (O.Based c a) :=
  match hBasis with
  | .isFalse hnb => .isFalse fun hb ↦ hnb (Ontology.based_iff.mp hb).1
  | .isTrue hbMem =>
    if hAuth : O.author (O.basis a) = α then
      have hbStated : O.basis a ∈ O.stated c := Ontology.sourced_iff.mp hs (O.basis a) hbMem
      .isTrue (Ontology.based_iff.mpr ⟨hbMem, (hAgreed (O.basis a)).mpr ⟨hbStated, hAuth⟩⟩)
    else
      .isFalse fun hb ↦
        hAuth ((hAgreed (O.basis a)).mp (Ontology.based_iff.mp hb).2).2

/-- Boolean evaluation of `Ontology.decideBasedOfAuthorAgreed` characterizes `O.Based c a`. -/
theorem Ontology.decideBasedOfAuthorAgreed_eq_true_iff (O : Ontology)
    [DecidableEq O.Agent] (α : O.Agent) (c : O.Config) (a : O.Action)
    (hBasis : Decision (O.basis a ∈ O.payload a))
    (hAgreed : ∀ m, m ∈ O.agreed c ↔ m ∈ O.stated c ∧ O.author m = α)
    (hs : O.Sourced c a) :
    @decide (O.Based c a) (O.decideBasedOfAuthorAgreed α c a hBasis hAgreed hs) = true ↔
      O.Based c a :=
  @decide_eq_true_iff (O.Based c a) (O.decideBasedOfAuthorAgreed α c a hBasis hAgreed hs)

/-- Constructively decides `O.EffectOf a e` by testing membership in the list returned by an
`Ontology.EnumEffectsOf` operator. -/
@[expose, instance_reducible]
def Ontology.decideEffectOf (O : Ontology) [DecidableEq O.Agent] [DecidableEq O.Fact]
    (enum : O.EnumEffectsOf) (a : O.Action) (e : O.Effect) : Decision (O.EffectOf a e) :=
  if he : e ∈ (enum a).1 then
    .isTrue ((Ontology.EnumEffectsOf.mem_iff enum a e).mp he)
  else
    .isFalse fun hef ↦ he ((Ontology.EnumEffectsOf.mem_iff enum a e).mpr hef)

/-! ### Justification Theory -/

/-- Extracts `Ontology.EffectOf a e` from `O.Justifies c a e`. -/
theorem Ontology.Justifies.effectOf {O : Ontology} {c : O.Config} {a : O.Action} {e : O.Effect}
    (hj : O.Justifies c a e) : O.EffectOf a e :=
  (Ontology.justifies_iff.mp hj).1

/-- Extracts `Ontology.Permitted c a` from `O.Justifies c a e`. -/
theorem Ontology.Justifies.permitted {O : Ontology} {c : O.Config} {a : O.Action} {e : O.Effect}
    (hj : O.Justifies c a e) : O.Permitted c a :=
  (Ontology.justifies_iff.mp hj).2

/-- Packages an action effect proof and a permission proof into `Ontology.Justifies`. -/
theorem Ontology.justifies_of_effectOf_of_permitted (O : Ontology) {c : O.Config} {a : O.Action}
    {e : O.Effect} (he : O.EffectOf a e) (hp : O.Permitted c a) : O.Justifies c a e :=
  Ontology.justifies_iff.mpr ⟨he, hp⟩

/-- No prohibited action can justify any effect in configuration `c`. -/
theorem Ontology.not_justifies_of_prohibited (O : Ontology) {c : O.Config} {a : O.Action}
    (hproh : O.Prohibited c a) (e : O.Effect) : ¬ O.Justifies c a e :=
  fun hj ↦ Ontology.prohibited_iff.mp hproh hj.permitted

/-- Prospection for justification: if `c'` grows `c`, action `a` justifies effect `e` in `c`, and
`a` remains based in `c'`, then `a` justifies `e` in `c'`. -/
theorem Ontology.justifies_of_growing_of_based (O : Ontology) {c c' : O.Config} {a : O.Action}
    {e : O.Effect} (hg : O.Growing c c') (hj : O.Justifies c a e) (hb : O.Based c' a) :
    O.Justifies c' a e :=
  Ontology.justifies_iff.mpr ⟨hj.effectOf, O.permitted_of_growing_of_based hg hj.permitted hb⟩

/-- Conjunctive formulation of justification prospection across growing configurations. -/
theorem Ontology.justifies_prospection (O : Ontology) (c c' : O.Config) (a : O.Action)
    (e : O.Effect) (h : O.Growing c c' ∧ O.Justifies c a e ∧ O.Based c' a) :
    O.Justifies c' a e :=
  O.justifies_of_growing_of_based h.1 h.2.1 h.2.2

/-- Enacting an action `a` that justifies effect `e` in configuration `c` realizes `e` as an
enacted effect in `c`. -/
theorem Ontology.enactedEffect_of_enacted_of_justifies (O : Ontology) {c : O.Config}
    {a : O.Action} {e : O.Effect} (ha : a ∈ O.enacted c) (hj : O.Justifies c a e) :
    O.EnactedEffect c e :=
  O.enactedEffect_of_enacted_of_effectOf ha hj.effectOf

/-- Enacting a justified action in `c` persistently realizes its justified effect in every grown
configuration `c'`. -/
theorem Ontology.enactedEffect_of_growing_of_enacted_of_justifies (O : Ontology) {c c' : O.Config}
    {a : O.Action} {e : O.Effect} (hg : O.Growing c c') (ha : a ∈ O.enacted c)
    (hj : O.Justifies c a e) : O.EnactedEffect c' e :=
  O.enactedEffect_of_growing (O.enactedEffect_of_enacted_of_justifies ha hj) hg

/-- Every effect `e` justified by action `a` in configuration `c` belongs to the finite effect list
enumerated for `a` by any `Ontology.EnumEffectsOf` operator. -/
theorem Ontology.mem_enumEffectsOf_of_justifies (O : Ontology) (enum : O.EnumEffectsOf)
    {c : O.Config} {a : O.Action} {e : O.Effect} (hj : O.Justifies c a e) :
    e ∈ (enum a).1 :=
  (Ontology.EnumEffectsOf.mem_iff enum a e).mpr hj.effectOf

/-- Under an `Ontology.EnumEffectsOf` operator `enum`, configuration `c` and action `a` justify `e`
if and only if `e` lies in `(enum a).1` and `a` is permitted in `c`. -/
theorem Ontology.justifies_iff_mem_enumEffectsOf_and_permitted (O : Ontology)
    (enum : O.EnumEffectsOf) (c : O.Config) (a : O.Action) (e : O.Effect) :
    O.Justifies c a e ↔ e ∈ (enum a).1 ∧ O.Permitted c a := by
  rw [Ontology.justifies_iff, Ontology.EnumEffectsOf.mem_iff]

/-- Constructively decides whether configuration `c` and action `a` justify effect `e`, combining
an effect enumerator `enum` with a decision for `O.Permitted c a`. -/
@[expose, instance_reducible]
def Ontology.decideJustifies (O : Ontology) [DecidableEq O.Agent] [DecidableEq O.Fact]
    (enum : O.EnumEffectsOf) (c : O.Config) (a : O.Action) (e : O.Effect)
    (hp : Decision (O.Permitted c a)) : Decision (O.Justifies c a e) :=
  match O.decideEffectOf enum a e, hp with
  | .isTrue he, .isTrue hp' =>
    .isTrue (O.justifies_of_effectOf_of_permitted he hp')
  | .isFalse hne, _ =>
    .isFalse fun hj ↦ hne hj.effectOf
  | _, .isFalse hnp =>
    .isFalse fun hj ↦ hnp hj.permitted

/-- Boolean evaluation of `Ontology.decideJustifies` characterizes `O.Justifies c a e`. -/
theorem Ontology.decideJustifies_eq_true_iff (O : Ontology)
    [DecidableEq O.Agent] [DecidableEq O.Fact] (enum : O.EnumEffectsOf)
    (c : O.Config) (a : O.Action) (e : O.Effect) (hp : Decision (O.Permitted c a)) :
    @decide (O.Justifies c a e) (O.decideJustifies enum c a e hp) = true ↔
      O.Justifies c a e :=
  @decide_eq_true_iff (O.Justifies c a e) (O.decideJustifies enum c a e hp)

end Papers.arxiv_2502_00138
